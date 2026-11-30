"""U5 (floats, exploration only): adversarial search for birth-type ties next to multi-ties.

Regular n-gons (all n ridges meet at the centre), a square and a kite are perturbed slightly, so that the n-fold tie
splits into triple ties close to each other.  This is where a birth-type tie (alpha + beta < 1) would most plausibly
appear.  A window of half-width 'win' * scale about the centroid is scanned on a 110 x 110 grid; every triple tie
found there is classified as in u1_decisive.py; the smallest alpha + beta over all death-type ties is recorded, and the
label regions in the window are checked for connectedness (each must be one grid component).
"""
import sys, itertools
import numpy as np
from scipy import ndimage
from scipy.optimize import fsolve
from sk import Poly

def perturbed_regular(n, eps, rng, stretch=None):
    th = 2 * np.pi * np.arange(n) / n + eps * rng.normal(size=n)
    beta0 = np.full(n, 2.0 / n) + eps * rng.normal(size=n)
    if stretch is not None:
        beta0 = beta0 + stretch
    A = np.vstack([np.ones(n), np.cos(th), np.sin(th)])
    b = np.array([2.0, 0, 0])
    beta = beta0 + A.T @ np.linalg.solve(A @ A.T, b - A @ beta0)
    assert beta.min() > 0.02 and beta.max() < 0.98
    return Poly(th, beta, panels=60, q=8)

def window(P, win, NG=110):
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    c = P.V.mean()
    x = c.real + win * scale * np.linspace(-1, 1, NG)
    y = c.imag + win * scale * np.linspace(-1, 1, NG)
    X, Y = np.meshgrid(x, y); Z = X + 1j * Y
    assert P.inside(Z.ravel()).all()
    full = np.stack([P.gk(m, Z.ravel()).reshape(Z.shape) for m in range(n)])
    lab = np.argmax(full, axis=0)
    comps = []
    for m in range(n):
        L_, k = ndimage.label(lab == m, structure=np.ones((3, 3), int))
        comps.append(k)
    def chg(F):
        s = np.sign(F)
        q = np.stack([s[:-1, :-1], s[1:, :-1], s[:-1, 1:], s[1:, 1:]])
        return (q.min(0) < 0) & (q.max(0) > 0)
    ties = []
    for (a, b, cc) in itertools.combinations(range(n), 3):
        cand = chg(full[a] - full[b]) & chg(full[b] - full[cc])
        seeds = Z[:-1, :-1][cand]
        found = []
        for s0 in seeds[:40]:
            F = lambda xy: [P.gk(a, complex(*xy))[0] - P.gk(b, complex(*xy))[0], P.gk(b, complex(*xy))[0] - P.gk(cc, complex(*xy))[0]]
            sol, info, ier, msg = fsolve(F, [s0.real, s0.imag], full_output=True, xtol=1e-13)
            z = complex(sol[0], sol[1])
            if ier != 1 or abs(z - c) > 1.5 * win * scale or np.abs(info['fvec']).max() > 1e-10:
                continue
            if any(abs(z - w) < 1e-7 * scale for w in found):
                continue
            found.append(z)
        for z in found:
            G = {m: P.gradk(m, z)[0] for m in (a, b, cc)}
            allv = np.array([P.gk(m, z)[0] for m in range(n)])
            active = bool(P.gk(a, z)[0] >= allv.max() - 1e-9)
            typ, s = 'min', None
            for (m, p, q) in ((a, b, cc), (b, a, cc), (cc, a, b)):
                M = np.array([[G[p].real, G[q].real], [G[p].imag, G[q].imag]])
                al, be = np.linalg.solve(M, [G[m].real, G[m].imag])
                if al > 0 and be > 0:
                    typ = 'birth' if al + be < 1 else 'death'; s = al + be
            ties.append((typ, active, s))
    return comps, ties

if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
    tot = {}
    min_s = np.inf; min_s_act = np.inf
    for n in (4, 5, 6, 7):
        for eps in (3e-2, 1e-2, 3e-3):
            for rep in range(4):
                P = perturbed_regular(n, eps, rng)
                comps, ties = window(P, win=min(0.45, 25 * eps))
                for (typ, act, s) in ties:
                    tot[(typ, act)] = tot.get((typ, act), 0) + 1
                    if typ == 'death':
                        min_s = min(min_s, s)
                        if act: min_s_act = min(min_s_act, s)
                nb = sum(1 for t in ties if t[0] == 'birth')
                print('n=%d eps=%.0e rep=%d: window label components %s ; ties %d (active %d) births %d ; min alpha+beta (death, active) %s' % (
                    n, eps, rep, comps, len(ties), sum(1 for t in ties if t[1]), nb,
                    min([t[2] for t in ties if t[0] == 'death' and t[1]], default=None)), flush=True)
    print('TOTAL by (type, active):', tot, '; smallest alpha+beta over death ties: all %.4f, active %.4f' % (min_s, min_s_act))
