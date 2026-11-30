"""U1: decisive test for plan P5 (floats, exploration only; no proof step rests on this).

For each polygon:
  (A) label every interior grid point by argmax_k g_k; check each label region is connected and touches its own edge
      (equivalent to: the plane minus S[w] is connected, w = max_k g_k on the polygon).
  (B) find all points of the open polygon where three reflected functions tie, g_a = g_b = g_c, and classify:
        min   : 0 in the interior of conv(grad g_a, grad g_b, grad g_c)
        death : one gradient = alpha*G1 + beta*G2 with alpha, beta > 0 and alpha + beta > 1
        birth : same with alpha + beta < 1   (a birth at an ACTIVE tie would give a second component of a label region)
      "active" means the common value equals max_k g_k there.
Polygons are given by prevertex angles th and exterior-angle weights beta (sum 2, sum beta e^{i th} = 0), engine sk.py.
"""
import sys
import itertools
import numpy as np
from scipy import ndimage
from scipy.optimize import fsolve, linprog
from sk import Poly, pair_geometry


def analyse(P, name, NG=170, margin=0.01, verbose=True):
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    x = np.linspace(P.V.real.min(), P.V.real.max(), NG)
    y = np.linspace(P.V.imag.min(), P.V.imag.max(), NG)
    X, Y = np.meshgrid(x, y)
    Z = X + 1j * Y
    dist = np.full(Z.shape, np.inf)
    for m in range(n):
        dist = np.minimum(dist, (np.conj(P.d[m]) * (Z - P.V[m])).imag)
    mask = dist > margin * scale
    zin = Z[mask]
    vals = np.stack([P.gk(m, zin) for m in range(n)])
    lab = np.full(Z.shape, -1)
    lab[mask] = np.argmax(vals, axis=0)
    full = np.full((n,) + Z.shape, np.nan)
    for m in range(n):
        full[m][mask] = vals[m]
    st = np.ones((3, 3), int)
    ncomp, own = [], []
    for m in range(n):
        L_, k = ndimage.label(lab == m, structure=st)
        sizes = ndimage.sum(lab == m, L_, range(1, k + 1)) if k else []
        ncomp.append(int(sum(1 for s in sizes if s >= 2)) if k else 0)
        mid = P.V[m] + 0.5 * P.len[m] * P.d[m] + 0.03 * min(scale, P.len[m]) * 1j * P.d[m]
        own.append(int(np.argmax([P.gk(q, mid)[0] for q in range(n)])) == m)
    pairs = set()
    for a, b in ((lab[:, :-1], lab[:, 1:]), (lab[:-1, :], lab[1:, :])):
        sel = (a >= 0) & (b >= 0) & (a != b)
        for u, v in zip(a[sel], b[sel]):
            pairs.add((int(min(u, v)), int(max(u, v))))
    nonadj = [(u, v) for (u, v) in sorted(pairs) if (u - v) % n not in (1, n - 1)]
    # (B) triple ties
    ties = []
    hx, hy = x[1] - x[0], y[1] - y[0]

    def chg(F):
        s = np.sign(F)
        q = np.stack([s[:-1, :-1], s[1:, :-1], s[:-1, 1:], s[1:, 1:]])
        return (q.min(0) < 0) & (q.max(0) > 0)

    okc = mask[:-1, :-1] & mask[1:, :-1] & mask[:-1, 1:] & mask[1:, 1:]
    for (a, b, c) in itertools.combinations(range(n), 3):
        with np.errstate(invalid='ignore'):
            F1 = np.where(mask, full[a] - full[b], 0.0)
            F2 = np.where(mask, full[b] - full[c], 0.0)
            cand = chg(F1) & chg(F2) & okc
        seeds = Z[:-1, :-1][cand] + 0.5 * (hx + 1j * hy)
        found = []
        for s0 in seeds:
            def F(xy):
                z = complex(xy[0], xy[1])
                va, vb, vc = P.gk(a, z)[0], P.gk(b, z)[0], P.gk(c, z)[0]
                return [va - vb, vb - vc]

            def J(xy):
                z = complex(xy[0], xy[1])
                da, db, dc = P.gradk(a, z)[0], P.gradk(b, z)[0], P.gradk(c, z)[0]
                return [[(da - db).real, (da - db).imag], [(db - dc).real, (db - dc).imag]]

            sol, info, ier, msg = fsolve(F, [s0.real, s0.imag], fprime=J, full_output=True, xtol=1e-13)
            z = complex(sol[0], sol[1])
            if ier != 1 or not P.inside(z)[0] or np.abs(info['fvec']).max() > 1e-9:
                continue
            if any(abs(z - w) < 1e-6 * scale for w in found):
                continue
            found.append(z)
        for z in found:
            common = P.gk(a, z)[0]
            allv = np.array([P.gk(m, z)[0] for m in range(n)])
            active = bool(common >= allv.max() - 1e-8)
            G = {m: P.gradk(m, z)[0] for m in (a, b, c)}
            typ, mid, coef = 'min', None, None
            for (m, p, q) in ((a, b, c), (b, a, c), (c, a, b)):
                A = np.array([[G[p].real, G[q].real], [G[p].imag, G[q].imag]])
                al, be = np.linalg.solve(A, [G[m].real, G[m].imag])
                if al > 0 and be > 0:
                    typ = 'birth' if al + be < 1 else 'death'
                    mid, coef = m, (float(al), float(be))
            ties.append(dict(tri=(a, b, c), z=z, level=float(common), active=active, typ=typ, mid=mid, coef=coef))
    flag = (max(ncomp) > 1) or (not all(own))
    act = [t for t in ties if t['active']]
    nb_act = sum(1 for t in act if t['typ'] == 'birth')
    nb_all = sum(1 for t in ties if t['typ'] == 'birth')
    if verbose:
        print('== %s  n=%d closure=%.1e  comps=%s own_edge=%s  nonadj_ridges=%s (n-3=%d) %s' % (
            name, n, P.closure, ncomp, all(own), nonadj, n - 3, 'FLAG' if flag else 'ok'))
        print('   ties in polygon: %d, active %d: %s ; births active=%d, births all=%d' % (
            len(ties), len(act),
            [(t['tri'], t['typ'], t['mid'], None if t['coef'] is None else round(sum(t['coef']), 4)) for t in act],
            nb_act, nb_all))
        for t in ties:
            if t['typ'] == 'birth':
                print('   BIRTH-type tie', t['tri'], 'mid', t['mid'], 'coef', t['coef'], 'active', t['active'],
                      'z', t['z'], 'level', t['level'])
    return dict(flag=flag, ncomp=ncomp, own=own, nonadj=nonadj, ties=ties, nb_act=nb_act, nb_all=nb_all)


def poly_from(th, beta, **kw):
    return Poly(np.array(th, float), np.array(beta, float), **kw)


def tri(b0, b1):
    """triangle with exterior weights b0, b1, b2 = 2 - b0 - b1 (each < 1); prevertices from the closure condition."""
    b2 = 2 - b0 - b1
    A = np.arccos((b0 ** 2 + b1 ** 2 - b2 ** 2) / (2 * b0 * b1))
    B = np.arccos((b0 ** 2 + b2 ** 2 - b1 ** 2) / (2 * b0 * b2))
    return [0.0, np.pi - A, np.pi + B], [b0, b1, b2]


def kite(b_side, alpha):
    """symmetric about the real axis: prevertices -alpha, 0, alpha, pi with weights b_side, b0, b_side, b2."""
    s = 2 - 2 * b_side
    d = -2 * b_side * np.cos(alpha)
    b0, b2 = 0.5 * (s + d), 0.5 * (s - d)
    return [-alpha, 0.0, alpha, np.pi], [b_side, b0, b_side, b2]


def quad_case4():
    beta = np.array([0.75, 0.20, 0.22, 0.83])
    th1, th2 = -0.15, 0.15
    R = -(beta[1] * np.exp(1j * th1) + beta[2] * np.exp(1j * th2))
    r, a = abs(R), np.angle(R) % (2 * np.pi)
    A = np.arccos((r * r + beta[0] ** 2 - beta[3] ** 2) / (2 * r * beta[0]))
    B = np.arccos((r * r + beta[3] ** 2 - beta[0] ** 2) / (2 * r * beta[3]))
    return np.array([a + A - 2 * np.pi, th1, th2, a - B]), beta


def rand_poly(n, rng, bmin=0.03, gapmin=0.08, conc=0.5, **kw):
    for _ in range(20000):
        th = np.sort(rng.uniform(0, 2 * np.pi, n))
        gaps = np.diff(np.concatenate([th, [th[0] + 2 * np.pi]]))
        if gaps.min() < gapmin or gaps.max() > np.pi - 0.1:
            continue
        A = np.vstack([np.ones(n), np.cos(th), np.sin(th)])
        b = np.array([2.0, 0, 0])
        sols = []
        for _ in range(3):
            c = rng.normal(size=n)
            r = linprog(c, A_eq=A, b_eq=b, bounds=[(bmin, 1.0 - 1e-3)] * n)
            if r.status == 0:
                sols.append(r.x)
        if not sols:
            continue
        lam = rng.dirichlet(np.ones(len(sols)) * conc)
        beta = sum(l * s for l, s in zip(lam, sols))
        return Poly(th, beta, **kw)
    raise RuntimeError('no polygon')


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'named'
    if mode == 'named':
        kw = dict(panels=80, q=8)
        analyse(poly_from(*tri(0.5, 0.7), **kw), 'triangle (scalene)')
        analyse(poly_from(*tri(0.9, 0.9), **kw), 'triangle (thin, obtuse)')
        analyse(poly_from(*kite(0.45, 1.0), **kw), 'kite')
        analyse(poly_from(*kite(0.5, np.pi / 2), **kw), 'square')
        rng = np.random.default_rng(5)
        analyse(rand_poly(4, rng, bmin=0.06, gapmin=0.25, **kw), 'asymmetric quadrilateral (random, seed 5)')
        th, beta = quad_case4()
        P = Poly(th, beta, **kw)
        G = pair_geometry(P, 0, 2)
        print('case-4 quadrilateral: opening of the non-adjacent pair (0,2) = %.4f pi' % (G['delta'] / np.pi))
        analyse(P, 'case-4 quadrilateral')
        analyse(rand_poly(5, rng, bmin=0.06, gapmin=0.25, **kw), 'pentagon (random)')
        analyse(rand_poly(6, rng, bmin=0.06, gapmin=0.25, **kw), 'hexagon (random)')
    else:
        seed = int(sys.argv[2])
        NP = int(sys.argv[3])
        nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 8
        rng = np.random.default_rng(seed)
        tot = dict(polys=0, flag=0, act=0, act_birth=0, all_ties=0, all_birth=0)
        hist = {}
        for ip in range(NP):
            n = int(rng.integers(4, nmax + 1))
            P = rand_poly(n, rng, panels=50, q=8)
            R = analyse(P, 'seed%d poly%d' % (seed, ip), NG=130, verbose=False)
            tot['polys'] += 1
            tot['flag'] += R['flag']
            tot['act'] += sum(1 for t in R['ties'] if t['active'])
            tot['act_birth'] += R['nb_act']
            tot['all_ties'] += len(R['ties'])
            tot['all_birth'] += R['nb_all']
            for t in R['ties']:
                key = (t['typ'], t['active'])
                hist[key] = hist.get(key, 0) + 1
            angles = np.round(1 - P.beta, 2)
            print('poly %3d n=%d int.angles/pi=%s comps=%s own=%s nonadj=%d(n-3=%d) act_ties=%s births(act/all)=%d/%d %s' % (
                ip, n, angles, R['ncomp'], all(R['own']), len(R['nonadj']), n - 3,
                ''.join(t['typ'][0] for t in R['ties'] if t['active']), R['nb_act'], R['nb_all'],
                'FLAG' if R['flag'] else ''), flush=True)
            for t in R['ties']:
                if t['typ'] == 'birth':
                    print('      birth-type tie', t['tri'], 'mid', t['mid'], 'a+b=%.4f' % sum(t['coef']),
                          'active', t['active'], 'level %.4f' % t['level'])
        print('TOTAL', tot, 'hist', hist)
