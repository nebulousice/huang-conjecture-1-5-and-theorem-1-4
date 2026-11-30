"""NB3 (floats, exploration only; no proof step rests on this).

Stress test of (T1') through the adjacent coincidence curves.  For a consecutive triple (a, c, b) = (c-1, c, c+1)
the ties of the triple in Omega are the zeros of
    psi_bc = g_a - g_b  on  S_bc cap Omega        (and of psi_ac = g_b - g_a on S_ac cap Omega),
and d psi/ds = -J/|.| along the curve, outward from the common vertex (the uniqueness paper, Lemma O3).  A second tie needs
psi to come back to 0 after its first zero.  The script traces S_bc from the vertex until it leaves Omega and reports
    zeros   number of sign changes of psi on the traced part
    dip     min over the part after the maximum of psi of psi/max(psi)    (1: monotone; <= 0: a second zero)
    Jpos    number of samples with J >= 0, split into 'before the first zero' and 'after'
Families: 'nearpi' (one interior angle in [0.96, 0.997] pi), 'needle' (one angle in [0.003, 0.04] pi),
'twopi' (two adjacent angles near pi is impossible; instead two opposite angles in [0.9, 0.99] pi), 'random'.
Samples closer to the boundary than 1% of the diameter are discarded.
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly  # noqa: E402
from q1_sweep import trace, quad_from  # noqa: E402


def cross(u, v):
    return (np.conj(u) * v).imag


def fam(mode, rng, M):
    items = []
    tries = 0
    while len(items) < M and tries < 200000:
        tries += 1
        beta = rng.dirichlet(np.ones(4)) * 2
        k = rng.integers(4)
        if mode == 'nearpi':
            beta[k] = rng.uniform(0.003, 0.04)
        elif mode == 'needle':
            beta[k] = rng.uniform(0.96, 0.997)
        elif mode == 'twopi':
            beta[k] = rng.uniform(0.01, 0.1)
            beta[(k + 2) % 4] = rng.uniform(0.01, 0.1)
        if mode in ('nearpi', 'needle'):
            rest = [m for m in range(4) if m != k]
            beta[rest] = beta[rest] / beta[rest].sum() * (2 - beta[k])
        elif mode == 'twopi':
            rest = [(k + 1) % 4, (k + 3) % 4]
            beta[rest] = beta[rest] / beta[rest].sum() * (2 - beta[k] - beta[(k + 2) % 4])
        if beta.min() < 0.002 or beta.max() > 0.998:
            continue
        r = quad_from(beta, rng.uniform(0.03, 0.97))
        if r is not None:
            items.append(('%s%d' % (mode, len(items)), r))
    return items


def curve_stats(P, i, j, third, a, b, c, N=400):
    """S_ij from the common vertex; psi = g_third - g_i along it"""
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    z, par, param, G = trace(P, i, j, N=N, out=0.02)
    ins = P.inside(z)
    if not ins.any():
        return None
    # first maximal run of inside points starting near the vertex
    k0 = np.argmax(ins)
    k1 = k0
    while k1 + 1 < len(z) and ins[k1 + 1]:
        k1 += 1
    z = z[k0:k1 + 1]
    dist = np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
    z = z[dist > 0.01 * diam]
    if len(z) < 6:
        return None
    psi = P.gk(third, z) - P.gk(i, z)
    Ga, Gb, Gc = P.gradk(a, z), P.gradk(b, z), P.gradk(c, z)
    J = cross(Ga - Gc, Gb - Gc)
    sgn = np.sign(psi)
    zeros = int((np.diff(sgn) != 0).sum())
    kmax = int(np.argmax(psi))
    dip = float(psi[kmax:].min() / psi[kmax]) if psi[kmax] > 0 else None
    first = np.argmax(psi > 0) if (psi > 0).any() else len(psi)
    return dict(n=len(z), zeros=zeros, dip=dip, Jpos_before=int((J[:first] >= 0).sum()),
                Jpos_after=int((J[first:] >= 0).sum()), psi_end=float(psi[-1]), psi_max=float(psi.max()))


def run(items, label):
    tot = dict(polys=0, curves=0, multi_zero=0, Jpos_before=0, Jpos_after=0, pts=0)
    worst = (np.inf, None)
    for name, (th, beta) in items:
        try:
            P = Poly(th, beta, panels=80, q=8)
        except AssertionError:
            continue
        tot['polys'] += 1
        out = []
        for c in range(4):
            a, b = (c - 1) % 4, (c + 1) % 4
            for (i, j, third, key) in ((b, c, a, 'bc'), (a, c, b, 'ac')):
                st = curve_stats(P, i, j, third, a, b, c)
                if st is None:
                    continue
                tot['curves'] += 1
                tot['pts'] += st['n']
                tot['multi_zero'] += (st['zeros'] > 1)
                tot['Jpos_before'] += st['Jpos_before']
                tot['Jpos_after'] += st['Jpos_after']
                if st['dip'] is not None and st['dip'] < worst[0]:
                    worst = (st['dip'], '%s c%d %s' % (name, c, key))
                if st['zeros'] > 1 or st['Jpos_before'] or st['Jpos_after'] or (st['dip'] is not None and st['dip'] < 0.9):
                    out.append('c%d %s: n=%d zeros=%d dip=%s J>=0 before/after=%d/%d psi_end/max=%.3g/%.3g' % (
                        c, key, st['n'], st['zeros'], None if st['dip'] is None else round(st['dip'], 4),
                        st['Jpos_before'], st['Jpos_after'], st['psi_end'], st['psi_max']))
        print('%-12s ang/pi=%s len=%s %s' % (name, np.round(1 - P.beta, 4), np.round(P.len / P.len.max(), 3),
                                              ' | '.join(out)), flush=True)
    print('TOTAL %s %s smallest dip = %.4f at %s' % (label, tot, worst[0], worst[1]), flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    seed = int(sys.argv[2])
    M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# nb3_stress mode=%s seed=%d M=%d numpy %s python %s' % (mode, seed, M, np.__version__, sys.version.split()[0]))
    run(fam(mode, rng, M), '%s seed%d' % (mode, seed))
