"""NB2 (floats, exploration only; no proof step rests on this).

The orientation function of a consecutive triple (a, c, b) = (c-1, c, c+1) of a convex quadrilateral:
    J(z) = det( G_a - G_c , G_b - G_c ),   G_m = grad g_m(z).
J < 0 is the 'natural' orientation.  Tested statements:
  (M)   J < 0 at every point of S_bc cap Omega and of S_ac cap Omega  (then g_a - g_b is strictly monotone along
        both adjacent coincidence curves and the triple has at most one tie);
  (H1)  J < 0 on the closed region  Lambda_c = {g_c >= g_a, g_c >= g_b};
  (ADJ) det(G_a, G_c) > 0 and det(G_c, G_b) > 0 on a grid (proved only on S_ac, S_bc);
  the set {J > 0}: how many grid points, and through which edge the three rays e_ab, e_ac, e_bc leave there.
Samples closer to the boundary than 3% of the diameter are discarded (quadrature accuracy).
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly  # noqa: E402
from q1_sweep import trace, family  # noqa: E402


def cross(u, v):
    return (np.conj(u) * v).imag


def dot(u, v):
    return (np.conj(u) * v).real


def exit_edge(P, z, e):
    best, sb = -1, np.inf
    for m in range(P.n):
        den = cross(P.d[m], e)
        if den < 0:
            s = cross(P.d[m], z - P.V[m]) / (-den)
            if s < sb:
                best, sb = m, s
    return best


def etan(Gi, Gj):
    T = 1j * (Gi - Gj)
    T = T / abs(T)
    return -T if dot(Gi, T) > 0 else T


def analyse(P, N=170, ngrid=40):
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    dist = lambda z: np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
    res = []
    # grid
    xs = np.linspace(P.V.real.min(), P.V.real.max(), ngrid)
    ys = np.linspace(P.V.imag.min(), P.V.imag.max(), ngrid)
    Z = (xs[None, :] + 1j * ys[:, None]).ravel()
    Z = Z[dist(Z) > 0.03 * diam]
    Gg = [P.gradk(m, Z) for m in range(4)]
    vg = [P.gk(m, Z) for m in range(4)]
    for c in range(4):
        a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
        rec = dict(c=c)
        # (M) along the two adjacent curves
        for (i, j, third, key) in ((b, c, a, 'bc'), (a, c, b, 'ac')):
            z, par, param, G = trace(P, i, j, N=N, out=0.02)
            z = z[P.inside(z)]
            z = z[dist(z) > 0.03 * diam]
            if len(z) == 0:
                rec['n_' + key] = 0
                rec['Jpos_' + key] = 0
                rec['hit_' + key] = 0
                continue
            Ga, Gb, Gc = P.gradk(a, z), P.gradk(b, z), P.gradk(c, z)
            J = cross(Ga - Gc, Gb - Gc)
            Gi, Gj = P.gradk(i, z), P.gradk(j, z)
            hit = 0
            for k in range(len(z)):
                hit += (exit_edge(P, z[k], etan(Gi[k], Gj[k])) == third)
            rec['n_' + key] = len(z)
            rec['Jpos_' + key] = int((J >= 0).sum())
            rec['hit_' + key] = int(hit)
            rec['adjfail_' + key] = int(((cross(Ga, Gc) <= 0) if key == 'ac' else (cross(Gc, Gb) <= 0)).sum())
        # grid statistics
        Ga, Gb, Gc = Gg[a], Gg[b], Gg[c]
        J = cross(Ga - Gc, Gb - Gc)
        lam = (vg[c] >= vg[a]) & (vg[c] >= vg[b])
        rec['grid'] = len(Z)
        rec['grid_Jpos'] = int((J > 0).sum())
        rec['grid_Jpos_in_Lambda'] = int(((J > 0) & lam).sum())
        rec['grid_Lambda'] = int(lam.sum())
        rec['grid_adjfail'] = int(((cross(Ga, Gc) <= 0) | (cross(Gc, Gb) <= 0)).sum())
        rec['grid_adjfail_in_Lambda'] = int((((cross(Ga, Gc) <= 0) | (cross(Gc, Gb) <= 0)) & lam).sum())
        # where J > 0: exits of the three rays (should all be the opposite edge cp when the adjacency signs are natural)
        allcp = 0
        idx = np.where(J > 0)[0]
        for k in idx:
            if abs(cross(Ga[k], Gb[k])) < 1e-12:
                continue
            xs_ = [exit_edge(P, Z[k], etan(Ga[k], Gb[k])), exit_edge(P, Z[k], etan(Ga[k], Gc[k])),
                   exit_edge(P, Z[k], etan(Gb[k], Gc[k]))]
            allcp += all(x == cp for x in xs_)
        rec['grid_Jpos_allcp'] = int(allcp)
        # largest value of g_c - max(g_a, g_b) on {J > 0}: how close the bad set comes to Lambda_c
        rec['bad_margin'] = float((vg[c] - np.maximum(vg[a], vg[b]))[J > 0].max()) if (J > 0).any() else None
        # the same with min(g_a, g_b) and with the opposite function g_c'
        rec['bad_margin_min'] = float((vg[c] - np.minimum(vg[a], vg[b]))[J > 0].max()) if (J > 0).any() else None
        rec['bad_margin_cp'] = float((vg[c] - vg[cp])[J > 0].max()) if (J > 0).any() else None
        res.append(rec)
    return res


def run(items, label, panels=60, q=8):
    keys = ['n_bc', 'Jpos_bc', 'hit_bc', 'n_ac', 'Jpos_ac', 'hit_ac', 'adjfail_bc', 'adjfail_ac', 'grid', 'grid_Jpos',
            'grid_Jpos_in_Lambda', 'grid_Lambda', 'grid_adjfail', 'grid_adjfail_in_Lambda', 'grid_Jpos_allcp']
    tot = {k: 0 for k in keys}
    tot['polys'] = 0
    worst = -np.inf
    worst_min = -np.inf
    worst_cp = -np.inf
    for name, (th, beta) in items:
        try:
            P = Poly(th, beta, panels=panels, q=q)
        except AssertionError:
            continue
        R = analyse(P)
        tot['polys'] += 1
        line = []
        for r in R:
            for k in keys:
                tot[k] += r.get(k, 0)
            if r['bad_margin'] is not None:
                worst = max(worst, r['bad_margin'])
                worst_min = max(worst_min, r['bad_margin_min'])
                worst_cp = max(worst_cp, r['bad_margin_cp'])
            line.append('c%d: bc %d/%d hit %d, ac %d/%d hit %d, grid J>0 %d (in Lambda %d of %d; allcp %d) margin %s adjfail %d' % (
                r['c'], r['Jpos_bc'], r['n_bc'], r['hit_bc'], r['Jpos_ac'], r['n_ac'], r['hit_ac'], r['grid_Jpos'],
                r['grid_Jpos_in_Lambda'], r['grid_Lambda'], r['grid_Jpos_allcp'],
                None if r['bad_margin'] is None else round(r['bad_margin'], 4), r['grid_adjfail']))
        print('%-24s ang/pi=%s  %s' % (name, np.round(1 - P.beta, 3), ' || '.join(line)), flush=True)
    print('TOTAL %s %s worst margins on {J>0}: max(g_c - max(g_a,g_b)) = %.5f, max(g_c - min(g_a,g_b)) = %.5f, '
          'max(g_c - g_opposite) = %.5f' % (label, tot, worst, worst_min, worst_cp), flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    M = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    rng = np.random.default_rng(seed)
    print('# nb2_orient mode=%s seed=%d M=%d numpy %s python %s' % (mode, seed, M, np.__version__, sys.version.split()[0]))
    run(family(mode, rng, M), '%s seed%d' % (mode, seed))
