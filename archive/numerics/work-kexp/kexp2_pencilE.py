"""KEXP2 (floats, exploration only; no proof step rests on this).
Boundary test of the pencil condition (BZ^E_c) of the uniqueness paper on the domain E_c = {g_c' < g_c} in Omega.
The boundary of E_c is: the part of L_a from p_a to v^a, L_c, the part of L_b from v^b to p_b, and the arc
A' = S_cc' in Omega from p_b back to p_a (p_a, p_b the end points of A' on L_a, L_b).  On it
    u_mu = (1-mu) g_a + mu g_b - g_c,   mu in [0,1].
(BZ^E_c) holds (numerically) if for every sampled mu the cyclic sign sequence has at most two sign changes.
Samples closer to a vertex than UMIN*(edge length), and samples of A' closer to the boundary than
AMIN*(diameter), are not used.
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb', 'work-k'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import family, trace
from k2_exposure import top_point

UMIN = 0.02
AMIN = 0.02
NE = 220
MUS = np.linspace(0.0, 1.0, 201)
TOL = 1e-7


def edge_pts(P, m, u0, u1, n=NE):
    j = np.arange(n)
    u = 0.5 * (1 - np.cos(np.pi * (j + 0.5) / n))
    u = u[(u > UMIN) & (u < 1 - UMIN) & (u > u0) & (u < u1)]
    return P.V[m] + P.d[m] * P.len[m] * u


def changes(s):
    s = s[s != 0]
    if s.size == 0:
        return 0
    return int((s != np.roll(s, 1)).sum())


def bzE(P, c):
    a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    i, j = min(c, cp), max(c, cp)
    z, par, param, G = trace(P, i, j, N=360, out=0.05)
    idx = np.where(P.inside(z))[0]
    z = z[idx[0]:idx[-1] + 1]
    da = (np.conj(P.d[a]) * (z - P.V[a])).imag
    db = (np.conj(P.d[b]) * (z - P.V[b])).imag
    if da[0] < da[-1]:           # orient the arc from the L_b end to the L_a end
        z, da, db = z[::-1], da[::-1], db[::-1]
    pb, pa = z[0], z[-1]
    upa = (np.conj(P.d[a]) * (pa - P.V[a])).real / P.len[a]     # L_a runs from w^a (u=0) to v^a (u=1)
    upb = (np.conj(P.d[b]) * (pb - P.V[b])).real / P.len[b]     # L_b runs from v^b (u=0) to w^b (u=1)
    dmin = np.min([(np.conj(P.d[m]) * (z - P.V[m])).imag for m in range(4)], axis=0)
    zA = z[dmin > AMIN * diam]
    segs = [(edge_pts(P, a, upa, 1.0), a), (edge_pts(P, c, 0.0, 1.0), c), (edge_pts(P, b, 0.0, upb), b), (zA, -1)]
    ga, gb, gc = [], [], []
    for pts, lab in segs:
        for m, store in ((a, ga), (b, gb), (c, gc)):
            v = P.gk(m, pts) if pts.size else np.zeros(0)
            if lab == m:
                v = np.zeros(pts.size)
            store.append(v)
    ga, gb, gc = np.concatenate(ga), np.concatenate(gb), np.concatenate(gc)
    worst, bad = 0, []
    for mu in MUS:
        uu = (1 - mu) * ga + mu * gb - gc
        k = changes(np.sign(np.where(np.abs(uu) < 1e-10, 0.0, uu)))
        worst = max(worst, k)
        if k > 2:
            bad.append(mu)
    # ridge of {c,c'} on A': points where phi' = g_c exceeds max(g_a, g_b)
    nA = zA.size
    ridge = int(((gc[-nA:] > ga[-nA:]) & (gc[-nA:] > gb[-nA:])).sum()) if nA else 0
    return worst, bad, ridge, nA


if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# kexp2_pencilE %s seed %d numpy %s python %s UMIN %.3f AMIN %.3f NE %d' % (mode, seed, np.__version__, sys.version.split()[0], UMIN, AMIN, NE))
    C = dict(shapes=0, triples=0, exposed=0, bzE_exposed=0, nonexposed=0, bzE_nonexposed=0, skipped=0,
             exposed_with_ccp_ridge=0, bzE_exposed_no_ridge=0, exposed_no_ridge=0)
    for name, (th, beta) in family(mode, rng, M):
        P = Poly(th, beta, panels=60, q=8)
        if P.closure > 1e-6:
            continue
        C['shapes'] += 1
        top = {}
        for (a0, b0) in ((0, 2), (1, 3)):
            try:
                zt, kind = top_point(P, a0, b0)
                top[(a0, b0)] = ({m: P.gk(m, zt)[0] for m in range(4)}, kind)
            except Exception as ex:
                top[(a0, b0)] = None
        for c in range(4):
            a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
            pair = (min(a, b), max(a, b))
            if top[pair] is None:
                C['skipped'] += 1; continue
            v, kind = top[pair]
            margin = min(v[m] for m in range(4) if m != cp) - v[cp]
            exposed = margin > TOL
            try:
                worst, bad, ridge, nA = bzE(P, c)
            except Exception as ex:
                C['skipped'] += 1; print('SKIP', name, c, ex); continue
            ok = worst <= 2
            C['triples'] += 1
            if exposed:
                C['exposed'] += 1; C['bzE_exposed'] += int(ok)
                if ridge:
                    C['exposed_with_ccp_ridge'] += 1
                else:
                    C['exposed_no_ridge'] += 1; C['bzE_exposed_no_ridge'] += int(ok)
            else:
                C['nonexposed'] += 1; C['bzE_nonexposed'] += int(ok)
            if not ok:
                print('BZE-FAIL %s c=%d exposed=%s margin=%.3f ridge_cc\'=%d/%d worst=%d mu in [%.3f, %.3f] (%d values)'
                      % (name, c, exposed, margin, ridge, nA, worst, bad[0], bad[-1], len(bad)))
    print('TOTAL', C)
