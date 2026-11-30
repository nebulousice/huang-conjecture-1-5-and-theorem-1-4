"""KEXP1 (floats, exploration only; no proof step rests on this).
Boundary test of the pencil condition (BZ_c) of the uniqueness paper.
For an edge index c (a=c-1, b=c+1, c'=c+2) and mu in [0,1]:
    u_mu = (1-mu) g_a + mu g_b - g_c      on the boundary of the quadrilateral.
(BZ_c) holds (numerically) if for every sampled mu the cyclic sequence of signs of u_mu along the sampled
boundary has at most two sign changes.  Samples closer to a vertex than UMIN * (edge length) are not used.
Also recorded: whether T_c is exposed (top point as in work-k/k2_exposure.py), and the ties of T_c found by
work-nb/nb1_rays.analyse (number, type, maximal far-branch ties).
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb', 'work-k'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import family
from nb1_rays import analyse
from k2_exposure import top_point

UMIN = 0.02
NE = 220          # samples per edge
MUS = np.linspace(0.0, 1.0, 201)
TOL = 1e-7


def boundary(P):
    j = np.arange(NE)
    u = 0.5 * (1 - np.cos(np.pi * (j + 0.5) / NE))
    u = u[(u > UMIN) & (u < 1 - UMIN)]
    pts, lab = [], []
    for m in range(4):
        pts.append(P.V[m] + P.d[m] * P.len[m] * u)
        lab.append(np.full(u.size, m))
    return np.concatenate(pts), np.concatenate(lab)


def changes(s):
    s = s[s != 0]
    if s.size == 0:
        return 0
    return int((s != np.roll(s, 1)).sum())


def bz(P, pts, lab, gv, c):
    a, b = (c - 1) % 4, (c + 1) % 4
    ga, gb, gc = gv[a], gv[b], gv[c]
    worst, bad = 0, []
    for mu in MUS:
        uu = (1 - mu) * ga + mu * gb - gc
        s = np.sign(np.where(np.abs(uu) < 1e-10, 0.0, uu))
        k = changes(s)
        worst = max(worst, k)
        if k > 2:
            bad.append(mu)
    # winding number of Phi = (g_a-g_c, g_b-g_c) along the sampled boundary
    ang = np.unwrap(np.angle((ga - gc) + 1j * (gb - gc)))
    tot = ang[-1] - ang[0] + np.angle(np.exp(1j * (ang[0] - ang[-1])))
    wind = int(np.rint(tot / (2 * np.pi)))
    return worst, bad, wind


if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# kexp1_pencil %s seed %d numpy %s python %s UMIN %.3f NE %d' % (mode, seed, np.__version__, sys.version.split()[0], UMIN, NE))
    C = dict(shapes=0, triples=0, exposed=0, bz_exposed=0, bz_nonexposed=0, nonexposed=0, farmax=0, bz_farmax=0,
             wind={-1: 0, 0: 0}, bz_by_wind={-1: 0, 0: 0}, ties_hist={})
    for name, (th, beta) in family(mode, rng, M):
        P = Poly(th, beta, panels=60, q=8)
        if P.closure > 1e-6:
            continue
        C['shapes'] += 1
        pts, lab = boundary(P)
        gv = {}
        for m in range(4):
            v = P.gk(m, pts)
            v[lab == m] = 0.0
            gv[m] = v
        R = analyse(P)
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
            worst, bad, wind = bz(P, pts, lab, gv, c)
            ok = worst <= 2
            C['triples'] += 1
            C['wind'][wind] = C['wind'].get(wind, 0) + 1
            C['bz_by_wind'][wind] = C['bz_by_wind'].get(wind, 0) + int(ok)
            exposed = None
            margin = np.nan
            if top[pair] is not None:
                v, kind = top[pair]
                margin = min(v[m] for m in range(4) if m != cp) - v[cp]
                exposed = margin > TOL
            ties = [t for t in R['ties'] if t['mid'] == c and tuple(t['pair']) == pair]
            nt = len(ties)
            C['ties_hist'][nt] = C['ties_hist'].get(nt, 0) + 1
            fm = [t for t in ties if (not t['own_branch']) and t['maximal']]
            if fm:
                C['farmax'] += 1
                C['bz_farmax'] += int(ok)
            if exposed:
                C['exposed'] += 1
                C['bz_exposed'] += int(ok)
            else:
                C['nonexposed'] += 1
                C['bz_nonexposed'] += int(ok)
            if not ok:
                print('BZ-FAIL %s c=%d exposed=%s margin=%.3f wind=%d ties=%d farmax=%d worst=%d mu in [%.3f, %.3f] (%d values)'
                      % (name, c, exposed, margin, wind, nt, len(fm), worst, bad[0], bad[-1], len(bad)))
    print('TOTAL', C)
