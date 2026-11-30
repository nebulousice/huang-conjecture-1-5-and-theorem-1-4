"""KEXP5 (floats, exploration only; no proof step rests on this).
Pencil condition (BZ^U_c) on corner-cut domains U_f = Omega minus closed discs about the two far vertices
w^b = L_b ^ L_c' (radius f*min(|L_b|,|L_c'|)) and w^a = L_c' ^ L_a (radius f*min(|L_a|,|L_c'|)), f in FS.
For each triple the smallest f in FS is reported for which
  (i)  u_mu = (1-mu) g_a + mu g_b - g_c has at most two sign changes along the sampled boundary of U_f for all sampled mu, and
  (ii) g_b > g_a at all sampled points of the removed disc at w^b and g_a > g_b at all sampled points of the removed disc at w^a
       (then no tie of T_c lies in the removed discs).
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
NE = 220
NA = 60
FS = (0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.48)
MUS = np.linspace(0.0, 1.0, 201)
TOL = 1e-7


def changes(s):
    s = s[s != 0]
    return 0 if s.size == 0 else int((s != np.roll(s, 1)).sum())


def edge(P, m, u0, u1):
    j = np.arange(NE)
    u = 0.5 * (1 - np.cos(np.pi * (j + 0.5) / NE))
    u = u[(u > max(UMIN, u0)) & (u < min(1 - UMIN, u1))]
    return P.V[m] + P.d[m] * P.len[m] * u


def corner(P, vtx, d_in, d_out, r, full=False):
    """points of Omega near the vertex vtx (edge direction d_in arrives, d_out leaves): the arc of radius r from the
    incoming edge to the outgoing edge, or (full=True) a polar grid of the sector of radius r."""
    th = np.angle(-d_in / d_out) % (2 * np.pi)      # interior angle
    t = np.linspace(0.03, 0.97, NA)
    ang = np.angle(d_out) + (1 - t) * th
    if not full:
        return vtx + r * np.exp(1j * ang)
    rr = r * np.linspace(0.08, 1.0, 12)
    return (vtx + rr[:, None] * np.exp(1j * ang[None, ::3])).ravel()


def test(P, c, f):
    a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
    rb = f * min(P.len[b], P.len[cp]); ra = f * min(P.len[a], P.len[cp])
    wb, wa = P.V[cp], P.V[a]
    segs = [(edge(P, a, ra / P.len[a], 1.0), a), (edge(P, c, 0.0, 1.0), c), (edge(P, b, 0.0, 1 - rb / P.len[b]), b)]
    if f > 0:
        segs.append((corner(P, wb, P.d[b], P.d[cp], rb), -1))
    segs.append((edge(P, cp, rb / P.len[cp], 1 - ra / P.len[cp]), cp))
    if f > 0:
        segs.append((corner(P, wa, P.d[cp], P.d[a], ra), -1))
    G = {a: [], b: [], c: []}
    for pts, lab in segs:
        for m in (a, b, c):
            G[m].append(np.zeros(pts.size) if lab == m else P.gk(m, pts))
    ga, gb, gc = (np.concatenate(G[m]) for m in (a, b, c))
    worst = 0
    for mu in MUS:
        uu = (1 - mu) * ga + mu * gb - gc
        worst = max(worst, changes(np.sign(np.where(np.abs(uu) < 1e-10, 0.0, uu))))
    free = True
    if f > 0:
        zb = corner(P, wb, P.d[b], P.d[cp], rb, full=True)
        za = corner(P, wa, P.d[cp], P.d[a], ra, full=True)
        free = bool((P.gk(b, zb) > P.gk(a, zb)).all() and (P.gk(a, za) > P.gk(b, za)).all())
    return worst <= 2, free


if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# kexp5_cornercut %s seed %d numpy %s python %s FS %s' % (mode, seed, np.__version__, sys.version.split()[0], FS))
    keys = ('all', 'exposed', 'farmax')
    C = {k: dict(n=0, ok=0, hist={}) for k in keys}
    C['shapes'] = 0
    for name, (th, beta) in family(mode, rng, M):
        P = Poly(th, beta, panels=60, q=8)
        if P.closure > 1e-6:
            continue
        C['shapes'] += 1
        R = analyse(P)
        top = {}
        for (a0, b0) in ((0, 2), (1, 3)):
            try:
                zt, kind = top_point(P, a0, b0)
                top[(a0, b0)] = {m: P.gk(m, zt)[0] for m in range(4)}
            except Exception:
                top[(a0, b0)] = None
        for c in range(4):
            a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
            pair = (min(a, b), max(a, b))
            v = top[pair]
            exposed = (v is not None) and (min(v[m] for m in range(4) if m != cp) - v[cp] > TOL)
            fm = [t for t in R['ties'] if t['mid'] == c and tuple(t['pair']) == pair and (not t['own_branch']) and t['maximal']]
            best = None
            for f in FS:
                ok, free = test(P, c, f)
                if ok and free:
                    best = f; break
            cats = ['all'] + (['exposed'] if exposed else []) + (['farmax'] if fm else [])
            for k in cats:
                C[k]['n'] += 1; C[k]['ok'] += int(best is not None)
                C[k]['hist'][best] = C[k]['hist'].get(best, 0) + 1
            if best is None and (exposed or fm):
                print('CUT-FAIL %s c=%d exposed=%s farmax=%d' % (name, c, exposed, len(fm)))
    print('TOTAL', C)
