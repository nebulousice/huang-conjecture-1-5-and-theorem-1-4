"""K1 (floats, exploration only; no proof step rests on this).
Far-branch statistics on the diagonal arcs of convex quadrilaterals, for the uniqueness paper.
For each diagonal pair (a,b), c=a+1, c'=b+1 (ccw order a,c,b,c'), on the kept samples of A = S_ab cap Omega:
  far branch of c  = samples whose tangent ray (direction of decreasing phi) exits through L_c'.
Reported per family:
  ridge_far      : far-branch samples with h_c<=0 and h_c'<=0 (points of the a|b ridge beyond m)
  ridge_far_Jge0 : of these, J_c >= 0                      (statement (M) says 0)
  far_Jge0       : far-branch samples with J_c >= 0
  far_Jge0_bad   : of these, g_c >= g_c'                   (statement (K) on A says 0)
  maxK           : largest g_c - g_c' over far-branch samples with J_c >= 0
  dsign          : arcs on which g_c - g_c' changes sign more than once along A
  ties           : ties by (type, branch, maximal)
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import trace, family
from nb1_rays import cross, dot, exit_edge, analyse


def arc_stats(P, N=360):
    S = dict(ridge_far=0, ridge_far_Jge0=0, far=0, far_Jge0=0, far_Jge0_bad=0, maxK=-np.inf, dsign=0, arcs=0)
    for (a, b) in ((0, 2), (1, 3)):
        c, cp = (a + 1) % 4, (b + 1) % 4
        z, par, param, G = trace(P, a, b, N=N, out=0.05)
        ins = P.inside(z)
        idx = np.where(ins)[0]
        if len(idx) < 8:
            continue
        z = z[idx[0]:idx[-1] + 1]
        Gr = [P.gradk(m, z) for m in range(4)]
        val = [P.gk(m, z) for m in range(4)]
        T = 1j * (Gr[a] - Gr[b]); T = T / np.abs(T)
        dphi = dot(Gr[a], T)
        e = np.where(dphi > 0, -T, T)
        diam = np.abs(P.V[:, None] - P.V[None, :]).max()
        dist = np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
        keep = (dist > 0.03 * diam) & (np.abs(dphi) > 1e-3 * np.abs(dphi).max())
        if keep.sum() < 8:
            continue
        S['arcs'] += 1
        z, e = z[keep], e[keep]
        Gr = [g_[keep] for g_ in Gr]; val = [v_[keep] for v_ in val]
        ex = np.array([exit_edge(P, z[k], e[k])[0] for k in range(len(z))])
        d = val[c] - val[cp]
        sg = np.sign(d[np.abs(d) > 1e-9])
        if (np.diff(sg) != 0).sum() > 1:
            S['dsign'] += 1
        # triple with middle k: ccw order lo,k,hi
        for k, other in ((c, cp), (cp, c)):
            lo, hi = (k - 1) % 4, (k + 1) % 4
            J = cross(Gr[lo] - Gr[k], Gr[hi] - Gr[k])
            far = ex == other
            hk = val[k] - val[a]; ho = val[other] - val[a]
            S['far'] += int(far.sum())
            rid = far & (hk <= 0) & (ho <= 0)
            S['ridge_far'] += int(rid.sum())
            S['ridge_far_Jge0'] += int((rid & (J >= 0)).sum())
            jj = far & (J >= 0)
            S['far_Jge0'] += int(jj.sum())
            S['far_Jge0_bad'] += int((jj & (val[k] >= val[other])).sum())
            if jj.any():
                S['maxK'] = max(S['maxK'], float((val[k] - val[other])[jj].max()))
    return S


if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# k1_farbranch %s seed %d numpy %s python %s' % (mode, seed, np.__version__, sys.version.split()[0]))
    tot = None; ties = {}
    for name, (th, beta) in family(mode, rng, M):
        P = Poly(th, beta, panels=60, q=8)
        if P.closure > 1e-6:
            continue
        S = arc_stats(P)
        R = analyse(P)
        for t in R['ties']:
            key = (t['typ'], 'own' if t['own_branch'] else 'far', 'max' if t['maximal'] else 'nonmax')
            ties[key] = ties.get(key, 0) + 1
        if tot is None:
            tot = dict(S)
        else:
            for k_ in S:
                tot[k_] = max(tot[k_], S[k_]) if k_ == 'maxK' else tot[k_] + S[k_]
        if S['ridge_far_Jge0'] or S['far_Jge0_bad'] or S['dsign']:
            print('FLAG %s ang/pi=%s %s' % (name, np.round(1 - P.beta, 4), S), flush=True)
    print('TOTAL', tot)
    print('TIES', sorted(ties.items()))
