"""NB4 (floats, exploration only; no proof step rests on this).

Triple ties in random convex n-gons (n = 5, 6, ...), all triples {i, j, k}.
For every pair (i, j) the curve S_ij is traced inside the polygon, and the sign changes of g_k - g_i along it are
refined to ties.  Each tie is reported once (first pair that finds it) with
  signs   signs of the barycentric coordinates (l_i, l_j, l_k) of 0 in the triangle of the three gradients
          number of negative signs: 0 = 'min', 1 = 'death' (of the index with the negative sign), 2 = 'birth'
  hits    for each of the three pairs (p, q) with third index r: does the tangent ray of S_pq at the tie, in the
          direction of decreasing g_p = g_q, leave the polygon through L_r ?   (tangent-ray lemma: hit => l_r > 0)
  adj     for adjacent pairs (p, p+1): sign of det(G_p, G_{p+1})   (Lemma O1: > 0)
  consecutive  whether the triple is {c-1, c, c+1}
  maximal whether the common value is the maximum of all g_m
Also, along every traced curve: number of switches of the exit edge of the tangent ray, and whether the tangent-ray
inequality  d/ds (g_exit - phi) > 0  holds at all samples (samples closer to the boundary than 3% of the diameter
and samples where |phi'| is below 1e-3 of its maximum are discarded).
"""
import sys, os, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly, random_poly  # noqa: E402
from q1_sweep import trace, point_at  # noqa: E402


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


def analyse(P, N=260):
    n = P.n
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    ties, curves = [], []
    seen = []
    for i, j in itertools.combinations(range(n), 2):
        try:
            z, par, param, G = trace(P, i, j, N=N, out=0.02)
        except Exception:
            continue
        ins = P.inside(z)
        if ins.sum() < 6:
            continue
        idx = np.where(ins)[0]
        z, par = z[idx], par[idx]
        Gi, Gj = P.gradk(i, z), P.gradk(j, z)
        T = 1j * (Gi - Gj)
        T = T / np.abs(T)
        dphi = dot(Gi, T)
        e = np.where(dphi > 0, -T, T)
        dist = np.min([cross(P.d[m], z - P.V[m]) for m in range(n)], axis=0)
        keep = (dist > 0.03 * diam) & (np.abs(dphi) > 1e-3 * np.abs(dphi).max())
        if keep.sum() >= 6:
            zk, ek = z[keep], e[keep]
            ex = np.array([exit_edge(P, zk[q], ek[q]) for q in range(len(zk))])
            ok = True
            bad_edge = bool(np.any((ex == i) | (ex == j)))
            for m in set(ex.tolist()):
                sel = ex == m
                d = dot(P.gradk(m, zk[sel]) - Gi[keep][sel], ek[sel])
                ok &= bool(np.all(d > 0))
            # switches of the exit edge on the same side of m
            sd = np.sign(dphi[keep])
            sw = int(((np.diff(ex) != 0) & (np.diff(sd) == 0)).sum())
            curves.append(dict(pair=(i, j), n=int(keep.sum()), switches=sw, tr_ok=ok, bad_edge=bad_edge,
                               adjacent=((j - i) % n in (1, n - 1))))
        vi = P.gk(i, z)
        for k in range(n):
            if k in (i, j):
                continue
            h = P.gk(k, z) - vi
            for q in range(len(z) - 1):
                if idx[q + 1] != idx[q] + 1 or np.sign(h[q]) == np.sign(h[q + 1]) or h[q] == 0:
                    continue
                t0, t1, s0 = par[q], par[q + 1], np.sign(h[q])
                for _ in range(40):
                    tm = 0.5 * (t0 + t1)
                    zm = point_at(P, i, j, param, tm)
                    if np.sign(P.gk(k, zm)[0] - P.gk(i, zm)[0]) == s0:
                        t0 = tm
                    else:
                        t1 = tm
                zt = point_at(P, i, j, param, 0.5 * (t0 + t1))
                if not P.inside(zt)[0]:
                    continue
                tri = tuple(sorted((i, j, k)))
                if any(tr == tri and abs(zz - zt) < 1e-6 * diam for tr, zz in seen):
                    continue
                seen.append((tri, zt))
                p, q_, r = tri
                Gs = {m: P.gradk(m, zt)[0] for m in tri}
                A = np.array([[Gs[p].real, Gs[q_].real, Gs[r].real], [Gs[p].imag, Gs[q_].imag, Gs[r].imag], [1, 1, 1.0]])
                lam = np.linalg.solve(A, [0, 0, 1.0])
                sg = tuple(int(np.sign(x)) for x in lam)
                hits = {}
                adj = []
                for (u, v, w_) in ((p, q_, r), (p, r, q_), (q_, r, p)):
                    hits[w_] = bool(exit_edge(P, zt, etan(Gs[u], Gs[v])) == w_)
                    if (v - u) % n == 1:
                        adj.append(float(np.sign(cross(Gs[u], Gs[v]))))
                    elif (u - v) % n == 1:
                        adj.append(float(np.sign(cross(Gs[v], Gs[u]))))
                common = P.gk(p, zt)[0]
                allv = [P.gk(m, zt)[0] for m in range(n)]
                consecutive = any(set(tri) == {(c - 1) % n, c, (c + 1) % n} for c in range(n))
                ties.append(dict(tri=tri, signs=sg, nneg=sum(1 for s in sg if s < 0),
                                 hits=tuple(hits[m] for m in tri), adj=adj, consecutive=consecutive,
                                 maximal=bool(max(allv) <= common + 1e-8), dist=float(np.min(
                                     [cross(P.d[m], zt - P.V[m]) for m in range(n)]) / diam)))
    return ties, curves


def run(n, seed, M):
    rng = np.random.default_rng(seed)
    tot = dict(polys=0, curves=0, curve_switch_adjacent=0, curve_switch_nonadjacent=0, tr_fail=0, exit_own_edge=0,
               ties=0, maximal=0, min=0, death=0, BIRTH=0, adj_fail=0, cons_ties=0, cons_death_outer=0,
               hit_implies_pos_fail=0, lpos=0, lpos_hit=0, ties_two_pos_certified=0, multi=0)
    for t in range(M):
        P = random_poly(n, rng, bmin=0.08, panels=50, q=8)
        ties, curves = analyse(P)
        tot['polys'] += 1
        for c in curves:
            tot['curves'] += 1
            tot['curve_switch_adjacent' if c['adjacent'] else 'curve_switch_nonadjacent'] += (c['switches'] > 0)
            tot['tr_fail'] += (not c['tr_ok'])
            tot['exit_own_edge'] += c['bad_edge']
        cnt = {}
        flags = []
        for T in ties:
            if T['dist'] < 0.02:
                continue
            tot['ties'] += 1
            tot['maximal'] += T['maximal']
            tot[('min', 'death', 'BIRTH')[T['nneg']]] += 1
            tot['adj_fail'] += sum(1 for a in T['adj'] if a <= 0)
            cnt[T['tri']] = cnt.get(T['tri'], 0) + 1
            certified = 0
            for s, h in zip(T['signs'], T['hits']):
                tot['lpos'] += (s > 0)
                tot['lpos_hit'] += (s > 0 and h)
                tot['hit_implies_pos_fail'] += (h and s <= 0)
                certified += (h and s > 0)
            tot['ties_two_pos_certified'] += (certified >= 2)
            if T['consecutive']:
                tot['cons_ties'] += 1
                # the middle index is the one adjacent to both others
                p, q_, r = T['tri']
                mid = [m for m in T['tri'] if all((m - o) % n in (1, n - 1) for o in T['tri'] if o != m)]
                if T['nneg'] == 1 and mid:
                    neg = T['tri'][[s < 0 for s in T['signs']].index(True)]
                    tot['cons_death_outer'] += (neg != mid[0])
            if T['nneg'] == 2:
                flags.append('BIRTH %s' % T)
        tot['multi'] += sum(1 for v in cnt.values() if v > 1)
        print('n=%d poly%d ang/pi=%s ties=%d %s' % (n, t, np.round(1 - P.beta, 3), len(ties), ' | '.join(flags)), flush=True)
    print('TOTAL n=%d seed=%d %s' % (n, seed, tot), flush=True)


if __name__ == '__main__':
    n, seed, M = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    print('# nb4_general n=%d seed=%d M=%d numpy %s python %s' % (n, seed, M, np.__version__, sys.version.split()[0]))
    run(n, seed, M)
