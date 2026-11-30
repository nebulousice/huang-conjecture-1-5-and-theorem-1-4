"""NB1 (floats, exploration only; no proof step rests on this).

Tangent-ray test on the diagonal arcs A_d = S_{d-1,d+1} cap Omega of convex quadrilaterals.
Engine: ../work/sk.py ; tracing and families: ../work-quad/q1_sweep.py.  Edges 0..3, E_m from V_m to V_{m+1}.

For the diagonal pair (a, b), c = a+1 is the edge between them, c' = b+1 the opposite one.
Along the traced arc the script records
  e        unit tangent in the direction of decreasing phi = g_a = g_b
  exit     edge through which the ray z + s e leaves the quadrilateral        (theory: c or c', constant per branch)
  dh_k     d/ds (g_k - phi) along e for k = exit                              (theory: > 0)
  bad      the branch on which e points to c' is 'bad' for c; there  dh_c  and  G_c.e  are recorded
  curv     sign changes of the curvature of the arc
At every zero of h_c = g_c - phi and of h_c' on the arc: barycentric signs (l_lo, l_hi, l_mid) of 0 in the triangle of
the three gradients, the orientation, the exit edges of the three tangent rays e_ab, e_ac, e_bc, and the type
  min (+,+,+)   death of the middle (+,+,-)   birth of the middle (-,-,+)   other.
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly, pair_geometry  # noqa: E402
from q1_sweep import trace, point_at, family  # noqa: E402


def cross(u, v):
    return (np.conj(u) * v).imag


def dot(u, v):
    return (np.conj(u) * v).real


def exit_edge(P, z, e):
    """edge through which the ray z + s e (z inside) leaves, the fraction along that edge, the ray length"""
    best, sb = -1, np.inf
    for m in range(P.n):
        den = cross(P.d[m], e)
        if den < 0:
            s = cross(P.d[m], z - P.V[m]) / (-den)
            if s < sb:
                best, sb = m, s
    q = z + sb * e
    frac = dot(P.d[best], q - P.V[best]) / P.len[best]
    return best, float(frac), float(sb)


def bary(Ga, Gb, Gc):
    """barycentric coordinates of 0 with respect to the triangle (Ga, Gb, Gc), and its orientation sign"""
    A = np.array([[Ga.real, Gb.real, Gc.real], [Ga.imag, Gb.imag, Gc.imag], [1.0, 1.0, 1.0]])
    lam = np.linalg.solve(A, [0.0, 0.0, 1.0])
    orient = np.sign(cross(Gb - Ga, Gc - Ga))
    return lam, orient


def etan(Gi, Gj):
    """unit tangent of S_ij in the direction of decreasing phi"""
    T = 1j * (Gi - Gj)
    T = T / abs(T)
    return -T if dot(Gi, T) > 0 else T


def analyse(P, N=360):
    out = dict(arcs=[], ties=[])
    for (a, b) in ((0, 2), (1, 3)):
        c, cp = (a + 1) % 4, (b + 1) % 4
        z, par, param, G = trace(P, a, b, N=N, out=0.05)
        ins = P.inside(z)
        idx = np.where(ins)[0]
        if len(idx) < 8:
            continue
        idx = np.arange(idx[0], idx[-1] + 1)
        z = z[idx]
        par = par[idx]
        Gr = [P.gradk(m, z) for m in range(4)]
        val = [P.gk(m, z) for m in range(4)]
        phi = val[a]
        T = 1j * (Gr[a] - Gr[b])
        T = T / np.abs(T)
        step = np.gradient(z)
        T = np.where(dot(T, step) < 0, -T, T)          # oriented along increasing index
        dphi = dot(Gr[a], T)
        e = np.where(dphi > 0, -T, T)
        # keep only samples away from the boundary (the quadrature of the potential is inaccurate close to it)
        # and away from the critical point m of phi (where e is not defined)
        diam = np.abs(P.V[:, None] - P.V[None, :]).max()
        dist = np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
        keep = (dist > 0.03 * diam) & (np.abs(dphi) > 1e-3 * np.abs(dphi).max())
        if keep.sum() < 8:
            continue
        z, par, T, dphi, e, phi = z[keep], par[keep], T[keep], dphi[keep], e[keep], phi[keep]
        Gr = [g_[keep] for g_ in Gr]
        val = [v_[keep] for v_ in val]
        ex = np.array([exit_edge(P, z[k], e[k])[0] for k in range(len(z))])
        bx = np.array([exit_edge(P, z[k], -e[k])[0] for k in range(len(z))])
        dh = {k: dot(Gr[k] - Gr[a], e) for k in (c, cp)}
        ang = np.unwrap(np.angle(T))
        curv = np.diff(ang)
        cs = np.sign(curv[np.abs(curv) > 1e-7])
        ncurv = int((np.diff(cs) != 0).sum()) if len(cs) > 1 else 0
        nsw = int((np.diff(ex) != 0).sum())
        msign = int((np.diff(np.sign(dphi)) != 0).sum())   # 1 iff m lies on the (kept part of the) arc
        ok_edges = bool(np.all((ex == c) | (ex == cp)))
        tr_ok = bool(np.all(np.where(ex == c, dh[c], dh[cp]) > 0))
        rec = dict(pair=(a, b), case=('parallel' if G['parallel'] else ('case3' if G['delta'] < np.pi / 2 else 'case4')),
                   m_on_arc=msign, exit_switch=nsw, exit_ok=ok_edges, tr_ok=tr_ok, curv_changes=ncurv)
        for k, other in ((c, cp), (cp, c)):
            bad = ex == other
            h = val[k] - phi
            rec['bad_%d' % k] = dict(npts=int(bad.sum()), back_own=int((bx[bad] == k).sum()),
                                     dh_pos=int((dh[k][bad] > 0).sum()),
                                     Gke_pos=int((dot(Gr[k], e)[bad] > 0).sum()),
                                     dh_pos_at_hpos=int(((dh[k] > 0) & (h > 0) & bad).sum()))
            for q in range(len(z) - 1):
                if np.sign(h[q]) == np.sign(h[q + 1]) or h[q] == 0:
                    continue
                t0, t1, s0 = par[q], par[q + 1], np.sign(h[q])
                for _ in range(45):
                    tm = 0.5 * (t0 + t1)
                    zm = point_at(P, a, b, param, tm)
                    if np.sign(P.gk(k, zm)[0] - P.gk(a, zm)[0]) == s0:
                        t0 = tm
                    else:
                        t1 = tm
                zt = point_at(P, a, b, param, 0.5 * (t0 + t1))
                if not P.inside(zt)[0]:
                    continue
                lo, hi = (k - 1) % 4, (k + 1) % 4          # ccw order lo, k, hi
                Glo, Ghi, Gk = P.gradk(lo, zt)[0], P.gradk(hi, zt)[0], P.gradk(k, zt)[0]
                lam, orient = bary(Glo, Ghi, Gk)
                sg = tuple(int(np.sign(x)) for x in lam)
                typ = {(1, 1, 1): 'min', (1, 1, -1): 'death_mid', (-1, -1, 1): 'BIRTH_mid'}.get(sg, 'OTHER')
                e_ab, e_ac, e_bc = etan(Glo, Ghi), etan(Glo, Gk), etan(Ghi, Gk)
                x_ab, x_ac, x_bc = exit_edge(P, zt, e_ab), exit_edge(P, zt, e_ac), exit_edge(P, zt, e_bc)
                common = P.gk(a, zt)[0]
                out['ties'].append(dict(mid=k, lo=lo, hi=hi, z=complex(zt), lam=sg, orient=int(orient), typ=typ,
                                        own_branch=bool(x_ab[0] == k), x_ab=x_ab[0], x_ac=x_ac[0], x_bc=x_bc[0],
                                        f_ac=x_ac[1], f_bc=x_bc[1],
                                        hit_ac=bool(x_ac[0] == hi), hit_bc=bool(x_bc[0] == lo),
                                        adj_lo=float(np.sign(cross(Glo, Gk))), adj_hi=float(np.sign(cross(Gk, Ghi))),
                                        maximal=bool(P.gk(other, zt)[0] <= common + 1e-9),
                                        level=float(common), pair=(a, b)))
        out['arcs'].append(rec)
    return out


def run(items, label, panels=60, q=8, N=360):
    tot = dict(polys=0, arcs=0, exit_switch=0, exit_bad_edge=0, tr_fail=0, curv_changes=0, m_on_arc=0,
               bad_pts=0, bad_back_own=0, bad_dh_pos=0, bad_Gke_pos=0, bad_dh_pos_at_hpos=0,
               ties=0, min=0, death_mid=0, BIRTH_mid=0, OTHER=0, tie_own_branch=0, tie_bad_branch=0,
               bad_tie_hit_both=0, bad_tie_hit_one=0, bad_tie_hit_none=0, adj_fail=0, maxties=0, multi=0)
    for name, (th, beta) in items:
        try:
            P = Poly(th, beta, panels=panels, q=q)
        except AssertionError:
            continue
        R = analyse(P, N=N)
        tot['polys'] += 1
        flags = []
        for r in R['arcs']:
            tot['arcs'] += 1
            tot['exit_switch'] += (r['exit_switch'] > r['m_on_arc'])
            tot['exit_bad_edge'] += (not r['exit_ok'])
            tot['tr_fail'] += (not r['tr_ok'])
            tot['curv_changes'] += (r['curv_changes'] > 0)
            tot['m_on_arc'] += r['m_on_arc']
            for k in ((r['pair'][0] + 1) % 4, (r['pair'][1] + 1) % 4):
                bd = r['bad_%d' % k]
                tot['bad_pts'] += bd['npts']
                tot['bad_back_own'] += bd['back_own']
                tot['bad_dh_pos'] += bd['dh_pos']
                tot['bad_Gke_pos'] += bd['Gke_pos']
                tot['bad_dh_pos_at_hpos'] += bd['dh_pos_at_hpos']
            if r['exit_switch'] > r['m_on_arc'] or not r['exit_ok'] or not r['tr_ok']:
                flags.append('ARC%s sw=%d m=%d ok=%s tr=%s' % (r['pair'], r['exit_switch'], r['m_on_arc'],
                                                               r['exit_ok'], r['tr_ok']))
        cnt = {}
        for t in R['ties']:
            tot['ties'] += 1
            tot[t['typ']] += 1
            tot['maxties'] += t['maximal']
            cnt[t['mid']] = cnt.get(t['mid'], 0) + 1
            if t['adj_lo'] <= 0 or t['adj_hi'] <= 0:
                tot['adj_fail'] += 1
            if t['own_branch']:
                tot['tie_own_branch'] += 1
            else:
                tot['tie_bad_branch'] += 1
                hb = int(t['hit_ac']) + int(t['hit_bc'])
                tot[('bad_tie_hit_none', 'bad_tie_hit_one', 'bad_tie_hit_both')[hb]] += 1
            if t['typ'] in ('BIRTH_mid', 'OTHER'):
                flags.append('TIE %s' % t)
        if any(v > 1 for v in cnt.values()):
            tot['multi'] += 1
            flags.append('MULTI %s' % cnt)
        ang = np.round((1 - P.beta), 3)
        print('%-26s ang/pi=%s arcs=%s ties=%s %s' % (
            name, ang,
            [(r['pair'], r['case'], 'm' if r['m_on_arc'] else '-', 'curv%d' % r['curv_changes']) for r in R['arcs']],
            [(t['mid'], t['typ'], 'own' if t['own_branch'] else 'bad', 'x_ac=%d(%.2f)' % (t['x_ac'], t['f_ac']),
              'x_bc=%d(%.2f)' % (t['x_bc'], t['f_bc']), 'max' if t['maximal'] else 'non') for t in R['ties']],
            ' | '.join(flags)), flush=True)
    print('TOTAL %s %s' % (label, tot), flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    M = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    rng = np.random.default_rng(seed)
    print('# nb1_rays mode=%s seed=%d M=%d numpy %s python %s' % (mode, seed, M, np.__version__, sys.version.split()[0]))
    run(family(mode, rng, M), '%s seed%d' % (mode, seed))
