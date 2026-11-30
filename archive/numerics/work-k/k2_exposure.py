"""K2 (floats, exploration only; no proof step rests on this).
Numerical check of Proposition S of the uniqueness paper (exposure criterion) and of the lens inequality in its proof.
For each diagonal pair (a,b), c=a+1, c'=b+1, the top point z_top of phi on the closed arc is located
(m by bisection on the sign of d phi/ds if m lies on the traced arc inside Omega, else the end with larger phi).
A triple with middle k (opposite edge o) is EXPOSED if g_o(z_top) < min of the other three values at z_top
(numerically: by more than TOL = 1e-7; |g_k - g_o| <= TOL at z_top is counted as 'balanced').
Proposition S: a tie of the triple of k on the far branch can be maximal only if the triple is exposed.
Lens inequality: if the triple of k has a tie z1 on its own branch and a tie on the far branch, and m is on the arc,
then level(z2) < g_k(m) < level(z1), z2 the highest far-branch tie.
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import trace, family, point_at
from nb1_rays import cross, dot, analyse

TOL = 1e-7


def top_point(P, a, b, N=360):
    z, par, param, G = trace(P, a, b, N=N, out=0.05)
    ins = P.inside(z)
    idx = np.where(ins)[0]
    z, par = z[idx[0]:idx[-1] + 1], par[idx[0]:idx[-1] + 1]
    Ga, Gb = P.gradk(a, z), P.gradk(b, z)
    T = 1j * (Ga - Gb); T = T / np.abs(T)
    step = np.gradient(z)
    T = np.where(dot(T, step) < 0, -T, T)
    dphi = dot(Ga, T)
    # among all sign changes of d phi/ds the one with the largest phi is taken: close to the ends of the arc the
    # quadrature of the potential is inaccurate and can produce spurious sign changes (cf. nb1_rays.py), but the
    # true critical point m is the strict maximum of phi on the arc (Fact 2.11(1) of the uniqueness paper)
    phi = P.gk(a, z)
    sc = np.where(np.sign(dphi[:-1]) * np.sign(dphi[1:]) < 0)[0]
    if len(sc) == 0:
        k = 0 if phi[0] > phi[-1] else len(z) - 1
        return z[k], 'end'
    sc = sc[[int(np.argmax(phi[sc]))]]
    q = sc[0]
    t0, t1 = par[q], par[q + 1]
    s0 = np.sign(dphi[q])
    for _ in range(40):
        tm = 0.5 * (t0 + t1)
        zm = point_at(P, a, b, param, tm)
        zp = point_at(P, a, b, param, tm + 1e-6 * (par[-1] - par[0]))
        d = (P.gk(a, zp)[0] - P.gk(a, zm)[0])
        if np.sign(d) == s0:
            t0 = tm
        else:
            t1 = tm
    return point_at(P, a, b, param, 0.5 * (t0 + t1)), 'm'


if __name__ == '__main__':
    mode = sys.argv[1]; seed = int(sys.argv[2]); M = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# k2_exposure %s seed %d numpy %s python %s' % (mode, seed, np.__version__, sys.version.split()[0]))
    C = dict(shapes=0, triples=0, exposed=0, balanced=0, shapes_exposed={0: 0, 1: 0, 2: 0, 3: 0, 4: 0}, far_max=0, far_max_exposed=0,
             far_max_notexposed=0, far_nonmax=0, lens_cases=0, lens_ok=0, min_margin=np.inf, births=0)
    for name, (th, beta) in family(mode, rng, M):
        P = Poly(th, beta, panels=60, q=8)
        if P.closure > 1e-6:
            continue
        C['shapes'] += 1
        R = analyse(P)
        nexp = 0
        for (a, b) in ((0, 2), (1, 3)):
            c, cp = (a + 1) % 4, (b + 1) % 4
            try:
                zt, kind = top_point(P, a, b)
            except Exception as ex:
                print('SKIP', name, (a, b), ex); continue
            v = {m: P.gk(m, zt)[0] for m in range(4)}
            for k, o in ((c, cp), (cp, c)):
                C['triples'] += 1
                rest = min(v[m] for m in range(4) if m != o)
                margin = rest - v[o]            # > 0 iff exposed
                exposed = margin > TOL
                C['balanced'] += int(abs(v[k] - v[o]) <= TOL)
                nexp += int(exposed)
                C['exposed'] += int(exposed)
                ties = [t for t in R['ties'] if t['mid'] == k and tuple(t['pair']) == (a, b)]
                own = [t for t in ties if t['own_branch']]
                far = sorted([t for t in ties if not t['own_branch']], key=lambda t: -t['level'])
                for t in far:
                    if t['typ'] == 'BIRTH_mid':
                        C['births'] += 1
                    if t['maximal']:
                        C['far_max'] += 1
                        if exposed:
                            C['far_max_exposed'] += 1
                            C['min_margin'] = min(C['min_margin'], margin)
                        else:
                            C['far_max_notexposed'] += 1
                            print('VIOLATION-S %s pair %s mid %d kind %s margin %.3e tie %s' % (name, (a, b), k, kind, margin, t['z']))
                    else:
                        C['far_nonmax'] += 1
                if kind == 'm' and own and far:
                    C['lens_cases'] += 1
                    ok = far[0]['level'] < v[k] < own[0]['level']
                    C['lens_ok'] += int(ok)
                    if not ok:
                        print('VIOLATION-LENS %s pair %s mid %d: z2 %.6f g_k(m) %.6f z1 %.6f' % (name, (a, b), k, far[0]['level'], v[k], own[0]['level']))
        C['shapes_exposed'][nexp] += 1
    print('TOTAL', C)
