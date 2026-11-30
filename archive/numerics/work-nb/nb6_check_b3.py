"""NB6 (floats): check of Lemma B3 and Lemma O3(3) of the uniqueness paper at samples of the diagonal arcs.
B3: det(G_a, G_b) < 0 where the tangent ray leaves through L_c, > 0 where it leaves through L_c'.
O3(3): <G_c - G_a, e> = sign(det(G_a, G_b)) * J / |G_b - G_a|  (relative error reported)."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from nb1_rays import Poly, trace, family, cross, dot, exit_edge

rng = np.random.default_rng(int(sys.argv[1]))
tot = dict(shapes=0, samples=0, b3_fail=0, max_rel_err=0.0)
for name, (th, beta) in family(sys.argv[2], rng, int(sys.argv[3])):
    P = Poly(th, beta, panels=60, q=8)
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    tot['shapes'] += 1
    for (a, b) in ((0, 2), (1, 3)):
        c, cp = (a + 1) % 4, (b + 1) % 4
        z, par, param, G = trace(P, a, b, N=200, out=0.05)
        z = z[P.inside(z)]
        if len(z) < 8:
            continue
        dist = np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
        Ga, Gb, Gc = P.gradk(a, z), P.gradk(b, z), P.gradk(c, z)
        T = 1j * (Gb - Ga); T = T / np.abs(T)
        dphi = dot(Ga, T)
        keep = (dist > 0.03 * diam) & (np.abs(dphi) > 1e-3 * np.abs(dphi).max())
        e = np.where(dphi > 0, -T, T)
        for k in np.where(keep)[0]:
            ex = exit_edge(P, z[k], e[k])[0]
            d = cross(Ga[k], Gb[k])
            tot['samples'] += 1
            tot['b3_fail'] += not ((ex == c and d < 0) or (ex == cp and d > 0))
            J = cross(Ga[k] - Gc[k], Gb[k] - Gc[k])
            lhs = dot(Gc[k] - Ga[k], e[k])
            rhs = np.sign(d) * J / abs(Gb[k] - Ga[k])
            tot['max_rel_err'] = max(tot['max_rel_err'], abs(lhs - rhs) / (abs(lhs) + abs(rhs) + 1e-300))
print('# nb6_check_b3 seed=%s family=%s' % (sys.argv[1], sys.argv[2]))
print('TOTAL', tot)
