"""KEXP6 (floats, exploration only): rectangles near the aspect ratio at which the tie of T_c leaves through p_c'.
For each rectangle and each edge index c: edge lengths |L_c|, |L_a|; h_c(p_c') = (g_c - g_a) at the midpoint of L_c'
(negative: the tie of T_c on the midline is inside; positive: no tie); r = g_c(w^a)/g_b(w^a);
winding number of Phi_c on the boundary; largest number of sign changes of u_mu on the boundary over mu."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb', 'work-k'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import quad_from
from kexp1_pencil import boundary, bz

print('# kexp6_rect numpy %s python %s' % (np.__version__, sys.version.split()[0]))
print('# s  c  |L_c|/|L_a|  h_c(p_c\')  r=g_c(w^a)/g_b(w^a)  wind  worst  mu-range of failure')
for s in np.linspace(0.30, 0.70, 21):
    r = quad_from(np.array([0.5, 0.5, 0.5, 0.5]), s)
    if r is None:
        continue
    P = Poly(r[0], r[1], panels=60, q=8)
    if P.closure > 1e-6:
        continue
    pts, lab = boundary(P)
    gv = {}
    for m in range(4):
        v = P.gk(m, pts); v[lab == m] = 0.0; gv[m] = v
    for c in (0, 1):
        a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
        mid = P.V[cp] + 0.5 * P.len[cp] * P.d[cp]
        hc = P.gk(c, mid)[0] - P.gk(a, mid)[0]
        wa = P.V[a]
        rr = P.gk(c, wa)[0] / P.gk(b, wa)[0]
        worst, bad, wind = bz(P, pts, lab, gv, c)
        print('%.3f  %d  %.4f  %+.4f  %.4f  %d  %d  %s' % (s, c, P.len[c] / P.len[a], hc, rr, wind, worst,
              ('[%.3f, %.3f]' % (bad[0], bad[-1])) if bad else '-'))
