"""KEXP4 (floats, exploration only): where on the boundary do the extra sign changes of u_mu occur?
For named shapes and edge index c, prints for a few mu the sign changes of u_mu = (1-mu) g_a + mu g_b - g_c along
the boundary as (edge role, parameter along the edge in [0,1], sign after), and the ties of T_c found by nb1_rays.analyse."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb', 'work-k'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly
from q1_sweep import family
from nb1_rays import analyse
from kexp1_pencil import boundary, UMIN, NE

CASES = {('trapezoid', 303, 30): [('trap12', 2), ('trap12', 1)],
         ('isosceles', 0, 30): [('iso b=0.26 s=0.96', 0), ('iso b=0.20 s=0.96', 0)],
         ('random', 301, 36): [('rand8', 0), ('rand18', 3), ('rand22', 3)]}
for (mode, seed, M), want in CASES.items():
    rng = np.random.default_rng(seed)
    items = dict(family(mode, rng, M))
    for name, c in want:
        th, beta = items[name]
        P = Poly(th, beta, panels=60, q=8)
        a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
        role = {a: 'a', b: 'b', c: 'c', cp: "c'"}
        pts, lab = boundary(P)
        j = np.arange(NE); u = 0.5 * (1 - np.cos(np.pi * (j + 0.5) / NE)); u = u[(u > UMIN) & (u < 1 - UMIN)]
        upar = np.tile(u, 4)
        gv = {}
        for m in (a, b, c):
            v = P.gk(m, pts); v[lab == m] = 0.0; gv[m] = v
        print('CASE %s c=%d  vertices %s  edge lengths %s' % (name, c, np.round(P.V, 3), np.round(P.len, 3)))
        print('   edge order along the boundary: ' + ' -> '.join(role[m] for m in range(4)) + '   (each edge from u=0 to u=1, counter-clockwise)')
        R = analyse(P)
        for t in R['ties']:
            if t['mid'] == c:
                print('   tie z=%.4f%+.4fi level %.4f typ %s own_branch %s maximal %s' % (t['z'].real, t['z'].imag, t['level'], t['typ'], t['own_branch'], t['maximal']))
        for mu in np.linspace(0.05, 0.95, 19):
            uu = (1 - mu) * gv[a] + mu * gv[b] - gv[c]
            s = np.sign(uu)
            ch = np.where(s != np.roll(s, 1))[0]
            if len(ch) > 2:
                print('   mu=%.2f: %d changes: ' % (mu, len(ch)) + '; '.join('%s u=%.3f ->%+d (|u_mu| nearby max %.2e)' % (role[lab[k]], upar[k], int(s[k]), np.abs(uu[max(k-3,0):k+4]).max()) for k in ch))
