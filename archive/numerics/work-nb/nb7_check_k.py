"""NB7 (floats, exploration only): statement (K) of the uniqueness paper section 7.1 in the regime where the margin is smallest.
For the shapes of nb3 that had samples with J >= 0 on an adjacent coincidence curve, recompute those samples and a
fine grid, and report the largest value of g_c - g_c' (c' the opposite edge) over the points with J >= 0.
(K) says that this value is negative."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly
from q1_sweep import trace
from nb3_stress import fam, cross

WANT = {('nearpi', 71): ['nearpi6', 'nearpi19', 'nearpi28', 'nearpi31', 'nearpi32', 'nearpi35'],
        ('random', 74): ['random14', 'random24']}
tot = dict(shapes=0, curve_pts_Jge0=0, grid_pts=0, grid_Jgt0=0)
worst_curve, worst_grid = -np.inf, -np.inf
print('# nb7_check_k numpy %s python %s' % (np.__version__, sys.version.split()[0]))
for (mode, seed), names in WANT.items():
    for name, (th, beta) in fam(mode, np.random.default_rng(seed), 40 if mode == 'nearpi' else 30):
        if name not in names:
            continue
        P = Poly(th, beta, panels=80, q=8)
        diam = np.abs(P.V[:, None] - P.V[None, :]).max()
        dist = lambda z: np.min([cross(P.d[m], z - P.V[m]) for m in range(4)], axis=0)
        tot['shapes'] += 1
        line = []
        xs = np.linspace(P.V.real.min(), P.V.real.max(), 90)
        ys = np.linspace(P.V.imag.min(), P.V.imag.max(), 90)
        Z = (xs[None, :] + 1j * ys[:, None]).ravel()
        Z = Z[dist(Z) > 0.01 * diam]
        Gg = [P.gradk(m, Z) for m in range(4)]
        vg = [P.gk(m, Z) for m in range(4)]
        for c in range(4):
            a, b, cp = (c - 1) % 4, (c + 1) % 4, (c + 2) % 4
            J = cross(Gg[a] - Gg[c], Gg[b] - Gg[c])
            tot['grid_pts'] += len(Z)
            if (J > 0).any():
                tot['grid_Jgt0'] += int((J > 0).sum())
                wg = float((vg[c] - vg[cp])[J > 0].max())
                worst_grid = max(worst_grid, wg)
                line.append('c%d grid: %d pts J>0, max(g_c-g_c\')=%.4f' % (c, int((J > 0).sum()), wg))
            for (i, j) in ((b, c), (a, c)):
                z, par, param, G = trace(P, i, j, N=400, out=0.02)
                z = z[P.inside(z)]
                z = z[dist(z) > 0.01 * diam]
                if len(z) == 0:
                    continue
                Jc = cross(P.gradk(a, z) - P.gradk(c, z), P.gradk(b, z) - P.gradk(c, z))
                sel = Jc >= 0
                if sel.any():
                    tot['curve_pts_Jge0'] += int(sel.sum())
                    wc = float((P.gk(c, z[sel]) - P.gk(cp, z[sel])).max())
                    worst_curve = max(worst_curve, wc)
                    line.append('c%d S_%d%d: %d pts J>=0, max(g_c-g_c\')=%.4f' % (c, i, j, int(sel.sum()), wc))
        print('%-10s ang/pi=%s %s' % (name, np.round(1 - P.beta, 4), ' | '.join(line)), flush=True)
print('TOTAL %s worst on curves %.4f worst on grid %.4f' % (tot, worst_curve, worst_grid))
