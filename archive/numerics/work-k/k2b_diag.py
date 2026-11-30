"""K2b (floats): diagnostic for the parallelogram family: is the located top point the centre, and are the four
values there pairwise equal as the symmetry demands?"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('work', 'work-quad', 'work-nb'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
from sk import Poly, pair_geometry
from q1_sweep import family
from k2_exposure import top_point
rng = np.random.default_rng(0)
items = family('parallelogram', rng, 27)
print('# k2b_diag numpy %s python %s' % (np.__version__, sys.version.split()[0]))
for name, (th, beta) in items[::3]:
    P = Poly(th, beta, panels=60, q=8)
    cen = P.V.mean()
    out = []
    for (a, b) in ((0, 2), (1, 3)):
        G = pair_geometry(P, a, b)
        zt, kind = top_point(P, a, b)
        v = [P.gk(m, zt)[0] for m in range(4)]
        vc = [P.gk(m, cen)[0] for m in range(4)]
        out.append('pair%s parallel=%s kind=%s |top-centre|=%.2e vals_top=%s vals_centre=%s' % ((a, b), G['parallel'], kind, abs(zt - cen), np.round(v, 6), np.round(vc, 6)))
    print(name, 'closure %.1e' % P.closure, ' || '.join(out), flush=True)
