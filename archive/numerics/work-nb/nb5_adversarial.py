"""NB5 (floats, exploration only; no proof step rests on this).

Adversarial search for a second tie of a consecutive triple (a failure of (T1')) in the regime found by nb2/nb3:
one interior angle close to pi, at the vertex V_0 between the edges 3 and 0 (nearly collinear).
For the two triples containing both edges, the function psi = g_third - g_i along the adjacent coincidence curve
that starts at the *other* end of the middle edge is traced (nb3_stress.curve_stats), and
    dip = min over the part after the maximum of psi of psi / max(psi)
is minimised over the 4 shape parameters (exterior weights beta_0..beta_2 and the linkage parameter s of
q1_sweep.quad_from) by random sampling followed by Nelder-Mead.  dip <= 0 (or two sign changes) would be a second tie.
"""
import sys, os
import numpy as np
from scipy.optimize import minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'work'))
sys.path.insert(0, os.path.join(HERE, '..', 'work-quad'))
from sk import Poly  # noqa: E402
from q1_sweep import quad_from  # noqa: E402
from nb3_stress import curve_stats  # noqa: E402

LOG = []


def objective(x, verbose=False):
    b0, b1, b2, s = x
    b3 = 2 - b0 - b1 - b2
    beta = np.array([b0, b1, b2, b3])
    if beta.min() < 0.003 or beta.max() > 0.997 or not (0.02 < s < 0.98):
        return 2.0
    r = quad_from(beta, s)
    if r is None:
        return 2.0
    try:
        P = Poly(r[0], r[1], panels=60, q=8)
    except AssertionError:
        return 2.0
    best = 1.0
    info = []
    # vertex V_0 lies between edge 3 and edge 0.
    # triple (3, 0, 1): c = 0, a = 3, b = 1: curve S_{b c} = S_{1,0}, third a = 3
    # triple (2, 3, 0): c = 3, a = 2, b = 0: curve S_{a c} = S_{2,3}, third b = 0
    for (i, j, third, a, b, c) in ((1, 0, 3, 3, 1, 0), (2, 3, 0, 2, 0, 3)):
        st = curve_stats(P, i, j, third, a, b, c, N=300)
        if st is None:
            continue
        d = -1.0 if st['zeros'] > 1 else (st['dip'] if st['dip'] is not None else 1.0)
        info.append((c, st['zeros'], None if st['dip'] is None else round(st['dip'], 4), st['Jpos_after'], st['n']))
        best = min(best, d)
    LOG.append((best, tuple(np.round(x, 5)), info))
    if verbose:
        print('   f=%.4f x=%s ang/pi=%s len=%s %s' % (best, np.round(x, 5), np.round(1 - beta, 4),
                                                       np.round(P.len / P.len.max(), 3), info), flush=True)
    return best


if __name__ == '__main__':
    seed = int(sys.argv[1])
    nrand = int(sys.argv[2])
    nstart = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    print('# nb5_adversarial seed=%d nrand=%d nstart=%d numpy %s python %s' % (seed, nrand, nstart, np.__version__,
                                                                              sys.version.split()[0]))
    cands = []
    while len(cands) < nrand:
        b0 = rng.uniform(0.004, 0.06)
        rest = rng.dirichlet(np.ones(3) * rng.choice([0.7, 1.5, 3.0])) * (2 - b0)
        x = np.array([b0, rest[0], rest[1], rng.uniform(0.03, 0.97)])
        f = objective(x)
        if f < 2:
            cands.append((f, x))
            print('rand %d f=%.4f x=%s' % (len(cands), f, np.round(x, 4)), flush=True)
    cands.sort(key=lambda t: t[0])
    for k in range(nstart):
        f0, x0 = cands[k]
        print('start %d f0=%.4f x0=%s' % (k, f0, np.round(x0, 5)), flush=True)
        res = minimize(objective, x0, method='Nelder-Mead',
                       options=dict(maxfev=70, xatol=1e-4, fatol=1e-4,
                                    initial_simplex=np.vstack([x0] + [x0 + d for d in np.diag([0.004, 0.03, 0.03, 0.03])])))
        print('  result f=%.4f x=%s' % (res.fun, np.round(res.x, 5)), flush=True)
        objective(res.x, verbose=True)
    LOG.sort(key=lambda t: t[0])
    print('BEST %s' % (LOG[0],), flush=True)
    print('TOTAL evaluations %d, smallest dip %.4f' % (len(LOG), LOG[0][0]), flush=True)
