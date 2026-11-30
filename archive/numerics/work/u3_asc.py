"""U3 (floats, exploration only): test of the "ascent" inequality on the coincidence curves.

For a pair k != m and z in S_km inside the polygon, put G_k = grad g_k(z), G_m = grad g_m(z) and
    r = <G_k, G_m> / min(|G_k|^2, |G_m|^2).
(ASC) says r <= 1 at every such point: then the ascent flow of g_k crosses S_km only from {g_k < g_m} to {g_k > g_m},
so every chamber {g_k > g_j for all j} is invariant under the ascent flow of g_k and hence connected to its edge.
The script samples S_km on grid lines (sign change of g_k - g_m, refined by Brent) and reports the maximum of r,
separately for points where the common value is the maximum of all g_j ("ridge") and for all points of S_km.
"""
import sys
import numpy as np
from scipy.optimize import brentq
from u1_decisive import rand_poly, poly_from, tri, kite, quad_case4
from sk import Poly


def scan(P, NG=70, margin=0.02):
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    x = np.linspace(P.V.real.min(), P.V.real.max(), NG)
    y = np.linspace(P.V.imag.min(), P.V.imag.max(), NG)
    X, Y = np.meshgrid(x, y)
    Z = X + 1j * Y
    dist = np.full(Z.shape, np.inf)
    for m in range(n):
        dist = np.minimum(dist, (np.conj(P.d[m]) * (Z - P.V[m])).imag)
    mask = dist > margin * scale
    full = np.full((n,) + Z.shape, np.nan)
    for m in range(n):
        full[m][mask] = P.gk(m, Z[mask])
    out = dict(max_all=-np.inf, max_ridge=-np.inf, n_all=0, n_ridge=0, arg_all=None, arg_ridge=None)
    for k in range(n):
        for m in range(k + 1, n):
            F = full[k] - full[m]
            ok = mask[:, :-1] & mask[:, 1:]
            with np.errstate(invalid='ignore'):
                sc = ok & (F[:, :-1] * F[:, 1:] < 0)
            idx = np.argwhere(sc)
            for (a, b) in idx:
                z0, z1 = Z[a, b], Z[a, b + 1]
                f = lambda s: P.gk(k, z0 + s * (z1 - z0))[0] - P.gk(m, z0 + s * (z1 - z0))[0]
                try:
                    s = brentq(f, 0.0, 1.0, xtol=1e-12)
                except ValueError:
                    continue
                z = z0 + s * (z1 - z0)
                Gk, Gm = P.gradk(k, z)[0], P.gradk(m, z)[0]
                ip = (Gk * np.conj(Gm)).real
                r = ip / min(abs(Gk) ** 2, abs(Gm) ** 2)
                common = P.gk(k, z)[0]
                allv = max(P.gk(q, z)[0] for q in range(n))
                out['n_all'] += 1
                if r > out['max_all']:
                    out['max_all'], out['arg_all'] = r, (k, m, z)
                if common >= allv - 1e-9:
                    out['n_ridge'] += 1
                    if r > out['max_ridge']:
                        out['max_ridge'], out['arg_ridge'] = r, (k, m, z)
    return out


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 201
    NP = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    rng = np.random.default_rng(seed)
    worst_all, worst_ridge = -np.inf, -np.inf
    for ip in range(NP):
        n = int(rng.integers(3, 8))
        P = rand_poly(n, rng, bmin=0.05, gapmin=0.15, panels=50, q=8)
        R = scan(P)
        worst_all = max(worst_all, R['max_all'])
        worst_ridge = max(worst_ridge, R['max_ridge'])
        print('poly %2d n=%d angles/pi=%s  S-points %d (ridge %d)  max r all=%.4f %s  ridge=%.4f %s' % (
            ip, n, np.round(1 - P.beta, 2), R['n_all'], R['n_ridge'], R['max_all'],
            None if R['arg_all'] is None else R['arg_all'][:2], R['max_ridge'],
            None if R['arg_ridge'] is None else R['arg_ridge'][:2]), flush=True)
    print('seed %d: worst r over all S-points = %.4f ; over ridge points = %.4f  (ASC needs <= 1)' % (seed, worst_all, worst_ridge))
