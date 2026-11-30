"""U4 (floats, exploration only): log-radial zoom at the vertices of the polygons flagged by u1_decisive.py.

A uniform Cartesian grid cannot resolve the chambers next to a sharp vertex (a wedge of opening nu*alpha) or next to a
very short edge, which gave label regions with 0 or several grid components.  Here every vertex V_j gets its own
log-polar grid   z = V_j + r d_j e^{i theta},  r in [1e-6, r_max] * scale (log spaced),  theta in (0, alpha_j),
which covers the whole polygon (it is star-shaped about V_j).  theta = 0 is the edge j, theta = alpha_j is the edge j-1.
Points closer to the boundary than 0.02 * (distance to the nearest vertex) are left out (quadrature of the engine),
as are discs of radius 0.04*scale about the OTHER vertices with interior angle < 0.3 pi (they have their own grids).
For the two edges m = j-1, j at V_j the script reports
   - the number of grid components of the label region {argmax_k g_k = m} (should be 1),
   - whether this region contains the unmasked grid point nearest to the edge m at every radius r < 0.5 len_m
     (attachment to the edge, the collar),
   - which labels occur at all for r < 1e-2 * scale (should be only j-1 and j).
"""
import sys
import numpy as np
from scipy import ndimage
from u1_decisive import rand_poly


def regenerate(seed, wanted, nmax):
    rng = np.random.default_rng(seed)
    out = {}
    for ip in range(max(wanted) + 1):
        n = int(rng.integers(4, nmax + 1))
        P = rand_poly(n, rng, panels=50, q=8)
        if ip in wanted:
            out[ip] = P
    return out


def zoom(P, name, NR=220, NT=72):
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    alpha = np.pi * (1 - P.beta)
    print('== %s n=%d interior angles/pi=%s edge lengths/scale=%s' % (
        name, n, np.round(alpha / np.pi, 3), np.round(P.len / scale, 4)))
    sharp = [j for j in range(n) if alpha[j] < 0.3 * np.pi]
    ok_all = True
    summary = {m: [] for m in range(n)}
    for j in range(n):
        v = P.V[j]
        rmax = np.abs(P.V - v).max()
        r = scale * 10 ** np.linspace(-6, np.log10(rmax / scale), NR)
        th = alpha[j] * (np.arange(NT) + 0.5) / NT
        R, T = np.meshgrid(r, th, indexing='ij')
        Z = v + R * P.d[j] * np.exp(1j * T)
        dist = np.full(Z.shape, np.inf)
        for m in range(n):
            dist = np.minimum(dist, (np.conj(P.d[m]) * (Z - P.V[m])).imag)
        dv = np.min(np.abs(Z[..., None] - P.V[None, None, :]), axis=2)
        mask = dist > 0.02 * dv
        for jj in sharp:
            if jj != j:
                mask &= np.abs(Z - P.V[jj]) > 0.04 * scale
        vals = np.stack([P.gk(m, Z[mask]) for m in range(n)])
        lab = np.full(Z.shape, -1)
        lab[mask] = np.argmax(vals, axis=0)
        near = sorted(set(int(x) for x in np.unique(lab[(R < 1e-2 * scale) & mask])))
        line = '   vertex %d (angle %.3f pi): labels for r<1e-2*scale: %s ;' % (j, alpha[j] / np.pi, near)
        for m, side in (((j - 1) % n, 'hi'), (j, 'lo')):
            L_, k = ndimage.label(lab == m, structure=np.ones((3, 3), int))
            sizes = sorted([int(s) for s in ndimage.sum(lab == m, L_, range(1, k + 1))], reverse=True) if k else []
            # attachment: at each radius r < 0.5 len_m the unmasked point nearest to the edge m carries the label m
            att = True
            for a in range(NR):
                if r[a] > 0.5 * P.len[m]:
                    break
                idx = np.where(mask[a])[0]
                if len(idx) == 0:
                    continue
                b = idx[-1] if side == 'hi' else idx[0]
                att &= (lab[a, b] == m)
            good = (len(sizes) == 1) and att
            ok_all &= good
            summary[m].append((len(sizes), att))
            line += ' edge %d: comps=%d sizes=%s attached=%s;' % (m, len(sizes), sizes[:3], att)
        print(line, flush=True)
    print('   RESULT %s: every chamber is one grid component in both of its vertex grids and attached to its edge: %s' % (name, ok_all))
    return ok_all


if __name__ == '__main__':
    jobs = {101: ([4, 21, 49, 57], 8), 102: ([17, 21, 28], 9), 103: ([2, 7, 11, 14, 16, 20, 24, 35, 52], 7)}
    seeds = [int(s) for s in sys.argv[1:]] or [101]
    for seed in seeds:
        wanted, nmax = jobs[seed]
        polys = regenerate(seed, wanted, nmax)
        for ip in wanted:
            zoom(polys[ip], 'seed %d poly %d' % (seed, ip))
