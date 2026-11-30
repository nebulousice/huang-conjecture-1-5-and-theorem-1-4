"""U4b (floats): diagnostics for the vertex grids of u4_zoom.py that reported >1 component or a failed attachment
(seed 101, polygons 4 and 57).  Same grids, finer (NR=300, NT=120), relative boundary margin 0.02; a disc about another
sharp vertex is masked only if that vertex is farther than 0.1*scale from the grid centre.
For each edge m at the vertex: sizes of the grid components, position (r/scale, theta/alpha) and the surrounding
labels of each minor component, and the radii at which the nearest unmasked point to the edge does not carry label m."""
import numpy as np
from scipy import ndimage
from u4_zoom import regenerate

def diag(P, name, verts, NR=300, NT=120, engine_note=''):
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    alpha = np.pi * (1 - P.beta)
    sharp = [j for j in range(n) if alpha[j] < 0.3 * np.pi]
    print('==', name, 'angles/pi', np.round(alpha / np.pi, 3), 'len/scale', np.round(P.len / scale, 4))
    for j in verts:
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
            if jj != j and abs(P.V[jj] - v) > 0.1 * scale:
                mask &= np.abs(Z - P.V[jj]) > 0.04 * scale
        vals = np.stack([P.gk(m, Z[mask]) for m in range(n)])
        lab = np.full(Z.shape, -1)
        lab[mask] = np.argmax(vals, axis=0)
        srt = np.sort(vals, axis=0)
        gap = np.full(Z.shape, np.nan)
        gap[mask] = srt[-1] - srt[-2]
        for m, side in (((j - 1) % n, 'hi'), (j, 'lo')):
            L_, k = ndimage.label(lab == m, structure=np.ones((3, 3), int))
            comps = []
            for c in range(1, k + 1):
                idx = np.argwhere(L_ == c)
                comps.append((len(idx), idx))
            comps.sort(key=lambda t: -t[0])
            msg = '   vertex %d edge %d: component sizes %s' % (j, m, [c[0] for c in comps])
            for size, idx in comps[1:]:
                a, b = idx[0]
                nb = set()
                for (aa, bb) in idx:
                    for da in (-1, 0, 1):
                        for db in (-1, 0, 1):
                            if 0 <= aa + da < NR and 0 <= bb + db < NT:
                                nb.add(int(lab[aa + da, bb + db]))
                msg += ' | minor comp size %d at r/scale=%.2e theta/alpha=%.3f, neighbour labels %s, max top-two gap %.1e' % (
                    size, r[a] / scale, th[b] / alpha[j], sorted(nb), np.nanmax(gap[idx[:, 0], idx[:, 1]]))
            bad = []
            for a in range(NR):
                if r[a] > 0.5 * P.len[m]:
                    break
                idx = np.where(mask[a])[0]
                if len(idx) == 0:
                    continue
                b = idx[-1] if side == 'hi' else idx[0]
                if lab[a, b] != m:
                    bad.append((r[a] / scale, int(lab[a, b]), float(gap[a, b])))
            if bad:
                msg += ' | attachment fails at %d radii, r/scale from %.2e to %.2e, labels there %s, top-two gap up to %.1e' % (
                    len(bad), bad[0][0], bad[-1][0], sorted(set(x[1] for x in bad)), max(x[2] for x in bad))
            else:
                msg += ' | attached at every radius < len/2'
            print(msg, flush=True)

polys = regenerate(101, [4, 57], 8)
diag(polys[4], 'seed 101 poly 4', [1, 3])
diag(polys[57], 'seed 101 poly 57', [1, 2, 3, 4])
