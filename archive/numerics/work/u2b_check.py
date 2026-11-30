"""U2b (floats): recheck two flagged cases of u2_out_seed1.txt at high resolution (triangle with 3 interior atoms;
quadrilateral with 1 interior atom, where the label regions are Voronoi cells and must be convex)."""
import numpy as np
from scipy import ndimage

def check(V, atoms, wts, NG, name):
    V = np.array(V); atoms = np.array(atoms); wts = np.array(wts)
    n = len(V)
    d = np.roll(V, -1) - V; d = d / np.abs(d)
    x = np.linspace(V.real.min(), V.real.max(), NG); y = np.linspace(V.imag.min(), V.imag.max(), NG)
    X, Y = np.meshgrid(x, y); Z = X + 1j * Y
    dist = np.full(Z.shape, np.inf)
    for m in range(n):
        dist = np.minimum(dist, (np.conj(d[m]) * (Z - V[m])).imag)
    mask = dist > 1e-3
    vals = []
    for m in range(n):
        R = V[m] + d[m] * d[m] * np.conj(Z - V[m])
        vals.append(-sum(w * np.log(np.abs(R - a)) for w, a in zip(wts, atoms)))
    lab = np.where(mask, np.argmax(np.stack(vals), 0), -1)
    out = []
    for m in range(n):
        L_, k = ndimage.label(lab == m, structure=np.ones((3, 3), int))
        sizes = sorted([int(s) for s in ndimage.sum(lab == m, L_, range(1, k + 1))], reverse=True) if k else []
        out.append(sizes[:4])
    print(name, 'NG=%d component sizes per label (largest first):' % NG, out)

check([(0.1207+0.9851j), (-0.6762-0.2618j), (0.6937-0.1404j)],
      [(-0.2928-0.1485j), (-0.1008-0.1928j), (-0.1384-0.2034j)], [0.0472, 0.5011, 0.4517], 900, 'triangle, 3 interior atoms')
check([(1.1139+0.3821j), (-0.9984+0.5602j), (0.4501-0.9277j), (1.0296-0.5199j)],
      [(-0.6608+0.4152j)], [1.0], 900, 'quadrilateral, 1 interior atom')
