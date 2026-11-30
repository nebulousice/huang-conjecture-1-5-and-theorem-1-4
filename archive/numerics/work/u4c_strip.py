"""U4c (floats): strip-adapted check of the bulk of the two sliver/needle polygons (seed 101, polygons 4 and 57),
whose width is below the resolution of the vertex grids.  Coordinates: s along the longest edge m0, f = fraction of the
local width H(s) across the polygon.  Engine rebuilt with 12000 nodes per edge and milder grading (grade 2), so that the
node spacing is below the distance of the sample points from the boundary.  s in [0.02, 0.98] len, f in [0.1, 0.9].
Reports the grid components of every label region and the band structure (labels met when crossing the strip)."""
import numpy as np
from scipy import ndimage
from sk import Poly
from u4_zoom import regenerate

def strip(P0, name, NS=300, NH=17):
    P = Poly(P0.th, P0.beta, panels=1500, q=8, grade=2.0)
    n = P.n
    scale = np.abs(P.V - P.V.mean()).max()
    m0 = int(np.argmax(P.len))
    d = P.d[m0]
    s = P.len[m0] * np.linspace(0.02, 0.98, NS)
    base = P.V[m0] + s * d
    nrm = 1j * d
    H = np.full(NS, np.inf)
    for m in range(n):
        if m == m0:
            continue
        den = (np.conj(P.d[m]) * nrm).imag
        num = -(np.conj(P.d[m]) * (base - P.V[m])).imag
        if abs(den) > 1e-14:
            t = num / den
            H = np.where(t > 0, np.minimum(H, t), H)
    f = np.linspace(0.1, 0.9, NH)
    Z = base[:, None] + nrm * H[:, None] * f[None, :]
    assert P.inside(Z.ravel()).all()
    vals = np.stack([P.gk(m, Z.ravel()) for m in range(n)])
    lab = np.argmax(vals, axis=0).reshape(Z.shape)
    print('== %s: longest edge %d, len/scale %.3f, width/scale min %.4f max %.4f, closure %.1e' % (
        name, m0, P.len[m0] / scale, H.min() / scale, H.max() / scale, P.closure))
    for m in range(n):
        L_, k = ndimage.label(lab == m, structure=np.ones((3, 3), int))
        sizes = sorted([int(x) for x in ndimage.sum(lab == m, L_, range(1, k + 1))], reverse=True) if k else []
        print('   label %d: grid components %d, sizes %s' % (m, len(sizes), sizes[:4]))
    bands = {}
    for a in range(NS):
        seq = [int(lab[a, 0])]
        for b in range(1, NH):
            if lab[a, b] != seq[-1]:
                seq.append(int(lab[a, b]))
        bands[tuple(seq)] = bands.get(tuple(seq), 0) + 1
    print('   label sequences across the strip (from edge %d to the opposite side): %s' % (m0, bands))

polys = regenerate(101, [4, 57], 8)
strip(polys[4], 'seed 101 poly 4')
strip(polys[57], 'seed 101 poly 57')
