"""U2 (floats, exploration only): does the chamber structure of max_k (-U o sigma_k) need the equilibrium measure?

Take a random convex polygon (vertices on an ellipse, random angles) and a random positive discrete measure
omega = sum w_a delta_{x_a} carried by the closed polygon (atoms inside, or on the boundary).
U(z) = sum w_a log|z - x_a|,  g_k = -U o sigma_k,  M = max_k g_k on the polygon.
Label interior grid points by argmax and count connected components of each label region.
A label region with two components would show that connectedness of the chambers is NOT a property of
arbitrary positive measures (unlike Lemma U, Lemma 5.2 of the existence paper), so a proof has to use the equilibrium measure.
"""
import sys
import numpy as np
from scipy import ndimage


def run(seed, npoly, NG=260):
    rng = np.random.default_rng(seed)
    nbad = 0
    for ip in range(npoly):
        n = int(rng.integers(3, 8))
        ang = np.sort(rng.uniform(0, 2 * np.pi, n))
        if np.diff(np.concatenate([ang, [ang[0] + 2 * np.pi]])).max() > np.pi - 0.2:
            continue
        V = np.exp(1j * ang) * (1 + 0.0 * ang)
        V = V.real * rng.uniform(0.5, 2.0) + 1j * V.imag
        d = np.roll(V, -1) - V
        d = d / np.abs(d)
        mode = rng.choice(['inside', 'boundary', 'mixed'])
        na = int(rng.integers(1, 6))
        atoms = []
        for _ in range(na):
            lam = rng.dirichlet(np.ones(n))
            x = (lam * V).sum()
            if mode == 'boundary' or (mode == 'mixed' and rng.uniform() < 0.5):
                m = int(rng.integers(n))
                s = rng.uniform()
                x = V[m] + s * (V[(m + 1) % n] - V[m])
            atoms.append(x)
        atoms = np.array(atoms)
        wts = rng.dirichlet(np.ones(na))
        x = np.linspace(V.real.min(), V.real.max(), NG)
        y = np.linspace(V.imag.min(), V.imag.max(), NG)
        X, Y = np.meshgrid(x, y)
        Z = X + 1j * Y
        dist = np.full(Z.shape, np.inf)
        for m in range(n):
            dist = np.minimum(dist, (np.conj(d[m]) * (Z - V[m])).imag)
        mask = dist > 0.004
        vals = []
        for m in range(n):
            R = V[m] + d[m] * d[m] * np.conj(Z - V[m])
            U = sum(w * np.log(np.abs(R - a) + 1e-300) for w, a in zip(wts, atoms))
            vals.append(-U)
        vals = np.stack(vals)
        lab = np.where(mask, np.argmax(vals, axis=0), -1)
        st = np.ones((3, 3), int)
        ncomp = []
        for m in range(n):
            L_, k = ndimage.label(lab == m, structure=st)
            sizes = ndimage.sum(lab == m, L_, range(1, k + 1)) if k else []
            ncomp.append(int(sum(1 for s in sizes if s >= 4)) if k else 0)
        bad = max(ncomp) > 1
        nbad += bad
        if bad:
            print('seed %d poly %d n=%d mode=%s atoms=%d comps=%s  MULTI-COMPONENT' % (seed, ip, n, mode, na, ncomp))
            print('    V =', np.round(V, 4).tolist())
            print('    atoms =', np.round(atoms, 4).tolist(), 'weights =', np.round(wts, 4).tolist())
    print('seed %d: polygons with a disconnected label region: %d of %d' % (seed, nbad, npoly))


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) if len(sys.argv) > 2 else 300)
