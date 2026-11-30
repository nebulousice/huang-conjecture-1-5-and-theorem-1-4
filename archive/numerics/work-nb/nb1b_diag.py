"""NB1b (floats): diagnostic of the flagged arcs of nb1_rays.py: print the samples where the tangent-ray check fails."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from nb1_rays import *  # noqa

def diag(P, a, b, N=360):
    c, cp = (a + 1) % 4, (b + 1) % 4
    z, par, param, G = trace(P, a, b, N=N, out=0.05)
    ins = P.inside(z)
    idx = np.where(ins)[0]
    idx = np.arange(idx[0], idx[-1] + 1)
    z = z[idx]
    Gr = [P.gradk(m, z) for m in range(4)]
    val = [P.gk(m, z) for m in range(4)]
    T = 1j * (Gr[a] - Gr[b]); T = T / np.abs(T)
    step = np.gradient(z)
    T = np.where(dot(T, step) < 0, -T, T)
    dphi = dot(Gr[a], T)
    e = np.where(dphi > 0, -T, T)
    ex = np.array([exit_edge(P, z[k], e[k])[0] for k in range(len(z))])
    dh = {k: dot(Gr[k] - Gr[a], e) for k in (c, cp)}
    chk = np.where(ex == c, dh[c], dh[cp])
    bad = np.where((chk <= 0) | ~((ex == c) | (ex == cp)))[0]
    print('  pair', (a, b), 'c', c, 'cp', cp, 'npts', len(z), 'failing samples', len(bad), 'max|dphi|', np.abs(dphi).max())
    for k in bad[:6]:
        print('    k=%d dphi=%.3e |Ga+kGb| rel=%.2e exit=%d dh_c=%.3e dh_cp=%.3e h_c=%.3e h_cp=%.3e' % (
            k, dphi[k], abs(cross(Gr[a][k], Gr[b][k])) / (abs(Gr[a][k]) * abs(Gr[b][k])), ex[k], dh[c][k], dh[cp][k],
            val[c][k] - val[a][k], val[cp][k] - val[a][k]))
    # K1 violations
    for k_, other in ((c, cp), (cp, c)):
        h = val[k_] - val[a]
        v = np.where((ex == other) & (dh[k_] > 0) & (h > 0))[0]
        for k in v[:6]:
            print('    K1-viol mid=%d k=%d dphi=%.3e exit=%d dh=%.3e h=%.3e' % (k_, k, dphi[k], ex[k], dh[k_][k], h[k]))

if __name__ == '__main__':
    mode, seed, M = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    names = sys.argv[4:]
    rng = np.random.default_rng(seed)
    for name, (th, beta) in family(mode, rng, M):
        if name in names:
            P = Poly(th, beta, panels=60, q=8)
            print(name, 'ang/pi', np.round(1 - P.beta, 3))
            diag(P, 0, 2); diag(P, 1, 3)
