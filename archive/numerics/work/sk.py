"""Independent engine for the Huang audit (floats: exploration evidence only).

Exterior Schwarz-Christoffel map with prescribed prevertices, no parameter problem:
    f'(zeta) = prod_k (1 - zeta_k/zeta)^{beta_k},  |zeta|>1,  sum beta_k = 2,  sum beta_k zeta_k = 0.
f(zeta) = zeta + O(1), so cap = 1 and g(z) = (1/2pi) int_0^{2pi} log|z - f(e^{i th})| d th.
The Green function is evaluated as this logarithmic potential (no inversion of f).
Edges E_m run from vertex V_m (prevertex th_m) to V_{m+1}; E_m and E_{m+1} share V_{m+1}.
"""
import numpy as np
from numpy.polynomial import legendre as L


def _gl(q):
    x, w = L.leggauss(q)
    V = L.legvander(x, q - 1)
    Vx = L.legvander(x, q)
    I = np.zeros((q, q))
    I[:, 0] = x + 1
    for k in range(1, q):
        I[:, k] = (Vx[:, k + 1] - Vx[:, k - 1]) / (2 * k + 1)
    S = I @ np.linalg.inv(V)   # S[a,b] = int_{-1}^{x_a} l_b
    return x, w, S


class Poly:
    def __init__(self, th, beta, panels=80, q=10, grade=5.0):
        th = np.asarray(th, float)
        beta = np.asarray(beta, float)
        n = len(th)
        self.n = n
        self.th = th
        self.beta = beta
        assert abs(beta.sum() - 2) < 1e-9 and abs((beta * np.exp(1j * th)).sum()) < 1e-9
        x, w, S = _gl(q)
        nodes_th = []
        wts = []
        pts = []
        self.V = np.zeros(n + 1, complex)
        self.d = np.zeros(n, complex)
        self.len = np.zeros(n)
        ub = np.linspace(0, 1, panels + 1)
        for m in range(n):
            a = th[m]
            b = th[(m + 1) % n] + (2 * np.pi if m == n - 1 else 0.0)
            D = b - a
            mid = 0.5 * (a + b)
            dw = 1j * np.exp(1j * mid) * self._fp(np.exp(1j * mid))
            self.d[m] = dw / abs(dw)
            s_acc = 0.0
            e_th = []
            e_w = []
            e_s = []
            for p in range(panels):
                u0, u1 = ub[p], ub[p + 1]
                u = 0.5 * (u0 + u1) + 0.5 * (u1 - u0) * x
                Pg = grade
                den = u ** Pg + (1 - u) ** Pg
                h = u ** Pg / den
                hp = Pg * (u * (1 - u)) ** (Pg - 1) / den ** 2
                t = a + D * h
                rho = np.ones_like(t)
                for k in range(n):
                    rho *= np.abs(2 * np.sin(0.5 * (t - th[k]))) ** beta[k]
                jac = D * hp * 0.5 * (u1 - u0)
                integrand = rho * jac
                s_nodes = s_acc + S @ integrand
                s_acc += (w * integrand).sum()
                e_th.append(t)
                e_w.append(w * jac)
                e_s.append(s_nodes)
            self.len[m] = s_acc
            e_th = np.concatenate(e_th)
            e_w = np.concatenate(e_w)
            e_s = np.concatenate(e_s)
            nodes_th.append(e_th)
            wts.append(e_w)
            pts.append(self.V[m] + self.d[m] * e_s)
            self.V[m + 1] = self.V[m] + self.d[m] * s_acc
        self.closure = abs(self.V[n] - self.V[0])
        self.V = self.V[:n]
        self.nodes_th = np.concatenate(nodes_th)
        self.w = np.concatenate(wts) / (2 * np.pi)
        self.pts = np.concatenate(pts)

    def _fp(self, zeta):
        out = np.ones_like(zeta, dtype=complex)
        for k in range(self.n):
            out = out * (1 - np.exp(1j * self.th[k]) / zeta) ** self.beta[k]
        return out

    def g(self, z):
        z = np.atleast_1d(np.asarray(z, complex))
        out = np.empty(z.shape)
        for i in range(0, z.size, 1500):
            zz = z.flat[i:i + 1500]
            out.flat[i:i + 1500] = (np.log(np.abs(zz[:, None] - self.pts[None, :])) * self.w[None, :]).sum(1)
        return out

    def grad(self, z):
        """gradient of g as a complex number"""
        z = np.atleast_1d(np.asarray(z, complex))
        out = np.empty(z.shape, complex)
        for i in range(0, z.size, 1500):
            zz = z.flat[i:i + 1500]
            dz = zz[:, None] - self.pts[None, :]
            out.flat[i:i + 1500] = ((dz / np.abs(dz) ** 2) * self.w[None, :]).sum(1)
        return out

    def refl(self, m, z):
        a = self.V[m]
        e = self.d[m]
        return a + e * e * np.conj(z - a)

    def gk(self, m, z):
        return -self.g(self.refl(m, z))

    def gradk(self, m, z):
        e = self.d[m]
        return -e * e * np.conj(self.grad(self.refl(m, z)))

    def inside(self, z):
        z = np.atleast_1d(np.asarray(z, complex))
        ok = np.ones(z.shape, bool)
        for m in range(self.n):
            ok &= ((np.conj(self.d[m]) * (z - self.V[m])).imag > 0)
        return ok

    def forward(self, zeta):
        """f(zeta), |zeta|>1: radial then angular integration from the nearest boundary node (validation only)."""
        th0 = np.angle(zeta) % (2 * np.pi)
        j = np.argmin(np.abs(((self.nodes_th - th0 + np.pi) % (2 * np.pi)) - np.pi))
        z0 = self.pts[j]
        t0 = self.nodes_th[j]
        x, w = L.leggauss(80)
        R = abs(zeta)
        # graded radial rule near r=1 (integrable endpoint behaviour only if t0 is a prevertex; it is not)
        r = 0.5 * (1 + R) + 0.5 * (R - 1) * x
        z1 = z0 + ((w * 0.5 * (R - 1)) * self._fp(r * np.exp(1j * t0)) * np.exp(1j * t0)).sum()
        dth = ((th0 - t0 + np.pi) % (2 * np.pi)) - np.pi
        t = t0 + 0.5 * dth * (x + 1)
        z2 = z1 + ((w * 0.5 * dth) * self._fp(R * np.exp(1j * t)) * 1j * R * np.exp(1j * t)).sum()
        return z2


def random_poly(n, rng, bmin=0.06, tries=5000, **kw):
    from scipy.optimize import linprog
    for _ in range(tries):
        th = np.sort(rng.uniform(0, 2 * np.pi, n))
        gaps = np.diff(np.concatenate([th, [th[0] + 2 * np.pi]]))
        if gaps.min() < 0.25 or gaps.max() > np.pi - 0.15:
            continue
        A = np.vstack([np.ones(n), np.cos(th), np.sin(th)])
        b = np.array([2.0, 0, 0])
        sols = []
        for _ in range(3):
            c = rng.normal(size=n)
            r = linprog(c, A_eq=A, b_eq=b, bounds=[(bmin, 1.0 - 1e-3)] * n)
            if r.status == 0:
                sols.append(r.x)
        if not sols:
            continue
        lam = rng.dirichlet(np.ones(len(sols)))
        beta = sum(l * s for l, s in zip(lam, sols))
        return Poly(th, beta, **kw)
    raise RuntimeError('no polygon')


def pair_geometry(P, i, j):
    """Opening, apex and unit vectors along the two boundary rays of W_ij (from the apex)."""
    di, dj = P.d[i], P.d[j]
    cr = (np.conj(di) * dj).imag
    if abs(cr) < 1e-10:
        return dict(parallel=True, delta=0.0)
    M = np.array([[di.real, -dj.real], [di.imag, -dj.imag]])
    rhs = np.array([(P.V[j] - P.V[i]).real, (P.V[j] - P.V[i]).imag])
    s, u = np.linalg.solve(M, rhs)
    apex = P.V[i] + s * di
    mi = P.V[i] + 0.5 * P.len[i] * di
    mj = P.V[j] + 0.5 * P.len[j] * dj
    ei = (mi - apex) / abs(mi - apex)
    ej = (mj - apex) / abs(mj - apex)
    delta = abs(np.angle(ej / ei))
    return dict(parallel=False, delta=delta, apex=apex, ei=ei, ej=ej,
                adjacent=((i - j) % P.n in (1, P.n - 1)))
