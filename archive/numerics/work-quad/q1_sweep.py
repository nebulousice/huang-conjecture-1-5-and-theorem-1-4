"""Q1 (floats, exploration only; no proof step rests on this).

Quadrilaterals only.  Engine: ../work/sk.py (exterior Schwarz-Christoffel map with prescribed prevertices; g is the
logarithmic potential of the equilibrium measure).  Edges are indexed 0..3 (E_m from V_m to V_{m+1}); the diagonal
pairs are (0,2) and (1,3).  For n = 4 every triple of indices is {d-1, d, d+1} (mod 4) and contains the diagonal pair
{d-1, d+1}, so every triple tie lies on S_{d-1,d+1}.  the uniqueness paper, Lemma Q1, shows that S_{d-1,d+1} meets the open
quadrilateral in ONE arc from edge d to edge d+2.

For each diagonal pair (i, j) the script traces S_ij (polar graph about the apex, the polar-graph description of S_ij in the companion papers; for parallel
lines a graph over l_i, in the strip case of parallel lines) by bisection on every circle (resp. every perpendicular), over a range
that covers the closed quadrilateral and a margin outside it, and records along the curve
    h_k = g_k - phi   (phi = g_i = g_j),   k in {i+1, j+1}  (the two 'middle' indices of the triples on S_ij).
Zeros of h_k are the ties of the triple (i, k, j); each is refined by bisection along the curve and classified:
    death_k / birth_k : grad g_k = a grad g_i + b grad g_j with a, b > 0, a+b > 1 / a+b < 1 (k is the middle index)
    other-mid         : one of g_i, g_j is the positive combination instead
    min               : 0 in the interior of the convex hull of the three gradients
It is 'maximal' (active) if the fourth function is <= the common value, and 'in' if it lies in the open quadrilateral.

Statements tested (the uniqueness paper section 6):
    T1   each triple has at most one maximal tie in the open quadrilateral
    T1'  each triple has at most one tie in the open quadrilateral (maximal or not)
    T1X  each triple has at most one tie on the traced part of S_{d-1,d+1} inside X_d = H_{d-1} cap H_d cap H_{d+1}
    NB   no birth-type tie with middle index k  (and min a+b over death-type ties)
    DIAG exactly one diagonal carries ridge points (points of S_ij where phi > both other functions)
    J2   exactly two maximal ties, of different triples
"""
import sys, os, json
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'work'))
from sk import Poly, pair_geometry  # noqa: E402


# ---------------------------------------------------------------- construction of quadrilaterals
def quad_from(beta, s):
    """Exterior weights beta (sum 2, each in (0,1)) and linkage parameter s in (0,1) -> (th, beta) or None.
    The prevertex vectors beta_k e^{i th_k} form a closed convex 4-gon (the closure condition); s moves its diagonal."""
    b = np.asarray(beta, float)
    dmin = max(abs(b[0] - b[1]), abs(b[2] - b[3])) + 1e-9
    dmax = min(b[0] + b[1], b[2] + b[3]) - 1e-9
    if dmax <= dmin:
        return None
    d = dmin + s * (dmax - dmin)
    A = np.arccos(np.clip((b[0] ** 2 + d ** 2 - b[1] ** 2) / (2 * b[0] * d), -1, 1))
    v0 = b[0] * np.exp(-1j * A)
    v1 = d - v0
    B = np.arccos(np.clip((b[2] ** 2 + d ** 2 - b[3] ** 2) / (2 * b[2] * d), -1, 1))
    v2 = b[2] * np.exp(1j * (np.pi - B))
    v3 = -d - v2
    th = np.unwrap(np.angle([v0, v1, v2, v3]))
    if not np.all(np.diff(th) > 1e-3) or th[3] - th[0] >= 2 * np.pi - 1e-3:
        return None
    gaps = np.diff(np.concatenate([th, [th[0] + 2 * np.pi]]))
    if gaps.max() >= np.pi - 1e-3:
        return None
    return th - th[0], b


def interior_angles(P):
    return (1 - P.beta) * np.pi


# ---------------------------------------------------------------- tracing S_ij
def trace(P, i, j, N=420, out=0.6, iters=55):
    """Points of S_ij (ordered) for a range covering the quadrilateral plus a margin (fraction 'out' of the diameter)."""
    G = pair_geometry(P, i, j)
    diam = np.abs(P.V[:, None] - P.V[None, :]).max()
    if G['parallel']:
        di = P.d[i]
        ni = 1j * di
        D = (np.conj(di) * (P.V[j] - P.V[i])).imag
        proj = (np.conj(di) * (P.V - P.V[i])).real
        s = np.linspace(proj.min() - out * diam, proj.max() + out * diam, N)
        lo = np.full(N, 1e-9 * D)
        hi = np.full(N, D * (1 - 1e-9))
        f = lambda s_, h_: P.gk(i, P.V[i] + s_ * di + h_ * ni) - P.gk(j, P.V[i] + s_ * di + h_ * ni)
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            pos = f(s, mid) > 0
            lo = np.where(pos, mid, lo)
            hi = np.where(pos, hi, mid)
        z = P.V[i] + s * di + 0.5 * (lo + hi) * ni
        par = s
        param = ('parallel', di, ni, D)
    else:
        p, ei, ej, delta = G['apex'], G['ei'], G['ej'], G['delta']
        sg = np.sign((ej / ei).imag)
        rv = np.abs(P.V - p)
        r = np.linspace(max(1e-6, rv.min() * 0.3), rv.max() + out * diam, N)
        lo = np.full(N, 1e-9)
        hi = np.full(N, delta * (1 - 1e-9))
        zz = lambda r_, a_: p + r_ * ei * np.exp(1j * sg * a_)
        f = lambda r_, a_: P.gk(i, zz(r_, a_)) - P.gk(j, zz(r_, a_))
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            pos = f(r, mid) > 0
            lo = np.where(pos, mid, lo)
            hi = np.where(pos, hi, mid)
        z = zz(r, 0.5 * (lo + hi))
        par = r
        param = ('wedge', p, ei, sg, delta)
    return z, par, param, G


def point_at(P, i, j, param, t, iters=60):
    """The point of S_ij at curve parameter t (radius or abscissa)."""
    if param[0] == 'parallel':
        _, di, ni, D = param
        lo, hi = 1e-9 * D, D * (1 - 1e-9)
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            zz = P.V[i] + t * di + mid * ni
            if P.gk(i, zz)[0] - P.gk(j, zz)[0] > 0:
                lo = mid
            else:
                hi = mid
        return P.V[i] + t * di + 0.5 * (lo + hi) * ni
    _, p, ei, sg, delta = param
    lo, hi = 1e-9, delta * (1 - 1e-9)
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        zz = p + t * ei * np.exp(1j * sg * mid)
        if P.gk(i, zz)[0] - P.gk(j, zz)[0] > 0:
            lo = mid
        else:
            hi = mid
    return p + t * ei * np.exp(1j * sg * 0.5 * (lo + hi))


def in_halfplane(P, m, z):
    return (np.conj(P.d[m]) * (z - P.V[m])).imag >= 0


def classify(P, a, k, b, z):
    G = {m: P.gradk(m, z)[0] for m in (a, k, b)}
    out = dict(typ='min', mid=None, ab=None)
    for (m, u, v) in ((k, a, b), (a, k, b), (b, a, k)):
        M = np.array([[G[u].real, G[v].real], [G[u].imag, G[v].imag]])
        if abs(np.linalg.det(M)) < 1e-14:
            continue
        al, be = np.linalg.solve(M, [G[m].real, G[m].imag])
        if al > 0 and be > 0:
            out = dict(typ=('birth' if al + be < 1 else 'death'), mid=int(m), ab=float(al + be))
    # transversality of S_ak and S_kb at z (angle between grad(g_k-g_a) and grad(g_k-g_b))
    u1, u2 = G[k] - G[a], G[k] - G[b]
    out['sin_cross'] = float(abs((np.conj(u1) * u2).imag) / (abs(u1) * abs(u2)))
    return out


def analyse(P, N=420):
    n = 4
    scale = np.abs(P.V - P.V.mean()).max()
    res = dict(ties=[], diag_ridge={}, cases={}, closure=float(P.closure))
    for (i, j) in ((0, 2), (1, 3)):
        z, par, param, G = trace(P, i, j, N=N)
        res['cases'][(i, j)] = ('parallel' if G['parallel'] else ('case3' if G['delta'] < np.pi / 2 - 1e-12 else 'case4'))
        vals = np.stack([P.gk(m, z) for m in range(n)])
        phi = vals[i]
        ins = P.inside(z)
        ks = [(i + 1) % 4, (j + 1) % 4]
        # ridge points of the diagonal inside the polygon
        ridge = ins & (phi > vals[ks[0]]) & (phi > vals[ks[1]])
        res['diag_ridge'][(i, j)] = int(ridge.sum())
        for k in ks:
            kk = [m for m in ks if m != k][0]
            Xd = in_halfplane(P, (k - 1) % 4, z) & in_halfplane(P, k, z) & in_halfplane(P, (k + 1) % 4, z)
            h = vals[k] - phi
            for q in range(len(z) - 1):
                if not (Xd[q] and Xd[q + 1]):
                    continue
                if np.sign(h[q]) == np.sign(h[q + 1]) or h[q] == 0:
                    continue
                t0, t1 = par[q], par[q + 1]
                s0 = np.sign(h[q])
                for _ in range(45):
                    tm = 0.5 * (t0 + t1)
                    zm = point_at(P, i, j, param, tm)
                    hm = P.gk(k, zm)[0] - P.gk(i, zm)[0]
                    if np.sign(hm) == s0:
                        t0 = tm
                    else:
                        t1 = tm
                zt = point_at(P, i, j, param, 0.5 * (t0 + t1))
                common = P.gk(i, zt)[0]
                fourth = P.gk(kk, zt)[0]
                c = classify(P, i, k, j, zt)
                res['ties'].append(dict(tri=tuple(sorted((i, k, j))), middle=k, diag=(i, j), z=complex(zt),
                                        level=float(common), maximal=bool(fourth <= common + 1e-9),
                                        inside=bool(P.inside(zt)[0]), **c))
    return res


def summarize(P, res):
    tri_in, tri_max, tri_x = {}, {}, {}
    for t in res['ties']:
        tri_x[t['tri']] = tri_x.get(t['tri'], 0) + 1
        if t['inside']:
            tri_in[t['tri']] = tri_in.get(t['tri'], 0) + 1
            if t['maximal']:
                tri_max[t['tri']] = tri_max.get(t['tri'], 0) + 1
    J = sum(tri_max.values())
    births = [t for t in res['ties'] if t['typ'] == 'birth' and t['mid'] == t['middle']]
    births_any = [t for t in res['ties'] if t['typ'] == 'birth']
    othermid = [t for t in res['ties'] if t['typ'] in ('birth', 'death') and t['mid'] != t['middle']]
    deaths_max = [t['ab'] for t in res['ties'] if t['typ'] == 'death' and t['maximal'] and t['inside']]
    deaths_all = [t['ab'] for t in res['ties'] if t['typ'] == 'death']
    ndiag = sum(1 for v in res['diag_ridge'].values() if v > 0)
    return dict(
        T1=all(v <= 1 for v in tri_max.values()),
        T1p=all(v <= 1 for v in tri_in.values()),
        T1X=all(v <= 1 for v in tri_x.values()),
        J=J, J2=(J == 2 and len(tri_max) == 2), ndiag=ndiag,
        births=len(births), births_any=len(births_any), othermid=len(othermid),
        minab_max=(min(deaths_max) if deaths_max else None), minab_all=(min(deaths_all) if deaths_all else None),
        minsin=(min(t['sin_cross'] for t in res['ties']) if res['ties'] else None),
        tri_in=tri_in, tri_max=tri_max, tri_x=tri_x)


def fmt(P, res, S):
    ang = np.round(interior_angles(P) / np.pi, 3)
    lens = np.round(P.len / P.len.max(), 3)
    return ('angles/pi=%s len=%s cases=%s closure=%.1e | J=%d tri_max=%s tri_in=%s tri_X=%s ndiag=%d ridgepts=%s '
            'births=%d other=%d minab(max)=%s minab(all)=%s minsin=%s %s%s%s' % (
                ang, lens, [res['cases'][(0, 2)], res['cases'][(1, 3)]], res['closure'], S['J'], S['tri_max'],
                S['tri_in'], S['tri_x'], S['ndiag'], [res['diag_ridge'][(0, 2)], res['diag_ridge'][(1, 3)]],
                S['births'], S['othermid'],
                None if S['minab_max'] is None else round(S['minab_max'], 4),
                None if S['minab_all'] is None else round(S['minab_all'], 4),
                None if S['minsin'] is None else round(S['minsin'], 4),
                '' if S['T1'] else 'T1-FAIL ', '' if S['T1p'] else "T1'-FAIL ", '' if S['T1X'] else 'T1X-FAIL'))


def run_list(items, label, panels=60, q=8, N=420):
    tot = dict(polys=0, T1=0, T1p=0, T1X=0, J2=0, ndiag1=0, births=0, othermid=0)
    minab = [np.inf, np.inf]
    minsin = np.inf
    for name, (th, beta) in items:
        try:
            P = Poly(th, beta, panels=panels, q=q)
        except AssertionError:
            continue
        res = analyse(P, N=N)
        S = summarize(P, res)
        tot['polys'] += 1
        tot['T1'] += S['T1']
        tot['T1p'] += S['T1p']
        tot['T1X'] += S['T1X']
        tot['J2'] += S['J2']
        tot['ndiag1'] += (S['ndiag'] == 1)
        tot['births'] += S['births']
        tot['othermid'] += S['othermid']
        if S['minab_max'] is not None:
            minab[0] = min(minab[0], S['minab_max'])
        if S['minab_all'] is not None:
            minab[1] = min(minab[1], S['minab_all'])
        if S['minsin'] is not None:
            minsin = min(minsin, S['minsin'])
        print('%-28s %s' % (name, fmt(P, res, S)), flush=True)
        for t in res['ties']:
            if (t['typ'] == 'birth') or (not S['T1']) or (not S['T1p']):
                print('      tie', t['tri'], 'mid', t['middle'], t['typ'], t['mid'], 'a+b=%s' % t['ab'],
                      'max' if t['maximal'] else 'nonmax', 'in' if t['inside'] else 'out', 'level %.5f' % t['level'],
                      'sin %.3f' % t['sin_cross'])
    print('TOTAL %s %s minab(maximal deaths)=%.4f minab(all deaths)=%.4f min sin(crossing)=%.4f' % (
        label, tot, minab[0], minab[1], minsin), flush=True)
    return tot


def family(mode, rng, M):
    items = []
    if mode == 'random':
        while len(items) < M:
            beta = rng.dirichlet(np.ones(4) * rng.choice([0.6, 1.5, 4.0])) * 2
            if beta.min() < 0.02 or beta.max() > 0.98:
                continue
            r = quad_from(beta, rng.uniform(0.02, 0.98))
            if r is not None:
                items.append(('rand%d' % len(items), r))
    elif mode == 'extreme':
        # one or two corners near 0 (needles) or near pi (near-triangles), short edges
        while len(items) < M:
            beta = rng.dirichlet(np.ones(4)) * 2
            k = rng.integers(4)
            if rng.uniform() < 0.5:
                beta[k] = rng.uniform(0.9, 0.975)          # interior angle 0.025..0.1 pi
            else:
                beta[k] = rng.uniform(0.025, 0.08)         # interior angle 0.92..0.975 pi
            rest = [m for m in range(4) if m != k]
            beta[rest] = beta[rest] / beta[rest].sum() * (2 - beta[k])
            if beta.min() < 0.02 or beta.max() > 0.98:
                continue
            r = quad_from(beta, rng.choice([rng.uniform(0.01, 0.1), rng.uniform(0.9, 0.99), rng.uniform(0.1, 0.9)]))
            if r is not None:
                items.append(('ext%d' % len(items), r))
    elif mode == 'trapezoid':
        while len(items) < M:
            b1 = rng.uniform(0.05, 0.95)
            b0 = rng.uniform(0.05, 0.95)
            beta = np.array([b0, b1, 1 - b1, 1 - b0])
            r = quad_from(beta, rng.uniform(0.02, 0.98))
            if r is not None:
                items.append(('trap%d' % len(items), r))
    elif mode == 'isosceles':
        for bb in np.linspace(0.08, 0.92, 15):
            for s in np.linspace(0.04, 0.96, max(2, M // 15)):
                r = quad_from(np.array([bb, bb, 1 - bb, 1 - bb]), s)
                if r is not None:
                    items.append(('iso b=%.2f s=%.2f' % (bb, s), r))
    elif mode == 'parallelogram':
        for bb in np.linspace(0.1, 0.9, 9):
            for s in np.linspace(0.05, 0.95, max(2, M // 9)):
                r = quad_from(np.array([bb, 1 - bb, bb, 1 - bb]), s)
                if r is not None:
                    items.append(('pgram b=%.2f s=%.2f' % (bb, s), r))
    elif mode == 'grid':
        # a structured grid of the 4-parameter family: beta on a simplex grid, s on a grid
        vals = np.linspace(0.1, 0.9, 5)
        for b0 in vals:
            for b1 in vals:
                for b2 in vals:
                    b3 = 2 - b0 - b1 - b2
                    if not (0.05 < b3 < 0.95):
                        continue
                    for s in (0.1, 0.5, 0.9):
                        r = quad_from(np.array([b0, b1, b2, b3]), s)
                        if r is not None:
                            items.append(('grid %.1f %.1f %.1f %.2f s=%.1f' % (b0, b1, b2, b3, s), r))
    return items


if __name__ == '__main__':
    mode = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    M = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    rng = np.random.default_rng(seed)
    print('# q1_sweep mode=%s seed=%d M=%d numpy %s python %s' % (mode, seed, M, np.__version__, sys.version.split()[0]))
    run_list(family(mode, rng, M), '%s seed%d' % (mode, seed))
