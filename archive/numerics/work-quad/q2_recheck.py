"""Q2 (floats, exploration only). Re-run flagged shapes of the Q1 sweep at higher resolution along the diagonals.
Flags: ndiag=0 (no diagonal ridge point found; expected near the transition locus, where the ridge is shorter than the
grid spacing) and J=1 or J=0 (a junction missed; expected next to a very short edge). Usage: python q2_recheck.py N"""
import sys
import numpy as np
import q1_sweep as Q

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2400
targets = [('random', 12, 70, 'rand33'), ('extreme', 22, 70, 'ext52'), ('extreme', 21, 70, 'ext9')]
print('# q2_recheck N=%d numpy %s' % (N, np.__version__))
for mode, seed, M, name in targets:
    items = [it for it in Q.family(mode, np.random.default_rng(seed), M) if it[0] == name]
    Q.run_list(items, '%s seed%d %s N=%d' % (mode, seed, name, N), panels=80, q=8, N=N)
    for nm, (th, beta) in items:
        P = Q.Poly(th, beta, panels=80, q=8)
        res = Q.analyse(P, N=N)
        for t in res['ties']:
            print('   tie', t['tri'], 'max' if t['maximal'] else 'nonmax', 'in' if t['inside'] else 'out',
                  'z=(%.6f,%.6f)' % (t['z'].real, t['z'].imag), 'level %.6f' % t['level'], t['typ'], 'a+b=%s' % t['ab'])
        print('   diag ridge points', res['diag_ridge'], ' vertices', np.round(P.V, 4).tolist(), flush=True)
