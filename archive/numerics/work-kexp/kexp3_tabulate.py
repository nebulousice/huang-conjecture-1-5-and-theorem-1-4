"""KEXP3: tabulate the outputs of kexp1_pencil.py and kexp2_pencilE.py (floats, exploration only)."""
import re, glob, os, ast
HERE = os.path.dirname(os.path.abspath(__file__))
for fam in ('random_seed301', 'extreme_seed302', 'trapezoid_seed303', 'isosceles_seed0'):
    f1 = open(os.path.join(HERE, 'out_kexp1_%s.txt' % fam)).read().splitlines()
    f2 = open(os.path.join(HERE, 'out_kexp2_%s.txt' % fam)).read().splitlines()
    F1, F2, FM = {}, {}, set()
    for l in f1:
        m = re.match(r"BZ-FAIL (.*) c=(\d) exposed=(\w+) margin=\S+ wind=(-?\d) ties=(\d) farmax=(\d) worst=(\d+) mu in \[(\S+), (\S+)\] \((\d+) values\)", l)
        if m:
            F1[(m.group(1), int(m.group(2)))] = dict(exposed=m.group(3) == 'True', farmax=int(m.group(6)), nbad=int(m.group(10)))
    for l in f2:
        m = re.match(r"BZE-FAIL (.*) c=(\d) exposed=(\w+) margin=\S+ ridge_cc'=(\d+)/(\d+) worst=(\d+) mu in \[(\S+), (\S+)\] \((\d+) values\)", l)
        if m:
            F2[(m.group(1), int(m.group(2)))] = dict(exposed=m.group(3) == 'True', ridge=int(m.group(4)), nbad=int(m.group(9)))
    T1 = ast.literal_eval([l for l in f1 if l.startswith('TOTAL')][0][6:])
    t2 = [l for l in f2 if l.startswith('TOTAL')]
    T2 = ast.literal_eval(t2[0][6:]) if t2 else None
    e1 = {k for k, v in F1.items() if v['exposed']}
    e2 = {k for k, v in F2.items() if v['exposed']}
    fm1 = {k for k, v in F1.items() if v['farmax']}
    print(fam)
    print('  kexp1: triples %d exposed %d (BZ holds %d) nonexposed %d (BZ holds %d) farmax %d (BZ holds %d)' % (
        T1['triples'], T1['exposed'], T1['bz_exposed'], T1['nonexposed'], T1['bz_nonexposed'], T1['farmax'], T1['bz_farmax']))
    if T2:
        print('  kexp2: triples %d exposed %d (BZE holds %d) nonexposed %d (BZE holds %d) skipped %d; exposed with cc\' ridge on A\' %d; exposed without %d (BZE holds %d)' % (
            T2['triples'], T2['exposed'], T2['bzE_exposed'], T2['nonexposed'], T2['bzE_nonexposed'], T2['skipped'],
            T2['exposed_with_ccp_ridge'], T2['exposed_no_ridge'], T2['bzE_exposed_no_ridge']))
        print('  exposed triples failing both tests: %d  %s' % (len(e1 & e2), sorted(e1 & e2)))
        print('  farmax triples failing BZ: %d, of these also failing BZE: %d  %s' % (len(fm1), len(fm1 & set(F2)), sorted(fm1 & set(F2))))
    else:
        print('  kexp2 not finished')
    f5 = open(os.path.join(HERE, 'out_kexp5_%s.txt' % fam)).read().splitlines()
    F5 = set()
    for l in f5:
        m = re.match(r"CUT-FAIL (.*) c=(\d) exposed=(\w+) farmax=(\d)", l)
        if m and int(m.group(4)):
            F5.add((m.group(1), int(m.group(2))))
    print('  farmax triples failing kexp5: %d %s; failing kexp1, kexp2 and kexp5: %d %s' % (
        len(F5), sorted(F5), len(F5 & fm1 & set(F2)), sorted(F5 & fm1 & set(F2))))
