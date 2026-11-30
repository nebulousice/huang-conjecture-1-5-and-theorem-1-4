# Lean 4 and numerics archive

Companion archive for two papers:

- *Electrostatic skeletons of convex polygons: Huang's Conjecture 1.5 and Huang's Theorem 1.4* (the existence paper). The Lean files and `ERRATA-DETAIL.md` belong to it.
- *Electrostatic skeletons of convex polygons: uniqueness* (the uniqueness paper). The folder `numerics/` and `NUMERICS-DETAIL.md` belong to it.

All paths below are relative to this folder, `lean4_and_numerics_archive/`.

## Lean 4 (`lean/`)

- `Pipeline/HuangKernel/`: the kernel inequality block of Section 5 of the existence paper (26 theorems checked in the axiom audit), including `kernel_deriv_neg`.
- `Pipeline/HuangLemmaU/`: the unimodality lemma (Lemma 5.2 of the existence paper), parts (a)-(e), and the computation of Remark 5.4 (19 theorems checked in the axiom audit), including `lemmaU`, `lemmaU_support` and `remarkU_support`.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`, Mathlib commit `8ec7bd8e5f837ab7e335374928e18341c4e9f385` (see `lean-toolchain`, `lake-manifest.json`).
- Each module's `REPORT.md` maps the printed statements to Lean names; `axioms.log` is the `#print axioms` output (propext, Classical.choice, Quot.sound only; no sorry).

Build and check (with elan installed), from the folder into which the archive was unpacked:

```
cd lean4_and_numerics_archive/lean
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` prints the statements of `kernel_deriv_neg`, `lemmaU`, `lemmaU_support` and `remarkU_support` and their axioms. Its expected output, with the tool versions, is `lean/Verify.out`: each of the four depends only on `[propext, Classical.choice, Quot.sound]`.

Mathlib is pinned by `lake-manifest.json` (revision above); `lakefile.toml` names the branch `master`, so do not run `lake update`, which would move the pin.

Comments in the `.lean` files are left exactly as they were when the files were checked. They use some development names: `results/huang-conjecture-1-5/paper.tex` (and "paper.tex") is the source `paper.tex` of the earlier release, doi:10.5281/zenodo.24636272 (repository https://github.com/nebulousice/huang-conjecture-1-5), and the line numbers refer to it; "Lean stage 1" and "stage 2" are the modules `HuangKernel` and `HuangLemmaU`; "Lemma K3" is Claim 5.3 of the existence paper. The library name `Pipeline` is kept because the axiom logs and `Verify.out` refer to it. The `build.log` files mentioned in the reports are omitted for size.

`scripts/lean_check.sh <Module>` is the check used during development (it expects the module under `lean/Pipeline/`). Full build logs are omitted for size.

## Errata detail (`ERRATA-DETAIL.md`)

The 15 items of the comparison with Huang's printed proof that Section 10 of the existence paper does not treat, typographical remarks on two of the items it does treat, and a table of where each of the 23 items is treated.

## Numerics (`numerics/`)

Floating-point scripts and their archived outputs for Section 8 ("A numerical sanity check") of the uniqueness paper. They are uncertified evidence only; no proof uses them. Script docstrings name results by their source labels in that paper (for example Lemma O3 is \label{lem:O3}, printed as Lemma 5.10, and Lemma Q1 is \label{lem:Q1}, printed as Lemma 4.1). The parameters and exact counts of every run reported in Section 8 follow; the same text is in `NUMERICS-DETAIL.md`.

The following parts list the detailed counts behind Section 8 ("A numerical sanity check") of *Electrostatic skeletons of convex polygons: uniqueness*. All paths below are relative to the folder `lean4_and_numerics_archive/`. These parts cover the runs reported in Section 8 of the paper; they are numbered part 1, part 2, and so on, to distinguish them from the sections of the paper. The archive also contains scripts and outputs of other exploratory runs (`numerics/work/u1_decisive.py` in its `named` mode with output `u1_named_out.txt`; `u2*`, `u3*`, `u4*`, `u5*` in `numerics/work/`; `nb1b`, `nb2` to `nb6` in `numerics/work-nb/`; `kexp4`, `kexp6` in `numerics/work-kexp/`); these are not described here and are not used in the paper.

**Status.** These are uncertified floating-point experiments. No proof in the paper uses them, and they are not evidence that any open statement of the paper holds. Every count below is read from the archived output file named next to it. Where a run did not record a quantity, the text says so.

**Software.** The header line (first line) of 40 of the output files named below prints `numpy 2.5.5`, and in 39 of them also `python 3.12.10`: all outputs of `numerics/work-quad/` (`out_*_seed*.txt` of `q1_sweep.py`), `numerics/work-nb/` (`out_nb1_*.txt`, `out_nb7.txt`), `numerics/work-k/` (`out_k1_*.txt`, `out_k2_*.txt`, `out_k2b_diag.txt`) and `numerics/work-kexp/` (`out_kexp1_*.txt`, `out_kexp2_*.txt`, `out_kexp5_*.txt`) print both. The header of `numerics/work-quad/out_q2_recheck_N2400.txt` prints numpy only. The outputs of the run on polygons with 4 to 9 edges (`numerics/work/u1_rand_seed101.txt`, `u1_rand_seed102.txt`, `u1_rand_seed103.txt`) and `numerics/work-kexp/out_kexp3_tabulate.txt` have no header line and record no versions. No archived output records the version of scipy, which the scripts import (`u1_decisive.py`: `fsolve`, `linprog`, `ndimage`; `sk.py`: `linprog`). No version other than these is claimed.

### Part 1. Method

- **Green function.** $g$ is computed through the exterior Schwarz–Christoffel map, with the polygon generated from prescribed prevertices, and evaluated as the logarithmic potential of a discretised equilibrium measure (engine `numerics/work/sk.py`). The reflected functions are $g_i = -g \circ \sigma_i$.
- **Polygons with 4 to 9 edges** (part 2 below). Points where three of the $g_i$ agree are located from sign changes on a 130 by 130 grid (`NG=130`, set in the random mode of `numerics/work/u1_decisive.py` at line 198; the default `NG=170` of `analyse` is used only in the `named` mode, whose output `u1_named_out.txt` is not reported) and refined with `scipy.optimize.fsolve` (`xtol=1e-13`). No diagonal arcs are traced in this run.
- **Quadrilaterals.** Diagonal arcs are traced as polar graphs about the apex (Lemma 2.12(b) of the paper), or as graphs across the strip for parallel lines, by bisection on N circles or perpendiculars. The resolution differs by run:

  | Run | Script | N |
  | --- | --- | --- |
  | Structure theorem (part 3) | `numerics/work-quad/q1_sweep.py` | 420 |
  | Reruns of three shapes (part 3) | `numerics/work-quad/q2_recheck.py` | 2400 |
  | Tangent rays (part 4, first run) | `numerics/work-nb/nb1_rays.py`, `analyse(P, N=360)` | 360 |
  | Near-π rerun (part 4, second run; traces the adjacent curves `trace(P, i, j, N=400, ...)`, not diagonal arcs; not reported in Section 8 of the paper) | `numerics/work-nb/nb7_check_k.py` | 400 |
  | Exposure (part 5) | `numerics/work-k/k2_exposure.py` (ties from `nb1_rays.analyse`; `top_point(..., N=360)`) | 360 |
  | Boundary sign tests (part 6) | `numerics/work-kexp/kexp1_pencil.py`, `kexp5_cornercut.py` (ties from `nb1_rays.analyse`), `kexp2_pencilE.py` (`trace(..., N=360)`) | 360 |

- **Sample filter of `nb1_rays.analyse`** (used in parts 4 to 6: the tangent-ray runs of part 4 are the outputs of this routine itself, and the scripts of parts 5 and 6 call it). A diagonal arc is dropped entirely if fewer than 8 of its samples lie inside the polygon, or if fewer than 8 samples satisfy both of the following: distance from the boundary greater than 0.03 times the diameter of the polygon, and absolute value of the derivative of $\varphi$ along the arc (the common value of the two functions that define the arc) greater than $10^{-3}$ times its largest absolute value on the arc. On a kept arc, only the samples satisfying both conditions are used, and ties are searched only at those samples. `q1_sweep.py` (part 3) has no such filter.
- **Zero detection.** A zero of $h_c$ or $h_{c'}$ is detected only where the sampled values at two consecutive points of the traced arc have opposite signs, and it is then refined by bisection. A quantity is "found" when the sampler detects it. So a zero at which $h_c$ does not change sign is missed (for instance a zero of even order, which can occur at a tie with $J_c=0$: by Lemma 5.10(3) of the paper a tie with $J_c=0$ has $\partial_s h_c = 0$, so its zero has order at least 2), and so are two zeros that fall between the same two consecutive samples.
- **"Maximal".** A computed tie is recorded as maximal when the fourth function, evaluated at the computed zero, is at most the common value plus $10^{-9}$ (`q1_sweep.py`).

### Part 2. All convex polygons (4 to 9 edges)

Script `numerics/work/u1_decisive.py`, random mode (the `else` branch of `__main__`, entered by any first argument other than `named`; further arguments `SEED NP NMAX`, with 60 polygons per run and grid `NG=130`; for each polygon the number of edges is drawn uniformly from 4 to `NMAX`); outputs `numerics/work/u1_rand_seed101.txt`, `u1_rand_seed102.txt`, `u1_rand_seed103.txt` (60 polygons each). The outputs have no header and do not record the arguments. The three runs used different values of `NMAX`: replaying the random stream of the script (`default_rng(SEED)`, the draws of the number of edges and of the function `rand_poly`, without building the polygons) reproduces the sequence of the numbers of edges `n` of all 60 polygons printed in each output for `NMAX` = 8 (seed 101), 9 (seed 102) and 7 (seed 103), and for no other value of `NMAX` from 7 to 10. The replay script is not part of the archive.

| Quantity | seed 101 | seed 102 | seed 103 | Total |
| --- | --- | --- | --- | --- |
| Maximal number of edges `NMAX` (from the replay) | 8 | 9 | 7 | |
| Polygons by number of edges 4 / 5 / 6 / 7 / 8 / 9 | 8 / 17 / 13 / 10 / 12 / 0 | 14 / 8 / 9 / 6 / 14 / 9 | 14 / 12 / 19 / 15 / 0 / 0 | 36 / 37 / 41 / 31 / 26 / 9 |
| Polygons | 60 | 60 | 60 | 180 |
| Points where three $g_i$ agree (found) | 754 | 1121 | 605 | 2480 |
| of which maximal | 215 | 250 | 190 | 655 |
| Births (failures of $\alpha+\beta>1$) | 0 | 0 | 0 | 0 |
| Flagged polygons | 4 | 3 | 9 | 16 |

Interior angles lie between $0.01\pi$ and $0.97\pi$. A polygon is flagged when a chamber appeared on the grid as more than one component, or a chamber did not appear next to its own edge. The flags were not resolved, and the run says nothing about connectedness for those 16 polygons.

### Part 3. Quadrilaterals: the structure theorem

Script `numerics/work-quad/q1_sweep.py` (N = 420). Eight batches, outputs `numerics/work-quad/out_*_seed*.txt`:

| Batch (output file) | Shapes | Two maximal ties of different triples (`J2`) | Ridge on exactly one diagonal (`ndiag1`) |
| --- | --- | --- | --- |
| `out_random_seed11.txt` | 70 | 68 | 70 |
| `out_random_seed12.txt` | 70 | 67 | 69 |
| `out_extreme_seed21.txt` | 70 | 65 | 70 |
| `out_extreme_seed22.txt` | 70 | 64 | 69 |
| `out_trapezoid_seed31.txt` | 60 | 59 | 59 |
| `out_isosceles_seed0.txt` | 90 | 71 | 90 |
| `out_parallelogram_seed0.txt` | 45 | 44 | 45 |
| `out_grid_seed0.txt` | 191 | 186 | 189 |
| **Total** | **666** | **624** | **661** |

Findings, all for the ties the sampler found:

- No violation of (T1) or (T1′) in any of the 666 shapes (counters `T1`, `T1p` of the `TOTAL` lines). This counts shapes in which no violation was found, not shapes in which its absence was established.
- In each of the 624 shapes with two maximal ties of different triples, the two triples are the two triples that contain the same diagonal pair.
- Of the 624, ridge points were found on exactly one diagonal pair in 619 (in all 619 on the diagonal pair of the two triples) and on neither diagonal in 5. Only these 619 show the full pattern of the connected case of Theorem 4.7(c) without a four-fold junction.
- Births 0; other middle-index configurations 0.
- Minimum of $\alpha+\beta$: 1.1459 at maximal ties of death type, 1.0026 at all ties of death type.

**The 42 shapes with fewer than two recorded maximal ties.** No maximal tie was recorded in 25 shapes, exactly one in 17, three or more in none. In each of the 42, ridge points were found on exactly one diagonal (186 to 190 sampled points in the 25 shapes without a maximal tie, 54 to 247 in the 17 with one). The output records, per shape, the number of maximal ties found (counted once for each triple) and the number of sampled ridge points of each diagonal; it does not record the positions of the maximal ties.

These 42 are sampler misses. Every convex quadrilateral has at least two maximal ties counted once for each triple: each vertex $v_k$ is an end of a ridge arc of $\{k,k+1\}$ whose other end is a junction at which $k$ and $k+1$ attain $w$ (Lemma 3.4(1),(2), Lemma 4.3(1) and the proof of Lemma 4.4, a part that does not use (G)); a junction of multiplicity three contains two of the four adjacent pairs, and a junction of multiplicity four is a maximal tie of each of the four triples. A recorded count of 0 or 1 therefore means that the sampler missed at least one maximal tie, or, at a four-fold junction, registered fewer than two of its four ties. So the sampler missed a maximal tie in at least 42 of the 666 shapes, a miss rate of at least $42/666 \approx 6.3\%$; shapes with two or more recorded ties may also have missed ties.

**The 5 shapes with two recorded maximal ties and no recorded diagonal ridge:** `rand33` (`out_random_seed12.txt`), `ext52` (`out_extreme_seed22.txt`), `trap22` (`out_trapezoid_seed31.txt`), and the grid shapes `grid 0.1 0.9 0.9 0.10 s=0.5` and `grid 0.9 0.1 0.1 0.90 s=0.5` (`out_grid_seed0.txt`). A four-fold junction (as in a square or a kite) is a maximal tie of each of the four triples; the sampler computes the tie of each triple separately and may register fewer than four of them, and the output does not record whether a shape is of this kind.

**Reruns** (`numerics/work-quad/q2_recheck.py`, N = 2400; output `numerics/work-quad/out_q2_recheck_N2400.txt`). Three of the 47 shapes were run again:

| Shape | Main run | Rerun |
| --- | --- | --- |
| `rand33` (random, seed 12) | two maximal ties, no diagonal ridge | two maximal ties, of triples (1,2,3) and (0,1,3), which contain the diagonal pair (1,3), at distinct points 0.00243 apart with levels −0.417372 and −0.417503; ridge samples per diagonal `{(0, 2): 0, (1, 3): 1}` |
| `ext52` (extreme, seed 22) | two maximal ties, no diagonal ridge | two maximal ties, of triples (0,1,2) and (0,2,3), which contain the diagonal pair (0,2), at distinct points 0.01773 apart with levels −0.212716 and −0.217439; ridge samples per diagonal `{(0, 2): 1, (1, 3): 0}` |
| `ext9` (extreme, seed 21) | one maximal tie, of triple (0,2,3) | a second maximal tie, of triple (0,1,2) (the other triple containing the diagonal pair (0,2)), about 0.0028 from the nearest vertex; ridge samples on the diagonal (0,2) rose from 210 to 1203 |

Triples are written with the 0-based edge indices of the output. The rerun output records the number of ridge samples on each diagonal, not their positions.

So, of the 5 shapes with no recorded diagonal ridge in the main run, two (`rand33`, `ext52`) show the full connected pattern in the rerun (two maximal ties, in the two triples of one diagonal pair, and ridge points on that diagonal pair only), and three (`trap22` and the two grid shapes) were not run again and are unresolved. The other 44 of the 47 shapes were not run again: 41 of them are among the 42 sampler misses, and 3 are the unresolved shapes.

### Part 4. Tangent rays and the type of ties

Script `numerics/work-nb/nb1_rays.py` (N = 360, with the sample filter of part 1). Outputs `numerics/work-nb/out_nb1_*.txt`:

| Output file | Shapes | Arcs kept | Ties found | Minimum type (own branch) | Deaths of the middle index (far branch) |
| --- | --- | --- | --- | --- | --- |
| `out_nb1_random_seed51.txt` | 70 | 128 | 145 | 113 | 32 |
| `out_nb1_extreme_seed52.txt` | 70 | 98 | 117 | 86 | 31 |
| `out_nb1_trapezoid_seed53.txt` | 50 | 62 | 72 | 59 | 13 |
| `out_nb1_isosceles_seed0.txt` | 60 | 60 | 68 | 50 | 18 |
| `out_nb1_parallelogram_seed0.txt` | 45 | 60 | 68 | 54 | 14 |
| `out_nb1_grid_seed0.txt` | 191 | 292 | 372 | 262 | 110 |
| **Total** | **486** | **700 of 972** | **842** | **624** | **218** |

No tie with $J_c \ge 0$ (`BIRTH_mid` 0, `OTHER` 0) and no triple with two ties (`multi` 0) was found. These are the ties found on the kept arcs, at the kept samples. No miss rate was determined for this routine; the miss rate of part 3 belongs to `q1_sweep.py`, which drops no arcs.

**Near-π rerun** (`numerics/work-nb/nb7_check_k.py`, N = 400; output `numerics/work-nb/out_nb7.txt`). In 8 quadrilaterals with an angle close to $\pi$, chosen because the sampler had found points with $J_c \ge 0$ on the adjacent curves $S_{bc}$, $S_{ac}$ beyond the tie, the computation was repeated at higher resolution. At the 65 sampled curve points with $J_c \ge 0$ the largest value of $g_c - g_{c'}$ was −0.1927. On a grid, $J_c > 0$ at 2317 of 80908 samples, and the largest value of $g_c - g_{c'}$ there was −0.1689.

### Part 5. Exposure

Script `numerics/work-k/k2_exposure.py`; outputs `numerics/work-k/out_k2_*.txt`. Kept arcs from `numerics/work-k/out_k1_*.txt` (entry `arcs` of the `TOTAL` line; `k1_farbranch.py` applies the same keep rule to the same shapes, and its tie counts equal those of `out_k2_*` and `out_kexp1_*`).

| Family (output suffix) | Shapes | Triples with exposure evaluated | Diagonal arcs | Arcs kept | Maximal far-branch ties found | Skipped diagonal pairs |
| --- | --- | --- | --- | --- | --- | --- |
| extreme (`extreme_seed302`) | 36 | 144 | 72 | 48 | 11 | 0 |
| isosceles (`isosceles_seed0`) | 30 | 92 | 60 | 30 | 6 | 14 |
| parallelogram (`parallelogram_seed0`) | 27 | 108 | 54 | 24 | 0 | 0 |
| random (`random_seed301`) | 36 | 142 | 72 | 64 | 8 | 1 (`rand35`) |
| trapezoid (`trapezoid_seed303`) | 30 | 118 | 60 | 37 | 4 | 1 (`trap16`) |
| **Total** | **159** | **604 of 636** | **318** | **203** | **29** | **16** |

- **Skips.** In 16 shapes the routine that locates the top point failed on one diagonal arc (`SKIP` lines), and the script then skipped that diagonal pair entirely. So the exposure test was evaluated for 604 of the 636 triples.
- **Scope of the tie search.** Ties were taken from `nb1_rays.analyse`, which kept 203 of the 318 diagonal arcs and, on those, used only the samples of the filter in part 1. So ties were searched on at most 406 of the 636 triples. The statement that none of the 29 ties lies in a parallelogram rests on 24 of the 54 parallelogram arcs.
- **The 29 ties.** All 29 lie in triples that the sampler marked exposed (`far_max_exposed`), as Proposition 6.4 requires. No birth was found (`births` 0), and no triple with a tie on its own branch and a tie on its far branch was found on the arcs on which the script located the critical point $m$ (`lens_cases` 0); the script does not test for two ties on the own branch.
- **Sampler artefacts.** The exposure test classified one triple as exposed in each of the 27 parallelograms (`shapes_exposed {1: 27}`), against Theorem 6.10, and two triples as exposed in 6 of the 30 isosceles trapezoids (`shapes_exposed {1: 24, 2: 6}`), against Corollary 6.7, which allows at most one. In a diagnostic run on 9 parallelograms (`numerics/work-k/k2b_diag.py`, output `numerics/work-k/out_k2b_diag.txt`) the sampled top point of the diagonal arc of a parallel pair lay up to 0.298 from the centre, where Theorem 6.10 puts it.
- **A lower bound for missed ties.** No miss rate was determined for this routine. A lower bound comes from the boundary winding number of $F = (g_a - g_c, g_b - g_c)$ recorded in `numerics/work-kexp/out_kexp1_*.txt` (entry `wind`), which takes only the values −1 and 0. If the sampled winding number is −1, degree theory gives a tie in the open quadrilateral. Triples with winding number −1: 93 (extreme), 76 (isosceles), 62 (parallelogram), 93 (random), 73 (trapezoid), 397 in all. Triples with a tie found (entry `ties_hist`, value 1): 53, 42, 28, 77, 47, 247 in all. So in at least 397 − 247 = 150 of the 636 triples a tie exists, if the sampled winding numbers are right, and was not found; among the 528 triples of non-parallelograms, at least 335 − 219 = 116.

### Part 6. Boundary sign tests for the pencil theorem

Shapes: `kexp1_pencil.py` ran on all 159 shapes of part 5 (636 triples; its parallelogram output is `out_kexp1_parallelogram_seed0.txt`, 27 shapes, 108 triples); `kexp2_pencilE.py` and `kexp5_cornercut.py` ran on the 132 non-parallelograms (528 triples), and the (BZ_c) count below is over these 528. Scripts in `numerics/work-kexp/`; outputs `out_kexp1_*.txt` (condition (BZ_c) on the sampled boundary of the polygon), `out_kexp2_*.txt` (test on the boundary of $E_c$), `out_kexp5_*.txt` (corner-cut test), and the cross-tabulation `out_kexp3_tabulate.txt`.

- **(BZ_c).** Held on the sampled boundary for 433 of the 528 triples: random 106, extreme 119, trapezoid 104, isosceles 104.
- **The 29 triples with a maximal far-branch tie.** `kexp1_pencil.py` recomputes the ties with `nb1_rays.analyse`, the routine of parts 4 and 5, on the same shapes. Its 29 triples with a maximal far-branch tie (random 8, extreme 11, trapezoid 4, isosceles 6) therefore agree with the 29 ties of part 5 automatically; this is not an independent determination. The counts below are counts among these 29 triples only, and carry the qualifications of part 5.
  - (BZ_c) held for 15 of the 29 (random 4, extreme 4, trapezoid 3, isosceles 4).
  - **Corner-cut test** (`kexp5_cornercut.py`). The domain is the polygon minus closed discs about the two far vertices $w^a$, $w^b$, of radius $f$ times the shorter of the two edges at that vertex, for $f$ in (0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.48); the smallest passing $f$ is reported. The value $f = 0$ removes nothing and is the test (BZ_c) itself. Smallest passing $f$ over the 29 triples (entry `farmax`, histogram `hist`): 0 for 15, 0.05 for 2, 0.1 for 3, 0.2 for 3, 0.3 for 1, 0.4 for 1, none for 4. So the test passed for 25 of the 29; 10 of these needed a disc, of radius from 0.05 to 0.4 times the shorter adjacent edge. The test also asks that $g_b > g_a$ at the sampled points of the disc about $w^b$ and $g_a > g_b$ at the sampled points of the disc about $w^a$. It was not checked that these domains are simply connected, and that they contain every tie was tested only at sampled points of the removed discs; so this does not verify the hypothesis of Corollary 7.5, which needs a simply connected domain containing every tie.
  - **At least one of the three tests** (on the boundary of the polygon, on the boundary of $E_c$, on a corner-cut boundary) held for 26 of the 29 triples. Three failed all three: `rand18` triple 3 and `rand8` triple 0 (`random_seed301`), and `ext8` triple 2 (`extreme_seed302`) (0-based labels of the output).
- **Test on the boundary of $E_c$** (`kexp2_pencilE.py`). Not run for 60 of the 528 triples (entry `skipped`: random 2, extreme 0, trapezoid 2, isosceles 56): the 32 triples of the 16 diagonal arcs on which the top point was not located, and 28 triples of isosceles trapezoids on which the routine for the boundary of $E_c$ failed. It was run for each of the 14 of the 29 triples at which (BZ_c) failed.

These are sampled tests of boundary signs, not verifications of the hypotheses of Theorem 7.7.
