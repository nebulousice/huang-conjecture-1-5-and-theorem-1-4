import Pipeline.HuangLemmaU.LemmaU

/-!
# Huang Conjecture 1.5: Lemma U, "Unimodality on circles about the apex" (Lean stage 2)

Source: `results/huang-conjecture-1-5/paper.tex`, Lemma `lem:U` (lines 451--471), its proof
(lines 473--572) and Remark `rem:U` (lines 574--576); Lemma `lem:D`(b) (lines 302--319) for the
differentiation under the integral. Builds on `Pipeline.HuangKernel` (stage 1: the kernel `k`, the
multiplier `lam`, Lemma K3 and `kernel_deriv_neg`), which is imported unchanged.

Main theorems:
* `lemmaU` — Lemma U (a)--(e) for a finite Borel measure `ν` on `ℂ`, any compact `F ⊂ W` with
  `ν Fᶜ = 0`, hypothesis (N), `0 < δ < π`, `r > 0`.
* `lemmaU_support` — the same with `F = supp ν` (Mathlib's `Measure.support`): the printed
  statement.
* `remarkU`, `remarkU_support` — Remark `rem:U`: for `ν` carried by `ρ_0`, `G'(π) = 0`.

Nothing is assumed beyond the printed hypotheses: part (a) (differentiation under the integral)
is proved, not assumed.

Files (import chain `Basic → DiffUnder → LemmaU ← Crossing`, kept shallow on purpose: Lake
replays every dependency's warnings in each dependent job, so a deep chain made `build.log`
exceed 150 MB):
* `Basic.lean` — Part Defs: `W`, `ray0`, `rayδ`, `pot` (= `p_ν`), `G`, `Θ` (= `Θ_r`), `σx`
  (= `σ_x`). Part Geometry: `θ_x = arg x` (`arg_mem_of_mem_W`, `polar_arg`,
  `arg_unique_of_mem_W`); the rays; `(δ, 2π) ⊂ Θ_r` (`Ioo_subset_Θ`); `Θ_r` open (`isOpen_Θ`);
  `2π ∈ Θ_r` iff `r ∉ F`. Part Calculus: the integrand `log |re^{iθ} - x|` and its first two
  `θ`-derivatives `φ2`, `φ3` in coordinates, their bounds, and (K1):
  `φ2 = (1/2) k(σ_x, θ - θ_x)`, `φ3 = (1/2) ∂_τ k(σ_x, θ - θ_x)` for `x ≠ 0`
  (`φ2_eq_k`, `φ3_eq_dk`); the apex terms vanish.
* `DiffUnder.lean` — Part DiffUnder: Lemma D(b) for `G` (`hasDerivAt_G`, `hasDerivAt_derivG`).
  Part PartA: Lemma U(a) (`partA`); sign criteria for `G'`; (N) gives `ν(F \ {0}) > 0`.
* `Crossing.lean` — the counting step of (c) as an abstract single-crossing lemma.
* `LemmaU.lean` — Part PartsBE: (b) (`partB_pos`, `partB_neg`), `G'' + λG' < 0`
  (`partC_ineq`), the endpoint signs in (d) (`derivG_delta_pos`, `derivG_two_pi_neg`), Remark
  `rem:U` (`remarkU`). Part LemmaU: assembly (`lemmaU`, `lemmaU_support`, `remarkU_support`).
-/

#print axioms Pipeline.HuangLemmaU.Ioo_subset_Θ
#print axioms Pipeline.HuangLemmaU.arg_mem_of_mem_W
#print axioms Pipeline.HuangLemmaU.arg_unique_of_mem_W
#print axioms Pipeline.HuangLemmaU.φ2_eq_k
#print axioms Pipeline.HuangLemmaU.φ3_eq_dk
#print axioms Pipeline.HuangLemmaU.hasDerivAt_G
#print axioms Pipeline.HuangLemmaU.hasDerivAt_derivG
#print axioms Pipeline.HuangLemmaU.partA
#print axioms Pipeline.HuangLemmaU.measure_diff_zero_pos
#print axioms Pipeline.HuangLemmaU.unique_zero_of_down_crossings
#print axioms Pipeline.HuangLemmaU.partB_pos
#print axioms Pipeline.HuangLemmaU.partB_neg
#print axioms Pipeline.HuangLemmaU.partC_ineq
#print axioms Pipeline.HuangLemmaU.derivG_delta_pos
#print axioms Pipeline.HuangLemmaU.derivG_two_pi_neg
#print axioms Pipeline.HuangLemmaU.remarkU
#print axioms Pipeline.HuangLemmaU.remarkU_support
#print axioms Pipeline.HuangLemmaU.lemmaU_support
#print axioms Pipeline.HuangLemmaU.lemmaU
