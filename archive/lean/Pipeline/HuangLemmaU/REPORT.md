# Module HuangLemmaU (Lemma U): report

**Status: formalized.** `bash scripts/lean_check.sh HuangLemmaU` passes: no `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), 19 theorems checked.

**Source.** `paper.tex` of the earlier release (doi:10.5281/zenodo.24636272; line numbers refer to the source at the time of formalization):
- Lemma lem:U (printed Lemma 8.1), lines 451–471;
- its proof, lines 473–572;
- Remark rem:U, lines 574–576;
- Lemma lem:D(b), lines 302–319;
- the definition of p_ν, lines 257–260.

It builds on the module `Pipeline.HuangKernel`, imported unchanged through `KernelIneq`.

**Versions.** Lean 4.37.0-rc1 (commit 0b77e129…), Mathlib 8ec7bd8e5f837ab7e335374928e18341c4e9f385.

## What is machine-checked

- Lemma U (a)–(e), as `lemmaU` (any compact F ⊂ W with ν(Fᶜ) = 0) and `lemmaU_support` (F = supp ν, the printed form).
- Remark rem:U, as `remarkU` and `remarkU_support`.
- Lemma D(b) for G, as `hasDerivAt_G` and `hasDerivAt_derivG`.

**What is assumed.** Nothing beyond the printed hypotheses: 0 < δ < π; ν a finite Borel measure on ℂ; F compact, F ⊂ W, carrying ν; (N); r > 0.

## Printed item → Lean

| Printed item | Lean |
| --- | --- |
| θ_x (x = \|x\|e^{iθ_x}, θ_x ∈ [0,δ]) | `Complex.arg x`: `arg_mem_of_mem_W`, `polar_arg`, `arg_unique_of_mem_W` (Basic.lean) |
| (δ,2π) ⊂ Θ_r | `Ioo_subset_Θ` (Basic.lean) |
| (K1) and the G″ integrand | `φ2_eq_k`, `φ3_eq_dk`, `Q_eq`, `cosh_σx` (Basic.lean) |
| Atom at the apex contributes nothing | `φ2_zero`, `φ3_zero` (Basic.lean) |
| Lemma D(b) | `exists_sep`, `abs_φ2_le`, `abs_φ3_le`, `hasDerivAt_G`, `hasDerivAt_derivG` (DiffUnder.lean) |
| (a) formulas (K1G) | `partA` (DiffUnder.lean) |
| (N) ⇒ ν(F∖{0}) > 0 | `measure_diff_zero_pos` (DiffUnder.lean) |
| (b) | `partB_pos`, `partB_neg` (LemmaU.lean) |
| (c) G″+λG′<0 | `partC_ineq`, using HuangKernel `kernel_deriv_neg` |
| (c) counting | `unique_zero_of_down_crossings` (Crossing.lean) |
| (d) endpoint signs | `derivG_delta_pos`, `derivG_two_pi_neg` |
| (c) "hence", (d), (e) | assembled in `lemmaU` |
| Remark rem:U | `remarkU` |

## Deviations (none weakens the statement)

1. θ_x is `Complex.arg x`, proved equal to the printed θ_x on W∖{0}.
2. `lemmaU` allows any compact F ⊂ W carrying ν; `lemmaU_support` is the printed case F = supp ν.
3. (a) is stated with `HasDerivAt` for G and G′, which is stronger than equalities of `deriv`. Continuity of G″ is not claimed, since Lemma U does not claim it.
4. The counting proof in (c) takes the first point where G′ ≤ 0 and the first point after it where G′ ≥ 0, instead of proving that the zero set is finite; same hypotheses and conclusion.
5. Lemma D(a) (the gradient on ℂ∖F) is not needed for Lemma U and is out of scope.
6. `pot` uses Mathlib's `Real.log`, with log 0 = 0; this convention is never reached, because every statement evaluates G at points re^{iθ} ∉ F.

**False steps.** None. Every printed step was formalized as written.

## Files

The import chain is kept shallow (`Basic → DiffUnder → LemmaU ← Crossing`; Main imports LemmaU), because Lake replays dependency warnings and a deep chain produced a 154 MB `build.log`.
- `Basic.lean`: definitions, geometry, pointwise calculus.
- `DiffUnder.lean`: Lemma D(b) and part (a).
- `Crossing.lean`: the counting step.
- `LemmaU.lean`: parts (b)–(e) and the assembly.
- `Main.lean`: the 19 `#print axioms` lines.

`build.log` and `axioms.log` are written by `scripts/lean_check.sh`; a version block is appended to `build.log` by commands. Neither is edited by hand.

**Registration.** `import Pipeline.HuangLemmaU.Main` in `lean/Pipeline.lean`. No novelty is claimed.

