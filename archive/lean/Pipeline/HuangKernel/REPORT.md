# Module HuangKernel (kernel inequality): report

Run of 2026-11-29: `bash scripts/lean_check.sh HuangKernel` passes, with 26 theorems checked on standard axioms only.

## Source

`paper.tex` of the earlier release (doi:10.5281/zenodo.24636272; line numbers refer to the source at the time of formalization), lines 497–553: the identities (K2) and (K2b), the multiplier λ(θ), Lemma K3 and the kernel inequality. Lemma U and "Consequence for G" are out of scope; this module stops before them.

## Versions

- Lean 4.37.0-rc1 (toolchain leanprover/lean4:v4.37.0-rc1, commit 0b77e12952ad39077d80d8bd6b66d601f225c321).
- Mathlib rev 8ec7bd8e5f837ab7e335374928e18341c4e9f385.

## Printed item → Lean theorem

| Printed item | Lean |
| --- | --- |
| I_θ ⊂ (0, 2π); Q > 0 | `I_subset`, `Q_pos` (Defs.lean) |
| (K2b) | `K2b`, `K2b_trig` (K2b.lean) |
| ∂_τ Q = sin τ; ∂_τ k formula | `hasDerivAt_Q`, `hasDerivAt_k`, `numerator_eq`, `hasDerivAt_k'`, `deriv_k` (K2.lean) |
| (K2), with real `deriv` | `K2` (assumes only Q ≠ 0), `K2_on_I` (K2.lean) |
| λ(θ): the three cases, disjoint and exhaustive | `lam_case1`–`lam_case3`, `lam_cases_disjoint`, `lam_cases_exhaust` (Defs.lean) |
| The side remarks on the cases | `case1_of_delta_le`, `case2_forces`, `case3_forces` (K3.lean) |
| Lemma K3 (printed as Claim 5.3 in the existence paper), Cases 1–3, then (i) and (ii) | `K3_case1`, `K3_case2`, `K3_case3`, `K3` (K3.lean) |
| The kernel inequality, the chain, and ∂_τ k + λk < 0 | `kernel_ineq`, `kernel_chain`, `kernel_deriv_neg` (KernelIneq.lean) |

## Deviations

None in substance.
- Some auxiliary lemmas use weaker hypotheses, which makes them stronger statements. The main theorems carry exactly the paper's hypotheses.
- λ(θ) is written as an `if` chain, which is proved equal to the printed cases.
- Lean's x/0 = 0 is never used, because Q ≠ 0 is assumed wherever k appears.
- The module is registered by `import Pipeline.HuangKernel.Main` in `lean/Pipeline.lean`. The lakefile declares one library, so it needed no change.
- No printed step was false or incomplete.

## Result

All 26 theorems are formalized. None are stated without proof, and none are infeasible. `build.log` and `axioms.log` were written by the script; neither was edited by hand.
