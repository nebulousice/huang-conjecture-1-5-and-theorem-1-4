import Pipeline.HuangKernel.Defs
import Pipeline.HuangKernel.K2b
import Pipeline.HuangKernel.K2
import Pipeline.HuangKernel.K3
import Pipeline.HuangKernel.KernelIneq

/-!
# Huang Conjecture 1.5: the kernel step of "Proof of (c)" (Lean stage 1)

Source: `results/huang-conjecture-1-5/paper.tex`, lines 497--553 (subsection "Proof of (c)":
the identities (K2), (K2b), the multiplier `λ(θ)`, Lemma K3, and "The kernel inequality").
Lemma U itself and "Consequence for G" are not formalized here.

Setting: `0 < δ < π`, `θ ∈ (π, π + δ)`, `I_θ = [θ - δ, θ]`, `Q = cosh σ - cos τ`,
`k = sin τ / Q`, `∂_τ k = deriv (fun t => k σ t) τ`.

Files:
* `Defs.lean` — `Q`, `k`, `I`, `lam`; the three printed cases of `λ(θ)` (`lam_case1/2/3`),
  their disjointness and exhaustion; `I_θ ⊂ (0, 2π)` (`I_subset`); `Q > 0` (`Q_pos`).
* `K2b.lean` — (K2b): `K2b` (polynomial in `c, s, λ`), `K2b_trig` (with `cos τ`, `sin τ`).
* `K2.lean` — `∂_τ Q = sin τ` (`hasDerivAt_Q`); `∂_τ k` in both printed forms
  (`hasDerivAt_k`, `numerator_eq`, `hasDerivAt_k'`, `deriv_k`); (K2) (`K2`, `K2_on_I`).
* `K3.lean` — Lemma K3 (`K3`) through its three printed cases (`K3_case1/2/3`), and the
  printed side remarks (`case1_of_delta_le`, `case2_forces`, `case3_forces`).
* `KernelIneq.lean` — the kernel inequality (`kernel_ineq`), the printed chain
  `Q²(∂_τ k + λk) ≤ (1 - cos τ)(λ sin τ - 1) < 0` (`kernel_chain`), and
  `∂_τ k + λ k < 0` (`kernel_deriv_neg`).
-/

#print axioms Pipeline.HuangKernel.K2b
#print axioms Pipeline.HuangKernel.K2b_trig
#print axioms Pipeline.HuangKernel.lam_case1
#print axioms Pipeline.HuangKernel.lam_case2
#print axioms Pipeline.HuangKernel.lam_case3
#print axioms Pipeline.HuangKernel.lam_cases_disjoint
#print axioms Pipeline.HuangKernel.lam_cases_exhaust
#print axioms Pipeline.HuangKernel.I_subset
#print axioms Pipeline.HuangKernel.Q_pos
#print axioms Pipeline.HuangKernel.hasDerivAt_Q
#print axioms Pipeline.HuangKernel.hasDerivAt_k
#print axioms Pipeline.HuangKernel.numerator_eq
#print axioms Pipeline.HuangKernel.hasDerivAt_k'
#print axioms Pipeline.HuangKernel.deriv_k
#print axioms Pipeline.HuangKernel.K2
#print axioms Pipeline.HuangKernel.K2_on_I
#print axioms Pipeline.HuangKernel.case1_of_delta_le
#print axioms Pipeline.HuangKernel.case2_forces
#print axioms Pipeline.HuangKernel.case3_forces
#print axioms Pipeline.HuangKernel.K3_case1
#print axioms Pipeline.HuangKernel.K3_case2
#print axioms Pipeline.HuangKernel.K3_case3
#print axioms Pipeline.HuangKernel.K3
#print axioms Pipeline.HuangKernel.kernel_ineq
#print axioms Pipeline.HuangKernel.kernel_chain
#print axioms Pipeline.HuangKernel.kernel_deriv_neg
