import Pipeline.HuangKernel.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Huang Conjecture 1.5, kernel step: the identity (K2)

Printed (paper.tex, "An identity"): since `∂_τ Q = sin τ`,
`∂_τ k = (cos τ Q - sin² τ)/Q² = (cosh σ cos τ - cos² τ - sin² τ)/Q² = (cosh σ cos τ - 1)/Q²`,
hence, for every real `λ`,
`Q² (∂_τ k + λ k) = cosh σ (cos τ + λ sin τ) - 1 - λ sin τ cos τ`.     (K2)

`∂_τ k` is Mathlib's `deriv (fun t => k σ t) τ`, the derivative in `τ` with `σ` fixed.
The identities hold wherever `Q σ τ ≠ 0`; `K2_on_I` restates (K2) under the paper's hypotheses
(`0 < δ < π`, `θ ∈ (π, π + δ)`, `τ ∈ I_θ`), where `Q > 0` by `Q_pos`.
-/

namespace Pipeline.HuangKernel

open Real

/-- `∂_τ Q = sin τ`. -/
theorem hasDerivAt_Q (σ τ : ℝ) : HasDerivAt (fun t => Q σ t) (sin τ) τ := by
  have h := (hasDerivAt_cos τ).const_sub (cosh σ)
  simpa [Q] using h

/-- First printed form: `∂_τ k = (cos τ Q - sin² τ) / Q²` (quotient rule). -/
theorem hasDerivAt_k (σ τ : ℝ) (hQ : Q σ τ ≠ 0) :
    HasDerivAt (fun t => k σ t) ((cos τ * Q σ τ - sin τ ^ 2) / Q σ τ ^ 2) τ := by
  have h := (hasDerivAt_sin τ).div (hasDerivAt_Q σ τ) hQ
  have hf : (fun t => k σ t) = (fun t => sin t / Q σ t) := rfl
  rw [hf]
  convert h using 1
  ring

/-- The two printed forms of `∂_τ k` agree: `cos τ Q - sin² τ = cosh σ cos τ - 1`. -/
theorem numerator_eq (σ τ : ℝ) : cos τ * Q σ τ - sin τ ^ 2 = cosh σ * cos τ - 1 := by
  unfold Q
  linear_combination -(sin_sq_add_cos_sq τ)

/-- Final printed form: `∂_τ k = (cosh σ cos τ - 1) / Q²`. -/
theorem hasDerivAt_k' (σ τ : ℝ) (hQ : Q σ τ ≠ 0) :
    HasDerivAt (fun t => k σ t) ((cosh σ * cos τ - 1) / Q σ τ ^ 2) τ := by
  rw [← numerator_eq]
  exact hasDerivAt_k σ τ hQ

/-- `deriv` form: `∂_τ k = (cosh σ cos τ - 1) / Q²`. -/
theorem deriv_k (σ τ : ℝ) (hQ : Q σ τ ≠ 0) :
    deriv (fun t => k σ t) τ = (cosh σ * cos τ - 1) / Q σ τ ^ 2 :=
  (hasDerivAt_k' σ τ hQ).deriv

/-- (K2): for every real `λ`, `Q² (∂_τ k + λ k) = cosh σ (cos τ + λ sin τ) - 1 - λ sin τ cos τ`,
wherever `Q σ τ ≠ 0`. -/
theorem K2 (σ τ l : ℝ) (hQ : Q σ τ ≠ 0) :
    Q σ τ ^ 2 * (deriv (fun t => k σ t) τ + l * k σ τ)
      = cosh σ * (cos τ + l * sin τ) - 1 - l * sin τ * cos τ := by
  rw [deriv_k σ τ hQ]
  have hQ2 : Q σ τ ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  have e1 : Q σ τ ^ 2 * ((cosh σ * cos τ - 1) / Q σ τ ^ 2) = cosh σ * cos τ - 1 := by
    field_simp
  have e2 : Q σ τ ^ 2 * (l * k σ τ) = l * sin τ * Q σ τ := by
    unfold k
    field_simp
  rw [mul_add, e1, e2]
  unfold Q
  ring

/-- (K2) under the paper's hypotheses: `0 < δ < π`, `θ ∈ (π, π + δ)`, `σ ∈ ℝ`, `τ ∈ I_θ`,
every real `λ`. -/
theorem K2_on_I {δ θ τ : ℝ} (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (σ l : ℝ) (hτ : τ ∈ I δ θ) :
    Q σ τ ^ 2 * (deriv (fun t => k σ t) τ + l * k σ τ)
      = cosh σ * (cos τ + l * sin τ) - 1 - l * sin τ * cos τ :=
  K2 σ τ l (Q_pos hδπ hθ1 hθ2 σ hτ).ne'

end Pipeline.HuangKernel
