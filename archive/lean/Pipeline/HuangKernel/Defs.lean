import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Huang Conjecture 1.5, kernel step: definitions

Source: `results/huang-conjecture-1-5/paper.tex`, subsection "Proof of (c)" (lines 497--553).

* `Q σ τ = cosh σ - cos τ`, `k σ τ = sin τ / Q σ τ` (the kernel of eq. (K1));
* `I δ θ = [θ - δ, θ]` (the printed `I_θ`);
* `lam δ θ`, the multiplier `λ(θ)` with its three printed cases.

The paper fixes `0 < δ < π` and `θ ∈ (π, π + δ)`; these appear below as explicit hypotheses.
-/

namespace Pipeline.HuangKernel

open Real Set

/-- `Q(σ, τ) = cosh σ - cos τ`. -/
noncomputable def Q (σ τ : ℝ) : ℝ := cosh σ - cos τ

/-- The kernel `k(σ, τ) = sin τ / (cosh σ - cos τ)`. -/
noncomputable def k (σ τ : ℝ) : ℝ := sin τ / Q σ τ

/-- `I_θ = [θ - δ, θ]`. -/
def I (δ θ : ℝ) : Set ℝ := Icc (θ - δ) θ

/-- The multiplier `λ(θ)` (printed as three cases:
`-cot (θ - δ)` for `θ < δ + π/2`, `0` for `δ + π/2 ≤ θ ≤ 3π/2`, `-cot θ` for `θ > 3π/2`).
Lean's `if` chain tests the cases in the printed order; `lam_case1`, `lam_case2`, `lam_case3`
show that it agrees with each printed case (the third needs `δ < π`, which is the printed
disjointness argument). -/
noncomputable def lam (δ θ : ℝ) : ℝ :=
  if θ < δ + π / 2 then -cot (θ - δ)
  else if θ ≤ 3 * π / 2 then 0
  else -cot θ

/-! ## The three printed cases of `λ(θ)` -/

/-- Printed case `θ < δ + π/2`: `λ(θ) = -cot (θ - δ)`. -/
theorem lam_case3 {δ θ : ℝ} (h : θ < δ + π / 2) : lam δ θ = -cot (θ - δ) := by
  simp [lam, h]

/-- Printed case `δ + π/2 ≤ θ ≤ 3π/2`: `λ(θ) = 0`. -/
theorem lam_case1 {δ θ : ℝ} (h1 : δ + π / 2 ≤ θ) (h2 : θ ≤ 3 * π / 2) : lam δ θ = 0 := by
  simp [lam, not_lt.mpr h1, h2]

/-- Printed case `θ > 3π/2`: `λ(θ) = -cot θ` (uses `δ < π`). -/
theorem lam_case2 {δ θ : ℝ} (hδπ : δ < π) (h : 3 * π / 2 < θ) : lam δ θ = -cot θ := by
  have h1 : ¬ θ < δ + π / 2 := by intro h'; linarith
  have h2 : ¬ θ ≤ 3 * π / 2 := not_le.mpr h
  simp [lam, h1, h2]

/-- "The three cases are disjoint ...: `θ < δ + π/2` and `θ > 3π/2` cannot both hold,
because `δ < π`." -/
theorem lam_cases_disjoint {δ θ : ℝ} (hδπ : δ < π) : ¬ (θ < δ + π / 2 ∧ 3 * π / 2 < θ) := by
  rintro ⟨h1, h2⟩
  linarith

/-- "... and exhaust `(π, π + δ)`." -/
theorem lam_cases_exhaust (δ θ : ℝ) :
    θ < δ + π / 2 ∨ (δ + π / 2 ≤ θ ∧ θ ≤ 3 * π / 2) ∨ 3 * π / 2 < θ := by
  rcases lt_or_ge θ (δ + π / 2) with h | h
  · exact Or.inl h
  · rcases le_or_gt θ (3 * π / 2) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr h')

/-! ## `I_θ ⊂ (0, 2π)` and `Q > 0` on `ℝ × I_θ` -/

/-- "Since `θ - δ > π - δ > 0` and `θ < π + δ < 2π`, we have `I_θ ⊂ (0, 2π)`." -/
theorem I_subset {δ θ : ℝ} (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ) :
    I δ θ ⊆ Ioo 0 (2 * π) := by
  rintro τ ⟨h1, h2⟩
  constructor <;> linarith

/-- `cos τ < 1` for `τ ∈ (0, 2π)`. -/
theorem cos_lt_one_of_mem_Ioo {τ : ℝ} (h : τ ∈ Ioo 0 (2 * π)) : cos τ < 1 := by
  rcases h with ⟨h1, h2⟩
  refine lt_of_le_of_ne (cos_le_one τ) ?_
  intro heq
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h2).1 heq
  linarith

/-- "`Q := cosh σ - cos τ > 0` for all `σ ∈ ℝ`, `τ ∈ I_θ`." -/
theorem Q_pos {δ θ τ : ℝ} (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (σ : ℝ) (hτ : τ ∈ I δ θ) : 0 < Q σ τ := by
  have h1 := cos_lt_one_of_mem_Ioo (I_subset hδπ hθ1 hθ2 hτ)
  have h2 := one_le_cosh σ
  unfold Q
  linarith

end Pipeline.HuangKernel
