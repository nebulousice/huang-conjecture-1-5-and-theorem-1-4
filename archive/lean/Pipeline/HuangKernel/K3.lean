import Pipeline.HuangKernel.Defs

/-!
# Huang Conjecture 1.5, kernel step: Lemma K3

Printed (paper.tex, Lemma `lem:K3`): for `θ ∈ (π, π + δ)`, `λ = λ(θ)` and all `τ ∈ I_θ`:
(i) `cos τ + λ sin τ ≤ 0`, and (ii) `λ sin τ < 1`.

The proof follows the printed three cases:
* Case 1 (`δ + π/2 ≤ θ ≤ 3π/2`, `λ = 0`): `K3_case1`;
* Case 2 (`θ > 3π/2`, `γ = 2π - θ`, `λ = cot γ`): `K3_case2`;
* Case 3 (`θ < δ + π/2`, `γ' = θ - δ`, `λ = -cot γ'`): `K3_case3`.
-/

namespace Pipeline.HuangKernel

open Real Set

/-- "When `δ ≤ π/2`, every `θ ∈ (π, π + δ)` is in [Case 1]." -/
theorem case1_of_delta_le {δ θ : ℝ} (hδ : δ ≤ π / 2) (hθ1 : π < θ) (hθ2 : θ < π + δ) :
    δ + π / 2 ≤ θ ∧ θ ≤ 3 * π / 2 := by
  constructor <;> linarith

/-- "[Case 2] forces `δ > π/2`, since `θ < π + δ`." -/
theorem case2_forces {δ θ : ℝ} (hθ2 : θ < π + δ) (h : 3 * π / 2 < θ) : π / 2 < δ := by
  linarith

/-- "[Case 3] forces `δ > π/2`, since `θ > π`." -/
theorem case3_forces {δ θ : ℝ} (hθ1 : π < θ) (h : θ < δ + π / 2) : π / 2 < δ := by
  linarith

/-- Case 1: `δ + π/2 ≤ θ ≤ 3π/2`, `λ = 0`. Here `I_θ ⊂ [π/2, 3π/2]`, so `cos τ ≤ 0`. -/
theorem K3_case1 {δ θ τ : ℝ} (h1 : δ + π / 2 ≤ θ) (h2 : θ ≤ 3 * π / 2) (hτ : τ ∈ I δ θ) :
    cos τ + lam δ θ * sin τ ≤ 0 ∧ lam δ θ * sin τ < 1 := by
  rw [lam_case1 h1 h2]
  obtain ⟨hτ1, hτ2⟩ := hτ
  have hc : cos τ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  constructor
  · simpa using hc
  · simp

/-- Case 2: `θ > 3π/2`. With `γ = 2π - θ ∈ (π - δ, π/2)`, `λ = -cot θ = cot γ > 0`,
`cos τ + λ sin τ = sin (τ + γ) / sin γ ≤ 0`, and `λ sin τ ≤ cot γ sin ε < cos γ < 1`
with `ε = π - (θ - δ) = γ + δ - π`. -/
theorem K3_case2 {δ θ τ : ℝ} (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (h : 3 * π / 2 < θ) (hτ : τ ∈ I δ θ) :
    cos τ + lam δ θ * sin τ ≤ 0 ∧ lam δ θ * sin τ < 1 := by
  have hτ' := I_subset hδπ hθ1 hθ2 hτ
  obtain ⟨hτ1, hτ2⟩ := hτ
  obtain ⟨hτ0, hτ2π⟩ := hτ'
  rw [lam_case2 hδπ h]
  obtain ⟨γ, rfl⟩ : ∃ γ, θ = 2 * π - γ := ⟨2 * π - θ, by ring⟩
  -- `γ ∈ (π - δ, π/2)`
  have hγ1 : π - δ < γ := by linarith
  have hγ2 : γ < π / 2 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ0 (by linarith)
  have hsγ' : sin γ ≠ 0 := hsγ.ne'
  have hcγ : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith, hγ2⟩
  -- `λ = -cot θ = cot γ > 0`
  have hlam : -cot (2 * π - γ) = cot γ := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_two_pi_sub, sin_two_pi_sub, div_neg, neg_neg]
  rw [hlam]
  have hcot : cot γ = cos γ / sin γ := cot_eq_cos_div_sin γ
  have hl0 : 0 < cot γ := by rw [hcot]; exact div_pos hcγ hsγ
  constructor
  · -- (i): `cos τ + λ sin τ = sin (τ + γ) / sin γ`, `τ + γ ∈ [2π - δ, 2π] ⊂ (π, 2π]`
    have heq : cos τ + cot γ * sin τ = sin (τ + γ) / sin γ := by
      have hx : cos γ / sin γ * sin γ = cos γ := div_mul_cancel₀ _ hsγ'
      rw [eq_div_iff hsγ', hcot, sin_add]
      linear_combination sin τ * hx
    rw [heq]
    apply div_nonpos_of_nonpos_of_nonneg _ hsγ.le
    rw [← sin_sub_two_pi (τ + γ)]
    apply sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith
  · -- (ii)
    by_cases hs : sin τ ≤ 0
    · -- where `sin τ ≤ 0`, `λ sin τ ≤ 0 < 1`
      nlinarith
    · -- where `sin τ > 0`: `τ ∈ (0, π)` and `τ ≥ θ - δ > 3π/2 - δ > π/2`
      replace hs : 0 < sin τ := not_le.mp hs
      have hτπ : τ < π := by
        by_contra hc
        replace hc : π ≤ τ := not_lt.mp hc
        have h0 : 0 ≤ sin (τ - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [sin_sub_pi] at h0
        linarith
      have hτhalf : π / 2 < τ := by linarith
      -- `ε = π - (θ - δ) = γ + δ - π`, `0 < ε < γ < π/2`
      have hε0 : 0 < γ + δ - π := by linarith
      have hεγ : γ + δ - π < γ := by linarith
      -- sine is decreasing on `(π/2, π)`: `sin τ ≤ sin (θ - δ) = sin ε`
      have hsτ : sin τ ≤ sin (γ + δ - π) := by
        rw [← sin_pi_sub τ]
        apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith
      have hsε : sin (γ + δ - π) < sin γ :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hγ2.le hεγ
      have hcγ1 : cos γ < 1 := cos_lt_one_of_mem_Ioo ⟨hγ0, by linarith⟩
      calc cot γ * sin τ ≤ cot γ * sin (γ + δ - π) := mul_le_mul_of_nonneg_left hsτ hl0.le
        _ < cot γ * sin γ := mul_lt_mul_of_pos_left hsε hl0
        _ = cos γ := by rw [hcot, div_mul_cancel₀ _ hsγ']
        _ < 1 := hcγ1

/-- Case 3: `θ < δ + π/2`. With `γ' = θ - δ ∈ (π - δ, π/2)`, `λ = -cot γ' < 0`,
`cos τ + λ sin τ = -sin (τ - γ') / sin γ' ≤ 0`, and
`λ sin τ = cot γ' |sin τ| ≤ cot γ' sin ε' < cos γ' < 1` with `ε' = θ - π = γ' + δ - π`. -/
theorem K3_case3 {δ θ τ : ℝ} (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (h : θ < δ + π / 2) (hτ : τ ∈ I δ θ) :
    cos τ + lam δ θ * sin τ ≤ 0 ∧ lam δ θ * sin τ < 1 := by
  have hτ' := I_subset hδπ hθ1 hθ2 hτ
  obtain ⟨hτ1, hτ2⟩ := hτ
  obtain ⟨hτ0, hτ2π⟩ := hτ'
  rw [lam_case3 h]
  obtain ⟨g, rfl⟩ : ∃ g, θ = g + δ := ⟨θ - δ, by ring⟩
  rw [add_sub_cancel_right]
  -- `γ' = g ∈ (π - δ, π/2)`
  have hg1 : π - δ < g := by linarith
  have hg2 : g < π / 2 := by linarith
  have hg0 : 0 < g := by linarith
  have hsg : 0 < sin g := sin_pos_of_pos_of_lt_pi hg0 (by linarith)
  have hsg' : sin g ≠ 0 := hsg.ne'
  have hcg : 0 < cos g := cos_pos_of_mem_Ioo ⟨by linarith, hg2⟩
  have hcot : cot g = cos g / sin g := cot_eq_cos_div_sin g
  have hl0 : 0 < cot g := by rw [hcot]; exact div_pos hcg hsg
  constructor
  · -- (i): `cos τ + λ sin τ = -sin (τ - γ') / sin γ'`, `τ - γ' ∈ [0, δ] ⊂ [0, π)`
    have heq : cos τ + -cot g * sin τ = -(sin (τ - g) / sin g) := by
      have hx : cos g / sin g * sin g = cos g := div_mul_cancel₀ _ hsg'
      rw [← neg_div, eq_div_iff hsg', hcot, sin_sub]
      linear_combination (-sin τ) * hx
    rw [heq, neg_nonpos]
    apply div_nonneg _ hsg.le
    apply sin_nonneg_of_nonneg_of_le_pi <;> linarith
  · -- (ii)
    by_cases hs : 0 ≤ sin τ
    · -- where `sin τ ≥ 0`, `λ sin τ ≤ 0 < 1`
      nlinarith
    · -- where `sin τ < 0`: `τ ∈ (π, θ] ⊂ (π, 3π/2)`
      replace hs : sin τ < 0 := not_le.mp hs
      have hτπ : π < τ := by
        by_contra hc
        replace hc : τ ≤ π := not_lt.mp hc
        have h0 := sin_nonneg_of_nonneg_of_le_pi hτ0.le hc
        linarith
      have hτ32 : τ < 3 * π / 2 := by linarith
      -- `|sin τ| = sin (τ - π)`, increasing on `(π, 3π/2)`
      have habs : -sin τ = sin (τ - π) := (sin_sub_pi τ).symm
      -- `ε' = θ - π = γ' + δ - π ∈ (0, γ')`
      have hε0 : 0 < g + δ - π := by linarith
      have hεg : g + δ - π < g := by linarith
      have hsτ : sin (τ - π) ≤ sin (g + δ - π) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsε : sin (g + δ - π) < sin g :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hg2.le hεg
      have hcg1 : cos g < 1 := cos_lt_one_of_mem_Ioo ⟨hg0, by linarith⟩
      calc -cot g * sin τ = cot g * sin (τ - π) := by rw [← habs]; ring
        _ ≤ cot g * sin (g + δ - π) := mul_le_mul_of_nonneg_left hsτ hl0.le
        _ < cot g * sin g := mul_lt_mul_of_pos_left hsε hl0
        _ = cos g := by rw [hcot, div_mul_cancel₀ _ hsg']
        _ < 1 := hcg1

/-- **Lemma K3.** For `0 < δ < π`, `θ ∈ (π, π + δ)`, `λ = λ(θ)` and all `τ ∈ I_θ`:
(i) `cos τ + λ sin τ ≤ 0`, and (ii) `λ sin τ < 1`. -/
theorem K3 {δ θ τ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (hτ : τ ∈ I δ θ) :
    cos τ + lam δ θ * sin τ ≤ 0 ∧ lam δ θ * sin τ < 1 := by
  have _ := hδ0
  rcases lam_cases_exhaust δ θ with h | ⟨h1, h2⟩ | h
  · exact K3_case3 hδπ hθ1 hθ2 h hτ
  · exact K3_case1 h1 h2 hτ
  · exact K3_case2 hδπ hθ1 hθ2 h hτ

end Pipeline.HuangKernel
