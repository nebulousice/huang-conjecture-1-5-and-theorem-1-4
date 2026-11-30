import Pipeline.HuangKernel.K2
import Pipeline.HuangKernel.K2b
import Pipeline.HuangKernel.K3

/-!
# Huang Conjecture 1.5, kernel step: the kernel inequality

Printed (paper.tex, "The kernel inequality"): let `θ ∈ (π, π + δ)`, `λ = λ(θ)`, `σ ∈ ℝ` and
`τ ∈ I_θ`. By Lemma K3(i) and `cosh σ ≥ 1`, `cosh σ (cos τ + λ sin τ) ≤ cos τ + λ sin τ`.
So (K2) and (K2b) give
`Q² (∂_τ k + λ k) ≤ (1 - cos τ)(λ sin τ - 1) < 0`,
the last inequality by Lemma K3(ii) and `1 - cos τ > 0` on `(0, 2π)`.
So `∂_τ k + λ k < 0` at every `(σ, τ) ∈ ℝ × I_θ`.
-/

namespace Pipeline.HuangKernel

open Real

/-- **The kernel inequality**, right-hand side of (K2):
`cosh σ (cos τ + λ sin τ) - 1 - λ sin τ cos τ < 0` for all `σ ∈ ℝ`, `τ ∈ I_θ`. -/
theorem kernel_ineq {δ θ τ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (σ : ℝ) (hτ : τ ∈ I δ θ) :
    cosh σ * (cos τ + lam δ θ * sin τ) - 1 - lam δ θ * sin τ * cos τ < 0 := by
  obtain ⟨hi, hii⟩ := K3 hδ0 hδπ hθ1 hθ2 hτ
  have hc : cos τ < 1 := cos_lt_one_of_mem_Ioo (I_subset hδπ hθ1 hθ2 hτ)
  have hch : 1 ≤ cosh σ := one_le_cosh σ
  -- `cosh σ (cos τ + λ sin τ) ≤ cos τ + λ sin τ`
  have h1 : cosh σ * (cos τ + lam δ θ * sin τ) ≤ cos τ + lam δ θ * sin τ := by
    nlinarith
  have h2 := K2b_trig τ (lam δ θ)
  have h3 : (1 - cos τ) * (lam δ θ * sin τ - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- The printed chain: `Q² (∂_τ k + λ k) ≤ (1 - cos τ)(λ sin τ - 1) < 0`. -/
theorem kernel_chain {δ θ τ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) (hθ1 : π < θ) (hθ2 : θ < π + δ)
    (σ : ℝ) (hτ : τ ∈ I δ θ) :
    Q σ τ ^ 2 * (deriv (fun t => k σ t) τ + lam δ θ * k σ τ)
        ≤ (1 - cos τ) * (lam δ θ * sin τ - 1) ∧
      (1 - cos τ) * (lam δ θ * sin τ - 1) < 0 := by
  obtain ⟨hi, hii⟩ := K3 hδ0 hδπ hθ1 hθ2 hτ
  have hc : cos τ < 1 := cos_lt_one_of_mem_Ioo (I_subset hδπ hθ1 hθ2 hτ)
  have hch : 1 ≤ cosh σ := one_le_cosh σ
  have h1 : cosh σ * (cos τ + lam δ θ * sin τ) ≤ cos τ + lam δ θ * sin τ := by
    nlinarith
  rw [K2_on_I hδπ hθ1 hθ2 σ (lam δ θ) hτ]
  have h2 := K2b_trig τ (lam δ θ)
  have h3 : (1 - cos τ) * (lam δ θ * sin τ - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  exact ⟨by linarith, h3⟩

/-- "Hence `∂_τ k + λ k < 0` at every `(σ, τ) ∈ ℝ × I_θ`." -/
theorem kernel_deriv_neg {δ θ τ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) (hθ1 : π < θ)
    (hθ2 : θ < π + δ) (σ : ℝ) (hτ : τ ∈ I δ θ) :
    deriv (fun t => k σ t) τ + lam δ θ * k σ τ < 0 := by
  have hQ2 : 0 < Q σ τ ^ 2 := pow_pos (Q_pos hδπ hθ1 hθ2 σ hτ) 2
  have h := K2_on_I hδπ hθ1 hθ2 σ (lam δ θ) hτ
  have hneg := kernel_ineq hδ0 hδπ hθ1 hθ2 σ hτ
  rw [← h] at hneg
  by_contra hc
  have hc' : 0 ≤ deriv (fun t => k σ t) τ + lam δ θ * k σ τ := not_lt.mp hc
  have := mul_nonneg hQ2.le hc'
  linarith

end Pipeline.HuangKernel
