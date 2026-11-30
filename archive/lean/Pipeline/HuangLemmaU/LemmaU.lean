import Pipeline.HuangLemmaU.DiffUnder
import Pipeline.HuangLemmaU.Crossing

-- ===== Part: PartsBE =====

/-!
# Huang Conjecture 1.5, Lemma U (b)--(e)

Printed proofs: subsections "Proof of (b)", "Proof of (c)" ("Consequence for G", "Counting")
and "Proof of (d) and (e)" of `results/huang-conjecture-1-5/paper.tex` (lines 488--572).

* `partB_pos`, `partB_neg`: (b).
* `partC_ineq`: "`G''(θ) + λ(θ) G'(θ) < 0`" for `θ ∈ (π, π + δ)` (uses `kernel_deriv_neg` from
  `Pipeline.HuangKernel`).
* `derivG_delta_pos`, `derivG_two_pi_neg`: the closed-endpoint signs in (d).
* `remarkU`: Remark `rem:U` ("for `ν` carried by `ρ_0`, `G'(π) = 0`").
-/

namespace Pipeline.HuangLemmaU

open Real Set MeasureTheory Filter Topology Pipeline.HuangKernel

variable {ν : Measure ℂ} [IsFiniteMeasure ν] {F : Set ℂ} {δ : ℝ}

theorem sin_nonpos_of {τ : ℝ} (h1 : π ≤ τ) (h2 : τ ≤ 2 * π) : sin τ ≤ 0 := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := τ - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at this
  linarith

theorem sin_neg_of {τ : ℝ} (h1 : π < τ) (h2 : τ < 2 * π) : sin τ < 0 := by
  have := sin_pos_of_pos_of_lt_pi (x := τ - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at this
  linarith

theorem arg_bounds (hδπ : δ < π) (hFW : F ⊆ W δ) {x : ℂ} (hx : x ∈ F \ {0}) :
    0 ≤ Complex.arg x ∧ Complex.arg x ≤ δ :=
  arg_mem_of_mem_W hδπ (hFW hx.1) hx.2

/-- `x ∉ ρ_0` forces `θ_x > 0`. -/
theorem arg_pos_of_not_ray0 (hδπ : δ < π) (hFW : F ⊆ W δ) {x : ℂ} (hx : x ∈ F \ {0})
    (hxT : x ∉ ray0) : 0 < Complex.arg x :=
  lt_of_le_of_ne (arg_bounds hδπ hFW hx).1 (fun h => hxT (mem_ray0_of_arg_eq_zero h.symm))

/-- `x ∉ ρ_δ` forces `θ_x < δ`. -/
theorem arg_lt_of_not_rayδ (hδπ : δ < π) (hFW : F ⊆ W δ) {x : ℂ} (hx : x ∈ F \ {0})
    (hxT : x ∉ rayδ δ) : Complex.arg x < δ :=
  lt_of_le_of_ne (arg_bounds hδπ hFW hx).2 (fun h => hxT (mem_rayδ_of_arg_eq h))

/-- **(b), first half**: `G' > 0` on `(δ, π]`. -/
theorem partB_pos (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ) (hνF : ν Fᶜ = 0)
    (hN0 : 0 < ν ray0ᶜ) {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioc δ π) :
    0 < deriv (G ν r) θ := by
  obtain ⟨h1, h2⟩ := hθ
  have hθΘ : θ ∈ Θ F r := Ioo_subset_Θ hFW hr ⟨h1, by linarith [pi_pos]⟩
  refine derivG_pos_of hFc hνF hr hθΘ zero_mem_ray0 hN0 (fun x hx => ?_) (fun x hx hxT => ?_)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    have := arg_pos_of_not_ray0 hδπ hFW hx hxT
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- **(b), second half**: `G' < 0` on `[π + δ, 2π)`. -/
theorem partB_neg (hδ0 : 0 < δ) (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ)
    (hνF : ν Fᶜ = 0) (hNδ : 0 < ν (rayδ δ)ᶜ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ico (π + δ) (2 * π)) : deriv (G ν r) θ < 0 := by
  obtain ⟨h1, h2⟩ := hθ
  have hθΘ : θ ∈ Θ F r := Ioo_subset_Θ hFW hr ⟨by linarith [pi_pos], h2⟩
  refine derivG_neg_of hFc hνF hr hθΘ (zero_mem_rayδ δ) hNδ (fun x hx => ?_)
    (fun x hx hxT => ?_)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    exact sin_nonpos_of (by linarith) (by linarith)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    have := arg_lt_of_not_rayδ hδπ hFW hx hxT
    exact sin_neg_of (by linarith) (by linarith)

/-- **(d), endpoint `δ`**: if `re^{iδ} ∉ F`, then `G'(δ) > 0`. -/
theorem derivG_delta_pos (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ) (hνF : ν Fᶜ = 0)
    (hNδ : 0 < ν (rayδ δ)ᶜ) {r : ℝ} (hr : 0 < r)
    (hδF : (r : ℂ) * Complex.exp (δ * Complex.I) ∉ F) : 0 < deriv (G ν r) δ := by
  refine derivG_pos_of hFc hνF hr hδF (zero_mem_rayδ δ) hNδ (fun x hx => ?_) (fun x hx hxT => ?_)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    have := arg_lt_of_not_rayδ hδπ hFW hx hxT
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- **(d), endpoint `2π`**: if `r ∉ F`, then `G'(2π) < 0`. -/
theorem derivG_two_pi_neg (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ) (hνF : ν Fᶜ = 0)
    (hN0 : 0 < ν ray0ᶜ) {r : ℝ} (hr : 0 < r) (h2πF : (r : ℂ) ∉ F) :
    deriv (G ν r) (2 * π) < 0 := by
  refine derivG_neg_of hFc hνF hr (two_pi_mem_Θ h2πF) zero_mem_ray0 hN0 (fun x hx => ?_)
    (fun x hx hxT => ?_)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    exact sin_nonpos_of (by linarith) (by linarith)
  · obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    have := arg_pos_of_not_ray0 hδπ hFW hx hxT
    exact sin_neg_of (by linarith) (by linarith)

/-- **(c), "Consequence for `G`"**: `G''(θ) + λ(θ) G'(θ) < 0` for `θ ∈ (π, π + δ)`. -/
theorem partC_ineq (hδ0 : 0 < δ) (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ)
    (hνF : ν Fᶜ = 0) (hN0 : 0 < ν ray0ᶜ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioo π (π + δ)) :
    deriv (deriv (G ν r)) θ + lam δ θ * deriv (G ν r) θ < 0 := by
  obtain ⟨h1, h2⟩ := hθ
  have hθΘ : θ ∈ Θ F r := Ioo_subset_Θ hFW hr ⟨by linarith, by linarith⟩
  obtain ⟨hA1, hA2⟩ := partA hFc hνF hr hθΘ
  rw [hA1.deriv, hA2.deriv]
  have hk := integrableOn_k hFc hνF hr hθΘ
  have hdk := integrableOn_dk hFc hνF hr hθΘ
  have hk' := Integrable.const_mul hk (lam δ θ)
  have hsum : (1 / 2) * ∫ x in F \ {0}, deriv (fun t => k (σx r x) t) (θ - Complex.arg x) ∂ν
      + lam δ θ * ((1 / 2) * ∫ x in F \ {0}, k (σx r x) (θ - Complex.arg x) ∂ν)
      = (1 / 2) * ∫ x in F \ {0}, (deriv (fun t => k (σx r x) t) (θ - Complex.arg x)
          + lam δ θ * k (σx r x) (θ - Complex.arg x)) ∂ν := by
    rw [integral_add hdk hk', integral_const_mul]
    ring
  rw [hsum]
  have hpt : ∀ x ∈ F \ {0}, deriv (fun t => k (σx r x) t) (θ - Complex.arg x)
      + lam δ θ * k (σx r x) (θ - Complex.arg x) < 0 := by
    intro x hx
    obtain ⟨ha0, haδ⟩ := arg_bounds hδπ hFW hx
    exact kernel_deriv_neg hδ0 hδπ h1 h2 (σx r x) ⟨by linarith, by linarith⟩
  have hneg := setIntegral_pos_of
    (f := fun x => -(deriv (fun t => k (σx r x) t) (θ - Complex.arg x)
      + lam δ θ * k (σx r x) (θ - Complex.arg x)))
    (measurableSet_diff_zero hFc) (Integrable.add hdk hk').neg
    (fun x hx => (neg_pos.2 (hpt x hx)).le) (fun x hx _ => neg_pos.2 (hpt x hx))
    (measure_diff_pos hνF zero_mem_ray0 hN0)
  rw [integral_neg] at hneg
  linarith

omit [IsFiniteMeasure ν] in
theorem mem_Θ_of_mem_Ioo (hFW : F ⊆ W δ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (h1 : δ < θ) (h2 : θ < 2 * π) : θ ∈ Θ F r :=
  Ioo_subset_Θ hFW hr ⟨h1, h2⟩

/-- **Remark `rem:U`**: for `ν` carried by `ρ_0`, `G'(π) = 0` (so (N) cannot be dropped from (b)). -/
theorem remarkU (hδπ : δ < π) (hFc : IsCompact F) (hFW : F ⊆ W δ) (hνF : ν Fᶜ = 0)
    (hcarried : ν ray0ᶜ = 0) {r : ℝ} (hr : 0 < r) : deriv (G ν r) π = 0 := by
  have hπ : π ∈ Θ F r := mem_Θ_of_mem_Ioo hFW hr hδπ (by linarith [pi_pos])
  rw [(partA hFc hνF hr hπ).1.deriv]
  have : ∫ x in F \ {0}, k (σx r x) (π - Complex.arg x) ∂ν = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_mem (F := ray0) hcarried] with x hx _
    rw [arg_eq_zero_of_mem_ray0 hx, sub_zero, k, sin_pi, zero_div]
  rw [this, mul_zero]

end Pipeline.HuangLemmaU


-- ===== Part: LemmaU =====

/-!
# Huang Conjecture 1.5: Lemma U ("Unimodality on circles about the apex"), assembled

Printed statement: `results/huang-conjecture-1-5/paper.tex`, Lemma `lem:U` (lines 451--471).

Hypotheses, as printed: `0 < δ < π`; `ν` a finite positive Borel measure on `ℂ` with compact
support `F ⊂ W`; (N): `ν(ℂ \ ρ_0) > 0` and `ν(ℂ \ ρ_δ) > 0`; `r > 0`.

`lemmaU` takes for `F` any compact set with `F ⊂ W` and `ν Fᶜ = 0`; `lemmaU_support` is the
instance `F = supp ν` (Mathlib's `Measure.support`, which is conull on `ℂ`), i.e. the printed
statement verbatim. The conclusion is the conjunction of (a)--(e); the printed `θ*` is the
witness `θs`.
-/

namespace Pipeline.HuangLemmaU

open Real Set MeasureTheory Filter Topology Pipeline.HuangKernel

/-- **Lemma U**, parts (a)--(e), for a compact `F ⊂ W` carrying `ν`. -/
theorem lemmaU {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) {ν : Measure ℂ} [IsFiniteMeasure ν]
    {F : Set ℂ} (hFc : IsCompact F) (hFW : F ⊆ W δ) (hνF : ν Fᶜ = 0)
    (hN0 : 0 < ν ray0ᶜ) (hNδ : 0 < ν (rayδ δ)ᶜ) {r : ℝ} (hr : 0 < r) :
    -- (a)
    (Ioo δ (2 * π) ⊆ Θ F r ∧
      ∀ θ ∈ Θ F r,
        HasDerivAt (G ν r)
          ((1 / 2) * ∫ x in F \ {0}, k (σx r x) (θ - Complex.arg x) ∂ν) θ ∧
        HasDerivAt (deriv (G ν r))
          ((1 / 2) * ∫ x in F \ {0}, deriv (fun t => k (σx r x) t) (θ - Complex.arg x) ∂ν) θ) ∧
    -- (b)
    (∀ θ ∈ Ioc δ π, 0 < deriv (G ν r) θ) ∧
    (∀ θ ∈ Ico (π + δ) (2 * π), deriv (G ν r) θ < 0) ∧
    ∃ θs ∈ Ioo π (π + δ),
      -- (c)
      (deriv (G ν r) θs = 0 ∧
        (∀ θ ∈ Ioo π (π + δ), deriv (G ν r) θ = 0 → θ = θs) ∧
        deriv (deriv (G ν r)) θs < 0 ∧
        (∀ θ ∈ Ioo δ θs, 0 < deriv (G ν r) θ) ∧
        (∀ θ ∈ Ioo θs (2 * π), deriv (G ν r) θ < 0)) ∧
      -- (d)
      (StrictMonoOn (G ν r) (Ioc δ θs) ∧
        StrictAntiOn (G ν r) (Ico θs (2 * π)) ∧
        ((r : ℂ) * Complex.exp (δ * Complex.I) ∉ F →
          0 < deriv (G ν r) δ ∧ StrictMonoOn (G ν r) (Icc δ θs)) ∧
        ((r : ℂ) ∉ F →
          deriv (G ν r) (2 * π) < 0 ∧ StrictAntiOn (G ν r) (Icc θs (2 * π)))) ∧
      -- (e)
      (∀ θ₁ θ₂ : ℝ, δ ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 2 * π → G ν r θ₁ = G ν r θ₂ →
        (θ₁ = δ → (r : ℂ) * Complex.exp (θ₁ * Complex.I) ∉ F) →
        (θ₂ = 2 * π → (r : ℂ) ∉ F) →
        θ₁ < θs ∧ θs < θ₂ ∧ 0 < deriv (G ν r) θ₁ ∧ deriv (G ν r) θ₂ < 0) := by
  have hpi := pi_pos
  have hΘ : ∀ {θ : ℝ}, δ < θ → θ < 2 * π → θ ∈ Θ F r := fun h1 h2 =>
    Ioo_subset_Θ hFW hr ⟨h1, h2⟩
  have hB1 : ∀ θ ∈ Ioc δ π, 0 < deriv (G ν r) θ := fun θ hθ =>
    partB_pos hδπ hFc hFW hνF hN0 hr hθ
  have hB2 : ∀ θ ∈ Ico (π + δ) (2 * π), deriv (G ν r) θ < 0 := fun θ hθ =>
    partB_neg hδ0 hδπ hFc hFW hνF hNδ hr hθ
  -- Counting: the single crossing of `G'` in `(π, π + δ)`
  have hcont : ContinuousOn (deriv (G ν r)) (Icc π (π + δ)) := fun t ht =>
    (partA hFc hνF hr (hΘ (by linarith [ht.1]) (by linarith [ht.2]))).2.continuousAt
      |>.continuousWithinAt
  obtain ⟨θs, hθs, hzero, huniq, hposL, hnegR⟩ :=
    unique_zero_of_down_crossings (h := deriv (G ν r)) (by linarith : π < π + δ) hcont
      (hB1 π ⟨hδπ, le_rfl⟩) (hB2 (π + δ) ⟨le_rfl, by linarith⟩)
      (fun t ht ht0 => ⟨deriv (deriv (G ν r)) t, by
        have := partC_ineq hδ0 hδπ hFc hFW hνF hN0 hr ht
        rw [ht0, mul_zero, add_zero] at this
        exact this,
        (partA hFc hνF hr (hΘ (by linarith [ht.1]) (by linarith [ht.2]))).2.differentiableAt
          |>.hasDerivAt⟩)
  obtain ⟨hθs1, hθs2⟩ := hθs
  have hG2 : deriv (deriv (G ν r)) θs < 0 := by
    have := partC_ineq hδ0 hδπ hFc hFW hνF hN0 hr ⟨hθs1, hθs2⟩
    rw [hzero, mul_zero, add_zero] at this
    exact this
  have hposI : ∀ θ ∈ Ioo δ θs, 0 < deriv (G ν r) θ := by
    rintro θ ⟨h1, h2⟩
    rcases le_or_gt θ π with h | h
    · exact hB1 θ ⟨h1, h⟩
    · exact hposL θ ⟨h.le, h2⟩
  have hnegI : ∀ θ ∈ Ioo θs (2 * π), deriv (G ν r) θ < 0 := by
    rintro θ ⟨h1, h2⟩
    rcases le_or_gt θ (π + δ) with h | h
    · exact hnegR θ ⟨h1, h⟩
    · exact hB2 θ ⟨h.le, h2⟩
  -- continuity of `G` on `Θ_r`
  have hGc : ∀ θ ∈ Θ F r, ContinuousAt (G ν r) θ := fun θ hθ =>
    (partA hFc hνF hr hθ).1.continuousAt
  -- (d)
  have hmono : StrictMonoOn (G ν r) (Ioc δ θs) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc δ θs) (fun t ht => ?_) (fun t ht => ?_)
    · exact (hGc t (hΘ ht.1 (by linarith [ht.2]))).continuousWithinAt
    · rw [interior_Ioc] at ht
      exact hposI t ht
  have hanti : StrictAntiOn (G ν r) (Ico θs (2 * π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico θs (2 * π)) (fun t ht => ?_) (fun t ht => ?_)
    · exact (hGc t (hΘ (by linarith [ht.1]) ht.2)).continuousWithinAt
    · rw [interior_Ico] at ht
      exact hnegI t ht
  have hd1 : (r : ℂ) * Complex.exp (δ * Complex.I) ∉ F →
      0 < deriv (G ν r) δ ∧ StrictMonoOn (G ν r) (Icc δ θs) := by
    intro hδF
    refine ⟨derivG_delta_pos hδπ hFc hFW hνF hNδ hr hδF, ?_⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc δ θs) (fun t ht => ?_) (fun t ht => ?_)
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        exact (hGc δ hδF).continuousWithinAt
      · exact (hGc t (hΘ h (by linarith [ht.2]))).continuousWithinAt
    · rw [interior_Icc] at ht
      exact hposI t ht
  have hd2 : (r : ℂ) ∉ F →
      deriv (G ν r) (2 * π) < 0 ∧ StrictAntiOn (G ν r) (Icc θs (2 * π)) := by
    intro h2πF
    refine ⟨derivG_two_pi_neg hδπ hFc hFW hνF hN0 hr h2πF, ?_⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc θs (2 * π)) (fun t ht => ?_) (fun t ht => ?_)
    · rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h]
        exact (hGc (2 * π) (two_pi_mem_Θ h2πF)).continuousWithinAt
      · exact (hGc t (hΘ (by linarith [ht.1]) h)).continuousWithinAt
    · rw [interior_Icc] at ht
      exact hnegI t ht
  refine ⟨⟨fun θ hθ => hΘ hθ.1 hθ.2, fun θ hθ => partA hFc hνF hr hθ⟩, hB1, hB2, θs,
    ⟨hθs1, hθs2⟩, ⟨hzero, huniq, hG2, hposI, hnegI⟩, ⟨hmono, hanti, hd1, hd2⟩, ?_⟩
  -- (e)
  intro θ₁ θ₂ h1 h12 h2 hG hend1 hend2
  have hlt1 : θ₁ < θs := by
    by_contra hc
    have hc := not_lt.mp hc
    rcases eq_or_lt_of_le h2 with h | h
    · have := (hd2 (hend2 h)).2 ⟨hc, by linarith⟩ ⟨by linarith, h2⟩ h12
      linarith
    · have := hanti ⟨hc, by linarith⟩ ⟨by linarith, h⟩ h12
      linarith
  have hlt2 : θs < θ₂ := by
    by_contra hc
    have hc := not_lt.mp hc
    rcases eq_or_lt_of_le h1 with h | h
    · have hδF : (r : ℂ) * Complex.exp (δ * Complex.I) ∉ F := by
        have := hend1 h.symm
        rwa [← h] at this
      have := (hd1 hδF).2 ⟨h1, by linarith⟩ ⟨by linarith, hc⟩ h12
      linarith
    · have := hmono ⟨h, by linarith⟩ ⟨by linarith, hc⟩ h12
      linarith
  refine ⟨hlt1, hlt2, ?_, ?_⟩
  · rcases eq_or_lt_of_le h1 with h | h
    · have hδF : (r : ℂ) * Complex.exp (δ * Complex.I) ∉ F := by
        have := hend1 h.symm
        rwa [← h] at this
      rw [← h]
      exact (hd1 hδF).1
    · exact hposI θ₁ ⟨h, hlt1⟩
  · rcases eq_or_lt_of_le h2 with h | h
    · rw [h]
      exact (hd2 (hend2 h)).1
    · exact hnegI θ₂ ⟨hlt2, h⟩

/-- **Lemma U** with `F = supp ν` (Mathlib's `Measure.support`), the printed form: `ν` a finite
Borel measure on `ℂ` whose support is compact and contained in `W`. -/
theorem lemmaU_support {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hFc : IsCompact ν.support) (hFW : ν.support ⊆ W δ)
    (hN0 : 0 < ν ray0ᶜ) (hNδ : 0 < ν (rayδ δ)ᶜ) {r : ℝ} (hr : 0 < r) :
    -- (a)
    (Ioo δ (2 * π) ⊆ Θ ν.support r ∧
      ∀ θ ∈ Θ ν.support r,
        HasDerivAt (G ν r)
          ((1 / 2) * ∫ x in ν.support \ {0}, k (σx r x) (θ - Complex.arg x) ∂ν) θ ∧
        HasDerivAt (deriv (G ν r))
          ((1 / 2) * ∫ x in ν.support \ {0},
            deriv (fun t => k (σx r x) t) (θ - Complex.arg x) ∂ν) θ) ∧
    -- (b)
    (∀ θ ∈ Ioc δ π, 0 < deriv (G ν r) θ) ∧
    (∀ θ ∈ Ico (π + δ) (2 * π), deriv (G ν r) θ < 0) ∧
    ∃ θs ∈ Ioo π (π + δ),
      -- (c)
      (deriv (G ν r) θs = 0 ∧
        (∀ θ ∈ Ioo π (π + δ), deriv (G ν r) θ = 0 → θ = θs) ∧
        deriv (deriv (G ν r)) θs < 0 ∧
        (∀ θ ∈ Ioo δ θs, 0 < deriv (G ν r) θ) ∧
        (∀ θ ∈ Ioo θs (2 * π), deriv (G ν r) θ < 0)) ∧
      -- (d)
      (StrictMonoOn (G ν r) (Ioc δ θs) ∧
        StrictAntiOn (G ν r) (Ico θs (2 * π)) ∧
        ((r : ℂ) * Complex.exp (δ * Complex.I) ∉ ν.support →
          0 < deriv (G ν r) δ ∧ StrictMonoOn (G ν r) (Icc δ θs)) ∧
        ((r : ℂ) ∉ ν.support →
          deriv (G ν r) (2 * π) < 0 ∧ StrictAntiOn (G ν r) (Icc θs (2 * π)))) ∧
      -- (e)
      (∀ θ₁ θ₂ : ℝ, δ ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 2 * π → G ν r θ₁ = G ν r θ₂ →
        (θ₁ = δ → (r : ℂ) * Complex.exp (θ₁ * Complex.I) ∉ ν.support) →
        (θ₂ = 2 * π → (r : ℂ) ∉ ν.support) →
        θ₁ < θs ∧ θs < θ₂ ∧ 0 < deriv (G ν r) θ₁ ∧ deriv (G ν r) θ₂ < 0) :=
  lemmaU hδ0 hδπ hFc hFW Measure.measure_compl_support hN0 hNδ hr

/-- Remark `rem:U` with `F = supp ν`: if `ν` is carried by `ρ_0`, then `G'(π) = 0`. -/
theorem remarkU_support {δ : ℝ} (hδπ : δ < π) {ν : Measure ℂ} [IsFiniteMeasure ν]
    (hFc : IsCompact ν.support) (hFW : ν.support ⊆ W δ) (hcarried : ν ray0ᶜ = 0) {r : ℝ}
    (hr : 0 < r) : deriv (G ν r) π = 0 :=
  remarkU hδπ hFc hFW Measure.measure_compl_support hcarried hr

end Pipeline.HuangLemmaU
