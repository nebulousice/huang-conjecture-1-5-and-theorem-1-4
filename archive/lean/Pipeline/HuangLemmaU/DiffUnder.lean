import Pipeline.HuangLemmaU.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

-- ===== Part: DiffUnder =====

/-!
# Huang Conjecture 1.5, Lemma U: differentiation under the integral (Lemma D(b))

Printed (Lemma `lem:D`(b)): for `r > 0`, `G(θ) = U(re^{iθ})` is `C²` on the open set `Θ_r`, and
`G^{(m)}(θ) = ∫ ∂_θ^m log |re^{iθ} - x| dν(x)` for `m = 1, 2`. The printed proof: on a
neighbourhood of `θ₀ ∈ Θ_r`, `|re^{iθ} - x| ≥ d > 0` for `x ∈ F`; the `θ`-derivatives of the
integrand are bounded uniformly there; dominated convergence moves the derivative inside.

Here: `hasDerivAt_G` (`m = 1`) and `hasDerivAt_derivG` (`m = 2`), with the integrands `φ2`, `φ3`
of Part Calculus (`Basic.lean`), via Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
The measure `ν` is any finite measure on `ℂ` with `ν Fᶜ = 0` for a compact `F`.
-/

namespace Pipeline.HuangLemmaU

open Real Set MeasureTheory Filter Topology

variable {ν : Measure ℂ} [IsFiniteMeasure ν] {F : Set ℂ}

omit [IsFiniteMeasure ν] in
theorem ae_mem (hνF : ν Fᶜ = 0) : ∀ᵐ x ∂ν, x ∈ F := by
  rw [ae_iff]
  exact hνF

omit [IsFiniteMeasure ν] in
theorem exists_norm_bound (hFc : IsCompact F) : ∃ M, 0 ≤ M ∧ ∀ x ∈ F, ‖x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hFc.isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩

omit [IsFiniteMeasure ν] in
/-- Printed: "`|w - x| ≥ d_J > 0` for `x ∈ F`" on a neighbourhood of `θ₀ ∈ Θ_r`. -/
theorem exists_sep (hFc : IsCompact F) {r θ₀ : ℝ} (hθ₀ : θ₀ ∈ Θ F r) :
    ∃ c > 0, ∃ s ∈ 𝓝 θ₀, ∀ θ ∈ s, ∀ x ∈ F, c ≤ Dd r θ x := by
  set w : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (θ * Complex.I) with hw
  obtain ⟨d, hd, hdF⟩ : ∃ d > 0, ∀ x ∈ F, d ≤ ‖w θ₀ - x‖ := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x₀, hx₀F, hmin⟩ := hFc.exists_isMinOn h
        (by fun_prop : Continuous fun x => ‖w θ₀ - x‖).continuousOn
      refine ⟨‖w θ₀ - x₀‖, ?_, fun x hx => hmin hx⟩
      show 0 < ‖w θ₀ - x₀‖
      rw [norm_pos_iff, sub_ne_zero]
      intro h'
      exact hθ₀ (show w θ₀ ∈ F from h' ▸ hx₀F)
  have hwc : Continuous w := by fun_prop
  refine ⟨(d / 2) ^ 2, by positivity, w ⁻¹' Metric.ball (w θ₀) (d / 2), ?_, ?_⟩
  · exact hwc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  · intro θ hθ x hx
    rw [← sq_norm_eq_Dd]
    have h1 : ‖w θ - w θ₀‖ < d / 2 := by simpa [dist_eq_norm] using hθ
    have h2 := hdF x hx
    have h3 : d / 2 ≤ ‖w θ - x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (w θ₀) (w θ) x
      rw [norm_sub_rev (w θ₀) (w θ)] at this
      linarith
    exact pow_le_pow_left₀ (by positivity) h3 2

theorem measurable_φ1 (r θ : ℝ) : Measurable (φ1 r θ) := by
  unfold φ1
  exact (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.log

theorem measurable_φ2 (r θ : ℝ) : Measurable (φ2 r θ) := by
  unfold φ2 Nn Dd
  fun_prop

theorem measurable_φ3 (r θ : ℝ) : Measurable (φ3 r θ) := by
  unfold φ3 Nn Np Dd
  fun_prop

theorem integrable_φ1 (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hθ : θ ∈ Θ F r) :
    Integrable (φ1 r θ) ν := by
  have hcont : ContinuousOn (φ1 r θ) F := by
    unfold φ1
    refine ((by fun_prop : Continuous fun x : ℂ =>
      ‖(r : ℂ) * Complex.exp (θ * Complex.I) - x‖).continuousOn).log ?_
    intro x hx
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    exact hθ (h ▸ hx)
  obtain ⟨C, hC⟩ := hFc.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (measurable_φ1 r θ).aestronglyMeasurable C ?_
  filter_upwards [ae_mem hνF] with x hx
  exact hC x hx

theorem integrable_φ2 (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) : Integrable (φ2 r θ) ν := by
  obtain ⟨c, hc, s, hs, hcs⟩ := exists_sep hFc hθ
  obtain ⟨M, -, hM⟩ := exists_norm_bound hFc
  refine Integrable.of_bound (measurable_φ2 r θ).aestronglyMeasurable (r * M / c) ?_
  filter_upwards [ae_mem hνF] with x hx
  rw [Real.norm_eq_abs]
  exact abs_φ2_le hr hc (hcs θ (mem_of_mem_nhds hs) x hx) (hM x hx)

theorem integrable_φ3 (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) : Integrable (φ3 r θ) ν := by
  obtain ⟨c, hc, s, hs, hcs⟩ := exists_sep hFc hθ
  obtain ⟨M, -, hM⟩ := exists_norm_bound hFc
  refine Integrable.of_bound (measurable_φ3 r θ).aestronglyMeasurable
    (r * M / c + 2 * r ^ 2 * M ^ 2 / c ^ 2) ?_
  filter_upwards [ae_mem hνF] with x hx
  rw [Real.norm_eq_abs]
  exact abs_φ3_le hr hc (hcs θ (mem_of_mem_nhds hs) x hx) (hM x hx)

/-- Lemma D(b), `m = 1`: `G'(θ₀) = ∫ ∂_θ log |re^{iθ₀} - x| dν(x)` for `θ₀ ∈ Θ_r`. -/
theorem hasDerivAt_G (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Θ F r) : HasDerivAt (G ν r) (∫ x, φ2 r θ₀ x ∂ν) θ₀ := by
  obtain ⟨c, hc, s, hs, hcs⟩ := exists_sep hFc hθ₀
  obtain ⟨M, -, hM⟩ := exists_norm_bound hFc
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun θ x => φ1 r θ x) (F' := fun θ x => φ2 r θ x) (x₀ := θ₀)
    (bound := fun _ => r * M / c) hs
    (Eventually.of_forall fun θ => (measurable_φ1 r θ).aestronglyMeasurable)
    (integrable_φ1 hFc hνF hθ₀) (measurable_φ2 r θ₀).aestronglyMeasurable ?_
    (integrable_const _) ?_
  · exact key.2
  · filter_upwards [ae_mem hνF] with x hx θ hθ
    rw [Real.norm_eq_abs]
    exact abs_φ2_le hr hc (hcs θ hθ x hx) (hM x hx)
  · filter_upwards [ae_mem hνF] with x hx θ hθ
    exact hasDerivAt_φ1 (hc.trans_le (hcs θ hθ x hx)).ne'

/-- Differentiation of `θ ↦ ∫ φ2 r θ x dν(x)` under the integral. -/
theorem hasDerivAt_intφ2 (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Θ F r) :
    HasDerivAt (fun θ => ∫ x, φ2 r θ x ∂ν) (∫ x, φ3 r θ₀ x ∂ν) θ₀ := by
  obtain ⟨c, hc, s, hs, hcs⟩ := exists_sep hFc hθ₀
  obtain ⟨M, -, hM⟩ := exists_norm_bound hFc
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun θ x => φ2 r θ x) (F' := fun θ x => φ3 r θ x) (x₀ := θ₀)
    (bound := fun _ => r * M / c + 2 * r ^ 2 * M ^ 2 / c ^ 2) hs
    (Eventually.of_forall fun θ => (measurable_φ2 r θ).aestronglyMeasurable)
    (integrable_φ2 hFc hνF hr hθ₀) (measurable_φ3 r θ₀).aestronglyMeasurable ?_
    (integrable_const _) ?_
  · exact key.2
  · filter_upwards [ae_mem hνF] with x hx θ hθ
    rw [Real.norm_eq_abs]
    exact abs_φ3_le hr hc (hcs θ hθ x hx) (hM x hx)
  · filter_upwards [ae_mem hνF] with x hx θ hθ
    exact hasDerivAt_φ2 (hc.trans_le (hcs θ hθ x hx)).ne'

/-- Lemma D(b), `m = 2`: `G''(θ₀) = ∫ ∂_θ² log |re^{iθ₀} - x| dν(x)` for `θ₀ ∈ Θ_r`
(`G'` is differentiable at `θ₀`, with this derivative). -/
theorem hasDerivAt_derivG (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ₀ : ℝ} (hr : 0 < r)
    (hθ₀ : θ₀ ∈ Θ F r) : HasDerivAt (deriv (G ν r)) (∫ x, φ3 r θ₀ x ∂ν) θ₀ := by
  apply (hasDerivAt_intφ2 hFc hνF hr hθ₀).congr_of_eventuallyEq
  filter_upwards [(isOpen_Θ hFc.isClosed r).mem_nhds hθ₀] with θ hθ
  exact (hasDerivAt_G hFc hνF hr hθ).deriv

end Pipeline.HuangLemmaU


-- ===== Part: PartA =====

/-!
# Huang Conjecture 1.5, Lemma U (a): the kernel formulas (K1G)

Printed (Lemma U(a)): `(δ, 2π) ⊂ Θ_r`, and for every `θ ∈ Θ_r`,
`G'(θ) = (1/2) ∫_{F \ {0}} k(σ_x, θ - θ_x) dν(x)`,
`G''(θ) = (1/2) ∫_{F \ {0}} ∂_τ k(σ_x, θ - θ_x) dν(x)`.

Printed proof: (K1) pointwise, "an atom at the apex contributes nothing to `G'` or `G''`", and
Lemma D(b) moves both derivatives under the integral.

Here `partA` states both formulas as `HasDerivAt` facts (for `G` and for `deriv G`), with `θ_x`
written `Complex.arg x` and `∂_τ k(σ, τ)` written `deriv (fun t => k σ t) τ`, as in
`Pipeline.HuangKernel`.

Also here: the integrability of the two kernel integrands on `F \ {0}`, the measure facts used
with hypothesis (N), and a positivity criterion for set integrals.
-/

namespace Pipeline.HuangLemmaU

open Real Set MeasureTheory Filter Topology Pipeline.HuangKernel

variable {ν : Measure ℂ} [IsFiniteMeasure ν] {F : Set ℂ}

theorem measurableSet_diff_zero (hFc : IsCompact F) : MeasurableSet (F \ {0}) :=
  hFc.isClosed.measurableSet.diff (measurableSet_singleton 0)

omit [IsFiniteMeasure ν] in
/-- `∫ φ2 dν = (1/2) ∫_{F \ {0}} k(σ_x, θ - θ_x) dν`. -/
theorem integral_φ2_eq (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) :
    ∫ x, φ2 r θ x ∂ν = (1 / 2) * ∫ x in F \ {0}, k (σx r x) (θ - Complex.arg x) ∂ν := by
  have hzero : ∀ᵐ x ∂ν, x ∉ F \ {0} → φ2 r θ x = 0 := by
    filter_upwards [ae_mem hνF] with x hxF hxS
    have : x = 0 := by
      by_contra h
      exact hxS ⟨hxF, h⟩
    rw [this, φ2_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_diff_zero hFc) fun x hx =>
    φ2_eq_k hr hx.2 (Dd_pos_of_mem hθ hx.1).ne'

omit [IsFiniteMeasure ν] in
/-- `∫ φ3 dν = (1/2) ∫_{F \ {0}} ∂_τ k(σ_x, θ - θ_x) dν`. -/
theorem integral_φ3_eq (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) :
    ∫ x, φ3 r θ x ∂ν =
      (1 / 2) * ∫ x in F \ {0}, deriv (fun t => k (σx r x) t) (θ - Complex.arg x) ∂ν := by
  have hzero : ∀ᵐ x ∂ν, x ∉ F \ {0} → φ3 r θ x = 0 := by
    filter_upwards [ae_mem hνF] with x hxF hxS
    have : x = 0 := by
      by_contra h
      exact hxS ⟨hxF, h⟩
    rw [this, φ3_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_diff_zero hFc) fun x hx =>
    φ3_eq_dk hr hx.2 (Dd_pos_of_mem hθ hx.1).ne'

/-- **Lemma U(a)**, the formulas (K1G), for any finite measure `ν` on `ℂ` with `ν Fᶜ = 0`,
`F` compact, `r > 0` and `θ ∈ Θ_r` (no use of `F ⊂ W` or of (N)). -/
theorem partA (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Θ F r) :
    HasDerivAt (G ν r) ((1 / 2) * ∫ x in F \ {0}, k (σx r x) (θ - Complex.arg x) ∂ν) θ ∧
      HasDerivAt (deriv (G ν r))
        ((1 / 2) * ∫ x in F \ {0}, deriv (fun t => k (σx r x) t) (θ - Complex.arg x) ∂ν) θ := by
  rw [← integral_φ2_eq hFc hνF hr hθ, ← integral_φ3_eq hFc hνF hr hθ]
  exact ⟨hasDerivAt_G hFc hνF hr hθ, hasDerivAt_derivG hFc hνF hr hθ⟩

theorem integrableOn_k (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) :
    IntegrableOn (fun x => k (σx r x) (θ - Complex.arg x)) (F \ {0}) ν := by
  have h2 : IntegrableOn (fun x => 2 * φ2 r θ x) (F \ {0}) ν :=
    ((integrable_φ2 hFc hνF hr hθ).const_mul 2).integrableOn
  refine h2.congr_fun (fun x hx => ?_) (measurableSet_diff_zero hFc)
  simp only
  rw [φ2_eq_k hr hx.2 (Dd_pos_of_mem hθ hx.1).ne']
  ring

theorem integrableOn_dk (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) :
    IntegrableOn (fun x => deriv (fun t => k (σx r x) t) (θ - Complex.arg x)) (F \ {0}) ν := by
  have h2 : IntegrableOn (fun x => 2 * φ3 r θ x) (F \ {0}) ν :=
    ((integrable_φ3 hFc hνF hr hθ).const_mul 2).integrableOn
  refine h2.congr_fun (fun x hx => ?_) (measurableSet_diff_zero hFc)
  simp only
  rw [φ3_eq_dk hr hx.2 (Dd_pos_of_mem hθ hx.1).ne']
  ring

/-- `Q(σ_x, θ - θ_x) > 0` for `θ ∈ Θ_r` and `x ∈ F \ {0}` (printed: the denominator equals
`|re^{iθ} - x|² / (2r|x|) > 0`). -/
theorem Q_pos_of_mem {r θ : ℝ} {x : ℂ} (hr : 0 < r) (hθ : θ ∈ Θ F r) (hx : x ∈ F \ {0}) :
    0 < Q (σx r x) (θ - Complex.arg x) := by
  rw [Q_eq hr hx.2]
  have h1 := Dd_pos_of_mem hθ hx.1
  have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  positivity

omit [IsFiniteMeasure ν] in
/-- A set integral of a function `≥ 0` on `S` and `> 0` on `S \ T`, with `ν (S \ T) > 0`, is
positive. -/
theorem setIntegral_pos_of {S T : Set ℂ} (hS : MeasurableSet S) {f : ℂ → ℝ}
    (hf : IntegrableOn f S ν) (h0 : ∀ x ∈ S, 0 ≤ f x) (hpos : ∀ x ∈ S, x ∉ T → 0 < f x)
    (hT : 0 < ν (S \ T)) : 0 < ∫ x in S, f x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hS h0) hf,
    Measure.restrict_apply' hS]
  refine hT.trans_le (measure_mono ?_)
  rintro x ⟨hxS, hxT⟩
  exact ⟨(hpos x hxS hxT).ne', hxS⟩

omit [IsFiniteMeasure ν] in
/-- With `0 ∈ T`: `ν ((F \ {0}) \ T) = ν Tᶜ` when `ν Fᶜ = 0`; so (N) gives positivity. -/
theorem measure_diff_pos {T : Set ℂ} (hνF : ν Fᶜ = 0) (h0T : (0 : ℂ) ∈ T) (hT : 0 < ν Tᶜ) :
    0 < ν ((F \ {0}) \ T) := by
  have : (F \ {0}) \ T = Tᶜ ∩ F := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨⟨hF, -⟩, hT⟩
      exact ⟨hT, hF⟩
    · rintro ⟨hT, hF⟩
      exact ⟨⟨hF, fun h => hT (h ▸ h0T)⟩, hT⟩
  rw [this, measure_inter_conull hνF]
  exact hT

omit [IsFiniteMeasure ν] in
/-- Printed: "Since `0` lies on both rays, (N) also implies `ν(F \ {0}) > 0`." -/
theorem measure_diff_zero_pos (hνF : ν Fᶜ = 0) (hN0 : 0 < ν ray0ᶜ) : 0 < ν (F \ {0}) :=
  (measure_diff_pos hνF zero_mem_ray0 hN0).trans_le (measure_mono sdiff_subset)

/-- Sign criterion for `G'(θ) > 0`: `sin(θ - θ_x) ≥ 0` on `F \ {0}` and `> 0` off a set `T ∋ 0`
with `ν Tᶜ > 0`. -/
theorem derivG_pos_of (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) {T : Set ℂ} (h0T : (0 : ℂ) ∈ T) (hT : 0 < ν Tᶜ)
    (hsin0 : ∀ x ∈ F \ {0}, 0 ≤ sin (θ - Complex.arg x))
    (hsin : ∀ x ∈ F \ {0}, x ∉ T → 0 < sin (θ - Complex.arg x)) :
    0 < deriv (G ν r) θ := by
  rw [(partA hFc hνF hr hθ).1.deriv]
  have := setIntegral_pos_of (measurableSet_diff_zero hFc) (integrableOn_k hFc hνF hr hθ)
    (fun x hx => div_nonneg (hsin0 x hx) (Q_pos_of_mem hr hθ hx).le)
    (fun x hx hxT => div_pos (hsin x hx hxT) (Q_pos_of_mem hr hθ hx))
    (measure_diff_pos hνF h0T hT)
  linarith

/-- Sign criterion for `G'(θ) < 0`. -/
theorem derivG_neg_of (hFc : IsCompact F) (hνF : ν Fᶜ = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Θ F r) {T : Set ℂ} (h0T : (0 : ℂ) ∈ T) (hT : 0 < ν Tᶜ)
    (hsin0 : ∀ x ∈ F \ {0}, sin (θ - Complex.arg x) ≤ 0)
    (hsin : ∀ x ∈ F \ {0}, x ∉ T → sin (θ - Complex.arg x) < 0) :
    deriv (G ν r) θ < 0 := by
  rw [(partA hFc hνF hr hθ).1.deriv]
  have := setIntegral_pos_of (f := fun x => -k (σx r x) (θ - Complex.arg x))
    (measurableSet_diff_zero hFc) (integrableOn_k hFc hνF hr hθ).neg
    (fun x hx => neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (hsin0 x hx)
      (Q_pos_of_mem hr hθ hx).le))
    (fun x hx hxT => neg_pos.2 (div_neg_of_neg_of_pos (hsin x hx hxT) (Q_pos_of_mem hr hθ hx)))
    (measure_diff_pos hνF h0T hT)
  rw [integral_neg] at this
  linarith

end Pipeline.HuangLemmaU
