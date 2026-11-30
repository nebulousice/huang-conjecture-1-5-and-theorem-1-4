import Pipeline.HuangKernel.KernelIneq
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

-- ===== Part: Defs =====

/-!
# Huang Conjecture 1.5, Lemma U: definitions

Source: `results/huang-conjecture-1-5/paper.tex`, Lemma `lem:U` (lines 451--471) and the
definition of the logarithmic potential (lines 257--260).

* `W δ = {ρ e^{iα} | ρ ≥ 0, 0 ≤ α ≤ δ}` (the closed wedge);
* `ray0 = [0, ∞)` and `rayδ δ = [0, ∞) e^{iδ}` (the printed `ρ_0`, `ρ_δ`);
* `pot ν z = ∫ log |z - x| dν(x)` (the printed `p_ν`);
* `G ν r θ = p_ν (r e^{iθ})`;
* `Θ F r = {θ ∈ ℝ | r e^{iθ} ∉ F}` (the printed `Θ_r`);
* `σx r x = log (r / |x|)` (the printed `σ_x`).

The printed `θ_x` ("write `x = |x| e^{iθ_x}` with `θ_x ∈ [0, δ]`") is Mathlib's `Complex.arg x`;
Part Geometry below proves that for `x ∈ W δ \ {0}`, `arg x ∈ [0, δ]`, `x = |x| e^{i arg x}`, and that
`arg x` is the only angle in `[0, δ]` with this property.
-/

namespace Pipeline.HuangLemmaU

open Real Set MeasureTheory

/-- The closed wedge `W = {ρ e^{iα} | ρ ≥ 0, 0 ≤ α ≤ δ}`. -/
def W (δ : ℝ) : Set ℂ :=
  {z | ∃ ρ : ℝ, 0 ≤ ρ ∧ ∃ α : ℝ, 0 ≤ α ∧ α ≤ δ ∧ z = (ρ : ℂ) * Complex.exp (α * Complex.I)}

/-- The closed boundary ray `ρ_0 = [0, ∞)`. -/
def ray0 : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ)}

/-- The closed boundary ray `ρ_δ = [0, ∞) e^{iδ}`. -/
def rayδ (δ : ℝ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * Complex.exp (δ * Complex.I)}

/-- The logarithmic potential `p_ν(z) = ∫ log |z - x| dν(x)`. -/
noncomputable def pot (ν : Measure ℂ) (z : ℂ) : ℝ := ∫ x, Real.log ‖z - x‖ ∂ν

/-- `G(θ) = U(r e^{iθ})` with `U = p_ν`. -/
noncomputable def G (ν : Measure ℂ) (r θ : ℝ) : ℝ := pot ν ((r : ℂ) * Complex.exp (θ * Complex.I))

/-- `Θ_r = {θ ∈ ℝ | r e^{iθ} ∉ F}`. -/
def Θ (F : Set ℂ) (r : ℝ) : Set ℝ := {θ | (r : ℂ) * Complex.exp (θ * Complex.I) ∉ F}

/-- `σ_x = log (r / |x|)`. -/
noncomputable def σx (r : ℝ) (x : ℂ) : ℝ := Real.log (r / ‖x‖)

end Pipeline.HuangLemmaU


-- ===== Part: Geometry =====

/-!
# Huang Conjecture 1.5, Lemma U: geometry of the wedge

* `arg_polar`, `arg_mem_of_mem_W`, `polar_arg`, `arg_unique_of_mem_W`: the printed `θ_x` is
  `Complex.arg x` (for `x ∈ W \ {0}`: `x = |x| e^{i arg x}`, `arg x ∈ [0, δ]`, and it is the only
  such angle in `[0, δ]`).
* `zero_mem_ray0`, `zero_mem_rayδ`, `mem_ray0_of_arg_eq_zero`, `mem_rayδ_of_arg_eq`,
  `arg_eq_zero_of_mem_ray0`: the boundary rays.
* `Ioo_subset_Θ`: "`(δ, 2π) ⊂ Θ_r`" (printed proof of (a), first paragraph).
* `isOpen_Θ`: `Θ_r` is open (printed in Lemma D(b)).
-/

namespace Pipeline.HuangLemmaU

open Real Set

/-- `arg (ρ e^{iα}) = α` for `ρ > 0`, `α ∈ (-π, π]`. -/
theorem arg_polar {ρ α : ℝ} (hρ : 0 < ρ) (hα1 : -π < α) (hα2 : α ≤ π) :
    Complex.arg ((ρ : ℂ) * Complex.exp (α * Complex.I)) = α := by
  rw [Complex.arg_ofReal_mul hρ, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith

/-- For `x ∈ W \ {0}` (with `δ < π`): `θ_x := arg x ∈ [0, δ]`. -/
theorem arg_mem_of_mem_W {δ : ℝ} (hδπ : δ < π) {x : ℂ} (hx : x ∈ W δ) (hx0 : x ≠ 0) :
    0 ≤ Complex.arg x ∧ Complex.arg x ≤ δ := by
  obtain ⟨ρ, hρ, α, hα0, hαδ, rfl⟩ := hx
  have hρ' : 0 < ρ := by
    rcases hρ.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx0; rw [← h]; simp
  rw [arg_polar hρ' (by linarith [pi_pos]) (by linarith)]
  exact ⟨hα0, hαδ⟩

/-- `x = |x| e^{iθ_x}` with `θ_x = arg x`. -/
theorem polar_arg (x : ℂ) : x = (‖x‖ : ℂ) * Complex.exp (Complex.arg x * Complex.I) :=
  (Complex.norm_mul_exp_arg_mul_I x).symm

/-- Uniqueness of the printed `θ_x`: if `x = |x| e^{iα}` with `x ≠ 0` and `α ∈ [0, δ]`
(`δ < π`), then `α = arg x`. -/
theorem arg_unique_of_mem_W {δ : ℝ} (hδπ : δ < π) {x : ℂ} (hx0 : x ≠ 0) {α : ℝ}
    (hα0 : 0 ≤ α) (hαδ : α ≤ δ) (h : x = (‖x‖ : ℂ) * Complex.exp (α * Complex.I)) :
    α = Complex.arg x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [h, arg_polar hn (by linarith [pi_pos]) (by linarith)]

theorem zero_mem_ray0 : (0 : ℂ) ∈ ray0 := ⟨0, le_rfl, by simp⟩

theorem zero_mem_rayδ (δ : ℝ) : (0 : ℂ) ∈ rayδ δ := ⟨0, le_rfl, by simp⟩

theorem mem_ray0_of_arg_eq_zero {x : ℂ} (h : Complex.arg x = 0) : x ∈ ray0 :=
  ⟨‖x‖, norm_nonneg x, by
    conv_lhs => rw [polar_arg x]
    simp [h]⟩

theorem mem_rayδ_of_arg_eq {δ : ℝ} {x : ℂ} (h : Complex.arg x = δ) : x ∈ rayδ δ :=
  ⟨‖x‖, norm_nonneg x, by rw [← h]; exact polar_arg x⟩

theorem arg_eq_zero_of_mem_ray0 {x : ℂ} (h : x ∈ ray0) : Complex.arg x = 0 := by
  obtain ⟨t, ht, rfl⟩ := h
  exact Complex.arg_ofReal_of_nonneg ht

/-- Printed: "A point `re^{iθ}` with `δ < θ < 2π` has argument outside `[0, δ]` modulo `2π` and is
not `0`, so it is not in `W ⊃ F`. Hence `(δ, 2π) ⊂ Θ_r`." -/
theorem Ioo_subset_Θ {δ : ℝ} {F : Set ℂ} (hFW : F ⊆ W δ) {r : ℝ} (hr : 0 < r) :
    Ioo δ (2 * π) ⊆ Θ F r := by
  rintro θ ⟨h1, h2⟩ hθF
  obtain ⟨ρ, hρ, α, hα0, hαδ, heq⟩ := hFW hθF
  have hn : r = ρ := by
    have := congrArg (‖·‖) heq
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr, abs_of_nonneg hρ] using this
  subst hn
  have he : Complex.exp (θ * Complex.I) = Complex.exp (α * Complex.I) := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact mul_left_cancel₀ hr' heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp at him
  have hn1 : (0 : ℝ) < n := by
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith [pi_pos]
  have hn2 : (n : ℝ) < 1 := by
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith [pi_pos]
  have h3 : (0 : ℤ) < n := by exact_mod_cast hn1
  have h4 : n < (1 : ℤ) := by exact_mod_cast hn2
  omega

/-- `Θ_r` is open when `F` is closed. -/
theorem isOpen_Θ {F : Set ℂ} (hF : IsClosed F) (r : ℝ) : IsOpen (Θ F r) :=
  (by fun_prop : Continuous fun θ : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I)).isOpen_preimage
    _ hF.isOpen_compl

/-- `r e^{2πi} = r`. -/
theorem polar_two_pi (r : ℝ) :
    (r : ℂ) * Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = r := by
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

/-- `2π ∈ Θ_r` iff `r ∉ F`. -/
theorem two_pi_mem_Θ {F : Set ℂ} {r : ℝ} (h : (r : ℂ) ∉ F) : 2 * π ∈ Θ F r := by
  show (r : ℂ) * Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) ∉ F
  rw [polar_two_pi]
  exact h

end Pipeline.HuangLemmaU


-- ===== Part: Calculus =====

/-!
# Huang Conjecture 1.5, Lemma U: pointwise calculus of the integrand

For fixed `x ∈ ℂ` and `r > 0`, the integrand of `G` is `φ1 r θ x = log |r e^{iθ} - x|`.
In coordinates, with `D = |r e^{iθ} - x|²`,
* `φ1 = (1/2) log D`, `∂_θ φ1 = φ2 := r N / D` with `N = Re x sin θ - Im x cos θ`;
* `∂_θ φ2 = φ3 := r (N' D - 2 r N²) / D²` with `N' = Re x cos θ + Im x sin θ`.

Bounds: `|N|, |N'| ≤ |x|`, hence `|φ2| ≤ r M / c` and `|φ3| ≤ r M / c + 2 r² M² / c²` whenever
`D ≥ c > 0` and `|x| ≤ M` (these are the dominations used in Lemma D(b)).

Identities (printed (K1), "differentiate (K1) once more"): for `x ≠ 0` and `D ≠ 0`,
`φ2 = (1/2) k(σ_x, θ - θ_x)` and `φ3 = (1/2) ∂_τ k(σ_x, θ - θ_x)`, with `θ_x = arg x`.
-/

namespace Pipeline.HuangLemmaU

open Real Set Pipeline.HuangKernel

/-- `D(θ, x) = |r e^{iθ} - x|²`, in coordinates. -/
noncomputable def Dd (r θ : ℝ) (x : ℂ) : ℝ := (r * cos θ - x.re) ^ 2 + (r * sin θ - x.im) ^ 2

/-- `N(θ, x) = Re x sin θ - Im x cos θ`. -/
noncomputable def Nn (θ : ℝ) (x : ℂ) : ℝ := x.re * sin θ - x.im * cos θ

/-- `N'(θ, x) = Re x cos θ + Im x sin θ`. -/
noncomputable def Np (θ : ℝ) (x : ℂ) : ℝ := x.re * cos θ + x.im * sin θ

/-- The integrand of `G`: `log |r e^{iθ} - x|`. -/
noncomputable def φ1 (r θ : ℝ) (x : ℂ) : ℝ := Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - x‖

/-- `∂_θ log |r e^{iθ} - x| = r N / D`. -/
noncomputable def φ2 (r θ : ℝ) (x : ℂ) : ℝ := r * Nn θ x / Dd r θ x

/-- `∂_θ² log |r e^{iθ} - x| = r (N' D - 2 r N²) / D²`. -/
noncomputable def φ3 (r θ : ℝ) (x : ℂ) : ℝ :=
  r * (Np θ x * Dd r θ x - 2 * r * Nn θ x ^ 2) / Dd r θ x ^ 2

theorem G_eq_integral (ν : MeasureTheory.Measure ℂ) (r θ : ℝ) :
    G ν r θ = ∫ x, φ1 r θ x ∂ν := rfl

theorem sq_norm_eq_Dd (r θ : ℝ) (x : ℂ) :
    ‖(r : ℂ) * Complex.exp (θ * Complex.I) - x‖ ^ 2 = Dd r θ x := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Dd]
  ring

theorem Dd_nonneg (r θ : ℝ) (x : ℂ) : 0 ≤ Dd r θ x := by
  rw [← sq_norm_eq_Dd]; positivity

/-- `D > 0` when `r e^{iθ} ∉ F ∋ x`. -/
theorem Dd_pos_of_mem {F : Set ℂ} {r θ : ℝ} {x : ℂ} (hθ : θ ∈ Θ F r) (hx : x ∈ F) :
    0 < Dd r θ x := by
  rw [← sq_norm_eq_Dd]
  have : (r : ℂ) * Complex.exp (θ * Complex.I) - x ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact hθ (h ▸ hx)
  positivity

theorem φ1_eq (r θ : ℝ) (x : ℂ) : φ1 r θ x = (1 / 2) * Real.log (Dd r θ x) := by
  rw [← sq_norm_eq_Dd, Real.log_pow, φ1]
  push_cast
  ring

theorem hasDerivAt_Dd (r θ : ℝ) (x : ℂ) :
    HasDerivAt (fun t => Dd r t x) (2 * r * Nn θ x) θ := by
  have h1 := (((hasDerivAt_cos θ).const_mul r).sub_const x.re).pow 2
  have h2 := (((hasDerivAt_sin θ).const_mul r).sub_const x.im).pow 2
  show HasDerivAt (fun t => (r * cos t - x.re) ^ 2 + (r * sin t - x.im) ^ 2) _ θ
  convert h1.add h2 using 1
  simp only [Nn]
  norm_num
  ring

theorem hasDerivAt_Nn (θ : ℝ) (x : ℂ) : HasDerivAt (fun t => Nn t x) (Np θ x) θ := by
  have h := ((hasDerivAt_sin θ).const_mul x.re).sub ((hasDerivAt_cos θ).const_mul x.im)
  show HasDerivAt (fun t => x.re * sin t - x.im * cos t) _ θ
  convert h using 1
  simp only [Np]
  ring

/-- `∂_θ log |r e^{iθ} - x| = φ2` where `D ≠ 0`. -/
theorem hasDerivAt_φ1 {r θ : ℝ} {x : ℂ} (hD : Dd r θ x ≠ 0) :
    HasDerivAt (fun t => φ1 r t x) (φ2 r θ x) θ := by
  have h := ((hasDerivAt_Dd r θ x).log hD).const_mul (1 / 2 : ℝ)
  have hf : (fun t => φ1 r t x) = fun t => (1 / 2 : ℝ) * Real.log (Dd r t x) := by
    funext t; exact φ1_eq r t x
  rw [hf]
  convert h using 1
  unfold φ2
  field_simp

/-- `∂_θ φ2 = φ3` where `D ≠ 0`. -/
theorem hasDerivAt_φ2 {r θ : ℝ} {x : ℂ} (hD : Dd r θ x ≠ 0) :
    HasDerivAt (fun t => φ2 r t x) (φ3 r θ x) θ := by
  have h := ((hasDerivAt_Nn θ x).const_mul r).div (hasDerivAt_Dd r θ x) hD
  show HasDerivAt (fun t => r * Nn t x / Dd r t x) _ θ
  convert h using 1
  unfold φ3
  field_simp

/-! ## Bounds -/

theorem Nn_sq_add_Np_sq (θ : ℝ) (x : ℂ) : Nn θ x ^ 2 + Np θ x ^ 2 = ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold Nn Np
  linear_combination (x.re ^ 2 + x.im ^ 2) * sin_sq_add_cos_sq θ

theorem abs_Nn_le (θ : ℝ) (x : ℂ) : |Nn θ x| ≤ ‖x‖ := by
  have h := Nn_sq_add_Np_sq θ x
  have h' : Nn θ x ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (Np θ x)]
  simpa [abs_of_nonneg (norm_nonneg x)] using sq_le_sq.1 h'

theorem abs_Np_le (θ : ℝ) (x : ℂ) : |Np θ x| ≤ ‖x‖ := by
  have h := Nn_sq_add_Np_sq θ x
  have h' : Np θ x ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (Nn θ x)]
  simpa [abs_of_nonneg (norm_nonneg x)] using sq_le_sq.1 h'

theorem abs_φ2_le {r θ c M : ℝ} {x : ℂ} (hr : 0 < r) (hc : 0 < c) (hcD : c ≤ Dd r θ x)
    (hM : ‖x‖ ≤ M) : |φ2 r θ x| ≤ r * M / c := by
  have hD : 0 < Dd r θ x := hc.trans_le hcD
  have hN : |Nn θ x| ≤ M := (abs_Nn_le θ x).trans hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hN
  rw [φ2, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hD, div_le_div_iff₀ hD hc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hN hr.le) hcD hc.le (by positivity)

theorem abs_φ3_le {r θ c M : ℝ} {x : ℂ} (hr : 0 < r) (hc : 0 < c) (hcD : c ≤ Dd r θ x)
    (hM : ‖x‖ ≤ M) : |φ3 r θ x| ≤ r * M / c + 2 * r ^ 2 * M ^ 2 / c ^ 2 := by
  have hD : 0 < Dd r θ x := hc.trans_le hcD
  have hN : |Nn θ x| ≤ M := (abs_Nn_le θ x).trans hM
  have hNp : |Np θ x| ≤ M := (abs_Np_le θ x).trans hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hN
  have hsplit : φ3 r θ x = r * Np θ x / Dd r θ x - 2 * r ^ 2 * Nn θ x ^ 2 / Dd r θ x ^ 2 := by
    unfold φ3; field_simp
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hD, div_le_div_iff₀ hD hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNp hr.le) hcD hc.le (by positivity)
  · have hN2 : Nn θ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hN 2
    have hc2 : c ^ 2 ≤ Dd r θ x ^ 2 := pow_le_pow_left₀ hc.le hcD 2
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by positivity)) hc2 (by positivity)
      (by positivity)

/-! ## The kernel identities (K1) -/

section Kernel

variable {r θ : ℝ} {x : ℂ}

/-- Polar coordinates of `x`: `N = |x| sin(θ - θ_x)`. -/
theorem Nn_polar (θ : ℝ) (x : ℂ) : Nn θ x = ‖x‖ * sin (θ - Complex.arg x) := by
  unfold Nn
  rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, sin_sub]
  ring

/-- `N' = |x| cos(θ - θ_x)`. -/
theorem Np_polar (θ : ℝ) (x : ℂ) : Np θ x = ‖x‖ * cos (θ - Complex.arg x) := by
  unfold Np
  rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, cos_sub]
  ring

/-- Law of cosines: `D = r² + |x|² - 2 r |x| cos(θ - θ_x)`. -/
theorem Dd_polar (r θ : ℝ) (x : ℂ) :
    Dd r θ x = r ^ 2 + ‖x‖ ^ 2 - 2 * r * ‖x‖ * cos (θ - Complex.arg x) := by
  unfold Dd
  rw [← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, cos_sub]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ + ‖x‖ ^ 2 * sin_sq_add_cos_sq (Complex.arg x)

/-- `cosh σ_x = (r² + |x|²) / (2 r |x|)` (printed: `cosh σ_x = (r/|x| + |x|/r)/2`). -/
theorem cosh_σx (hr : 0 < r) (hx : x ≠ 0) :
    cosh (σx r x) = (r ^ 2 + ‖x‖ ^ 2) / (2 * r * ‖x‖) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [σx, cosh_log (div_pos hr ha)]
  field_simp

/-- `Q(σ_x, θ - θ_x) = D / (2 r |x|)` (printed: "The denominator equals `|re^{iθ} - x|²/(2r|x|)`"). -/
theorem Q_eq (hr : 0 < r) (hx : x ≠ 0) :
    Q (σx r x) (θ - Complex.arg x) = Dd r θ x / (2 * r * ‖x‖) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Q, cosh_σx hr hx, Dd_polar]
  field_simp

/-- (K1): `∂_θ log |re^{iθ} - x| = (1/2) k(σ_x, θ - θ_x)` for `x ≠ 0`, `re^{iθ} ≠ x`. -/
theorem φ2_eq_k (hr : 0 < r) (hx : x ≠ 0) (hD : Dd r θ x ≠ 0) :
    φ2 r θ x = (1 / 2) * k (σx r x) (θ - Complex.arg x) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [φ2, k, Q_eq hr hx, Nn_polar]
  field_simp

/-- "The formula for `G''` follows by differentiating (K1) once more in `θ`":
`∂_θ² log |re^{iθ} - x| = (1/2) ∂_τ k(σ_x, θ - θ_x)` for `x ≠ 0`, `re^{iθ} ≠ x`. -/
theorem φ3_eq_dk (hr : 0 < r) (hx : x ≠ 0) (hD : Dd r θ x ≠ 0) :
    φ3 r θ x = (1 / 2) * deriv (fun t => k (σx r x) t) (θ - Complex.arg x) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hQ : Q (σx r x) (θ - Complex.arg x) ≠ 0 := by
    rw [Q_eq hr hx]; positivity
  rw [deriv_k _ _ hQ, Q_eq hr hx, cosh_σx hr hx, φ3, Nn_polar, Np_polar, mul_pow,
    Real.sin_sq]
  have hD' := hD
  rw [Dd_polar] at hD' ⊢
  field_simp
  ring

/-- At the apex `x = 0` the integrand does not depend on `θ`: `φ2 r θ 0 = 0`. -/
theorem φ2_zero (r θ : ℝ) : φ2 r θ 0 = 0 := by simp [φ2, Nn]

/-- `φ3 r θ 0 = 0`. -/
theorem φ3_zero (r θ : ℝ) : φ3 r θ 0 = 0 := by simp [φ3, Nn, Np]

end Kernel

end Pipeline.HuangLemmaU
