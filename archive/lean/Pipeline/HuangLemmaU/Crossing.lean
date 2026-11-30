import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Huang Conjecture 1.5, Lemma U: the counting step of (c)

Printed ("Counting"): let `Z` be the zero set of `G'` in `[π, π + δ]`; `G'(π) > 0 > G'(π + δ)`;
every zero `θ₀` has `G''(θ₀) < 0`, so `G' < 0` just to the right of `θ₀` and `G' > 0` just to
the left; hence `Z` is a single point `θ*`, `G' > 0` on `[π, θ*)` and `G' < 0` on `(θ*, π + δ]`.

The printed argument shows that `Z` is finite (compact, all points isolated) and then that two
consecutive zeros are impossible. The Lean proof below reaches the same conclusion without the
finiteness step: `z` is the first point of `[a, b]` with `h ≤ 0`; if `h(t₀) ≥ 0` for some
`t₀ > z`, the first point `y` after `z` with `h(y) ≥ 0` is a zero at which `h` is negative just
to the left, contradicting `h'(y) < 0`. The hypotheses are exactly those the printed argument uses
(continuity of `G'` on `[π, π + δ]`, the end signs, and a negative derivative at every zero in the
open interval).
-/

namespace Pipeline.HuangLemmaU

open Set Filter Topology

/-- A point with negative derivative is a strict down-crossing: `h < h z` just to the right and
`h > h z` just to the left. -/
theorem down_crossing {h : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt h d z) (hneg : d < 0) :
    (∃ u > z, ∀ t ∈ Ioo z u, h t < h z) ∧ (∃ l < z, ∀ t ∈ Ioo l z, h z < h t) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hev : ∀ᶠ t in 𝓝[≠] z, slope h z t < 0 := hs.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have key : ∀ t, t ≠ z → |t - z| < ε → h t - h z = slope h z t * (t - z) := by
    intro t ht _
    rw [slope_def_field]
    have : t - z ≠ 0 := sub_ne_zero.2 ht
    field_simp
  refine ⟨⟨z + ε, by linarith, fun t ⟨h1, h2⟩ => ?_⟩, ⟨z - ε, by linarith, fun t ⟨h1, h2⟩ => ?_⟩⟩
  · have hd' : |t - z| < ε := by rw [abs_of_pos (by linarith)]; linarith
    have hsl := hball (by rw [Real.dist_eq]; exact hd') (ne_of_gt h1)
    have := key t (ne_of_gt h1) hd'
    have : slope h z t * (t - z) < 0 := mul_neg_of_neg_of_pos hsl (by linarith)
    linarith
  · have hd' : |t - z| < ε := by rw [abs_of_neg (by linarith)]; linarith
    have hsl := hball (by rw [Real.dist_eq]; exact hd') (ne_of_lt h2)
    have := key t (ne_of_lt h2) hd'
    have : 0 < slope h z t * (t - z) := mul_pos_of_neg_of_neg hsl (by linarith)
    linarith

/-- **Single crossing.** If `h` is continuous on `[a, b]`, `h a > 0 > h b`, and every zero of `h`
in `(a, b)` has a negative derivative, then `h` has exactly one zero `z` in `(a, b)`, with
`h > 0` on `[a, z)` and `h < 0` on `(z, b]`. -/
theorem unique_zero_of_down_crossings {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Icc a b)) (ha : 0 < h a) (hb : h b < 0)
    (hcross : ∀ t ∈ Ioo a b, h t = 0 → ∃ d < 0, HasDerivAt h d t) :
    ∃ z ∈ Ioo a b, h z = 0 ∧ (∀ t ∈ Ioo a b, h t = 0 → t = z) ∧
      (∀ t ∈ Ico a z, 0 < h t) ∧ (∀ t ∈ Ioc z b, h t < 0) := by
  -- `z` is the first point of `[a, b]` with `h ≤ 0`
  set S := Icc a b ∩ h ⁻¹' Iic 0 with hSdef
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbS : b ∈ S := ⟨⟨hab.le, le_rfl⟩, hb.le⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hzS : sInf S ∈ S := hSc.csInf_mem ⟨b, hbS⟩ hSbdd
  have hz_le : ∀ t ∈ S, sInf S ≤ t := fun t ht => csInf_le hSbdd ht
  set z := sInf S with hzdef
  obtain ⟨⟨haz, hzb⟩, hz0⟩ := hzS
  have hz0 : h z ≤ 0 := hz0
  have haz' : a < z := lt_of_le_of_ne haz (fun h' => by rw [← h'] at hz0; linarith)
  have hpos : ∀ t ∈ Ico a z, 0 < h t := by
    rintro t ⟨hat, htz⟩
    by_contra hc
    have : t ∈ S := ⟨⟨hat, by linarith⟩, not_lt.mp hc⟩
    linarith [hz_le t this]
  have hzeq : h z = 0 := by
    by_contra hne
    have hlt : h z < 0 := lt_of_le_of_ne hz0 hne
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' haz'.le
      (hcont.mono (Icc_subset_Icc le_rfl hzb)) (show (0 : ℝ) ∈ Ioo (h z) (h a) from ⟨hlt, ha⟩)
    linarith [hpos c ⟨hc.1.le, hc.2⟩]
  have hzb' : z < b := lt_of_le_of_ne hzb (fun h' => by rw [h'] at hzeq; linarith)
  -- `h < 0` on `(z, b]`
  have hneg : ∀ t ∈ Ioc z b, h t < 0 := by
    rintro t₀ ⟨hzt, htb⟩
    by_contra hc
    have ht0 : 0 ≤ h t₀ := not_lt.mp hc
    obtain ⟨d, hd, hderiv⟩ := hcross z ⟨haz', hzb'⟩ hzeq
    obtain ⟨⟨u, hzu, hu⟩, -⟩ := down_crossing hderiv hd
    have hmin : z < min u t₀ := lt_min hzu hzt
    set m := (z + min u t₀) / 2 with hm
    have hzm : z < m := by linarith
    have hmu : m < u := by linarith [min_le_left u t₀]
    have hmt : m < t₀ := by linarith [min_le_right u t₀]
    have hneg_m : ∀ t ∈ Ioc z m, h t < 0 := fun t ht => by
      have := hu t ⟨ht.1, by linarith [ht.2]⟩
      linarith
    have hm_neg : h m < 0 := hneg_m m ⟨hzm, le_rfl⟩
    set T := Icc m t₀ ∩ h ⁻¹' Ici 0 with hTdef
    have hTc : IsClosed T :=
      (hcont.mono (Icc_subset_Icc (by linarith) htb)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have ht₀T : t₀ ∈ T := ⟨⟨hmt.le, le_rfl⟩, ht0⟩
    have hTbdd : BddBelow T := ⟨m, fun t ht => ht.1.1⟩
    have hyT : sInf T ∈ T := hTc.csInf_mem ⟨t₀, ht₀T⟩ hTbdd
    have hy_le : ∀ t ∈ T, sInf T ≤ t := fun t ht => csInf_le hTbdd ht
    set y := sInf T with hydef
    obtain ⟨⟨hmy, hyt⟩, hy0⟩ := hyT
    have hy0 : 0 ≤ h y := hy0
    have hmy' : m < y := lt_of_le_of_ne hmy (fun h' => by rw [← h'] at hy0; linarith)
    have hbefore : ∀ t ∈ Ioo z y, h t < 0 := by
      rintro t ⟨hzt', hty⟩
      rcases le_or_gt t m with htm | htm
      · exact hneg_m t ⟨hzt', htm⟩
      · by_contra hc'
        have : t ∈ T := ⟨⟨htm.le, by linarith⟩, not_lt.mp hc'⟩
        linarith [hy_le t this]
    have hyeq : h y = 0 := by
      by_contra hne
      have hlt : 0 < h y := lt_of_le_of_ne hy0 (Ne.symm hne)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hmy'.le
        (hcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
        (show (0 : ℝ) ∈ Ioo (h m) (h y) from ⟨hm_neg, hlt⟩)
      linarith [hbefore c ⟨by linarith [hc.1], hc.2⟩]
    have hyb : y < b := lt_of_le_of_ne (hyt.trans htb) (fun h' => by rw [h'] at hyeq; linarith)
    obtain ⟨d', hd', hderiv'⟩ := hcross y ⟨by linarith, hyb⟩ hyeq
    obtain ⟨-, ⟨l, hly, hl⟩⟩ := down_crossing hderiv' hd'
    have h1 : max l z < y := max_lt hly (by linarith)
    have h2 := hl ((max l z + y) / 2) ⟨by linarith [le_max_left l z], by linarith⟩
    have h3 := hbefore ((max l z + y) / 2) ⟨by linarith [le_max_right l z], by linarith⟩
    linarith
  refine ⟨z, ⟨haz', hzb'⟩, hzeq, ?_, hpos, hneg⟩
  rintro t ⟨hat, htb⟩ ht0
  rcases lt_trichotomy t z with htz | htz | htz
  · linarith [hpos t ⟨hat.le, htz⟩]
  · exact htz
  · linarith [hneg t ⟨htz, htb.le⟩]

end Pipeline.HuangLemmaU
