/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Finite-interval sine-kernel bounds

Integration by parts bounds a sine moment by endpoint values and the integral
of the derivative norm. The amplitude may take values in any complete real
normed space; only continuity and an integrable derivative are required.

For `T < π`, the divided difference of the reciprocal sinc function removes
the pole in `1/sin(t) - 1/t`. Its sine moment is uniformly of order `1/|ω|`
for endpoints in `[0,T]`. The frequency-weighted bounds include zero frequency,
degenerate intervals, and empty endpoint ranges.

## Main results

* `Real.abs_mul_norm_integral_sin_smul_le`: the vector-valued sine-moment bound.
* `Real.exists_pos_bound_mul_integral_sin_div_sin_sub_div`: uniform sine-kernel correction.
-/

public noncomputable section

open Set MeasureTheory Filter

namespace Real

/-- Multiplying a sine moment by the absolute frequency bounds its norm by the
endpoint amplitude norms and the integral of its derivative norm. The amplitude
is continuous, with a derivative on the interval interior that is integrable.
The frequency may vanish and the integration interval may be degenerate. -/
theorem abs_mul_norm_integral_sin_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) (ω : ℝ) :
    |ω| * ‖∫ t in a..b, sin (ω * t) • f t‖ ≤
      ‖f a‖ + ‖f b‖ + ∫ t in a..b, ‖f' t‖ := by
  have hfc : ContinuousOn f (uIcc a b) := by simpa only [uIcc_of_le hab] using hf
  have hcos : ContinuousOn (fun t : ℝ => cos (ω * t)) (uIcc a b) := by fun_prop
  have hdc (t : ℝ) : HasDerivAt (fun t : ℝ => cos (ω * t)) (-ω * sin (ω * t)) t := by
    convert ((hasDerivAt_id t).const_mul ω).cos using 1 <;> simp [mul_comm]
  have hidc : IntervalIntegrable (fun t : ℝ => -ω * sin (ω * t)) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => -ω * sin (ω * t))).intervalIntegrable _ _
  have hb := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt hcos hfc
    (fun t _ => hdc t) (by simpa only [min_eq_left hab, max_eq_right hab] using hd) hidc hi
  have heq : ω • (∫ t in a..b, sin (ω * t) • f t) =
      (∫ t in a..b, cos (ω * t) • f' t) - cos (ω * b) • f b + cos (ω * a) • f a := by
    have he : (∫ t in a..b, (-ω * sin (ω * t)) • f t) =
        -ω • (∫ t in a..b, sin (ω * t) • f t) := by
      simp_rw [mul_smul]
      rw [intervalIntegral.integral_smul]
    rw [he, neg_smul] at hb
    rw [hb]
    module
  have hnorm : ‖∫ t in a..b, cos (ω * t) • f' t‖ ≤ ∫ t in a..b, ‖f' t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi.norm
    filter_upwards [] with t _
    rw [norm_smul, norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  have hcb : ‖cos (ω * b) • f b‖ ≤ ‖f b‖ := by
    rw [norm_smul, norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  have hca : ‖cos (ω * a) • f a‖ ≤ ‖f a‖ := by
    rw [norm_smul, norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  calc
    _ = ‖ω • (∫ t in a..b, sin (ω * t) • f t)‖ := by rw [norm_smul, norm_eq_abs]
    _ = ‖(∫ t in a..b, cos (ω * t) • f' t) - cos (ω * b) • f b +
        cos (ω * a) • f a‖ := by rw [heq]
    _ ≤ ‖∫ t in a..b, cos (ω * t) • f' t‖ + ‖cos (ω * b) • f b‖ +
        ‖cos (ω * a) • f a‖ := (norm_add_le _ _).trans
          (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (∫ t in a..b, ‖f' t‖) + ‖f b‖ + ‖f a‖ :=
      add_le_add (add_le_add hnorm hcb) hca
    _ = _ := by ring

/-- The sine quotient with denominator `sin(t)` differs from the quotient with
denominator `t` by a uniformly bounded frequency-weighted integral on `[0,T]`,
for `T < π`. Zero frequency and an empty endpoint range are included. -/
theorem exists_pos_bound_mul_integral_sin_div_sin_sub_div {T : ℝ} (hTπ : T < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω x : ℝ, x ∈ Icc (0 : ℝ) T →
      |ω| * |(∫ t in (0 : ℝ)..x, sin (ω * t) / sin t) -
        ∫ t in (0 : ℝ)..x, sin (ω * t) / t| ≤ C := by
  by_cases hT : 0 ≤ T
  · let H : ℝ → ℝ := fun t => (sinc t)⁻¹
    let f : ℝ → ℝ := dslope H 0
    have hH : AnalyticOnNhd ℝ H (Icc 0 T) := by
      intro t ht
      exact (analyticAt_sinc t).inv
        (sinc_pos (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hTπ)).ne'
    have hf : AnalyticOnNhd ℝ f (Icc 0 T) := hH.dslope 0
    have hdf : ContinuousOn (deriv f) (Icc 0 T) := hf.deriv.continuousOn
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf
    have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0 ⟨le_rfl, hT⟩)
    have hB0 : 0 ≤ B := (norm_nonneg (deriv f 0)).trans (hB 0 ⟨le_rfl, hT⟩)
    refine ⟨2 * A + T * B + 1, by positivity, ?_⟩
    intro ω x hx
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2
    have hfc : ContinuousOn f (Icc 0 x) := hf.continuousOn.mono hsub
    have hdfc : ContinuousOn (deriv f) (Icc 0 x) := hdf.mono hsub
    have hdfi : IntervalIntegrable (deriv f) volume 0 x :=
      hdfc.intervalIntegrable_of_Icc hx.1
    have hb := abs_mul_norm_integral_sin_smul_le hx.1 hfc
      (fun t ht => (hf t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.hasDerivAt) hdfi ω
    have hdi : (∫ t in (0 : ℝ)..x, ‖deriv f t‖) ≤ x * B := by
      calc
        _ ≤ ∫ _t in (0 : ℝ)..x, B := by
          apply intervalIntegral.integral_mono_on hx.1 hdfi.norm intervalIntegrable_const
          intro t ht
          exact hB t (hsub ht)
        _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hfx : ‖f x‖ ≤ A := hA x ⟨hx.1, hx.2⟩
    have hf0 : ‖f 0‖ ≤ A := hA 0 ⟨le_rfl, hT⟩
    have href : IntervalIntegrable (fun t : ℝ => sin (ω * t) / t) volume 0 x := by
      refine (intervalIntegrable_const (c := |ω|)).mono_fun'
        ((by fun_prop : Measurable (fun t : ℝ => sin (ω * t) / t)).aestronglyMeasurable) ?_
      filter_upwards [] with t
      rw [norm_div, norm_eq_abs, norm_eq_abs]
      by_cases ht : t = 0
      · simp [ht]
      · rw [div_le_iff₀ (abs_pos.mpr ht)]
        simpa only [abs_mul] using abs_sin_le_abs (x := ω * t)
    have hfm : IntervalIntegrable (fun t : ℝ => sin (ω * t) * f t) volume 0 x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx.1
      exact (by fun_prop : Continuous (fun t : ℝ => sin (ω * t))).continuousOn.mul hfc
    have hid : (∫ t in (0 : ℝ)..x, sin (ω * t) / sin t) =
        (∫ t in (0 : ℝ)..x, sin (ω * t) / t) + ∫ t in (0 : ℝ)..x, sin (ω * t) * f t := by
      rw [← intervalIntegral.integral_add href hfm]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht hti
      have htI : t ∈ Ioc (0 : ℝ) x := by simpa only [uIoc_of_le hx.1] using hti
      have hs : sin t ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi htI.1 ((htI.2.trans hx.2).trans_lt hTπ)).ne'
      dsimp only [f]
      rw [dslope_of_ne H ht, slope_def_field]
      simp only [H, sinc_zero, inv_one, sub_zero, sinc_of_ne_zero ht]
      field_simp [ht, hs]
      ring
    rw [hid, add_sub_cancel_left]
    simp only [smul_eq_mul, norm_eq_abs] at hb
    simp only [norm_eq_abs] at hdi hfx hf0
    have hiAB : |ω| * |∫ t in (0 : ℝ)..x, sin (ω * t) * f t| ≤ 2 * A + x * B :=
      hb.trans (by linarith)
    exact hiAB.trans (by nlinarith [hx.2])
  · refine ⟨1, zero_lt_one, fun _ω x hx => ?_⟩
    exact (hT (hx.1.trans hx.2)).elim

end Real
