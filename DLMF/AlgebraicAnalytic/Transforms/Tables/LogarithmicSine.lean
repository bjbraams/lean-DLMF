/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import DLMF.Confluent.Basic.ExponentialIntegralSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Fourier sine transform of a logarithmic ratio

DLMF Table 1.14.3, row 14 is the sine transform of
`log |(t + a) / (t - a)|` for positive real `a`. The logarithmic
singularity at `t = a` is integrable, and the transform is taken as an
improper integral at infinity. Translating the logarithms reduces the
calculation to the sine integral on the positive half-line.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.AlgebraicAnalytic

/-- A logarithmic cosine integral in terms of the sine integral, with zero weight at the
upper endpoint. -/
private lemma integral_log_sub_mul_cos {x R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    (∫ t in (0 : ℝ)..R, (Real.log t - Real.log R) * Real.cos (x * t)) =
      -DLMF.Confluent.Real.sinIntegral (x * R) / x := by
  let P (t : ℝ) := (Real.sin (x * t) * (Real.log t - Real.log R) -
    DLMF.Confluent.Real.sinIntegral (x * t)) / x
  have hsin (t : ℝ) : Real.sin (x * t) = (x * t) * Real.sinc (x * t) := by
    by_cases ht : x * t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero ht]
      have ht' : t ≠ 0 := fun h => ht (by simp [h])
      field_simp [ht']
  have hprod (t : ℝ) : Real.sin (x * t) * Real.log t =
      x * Real.sinc (x * t) * (t * Real.log t) := by
    rw [hsin]
    ring
  have hP : Continuous P := by
    have hlog : Continuous (fun t : ℝ => Real.sin (x * t) * Real.log t) := by
      simp_rw [hprod]
      exact (continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id))).mul Real.continuous_mul_log
    have hSi : Continuous DLMF.Confluent.Real.sinIntegral :=
      continuous_iff_continuousAt.mpr fun t =>
        (DLMF.Confluent.Real.hasDerivAt_sinIntegral t).continuousAt
    unfold P
    simp_rw [mul_sub]
    exact (hlog.sub (by fun_prop)).sub
      (hSi.comp (continuous_const.mul continuous_id)) |>.div_const _
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt P ((Real.log t - Real.log R) * Real.cos (x * t)) t := by
    have ht₀ : t ≠ 0 := ne_of_gt ht.1
    have hxt := mul_ne_zero hx.ne' ht₀
    have hlin := (hasDerivAt_id t).const_mul x
    have hSi := (DLMF.Confluent.Real.hasDerivAt_sinIntegral (x * t)).comp t hlin
    have h := ((hlin.sin.mul ((Real.hasDerivAt_log ht₀).sub_const (Real.log R))).sub
      hSi).div_const x
    convert h using 1
    · funext u
      simp only [P, id_eq, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv]
    · simp only [Real.sinc_of_ne_zero hxt, id_eq, mul_one]
      field_simp [ht₀, hx.ne']
      ring
  have hi : IntervalIntegrable (fun t : ℝ =>
      (Real.log t - Real.log R) * Real.cos (x * t)) volume 0 R :=
    (IntervalIntegrable.sub intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_const).mul_continuousOn (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    hP.continuousOn hd hi
  simpa [P, DLMF.Confluent.Real.sinIntegral] using h

/-- Changing the upper endpoint by a fixed amount contributes a vanishing tail after
subtracting the logarithm of the original upper endpoint. -/
private lemma tendsto_intervalIntegral_log_sub_mul_sin_shift (x d e : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in R..R + e,
      (Real.log t - Real.log R) * Real.sin (x * (t + d))) atTop (𝓝 0) := by
  have hb : Tendsto (fun R : ℝ => |e| * (|e| / (R - |e|))) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (-|e|) tendsto_id)
    simpa only [sub_eq_add_neg, div_eq_mul_inv, mul_zero, Function.comp_apply, id_eq] using
      (h.const_mul |e|).const_mul |e|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) _ hb
  filter_upwards [eventually_gt_atTop |e|] with R hR
  have hR₀ : 0 < R := (abs_nonneg e).trans_lt hR
  have hden : 0 < R - |e| := sub_pos.mpr hR
  have hbound (t : ℝ) (ht : t ∈ uIoc R (R + e)) :
      ‖(Real.log t - Real.log R) * Real.sin (x * (t + d))‖ ≤ |e| / (R - |e|) := by
    have ht₁ : R - |e| ≤ t := by
      exact (le_min (by linarith [abs_nonneg e]) (by linarith [neg_abs_le e])).trans ht.1.le
    have ht₂ : t ≤ R + |e| :=
      ht.2.trans (max_le (by linarith [abs_nonneg e]) (by linarith [le_abs_self e]))
    have ht₀ := hden.trans_le ht₁
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    apply abs_le.mpr
    have lower := Real.log_le_sub_one_of_pos (div_pos hR₀ ht₀)
    have upper := Real.log_le_sub_one_of_pos (div_pos ht₀ hR₀)
    rw [Real.log_div hR₀.ne' ht₀.ne', div_sub_one ht₀.ne'] at lower
    rw [Real.log_div ht₀.ne' hR₀.ne', div_sub_one hR₀.ne'] at upper
    constructor
    · have h := lower.trans (div_le_div_of_nonneg_right (by linarith : R - t ≤ |e|) ht₀.le)
      have h' := h.trans (div_le_div_of_nonneg_left (abs_nonneg e) hden ht₁)
      linarith
    · exact upper.trans ((div_le_div_of_nonneg_right (by linarith : t - R ≤ |e|) hR₀.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg e) hden (by linarith [abs_nonneg e])))
  simpa only [add_sub_cancel_left, mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hbound)

/-- DLMF Table 1.14.3, row 14: `ln|(t + a)/(t - a)| ↦ √(2π) sin(ax)/x`, `a > 0`
(conditionally convergent at infinity, integrable logarithmic singularity at `t = a`). -/
@[dlmf 1.14.T3]
theorem tendsto_fourierSinTransform_log_abs {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => Real.sqrt (2 / Real.pi) *
        ∫ t in (0 : ℝ)..R, Real.log |(t + a) / (t - a)| * Real.sin (x * t)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) * Real.sin (a * x) / x)) := by
  let F (d R t : ℝ) := (Real.log t - Real.log R) * Real.sin (x * (t + d))
  have hi (d R u v : ℝ) : IntervalIntegrable (F d R) volume u v :=
    (IntervalIntegrable.sub intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_const).mul_continuousOn (by fun_prop)
  have hshift (R : ℝ) : (∫ t in (0 : ℝ)..R,
      Real.log |(t + a) / (t - a)| * Real.sin (x * t)) =
      (∫ t in (0 : ℝ)..R + a, F (-a) R t) - ∫ t in (0 : ℝ)..R - a, F a R t := by
    have h₁ := intervalIntegral.integral_comp_add_right (a := 0) (b := R) (F (-a) R) a
    have h₂ := intervalIntegral.integral_comp_sub_right (a := 0) (b := R) (F a R) a
    have h₃ : (∫ t in (-a)..(0 : ℝ), F a R t) = -(∫ t in (0 : ℝ)..a, F (-a) R t) := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) (F a R)
      rw [neg_zero] at h
      rw [← h, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F]
      rw [Real.log_neg_eq_log, show x * (-t + a) = -(x * (t + -a)) by ring, Real.sin_neg]
      ring
    have hc₁ := intervalIntegral.integral_add_adjacent_intervals (hi (-a) R 0 a)
      (hi (-a) R a (R + a))
    have hc₂ := intervalIntegral.integral_add_adjacent_intervals (hi a R (-a) 0)
      (hi a R 0 (R - a))
    simp only [zero_add] at h₁
    simp only [zero_sub] at h₂
    have he : (∫ t in (0 : ℝ)..R, Real.log |(t + a) / (t - a)| * Real.sin (x * t)) =
      (∫ t in (0 : ℝ)..R, F (-a) R (t + a)) - ∫ t in (0 : ℝ)..R, F a R (t - a) := by
      rw [← intervalIntegral.integral_sub]
      · apply intervalIntegral.integral_congr_ae
        have hne (b : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ b := by simp [ae_iff]
        filter_upwards [hne a, hne (-a)] with t ht ht' _
        have hp : t + a ≠ 0 := by intro h; apply ht'; linarith
        rw [Real.log_abs, Real.log_div hp (sub_ne_zero.mpr ht)]
        simp only [F, add_neg_cancel_right, sub_add_cancel]
        ring
      · simpa only [sub_self, add_sub_cancel_right] using (hi (-a) R a (R + a)).comp_add_right a
      · simpa only [neg_add_cancel, sub_add_cancel] using (hi a R (-a) (R - a)).comp_sub_right a
    rw [he, h₁, h₂, ← hc₁, ← hc₂, h₃]
    ring
  have hmain (R : ℝ) (hR : 0 < R) :
      (∫ t in (0 : ℝ)..R, F (-a) R t) - (∫ t in (0 : ℝ)..R, F a R t) =
      (2 * Real.sin (x * a) / x) * DLMF.Confluent.Real.sinIntegral (x * R) := by
    rw [← intervalIntegral.integral_sub (hi (-a) R 0 R) (hi a R 0 R)]
    have hident (t : ℝ) : F (-a) R t - F a R t =
        (-2 * Real.sin (x * a)) * ((Real.log t - Real.log R) * Real.cos (x * t)) := by
      dsimp only [F]
      rw [show x * (t + -a) = x * t - x * a by ring, mul_add, Real.sin_sub, Real.sin_add]
      ring
    rw [show (fun t => F (-a) R t - F a R t) = _ from funext hident,
      intervalIntegral.integral_const_mul, integral_log_sub_mul_cos hx hR]
    ring
  have hlim := ((DLMF.Confluent.Real.tendsto_sinIntegral_atTop.comp
    (tendsto_id.const_mul_atTop hx)).const_mul (2 * Real.sin (x * a) / x)).add
      ((tendsto_intervalIntegral_log_sub_mul_sin_shift x (-a) a).sub
        (tendsto_intervalIntegral_log_sub_mul_sin_shift x a (-a)))
  have h := hlim.const_mul (Real.sqrt (2 / Real.pi))
  have hnormal : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_eq_mul_div, mul_div_assoc]
    have hq : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
      apply (div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mpr
      nlinarith [Real.sq_sqrt Real.pi_pos.le]
    rw [hq]
  have hvalue : Real.sqrt (2 / Real.pi) *
      ((2 * Real.sin (x * a) / x) * (π / 2) + (0 - 0)) =
        Real.sqrt (2 * Real.pi) * Real.sin (a * x) / x := by
    rw [← hnormal, mul_comm a x]
    ring
  rw [← hvalue]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop a] with R hR
  dsimp only [Function.comp_apply, id_eq]
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (hi (-a) R 0 R)
    (hi (-a) R R (R + a)), ← intervalIntegral.integral_add_adjacent_intervals (hi a R 0 R)
      (hi a R R (R - a))]
  change Real.sqrt (2 / Real.pi) * (_ + ((∫ t in R..R + a, F (-a) R t) -
    ∫ t in R..R - a, F a R t)) = _
  rw [← hmain R (ha.trans hR)]
  ring

end DLMF.AlgebraicAnalytic
