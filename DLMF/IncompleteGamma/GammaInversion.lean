/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import DLMF.IncompleteGamma.Basic.Definitions
import DLMF.IncompleteGamma.Regularized
import DLMFMathlib.Analysis.Complex.LaplaceInversion
import DLMF.IncompleteGamma.IntegralTransforms
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay

/-!
# Vertical inverse-Laplace contours for incomplete gamma ratios

Temme, *Special Functions* (1996), Chapter 11, equation (11.20), pages 282–283.
The upward vertical tangent cancels the factor `i` in `2πi`. The normalized
principal power of `1+s` has no cut on the lines with real part greater than `-1`.
Absolute convergence follows from a vertical power majorant of order `a+1`, using
Mathlib's integrability theorem for negative powers of the Japanese bracket.
The positive-line evaluation applies Mathlib's Fourier inversion formula to TauCeti's
continuous clamped gamma distribution function and uses the Laplace transform in
DLMF 8.14.1. Shifting the contour across the simple pole at zero gives the
negative-line upper-ratio evaluation; a power bound makes both horizontal connectors
vanish.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.Confluent

/-- The inverse-Laplace kernel `exp(zs)/(s(1+s)^a)` on `s=c+it`.
Temme (11.20). -/
@[expose]
def gammaInversionKernel (a z c t : ℝ) : ℂ :=
  let s : ℂ := c + t * I
  exp (z * s) / (s * (1 + s) ^ (a : ℂ))

/-- The defining principal-power inverse-Laplace kernel. -/
theorem gammaInversionKernel_def (a z c t : ℝ) :
    gammaInversionKernel a z c t =
      exp (z * (c + t * I)) / ((c + t * I) * (1 + (c + t * I)) ^ (a : ℂ)) := rfl

/-- Positive shape gives absolute integrability on every admissible vertical line.
Temme (11.20). -/
theorem integrable_gammaInversionKernel {a z c : ℝ} (ha : 0 < a)
    (hz : 0 < z) (hc : -1 < c) (hc0 : c ≠ 0) :
    Integrable (gammaInversionKernel a z c) := by
  have hd : 0 < |c| := abs_pos.mpr hc0
  let D := 1 + |c|⁻¹
  let E := Real.exp (z * |c|)
  have hE : 0 < E := Real.exp_pos _
  have hi := (Complex.integrable_norm_vertical_rpow (a := a + 1)
    (σ := 1 + c) (by linarith) (by linarith)).1.const_mul (E * D)
  apply hi.mono'
  · have he : gammaInversionKernel a z c = fun t : ℝ =>
        exp (z * ((c : ℂ) + t * I)) /
          (((c : ℂ) + t * I) * (1 + ((c : ℂ) + t * I)) ^ (a : ℂ)) := by
      funext t
      exact gammaInversionKernel_def a z c t
    rw [he]
    exact Measurable.aestronglyMeasurable (by fun_prop : Measurable fun t : ℝ =>
      exp (z * ((c : ℂ) + t * I)) /
        (((c : ℂ) + t * I) * (1 + ((c : ℂ) + t * I)) ^ (a : ℂ)))
  · exact Filter.Eventually.of_forall fun t => by
      let s : ℂ := c + t * I
      have hn : |c| ≤ ‖s‖ := by
        simpa only [s, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_self, add_zero] using abs_re_le_norm s
      have hnpos : 0 < ‖s‖ := hd.trans_le hn
      have hn1 : 0 < ‖1 + s‖ := by
        have h := abs_re_le_norm (1 + s)
        have he : (1 + s).re = 1 + c := by simp [s]
        rw [he, abs_of_pos (by linarith : 0 < 1 + c)] at h
        exact lt_of_lt_of_le (by linarith) h
      have hb : ‖1 + s‖ ≤ D * ‖s‖ := by
        have hnorm := norm_add_le (1 : ℂ) s
        rw [norm_one] at hnorm
        have hr : 1 ≤ |c|⁻¹ * ‖s‖ := by
          rw [inv_mul_eq_div]
          exact (le_div_iff₀ hd).mpr (by simpa only [one_mul] using hn)
        dsimp only [D]
        nlinarith
      have hratio : 1 / ‖s‖ ≤ D / ‖1 + s‖ := by
        apply (div_le_div_iff₀ hnpos hn1).mpr
        simpa only [one_mul] using hb
      have hp : ‖1 + s‖ ^ (-(a + 1)) = ‖1 + s‖ ^ (-a) / ‖1 + s‖ := by
        rw [show -(a + 1) = -a - 1 by ring, Real.rpow_sub hn1, Real.rpow_one]
      have hzE : Real.exp (z * c) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self c) hz.le)
      have heq : ((1 + c : ℝ) : ℂ) + t * I = 1 + s := by dsimp only [s]; push_cast; ring
      rw [gammaInversionKernel_def, norm_div, norm_mul, Complex.norm_cpow_real, norm_exp]
      simp only [mul_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, zero_mul, sub_zero]
      rw [heq, hp, Real.rpow_neg (norm_nonneg _)]
      calc
        _ ≤ E / (‖s‖ * ‖1 + s‖ ^ a) :=
          div_le_div_of_nonneg_right hzE (by positivity)
        _ = E * (1 / ‖s‖) * (‖1 + s‖ ^ a)⁻¹ := by ring
        _ ≤ E * (D / ‖1 + s‖) * (‖1 + s‖ ^ a)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hE.le)
            (by positivity)
        _ = _ := by ring

/-- Exponential damping makes the clamped real gamma distribution function integrable.
Every real shape is allowed. -/
theorem integrable_exp_mul_regularizedGamma {a c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => exp (-(c : ℂ) * y) * (TauCeti.regularizedGamma a y : ℂ)) := by
  have hi : Integrable ((Ioi (0 : ℝ)).indicator (fun y : ℝ => Real.exp (-c * y))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0)
  apply hi.mono'
  · exact ((by fun_prop : Continuous fun y : ℝ => exp (-(c : ℂ) * y)).mul
      (continuous_ofReal.comp (TauCeti.continuous_regularizedGamma a))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      by_cases hy : 0 < y
      · rw [indicator_of_mem hy, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (TauCeti.regularizedGamma_nonneg a y)]
        simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.regularizedGamma_le_one a y)
      · rw [indicator_of_notMem hy,
          TauCeti.regularizedGamma_eq_zero_of_nonpos_right a (le_of_not_gt hy)]
        simp only [ofReal_zero, mul_zero, norm_zero, le_refl]
/-- The right-hand inversion line represents the lower regularized gamma ratio.
Temme (11.20). -/
theorem regularizedGamma_eq_vertical_integral {a z c : ℝ} (ha : 0 < a)
    (hz : 0 < z) (hc : 0 < c) :
    regularizedGamma a z = (2 * π : ℂ)⁻¹ *
      ∫ t : ℝ, gammaInversionKernel a z c t := by
  let f : ℝ → ℂ := fun y => TauCeti.regularizedGamma a y
  let L : ℝ → ℂ := fun t => 1 / (((c : ℂ) + t * I) *
    (1 + ((c : ℂ) + t * I)) ^ (a : ℂ))
  have hL (t : ℝ) : L t = ∫ y : ℝ, exp (-((c : ℂ) + t * I) * y) • f y := by
    let w : ℂ := c + t * I
    have hw : 0 < w.re := by simpa only [w, add_re, ofReal_re,
      mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self, add_zero] using hc
    have h := regularizedGamma_laplace (a := w) (b := (a : ℂ)) hw
      (by simp only [ofReal_re]; linarith)
    have he : (1 + w) ^ (-(a : ℂ)) / w = L t := by
      rw [Complex.cpow_neg]
      dsimp only [L, w]
      simp only [mul_inv, div_eq_mul_inv]
      ring
    rw [he] at h
    rw [← h, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only [f]
      by_cases hy : 0 < y
      · rw [indicator_of_mem hy, regularizedGamma_ofReal ha hy]
        rfl
      · rw [indicator_of_notMem hy,
          TauCeti.regularizedGamma_eq_zero_of_nonpos_right a (le_of_not_gt hy)]
        simp only [ofReal_zero, smul_zero]
  have hLi : Integrable L := by
    have hi := (integrable_gammaInversionKernel ha zero_lt_one
      (by linarith : -1 < c) hc.ne').norm.const_mul (Real.exp (-c))
    apply hi.mono'
    · exact (by fun_prop : Measurable L).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        have he : ‖L t‖ = Real.exp (-c) * ‖gammaInversionKernel a 1 c t‖ := by
          simp only [gammaInversionKernel_def, L, norm_div, norm_one, norm_mul,
            Complex.norm_cpow_real, norm_exp]
          simp only [ofReal_one, one_mul, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, zero_mul, sub_self, add_zero]
          rw [← mul_div_assoc, ← Real.exp_add]
          simp only [neg_add_cancel, Real.exp_zero, one_div]
        exact he.le
  have hinv := Complex.integral_vertical_laplace_eq (c := c) (x := z)
    (integrable_exp_mul_regularizedGamma (a := a) hc) hL hLi
    (continuous_ofReal.comp (TauCeti.continuous_regularizedGamma a)).continuousAt
  rw [regularizedGamma_ofReal ha hz]
  calc
    _ = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, exp (((c : ℂ) + t * I) * z) * L t := hinv.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        rw [gammaInversionKernel_def]
        dsimp only [L]
        rw [mul_one_div]
        congr 2
        ring

/-- The line between `-1` and zero represents minus the upper gamma ratio.
Temme (11.20). -/
theorem regularizedIncompleteGammaQ_eq_vertical_integral {a z c : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hc : -1 < c) (hc0 : c < 0) :
    regularizedIncompleteGammaQ a z = -(2 * π : ℂ)⁻¹ *
      ∫ t : ℝ, gammaInversionKernel a z c t := by
  let R : ℂ → ℂ := fun s => 1 / (s * (1 + s) ^ (a : ℂ))
  let φ : ℂ → ℂ := fun s => exp (z * s) / (1 + s) ^ (a : ℂ)
  have hb (s : ℂ) (hs : 2 ≤ ‖s‖) : ‖R s‖ ≤ (2 : ℝ) ^ a * ‖s‖ ^ (-(a + 1)) := by
    have hsp : 0 < ‖s‖ := by linarith
    have hn : ‖s‖ ≤ ‖1 + s‖ + 1 := by
      simpa only [add_sub_cancel_left, norm_one] using norm_sub_le (1 + s) (1 : ℂ)
    have hp := Complex.norm_cpow_le_of_norm_lower_bound (z := 1 + s) (s := -(a : ℂ))
      (r := ‖s‖ / 2) (by positivity) (by linarith) (by simp only [neg_re, ofReal_re]; linarith)
    simp only [neg_im, ofReal_im, neg_zero, abs_zero, mul_zero, Real.exp_zero, mul_one,
      neg_re, ofReal_re, Complex.cpow_neg, norm_inv] at hp
    have he : ‖s‖⁻¹ * ‖s‖ ^ (-a) = ‖s‖ ^ (-(a + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hsp]
      congr 1
      ring
    calc
      ‖R s‖ = ‖s‖⁻¹ * ‖(1 + s) ^ (a : ℂ)‖⁻¹ := by
        simp only [R, one_div, mul_inv, norm_mul, norm_inv]
      _ ≤ ‖s‖⁻¹ * (‖s‖ / 2) ^ (-a) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2 : ℝ) ^ a * (‖s‖⁻¹ * ‖s‖ ^ (-a)) := by
        rw [Real.div_rpow (norm_nonneg _) (by norm_num), Real.rpow_neg (x := 2) (by norm_num),
          div_inv_eq_mul]
        ring
      _ = _ := by rw [he]
  have hhor {l : Filter ℝ} (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
      Tendsto (fun T : ℝ => ∫ x in c..1,
        exp ((z : ℂ) * (x + T * I)) * R (x + T * I)) l (𝓝 0) := by
    exact Complex.tendsto_integral_horizontal_exp_mul_of_norm_le
      (c := c) (C := (2 : ℝ) ^ a) (K := 2) (a := a + 1) le_rfl (by linarith)
      (by positivity) (by linarith) hz.le (fun s _ hs => hb s hs) hl
  have hφ : DifferentiableOn ℂ φ (Complex.re ⁻¹' Icc c 1) := by
    intro s hs
    have harg : 1 + s ∈ slitPlane := Or.inl (by simp only [add_re, one_re]; linarith [hs.1])
    apply DifferentiableAt.differentiableWithinAt
    have hb : DifferentiableAt ℂ (fun w : ℂ => 1 + w) s := by fun_prop
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => exp ((z : ℂ) * w)) s).div
      (hb.cpow_const harg) (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero harg)))
  have hv (d : ℝ) : (fun y : ℝ => φ (d + y * I) / (d + y * I - 0)) =
      gammaInversionKernel a z d := by
    funext y
    rw [gammaInversionKernel_def]
    dsimp only [φ]
    rw [sub_zero, div_div]
    congr 1
    ring
  have hh (T : ℝ) : (fun x : ℝ => φ (x + T * I) / (x + T * I - 0)) =
      (fun x : ℝ => exp ((z : ℂ) * (x + T * I)) * R (x + T * I)) := by
    funext x
    dsimp only [φ, R]
    simp only [sub_zero, div_eq_mul_inv, mul_inv, one_mul]
    ring
  have hs := Complex.BarnesResidue.vertical_shift (φ := φ) (p := (0 : ℂ))
    (c₁ := c) (c₂ := 1) hc0 zero_lt_one hφ
    (by rw [hv]; exact integrable_gammaInversionKernel ha hz hc hc0.ne)
    (by rw [hv]; exact integrable_gammaInversionKernel ha hz (by norm_num) one_ne_zero)
    (by simp_rw [hh]; exact hhor tendsto_abs_atTop_atTop)
    (by simp_rw [hh]; exact hhor tendsto_abs_atBot_atTop)
  rw [hv, hv] at hs
  have hp0 : φ 0 = 1 := by simp [φ]
  rw [hp0, mul_one] at hs
  have he := congrArg (fun v : ℂ => (2 * π : ℂ)⁻¹ * v) hs
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [inv_mul_cancel₀ hπ] at he
  rw [regularizedIncompleteGammaQ, regularizedGamma_eq_vertical_integral ha hz zero_lt_one]
  linear_combination -he

end DLMF.Confluent
