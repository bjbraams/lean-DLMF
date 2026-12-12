/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import DLMF.Airy.Basic.Properties
import DLMF.Airy.IntegralRepresentations.Oscillatory
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The Airy transform on Schwartz functions

The oscillatory integral for the Airy function identifies the kernel
`Ai(t - x)` with a cubic Fourier multiplier. The phases at opposite
frequencies cancel in the kernel pairing, giving the distributional limit
in DLMF 1.17.16.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real SchwartzMap Topology

namespace DLMF.Airy

/-- Cubic oscillatory factor for the Airy integral. -/
private def oscillation (u t : ℝ) : ℂ :=
  Complex.exp (((t^3/3 + u*t : ℝ) : ℂ) * I)

/-- Identify the oscillatory factor with the Airy integral kernel. -/
private lemma oscillation_eq (u t : ℝ) :
    oscillation u t = IntegralRepresentation.oscillatory u t :=
  (IntegralRepresentation.oscillatory_ofReal u t).symm

/-- The cubic oscillatory factor has unit norm. -/
private lemma norm_oscillation (u t : ℝ) : ‖oscillation u t‖ = 1 := by
  rw [oscillation, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, Real.exp_zero]

/-- Continuity in the oscillatory integration variable. -/
private lemma continuous_oscillation (u : ℝ) : Continuous (oscillation u) := by
  unfold oscillation
  fun_prop

/-- Derivative of the cubic Airy phase. -/
private lemma hasDerivAt_phase (u t : ℝ) :
    HasDerivAt (fun t : ℝ => t^3/3 + u*t) (t^2+u) t := by
  have h₁ : HasDerivAt (fun t : ℝ => t^3/3) (t^2) t := by
    convert (hasDerivAt_pow 3 t).div_const 3 using 1
    norm_num
  have h₂ : HasDerivAt (fun t : ℝ => u*t) u t := by
    simpa only [one_mul, mul_one, id_eq] using (hasDerivAt_id t).const_mul u
  exact h₁.fun_add h₂

/-- Differentiate the oscillatory factor using the phase slope. -/
private lemma hasDerivAt_oscillation (u t : ℝ) :
    HasDerivAt (oscillation u) (oscillation u t * ((t^2+u : ℝ) : ℂ) * I) t := by
  have h := (((hasDerivAt_phase u t).ofReal_comp).mul_const I).cexp
  convert h using 1
  · rfl
  · simp only [oscillation, mul_assoc]

/-- Derivative of the reciprocal phase slope away from stationary points. -/
private lemma hasDerivAt_reciprocal_phaseSlope {u t : ℝ} (h : 0 < t^2+u) :
    HasDerivAt (fun t : ℝ => (t^2+u)⁻¹) (-(2*t/(t^2+u)^2)) t := by
  convert ((hasDerivAt_pow 2 t).add_const u).inv h.ne' using 1
  norm_num
  ring

/-- First integration by parts term for the cubic oscillation. -/
private def oscillationAntiderivativeApprox (u t : ℝ) : ℂ :=
  (-I) * oscillation u t * (↑((t^2+u : ℝ)⁻¹) : ℂ)

/-- Derivative of the approximate primitive with its slope correction. -/
private lemma hasDerivAt_oscillationAntiderivativeApprox {u t : ℝ} (h : 0 < t^2+u) :
    HasDerivAt (oscillationAntiderivativeApprox u)
      (oscillation u t + I * (↑(2*t/(t^2+u)^2 : ℝ) : ℂ) * oscillation u t) t := by
  convert ((hasDerivAt_oscillation u t).const_mul (-I)).mul
    (hasDerivAt_reciprocal_phaseSlope h).ofReal_comp using 1
  · rfl
  push_cast
  have hn : (t : ℂ)^2 + (u : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp [hn, Complex.I_ne_zero]
  linear_combination
    (oscillation u t * ((t:ℂ)^2 + (u:ℂ))^2 : ℂ) * Complex.I_sq

/-- Norm of the approximate primitive in terms of the phase slope. -/
private lemma norm_oscillationAntiderivativeApprox {u t : ℝ} (h : 0 < t^2+u) :
    ‖oscillationAntiderivativeApprox u t‖ = (t^2+u)⁻¹ := by
  simp only [oscillationAntiderivativeApprox, norm_mul, norm_neg, norm_I, norm_oscillation,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]

/-- Integrate the correction from differentiating the reciprocal phase slope. -/
private lemma integral_phaseSlopeCorrection {u A R : ℝ} (hAR : A ≤ R)
    (hD : ∀ t ∈ Icc A R, 0 < t ^ 2 + u) :
    (∫ t in A..R, 2 * t / (t ^ 2 + u) ^ 2) = (A ^ 2 + u)⁻¹ - (R ^ 2 + u)⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => 2 * t / (t ^ 2 + u) ^ 2) (Icc A R) :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t)).continuousOn.div
      (by fun_prop) (fun t ht => pow_ne_zero 2 (hD t ht).ne')
  have hd : ∀ t ∈ uIcc A R,
      HasDerivAt (fun t : ℝ => -(t ^ 2 + u)⁻¹) (2 * t / (t ^ 2 + u) ^ 2) t := by
    rw [uIcc_of_le hAR]
    intro t ht
    have h := (hasDerivAt_reciprocal_phaseSlope (hD t ht)).fun_neg
    convert h using 1
    rw [neg_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hAR)]
  ring

/-- Bound the oscillatory integral on a finite interval. -/
private lemma norm_intervalIntegral_oscillation_le {u A R : ℝ} (hA : 0 ≤ A) (hAR : A ≤ R)
    (hu : 0 < A^2+u) : ‖∫ t in A..R, oscillation u t‖ ≤ 2/(A^2+u) := by
  have hD (t : ℝ) (ht : t ∈ Icc A R) : 0 < t^2+u := by
    have H := pow_le_pow_left₀ hA ht.1 2
    linarith
  let e (t : ℝ) : ℂ := I * (↑(2*t/(t^2+u)^2 : ℝ) : ℂ) * oscillation u t
  let b (t : ℝ) : ℝ := 2*t/(t^2+u)^2
  have hc : ContinuousOn b (Icc A R) := by
    exact (by fun_prop : Continuous (fun t : ℝ => 2*t)).continuousOn.div
      (by fun_prop) (fun t ht => pow_ne_zero 2 (hD t ht).ne')
  have hec : ContinuousOn e (Icc A R) :=
    ((Complex.continuous_ofReal.comp_continuousOn hc).const_mul I).mul
      (continuous_oscillation u).continuousOn
  have hei : IntervalIntegrable e volume A R := hec.intervalIntegrable_of_Icc hAR
  have hE : IntervalIntegrable (oscillation u) volume A R :=
    (continuous_oscillation u).intervalIntegrable A R
  have hdiff : ∀ t ∈ uIcc A R, HasDerivAt (oscillationAntiderivativeApprox u)
      (oscillation u t + e t) t := by
    rw [uIcc_of_le hAR]
    exact fun t ht => hasDerivAt_oscillationAntiderivativeApprox (hD t ht)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hE.add hei)
  rw [intervalIntegral.integral_add hE hei] at heq
  have heNorm : (∫ t in A..R, ‖e t‖) = ∫ t in A..R, b t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hAR] at ht
    have hb : 0 ≤ b t := by dsimp only [b]; exact div_nonneg (by linarith [ht.1]) (by positivity)
    simp only [e, b, norm_mul, norm_I, norm_oscillation, Complex.norm_real, Real.norm_eq_abs,
      one_mul, mul_one]
    exact abs_of_nonneg hb
  have hbInt := integral_phaseSlopeCorrection hAR hD
  have heNorm' := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := e) hAR
  rw [heNorm] at heNorm'
  dsimp only [b] at heNorm'
  rw [hbInt] at heNorm'
  have hex : (∫ t in A..R, oscillation u t) =
      oscillationAntiderivativeApprox u R - oscillationAntiderivativeApprox u A -
        ∫ t in A..R, e t := eq_sub_of_add_eq heq
  rw [hex, div_eq_mul_inv]
  have hnorm₁ : ‖oscillationAntiderivativeApprox u R - oscillationAntiderivativeApprox u A‖ ≤
      ‖oscillationAntiderivativeApprox u R‖ + ‖oscillationAntiderivativeApprox u A‖ :=
    norm_sub_le _ _
  have hnorm₂ :
      ‖oscillationAntiderivativeApprox u R - oscillationAntiderivativeApprox u A -
        ∫ t in A..R, e t‖ ≤
      ‖oscillationAntiderivativeApprox u R - oscillationAntiderivativeApprox u A‖ +
        ‖∫ t in A..R, e t‖ := norm_sub_le _ _
  apply hnorm₂.trans
  rw [norm_oscillationAntiderivativeApprox hu,
    norm_oscillationAntiderivativeApprox (hD R ⟨hAR, le_rfl⟩)] at hnorm₁
  linarith

/-- Growth estimate for the oscillatory integral in the Airy parameter. -/
private lemma norm_intervalIntegral_oscillation_le_growth (u : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ t in (0 : ℝ)..R, oscillation u t‖ ≤ 4 + |u| := by
  let A := 2+|u|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hu : 1 ≤ A^2+u := by
    dsimp [A]
    nlinarith [abs_nonneg u, neg_abs_le u, sq_nonneg |u|]
  have hshort {s : ℝ} (hs : 0 ≤ s) : ‖∫ t in (0 : ℝ)..s, oscillation u t‖ ≤ s := by
    simpa only [sub_zero, abs_of_nonneg hs, one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := s) (C := 1) (fun t _ => (norm_oscillation u t).le))
  rcases le_total R A with h | h
  · exact (hshort hR).trans (by dsimp [A] at h; linarith)
  have hE := continuous_oscillation u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hE.intervalIntegrable 0 A) (hE.intervalIntegrable A R)]
  have hb := norm_intervalIntegral_oscillation_le hA h (zero_lt_one.trans_le hu)
  have hp := div_le_self (show (0:ℝ) ≤ 2 by norm_num) hu
  exact (norm_add_le _ _).trans (by dsimp [A] at *; linarith [hshort hA])

/-- Symmetrically truncated Airy integral with Fourier normalization. -/
private def truncatedAiryIntegral (R u : ℝ) : ℂ :=
  (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ t in -R..R, oscillation u t

/-- Pair the negative and positive halves of the oscillatory integral. -/
private lemma integral_symmetric_oscillation (u R : ℝ) :
    (∫ t in -R..R, oscillation u t) =
      2 * ∫ t in (0 : ℝ)..R, (Real.cos (t^3/3 + u*t) : ℂ) := by
  have hmid :
      (∫ t in -R..(0 : ℝ), oscillation u t) =
        ∫ t in (0 : ℝ)..R, oscillation u (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hc := continuous_oscillation u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R), hmid]
  have hnc : Continuous (fun t : ℝ => oscillation u (-t)) :=
    hc.comp continuous_neg
  rw [← intervalIntegral.integral_add (hnc.intervalIntegrable 0 R) (hc.intervalIntegrable 0 R),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have harg : (-t)^3 / 3 + u*(-t) = -(t^3/3+u*t) := by ring
  simp only [oscillation, harg, Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg]
  push_cast
  ring

/-- The symmetric truncations converge to Ai. -/
private lemma tendsto_truncatedAiryIntegral (u : ℝ) :
    Tendsto (fun R : ℝ => truncatedAiryIntegral R u) atTop (𝓝 (airyAi u)) := by
  have h := (airyAi_cos_integral u).tendsto.const_mul (↑(π⁻¹ : ℝ) : ℂ)
  have he : (↑(π⁻¹ : ℝ) : ℂ) * ((π : ℂ) * airyAi u) = airyAi u := by
    rw [← mul_assoc, Complex.ofReal_inv,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
  rw [he] at h
  refine h.congr fun R => ?_
  rw [truncatedAiryIntegral, integral_symmetric_oscillation, ← mul_assoc, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Continuous dependence of the truncated integral on the Airy parameter. -/
private lemma continuous_truncatedAiryIntegral (R : ℝ) : Continuous (truncatedAiryIntegral R) := by
  apply Continuous.const_mul
  refine intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => 1)
    (fun u => (continuous_oscillation u).aestronglyMeasurable)
    (fun u => ae_of_all _ fun t _ => (norm_oscillation u t).le)
    (intervalIntegrable_const) (ae_of_all _ fun t _ => ?_)
  unfold oscillation
  fun_prop

/-- Growth bound uniform in the truncation radius. -/
private lemma norm_truncatedAiryIntegral_le (u : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖truncatedAiryIntegral R u‖ ≤ (4/π)*(1+‖u‖) := by
  have he :
      (∫ t in (0:ℝ)..R, (Real.cos (t^3/3+u*t) : ℂ)) =
        (↑((∫ t in (0:ℝ)..R, oscillation u t).re) : ℂ) := by
    simpa only [← oscillation_eq] using IntegralRepresentation.integral_cos u R
  rw [truncatedAiryIntegral, integral_symmetric_oscillation, he, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ ((2*π)⁻¹ : ℝ))]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_intervalIntegral_oscillation_le_growth u hR))
    (by norm_num)) (by positivity)
    |>.trans ?_
  rw [Real.norm_eq_abs]
  have hπ := Real.pi_pos
  field_simp [Real.pi_ne_zero]
  linarith [abs_nonneg u]

/-- Growth estimate for Ai on the real axis. -/
private lemma norm_airyAi_le_growth (u : ℝ) : ‖airyAi u‖ ≤ (4/π)*(1+‖u‖) :=
  le_of_tendsto (tendsto_truncatedAiryIntegral u).norm
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hR => norm_truncatedAiryIntegral_le u hR)

/-- Integrability of a Schwartz norm with a linear weight. -/
private lemma integrable_one_add_norm_mul_norm_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => (1+‖x‖)*‖g x‖) := by
  have H := SchwartzMap.integrable_norm_rpow_mul_norm (μ := (volume : Measure ℝ))
    g (s := 1) zero_le_one
  convert g.integrable.norm.add H using 1
  ext x
  simp only [Real.rpow_one, Pi.add_apply]
  ring

/-- Linear control of the norm after an affine change. -/
private lemma norm_one_add_affine_le (u b x : ℝ) :
    1+‖u+b*x‖ ≤ (1+‖u‖+‖b‖)*(1+‖x‖) := by
  have h := norm_add_le u (b*x)
  rw [norm_mul] at h
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg x), norm_nonneg b, norm_nonneg x]

/-- Separate the linear modulation in the cubic oscillation. -/
private lemma oscillation_add_affine (u b x s : ℝ) :
    oscillation (u+b*x) s = oscillation u s * cexp ((↑(b*x*s : ℝ) : ℂ)*I) := by
  unfold oscillation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Integrate the modulated oscillation against a Schwartz function. -/
private lemma integral_oscillation_affine (g : 𝓢(ℝ, ℂ)) (u b s : ℝ) :
    (∫ x, oscillation (u+b*x) s * g x) =
      oscillation u s * (𝓕 g) (-b*s/(2*π)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [oscillation_add_affine, mul_assoc, smul_eq_mul]
  congr 2
  rw [Real.inner_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Fourier expression for the truncated affine Airy pairing. -/
private lemma integral_truncatedAiry_affine (g : 𝓢(ℝ, ℂ)) (u b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, truncatedAiryIntegral R (u+b*x) * g x) =
      (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ s in -R..R, oscillation u s * (𝓕 g) (-b*s/(2*π)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-R) R)
  have hν : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let F (z : ℝ × ℝ) : ℂ := oscillation (u+b*z.1) z.2 * g z.1
  have hFc : Continuous F := by
    unfold F oscillation
    have hg := g.continuous
    fun_prop
  have hFm : AEStronglyMeasurable F ((volume : Measure ℝ).prod ν) :=
    hFc.aestronglyMeasurable
  have hFi : Integrable F ((volume : Measure ℝ).prod ν) :=
    (g.integrable.norm.comp_fst ν).mono' hFm (ae_of_all _ fun z => by
      change ‖oscillation (u+b*z.1) z.2 * g z.1‖ ≤ ‖g z.1‖
      simp only [norm_mul, norm_oscillation, one_mul, le_rfl])
  have hR' : -R ≤ R := by linarith
  calc
    (∫ x, truncatedAiryIntegral R (u+b*x) * g x) =
        (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ x, ∫ s, F (x,s) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change truncatedAiryIntegral R (u+b*x) * g x =
        (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ s, oscillation (u+b*x) s * g x ∂ν
      rw [truncatedAiryIntegral, intervalIntegral.integral_of_le hR', integral_mul_const, mul_assoc]
    _ = _ := by
      rw [integral_integral_swap hFi, intervalIntegral.integral_of_le hR']
      simp_rw [F, integral_oscillation_affine]
      rfl

/-- Integrability of the transformed Schwartz function after affine substitution. -/
private lemma integrable_fourier_affine (g : 𝓢(ℝ, ℂ)) {b : ℝ} (hb : b ≠ 0) :
    Integrable (fun s : ℝ => (𝓕 g) (-b*s/(2*π))) := by
  have h := (𝓕 g).integrable.comp_mul_left' (R := -b/(2*π))
    (div_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have he (s : ℝ) : -b*s/(2*π) = (-b/(2*π))*s := by ring
  simpa only [he] using h

/-- Limit formula for the affine Ai pairing before Fourier normalization. -/
private lemma integral_airyAi_affine_raw (g : 𝓢(ℝ, ℂ)) (u b : ℝ) (hb : b ≠ 0) :
    (∫ x : ℝ, airyAi (u+b*x : ℝ) * g x) =
      (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ s, oscillation u s * (𝓕 g) (-b*s/(2*π)) := by
  have hc : ∀ R : ℝ, AEStronglyMeasurable (fun x => truncatedAiryIntegral R (u+b*x) * g x)
      (volume : Measure ℝ) :=
    fun R => by
      have h := (continuous_truncatedAiryIntegral R).comp
        (continuous_const.add (continuous_const.mul continuous_id) :
          Continuous (fun x : ℝ => u + b * x))
      exact (h.mul g.continuous).aestronglyMeasurable
  let C := (4/π)*(1+‖u‖+‖b‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm := (integrable_one_add_norm_mul_norm_schwartz g).const_mul C
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x => C*((1+‖x‖)*‖g x‖)) (Eventually.of_forall hc) ?_ hm
    (ae_of_all _ fun x => (tendsto_truncatedAiryIntegral (u+b*x)).mul_const (g x))
  swap
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      calc
        ‖truncatedAiryIntegral R (u+b*x)‖ * ‖g x‖ ≤
            ((4/π)*(1+‖u+b*x‖))*‖g x‖ :=
          mul_le_mul_of_nonneg_right (norm_truncatedAiryIntegral_le _ hR) (norm_nonneg _)
        _ ≤ _ := by
          have h := norm_one_add_affine_le u b x
          dsimp only [C]
          rw [mul_assoc]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
            (by positivity : 0 ≤ (4/π : ℝ))).trans_eq ?_
          ring
  have hFI := integrable_fourier_affine g hb
  have hFic : AEStronglyMeasurable (fun s => oscillation u s * (𝓕 g) (-b*s/(2*π)))
      (volume : Measure ℝ) :=
    (continuous_oscillation u).aestronglyMeasurable.mul hFI.aestronglyMeasurable
  have hI : Integrable (fun s => oscillation u s * (𝓕 g) (-b*s/(2*π))) := by
    refine hFI.norm.mono' hFic (ae_of_all _ fun s => ?_)
    rw [norm_mul, norm_oscillation, one_mul]
  have hres := (intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id).const_mul
    (↑((2*π)⁻¹ : ℝ) : ℂ)
  exact tendsto_nhds_unique ht (hres.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR =>
    (integral_truncatedAiry_affine g u b hR).symm))

/-- Cubic Fourier multiplier for the Airy transform. -/
private def airyPhase (ξ : ℝ) : ℂ :=
  cexp ((↑((2*π*ξ)^3/3 : ℝ) : ℂ) * I)

/-- Opposite frequencies give reciprocal Airy multipliers. -/
private lemma airyPhase_mul_neg (ξ : ℝ) : airyPhase (-ξ) * airyPhase ξ = 1 := by
  rw [airyPhase, airyPhase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have h : (2*π*(-ξ))^3/3 + (2*π*ξ)^3/3 = 0 := by ring
  rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The Airy phase has temperate growth. -/
private lemma airyPhase_hasTemperateGrowth : airyPhase.HasTemperateGrowth := by
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (by simp_rw [div_eq_mul_inv]; fun_prop : (fun ξ : ℝ => (2*π*ξ)^3/3).HasTemperateGrowth)

/-- Fourier formula for the affine pairing of Ai with a Schwartz function. -/
private lemma integral_airyAi_affine (g : 𝓢(ℝ, ℂ)) (u b : ℝ) (hb : b ≠ 0) :
    (∫ x : ℝ, airyAi (u+b*x : ℝ) * g x) =
      ∫ ξ : ℝ, cexp ((↑(2*π*(ξ*u) : ℝ) : ℂ)*I) * airyPhase ξ * (𝓕 g) (-b*ξ) := by
  rw [integral_airyAi_affine_raw g u b hb]
  let F : ℝ → ℂ := fun s => oscillation u s * (𝓕 g) (-b*s/(2*π))
  have hs : (∫ ξ : ℝ, F ((2*π)*ξ)) = (↑((2*π)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, F s := by
    rw [Measure.integral_comp_mul_left, abs_of_nonneg (by positivity)]
    rfl
  change _ * (∫ s : ℝ, F s) = _
  rw [← hs]
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [F]
  rw [oscillation, airyPhase, mul_assoc, ← Complex.exp_add]
  have hb' : -b * (2 * (π * ξ)) / (2 * π) = -b*ξ := by field_simp [Real.pi_ne_zero]
  rw [hb']
  congr 2
  push_cast
  ring

/-- Schwartz transform defined by multiplication by the cubic Airy phase in frequency. -/
private def airyTransform (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ airyPhase (𝓕 g))

/-- Integral formula for the Airy transform at a point. -/
private lemma airyTransform_apply (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (∫ x : ℝ, airyAi (u-x : ℝ) * g x) = airyTransform g u := by
  have H := integral_airyAi_affine g u (-1) (by norm_num)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg] at H
  rw [H]
  unfold airyTransform
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply airyPhase_hasTemperateGrowth, Real.inner_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Pair Ai with the transformed Schwartz function. -/
private lemma integral_airyAi_mul_airyTransform (g : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (∫ t : ℝ, airyAi (t-a : ℝ) * airyTransform g t) = g a := by
  let F : ℝ → ℂ := fun ξ =>
    cexp ((↑(2*π*(ξ * -a) : ℝ) : ℂ)*I) * airyPhase ξ * (𝓕 (airyTransform g)) (-ξ)
  have ht : (∫ t : ℝ, airyAi (t-a : ℝ) * airyTransform g t) = ∫ ξ : ℝ, F ξ := by
    simpa only [one_mul, neg_add_eq_sub, neg_one_mul, F] using
      integral_airyAi_affine (airyTransform g) (-a) 1 one_ne_zero
  have hneg : (∫ ξ : ℝ, F (-ξ)) = ∫ ξ : ℝ, F ξ := by
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
      Measure.integral_comp_mul_left F (-1)
  have hg : (𝓕⁻ (𝓕 g)) a = g a :=
    congrArg (fun f : 𝓢(ℝ, ℂ) => f a) (FourierTransform.fourierInv_fourier_eq g)
  rw [ht, ← hneg, ← hg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hf : 𝓕 (airyTransform g) = SchwartzMap.smulLeftCLM ℂ airyPhase (𝓕 g) :=
    FourierTransform.fourier_fourierInv_eq _
  simp only [F, neg_mul_neg, neg_neg, hf, SchwartzMap.smulLeftCLM_apply_apply
    airyPhase_hasTemperateGrowth, smul_eq_mul, Real.inner_apply]
  rw [mul_assoc, ← mul_assoc (airyPhase (-ξ)), airyPhase_mul_neg, one_mul]

end DLMF.Airy

namespace DLMF.Airy

/-- Growth bound for Ai after affine substitution. -/
private lemma norm_airyAi_affine_le (u b x : ℝ) :
    ‖airyAi (u+b*x : ℝ)‖ ≤ (4/π)*(1+‖u‖+‖b‖)*(1+‖x‖) :=
  (norm_airyAi_le_growth _).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_one_add_affine_le u b x) (by positivity)

/-- Integrability of an affine Ai factor times a Schwartz function. -/
private lemma integrable_airyAi_affine_mul_schwartz (g : 𝓢(ℝ, ℂ)) (u b : ℝ) :
    Integrable (fun x : ℝ => airyAi (u+b*x : ℝ) * g x) := by
  let C := (4/π)*(1+‖u‖+‖b‖)
  have hc : Continuous (fun x : ℝ => airyAi (u+b*x : ℝ) * g x) := by
    have := differentiable_airyAi.continuous
    have := g.continuous
    fun_prop
  refine ((integrable_one_add_norm_mul_norm_schwartz g).const_mul C).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_airyAi_affine_le u b x) (norm_nonneg _)

/-- Bound for Ai evaluated at a difference. -/
private lemma norm_airyAi_sub_le {R t : ℝ} (ht : ‖t‖ ≤ R) (x : ℝ) :
    ‖airyAi (t-x : ℝ)‖ ≤ (4/π)*(1+R)*(1+‖x‖) := by
  refine (norm_airyAi_le_growth _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := norm_sub_le t x
  nlinarith [mul_nonneg ((norm_nonneg t).trans ht) (norm_nonneg x)]

/-- Evaluate the truncated Airy kernel pairing. -/
private lemma integral_airy_kernel_truncated (g : 𝓢(ℝ, ℂ)) (a : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x : ℝ, (∫ t in -R..R, airyAi (t-x : ℝ) * airyAi (t-a : ℝ)) * g x) =
      ∫ t in -R..R, airyAi (t-a : ℝ) * airyTransform g t := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-R) R)
  have hν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℂ := fun z => airyAi (z.2-z.1 : ℝ) * airyAi (z.2-a : ℝ) * g z.1
  have hFc : Continuous F := by
    unfold F
    have := differentiable_airyAi.continuous
    have := g.continuous
    fun_prop
  let C := ((4/π)*(1+R))^2*(1+‖a‖)
  have hBc : Continuous (fun z : ℝ × ℝ => C*((1+‖z.1‖)*‖g z.1‖)) := by
    have := g.continuous
    fun_prop
  have hFbounds : ∀ᵐ z ∂(volume : Measure ℝ).prod ν,
      ‖F z‖ ≤ C*((1+‖z.1‖)*‖g z.1‖) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hFc.norm.measurable hBc.measurable)).2
    exact ae_of_all _ fun x => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      have hR' : ‖t‖ ≤ R := by rw [Real.norm_eq_abs, abs_le]; exact ⟨ht.1.le, ht.2⟩
      change ‖airyAi (t-x : ℝ) * airyAi (t-a : ℝ) * g x‖ ≤ C*((1+‖x‖)*‖g x‖)
      simp only [norm_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (norm_airyAi_sub_le hR' x)
        (norm_airyAi_sub_le hR' a) (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
      dsimp only [C]
      ring
  have hFi : Integrable F ((volume : Measure ℝ).prod ν) :=
    (((integrable_one_add_norm_mul_norm_schwartz g).const_mul C).comp_fst ν).mono'
      hFc.aestronglyMeasurable hFbounds
  have hR' : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hR']
  calc
    (∫ x : ℝ, (∫ t in -R..R, airyAi (t-x : ℝ) * airyAi (t-a : ℝ)) * g x) =
        ∫ x : ℝ, ∫ t, F (x,t) ∂ν := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [intervalIntegral.integral_of_le hR', ← integral_mul_const]
    _ = _ := by
      rw [integral_integral_swap hFi]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      change (∫ x : ℝ, airyAi (t-x : ℝ) * airyAi (t-a : ℝ) * g x) = _
      simp_rw [mul_right_comm _ (airyAi (t-a : ℝ)) (g _)]
      rw [integral_mul_const, airyTransform_apply, mul_comm]

/-- The truncated Airy kernel converges to evaluation on Schwartz functions.
The Airy transform is Fourier multiplication by a cubic phase, whose values at
opposite frequencies are reciprocal. -/
theorem tendsto_airy_kernel_schwartz (g : 𝓢(ℝ, ℂ)) (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ x : ℝ, (∫ t in -R..R,
      airyAi (t - x : ℝ) * airyAi (t - a : ℝ)) * g x) atTop (𝓝 (g a)) := by
  have hi := integrable_airyAi_affine_mul_schwartz (airyTransform g) (-a) 1
  have hi' : Integrable (fun t : ℝ => airyAi (t-a : ℝ) * airyTransform g t) := by
    simpa only [one_mul, neg_add_eq_sub] using hi
  have ht := intervalIntegral_tendsto_integral hi' tendsto_neg_atTop_atBot tendsto_id
  rw [integral_airyAi_mul_airyTransform] at ht
  exact ht.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR =>
    (integral_airy_kernel_truncated g a hR).symm)

end DLMF.Airy
