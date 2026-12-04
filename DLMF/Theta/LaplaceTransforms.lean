/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Theta.Basic.Definitions
import DLMF.Bessel.KIntegralRep
import DLMF.Confluent.RelationsBessel
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Theta.Basic.Series
import DLMF.Theta.Identities.Transformations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Carlson.Elliptic.Addition

/-!
# Laplace transforms of theta functions

DLMF §20.10.4–5. The modular transformations express the Laplace kernels as
pairs of Gaussian images. The Schläfli representation and the Tricomi identity
evaluate a single image. Dominated convergence includes the boundary of the
sector. The diamond condition on the spatial parameter gives a summable
majorant for the absolute integrals, and geometric summation gives the
hyperbolic-function quotients.
-/

public noncomputable section

open Complex MeasureTheory Set Filter DLMF.Bessel DLMF.Confluent DLMF.Elliptic
open scoped Real Topology ENNReal NNReal

namespace DLMF.Theta

/-- The Laplace transform kernel of one Gaussian image. -/
private def thetaGaussian (s w : ℂ) (t : ℝ) : ℂ :=
  cexp (-s * t - w ^ 2 / (4 * t)) * (t : ℂ) ^ (-(1 / 2 : ℂ))

/-- The Gaussian image kernel is continuous for positive time. -/
private lemma continuousOn_thetaGaussian (s w : ℂ) :
    ContinuousOn (thetaGaussian s w) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have hc : ContinuousAt (fun u : ℝ => (u : ℂ)) t := continuous_ofReal.continuousAt
  have h4 : 4 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht0.ne')
  have hp := hc.cpow (g := fun _ => -(1 / 2 : ℂ)) continuousAt_const
    (ofReal_mem_slitPlane.mpr ht0)
  have h := (((continuousAt_const (y := -s)).mul hc).sub
    ((continuousAt_const (y := w ^ 2)).div (continuousAt_const.mul hc) h4)).cexp.mul hp
  exact h.continuousWithinAt

/-- Exact absolute value in the Gaussian kernel. -/
private lemma norm_thetaGaussian {s w : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖thetaGaussian s w t‖ = Real.exp (-s.re * t - (w ^ 2).re / (4 * t)) * t ^ (-1 / 2 : ℝ) := by
  rw [thetaGaussian, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht]
  have h : (w ^ 2 / (4 * (t : ℂ))).re = (w ^ 2).re / (4 * t) := by
    rw [show (4 : ℂ) * t = ((4 * t : ℝ) : ℂ) by push_cast; ring]
    exact div_ofReal_re _ _
  rw [sub_re, mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re, neg_re, h]
  have hr : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
  rw [hr]
  norm_num

/-- A Laplace majorant independent of the Gaussian displacement. -/
private lemma norm_thetaGaussian_le {s w : ℂ} {t δ : ℝ} (ht : 0 < t)
    (hs : δ ≤ s.re) (hw : 0 ≤ (w ^ 2).re) :
    ‖thetaGaussian s w t‖ ≤ t ^ (-1 / 2 : ℝ) * Real.exp (-δ * t) := by
  rw [norm_thetaGaussian ht, mul_comm (t ^ (-1 / 2 : ℝ))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht.le _)
  have := div_nonneg hw (by positivity : 0 ≤ 4 * t)
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le]

/-- Every image with nonnegative real square is integrable against the Laplace kernel. -/
private lemma integrable_thetaGaussian {s w : ℂ} (hs : 0 < s.re) (hw : 0 ≤ (w ^ 2).re) :
    IntegrableOn (thetaGaussian s w) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -1 / 2)
    (by norm_num) one_pos hs
  have h' : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * Real.exp (-s.re * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using h
  exact h'.mono' ((continuousOn_thetaGaussian s w).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_thetaGaussian_le ht le_rfl hw)

/-- Principal square roots on the positive real axis agree with the real square root. -/
private lemma cpow_half_of_pos {s : ℝ} (hs : 0 < s) :
    (s : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow]
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  rw [h, ← ofReal_cpow hs.le]

/-- The Gaussian image integral at unit Laplace parameter, from the minus-half-order
Schläfli representation and the Tricomi identity. -/
private lemma integral_thetaGaussian_one_open {w : ℂ} (hw : |w.im| < w.re) :
    ∫ t : ℝ in Ioi 0, thetaGaussian 1 w t = (Real.sqrt π : ℂ) * cexp (-w) := by
  have hwre := (abs_nonneg w.im).trans_lt hw
  have hw0 : w ≠ 0 := slitPlane_ne_zero (Or.inl hwre)
  have hK := besselK_eq_integral_schlafli (-(1 / 2 : ℂ)) hw
  have hU := kummerU_besselK (-(1 / 2 : ℂ)) w (Or.inl hwre)
  rw [show -(1 / 2 : ℂ) + 1 / 2 = 0 by ring, show 2 * (-(1 / 2 : ℂ)) + 1 = 0 by ring,
    kummerU_zero, neg_neg] at hU
  have hJ : (∫ t : ℝ in Ioi 0,
      exp (-(t : ℂ) - w ^ 2 / (4 * t)) * (t : ℂ) ^ (-(-(1 / 2 : ℂ)) - 1)) =
      ∫ t : ℝ in Ioi 0, thetaGaussian 1 w t := by
    simp only [thetaGaussian, neg_mul, one_mul, neg_neg,
      show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring]
  rw [hJ, cpow_neg] at hK
  rw [hK] at hU
  have h4 : (4 : ℂ).arg = 0 := by simp
  have hsc : (2 * w) ^ (1 / 2 : ℂ) = (w / 2) ^ (1 / 2 : ℂ) * 2 := by
    rw [show 2 * w = (w / 2) * 4 by ring,
      mul_cpow (by rw [h4, add_zero]; exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩),
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, cpow_half_of_pos (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsc] at hU
  have h0 : (w / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hw0 two_ne_zero))
  have hsπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : cexp w * cexp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hU' :
      cexp w * (∫ t : ℝ in Ioi 0, thetaGaussian 1 w t) = (Real.sqrt π : ℂ) := by
    field_simp [h0, hsπ] at hU
    exact hU.symm
  calc
    _ = cexp (-w) * (cexp w * (∫ t : ℝ in Ioi 0, thetaGaussian 1 w t)) := by
      rw [← mul_assoc, mul_comm (cexp (-w)) (cexp w), hexp, one_mul]
    _ = _ := by rw [hU', mul_comm]

/-- A positive real Laplace parameter is absorbed by scaling time. -/
private lemma integral_thetaGaussian_ofReal_open {s : ℝ} (hs : 0 < s) {w : ℂ}
    (hw : |w.im| < w.re) :
    ∫ t : ℝ in Ioi 0, thetaGaussian (s : ℂ) w t =
      (Real.sqrt π : ℂ) / (s : ℂ) ^ (1 / 2 : ℂ) * cexp (-w * (s : ℂ) ^ (1 / 2 : ℂ)) := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  have hc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hsc : (r : ℂ) ^ 2 = s := by exact_mod_cast hr2
  have hw' : |(w * (r : ℂ)).im| < (w * (r : ℂ)).re := by
    simp only [mul_im, mul_re, ofReal_im, ofReal_re, mul_zero, zero_add, sub_zero, abs_mul,
      abs_of_pos hr]
    exact mul_lt_mul_of_pos_right hw hr
  have hpt : EqOn (thetaGaussian (s : ℂ) w)
      (fun t => (r : ℂ) * thetaGaussian 1 (w * (r : ℂ)) (s * t)) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpow : ((s * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
        (r : ℂ)⁻¹ * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hs.le ht0.le, cpow_neg (s : ℂ),
        cpow_half_of_pos hs]
    have he : -((s * t : ℝ) : ℂ) - (w * (r : ℂ)) ^ 2 / (4 * ((s * t : ℝ) : ℂ)) =
        -(s : ℂ) * (t : ℂ) - w ^ 2 / (4 * t) := by
      rw [ofReal_mul, mul_pow, hsc]
      field_simp [ofReal_ne_zero.mpr hs.ne']
    simp only [thetaGaussian, hpow, neg_mul, one_mul, he]
    field_simp [hc]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi (thetaGaussian 1 (w * (r : ℂ))) 0 hs
  rw [mul_zero] at hsub
  rw [hsub, integral_thetaGaussian_one_open hw', cpow_half_of_pos hs, real_smul,
    ofReal_inv, ← neg_mul]
  change _ = (Real.sqrt π : ℂ) / (r : ℂ) * _
  rw [← hsc]
  field_simp [hc]
  rw [mul_comm (r : ℂ) w]

/-- The nonnegative real square condition for a Gaussian displacement in the closed sector. -/
private lemma thetaGaussian_re_sq_nonneg {w : ℂ} (hw : |w.im| ≤ w.re) : 0 ≤ (w ^ 2).re := by
  rw [sq, mul_re]
  have hwre := (abs_nonneg w.im).trans hw
  nlinarith [mul_self_le_mul_self (abs_nonneg w.im) hw, abs_mul_abs_self w.im]

/-- Holomorphy in the Laplace parameter continues the Gaussian image formula to the right
half-plane. -/
private lemma integral_thetaGaussian_open {s w : ℂ} (hs : 0 < s.re) (hw : |w.im| < w.re) :
    ∫ t : ℝ in Ioi 0, thetaGaussian s w t =
      (Real.sqrt π : ℂ) / s ^ (1 / 2 : ℂ) * cexp (-w * s ^ (1 / 2 : ℂ)) := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hG : DifferentiableOn ℂ (fun z => ∫ t : ℝ in Ioi 0, thetaGaussian z w t) U := by
    refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0
      (fun z _ => (continuousOn_thetaGaussian z w).aestronglyMeasurable measurableSet_Ioi)
      ?_ ?_
    · exact ae_of_all _ fun t => by unfold thetaGaussian; fun_prop
    · intro z hz
      have hzr : 0 < z.re := hz
      let δ := z.re / 2
      have hδ : 0 < δ := half_pos hzr
      refine ⟨{v | δ < v.re}, (isOpen_lt continuous_const continuous_re).mem_nhds
        (by change δ < z.re; dsimp [δ]; linarith), fun t : ℝ => t ^ (-1 / 2 : ℝ) *
          Real.exp (-δ * t), ?_, ?_⟩
      · simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
          (p := 1) (s := -1 / 2) (by norm_num) one_pos hδ
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
        exact norm_thetaGaussian_le ht (le_of_lt (show δ < v.re from hv))
          (thetaGaussian_re_sq_nonneg hw.le)
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => (Real.sqrt π : ℂ) / z ^ (1 / 2 : ℂ) *
      cexp (-w * z ^ (1 / 2 : ℂ))) U := by
    intro z hz
    have hzs : z ∈ slitPlane := Or.inl (show 0 < z.re from hz)
    have hq : AnalyticAt ℂ (fun v : ℂ => v ^ (1 / 2 : ℂ)) z :=
      analyticAt_id.cpow analyticAt_const hzs
    have hq0 : z ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hzs))
    exact (analyticAt_const.div hq hq0).mul ((analyticAt_const.mul hq).cexp)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (∫ t : ℝ in Ioi 0, thetaGaussian z w t) =
      (Real.sqrt π : ℂ) / z ^ (1 / 2 : ℂ) * cexp (-w * z ^ (1 / 2 : ℂ)) := by
    have hreal : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      simpa using Complex.tendsto_ofReal_nhdsNE 1
    apply hreal.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with r hr
    exact integral_thetaGaussian_ofReal_open hr hw
  exact ((hG.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq hR
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq) hs

/-- The Gaussian image formula includes the boundary of the sector by dominated convergence. -/
private lemma integral_thetaGaussian {s w : ℂ} (hs : 0 < s.re) (hw : |w.im| ≤ w.re) :
    ∫ t : ℝ in Ioi 0, thetaGaussian s w t =
      (Real.sqrt π : ℂ) / s ^ (1 / 2 : ℂ) * cexp (-w * s ^ (1 / 2 : ℂ)) := by
  have hlim : Tendsto (fun u : ℝ => ∫ t : ℝ in Ioi 0, thetaGaussian s (w + u) t)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, thetaGaussian s w t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => t ^ (-1 / 2 : ℝ) * Real.exp (-s.re * t))
      (.of_forall fun u => (continuousOn_thetaGaussian s (w + u)).aestronglyMeasurable
        measurableSet_Ioi) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      have hwu : |(w + (u : ℂ)).im| ≤ (w + (u : ℂ)).re := by
        simpa only [add_im, ofReal_im, add_zero, add_re, ofReal_re] using
          hw.trans (le_add_of_nonneg_right hu0.le)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_thetaGaussian_le ht le_rfl (thetaGaussian_re_sq_nonneg hwu)
    · simpa only [IntegrableOn, Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := -1 / 2) (by norm_num) one_pos hs
    · exact ae_of_all _ fun t => by
        have hc : ContinuousAt (fun u : ℝ => thetaGaussian s (w + u) t) 0 := by
          unfold thetaGaussian
          fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun u : ℝ => ∫ t : ℝ in Ioi 0, thetaGaussian s (w + u) t) =ᶠ[𝓝[>] 0]
      fun u : ℝ => (Real.sqrt π : ℂ) / s ^ (1 / 2 : ℂ) *
        cexp (-(w + u) * s ^ (1 / 2 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply integral_thetaGaussian_open hs
    have hu0 : 0 < u := hu
    simpa only [add_im, ofReal_im, add_zero, add_re, ofReal_re] using
      hw.trans_lt (lt_add_of_pos_right _ hu0)
  have hc : ContinuousAt (fun u : ℝ => (Real.sqrt π : ℂ) / s ^ (1 / 2 : ℂ) *
      cexp (-(w + u) * s ^ (1 / 2 : ℂ))) 0 := by fun_prop
  have hr := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact tendsto_nhds_unique hlim (by simpa using hr.congr' he.symm)

/-- The time-dependent period parameter in the theta transforms. -/
private def thetaTime (ℓ t : ℝ) : ℂ := I * π * t / (ℓ : ℂ) ^ 2

/-- The spatial argument used by the theta transforms. -/
private def thetaSpace (ℓ : ℝ) (β : ℂ) : ℂ := β * π / (2 * ℓ)

/-- The positive odd displacement of the paired Gaussian images. -/
private def thetaImagePosition (ℓ : ℝ) (n : ℕ) : ℝ := (2 * n + 1) * ℓ

/-- A pair of Gaussian images, with alternating difference for theta 1 and sum for theta 4. -/
private def thetaGaussianPair (c s β : ℂ) (ℓ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  c ^ n * (thetaGaussian s ((thetaImagePosition ℓ n : ℂ) - β) t +
    c * thetaGaussian s ((thetaImagePosition ℓ n : ℂ) + β) t)

/-- The lattice parameter of a positive time lies in the upper half-plane. -/
private lemma im_thetaTime_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    0 < (thetaTime ℓ t).im := by
  have he : thetaTime ℓ t = I * ((π * t / ℓ ^ 2 : ℝ) : ℂ) := by
    simp only [thetaTime, ofReal_div, ofReal_mul, ofReal_pow]
    ring
  rw [he, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
  positivity

/-- Inverting the time parameter interchanges its two positive scales. -/
private lemma neg_inv_thetaTime {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    -1 / thetaTime ℓ t = I * (ℓ : ℂ) ^ 2 / (π * t) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hℓ.ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaTime]
  field_simp [I_ne_zero, hℓ0, ht0, hπ]
  ring_nf
  exact I_sq.symm

/-- The modular square-root multiplier cancels the real square root of the time. -/
private lemma thetaTime_factor {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    (-I * thetaTime ℓ t) ^ (1 / 2 : ℂ) * ((ℓ : ℂ) / Real.sqrt π) *
      (t : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
  have hθ : -I * thetaTime ℓ t = ((π * t / ℓ ^ 2 : ℝ) : ℂ) := by
    simp only [thetaTime, ofReal_div, ofReal_mul, ofReal_pow]
    linear_combination -(π : ℂ) * t / (ℓ : ℂ) ^ 2 * I_sq
  rw [hθ, cpow_half_of_pos (by positivity), cpow_neg, cpow_half_of_pos ht,
    Real.sqrt_div (by positivity : 0 ≤ π * t), Real.sqrt_mul Real.pi_nonneg,
    Real.sqrt_sq hℓ.le, ofReal_div, ofReal_mul]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht' : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hℓ.ne'
  field_simp [hπ, ht', hℓ']

/-- Completing the square in the two exponents after the modular transformation. -/
private lemma thetaImage_exponents {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) (n : ℕ) :
    let τ' := -1 / thetaTime ℓ t
    let z := thetaSpace ℓ β
    let M : ℂ := thetaImagePosition ℓ n
    let L := I * τ' * z ^ 2 / π + π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2
    let P := ((2 * n + 1 : ℂ) * (z * τ')) * I
    L + P = -(M + β) ^ 2 / (4 * t) ∧ L - P = -(M - β) ^ 2 / (4 * t) := by
  dsimp only [thetaSpace, thetaImagePosition]
  rw [neg_inv_thetaTime hℓ ht]
  push_cast
  have hℓ0 : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hℓ.ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor <;> field_simp [hℓ0, ht0, hπ] <;> ring_nf <;> rw [I_sq] <;> ring

/-- The inverse period of a positive time also lies in the upper half-plane. -/
private lemma im_neg_inv_thetaTime_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    0 < (-1 / thetaTime ℓ t).im := by
  rw [neg_inv_thetaTime hℓ ht]
  have he : I * (ℓ : ℂ) ^ 2 / (π * t) = I * ((ℓ ^ 2 / (π * t) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
  positivity

/-- The modular square-root multiplier is nonzero at positive time. -/
private lemma thetaTime_factor_ne_zero {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    (-I * thetaTime ℓ t) ^ (1 / 2 : ℂ) ≠ 0 := by
  have h := thetaTime_factor hℓ ht
  intro hz
  rw [hz, zero_mul, zero_mul] at h
  exact zero_ne_one h

/-- The nonzero modular multiplier has its reciprocal in the real-time normalization. -/
private lemma thetaTime_factor_inv {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    ((-I * thetaTime ℓ t) ^ (1 / 2 : ℂ))⁻¹ =
      ((ℓ : ℂ) / Real.sqrt π) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have h := thetaTime_factor hℓ ht
  have h0 := thetaTime_factor_ne_zero hℓ ht
  rw [← one_div]
  apply (div_eq_iff h0).2
  rw [mul_comm _ ((-I * thetaTime ℓ t) ^ (1 / 2 : ℂ)), ← mul_assoc]
  exact h.symm

/-- The two modular exponentials are the Gaussian images for the two displacements. -/
private lemma thetaImage_exp {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (β : ℂ) (n : ℕ) :
    let τ' := -1 / thetaTime ℓ t
    let z := thetaSpace ℓ β
    let M : ℂ := thetaImagePosition ℓ n
    let L := I * τ' * z ^ 2 / π
    let B := π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2
    let P := ((2 * n + 1 : ℂ) * (z * τ')) * I
    cexp L * cexp B * cexp P = cexp (-(M + β) ^ 2 / (4 * t)) ∧
      cexp L * cexp B * cexp (-P) = cexp (-(M - β) ^ 2 / (4 * t)) := by
  obtain ⟨hp, hm⟩ := thetaImage_exponents hℓ ht β n
  dsimp only at hp hm ⊢
  constructor
  · rw [← exp_add, ← exp_add, hp]
  · rw [← exp_add, ← exp_add, ← sub_eq_add_neg, hm]

/-- At each positive time the fourth theta function is the sum of its paired Gaussian images. -/
private lemma thetaGaussianPair_hasSum_four {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (s β : ℂ) :
    HasSum (fun n => ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair 1 s β ℓ n t)
      (cexp (-s * t) * jacobiThetaFourTau (thetaSpace ℓ β) (thetaTime ℓ t)) := by
  let τ := thetaTime ℓ t
  let τ' := -1 / τ
  let z := thetaSpace ℓ β
  let root := (-I * τ) ^ (1 / 2 : ℂ)
  have hτ : 0 < τ.im := im_thetaTime_pos hℓ ht
  have hτ' : 0 < τ'.im := im_neg_inv_thetaTime_pos hℓ ht
  have hroot := thetaTime_factor_inv hℓ ht
  have hroot0 : root ≠ 0 := thetaTime_factor_ne_zero hℓ ht
  have h := (jacobiThetaTwoTau_hasSum_cos (z * τ') hτ').mul_left
    (cexp (-s * t) * cexp (I * τ' * z ^ 2 / π) / root)
  have hmod := jacobiThetaFourTau_neg_inv hτ z
  have hval : (cexp (-s * t) * cexp (I * τ' * z ^ 2 / π) / root) *
      jacobiThetaTwoTau (z * τ') τ' = cexp (-s * t) * jacobiThetaFourTau z τ := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hroot0).2
    change root * jacobiThetaFourTau z τ =
      cexp (I * τ' * z ^ 2 / π) * jacobiThetaTwoTau (z * τ') τ' at hmod
    rw [mul_assoc (cexp (-s * t)), ← hmod]
    ring
  rw [hval] at h
  refine h.congr_fun fun n => ?_
  symm
  have hE := thetaImage_exp hℓ ht β n
  dsimp only at hE
  obtain ⟨hp, hm⟩ := hE
  change cexp (I * τ' * z ^ 2 / π) * cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2) *
      cexp (((2 * n + 1 : ℂ) * (z * τ')) * I) = _ at hp
  change cexp (I * τ' * z ^ 2 / π) * cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2) *
      cexp (-(((2 * n + 1 : ℂ) * (z * τ')) * I)) = _ at hm
  let L := cexp (I * τ' * z ^ 2 / π)
  let B := cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2)
  let P := ((2 * n + 1 : ℂ) * (z * τ'))
  change cexp (-s * t) * L / root * (2 * B * cos P) = _
  calc
    _ = root⁻¹ * cexp (-s * t) * (L * B * cexp (P * I) + L * B * cexp (-(P * I))) := by
      rw [cos]
      ring_nf
    _ = _ := by
      change root⁻¹ * cexp (-s * t) *
        (cexp (I * τ' * z ^ 2 / π) * cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2) *
          cexp (((2 * n + 1 : ℂ) * (z * τ')) * I) +
        cexp (I * τ' * z ^ 2 / π) * cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2) *
          cexp (-(((2 * n + 1 : ℂ) * (z * τ')) * I))) = _
      rw [hp, hm]
      change root⁻¹ = _ at hroot
      rw [hroot]
      simp only [thetaGaussianPair, thetaGaussian, one_pow, one_mul, sub_eq_add_neg, exp_add]
      ring_nf

/-- At each positive time the first theta function gives the alternating difference of the
paired Gaussian images. -/
private lemma thetaGaussianPair_hasSum_one {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (s β : ℂ) :
    HasSum (fun n => ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair (-1) s β ℓ n t)
      (cexp (-s * t) * jacobiThetaOneTau (thetaSpace ℓ β) (thetaTime ℓ t)) := by
  let τ := thetaTime ℓ t
  let τ' := -1 / τ
  let z := thetaSpace ℓ β
  let root := (-I * τ) ^ (1 / 2 : ℂ)
  have hτ : 0 < τ.im := im_thetaTime_pos hℓ ht
  have hτ' : 0 < τ'.im := im_neg_inv_thetaTime_pos hℓ ht
  have hroot := thetaTime_factor_inv hℓ ht
  have hroot0 : root ≠ 0 := thetaTime_factor_ne_zero hℓ ht
  have h := (jacobiThetaOneTau_hasSum_sin (z * τ') hτ').mul_left
    (cexp (-s * t) * (-I * cexp (I * τ' * z ^ 2 / π)) / root)
  have hmod := jacobiThetaOneTau_neg_inv hτ z
  have hval : (cexp (-s * t) * (-I * cexp (I * τ' * z ^ 2 / π)) / root) *
      jacobiThetaOneTau (z * τ') τ' = cexp (-s * t) * jacobiThetaOneTau z τ := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hroot0).2
    change root * jacobiThetaOneTau z τ =
      -I * cexp (I * τ' * z ^ 2 / π) * jacobiThetaOneTau (z * τ') τ' at hmod
    rw [mul_assoc (cexp (-s * t)), ← hmod]
    ring
  rw [hval] at h
  refine h.congr_fun fun n => ?_
  symm
  have hE := thetaImage_exp hℓ ht β n
  dsimp only at hE
  obtain ⟨hp, hm⟩ := hE
  let L := cexp (I * τ' * z ^ 2 / π)
  let B := cexp (π * I * τ' * ((n : ℂ) + 1 / 2) ^ 2)
  let P := ((2 * n + 1 : ℂ) * (z * τ'))
  have hsin : -I * (2 * sin P) = cexp (-(P * I)) - cexp (P * I) := by
    rw [sin, neg_mul]
    ring_nf
    rw [I_sq]
    ring
  change cexp (-s * t) * (-I * L) / root * (2 * (-1 : ℂ) ^ n * B * sin P) = _
  calc
    _ = root⁻¹ * cexp (-s * t) * (-1 : ℂ) ^ n *
        (L * B * cexp (-(P * I)) - L * B * cexp (P * I)) := by
      rw [← mul_sub, ← hsin]
      ring
    _ = _ := by
      dsimp only [L, B, P]
      rw [hp, hm]
      change root⁻¹ = _ at hroot
      rw [hroot]
      simp only [thetaGaussianPair, thetaGaussian, sub_eq_add_neg, exp_add]
      ring_nf

/-- For either sign of the spatial argument the real part of an image displacement exceeds its
imaginary magnitude by at least the distance to the first image. -/
private lemma thetaImage_margin {ℓ : ℝ} {β : ℂ} (hβ : |β.re| + |β.im| ≤ ℓ) (n : ℕ) :
    |((thetaImagePosition ℓ n : ℂ) - β).im| + 2 * n * ℓ ≤
      ((thetaImagePosition ℓ n : ℂ) - β).re := by
  simp only [thetaImagePosition, sub_im, ofReal_im, zero_sub, abs_neg, sub_re, ofReal_re]
  nlinarith [le_abs_self β.re]

/-- A nonnegative margin bounds the real square of each image displacement. -/
private lemma thetaImage_re_sq_ge {w : ℂ} {b : ℝ} (hb : 0 ≤ b) (hw : |w.im| + b ≤ w.re) :
    b ^ 2 ≤ (w ^ 2).re := by
  rw [pow_two w, mul_re]
  nlinarith [mul_self_le_mul_self (add_nonneg (abs_nonneg w.im) hb) hw, abs_mul_abs_self w.im,
    mul_nonneg (abs_nonneg w.im) hb]

/-- The absolute image kernel is bounded by the kernel for a smaller real displacement. -/
private lemma norm_thetaGaussian_le_of_re_sq_ge {s w : ℂ} {b t : ℝ} (ht : 0 < t)
    (hw : b ^ 2 ≤ (w ^ 2).re) :
    ‖thetaGaussian s w t‖ ≤ ‖thetaGaussian (s.re : ℂ) (b : ℂ) t‖ := by
  rw [norm_thetaGaussian ht, norm_thetaGaussian ht, ofReal_re, ← ofReal_pow, ofReal_re]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht.le _)
  have := div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 4 * t)
  linarith

/-- At real Laplace parameter and displacement the kernel is nonnegative, so the Gaussian formula
also evaluates the integral of its norm. -/
private lemma integral_norm_thetaGaussian_ofReal {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∫ t : ℝ in Ioi 0, ‖thetaGaussian (s : ℂ) (b : ℂ) t‖ =
      Real.sqrt π / Real.sqrt s * Real.exp (-b * Real.sqrt s) := by
  have hw : |(b : ℂ).im| ≤ (b : ℂ).re := by simpa using hb
  have hI := integral_thetaGaussian (s := (s : ℂ)) (w := (b : ℂ))
    (by simpa using hs) hw
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (‖thetaGaussian (s : ℂ) (b : ℂ) t‖ : ℂ) = thetaGaussian (s : ℂ) (b : ℂ) t := by
    have ht0 : 0 < t := ht
    rw [norm_thetaGaussian ht0, ofReal_re, ← ofReal_pow, ofReal_re, thetaGaussian,
      ofReal_mul, ofReal_exp, ofReal_cpow ht0.le]
    push_cast
    ring_nf
  apply ofReal_injective
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi he, hI,
    cpow_half_of_pos hs]
  simp [ofReal_mul, ofReal_div, ofReal_exp]

/-- The paired image kernels have summable absolute integrals. -/
private lemma thetaGaussianPair_integrable_summable {s β c : ℂ} {ℓ : ℝ}
    (hs : 0 < s.re) (hℓ : 0 < ℓ) (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ = 1) :
    (∀ n, IntegrableOn (thetaGaussianPair c s β ℓ n) (Ioi 0)) ∧
      Summable (fun n => ∫ t : ℝ in Ioi 0, ‖thetaGaussianPair c s β ℓ n t‖) := by
  let d (n : ℕ) : ℝ := 2 * n * ℓ
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have hm (n : ℕ) := thetaImage_margin (β := β) hβ n
  have hp (n : ℕ) : |((thetaImagePosition ℓ n : ℂ) + β).im| + d n ≤
      ((thetaImagePosition ℓ n : ℂ) + β).re := by
    have hb' : |(-β).re| + |(-β).im| ≤ ℓ := by simpa only [neg_re, neg_im, abs_neg] using hβ
    simpa only [sub_neg_eq_add, d] using thetaImage_margin hb' n
  have hqm n := thetaImage_re_sq_ge (hd n) (hm n)
  have hqp n := thetaImage_re_sq_ge (hd n) (hp n)
  have hInt n : IntegrableOn (thetaGaussianPair c s β ℓ n) (Ioi 0) := by
    exact ((integrable_thetaGaussian hs ((sq_nonneg _).trans (hqm n))).add
      ((integrable_thetaGaussian hs ((sq_nonneg _).trans (hqp n))).const_mul c)).const_mul _
  refine ⟨hInt, ?_⟩
  let r := Real.exp (-2 * ℓ * Real.sqrt s.re)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hh := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hℓ) (Real.sqrt_pos.mpr hs)
    linarith)
  have hgeo : Summable (fun n => 2 * (Real.sqrt π / Real.sqrt s.re) * r ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left _
  refine hgeo.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
  have hD : IntegrableOn (thetaGaussian (s.re : ℂ) (d n : ℂ)) (Ioi 0) := by
    exact integrable_thetaGaussian (by simpa using hs) (by rw [← ofReal_pow, ofReal_re]; positivity)
  have hbound (t : ℝ) (ht : 0 < t) :
      ‖thetaGaussianPair c s β ℓ n t‖ ≤
        2 * ‖thetaGaussian (s.re : ℂ) (d n : ℂ) t‖ := by
    simp only [thetaGaussianPair, norm_mul, norm_pow, hc, one_pow, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hc, one_mul]
    linarith [norm_thetaGaussian_le_of_re_sq_ge (s := s) ht (hqm n),
      norm_thetaGaussian_le_of_re_sq_ge (s := s) ht (hqp n)]
  have he := integral_mono_ae (hInt n).norm (hD.norm.const_mul (2 : ℝ))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hbound t ht)
  rw [integral_const_mul, integral_norm_thetaGaussian_ofReal hs (hd n)] at he
  refine he.trans_eq ?_
  rw [show r ^ n = Real.exp ((n : ℝ) * (-2 * ℓ * Real.sqrt s.re)) by
    exact (Real.exp_nat_mul _ n).symm]
  have harg : -(d n) * Real.sqrt s.re = (n : ℝ) * (-2 * ℓ * Real.sqrt s.re) := by
    dsimp only [d]
    ring
  rw [harg]
  ring

/-- Absolute integrability justifies integrating the paired theta images term by term. -/
private lemma thetaGaussianPair_integrate {ℓ : ℝ} {s β c : ℂ} {f : ℝ → ℂ}
    (hs : 0 < s.re) (hℓ : 0 < ℓ) (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ = 1)
    (hf : ∀ t > 0, HasSum (fun n => ((ℓ : ℂ) / Real.sqrt π) *
      thetaGaussianPair c s β ℓ n t) (f t)) :
    IntegrableOn f (Ioi 0) ∧ HasSum
      (fun n => ∫ t : ℝ in Ioi 0, ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair c s β ℓ n t)
      (∫ t : ℝ in Ioi 0, f t) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) (t : ℝ) := ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair c s β ℓ n t
  obtain ⟨hI, hS⟩ := thetaGaussianPair_integrable_summable hs hℓ hβ hc
  have hFI n : Integrable (F n) μ := (hI n).const_mul _
  have hFN : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) := by
    simpa only [F, norm_mul, integral_const_mul] using hS.mul_left ‖(ℓ : ℂ) / Real.sqrt π‖
  have hF : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hf t ht
  have hE : (fun t => ∑' n, F n t) =ᵐ[μ] f := hF.mono fun _ h => h.tsum_eq
  have hfirst : AEStronglyMeasurable f μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => ∑ i ∈ Finset.range n, F i t)
    · exact fun _ => Finset.aestronglyMeasurable_fun_sum (Finset.range _) fun _ _ => (hFI _).1
    · exact hF.mono fun _ h => h.tendsto_sum_nat
  have hL (n : ℕ) : ∫⁻ t, ‖F n t‖ₑ ∂μ = ‖∫ t, ‖F n t‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hFI n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [coe_nnNorm]
  have htot : ∑' n, ∫⁻ t, ‖F n t‖ₑ ∂μ < ∞ := by
    rw [funext hL, lt_top_iff_ne_top]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hFN.abs)
  refine ⟨⟨hfirst, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def]
    calc
      _ ≤ ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂μ := by
        apply lintegral_mono_ae
        exact hF.mono fun t ht => by rw [← ht.tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
      _ < ∞ := by rw [lintegral_tsum fun n => (hFI n).1.eNorm]; exact htot
  · have h := hasSum_integral_of_summable_integral_norm hFI hFN
    rw [integral_congr_ae hE] at h
    exact h

/-- Integrating one image pair yields terms of one geometric series. -/
private lemma integral_thetaGaussianPair {ℓ : ℝ} {s β c : ℂ}
    (hs : 0 < s.re) (hℓ : 0 < ℓ) (hβ : |β.re| + |β.im| ≤ ℓ) (n : ℕ) :
    let ρ := s ^ (1 / 2 : ℂ)
    let q := cexp (-2 * (ℓ : ℂ) * ρ)
    ∫ t : ℝ in Ioi 0, ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair c s β ℓ n t =
      ((ℓ : ℂ) / ρ * cexp (-(ℓ : ℂ) * ρ) * (cexp (β * ρ) + c * cexp (-β * ρ))) * (c * q) ^ n := by
  intro ρ q
  have hm := thetaImage_margin (β := β) hβ n
  have hd : 0 ≤ 2 * (n : ℝ) * ℓ := by positivity
  have hp : |((thetaImagePosition ℓ n : ℂ) + β).im| + 2 * n * ℓ ≤
      ((thetaImagePosition ℓ n : ℂ) + β).re := by
    have hb' : |(-β).re| + |(-β).im| ≤ ℓ := by simpa only [neg_re, neg_im, abs_neg] using hβ
    simpa only [sub_neg_eq_add] using thetaImage_margin hb' n
  have hWm : |((thetaImagePosition ℓ n : ℂ) - β).im| ≤
      ((thetaImagePosition ℓ n : ℂ) - β).re := (le_add_of_nonneg_right hd).trans hm
  have hWp : |((thetaImagePosition ℓ n : ℂ) + β).im| ≤
      ((thetaImagePosition ℓ n : ℂ) + β).re := (le_add_of_nonneg_right hd).trans hp
  have hIm := integrable_thetaGaussian hs (thetaGaussian_re_sq_nonneg hWm)
  have hIp := integrable_thetaGaussian hs (thetaGaussian_re_sq_nonneg hWp)
  have hem : cexp (-((thetaImagePosition ℓ n : ℂ) - β) * ρ) =
      cexp (-(ℓ : ℂ) * ρ) * cexp (β * ρ) * q ^ n := by
    dsimp only [q, thetaImagePosition]
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have hep : cexp (-((thetaImagePosition ℓ n : ℂ) + β) * ρ) =
      cexp (-(ℓ : ℂ) * ρ) * cexp (-β * ρ) * q ^ n := by
    dsimp only [q, thetaImagePosition]
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have hsπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [thetaGaussianPair, integral_const_mul]
  rw [integral_add hIm (hIp.const_mul c), integral_const_mul,
    integral_thetaGaussian hs hWm, integral_thetaGaussian hs hWp]
  change ((ℓ : ℂ) / Real.sqrt π) * (c ^ n *
    ((Real.sqrt π : ℂ) / ρ * cexp (-((thetaImagePosition ℓ n : ℂ) - β) * ρ) +
      c * ((Real.sqrt π : ℂ) / ρ * cexp (-((thetaImagePosition ℓ n : ℂ) + β) * ρ)))) = _
  rw [hem, hep, mul_pow]
  field_simp [hsπ]

/-- The absolutely integrable theta image sum evaluates by its geometric ratio. -/
private lemma thetaGaussianPair_integral_eq {ℓ : ℝ} {s β c : ℂ} {f : ℝ → ℂ}
    (hs : 0 < s.re) (hℓ : 0 < ℓ) (hβ : |β.re| + |β.im| ≤ ℓ) (hc : ‖c‖ = 1)
    (hf : ∀ t > 0, HasSum (fun n => ((ℓ : ℂ) / Real.sqrt π) *
      thetaGaussianPair c s β ℓ n t) (f t)) :
    let ρ := s ^ (1 / 2 : ℂ)
    let u := (ℓ : ℂ) * ρ
    let v := β * ρ
    let q := cexp (-2 * u)
    IntegrableOn f (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, f t) =
        ((ℓ : ℂ) / ρ * cexp (-u) * (cexp v + c * cexp (-v))) / (1 - c * q) := by
  intro ρ u v q
  obtain ⟨hI, hS⟩ := thetaGaussianPair_integrate hs hℓ hβ hc hf
  have hρ : 0 < ρ.re := Carlson.re_cpow_half_pos (Or.inl hs)
  have hq : ‖c * q‖ < 1 := by
    rw [norm_mul, hc, one_mul]
    dsimp only [q]
    rw [norm_exp, Real.exp_lt_one_iff]
    have he : (-2 * u).re = -2 * ℓ * ρ.re := by simp [u, mul_re, mul_assoc]
    rw [he]
    nlinarith [mul_pos hℓ hρ]
  let A := (ℓ : ℂ) / ρ * cexp (-u) * (cexp v + c * cexp (-v))
  have hgeom := (hasSum_geometric_of_norm_lt_one hq).mul_left A
  have hGeom' : HasSum
      (fun n => ∫ t : ℝ in Ioi 0, ((ℓ : ℂ) / Real.sqrt π) * thetaGaussianPair c s β ℓ n t)
      (A * (1 - c * q)⁻¹) := hgeom.congr_fun fun n => by
    have h := integral_thetaGaussianPair (c := c) hs hℓ hβ n
    dsimp only at h
    rw [h]
    dsimp only [A, q, v, u, ρ]
    simp only [neg_mul, mul_assoc]
  refine ⟨hI, ?_⟩
  rw [div_eq_mul_inv]
  exact hS.unique hGeom'

/-- The real part of the principal square root is positive, giving a decaying image ratio. -/
private lemma thetaLaplace_root_pos {s : ℂ} {ℓ : ℝ} (hs : 0 < s.re) (hℓ : 0 < ℓ) :
    0 < ((ℓ : ℂ) * s ^ (1 / 2 : ℂ)).re := by
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_pos hℓ (Carlson.re_cpow_half_pos (Or.inl hs))

/-- The periodic image denominator factors into the hyperbolic sine. -/
private lemma thetaImage_denom_sub (u : ℂ) :
    1 - cexp (-2 * u) = (2 * sinh u) * cexp (-u) := by
  have hprod : cexp u * cexp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hsq : cexp (-u) * cexp (-u) = cexp (-2 * u) := by
    rw [← exp_add]
    congr 1
    ring
  rw [sinh]
  calc
    _ = cexp u * cexp (-u) - cexp (-u) * cexp (-u) := by rw [hprod, hsq]
    _ = _ := by ring

/-- The alternating image denominator factors into the hyperbolic cosine. -/
private lemma thetaImage_denom_add (u : ℂ) :
    1 + cexp (-2 * u) = (2 * cosh u) * cexp (-u) := by
  have hprod : cexp u * cexp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hsq : cexp (-u) * cexp (-u) = cexp (-2 * u) := by
    rw [← exp_add]
    congr 1
    ring
  rw [cosh]
  calc
    _ = cexp u * cexp (-u) + cexp (-u) * cexp (-u) := by rw [hprod, hsq]
    _ = _ := by ring

/-- In the right half-plane neither image denominator vanishes. -/
private lemma thetaImage_denoms_ne_zero {u : ℂ} (hu : 0 < u.re) :
    sinh u ≠ 0 ∧ cosh u ≠ 0 := by
  have hr : ‖cexp (-2 * u)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    simp only [mul_re, neg_re, re_ofNat, neg_im, im_ofNat, neg_zero, zero_mul, sub_zero]
    linarith
  constructor
  · intro h
    have e := thetaImage_denom_sub u
    rw [h, mul_zero, zero_mul, sub_eq_zero] at e
    rw [← e, norm_one] at hr
    exact (lt_irrefl _ hr)
  · intro h
    have e := thetaImage_denom_add u
    rw [h, mul_zero, zero_mul, add_eq_zero_iff_eq_neg] at e
    have h' : cexp (-2 * u) = -1 := by linear_combination e
    rw [h', norm_neg, norm_one] at hr
    exact (lt_irrefl _ hr)

/-- Evaluation of the fourth-theta Laplace integral from the sum of its images. -/
private lemma thetaLaplace_four {ℓ : ℝ} {s β : ℂ} (hs : 0 < s.re) (hℓ : 0 < ℓ)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    let f := fun t : ℝ => cexp (-s * t) * jacobiThetaFourTau (thetaSpace ℓ β) (thetaTime ℓ t)
    let ρ := s ^ (1 / 2 : ℂ)
    IntegrableOn f (Ioi 0) ∧ (∫ t : ℝ in Ioi 0, f t) =
      (ℓ : ℂ) / ρ * cosh (β * ρ) / sinh ((ℓ : ℂ) * ρ) := by
  intro f ρ
  have h := thetaGaussianPair_integral_eq (c := 1) hs hℓ hβ (by simp)
    (fun t ht => thetaGaussianPair_hasSum_four hℓ ht s β)
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [ρ]
  rw [one_mul, one_mul, thetaImage_denom_sub]
  have hcos (v : ℂ) : cexp v + cexp (-v) = 2 * cosh v := by rw [cosh]; ring
  rw [hcos]
  have hsin := (thetaImage_denoms_ne_zero (thetaLaplace_root_pos hs hℓ)).1
  field_simp [hsin, exp_ne_zero]

/-- Evaluation of the first-theta Laplace integral from its alternating images. -/
private lemma thetaLaplace_one {ℓ : ℝ} {s β : ℂ} (hs : 0 < s.re) (hℓ : 0 < ℓ)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    let f := fun t : ℝ => cexp (-s * t) * jacobiThetaOneTau (thetaSpace ℓ β) (thetaTime ℓ t)
    let ρ := s ^ (1 / 2 : ℂ)
    IntegrableOn f (Ioi 0) ∧ (∫ t : ℝ in Ioi 0, f t) =
      (ℓ : ℂ) / ρ * sinh (β * ρ) / cosh ((ℓ : ℂ) * ρ) := by
  intro f ρ
  have h := thetaGaussianPair_integral_eq (c := -1) hs hℓ hβ (by simp)
    (fun t ht => thetaGaussianPair_hasSum_one hℓ ht s β)
  refine ⟨h.1, h.2.trans ?_⟩
  dsimp only [ρ]
  rw [neg_one_mul, neg_one_mul, sub_neg_eq_add, thetaImage_denom_add, ← sub_eq_add_neg]
  have hsin (v : ℂ) : cexp v - cexp (-v) = 2 * sinh v := by rw [sinh]; ring
  rw [hsin]
  have hcos := (thetaImage_denoms_ne_zero (thetaLaplace_root_pos hs hℓ)).2
  field_simp [hcos, exp_ne_zero]

/-- Shifting the spatial argument by a half-period is the translation by one interval length. -/
private lemma thetaSpace_shift {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℂ) :
    ((ℓ : ℂ) + β) * π / (2 * ℓ) = thetaSpace ℓ β + π / 2 := by
  rw [thetaSpace]
  field_simp [show (ℓ : ℂ) ≠ 0 from ofReal_ne_zero.mpr hℓ.ne']
  ring

/-- DLMF 20.10.4: for `Re s > 0`, `ℓ > 0`, `|Re β| + |Im β| ≤ ℓ`,
`∫₀^∞ e^{-st} θ₁(βπ/(2ℓ)|iπt/ℓ²) dt = -∫₀^∞ e^{-st} θ₂((ℓ+β)π/(2ℓ)|iπt/ℓ²) dt
  = (ℓ/√s) sinh(β√s) sech(ℓ√s)`. -/
@[dlmf 20.10.E4]
theorem laplace_jacobiThetaOneTau {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re) (hℓ : 0 < ℓ)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn (fun t : ℝ => cexp (-s * t) *
        jacobiThetaOneTau (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2))
        (Set.Ioi 0) ∧
      IntegrableOn (fun t : ℝ => cexp (-s * t) *
        jacobiThetaTwoTau ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), cexp (-s * t) *
          jacobiThetaOneTau (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * sinh (β * s ^ (1 / 2 : ℂ)) / cosh (ℓ * s ^ (1 / 2 : ℂ)) ∧
      -∫ t in Set.Ioi (0 : ℝ), cexp (-s * t) *
          jacobiThetaTwoTau ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * sinh (β * s ^ (1 / 2 : ℂ)) / cosh (ℓ * s ^ (1 / 2 : ℂ)) := by
  obtain ⟨hI, hE⟩ := thetaLaplace_one hs hℓ hβ
  have he : (fun t : ℝ => cexp (-s * t) *
      jacobiThetaTwoTau (((ℓ : ℂ) + β) * π / (2 * ℓ)) (thetaTime ℓ t)) =
      fun t : ℝ => -(cexp (-s * t) * jacobiThetaOneTau (thetaSpace ℓ β) (thetaTime ℓ t)) := by
    funext t
    rw [thetaSpace_shift hℓ, jacobiThetaOneTau, mul_neg, neg_neg]
  have htime (t : ℝ) : I * π * (t : ℂ) / (ℓ : ℂ) ^ 2 = thetaTime ℓ t := rfl
  have hspace : β * π / (2 * ℓ) = thetaSpace ℓ β := rfl
  simp only [htime, hspace]
  rw [he, integral_neg, neg_neg]
  exact ⟨hI, hI.neg, hE, hE⟩


/-- DLMF 20.10.5: for `Re s > 0`, `ℓ > 0`, `|Re β| + |Im β| ≤ ℓ`,
`∫₀^∞ e^{-st} θ₃((ℓ+β)π/(2ℓ)|iπt/ℓ²) dt = ∫₀^∞ e^{-st} θ₄(βπ/(2ℓ)|iπt/ℓ²) dt
  = (ℓ/√s) cosh(β√s) csch(ℓ√s)`. -/
@[dlmf 20.10.E5]
theorem laplace_jacobiThetaThreeTau {s β : ℂ} {ℓ : ℝ} (hs : 0 < s.re) (hℓ : 0 < ℓ)
    (hβ : |β.re| + |β.im| ≤ ℓ) :
    IntegrableOn (fun t : ℝ => cexp (-s * t) *
        jacobiThetaThreeTau ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) (Set.Ioi 0) ∧
      IntegrableOn (fun t : ℝ => cexp (-s * t) *
        jacobiThetaFourTau (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), cexp (-s * t) *
          jacobiThetaThreeTau ((ℓ + β) * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * cosh (β * s ^ (1 / 2 : ℂ)) / sinh (ℓ * s ^ (1 / 2 : ℂ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), cexp (-s * t) *
          jacobiThetaFourTau (β * π / (2 * ℓ)) (I * π * t / ℓ ^ 2) =
        ℓ / s ^ (1 / 2 : ℂ) * cosh (β * s ^ (1 / 2 : ℂ)) / sinh (ℓ * s ^ (1 / 2 : ℂ)) := by
  obtain ⟨hI, hE⟩ := thetaLaplace_four hs hℓ hβ
  have he : (fun t : ℝ => cexp (-s * t) *
      jacobiThetaThreeTau (((ℓ : ℂ) + β) * π / (2 * ℓ)) (thetaTime ℓ t)) =
      fun t : ℝ => cexp (-s * t) * jacobiThetaFourTau (thetaSpace ℓ β) (thetaTime ℓ t) := by
    funext t
    rw [thetaSpace_shift hℓ, jacobiThetaFourTau]
  have htime (t : ℝ) : I * π * (t : ℂ) / (ℓ : ℂ) ^ 2 = thetaTime ℓ t := rfl
  have hspace : β * π / (2 * ℓ) = thetaSpace ℓ β := rfl
  simp only [htime, hspace]
  rw [he]
  exact ⟨hI, hI, hE, hE⟩

end DLMF.Theta
