/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Properties
public import DLMF.Airy.CubicProductTransforms
public import DLMF.Core.Basic
import DLMF.Airy.Basic.ModulusPhase
import DLMF.Airy.ModulusTools
import DLMF.Airy.Relations.InverseBesselRelations
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import DLMFMathlib.Analysis.Integral.Improper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Whole-line cubic Airy integrals

The oscillatory Airy expansions give convergence of the cubic products at the
negative end of the line. Abel's theorem and dominated convergence identify
the undamped improper integral with the limit of the transformed ray integrals.
Its real and imaginary parts are DLMF 9.11.16 and 9.11.17.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Airy.CubicProducts

open DLMF.Core

/-- Oscillatory Airy phase shifted by −π/4. -/
private def airyPhase (t : ℝ) : ℝ := airyZeta t - π / 4

/-- The derivative of the shifted Airy phase is the positive square root. -/
private theorem hasDerivAt_airyPhase {t : ℝ} (ht : 0 < t) :
    HasDerivAt airyPhase (t ^ (1 / 2 : ℝ)) t := by
  have H := ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
    (2 / 3)).sub_const (π / 4)
  have he : (2 / 3 : ℝ) * (3 / 2 * t ^ (3 / 2 - 1 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    norm_num
    ring
  exact H.congr_deriv he

/-- Airy phase oscillation with inverse three-quarter power amplitude. -/
private def productOscillation (k t : ℝ) : ℂ :=
  (t ^ (-(3 / 4) : ℝ) : ℝ) * exp (((k * airyPhase t : ℝ) : ℂ) * I)

/-- Continuity of the shifted phase on the positive ray. -/
private theorem continuousOn_airyPhase : ContinuousOn airyPhase (Ioi 0) := by
  intro t ht
  exact (hasDerivAt_airyPhase ht).continuousAt.continuousWithinAt

/-- Continuity of the weighted oscillation on the positive ray. -/
private theorem continuousOn_productOscillation (k : ℝ) :
    ContinuousOn (productOscillation k) (Ioi 0) := by
  intro t ht
  have hp := (hasDerivAt_airyPhase ht).continuousAt
  have hQ := (Real.hasDerivAt_rpow_const (p := -(3 / 4 : ℝ)) (Or.inl (ne_of_gt ht))).continuousAt
  unfold productOscillation
  fun_prop

/-- Convergence of the improper integral of the weighted oscillation. -/
private theorem tendsto_productOscillation_integral {k : ℝ} (hk : k ≠ 0) :
    ∃ L : ℂ, Tendsto (fun R : ℝ => ∫ t in (1 : ℝ)..R, productOscillation k t) atTop (𝓝 L) := by
  let c : ℂ := (k : ℂ) * I
  let e (t : ℝ) := exp (c * airyPhase t)
  let P (t : ℝ) := c⁻¹ * (t ^ (-(5 / 4) : ℝ) : ℝ) * e t
  let D (t : ℝ) := (-(5 / 4 : ℂ) * c⁻¹) * (t ^ (-(9 / 4) : ℝ) : ℝ) * e t
  have hc : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero
  have he (t : ℝ) : ‖e t‖ = 1 := by
    have H : e t = exp (((k * airyPhase t : ℝ) : ℂ) * I) := by
      unfold e c
      push_cast
      congr 1
      ring
    rw [H, norm_exp_ofReal_mul_I]
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt P (productOscillation k t + D t) t := by
    have h₁ := (Complex.ofRealCLM.hasDerivAt (x := t ^ (-(5 / 4) : ℝ))).scomp t
      (Real.hasDerivAt_rpow_const (p := -(5 / 4 : ℝ)) (Or.inl ht.ne'))
    have h₁' : HasDerivAt (fun v : ℝ => ((v ^ (-(5 / 4) : ℝ) : ℝ) : ℂ))
        ((-(5 / 4 : ℂ)) * (t ^ (-(9 / 4) : ℝ) : ℝ)) t := by
      have h := h₁
      simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, ofReal_one,
        mul_one, ofReal_mul, ofReal_neg, ofReal_div, ofReal_ofNat] at h
      rw [show -(5 / 4 : ℝ) - 1 = -(9 / 4) by norm_num] at h
      exact h
    have h₂ := (Complex.ofRealCLM.hasDerivAt (x := airyPhase t)).scomp t (hasDerivAt_airyPhase ht)
    have h₂' : HasDerivAt e (exp (c * airyPhase t) * (c * (t ^ (1 / 2 : ℝ) : ℝ))) t := by
      simpa only [e, Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, ofReal_one,
        mul_one] using (h₂.const_mul c).cexp
    refine ((h₁'.const_mul c⁻¹).mul h₂').congr_deriv ?_
    have hpow : ((t ^ (-(5 / 4) : ℝ) : ℝ) : ℂ) * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        ((t ^ (-(3 / 4) : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.rpow_add ht]
      norm_num
    have hE : e t = exp (((k * airyPhase t : ℝ) : ℂ) * I) := by
      unfold e c
      push_cast
      congr 1
      ring
    change _ = _
    rw [show exp (c * airyPhase t) = e t from rfl, productOscillation, ← hE]
    change _ = _ + (-(5 / 4 : ℂ) * c⁻¹) * (t ^ (-(9 / 4) : ℝ) : ℝ) * e t
    calc
      _ = ((c⁻¹ * c) * (((t ^ (-(5 / 4) : ℝ) : ℝ) : ℂ) *
          ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ))) * e t +
          (-(5 / 4 : ℂ) * c⁻¹) * (t ^ (-(9 / 4) : ℝ) : ℝ) * e t := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul, hpow]
  have hP : Tendsto P atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => ‖c⁻¹‖ * t ^ (-(5 / 4) : ℝ)) ?_
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5
        / 4)).const_mul ‖c⁻¹‖)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change ‖c⁻¹ * ((t ^ (-(5 / 4) : ℝ) : ℝ) : ℂ) * e t‖ ≤ _
    rw [norm_mul, norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hDc : ContinuousOn D (Ioi 0) := by
    intro t ht
    have h₂ := (hasDerivAt_airyPhase ht).continuousAt
    have h₁ := (Real.hasDerivAt_rpow_const (p := -(9 / 4 : ℝ)) (Or.inl (ne_of_gt ht))).continuousAt
    unfold D e
    fun_prop
  have hDI : IntegrableOn D (Ioi 1) := by
    have hb : D =O[atTop] (fun t : ℝ => t ^ (-(9 / 4) : ℝ)) := by
      refine IsBigO.of_bound ‖-(5 / 4 : ℂ) * c⁻¹‖ ?_
      filter_upwards with t
      simp only [D, norm_mul, he, mul_one, norm_real, le_rfl]
    exact IsBigO.integrableOn_Ioi_of_rpow zero_lt_one
      (fun b hb => (hDc.mono (by
        rw [uIcc_of_le hb]
        exact fun _ ht => zero_lt_one.trans_le ht.1)).intervalIntegrable) hb (by norm_num)
  have hIL := (intervalIntegral_tendsto_integral_Ioi 1 hDI tendsto_id)
  have lim := (hP.sub_const (P 1)).sub hIL
  refine ⟨_, lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hM : uIcc (1 : ℝ) R ⊆ Ioi 0 := by
    rw [uIcc_of_le hR]
    exact fun _ ht => zero_lt_one.trans_le ht.1
  have hI₀ : IntervalIntegrable (productOscillation k) volume 1 R :=
    ((continuousOn_productOscillation k).mono hM).intervalIntegrable
  have hI₁ : IntervalIntegrable D volume 1 R := (hDc.mono hM).intervalIntegrable
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (hM ht)) (hI₀.add hI₁)
  rw [intervalIntegral.integral_add hI₀ hI₁] at heq
  simp only [id_eq]
  linear_combination -heq

/-- Comparison of real powers in the Airy tail. -/
private theorem rpow_comparison {a b : ℝ} (h : a ≤ b) :
    (fun t : ℝ => t ^ a) =O[atTop] (fun t : ℝ => t ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht h

/-- Unit norm of the imaginary phase exponential. -/
private theorem exp_phase_norm (k t : ℝ) :
    ‖exp (((k * airyPhase t : ℝ) : ℂ) * I)‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- Remainder estimate for the oscillatory product on the negative axis. -/
private theorem product_negative_residual :
    (fun t : ℝ => airyCubicProduct (-t) -
      ((Real.sqrt π : ℂ)⁻¹ ^ 3 / 4) *
        (productOscillation 1 t + 2 * productOscillation (-1) t + productOscillation (-3) t))
      =O[atTop] (fun t : ℝ => t ^ (-(9 / 4) : ℝ)) := by
  let A (t : ℝ) := airyAi (-(t : ℂ))
  let B (t : ℝ) := A t + I * airyBi (-(t : ℂ))
  let w (t : ℝ) := (t ^ (-(1 / 4) : ℝ) / Real.sqrt π : ℝ)
  let a (t : ℝ) := (w t : ℂ) * (Real.cos (airyPhase t) : ℂ)
  let b (t : ℝ) := (w t : ℂ) * exp ((-(airyPhase t) : ℝ) * I)
  have hA : (A - a) =O[atTop] (fun t : ℝ => t ^ (-(7 / 4) : ℝ)) := by
    change (fun t : ℝ => A t - a t) =O[atTop] _
    simpa only [A, a, w, airyPhase, ofReal_mul] using ModulusPhase.ai_neg_sub
  have hBI : (fun t : ℝ => airyBi (-(t : ℂ)) + (w t : ℂ) * Real.sin (airyPhase t))
      =O[atTop] (fun t : ℝ => t ^ (-(7 / 4) : ℝ)) := by
    simpa only [w, airyPhase, ofReal_mul] using ModulusPhase.bi_neg_sub
  have hB : (B - b) =O[atTop] (fun t : ℝ => t ^ (-(7 / 4) : ℝ)) := by
    apply (hA.add (hBI.const_mul_left I)).congr_left
    intro t
    have he : exp ((-(airyPhase t) : ℝ) * I) =
        (Real.cos (airyPhase t) : ℂ) - I * Real.sin (airyPhase t) := by
      apply Complex.ext
      · simp only [exp_ofReal_mul_I_re, Real.cos_neg, sub_re, ofReal_re, mul_re, I_re, I_im,
          zero_mul, ofReal_im, mul_zero, sub_zero]
      · simp only [exp_ofReal_mul_I_im, Real.sin_neg, sub_im, ofReal_im, mul_im, I_re, I_im,
          zero_mul, ofReal_re, one_mul, zero_add, zero_sub]
    simp only [A, B, a, b, Pi.sub_apply, he]
    ring
  have hau : a =O[atTop] (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) := by
    refine IsBigO.of_bound (Real.sqrt π)⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change ‖(w t : ℂ) * (Real.cos (airyPhase t) : ℂ)‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      unfold w; positivity), Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    calc
      _ ≤ w t * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by unfold w; positivity)
      _ = _ := by unfold w; ring
  have hbu : b =O[atTop] (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) := by
    refine IsBigO.of_bound (Real.sqrt π)⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change ‖(w t : ℂ) * exp ((-(airyPhase t) : ℝ) * I)‖ ≤ _
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by
      unfold w; positivity), Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    dsimp only [w]
    ring_nf
    exact le_rfl
  have hAU : A =O[atTop] (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) := by
    have h := (hA.trans (rpow_comparison (by norm_num : -(7 / 4 : ℝ) ≤ -(1 / 4)))).add hau
    exact h.congr_left fun t => sub_add_cancel (A t) (a t)
  have hBU : B =O[atTop] (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) := by
    have h := (hB.trans (rpow_comparison (by norm_num : -(7 / 4 : ℝ) ≤ -(1 / 4)))).add hbu
    exact h.congr_left fun t => sub_add_cancel (B t) (b t)
  have H₁ := (hA.mul (hAU.add hau)).mul hBU
  have H₂ := (hau.mul hau).mul hB
  have hE₁ : (fun t : ℝ => ((t ^ (-(7 / 4) : ℝ)) * (t ^ (-(1 / 4) : ℝ))) *
      (t ^ (-(1 / 4) : ℝ))) =ᶠ[atTop] (fun t => t ^ (-(9 / 4) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    norm_num
  have hE₂ : (fun t : ℝ => ((t ^ (-(1 / 4) : ℝ)) * (t ^ (-(1 / 4) : ℝ))) *
      (t ^ (-(7 / 4) : ℝ))) =ᶠ[atTop] (fun t => t ^ (-(9 / 4) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    norm_num
  apply ((H₁.congr' EventuallyEq.rfl hE₁).add (H₂.congr' EventuallyEq.rfl hE₂)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.sub_apply, airyCubicProduct, ofReal_neg]
  change (A t - a t) * (A t + a t) * B t + a t * a t * (B t - b t) =
    A t ^ 2 * B t - _
  have hM : a t ^ 2 * b t = ((Real.sqrt π : ℂ)⁻¹ ^ 3 / 4) *
      (productOscillation 1 t + 2 * productOscillation (-1) t + productOscillation (-3) t) := by
    let y := (airyPhase t : ℂ) * I
    have hE : (Real.cos (airyPhase t) : ℂ) = (exp y + exp (-y)) / 2 := by
      rw [ofReal_cos, Complex.cos]
      simp only [y, neg_mul]
    have hW : (w t : ℂ) ^ 3 =
        ((t ^ (-(3 / 4) : ℝ) : ℝ) : ℂ) * (Real.sqrt π : ℂ)⁻¹ ^ 3 := by
      rw [show (w t : ℂ) = ((t ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * (Real.sqrt π : ℂ)⁻¹ by
        simp [w, div_eq_mul_inv], mul_pow, ← ofReal_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le]
      norm_num
    have hAUX :
        (exp y + exp (-y)) ^ 2 * exp (-y) = exp y + 2 * exp (-y) + exp (-(3 * y)) := by
      have h₁ : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h₃ : exp (-y) ^ 3 = exp (-(3 * y)) := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      calc
        _ = exp y * (exp y * exp (-y)) + 2 * exp (-y) * (exp y * exp (-y)) + exp (-y) ^ 3 := by ring
        _ = _ := by rw [h₁, h₃, mul_one, mul_one]
    change ((w t : ℂ) * (Real.cos (airyPhase t) : ℂ)) ^ 2 *
      ((w t : ℂ) * exp ((-(airyPhase t) : ℝ) * I)) = _
    rw [hE, ofReal_neg, neg_mul, show (airyPhase t : ℂ) * I = y from rfl]
    have H (k : ℝ) : productOscillation k t = ((t ^ (-(3 / 4) : ℝ) : ℝ) : ℂ) * exp ((k :
      ℂ) * y) := by
      unfold productOscillation y
      push_cast
      rw [mul_assoc]
    rw [H, H, H]
    push_cast
    rw [one_mul, neg_one_mul, neg_mul]
    calc
      _ = (w t : ℂ) ^ 3 / 4 * ((exp y + exp (-y)) ^ 2 * exp (-y)) := by ring
      _ = _ := by rw [hW, hAUX]; ring
  rw [← hM]
  ring

open DLMF.Core

/-- Continuity of the cubic Airy product. -/
private theorem continuous_airyCubicProduct : Continuous airyCubicProduct := by
  have hA := differentiable_airyAi.continuous
  have hB := differentiable_airyBi.continuous
  unfold airyCubicProduct
  fun_prop

/-- Convergence of the cubic Airy product integral at negative infinity. -/
private theorem exists_tendsto_airyCubicProduct_negative :
    ∃ L : ℂ, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, airyCubicProduct (-t)) atTop (𝓝 L) := by
  let C := (Real.sqrt π : ℂ)⁻¹ ^ 3 / 4
  let M (t : ℝ) := C * (productOscillation 1 t + 2 * productOscillation (-1) t +
    productOscillation (-3) t)
  let f (t : ℝ) := airyCubicProduct (-t)
  let E (t : ℝ) := f t - M t
  have hF : Continuous f := continuous_airyCubicProduct.comp continuous_neg
  have hM : ContinuousOn M (Ioi 0) := continuousOn_const.mul
    (((continuousOn_productOscillation 1).add
      ((continuousOn_productOscillation (-1)).const_mul 2)).add (continuousOn_productOscillation
        (-3)))
  have hI : IntegrableOn E (Ioi 1) :=
    IsBigO.integrableOn_Ioi_of_rpow zero_lt_one
      (fun b hb => ((hF.continuousOn.sub hM).mono (by
        rw [uIcc_of_le hb]; exact fun _ ht => zero_lt_one.trans_le ht.1)).intervalIntegrable)
      product_negative_residual (by norm_num)
  obtain ⟨L₁, h₁⟩ := tendsto_productOscillation_integral (k := 1) (by norm_num)
  obtain ⟨L₂, h₂⟩ := tendsto_productOscillation_integral (k := -1) (by norm_num)
  obtain ⟨L₃, h₃⟩ := tendsto_productOscillation_integral (k := -3) (by norm_num)
  have hE := intervalIntegral_tendsto_integral_Ioi 1 hI tendsto_id
  have H := (((h₁.add (h₂.const_mul 2)).add h₃).const_mul C).add hE
  have hL := H.const_add (∫ t in (0 : ℝ)..1, f t)
  refine ⟨_, hL.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hS : uIcc (1 : ℝ) R ⊆ Ioi 0 := by
    rw [uIcc_of_le hR]
    exact fun _ ht => zero_lt_one.trans_le ht.1
  have hJ (k : ℝ) : IntervalIntegrable (productOscillation k) volume 1 R :=
    ((continuousOn_productOscillation k).mono hS).intervalIntegrable
  have hE₁ : IntervalIntegrable E volume 1 R :=
    ((hF.continuousOn.sub hM).mono hS).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul 2,
    ← intervalIntegral.integral_add (hJ 1) ((hJ (-1)).const_mul 2),
    ← intervalIntegral.integral_add ((hJ 1).add ((hJ (-1)).const_mul 2)) (hJ (-3)),
    ← intervalIntegral.integral_const_mul C, id_eq, ← intervalIntegral.integral_add (hM.mono
      hS).intervalIntegrable hE₁]
  simp only [show ∀ x : ℝ, M x + E x = f x from fun _ => add_sub_cancel _ _]
  rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]

/-- Remove exponential damping from the negative half-line integral. -/
private theorem tendsto_airyCubicProduct_damped_left {L : ℂ}
    (hL : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, airyCubicProduct (-t)) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => ∫ t : ℝ in Iic 0, exp ((δ : ℂ) * t) * airyCubicProduct t)
      (𝓝[>] 0) (𝓝 L) := by
  let f (t : ℝ) := airyCubicProduct (-t)
  have hf : Continuous f := continuous_airyCubicProduct.comp continuous_neg
  have hint (δ : ℝ) (hδ : 0 < δ) :
      IntegrableOn (fun t => Real.exp (-(δ * t)) • f t) (Ioi 0) := by
    let d := min δ 1
    have hd : 0 < d := lt_min hδ zero_lt_one
    have hW := (airyCubicProduct_damped hd (min_le_right _ _)).1
    have hMP : MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg _
    have hEmb : MeasurableEmbedding (fun t : ℝ => -t) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    have he : Integrable (fun t : ℝ => exp ((d : ℂ) * (-(t : ℝ))) * f t) := by
      simpa only [Function.comp_def, f, ofReal_neg] using
        (hMP.integrable_comp_emb hEmb (g := fun x : ℝ => exp ((d : ℂ) * x) * airyCubicProduct
          x)).mpr hW
    refine he.norm.integrableOn.mono' ((by fun_prop : Continuous
      (fun t => Real.exp (-(δ * t)) • f t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hdE : ‖exp ((d : ℂ) * (-(t : ℝ)))‖ = Real.exp (-(d * t)) := by
      rw [norm_exp, ← ofReal_neg, re_mul_ofReal, ofReal_re, mul_neg]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, hdE]
    have hdt : d ≤ δ := min_le_left _ _
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have ht' : 0 < t := ht
    linarith [mul_le_mul_of_nonneg_right hdt ht'.le]
  have H := tendsto_integral_Ioi_exp_neg_mul_smul hf.continuousOn (fun _ => hf.intervalIntegrable
    _ _)
    hL hint
  apply H.congr
  intro δ
  have h : (fun t => Real.exp (-(δ * t)) • f t) =
      fun t : ℝ => exp ((δ : ℂ) * (-(t : ℝ))) * airyCubicProduct (-t) := by
    funext t
    rw [Complex.real_smul, ofReal_exp]
    push_cast
    congr 2
    ring
  simpa only [h, neg_zero, ofReal_neg] using integral_comp_neg_Ioi 0
    (fun t : ℝ => exp ((δ : ℂ) * t) * airyCubicProduct t)

/-- Remove exponential damping from the positive half-line integral. -/
private theorem tendsto_airyCubicProduct_damped_right :
    Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0, exp ((δ : ℂ) * t) * airyCubicProduct t)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, airyCubicProduct t)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (δ t : ℝ) := exp ((δ : ℂ) * t) * airyCubicProduct t
  have h := (airyCubicProduct_damped (δ := 1) zero_lt_one le_rfl).1
  have hB : Integrable (fun t : ℝ => ‖F 1 t‖) μ := h.norm.integrableOn
  have hC (δ : ℝ) : Continuous (F δ) :=
    (by fun_prop : Continuous (fun t : ℝ => exp ((δ : ℂ) * t))).mul continuous_airyCubicProduct
  have hm : ∀ᵐ t : ℝ ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hBound : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ ∂μ, ‖F δ t‖ ≤ ‖F 1 t‖ := by
    refine eventually_unit_pos.mono fun δ hδ => hm.mono fun t ht => ?_
    simp only [F, norm_mul, norm_exp, re_mul_ofReal, ofReal_re, one_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left ht.le hδ.2)) (norm_nonneg _)
  change Tendsto (fun δ => ∫ t, F δ t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, airyCubicProduct t ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => ‖F 1 t‖)
    (Eventually.of_forall fun δ => (hC δ).aestronglyMeasurable) hBound hB
  exact Eventually.of_forall fun t => by
    have H : ContinuousAt (fun δ : ℝ => F δ t) 0 := by unfold F; fun_prop
    simpa only [F, ofReal_zero, zero_mul, exp_zero, one_mul] using
      H.tendsto.mono_left nhdsWithin_le_nhds

/-- Integrability of the cubic Airy product on the positive half-line. -/
private theorem airyCubicProduct_integrable_right :
    IntegrableOn airyCubicProduct (Ioi 0) := by
  have h := (airyCubicProduct_damped (δ := 1) zero_lt_one le_rfl).1
  refine h.norm.integrableOn.mono' continuous_airyCubicProduct.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simp only [norm_mul, norm_exp, re_mul_ofReal, ofReal_re, one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (show 0 ≤ t from (mem_Ioi.mp ht).le))

/-- Simplify the Gamma expression in the limiting integral. -/
private theorem airyCubicProduct_limit_value :
    (((Real.sqrt 3 : ℂ) + I) / 2 * (Gamma (1 / 6) * (4 : ℂ) ^ (1 / 6 : ℂ) / 3)) /
      (2 * π * Real.sqrt π) =
      Gamma (1 / 3) ^ 2 / (4 * π ^ 2) + I * (Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2)) := by
  have h4 : (4 : ℂ) ^ (1 / 6 : ℂ) = (2 : ℂ) ^ (1 / 3 : ℂ) := by
    have h : (4 : ℝ) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num [Real.rpow_two],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    simpa only [ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4),
      ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_div, ofReal_one, ofReal_ofNat]
      using congrArg Complex.ofReal h
  have hS : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num),
    ofReal_ofNat]
  have hS₀ : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGa : Gamma (2 / 3) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h₁ := Gamma_one_sixth_mul_two_thirds
  have h₂ := Gamma_one_third_mul_two_thirds
  have h3 := two_cpow_third_mul
  have H : Gamma (1 / 6) * (2 : ℂ) ^ (1 / 3 : ℂ) * (π : ℂ) * (Real.sqrt 3 : ℂ) =
      3 * Gamma (1 / 3) ^ 2 * (Real.sqrt π : ℂ) := by
    apply mul_right_cancel₀ hGa
    calc
      _ = (Gamma (1 / 6) * Gamma (2 / 3)) * (2 : ℂ) ^ (1 / 3 : ℂ) * π * Real.sqrt 3 := by ring
      _ = Gamma (1 / 3) * ((2 : ℂ) ^ (1 / 3 : ℂ) * (2 : ℂ) ^ (2 / 3 : ℂ)) *
          Real.sqrt π * π * Real.sqrt 3 := by rw [h₁]; ring
      _ = _ := by
        rw [h3]
        linear_combination -(Gamma (1 / 3) * (Real.sqrt π : ℂ) * (Real.sqrt 3 : ℂ)) * h₂ +
          (Gamma (1 / 3) ^ 2 * (Real.sqrt π : ℂ) * Gamma (2 / 3)) * hS
  have hEq : Gamma (1 / 6) * (4 : ℂ) ^ (1 / 6 : ℂ) =
      3 * Gamma (1 / 3) ^ 2 * (Real.sqrt π : ℂ) / ((π : ℂ) * Real.sqrt 3) := by
    rw [h4, eq_div_iff (mul_ne_zero hπ hS₀)]
    simpa only [mul_assoc] using H
  rw [hEq]
  field_simp [hS₀, hπ, hP]
  ring_nf

/-- The two Airy cubic integrals combined into one complex-valued improper integral. -/
theorem hasIntegralWholeLine_airyCubicProduct :
    HasIntegralWholeLine airyCubicProduct
      (Gamma (1 / 3) ^ 2 / (4 * π ^ 2) +
        I * (Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2))) := by
  obtain ⟨L, hL⟩ := exists_tendsto_airyCubicProduct_negative
  let R := ∫ t : ℝ in Ioi 0, airyCubicProduct t
  have hT := (tendsto_airyCubicProduct_damped_left hL).add tendsto_airyCubicProduct_damped_right
  have H : Tendsto (fun δ : ℝ => ∫ t : ℝ, exp ((δ : ℂ) * t) * airyCubicProduct t)
      (𝓝[>] 0) (𝓝 (L + R)) := by
    apply hT.congr'
    filter_upwards [eventually_unit_pos] with δ hδ
    have hI := (airyCubicProduct_damped hδ.1 hδ.2).1
    have h := setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hI.integrableOn hI.integrableOn
    rw [Iic_union_Ioi, setIntegral_univ] at h
    exact h.symm
  have H' := tendsto_productLaplaceRay_sum.div_const (2 * π * Real.sqrt π)
  rw [airyCubicProduct_limit_value] at H'
  have hEq := tendsto_nhds_unique H (H'.congr' (eventually_unit_pos.mono fun δ hδ =>
    (airyCubicProduct_damped hδ.1 hδ.2).2.symm))
  refine ⟨L, R, ⟨fun _ _ => continuous_airyCubicProduct.intervalIntegrable _ _, ?_⟩,
    hasIntegralAtTop_of_integrableOn airyCubicProduct_integrable_right, hEq⟩
  have h := hL.comp (tendsto_neg_atBot_atTop (G := ℝ))
  simpa only [Function.comp_def, intervalIntegral.integral_comp_neg, neg_neg, neg_zero] using h

open DLMF.Core

/-- A continuous real-linear map commutes with the improper whole-line integral. -/
private theorem hasIntegralWholeLine_map {f : ℝ → ℂ} {v : ℂ} (h : HasIntegralWholeLine f v)
    (L : ℂ →L[ℝ] ℂ) : HasIntegralWholeLine (fun t => L (f t)) (L v) := by
  obtain ⟨u, w, hu, hw, hEq⟩ := h
  have int {a b : ℝ} (hi : IntervalIntegrable f volume a b) :
      IntervalIntegrable (fun t => L (f t)) volume a b :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  refine ⟨L u, L w, ⟨fun _ hR => int (hu.intervalIntegrable hR), ?_⟩,
    ⟨fun _ hR => int (hw.intervalIntegrable hR), ?_⟩, ?_⟩
  · have H := (L.continuous.tendsto u).comp hu.tendsto
    apply H.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with R hR
    exact (L.intervalIntegral_comp_comm (hu.intervalIntegrable hR)).symm
  · have H := (L.continuous.tendsto w).comp hw.tendsto
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (L.intervalIntegral_comp_comm (hw.intervalIntegrable hR)).symm
  · rw [← map_add, hEq]

/-- The cubic Airy product has real part Ai³ and imaginary part Ai² Bi on the real axis. -/
private theorem airyCubicProduct_eq (x : ℝ) :
    airyCubicProduct x = (DLMF.Airy.Real.airyAi x ^ 3 : ℝ) +
      I * (DLMF.Airy.Real.airyAi x ^ 2 * DLMF.Airy.Real.airyBi x : ℝ) := by
  rw [airyCubicProduct, airyAi_ofReal_eq, airyBi_ofReal_eq]
  push_cast
  ring

/-- The two whole-line cubic Airy moments, obtained from the real and imaginary parts
of the combined contour calculation. -/
theorem airyCubicProduct_integrals :
    HasIntegralWholeLine (fun t : ℝ => airyAi t ^ 3) (Gamma (1 / 3) ^ 2 / (4 * π ^ 2)) ∧
    HasIntegralWholeLine (fun t : ℝ => airyAi t ^ 2 * airyBi t)
      (Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2)) := by
  let Lr : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  let Li : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
  let ar : ℝ := Real.Gamma (1 / 3) ^ 2 / (4 * π ^ 2)
  let br : ℝ := Real.Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2)
  have hΓ : Gamma (1 / 3) = (Real.Gamma (1 / 3) : ℝ) := by
    convert (Complex.Gamma_ofReal (1 / 3 : ℝ)) using 1
    norm_num
  have ha : (ar : ℂ) = Gamma (1 / 3) ^ 2 / (4 * π ^ 2) := by
    rw [hΓ]
    dsimp only [ar]
    push_cast
    rfl
  have hb : (br : ℂ) = Gamma (1 / 3) ^ 2 / (4 * Real.sqrt 3 * π ^ 2) := by
    rw [hΓ]
    dsimp only [br]
    push_cast
    rfl
  have H := hasIntegralWholeLine_airyCubicProduct
  rw [← ha, ← hb] at H
  have hr := hasIntegralWholeLine_map H Lr
  have hi := hasIntegralWholeLine_map H Li
  have hpr (a b : ℝ) : Lr ((a : ℂ) + I * b) = (a : ℂ) := by
    simp only [Lr, ContinuousLinearMap.comp_apply, reCLM_apply, ofRealCLM_apply, add_re,
      ofReal_re, mul_re, I_re, I_im, zero_mul, ofReal_im, mul_zero, sub_zero, add_zero]
  have hpi (a b : ℝ) : Li ((a : ℂ) + I * b) = (b : ℂ) := by
    simp only [Li, ContinuousLinearMap.comp_apply, imCLM_apply, ofRealCLM_apply, add_im,
      ofReal_im, mul_im, I_re, I_im, mul_zero, ofReal_re, one_mul, zero_add]
  rw [hpr, ha] at hr
  rw [hpi, hb] at hi
  constructor
  · exact (show (fun t : ℝ => Lr (airyCubicProduct t)) = fun t : ℝ => airyAi t ^ 3 by
      funext t; rw [airyCubicProduct_eq, hpr, airyAi_ofReal_eq, ofReal_pow]) ▸ hr
  · exact (show (fun t : ℝ => Li (airyCubicProduct t)) = fun t : ℝ => airyAi t ^ 2 * airyBi t by
      funext t; rw [airyCubicProduct_eq, hpi, airyAi_ofReal_eq, airyBi_ofReal_eq, ofReal_mul,
        ofReal_pow]) ▸ hi

end DLMF.Airy.CubicProducts
