/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Bessel.ForcedLargeOrder.GreenKernel
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.KIntegralKernel
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Green integral for the forced modified Bessel equation

Along a radial ray, the derivative of the cylinder Wronskian pairs the homogeneous
solution with the forced equation. At zero and at infinity, the appropriate
Wronskians vanish by the two Debye bounds. Their value at the matching point gives
the Green representation of the truncation. Integrating the two rate bounds
controls the remainder uniformly on proper right subsectors.
-/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Real Topology

namespace DLMF.Bessel.ForcedExpansion

/-- The two homogeneous solutions with the order-scaled argument. -/
private def scaledCylinder (ν : ℝ) (secondKind : Bool) (z : ℂ) : ℂ :=
  if secondKind then besselK ν (ν * z) else besselI ν (ν * z)

/-- The logarithmic derivative operator on functions of the scaled argument. -/
private def eulerDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

/-- The forced modified Bessel differential operator written using the Euler derivative. -/
private def scaledOperator (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv (eulerDerivative f) z - (ν : ℂ) ^ 2 * quadratic z * f z

/-- The Wronskian with the derivative taken in the logarithmic radial variable. -/
private def radialWronskian (g f : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z * eulerDerivative f z - eulerDerivative g z * f z

/-- Ordinary differentiation of the Euler derivative of an analytic function. -/
private lemma hasDerivAt_eulerDerivative {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    HasDerivAt (eulerDerivative f) (deriv f z + z * deriv (deriv f) z) z := by
  unfold eulerDerivative
  simpa only [id_eq, one_mul] using
    (hasDerivAt_id z).fun_mul hf.deriv.differentiableAt.hasDerivAt

/-- The Euler form of the operator equals its ordinary second-order expression. -/
private lemma scaledOperator_eq {ν : ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    scaledOperator ν f z =
      z ^ 2 * deriv (deriv f) z + z * deriv f z - (ν : ℂ) ^ 2 * quadratic z * f z := by
  rw [scaledOperator, (hasDerivAt_eulerDerivative hf).deriv]
  ring

/-- Positive order scaling preserves the analytic right half-plane. -/
private lemma mul_mem_slitPlane_of_pos_re {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    (ν : ℂ) * z ∈ slitPlane := Or.inl (by
  simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos hν hz)

/-- The two scaled homogeneous solutions are analytic in the right half-plane. -/
private lemma analyticAt_scaledCylinder {ν : ℝ} (hν : 0 < ν) (secondKind : Bool) {z : ℂ}
    (hz : 0 < z.re) : AnalyticAt ℂ (scaledCylinder ν secondKind) z := by
  have hw := mul_mem_slitPlane_of_pos_re hν hz
  cases secondKind
  · have H := analyticAt_besselI (ν : ℂ) hw
    exact H.comp (f := fun z : ℂ => (ν : ℂ) * z) (by fun_prop)
  · have H := (differentiableOn_besselK_slitPlane (ν : ℂ)).analyticOnNhd isOpen_slitPlane _ hw
    exact H.comp (f := fun z : ℂ => (ν : ℂ) * z) (by fun_prop)

/-- Both scaled cylinder functions solve the homogeneous equation. -/
private lemma scaledOperator_scaledCylinder {ν : ℝ} (hν : 0 < ν) (secondKind : Bool) {z : ℂ}
    (hz : 0 < z.re) : scaledOperator ν (scaledCylinder ν secondKind) z = 0 := by
  let c : ℂ → ℂ := if secondKind then besselK ν else besselI ν
  let w := (ν : ℂ) * z
  have hc : scaledCylinder ν secondKind = fun z : ℂ => c ((ν : ℂ) * z) := by
    funext z; cases secondKind <;> rfl
  have he : w ^ 2 * deriv (deriv c) w + w * deriv c w - (w ^ 2 + (ν : ℂ) ^ 2) * c w = 0 := by
    cases secondKind
    · have h := besselI_ode (ν := (ν : ℂ)) (mul_mem_slitPlane_of_pos_re hν hz)
      simpa only [c, Bool.false_eq_true, ↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero] using h
    · have h := besselK_ode_all (ν : ℂ) (mul_mem_slitPlane_of_pos_re hν hz)
      simpa only [c, ↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero] using h
  rw [scaledOperator_eq (analyticAt_scaledCylinder hν secondKind hz), hc,
    TauCeti.deriv_deriv_comp_mul_left, deriv_comp_mul_left]
  simp only [smul_eq_mul, quadratic]
  dsimp only [w] at he
  linear_combination he

/-- The Lagrange identity pairs a homogeneous solution with the forcing. -/
private lemma hasDerivAt_radialWronskian {ν : ℝ} {g f : ℂ → ℂ} {z : ℂ} {s : ℝ}
    (hs : 0 < s) (hg : AnalyticAt ℂ g ((s : ℂ) * z))
    (hf : AnalyticAt ℂ f ((s : ℂ) * z)) (hg' : scaledOperator ν g ((s : ℂ) * z) = 0) :
    HasDerivAt (fun t : ℝ => radialWronskian g f ((t : ℂ) * z))
      (g ((s : ℂ) * z) * scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)) s := by
  have hd := (hg.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_eulerDerivative hf)).fun_sub
    ((hasDerivAt_eulerDerivative hg).fun_mul hf.differentiableAt.hasDerivAt)
  have he := (hd.comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).mul_const z)).comp_ofReal
  change HasDerivAt (fun t : ℝ => radialWronskian g f ((t : ℂ) * z)) _ s at he
  refine he.congr_deriv ?_
  rw [scaledOperator_eq hf]
  rw [scaledOperator_eq hg] at hg'
  simp only [eulerDerivative, one_mul]
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  field_simp [hs0]
  linear_combination -f ((s : ℂ) * z) * hg'

/-- The Green integrand pairing the regular solution below the matching argument. -/
private def lowerIntegrand (ν : ℝ) (z : ℂ) (R : ℂ → ℂ) (s : ℝ) : ℂ :=
  upperWave ν z 1 * lowerWave ν z s * R ((s : ℂ) * z) / (s : ℂ)

/-- The Green integrand pairing the recessive solution above the matching argument. -/
private def upperIntegrand (ν : ℝ) (z : ℂ) (R : ℂ → ℂ) (s : ℝ) : ℂ :=
  lowerWave ν z 1 * upperWave ν z s * R ((s : ℂ) * z) / (s : ℂ)

/-- The sum of the two variation-of-parameters integrals with the Wronskian sign. -/
private def greenIntegral (ν : ℝ) (z : ℂ) (R : ℂ → ℂ) : ℂ :=
  -(∫ s in Ioi (1 : ℝ), upperIntegrand ν z R s) - ∫ s in (0 : ℝ)..1, lowerIntegrand ν z R s

/-- Only the values of the source on the positive ray enter the Green integral. -/
private lemma greenIntegral_congr {ν : ℝ} {z : ℂ} {R S : ℂ → ℂ}
    (h : ∀ s : ℝ, 0 < s → R ((s : ℂ) * z) = S ((s : ℂ) * z)) :
    greenIntegral ν z R = greenIntegral ν z S := by
  rw [greenIntegral, greenIntegral]
  congr 1
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    unfold upperIntegrand
    rw [h x (zero_lt_one.trans (mem_Ioi.mp hx))]
  · apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    unfold lowerIntegrand
    rw [h x hx.1]

/-- Both Green integrands are continuous away from the ray endpoints. -/
private lemma continuousOn_integrands {ν : ℝ} (hν : 0 < ν)
    {z : ℂ} (hz : 0 < z.re) {R : ℂ → ℂ}
    (hR : ∀ w : ℂ, 0 < w.re → ContinuousAt R w) :
    ContinuousOn (lowerIntegrand ν z R) (Ioi 0) ∧
      ContinuousOn (upperIntegrand ν z R) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => (t : ℂ) * z) := by fun_prop
  have hw (s : ℝ) (hs : 0 < s) : 0 < ((s : ℂ) * z).re := by
    simpa [mul_re] using mul_pos hs hz
  have hC (secondKind : Bool) (s : ℝ) (hs : 0 < s) :
      ContinuousAt (fun t : ℝ => scaledCylinder ν secondKind ((t : ℂ) * z)) s := by
    change ContinuousAt ((scaledCylinder ν secondKind) ∘ fun t : ℝ => (t : ℂ) * z) s
    exact ContinuousAt.comp (x := s)
      (analyticAt_scaledCylinder hν secondKind (hw s hs)).continuousAt hc.continuousAt
  have he (s : ℝ) (hs : 0 < s) : ContinuousAt (fun t : ℝ => R ((t : ℂ) * z)) s :=
    ContinuousAt.comp (x := s) (hR _ (hw s hs)) hc.continuousAt
  constructor
  · intro s hs
    have H := (((continuousAt_const (y := upperWave ν z 1)).mul (hC false s hs)).mul (he s hs)).div
      continuous_ofReal.continuousAt (ofReal_ne_zero.mpr hs.ne')
    exact H.continuousWithinAt
  · intro s hs
    have H := (((continuousAt_const (y := lowerWave ν z 1)).mul (hC true s hs)).mul (he s hs)).div
      continuous_ofReal.continuousAt (ofReal_ne_zero.mpr hs.ne')
    exact H.continuousWithinAt

/-- A kernel bound and a polynomial source bound control the full integrand. -/
private lemma norm_integrand_le (m : ℕ) {z u R : ℂ} {s C M : ℝ} (hs : 0 < s)
    (hM : 0 ≤ M) (hu : ‖u‖ ≤ M) (hR : ‖R‖ ≤ C * ‖(s : ℂ) * z‖ ^ (m + 1)) :
    ‖u * R / (s : ℂ)‖ ≤ M * (C * ‖z‖ ^ (m + 1)) * s ^ m := by
  rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  calc
    ‖u‖ * ‖R‖ ≤ M * (C * ‖(s : ℂ) * z‖ ^ (m + 1)) :=
      mul_le_mul hu hR (norm_nonneg _) hM
    _ = _ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le, mul_pow, pow_succ s]
      ring

/-- The Green-kernel rate is strictly positive in a proper sector. -/
private lemma kernelRate_pos {δ ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2) (hν : 0 < ν) (z : ℂ) :
    0 < kernelRate δ ν z :=
  mul_pos (mul_pos hν (div_pos (sin_margin_pos hδ hδπ) (by norm_num))) (rayScale_pos z 1)

/-- The common kernel amplitude is nonnegative. -/
private lemma kernelAmplitude_nonneg {ν : ℝ} (hν : 0 < ν) (C δ : ℝ) (z : ℂ) :
    0 ≤ kernelAmplitude C δ ν z :=
  div_nonneg (sq_nonneg _) (mul_nonneg hν.le
    (mul_nonneg (Real.sqrt_nonneg _) (rayScale_pos z 1).le))

/-- The inward Green integrand is bounded by a decaying exponential. -/
private lemma norm_lowerIntegrand_le (m : ℕ) {δ ν C A : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hC : 0 ≤ C) (hA : 0 ≤ A) (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ}
    (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) {R : ℂ → ℂ}
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : ‖R ((s : ℂ) * z)‖ ≤ A * ‖(s : ℂ) * z‖ ^ (m + 1)) :
    ‖lowerIntegrand ν z R s‖ ≤
      kernelAmplitude C δ ν z * (A * ‖z‖ ^ (m + 1)) *
        Real.exp (-(kernelRate δ ν z / 2 * (1 - s))) := by
  have hM := kernelAmplitude_nonneg hν C δ z
  have he := norm_lowerKernel_le hδ hδπ hC hν hlarge hz harg hb hs hs1
  rw [mul_comm] at he
  have H := norm_integrand_le m hs (mul_nonneg hM (Real.exp_pos _).le) he hR
  change ‖lowerIntegrand ν z R s‖ ≤ _ at H
  refine H.trans ?_
  have hpow : s ^ m ≤ 1 := pow_le_one₀ hs.le hs1
  exact (mul_le_of_le_one_right (by positivity) hpow).trans_eq (by ring)

/-- The outward integrand is bounded by the kernel rate minus source growth. -/
private lemma norm_upperIntegrand_le (m : ℕ) {δ ν C A : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hC : 0 ≤ C) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) {R : ℂ → ℂ}
    {s : ℝ} (hs : 1 ≤ s) (hR : ‖R ((s : ℂ) * z)‖ ≤ A * ‖(s : ℂ) * z‖ ^ (m + 1)) :
    ‖upperIntegrand ν z R s‖ ≤
      kernelAmplitude C δ ν z * (A * ‖z‖ ^ (m + 1)) * s ^ ((m : ℝ) - kernelRate δ ν z) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hM := kernelAmplitude_nonneg hν C δ z
  have he := norm_upperKernel_le hδ hδπ hC hν hz harg hb hs
  have H := norm_integrand_le m hs0 (mul_nonneg hM (Real.rpow_pos_of_pos hs0 _).le) he hR
  refine H.trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_natCast]
  ring

/-- The inward exponential integral is bounded by the reciprocal rate. -/
private lemma integral_exp_one_sub_le {a : ℝ} (ha : 0 < a) :
    (∫ s in (0 : ℝ)..1, Real.exp (-(a * (1 - s)))) ≤ a⁻¹ := by
  have hf : Continuous (fun s : ℝ => Real.exp (-(a * (1 - s)))) := by fun_prop
  have hd (s : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (-(a * (1 - t))) / a) (Real.exp (-(a * (1 - s)))) s := by
    have H := (((((hasDerivAt_id s).const_sub 1).const_mul a).neg).exp).div_const a
    refine H.congr_deriv ?_
    field_simp [ha.ne']
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hf.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_div, sub_zero, mul_one]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha.le)

/-- The outward power integral is bounded by twice the reciprocal rate. -/
private lemma integral_rpow_sub_rate_le (m : ℕ) {a : ℝ} (ha : 2 * ((m : ℝ) + 2) ≤ a) :
    (∫ s : ℝ in Ioi 1, s ^ ((m : ℝ) - a)) ≤ 2 / a := by
  rw [integral_Ioi_rpow_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) m]) zero_lt_one,
    Real.one_rpow, neg_div, ← div_neg]
  refine (div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < a / 2) ?_).trans_eq ?_
  · linarith
  · ring

/-- The Green source integral is absolutely convergent and has a sector-uniform bound. -/
private lemma green_integrable_and_bound (m : ℕ) {δ ν C A : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hC : 0 ≤ C) (hA : 0 ≤ A) (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ}
    (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hRate : 2 * ((m : ℝ) + 2) ≤ kernelRate δ ν z)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) {R : ℂ → ℂ}
    (hc : ∀ w : ℂ, 0 < w.re → ContinuousAt R w)
    (hR : ∀ s : ℝ, 0 < s → ‖R ((s : ℂ) * z)‖ ≤ A * ‖(s : ℂ) * z‖ ^ (m + 1)) :
    IntervalIntegrable (lowerIntegrand ν z R) volume 0 1 ∧
      IntegrableOn (upperIntegrand ν z R) (Ioi 1) ∧
      ‖greenIntegral ν z R‖ ≤
        4 * (kernelAmplitude C δ ν z * (A * ‖z‖ ^ (m + 1))) / kernelRate δ ν z := by
  let B := kernelAmplitude C δ ν z * (A * ‖z‖ ^ (m + 1))
  let a := kernelRate δ ν z
  have ha : 0 < a := kernelRate_pos hδ hδπ hν z
  have hB : 0 ≤ B := mul_nonneg (kernelAmplitude_nonneg hν C δ z) (by positivity)
  have hcL : Continuous (fun s : ℝ => B * Real.exp (-(a / 2 * (1 - s)))) := by fun_prop
  have hiL := hcL.intervalIntegrable (μ := volume) 0 1
  have hfL (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
      ‖lowerIntegrand ν z R s‖ ≤ B * Real.exp (-(a / 2 * (1 - s))) :=
    norm_lowerIntegrand_le m hδ hδπ hν hC hA hlarge hz harg hb hs hs1 (hR s hs)
  have hiU := (integrableOn_Ioi_rpow_of_lt (a := (m : ℝ) - a)
    (by change 2 * ((m : ℝ) + 2) ≤ a at hRate; linarith [Nat.cast_nonneg (α := ℝ) m])
    (c := 1) zero_lt_one).const_mul B
  have hfU (s : ℝ) (hs : 1 ≤ s) : ‖upperIntegrand ν z R s‖ ≤ B * s ^ ((m : ℝ) - a) :=
    norm_upperIntegrand_le m hδ hδπ hν hC hz harg hb hs (hR s (zero_lt_one.trans_le hs))
  obtain ⟨hl, hu⟩ := continuousOn_integrands hν (re_pos_of_arg_bound hδ hz harg) hc
  have hL : IntervalIntegrable (lowerIntegrand ν z R) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hiL.1.mono' ((hl.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hfL s hs.1 hs.2
  have hU : IntegrableOn (upperIntegrand ν z R) (Ioi 1) := by
    refine hiU.mono' ((hu.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hfU s hs.le
  refine ⟨hL, hU, ?_⟩
  have hlB : ‖∫ s in (0 : ℝ)..1, lowerIntegrand ν z R s‖ ≤ B * (2 / a) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    calc
      _ ≤ B * ∫ s in (0 : ℝ)..1, Real.exp (-(a / 2 * (1 - s))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hL.norm hiL
          (fun s hs => hfL s hs.1 hs.2.le)
      _ ≤ _ := by
        rw [show (2 : ℝ) / a = (a / 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left (integral_exp_one_sub_le (by positivity)) hB
  have huB : ‖∫ s : ℝ in Ioi 1, upperIntegrand ν z R s‖ ≤ B * (2 / a) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ s : ℝ in Ioi 1, B * s ^ ((m : ℝ) - a) :=
        setIntegral_mono_on hU.norm hiU measurableSet_Ioi (fun s hs => hfU s hs.le)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_rpow_sub_rate_le m hRate) hB
  rw [greenIntegral]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  calc
    _ ≤ B * (2 / a) + B * (2 / a) := add_le_add huB hlB
    _ = 4 * B / a := by ring

/-- The Euler derivative uses the full order-scaled argument. -/
private lemma eulerDerivative_scaledCylinder (ν : ℝ) (secondKind : Bool) (z : ℂ) :
    eulerDerivative (scaledCylinder ν secondKind) z =
      (ν : ℂ) * z * deriv (if secondKind then besselK ν else besselI ν) ((ν : ℂ) * z) := by
  let c : ℂ → ℂ := if secondKind then besselK ν else besselI ν
  have hc : scaledCylinder ν secondKind = fun z : ℂ => c ((ν : ℂ) * z) := by
    funext z; cases secondKind <;> rfl
  change _ = _ * deriv c ((ν : ℂ) * z)
  rw [eulerDerivative, hc, deriv_comp_mul_left, smul_eq_mul]
  ring

/-- The amplitude has a positive sector-dependent lower bound along the ray. -/
private lemma quarterAmplitude_ray_ge {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) (s : ℝ) :
    Real.sqrt (Real.sqrt (Real.sin δ)) ≤ quarterAmplitude ((s : ℂ) * z) := by
  have hs : 1 ≤ Real.sqrt (rayScale z s) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (rayScale_ge_one z s)
  exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) hs).trans
    (quarterAmplitude_bounds hδ hδπ hz harg s).1

/-- The outward scale grows at most linearly in the radial ratio. -/
private lemma rayScale_le_mul_rayScale_one {s : ℝ} (hs : 1 ≤ s) (z : ℂ) :
    rayScale z s ≤ s * rayScale z 1 := by
  apply (sq_le_sq₀ (rayScale_pos z s).le (mul_nonneg (zero_le_one.trans hs)
    (rayScale_pos z 1).le)).mp
  simp only [rayScale, mul_pow, one_pow, one_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2 * ‖z‖ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hs 2]

/-- The regular cylinder solution and its Euler derivative vanish at the lower endpoint. -/
private lemma exists_firstKind_bound_near_zero {δ ν C : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hC : 0 ≤ C) (hlarge : 1 ≤ ν * (Real.sin δ / 3)) {z : ℂ}
    (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖scaledCylinder ν false ((s : ℂ) * z)‖ +
      ‖eulerDerivative (scaledCylinder ν false) ((s : ℂ) * z)‖ ≤ B * Real.sqrt s := by
  let c := Real.sqrt (Real.sqrt (Real.sin δ))
  let p := C * Real.exp (ν * rayPhase z 1)
  let a := Real.sqrt (rayScale z 1)
  let D := Real.sqrt ν
  have hc : 0 < c := by dsimp only [c]; positivity [sin_margin_pos hδ hδπ]
  have hD : 0 < D := Real.sqrt_pos.mpr hν
  refine ⟨p / (D * c) + p * D * a, by positivity, fun s hs hs1 => ?_⟩
  have hL := besselBounds_ray hz harg hb hs
  have hA := quarterAmplitude_ray_ge hδ hδπ hz harg s
  have hpos : 0 < quarterAmplitude ((s : ℂ) * z) := hc.trans_le hA
  have hA' := ((quarterAmplitude_bounds hδ hδπ hz harg s).2).trans
    (Real.sqrt_le_sqrt (rayScale_monotoneOn z hs.le (by norm_num : (1 : ℝ) ∈ Ici 0) hs1))
  have he : Real.exp (ν * rayPhase z s) ≤ Real.exp (ν * rayPhase z 1) * Real.sqrt s := by
    have H := (exp_phase_one_sub_le hδ hδπ hν hlarge hz harg hs hs1).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by
        have hK := kernelRate_pos hδ hδπ hν z
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hs1)))))
    calc
      _ = Real.exp (ν * rayPhase z 1) * Real.exp (ν * (rayPhase z s - rayPhase z 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
  have hb₁ : ‖scaledCylinder ν false ((s : ℂ) * z)‖ ≤ p / (D * c) * Real.sqrt s := by
    refine hL.1.trans ?_
    have hw := mul_le_mul_of_nonneg_left he hC
    calc
      _ ≤ p * Real.sqrt s / (D * c) := by
        refine (div_le_div_of_nonneg_right ?_ (mul_nonneg hD.le hpos.le)).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hD hc)
            (mul_le_mul_of_nonneg_left hA hD.le))
        simpa only [p, rayPhase, mul_assoc] using hw
      _ = _ := by ring
  have hb₂ : ‖eulerDerivative (scaledCylinder ν false) ((s : ℂ) * z)‖ ≤
      p * D * a * Real.sqrt s := by
    rw [eulerDerivative_scaledCylinder]
    refine hL.2.2.1.trans ?_
    calc
      _ ≤ C * D * a * Real.exp (ν * rayPhase z s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA' (show 0 ≤ C * D by positivity)) (by positivity)
      _ ≤ C * D * a * (Real.exp (ν * rayPhase z 1) * Real.sqrt s) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp only [p]; ring
  rw [add_mul]
  exact add_le_add hb₁ hb₂

/-- The upper-ray amplitude grows at most linearly in the radial ratio. -/
private lemma quarterAmplitude_ray_le_linear_of_one_le {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π / 2) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    {s : ℝ} (hs : 1 ≤ s) :
    quarterAmplitude ((s : ℂ) * z) ≤ s * Real.sqrt (rayScale z 1) := by
  have hs0 := zero_lt_one.trans_le hs
  refine (quarterAmplitude_bounds hδ hδπ hz harg s).2.trans ?_
  refine (Real.sqrt_le_sqrt (rayScale_le_mul_rayScale_one hs z)).trans ?_
  rw [Real.sqrt_mul hs0.le]
  have hsq : s ≤ s ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hs0.le hs
  have H := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hs0.le] at H
  exact mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)

/-- The recessive exponential decays by the Debye rate from the matching point. -/
private lemma exp_secondKind_phase_le {δ ν : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ) {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-(ν * rayPhase z s)) ≤
      Real.exp (-(ν * rayPhase z 1)) * s ^ (-kernelRate δ ν z) := by
  calc
    _ = Real.exp (-(ν * rayPhase z 1)) * Real.exp (ν * (rayPhase z 1 - rayPhase z s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_phase_sub_one_le hδ hδπ hν hz harg hs) (Real.exp_pos _).le

/-- The recessive cylinder solution and its Euler derivative decay at the upper endpoint. -/
private lemma exists_secondKind_bound_atTop {δ ν C : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 2)
    (hν : 0 < ν) (hC : 0 ≤ C) {z : ℂ} (hz : z ≠ 0) (harg : |z.arg| ≤ π / 2 - δ)
    (hb : ∀ w : ℂ, w ≠ 0 → |w.arg| ≤ π / 2 - δ → BesselBounds C ν w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 1 ≤ s →
      ‖scaledCylinder ν true ((s : ℂ) * z)‖ +
      ‖eulerDerivative (scaledCylinder ν true) ((s : ℂ) * z)‖ ≤ B * s ^ (1 - kernelRate δ ν z) := by
  let c := Real.sqrt (Real.sqrt (Real.sin δ))
  let p := C * Real.exp (-(ν * rayPhase z 1))
  let a := Real.sqrt (rayScale z 1)
  let D := Real.sqrt ν
  have hc : 0 < c := by dsimp only [c]; positivity [sin_margin_pos hδ hδπ]
  have hD : 0 < D := Real.sqrt_pos.mpr hν
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  refine ⟨p / (D * c) + p * D * a, by positivity, fun s hs => ?_⟩
  have hs0 := zero_lt_one.trans_le hs
  have hL := besselBounds_ray hz harg hb hs0
  have hA := quarterAmplitude_ray_ge hδ hδπ hz harg s
  have hA' := quarterAmplitude_ray_le_linear_of_one_le hδ hδπ hz harg hs
  have he := exp_secondKind_phase_le hδ hδπ hν hz harg hs
  have hb₁ : ‖scaledCylinder ν true ((s : ℂ) * z)‖ ≤
      p / (D * c) * s ^ (1 - kernelRate δ ν z) := by
    refine hL.2.1.trans ?_
    have hw := mul_le_mul_of_nonneg_left he hC
    calc
      _ ≤ p * s ^ (-kernelRate δ ν z) / (D * c) := by
        have hpos := hc.trans_le hA
        refine (div_le_div_of_nonneg_right ?_ (mul_nonneg hD.le hpos.le)).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hD hc)
            (mul_le_mul_of_nonneg_left hA hD.le))
        simpa only [p, rayPhase, mul_assoc] using hw
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) hp) (by positivity)
  have hb₂ : ‖eulerDerivative (scaledCylinder ν true) ((s : ℂ) * z)‖ ≤
      p * D * a * s ^ (1 - kernelRate δ ν z) := by
    rw [eulerDerivative_scaledCylinder]
    refine hL.2.2.2.trans ?_
    rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one]
    calc
      _ ≤ C * D * (s * a) * Real.exp (-(ν * rayPhase z s)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA' (show 0 ≤ C * D by positivity)) (by positivity)
      _ ≤ C * D * (s * a) * (Real.exp (-(ν * rayPhase z 1)) * s ^ (-kernelRate δ ν z)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp only [p]; ring
  rw [add_mul]
  exact add_le_add hb₁ hb₂

/-- The regular Wronskian vanishes at the origin for an analytic trial solution. -/
private lemma tendsto_radialWronskian_zero_left {ν : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (hI : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ‖scaledCylinder ν false ((s : ℂ) * z)‖ +
      ‖eulerDerivative (scaledCylinder ν false) ((s : ℂ) * z)‖ ≤ B * Real.sqrt s) :
    Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν false) f ((s : ℂ) * z)) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := hI
  have hE : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  have hlimit : Tendsto (fun s : ℝ => B * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => B * Real.sqrt s) 0 := by fun_prop
    simpa only [Real.sqrt_zero, mul_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun s : ℝ => scaledCylinder ν false ((s : ℂ) * z)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimit
    filter_upwards [hE] with s hs
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hB s hs.1 hs.2)
  have he : Tendsto (fun s : ℝ => eulerDerivative (scaledCylinder ν false) ((s : ℂ) * z))
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimit
    filter_upwards [hE] with s hs
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hB s hs.1 hs.2)
  have hw : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => (s : ℂ) * z) 0 := by fun_prop
    simpa only [ofReal_zero, zero_mul] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hp := hf.continuousAt.tendsto.comp hw
  have hq := (hasDerivAt_eulerDerivative hf).continuousAt.tendsto.comp hw
  simpa only [radialWronskian, zero_mul, sub_zero, Function.comp_apply] using
    (hg.mul hq).sub (he.mul hp)

/-- The Wronskian norm is bounded by the product of the function and Euler-derivative norms. -/
private lemma norm_radialWronskian_le {f g : ℂ → ℂ} (w : ℂ) :
    ‖radialWronskian g f w‖ ≤
      (‖g w‖ + ‖eulerDerivative g w‖) * (‖f w‖ + ‖eulerDerivative f w‖) := by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul]
  nlinarith only [mul_nonneg (norm_nonneg (g w)) (norm_nonneg (f w)),
    mul_nonneg (norm_nonneg (eulerDerivative g w)) (norm_nonneg (eulerDerivative f w))]

/-- The recessive Wronskian vanishes for a trial solution of polynomial growth. -/
private lemma tendsto_radialWronskian_zero_right (m : ℕ) {δ ν : ℝ} {z : ℂ} {f : ℂ → ℂ}
    (hRate : 2 * ((m : ℝ) + 2) ≤ kernelRate δ ν z)
    (hK : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 1 ≤ s →
      ‖scaledCylinder ν true ((s : ℂ) * z)‖ +
      ‖eulerDerivative (scaledCylinder ν true) ((s : ℂ) * z)‖ ≤ B * s ^ (1 - kernelRate δ ν z))
    (hf : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 1 ≤ s →
      ‖f ((s : ℂ) * z)‖ + ‖eulerDerivative f ((s : ℂ) * z)‖ ≤ M * s ^ (m + 1)) :
    Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν true) f ((s : ℂ) * z)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hKB⟩ := hK
  obtain ⟨M, _, hfM⟩ := hf
  let r := kernelRate δ ν z
  have hr : 0 < r - ((m : ℝ) + 2) := by
    dsimp only [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hzero : Tendsto (fun s : ℝ => (B * M) * s ^ (-(r - ((m : ℝ) + 2)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hr).const_mul (B * M)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  refine (norm_radialWronskian_le ((s : ℂ) * z)).trans ?_
  calc
    _ ≤ (B * s ^ (1 - r)) * (M * s ^ (m + 1)) :=
      mul_le_mul (hKB s hs) (hfM s hs) (by positivity) (by positivity)
    _ = _ := by
      rw [show -(r - ((m : ℝ) + 2)) = (1 - r) + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hs0, Real.rpow_natCast]
      ring

/-- The logarithmic Wronskian of the scaled modified cylinder functions equals one. -/
private lemma scaledCylinder_wronskian {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    scaledCylinder ν true z * eulerDerivative (scaledCylinder ν false) z -
      eulerDerivative (scaledCylinder ν true) z * scaledCylinder ν false z = 1 := by
  let w := (ν : ℂ) * z
  have hw := mul_mem_slitPlane_of_pos_re hν hz
  have h := wronskian_besselK_besselI (ν : ℂ) hw
  change besselK ν w * deriv (besselI ν) w - deriv (besselK ν) w * besselI ν w = 1 / w at h
  simp only [eulerDerivative_scaledCylinder, scaledCylinder, Bool.false_eq_true, ↓reduceIte]
  change besselK ν w * (w * deriv (besselI ν) w) - w * deriv (besselK ν) w * besselI ν w = 1
  rw [show ∀ a b c d : ℂ, a * (w * b) - w * c * d = w * (a * b - c * d) from
    fun a b c d => by ring, h, mul_one_div_cancel (slitPlane_ne_zero hw)]

/-- The Green integral inverts the forced equation when the endpoint Wronskians vanish. -/
private lemma greenIntegral_scaledOperator_eq {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re)
    {f : ℂ → ℂ} (hf : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w)
    (hL : IntervalIntegrable (lowerIntegrand ν z (scaledOperator ν f)) volume 0 1)
    (hU : IntegrableOn (upperIntegrand ν z (scaledOperator ν f)) (Ioi 1))
    (hleft : Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν false) f ((s : ℂ) * z))
      (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun s : ℝ => radialWronskian (scaledCylinder ν true) f ((s : ℂ) * z))
      atTop (𝓝 0)) :
    greenIntegral ν z (scaledOperator ν f) = f z := by
  let W (b : Bool) (s : ℝ) := radialWronskian (scaledCylinder ν b) f ((s : ℂ) * z)
  have hw (s : ℝ) (hs : 0 < s) : 0 < ((s : ℂ) * z).re := by
    simpa [mul_re] using mul_pos hs hz
  have hW (b : Bool) (s : ℝ) (hs : 0 < s) :
      HasDerivAt (W b) (scaledCylinder ν b ((s : ℂ) * z) *
        scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)) s :=
    hasDerivAt_radialWronskian hs (analyticAt_scaledCylinder hν b (hw s hs)) (hf _ (hw s hs))
      (scaledOperator_scaledCylinder hν b (hw s hs))
  have hl (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => upperWave ν z 1 * W false t)
        (lowerIntegrand ν z (scaledOperator ν f) s) s := by
    have H := (hW false s hs).const_mul (upperWave ν z 1)
    refine H.congr_deriv ?_
    change upperWave ν z 1 * (lowerWave ν z s * scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)) =
      upperWave ν z 1 * lowerWave ν z s * scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)
    ring
  have hu (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => lowerWave ν z 1 * W true t)
        (upperIntegrand ν z (scaledOperator ν f) s) s := by
    have H := (hW true s hs).const_mul (lowerWave ν z 1)
    refine H.congr_deriv ?_
    change lowerWave ν z 1 * (upperWave ν z s * scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)) =
      lowerWave ν z 1 * upperWave ν z s * scaledOperator ν f ((s : ℂ) * z) / (s : ℂ)
    ring
  have hl0 : Tendsto (fun t => upperWave ν z 1 * W false t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hleft.const_mul (upperWave ν z 1)
  have hu0 : Tendsto (fun t => lowerWave ν z 1 * W true t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hright.const_mul (lowerWave ν z 1)
  have hil := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun s hs => hl s hs.1) hL hl0
    ((hl 1 zero_lt_one).continuousAt.continuousWithinAt (s := Iio 1))
  have hiu := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hs => hu s (zero_lt_one.trans_le hs)) hU hu0
  rw [greenIntegral, hiu, hil, zero_sub, sub_zero, neg_neg]
  simp only [W, lowerWave, upperWave, ofReal_one, one_mul, radialWronskian,
    scaledCylinder, Bool.false_eq_true, ↓reduceIte]
  have H := scaledCylinder_wronskian hν hz
  simp only [scaledCylinder, Bool.false_eq_true, ↓reduceIte] at H
  linear_combination f z * H

end DLMF.Bessel.ForcedExpansion
