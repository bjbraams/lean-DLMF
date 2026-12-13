/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Integral.ConditionalLaplace
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.MeanValue
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Watson's lemma for Hankel loops

Olver, *Asymptotics and Special Functions*, Chapter 4, Theorem 5.1, pp. 120–121.
The integrand is supplied on the logarithmic plane, so the upper and lower banks
of the negative cut remain correlated. A fixed-radius circular arc and the
ordinary improper integral of the cut jump define the Hankel transform.
-/

public section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology Real Interval

noncomputable section

namespace Complex

/-- The normalized Hankel-loop Laplace transform of a logarithmic-plane
integrand `Q(w)=q(exp w)`, with circular radius `ρ`. The supplied `T` is the
ordinary Laplace transform of the shifted lower-bank-minus-upper-bank jump.
Olver, Chapter 4, §5.2 and Theorem 5.1. -/
@[expose] def hankelLaplaceTransform (Q : ℂ → ℂ) (ρ : ℝ) (T : ℂ → ℂ) (z : ℂ) : ℂ :=
  (exp (-z * ρ) * T z + ∫ θ : ℝ in -Real.pi..Real.pi,
    exp (z * ρ * exp (θ * I)) * Q ((Real.log ρ : ℂ) + θ * I) *
      (I * ρ * exp (θ * I))) / (2 * Real.pi * I)

/-- The cut-jump and circular-arc formula for the Hankel Laplace transform,
Olver, Chapter 4, §5.2. -/
theorem hankelLaplaceTransform_def (Q : ℂ → ℂ) (ρ : ℝ) (T : ℂ → ℂ) (z : ℂ) :
    hankelLaplaceTransform Q ρ T z =
      (exp (-z * ρ) * T z + ∫ θ : ℝ in -Real.pi..Real.pi,
        exp (z * ρ * exp (θ * I)) * Q ((Real.log ρ : ℂ) + θ * I) *
          (I * ρ * exp (θ * I))) / (2 * Real.pi * I) := rfl

end Complex

namespace Complex

private def hankelArc (Q : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℂ :=
  ∫ θ : ℝ in -π..π, exp (z * r * exp (θ * I)) * Q ((Real.log r : ℂ) + θ * I) *
    (I * r * exp (θ * I))

private def hankelJump (Q : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℂ :=
  exp (-z * r) *
    (Q ((Real.log r : ℂ) - π * I) - Q ((Real.log r : ℂ) + π * I))

private theorem continuousOn_hankelJump {Q : ℂ → ℂ} {z : ℂ} {r R : ℝ} (hr : 0 < r)
    (hQ : ContinuousOn Q {w : ℂ | w.re ≤ Real.log R ∧ |w.im| ≤ π}) :
    ContinuousOn (hankelJump Q z) (Icc r R) := by
  have hc : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Icc r R) :=
    continuous_ofReal.comp_continuousOn (fun t ht =>
      (Real.continuousAt_log (hr.trans_le ht.1).ne').continuousWithinAt)
  have hcLower := hc.sub (continuousOn_const (c := (π : ℂ) * I))
  have hcUpper := hc.add (continuousOn_const (c := (π : ℂ) * I))
  have hmapLower : MapsTo (fun t : ℝ => (Real.log t : ℂ) - π * I) (Icc r R)
      {w : ℂ | w.re ≤ Real.log R ∧ |w.im| ≤ π} := by
    intro t ht
    have hlog := Real.log_le_log (hr.trans_le ht.1) ht.2
    simpa [sub_re, mul_re, sub_im, mul_im, abs_of_nonneg Real.pi_pos.le] using hlog
  have hmapUpper : MapsTo (fun t : ℝ => (Real.log t : ℂ) + π * I) (Icc r R)
      {w : ℂ | w.re ≤ Real.log R ∧ |w.im| ≤ π} := by
    intro t ht
    have hlog := Real.log_le_log (hr.trans_le ht.1) ht.2
    simpa [add_re, mul_re, add_im, mul_im, abs_of_nonneg Real.pi_pos.le] using hlog
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-z * t))).continuousOn.mul
    ((hQ.comp hcLower hmapLower).sub (hQ.comp hcUpper hmapUpper))

private theorem hankelArc_sub_eq_integral_hankelJump {Q : ℂ → ℂ} {z : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hQ : AnalyticOnNhd ℂ Q {w : ℂ | w.re ≤ Real.log R ∧ |w.im| ≤ π}) :
    hankelArc Q z R - hankelArc Q z r = ∫ s in r..R, hankelJump Q z s := by
  have hR : 0 < R := hr.trans_le hrR
  have hlog : Real.log r ≤ Real.log R := Real.log_le_log hr hrR
  let a : ℂ := ⟨Real.log r, -π⟩
  let b : ℂ := ⟨Real.log R, π⟩
  let F (w : ℂ) := exp (z * exp w) * Q w * exp w
  have hC : ∀ w ∈ [[a.re, b.re]] ×ℂ [[a.im, b.im]], w ∈
      {w : ℂ | w.re ≤ Real.log R ∧ |w.im| ≤ π} := by
    intro w hw
    have hre : w.re ∈ Icc (Real.log r) (Real.log R) := by
      simpa only [a, b, uIcc_of_le hlog, mem_preimage] using hw.1
    have him : w.im ∈ Icc (-π) π := by
      simpa only [a, b, uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π), mem_preimage] using hw.2
    exact ⟨hre.2, abs_le.mpr him⟩
  have hF : DifferentiableOn ℂ F ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) := by
    intro w hw
    have hQ' := (hQ w (hC w hw)).differentiableAt
    have hd : DifferentiableAt ℂ (fun u : ℂ => exp (z * exp u)) w := by fun_prop
    exact ((hd.mul hQ').mul differentiableAt_exp).differentiableWithinAt
  have H := integral_boundary_rect_eq_zero_of_differentiableOn F a b hF
  dsimp only [a, b] at H
  simp only [ofReal_neg] at H
  have hArc (s : ℝ) (hs : 0 < s) :
      I • (∫ θ : ℝ in -π..π, F ((Real.log s : ℂ) + θ * I)) = hankelArc Q z s := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, hankelArc]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have he : exp ((Real.log s : ℂ) + (θ : ℂ) * I) = (s : ℂ) * exp (θ * I) := by
      rw [exp_add, ← ofReal_exp, Real.exp_log hs]
    dsimp only [F]
    rw [he, ← mul_assoc z]
    ring
  rw [hArc R hR, hArc r hr] at H
  have hcont (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
      ContinuousOn (fun x : ℝ => F ((x : ℂ) + (θ : ℂ) * I)) (uIcc (Real.log r) (Real.log R)) := by
    refine hF.continuousOn.comp ((continuous_ofReal.add continuous_const).continuousOn) ?_
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa only [a, b, mem_preimage, add_re, ofReal_re, mul_re, I_re, I_im,
        ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] using hx
    · simpa only [a, b, mem_preimage, uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π),
        add_im, mul_im, ofReal_im, ofReal_re, I_re, I_im, mul_one, zero_mul, add_zero, zero_add]
        using hθ
  have hπ : -π ≤ (π : ℝ) := by linarith [Real.pi_pos]
  have hl : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (-π : ℂ) * I)) volume
      (Real.log r) (Real.log R) := by
    simpa only [ofReal_neg] using (hcont (-π) (left_mem_Icc.mpr hπ)).intervalIntegrable
  rw [← intervalIntegral.integral_sub hl
    (hcont π (right_mem_Icc.mpr hπ)).intervalIntegrable] at H
  have hDiff (x : ℝ) : F ((x : ℂ) + (-π : ℂ) * I) - F ((x : ℂ) + π * I) =
      -(Real.exp x • hankelJump Q z (Real.exp x)) := by
    have hl : exp ((x : ℂ) - π * I) = - (Real.exp x : ℝ) := by
      rw [sub_eq_add_neg, exp_add, exp_neg_pi_mul_I, ← ofReal_exp]
      simp
    have hu : exp ((x : ℂ) + π * I) = - (Real.exp x : ℝ) := by
      rw [exp_add, exp_pi_mul_I, ← ofReal_exp]
      simp
    have he : z * (-(Real.exp x : ℂ)) = -z * (Real.exp x : ℂ) := by ring
    have heL : (x : ℂ) + (-π : ℂ) * I = (x : ℂ) - π * I := by ring
    rw [heL]
    simp only [F, hl, hu, he, hankelJump, Real.log_exp, Complex.real_smul]
    ring
  simp_rw [hDiff, intervalIntegral.integral_neg] at H
  have hch := intervalIntegral.integral_deriv_smul_comp'
    (f := Real.exp) (f' := Real.exp) (g := hankelJump Q z)
    (a := Real.log r) (b := Real.log R)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn ?_
  · simp only [Real.exp_log hr, Real.exp_log hR, Function.comp_apply] at hch
    rw [hch] at H
    linear_combination H
  · rw [uIcc_of_le hlog]
    refine (continuousOn_hankelJump hr hQ.continuousOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(Real.exp_log hr).symm ▸ Real.exp_le_exp.mpr hx.1,
      (Real.exp_log hR).symm ▸ Real.exp_le_exp.mpr hx.2⟩

private def hankelPower (α : ℂ) (w : ℂ) : ℂ := exp ((α - 1) * w)

private theorem analyticAt_hankelPower (α w : ℂ) : AnalyticAt ℂ (hankelPower α) w :=
  ((analyticAt_const.mul analyticAt_id).cexp : AnalyticAt ℂ (fun u : ℂ => exp ((α - 1) * u)) w)

private theorem hankelJump_power {r : ℝ} (hr : 0 < r) (z α : ℂ) :
    hankelJump (hankelPower α) z r = (2 * I * sin (π * α)) *
      (exp (-z * r) * (r : ℂ) ^ (α - 1)) := by
  have hlog : log (r : ℂ) = (Real.log r : ℂ) := (ofReal_log hr.le).symm
  have h1 : exp ((α - 1) * ((Real.log r : ℂ) - π * I)) =
      -((r : ℂ) ^ (α - 1)) * exp (-(π * α * I)) := by
    rw [show (α - 1) * ((Real.log r : ℂ) - π * I) =
      (Real.log r : ℂ) * (α - 1) - (π * α * I) + π * I by ring,
      exp_add, exp_pi_mul_I, exp_sub, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), hlog,
      exp_neg]
    ring
  have h2 : exp ((α - 1) * ((Real.log r : ℂ) + π * I)) =
      -((r : ℂ) ^ (α - 1)) * exp (π * α * I) := by
    rw [show (α - 1) * ((Real.log r : ℂ) + π * I) =
      (Real.log r : ℂ) * (α - 1) + (π * α * I) - π * I by ring,
      exp_sub, exp_pi_mul_I, exp_add, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), hlog]
    simp [div_neg, div_one]
  rw [hankelJump, hankelPower, hankelPower, h1, h2, Complex.sin,
    show -(π * α) * I = -(π * α * I) by ring]
  linear_combination -((r : ℂ) ^ (α - 1)) * exp (-z * r) *
    (exp (-(π * α * I)) - exp (π * α * I)) * I_sq

private theorem hankelArc_power_zero (z : ℂ) {r : ℝ} (hr : 0 < r) :
    hankelArc (hankelPower 0) z r = 2 * π * I := by
  let f (w : ℂ) := exp (z * w)
  have hf : Differentiable ℂ f := by fun_prop
  have h := hf.diffContOnCl.circleAverage (c := (0 : ℂ)) (R := r)
  rw [Real.circleAverage_eq_integral_add (-π)] at h
  have H := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun θ : ℝ => f (circleMap 0 r θ)) (-π)
  simp only [zero_add, show 2 * π + -π = π by ring] at H
  rw [H] at h
  have hF : f 0 = 1 := by simp [f]
  rw [hF] at h
  have hC : (∫ θ : ℝ in -π..π, exp (z * r * exp (θ * I))) = 2 * (π : ℂ) := by
    simp only [circleMap, zero_add, f, mul_assoc] at h ⊢
    rw [Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat] at h
    have hn : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
    simpa only [mul_one] using (inv_mul_eq_iff_eq_mul₀ hn).mp h
  have he (θ : ℝ) : exp (z * r * exp (θ * I)) *
      hankelPower 0 ((Real.log r : ℂ) + θ * I) * (I * r * exp (θ * I)) =
      I * exp (z * r * exp (θ * I)) := by
    simp only [hankelPower, zero_sub, neg_one_mul, exp_neg, exp_add, ← ofReal_exp, Real.exp_log hr]
    field_simp [ofReal_ne_zero.mpr hr.ne', exp_ne_zero]
  rw [hankelArc]
  simp_rw [he, intervalIntegral.integral_const_mul, hC]
  ring

private theorem integrableOn_exp_mul_rpow_Ioi_of_pos {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (β : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-d * t) * t ^ β) (Ioi r) := by
  by_cases hβ : 0 ≤ β
  · have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β)
      (by linarith : -1 < β) one_pos hd
    exact (by simpa only [Real.rpow_one, mul_comm, neg_mul] using H :
      IntegrableOn (fun t : ℝ => Real.exp (-d * t) * t ^ β) (Ioi 0)).mono_set
        (Ioi_subset_Ioi hr.le)
  · have H := (integrableOn_exp_mul_Ioi (show -d < 0 by linarith) r).mul_const (r ^ β)
    refine H.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Real.exp (-d * t) * t ^ β) (Ioi r) := by
        apply ContinuousOn.mul (by fun_prop)
        exact fun t ht => (Real.continuousAt_rpow_const t β
          (Or.inl (hr.trans ht).ne')).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact Eventually.of_forall fun t ht => by
        have ht0 : 0 < t := hr.trans ht
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr ht.le (le_of_not_ge hβ))
          (Real.exp_pos _).le

private theorem integrableOn_hankelJump_power {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 0 < z.re) (α : ℂ) : IntegrableOn (hankelJump (hankelPower α) z) (Ioi r) := by
  have H := (integrableOn_exp_mul_rpow_Ioi_of_pos hz hr (α.re - 1)).const_mul ‖2 * I * sin (π * α)‖
  refine H.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Ioi r) :=
      continuous_ofReal.comp_continuousOn (fun t ht =>
        (Real.continuousAt_log (hr.trans ht).ne').continuousWithinAt)
    have hQ : Continuous (hankelPower α) :=
      continuous_iff_continuousAt.mpr fun w => (analyticAt_hankelPower α w).continuousAt
    have hJ : ContinuousOn (hankelJump (hankelPower α) z) (Ioi r) := by
      exact (by fun_prop : Continuous (fun t : ℝ => exp (-z * t))).continuousOn.mul
        ((hQ.comp_continuousOn (hc.sub continuousOn_const)).sub
          (hQ.comp_continuousOn (hc.add continuousOn_const)))
    exact hJ.aestronglyMeasurable measurableSet_Ioi
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun t ht => by
      have ht0 : 0 < t := hr.trans ht
      simp only [hankelJump_power ht0, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht0,
        mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, sub_re]
      exact le_rfl

private def hankelPowerIntegral (α z : ℂ) (r : ℝ) : ℂ :=
  hankelArc (hankelPower α) z r + ∫ t in Ioi r, hankelJump (hankelPower α) z t

private theorem hankelPowerIntegral_eq_of_le {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {z : ℂ} (hz : 0 < z.re) (α : ℂ) :
    hankelPowerIntegral α z r = hankelPowerIntegral α z R := by
  have ha := hankelArc_sub_eq_integral_hankelJump (z := z) hr hrR
    (fun w _ => analyticAt_hankelPower α w)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_hankelJump_power hr hz α) hrR] at ha
  unfold hankelPowerIntegral
  linear_combination -ha

private theorem tendsto_hankelArc_power_zero {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    Tendsto (hankelArc (hankelPower α) z) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ => r ^ α.re) (𝓝[>] 0) (𝓝 0) := by
    have H := (Real.continuousAt_rpow_const 0 α.re (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at H
    exact H.mono_left nhdsWithin_le_nhds
  let B := (2 * π) * (Real.exp ‖z‖ * Real.exp (|α.im| * π))
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hpow.const_mul B)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hl : -π ≤ (π : ℝ) := by linarith [Real.pi_pos]
  unfold hankelArc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (Real.exp ‖z‖ *
    Real.exp (|α.im| * π)) * r ^ α.re) (fun θ hθ => ?_)).trans_eq ?_
  · have hθ' : |θ| ≤ π := by
      rw [uIoc_of_le hl] at hθ
      exact abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have hnorm : ‖exp ((θ : ℂ) * I)‖ = 1 := by simp [norm_exp, mul_re]
    have h1 : ‖exp (z * r * exp ((θ : ℂ) * I))‖ ≤ Real.exp ‖z‖ := by
      rw [norm_exp, Real.exp_le_exp]
      refine (Complex.re_le_norm _).trans ?_
      simpa only [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le, hnorm, mul_one] using
        mul_le_of_le_one_right (norm_nonneg z) hr.2.le
    have h2 : ‖hankelPower α ((Real.log r : ℂ) + (θ : ℂ) * I)‖ ≤
        Real.exp (|α.im| * π) * r ^ (α.re - 1) := by
      have htheta : -(α.im * θ) ≤ |α.im| * π := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hθ' (abs_nonneg _)
      have he : ((α - 1) * ((Real.log r : ℂ) + (θ : ℂ) * I)).re =
          -(α.im * θ) + Real.log r * (α.re - 1) := by
        simp [mul_re, add_re, add_im, mul_im, sub_re, sub_im]
        ring
      rw [hankelPower, norm_exp, he, Real.exp_add, ← Real.rpow_def_of_pos hr.1]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htheta) (Real.rpow_nonneg hr.1.le _)
    have h3 : ‖I * (r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by
      simp only [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hr.1.le, hnorm, one_mul, mul_one]
    rw [norm_mul, norm_mul, h3]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le) hr.1.le |>.trans_eq ?_
    have he : r ^ (α.re - 1) * r = r ^ α.re := by
      rw [← Real.rpow_add_one hr.1.ne', sub_add_cancel]
    calc
      _ = (Real.exp ‖z‖ * Real.exp (|α.im| * π)) * (r ^ (α.re - 1) * r) := by ring
      _ = _ := by rw [he]
  · have he : |π - -π| = 2 * π := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      ring
    rw [he]
    dsimp [B]
    ring

private theorem integrableOn_hankelJump_power_zero {z α : ℂ}
    (hz : 0 < z.re) (hα : 0 < α.re) :
    IntegrableOn (hankelJump (hankelPower α) z) (Ioi 0) := by
  have H := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α.re - 1)
    (by linarith : -1 < α.re - 1) one_pos hz).const_mul ‖2 * I * sin (π * α)‖
  refine H.mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by
      unfold hankelJump hankelPower
      fun_prop)
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun t ht => by
      have ht0 : 0 < t := ht
      simp only [hankelJump_power ht0, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht0,
        mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, sub_re,
        Real.rpow_one, mul_comm, mul_left_comm, mul_assoc]
      exact le_rfl

private theorem hankelPowerIntegral_of_re_pos {z α : ℂ} {r : ℝ}
    (hz : 0 < z.re) (hα : 0 < α.re) (hr : 0 < r) :
    hankelPowerIntegral α z r = 2 * π * I * (z ^ (-α) / Gamma (1 - α)) := by
  have hi := integrableOn_hankelJump_power_zero hz hα
  have hL := (tendsto_hankelArc_power_zero hα z).add
    (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self)
  simp only [zero_add] at hL
  have hEq : (fun t => hankelPowerIntegral α z t) =ᶠ[𝓝[>] 0]
      (fun _ => hankelPowerIntegral α z r) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact hankelPowerIntegral_eq_of_le ht.1 ht.2.le hz α
  have hnorm := tendsto_nhds_unique (hL.congr' hEq) tendsto_const_nhds
  rw [← hnorm]
  have he : (∫ t in Ioi (0 : ℝ), hankelJump (hankelPower α) z t) =
      (2 * I * sin (π * α)) * (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α - 1) * exp (-(z * t))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [hankelJump_power ht, neg_mul, mul_comm (exp _)]
  rw [he, integral_cpow_mul_cexp_neg_mul_Ioi hα hz]
  have hn : Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have H := Gamma_mul_Gamma_one_sub α
  have hval : sin (π * α) * Gamma α = π / Gamma (1 - α) := by
    by_cases h : sin (π * α) = 0
    · have hG : Gamma (1 - α) = 0 := by
        rw [h, div_zero, mul_eq_zero] at H
        exact H.resolve_left hn
      simp [h, hG]
    · have hG : Gamma (1 - α) ≠ 0 := by
        intro h1
        rw [h1, mul_zero, eq_comm, div_eq_zero_iff] at H
        exact H.elim (ofReal_ne_zero.mpr Real.pi_ne_zero) h
      field_simp [hG]
      have h1 := (eq_div_iff h).mp H
      linear_combination h1
  calc
    _ = 2 * I * z ^ (-α) * (sin (π * α) * Gamma α) := by ring
    _ = _ := by rw [hval]; ring

private theorem tendsto_hankelJump_power_atTop {z : ℂ} (hz : 0 < z.re) (α : ℂ) :
    Tendsto (hankelJump (hankelPower α) z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α.re - 1) z.re hz).const_mul
    ‖2 * I * sin (π * α)‖
  simp only [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [hankelJump_power ht, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht,
    mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, sub_re, mul_comm]

private theorem hankelPower_succ (α w : ℂ) :
    hankelPower (α + 1) w = exp w * hankelPower α w := by
  rw [hankelPower, hankelPower, ← exp_add]
  congr 1
  ring

private theorem hasDerivAt_hankelPower_succ (α w : ℂ) :
    HasDerivAt (hankelPower (α + 1)) (α * hankelPower (α + 1) w) w := by
  have H := ((hasDerivAt_id w).const_mul α).cexp
  change HasDerivAt (fun t => exp ((α + 1 - 1) * t)) _ w
  simpa only [hankelPower, add_sub_cancel_right, id_eq, mul_one, mul_comm] using H

private theorem hankelPowerIntegral_succ {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 0 < z.re) (α : ℂ) :
    z * hankelPowerIntegral (α + 1) z r + α * hankelPowerIntegral α z r = 0 := by
  let J := hankelJump (hankelPower (α + 1)) z
  let j := hankelJump (hankelPower α) z
  have hJ (t : ℝ) (ht : 0 < t) : HasDerivAt J (-z * J t - α * j t) t := by
    let W (b : ℂ) (u : ℝ) := (Real.log u : ℂ) + b
    have dW (b : ℂ) : HasDerivAt (W b) ((t : ℂ)⁻¹) t := by
      simpa only [ofReal_inv] using ((Real.hasDerivAt_log ht.ne').ofReal_comp).add_const b
    have d (b : ℂ) : HasDerivAt (fun u => hankelPower (α + 1) (W b u))
        (α * hankelPower (α + 1) (W b t) * (t : ℂ)⁻¹) t := by
      exact (hasDerivAt_hankelPower_succ α (W b t)).comp t (dW b)
    have hExp : HasDerivAt (fun u : ℝ => exp (-z * u))
        (exp (-z * t) * -z) t := by
      simpa only [ofRealCLM_apply, ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t) |>.const_mul (-z)).cexp
    have hF := hExp.mul ((d (-(π * I))).sub (d (π * I)))
    have hL : exp (W (-(π * I)) t) = -(t : ℂ) := by
      dsimp only [W]
      rw [exp_add, exp_neg_pi_mul_I, ← ofReal_exp, Real.exp_log ht, mul_neg_one]
    have hU : exp (W (π * I) t) = -(t : ℂ) := by
      dsimp only [W]
      rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log ht, mul_neg_one]
    change HasDerivAt J _ t at hF
    convert hF using 1
    have hlJ : (t : ℂ)⁻¹ * hankelPower (α + 1) (W (-(π * I)) t) =
        -(hankelPower α (W (-(π * I)) t)) := by
      rw [hankelPower_succ, hL, ← mul_assoc, mul_neg, inv_mul_cancel₀ (ofReal_ne_zero.mpr ht.ne'),
        neg_one_mul]
    have huJ : (t : ℂ)⁻¹ * hankelPower (α + 1) (W (π * I) t) =
        -(hankelPower α (W (π * I) t)) := by
      rw [hankelPower_succ, hU, ← mul_assoc, mul_neg, inv_mul_cancel₀ (ofReal_ne_zero.mpr ht.ne'),
        neg_one_mul]
    simp only [Pi.sub_apply, J, j, hankelJump, W, sub_eq_add_neg] at hlJ huJ ⊢
    linear_combination -α * exp (-z * t) * hlJ + α * exp (-z * t) * huJ
  have hJi := integrableOn_hankelJump_power hr hz (α + 1)
  have hji := integrableOn_hankelJump_power hr hz α
  have hTail := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hJ t (hr.trans_le ht)) ((hJi.const_mul (-z)).sub (hji.const_mul α))
    (tendsto_hankelJump_power_atTop hz (α + 1))
  rw [zero_sub, integral_sub (hJi.const_mul (-z)) (hji.const_mul α), integral_const_mul,
    integral_const_mul] at hTail
  let W (t : ℝ) := (Real.log r : ℂ) + t * I
  let F (t : ℝ) := exp (z * exp (W t)) * hankelPower (α + 1) (W t)
  let A (β : ℂ) (t : ℝ) := exp (z * exp (W t)) * hankelPower β (W t) * (I * exp (W t))
  have hA (β : ℂ) : (∫ t in -π..π, A β t) = hankelArc (hankelPower β) z r := by
    unfold hankelArc
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : exp (W t) = (r : ℂ) * exp (t * I) := by
      dsimp only [W]
      rw [exp_add, ← ofReal_exp, Real.exp_log hr]
    simp only [A, he, mul_assoc]
    rfl
  have hF (t : ℝ) : HasDerivAt F (z * A (α + 1) t + α * A α t) t := by
    have hW : HasDerivAt W I t := by
      simpa only [Complex.ofRealCLM_apply, ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (Real.log r : ℂ)
    have h1 := (hW.cexp.const_mul z).cexp
    have h2 := (hasDerivAt_hankelPower_succ α (W t)).comp t hW
    have H := h1.mul h2
    change HasDerivAt F _ t at H
    convert H using 1
    dsimp only [A]
    simp only [Function.comp_apply, hankelPower_succ α]
    ring
  have hAc (β : ℂ) : Continuous (A β) := by unfold A W hankelPower; fun_prop
  have hInt : IntervalIntegrable (fun t => z * A (α + 1) t + α * A α t) volume (-π) π :=
    (((hAc (α + 1)).const_mul z).add ((hAc α).const_mul α)).intervalIntegrable _ _
  have hArc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hInt
  rw [intervalIntegral.integral_add ((hAc (α + 1)).const_mul z |>.intervalIntegrable _ _)
    ((hAc α).const_mul α |>.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hA, hA] at hArc
  have hEnd : F π - F (-π) = -J r := by
    have h1 : exp (W π) = -(r : ℂ) := by
      dsimp only [W]
      rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log hr, mul_neg_one]
    have h2 : exp (W (-π)) = -(r : ℂ) := by
      dsimp only [W]
      rw [ofReal_neg, exp_add, neg_mul, exp_neg_pi_mul_I, ← ofReal_exp, Real.exp_log hr,
        mul_neg_one]
    change exp (z * exp (W π)) * hankelPower (α + 1) (W π) -
      exp (z * exp (W (-π))) * hankelPower (α + 1) (W (-π)) = -J r
    rw [h1, h2]
    simp only [W, J, hankelJump, ofReal_neg, sub_eq_add_neg, neg_mul, mul_neg]
    ring
  rw [hEnd] at hArc
  unfold hankelPowerIntegral
  change z * (hankelArc (hankelPower (α + 1)) z r + ∫ t in Ioi r, J t) +
    α * (hankelArc (hankelPower α) z r + ∫ t in Ioi r, j t) = 0
  linear_combination hArc - hTail

private theorem hankelPowerIntegral_zero {r : ℝ} (hr : 0 < r) (z : ℂ) :
    hankelPowerIntegral 0 z r = 2 * π * I * (z ^ (-(0 : ℂ)) / Gamma (1 - 0)) := by
  have he : (∫ t in Ioi r, hankelJump (hankelPower 0) z t) = 0 := by
    calc
      _ = ∫ _ in Ioi r, (0 : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        rw [hankelJump_power (hr.trans ht), mul_zero, sin_zero, mul_zero, zero_mul]
      _ = 0 := by simp
  simp [hankelPowerIntegral, hankelArc_power_zero z hr, he]

private theorem hankelPowerIntegral_eq_gamma {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re)
    (α : ℂ) : hankelPowerIntegral α z r = 2 * π * I * (z ^ (-α) / Gamma (1 - α)) := by
  have hz0 : z ≠ 0 := fun h => hz.ne' (by simp [h])
  have hrec (β : ℂ) :
      z * (2 * π * I * (z ^ (-(β + 1)) / Gamma (1 - (β + 1)))) +
        β * (2 * π * I * (z ^ (-β) / Gamma (1 - β))) = 0 := by
    have hg := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-β)
    rw [show 1 - (β + 1) = -β by ring, show -(β + 1) = -β + -1 by ring,
      cpow_add _ _ hz0, cpow_neg_one]
    simp only [div_eq_mul_inv]
    rw [hg, show -β + 1 = 1 - β by ring]
    field_simp [hz0]
    ring
  -- Lower the power from the right half-plane, using the circle mean at power zero.
  have hprove (n : ℕ) (β : ℂ) (hb : 0 < β.re + n) :
      hankelPowerIntegral β z r = 2 * π * I * (z ^ (-β) / Gamma (1 - β)) := by
    induction n generalizing β with
    | zero =>
      exact hankelPowerIntegral_of_re_pos hz (by simpa using hb) hr
    | succ n ih =>
      by_cases h : β = 0
      · subst β
        exact hankelPowerIntegral_zero hr z
      · have hb1 : 0 < (β + 1).re + n := by push_cast at hb; simp only [add_re, one_re]; linarith
        have hI := hankelPowerIntegral_succ hr hz β
        rw [ih (β + 1) hb1] at hI
        apply mul_left_cancel₀ h
        linear_combination hI - hrec β
  obtain ⟨n, hn⟩ := exists_nat_gt (-α.re)
  exact hprove n α (by linarith)

private theorem norm_hankelArc_le_of_norm_le {Q : ℂ → ℂ} {z : ℂ} {r B : ℝ}
    (hr : 0 < r)
    (hQ : ∀ θ : ℝ, |θ| ≤ π → ‖Q ((Real.log r : ℂ) + θ * I)‖ ≤ B) :
    ‖hankelArc Q z r‖ ≤ (2 * π) * Real.exp (‖z‖ * r) * B * r := by
  let C := Real.exp (‖z‖ * r) * B * r
  have hπ : -π ≤ (π : ℝ) := by linarith [Real.pi_pos]
  unfold hankelArc
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun θ hθ => ?_)).trans_eq ?_
  · rw [uIoc_of_le hπ] at hθ
    have ha : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    have hf : ‖exp ((θ : ℂ) * I)‖ = 1 := by simp [norm_exp, mul_re]
    have hb : ‖exp (z * r * exp ((θ : ℂ) * I))‖ ≤ Real.exp (‖z‖ * r) := by
      rw [norm_exp, Real.exp_le_exp]
      simpa only [norm_mul, hf, norm_real, Real.norm_of_nonneg hr.le, mul_one] using
        (Complex.re_le_norm (z * r * exp ((θ : ℂ) * I)))
    have hd : ‖I * (r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by
      simp only [norm_mul, hf, norm_I, norm_real, Real.norm_of_nonneg hr.le, one_mul, mul_one]
    rw [norm_mul, norm_mul, hd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hb (hQ θ ha) (norm_nonneg _)
      (Real.exp_pos _).le) hr.le
  · rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ π - -π)]
    dsimp [C]
    ring

private theorem integral_exp_neg_mul_rpow_from_inv_le {κ x R : ℝ}
    (hκ : 0 < κ) (hx : 0 < x) (hR : x⁻¹ ≤ R) (β : ℝ) :
    (∫ t in x⁻¹..R, Real.exp (-κ * x * t) * t ^ (β - 1)) ≤
      x ^ (-β) * (∫ t in Ioi (1 : ℝ), Real.exp (-κ * t) * t ^ (β - 1)) := by
  let f (t : ℝ) := Real.exp (-κ * t) * t ^ (β - 1)
  have he : (∫ t in x⁻¹..R, Real.exp (-κ * x * t) * t ^ (β - 1)) =
      x ^ (1 - β) * ∫ t in x⁻¹..R, f (x * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR] at ht
    have ht0 : 0 < t := (inv_pos.mpr hx).trans_le ht.1
    have hpow : x ^ (1 - β) * x ^ (β - 1) = 1 := by
      rw [← Real.rpow_add hx, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
    change Real.exp (-κ * x * t) * t ^ (β - 1) = x ^ (1 - β) * f (x * t)
    rw [show -κ * x * t = -κ * (x * t) by ring]
    simp only [f, Real.mul_rpow hx.le ht0.le]
    linear_combination -(Real.exp (-κ * (x * t)) * t ^ (β - 1)) * hpow
  rw [he, intervalIntegral.integral_comp_mul_left f hx.ne', smul_eq_mul, mul_inv_cancel₀ hx.ne']
  have hpow : x ^ (1 - β) * x⁻¹ = x ^ (-β) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1
    ring
  rw [← mul_assoc, hpow]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
  rw [intervalIntegral.integral_of_le]
  · have hf := integrableOn_exp_mul_rpow_Ioi_of_pos hκ (show (0 : ℝ) < 1 by norm_num) (β - 1)
    refine setIntegral_mono_set hf ?_ (Eventually.of_forall fun t ht => ht.1)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun t ht => mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (show 0 ≤ t from by linarith [show 1 < t from ht]) _)
  · calc
      (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hx.le

private theorem exists_uniform_norm_improperLaplace_le {q : ℝ → ℂ} {c κ : ℝ}
    (hκ : 0 < κ) {S : Finset ℝ} {P : ℂ → ℝ → ℂ} {T : ℂ → ℂ}
    (hT : ∀ z : ℂ, c < z.re →
      IsImproperLaplacePrimitive q z S (P z) ∧ Tendsto (P z) atTop (𝓝 (T z))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → κ * ‖z‖ ≤ z.re → ‖T z‖ ≤ B := by
  let a := max 1 (c + 1)
  let z₀ : ℂ := a
  have ha : 0 < a := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  have hc : c < z₀.re := by
    rw [show z₀.re = a from ofReal_re _]
    exact (by linarith : c < c + 1).trans_le (le_max_right _ _)
  obtain ⟨hP, hL⟩ := hT z₀ hc
  obtain ⟨C, hC, hBound⟩ := exists_norm_limit_le_div_of_isImproperLaplacePrimitive hP hL
  refine ⟨4 * C / κ, by positivity, max a (2 * a / κ), ?_⟩
  intro z hz hRe
  have hza : a ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzk : 2 * a ≤ κ * ‖z‖ := by
    have H := (div_le_iff₀ hκ).mp ((le_max_right a (2 * a / κ)).trans hz)
    linarith
  have hzr : z₀.re < z.re := by
    rw [show z₀.re = a from ofReal_re _]
    linarith
  have hd : κ * ‖z‖ / 2 ≤ z.re - z₀.re := by
    rw [show z₀.re = a from ofReal_re _]
    linarith
  have hnorm : ‖z - z₀‖ ≤ 2 * ‖z‖ := by
    have H := norm_sub_le z z₀
    have hza' : ‖z₀‖ = a := by simp [z₀, abs_of_nonneg ha.le]
    rw [hza'] at H
    linarith
  have H := hBound hzr (hT z (hc.trans hzr)).1 (hT z (hc.trans hzr)).2
  have hnormz : 0 < ‖z‖ := ha.trans_le hza
  refine H.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC)
    (sub_nonneg.mpr hzr.le)).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < κ * ‖z‖ / 2) hd).trans_eq ?_))
  field_simp [hnormz.ne', hκ.ne']
  ring

set_option maxHeartbeats 1300000 in
private theorem isBigO_hankelLaplaceTransform_of_cutoff_bound {Q : ℂ → ℂ} {T : ℂ → ℂ}
    {ρ c κ β : ℝ} {S : Finset ℝ} {P : ℂ → ℝ → ℂ}
    (hκ : 0 < κ)
    (hQa : AnalyticOnNhd ℂ Q {w : ℂ | w.re ≤ Real.log ρ ∧ |w.im| ≤ π})
    (hT : ∀ z : ℂ, c < z.re →
      IsImproperLaplacePrimitive
        (fun t => Q ((Real.log (ρ + t) : ℂ) - π * I) -
          Q ((Real.log (ρ + t) : ℂ) + π * I)) z S (P z) ∧
        Tendsto (P z) atTop (𝓝 (T z)))
    (hQ : ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧ R ≤ ρ ∧
      ∀ r ∈ Ioc 0 R, ∀ θ : ℝ, |θ| ≤ π →
        ‖Q ((Real.log r : ℂ) + θ * I)‖ ≤ A * r ^ (β - 1)) :
    hankelLaplaceTransform Q ρ T =O[comap (fun z : ℂ => ‖z‖) atTop ⊓
      𝓟 {z : ℂ | κ * ‖z‖ ≤ z.re}] fun z => ‖z‖ ^ (-β) := by
  obtain ⟨A, R, hA, hR, hRρ, hLocal⟩ := hQ
  -- Use the local power bound up to R and the conditional primitive on the distant banks.
  obtain ⟨B, _, L, hLT⟩ := exists_uniform_norm_improperLaplace_le hκ hT
  let M := ∫ t in Ioi (1 : ℝ), Real.exp (-κ * t) * t ^ (β - 1)
  have hcontFar := continuousOn_hankelJump (z := 0) hR hQa.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcontFar).isBounded.exists_norm_le
  let C' := max C 0
  have hfarBound (t : ℝ) (ht : t ∈ Icc R ρ) : ‖hankelJump Q 0 t‖ ≤ C' :=
    (hC (hankelJump Q 0 t) (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hdecay : ∀ᶠ x : ℝ in atTop, Real.exp (-κ * R * x) ≤ x ^ (-β) := by
    have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β (κ * R) (mul_pos hκ hR)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [H, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    change x ^ β * Real.exp (-(κ * R) * x) < 1 at hx
    have he : x ^ β * x ^ (-β) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    apply le_of_lt
    apply (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hx0 β)).mp
    rw [he, show -κ * R * x = -(κ * R) * x by ring]
    exact hx
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp hdecay
  let l := comap (fun z : ℂ => ‖z‖) atTop ⊓
    𝓟 {z : ℂ | κ * ‖z‖ ≤ z.re}
  have hEvent : ∀ᶠ z : ℂ in l,
      L ≤ ‖z‖ ∧ r₁ ≤ ‖z‖ ∧ R⁻¹ ≤ ‖z‖ ∧ κ * ‖z‖ ≤ z.re := by
    have hL : ∀ᶠ z : ℂ in l, max (max L r₁) R⁻¹ ≤ ‖z‖ :=
      (tendsto_comap.eventually (eventually_ge_atTop _)).filter_mono inf_le_left
    have hS : ∀ᶠ z : ℂ in l, κ * ‖z‖ ≤ z.re :=
      (eventually_principal.mpr (fun z hz => hz)).filter_mono inf_le_right
    filter_upwards [hL, hS] with z hz hRe
    exact ⟨(le_max_left L r₁).trans ((le_max_left _ _).trans hz),
      (le_max_right L r₁).trans ((le_max_left _ _).trans hz), (le_max_right _ _).trans hz, hRe⟩
  let D := 2 * π * Real.exp 1 * A + 2 * A * M + C' * (ρ - R) + B
  refine IsBigO.of_bound (D / ‖(2 * π * I : ℂ)‖) ?_
  filter_upwards [hEvent] with z hz
  let x := ‖z‖
  -- The small circle has radius 1/‖z‖ so that the exponential stays bounded there.
  let r := x⁻¹
  have hx : 0 < x := (inv_pos.mpr hR).trans_le hz.2.2.1
  have hr : 0 < r := inv_pos.mpr hx
  have hrR : r ≤ R := inv_le_comm₀ hx hR |>.mpr hz.2.2.1
  have hrρ : r ≤ ρ := hrR.trans hRρ
  have hRe : κ * x ≤ z.re := hz.2.2.2
  have hRez : 0 < z.re := (mul_pos hκ hx).trans_le hRe
  have hScale : r ^ β = x ^ (-β) := by
    dsimp only [r]
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hAarc : ‖hankelArc Q z r‖ ≤ (2 * π * Real.exp 1 * A) * x ^ (-β) := by
    have hArc := norm_hankelArc_le_of_norm_le (z := z) hr (hLocal r ⟨hr, hrR⟩)
    have hxr : ‖z‖ * r = 1 := mul_inv_cancel₀ hx.ne'
    rw [hxr] at hArc
    refine hArc.trans_eq ?_
    have he : r ^ (β - 1) * r = r ^ β := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [← hScale, ← he]
    ring
  have hdec : Real.exp (-κ * R * x) ≤ x ^ (-β) := hr₁ x hz.2.1
  have hBoundExp (t : ℝ) (ht : R ≤ t) : Real.exp (-z.re * t) ≤ x ^ (-β) := by
    refine (Real.exp_le_exp.mpr ?_).trans hdec
    have H := mul_le_mul hRe ht hR.le hRez.le
    nlinarith
  have hfar : ‖∫ t in R..ρ, hankelJump Q z t‖ ≤ C' * (ρ - R) * x ^ (-β) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C' * x ^ (-β))
      (fun t ht => ?_)).trans_eq ?_
    · rw [uIoc_of_le hRρ] at ht
      have he : hankelJump Q z t = exp (-z * t) * hankelJump Q 0 t := by simp [hankelJump]
      rw [he, norm_mul, norm_exp]
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact (mul_le_mul (hBoundExp t ht.1.le) (hfarBound t ⟨ht.1.le, ht.2⟩)
        (norm_nonneg _) (Real.rpow_nonneg hx.le _)).trans_eq (mul_comm _ _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hRρ)]
      ring
  have htail : ‖exp (-z * ρ) * T z‖ ≤ B * x ^ (-β) := by
    rw [norm_mul, norm_exp]
    simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul (hBoundExp ρ hRρ) (hLT z hz.1 hRe) (norm_nonneg _)
      (Real.rpow_nonneg hx.le _)).trans_eq (mul_comm _ _)
  have hnear : ‖∫ t in r..R, hankelJump Q z t‖ ≤ 2 * A * M * x ^ (-β) := by
    let G (t : ℝ) := Real.exp (-κ * x * t) * t ^ (β - 1)
    have hGc : ContinuousOn G (Icc r R) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      exact fun t ht => (Real.continuousAt_rpow_const t (β - 1)
        (Or.inl (hr.trans_le ht.1).ne')).continuousWithinAt
    have hGi : IntervalIntegrable (fun t => 2 * A * G t) volume r R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrR]
      exact (hGc.const_mul (2 * A)).integrableOn_Icc
    refine (intervalIntegral.norm_integral_le_of_norm_le hrR ?_ hGi).trans ?_
    · exact Eventually.of_forall fun t ht => by
        dsimp only [G, hankelJump]
        rw [norm_mul, norm_exp]
        simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
        have h0 : 0 < t := hr.trans ht.1
        have h1 := hLocal t ⟨h0, ht.2⟩ (-π) (by simp [abs_of_nonneg Real.pi_pos.le])
        have h2 := hLocal t ⟨h0, ht.2⟩ π (abs_of_nonneg Real.pi_pos.le).le
        have hz1 : Real.exp (-z.re * t) ≤ Real.exp (-κ * x * t) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hRe h0.le])
        have hQ' : ‖Q ((Real.log t : ℂ) - π * I) - Q ((Real.log t : ℂ) + π * I)‖ ≤
            2 * A * t ^ (β - 1) := by
          refine (norm_sub_le _ _).trans ?_
          have h1' : ‖Q ((Real.log t : ℂ) - π * I)‖ ≤ A * t ^ (β - 1) := by
            simpa only [sub_eq_add_neg, ofReal_neg, neg_mul] using h1
          linarith
        exact (mul_le_mul hz1 hQ' (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_rpow_from_inv_le hκ hx hrR β)
        (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hArc := hankelArc_sub_eq_integral_hankelJump hr hrρ hQa (z := z)
  have hfun (u v : ℝ) (hru : r ≤ u) (huv : u ≤ v) (hv : v ≤ ρ) :
      IntervalIntegrable (hankelJump Q z) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact ((continuousOn_hankelJump hr hQa.continuousOn).mono
      (Icc_subset_Icc hru hv)).integrableOn_Icc
  have hsum : (∫ t in r..ρ, hankelJump Q z t) =
      (∫ t in r..R, hankelJump Q z t) + ∫ t in R..ρ, hankelJump Q z t :=
    (intervalIntegral.integral_add_adjacent_intervals (hfun r R le_rfl hrR hRρ)
      (hfun R ρ hrR hRρ le_rfl)).symm
  have hsplit : exp (-z * ρ) * T z + hankelArc Q z ρ =
      exp (-z * ρ) * T z + (∫ t in R..ρ, hankelJump Q z t) +
        (∫ t in r..R, hankelJump Q z t) + hankelArc Q z r := by
    rw [hsum] at hArc
    linear_combination hArc
  change ‖hankelLaplaceTransform Q ρ T z‖ ≤ D / ‖(2 * π * I : ℂ)‖ * ‖x ^ (-β)‖
  rw [hankelLaplaceTransform_def,
    show (∫ θ : ℝ in -π..π, exp (z * ρ * exp (θ * I)) * Q ((Real.log ρ : ℂ) + θ * I) *
      (I * ρ * exp (θ * I))) = hankelArc Q z ρ from rfl, hsplit, norm_div,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add htail hfar)) hnear))
    hAarc) |>.trans_eq ?_
  dsimp only [D]
  ring

private def hankelPowerTail (ρ : ℝ) (α z : ℂ) : ℂ :=
  exp (z * ρ) * ∫ t in Ioi ρ, hankelJump (hankelPower α) z t

private theorem hankelLaplaceTransform_power_eq {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re)
    (α : ℂ) :
    hankelLaplaceTransform (hankelPower α) ρ (hankelPowerTail ρ α) z =
      z ^ (-α) / Gamma (1 - α) := by
  have he : exp (-z * ρ) * exp (z * ρ) = 1 := by rw [← exp_add]; simp
  unfold hankelLaplaceTransform hankelPowerTail
  rw [← mul_assoc, he, one_mul]
  change ((∫ t in Ioi ρ, hankelJump (hankelPower α) z t) + hankelArc (hankelPower α) z ρ) /
    (2 * π * I) = _
  rw [add_comm, ← hankelPowerIntegral, hankelPowerIntegral_eq_gamma hρ hz]
  have hD : (2 * π * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  field_simp [hD]

private theorem exists_improperLaplace_hankelPower {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re)
    (α : ℂ) (S : Finset ℝ) :
    ∃ P : ℝ → ℂ, IsImproperLaplacePrimitive
      (fun t => hankelPower α ((Real.log (ρ + t) : ℂ) - π * I) -
        hankelPower α ((Real.log (ρ + t) : ℂ) + π * I)) z S P ∧
      Tendsto P atTop (𝓝 (hankelPowerTail ρ α z)) := by
  let q (t : ℝ) := hankelPower α ((Real.log (ρ + t) : ℂ) - π * I) -
    hankelPower α ((Real.log (ρ + t) : ℂ) + π * I)
  let J := hankelJump (hankelPower α) z
  have hQ : Continuous (hankelPower α) :=
    continuous_iff_continuousAt.mpr fun w => (analyticAt_hankelPower α w).continuousAt
  have hq (t : ℝ) (ht : 0 < t) : ContinuousAt q t := by
    have H := (Real.continuousAt_log (add_pos hρ ht).ne').comp
      (continuous_const.add continuous_id).continuousAt
    have hc := continuous_ofReal.continuousAt.comp H
    exact (hQ.continuousAt.comp (hc.sub continuousAt_const)).sub
      (hQ.continuousAt.comp (hc.add continuousAt_const))
  have hshift := measurePreserving_add_right (volume : Measure ℝ) ρ
  have hEmb := (MeasurableEquiv.addRight ρ).measurableEmbedding
  have hPre : (fun t : ℝ => t + ρ) ⁻¹' Ioi ρ = Ioi 0 := by ext t; simp
  have he (t : ℝ) : exp (z * ρ) * J (t + ρ) = exp (-z * t) * q t := by
    unfold J hankelJump q
    rw [← mul_assoc, ← exp_add, add_comm t ρ]
    congr 2
    push_cast
    ring
  have hi := (hshift.integrableOn_comp_preimage hEmb (f := J) (s := Ioi ρ))
  rw [hPre] at hi
  have hI : IntegrableOn (fun t : ℝ => exp (-z * t) * q t) (Ioi 0) := by
    have H : IntegrableOn (fun t : ℝ => exp (z * ρ) * J (t + ρ)) (Ioi 0) :=
      (hi.mpr (integrableOn_hankelJump_power hρ hz α)).const_mul (exp (z * ρ))
    exact H.congr_fun (fun t _ => he t) measurableSet_Ioi
  obtain ⟨P, hP, hL⟩ := exists_improperLaplace_of_integrableOn (S := S) (fun t ht _ => hq t ht) hI
  refine ⟨P, hP, ?_⟩
  have hJ := hshift.setIntegral_preimage_emb hEmb J (Ioi ρ)
  rw [hPre] at hJ
  convert hL using 2
  unfold hankelPowerTail
  rw [← hJ, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => he t

private theorem hankelLaplaceTransform_sub_sum {ρ : ℝ} (hρ : 0 < ρ) {Q : ℂ → ℂ}
    (hQ : ContinuousOn Q {w : ℂ | w.re ≤ Real.log ρ ∧ |w.im| ≤ π})
    (T : ℂ → ℂ) (a e : ℕ → ℂ) (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    hankelLaplaceTransform (fun w => Q w - ∑ n ∈ Finset.range N, a n * hankelPower (e n) w)
      ρ (fun z => T z - ∑ n ∈ Finset.range N, a n * hankelPowerTail ρ (e n) z) z =
      hankelLaplaceTransform Q ρ T z -
        ∑ n ∈ Finset.range N, a n * (z ^ (-e n) / Gamma (1 - e n)) := by
  let W (θ : ℝ) := (Real.log ρ : ℂ) + θ * I
  let F (θ : ℝ) := exp (z * ρ * exp (θ * I))
  let D (θ : ℝ) := I * ρ * exp (θ * I)
  let fq (θ : ℝ) := F θ * Q (W θ) * D θ
  let fp (n : ℕ) (θ : ℝ) := F θ * hankelPower (e n) (W θ) * D θ
  have hFc : Continuous F := by unfold F; fun_prop
  have hWc : Continuous W := by unfold W; fun_prop
  have hDc : Continuous D := by unfold D; fun_prop
  have hπ : -π ≤ (π : ℝ) := by linarith [Real.pi_pos]
  have hqI : IntervalIntegrable fq volume (-π) π := by
    have hWm : MapsTo W (Icc (-π) π) {w : ℂ | w.re ≤ Real.log ρ ∧ |w.im| ≤ π} := by
      intro θ hθ
      have h := abs_le.mpr hθ
      simpa [W, add_re, mul_re, add_im, mul_im] using h
    have H := ((hFc.continuousOn.mul (hQ.comp hWc.continuousOn hWm)).mul hDc.continuousOn)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hπ]
    exact H.integrableOn_Icc
  have hpI (n : ℕ) : IntervalIntegrable (fp n) volume (-π) π := by
    apply Continuous.intervalIntegrable
    unfold fp hankelPower W F D
    fun_prop
  have hsv : (∫ θ : ℝ in -π..π, F θ * (Q (W θ) -
      ∑ n ∈ Finset.range N, a n * hankelPower (e n) (W θ)) * D θ) =
        (∫ θ : ℝ in -π..π, fq θ) -
          ∑ n ∈ Finset.range N, a n * ∫ θ : ℝ in -π..π, fp n θ := by
    have he (θ : ℝ) : F θ * (Q (W θ) - ∑ n ∈ Finset.range N, a n * hankelPower (e n) (W θ)) * D θ =
        fq θ - ∑ n ∈ Finset.range N, a n * fp n θ := by
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by unfold fp; ring
    simp_rw [he]
    have hsumI : IntervalIntegrable (fun θ => ∑ n ∈ Finset.range N, a n * fp n θ)
        volume (-π) π := by
      have hi := IntervalIntegrable.sum (s := Finset.range N) fun n _ => (hpI n).const_mul (a n)
      convert hi using 1
      funext θ
      rw [Finset.sum_apply]
    rw [intervalIntegral.integral_sub hqI hsumI,
      intervalIntegral.integral_finsetSum (fun n _ => (hpI n).const_mul (a n))]
    simp only [intervalIntegral.integral_const_mul]
  have hN (n : ℕ) : a n * (z ^ (-e n) / Gamma (1 - e n)) =
      (exp (-z * ρ) * (a n * hankelPowerTail ρ (e n) z) +
          a n * ∫ θ : ℝ in -π..π, fp n θ) / (2 * π * I) := by
    rw [← hankelLaplaceTransform_power_eq hρ hz, hankelLaplaceTransform_def]
    change a n * ((exp (-z * ρ) * hankelPowerTail ρ (e n) z +
      ∫ θ : ℝ in -π..π, fp n θ) / (2 * π * I)) = _
    ring
  unfold hankelLaplaceTransform
  change (exp (-z * ρ) * (T z - ∑ n ∈ Finset.range N, a n * hankelPowerTail ρ (e n) z) +
    ∫ θ : ℝ in -π..π, F θ * (Q (W θ) -
      ∑ n ∈ Finset.range N, a n * hankelPower (e n) (W θ)) * D θ) / (2 * π * I) =
    (exp (-z * ρ) * T z + (∫ θ : ℝ in -π..π, fq θ)) / (2 * π * I) -
      ∑ n ∈ Finset.range N, a n * (z ^ (-e n) / Gamma (1 - e n))
  rw [hsv]
  simp only [hN]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- On the Hankel loop `w = log r + iθ` with `r > 0` and `|θ| ≤ π`, the power
`exp ((α - 1) w)` is bounded by `exp (|Im α| π) r^(Re α - 1)`. -/
private theorem norm_hankelPower_log_add_mul_I_le {r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ π)
    (α : ℂ) :
    ‖hankelPower α ((Real.log r : ℂ) + θ * I)‖ ≤ Real.exp (|α.im| * π) * r ^ (α.re - 1) := by
  have hθ' : -(α.im * θ) ≤ |α.im| * π :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _))
  rw [hankelPower, norm_exp, show ((α - 1) * ((Real.log r : ℂ) + (θ : ℂ) * I)).re =
      -(α.im * θ) + Real.log r * (α.re - 1) by
    simp [mul_re, add_re, add_im, mul_im, sub_re, sub_im]; ring,
    Real.exp_add, ← Real.rpow_def_of_pos hr]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hθ') (Real.rpow_nonneg hr.le _)

/-- Subtracting finitely many Hankel powers `∑ aₙ exp ((eₙ - 1) w)` from the integrand keeps an
improper Laplace primitive of the bank difference, whose limit loses the corresponding tails
`∑ aₙ hankelPowerTail ρ eₙ z`. -/
private theorem exists_improperLaplacePrimitive_sub_sum {ρ : ℝ} (hρ : 0 < ρ) {Q : ℂ → ℂ}
    {a e : ℕ → ℂ} {N : ℕ} {S : Finset ℝ} {z T : ℂ} {P : ℝ → ℂ} (hz : 0 < z.re)
    (hP : IsImproperLaplacePrimitive
      (fun t => Q ((Real.log (ρ + t) : ℂ) - π * I) - Q ((Real.log (ρ + t) : ℂ) + π * I)) z S P)
    (hLim : Tendsto P atTop (𝓝 T)) :
    ∃ P' : ℝ → ℂ, IsImproperLaplacePrimitive
      (fun t => (Q ((Real.log (ρ + t) : ℂ) - π * I) - ∑ n ∈ Finset.range N,
          a n * hankelPower (e n) ((Real.log (ρ + t) : ℂ) - π * I)) -
        (Q ((Real.log (ρ + t) : ℂ) + π * I) - ∑ n ∈ Finset.range N,
          a n * hankelPower (e n) ((Real.log (ρ + t) : ℂ) + π * I))) z S P' ∧
      Tendsto P' atTop
        (𝓝 (T - ∑ n ∈ Finset.range N, a n * hankelPowerTail ρ (e n) z)) := by
  choose U hU hLimU using fun j => exists_improperLaplace_hankelPower hρ hz (e j) S
  refine ⟨fun t => P t - ∑ n ∈ Finset.range N, a n * U n t, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hP.continuousOn.sub (continuousOn_finsetSum _ fun n _ =>
      continuousOn_const.mul (hU n).continuousOn)
  · have hU₀ (n : ℕ) : U n 0 = 0 := (hU n).2.1
    simp only [hP.2.1, hU₀, mul_zero, Finset.sum_const_zero, sub_zero]
  · intro t ht hs
    let L := (Real.log (ρ + t) : ℂ) - π * I
    let R := (Real.log (ρ + t) : ℂ) + π * I
    let E := exp (-z * t)
    have H := (hP.hasDerivAt ht hs).sub (HasDerivAt.fun_sum (u := Finset.range N)
      (fun n _ => ((hU n).hasDerivAt ht hs).const_mul (a n)))
    change HasDerivAt (fun t => P t - ∑ n ∈ Finset.range N, a n * U n t) _ t at H
    convert H using 1
    -- unfold the integrand at `t` into the bank values `L`, `R` and the factor `E`
    change E * ((Q L - ∑ n ∈ Finset.range N, a n * hankelPower (e n) L) -
        (Q R - ∑ n ∈ Finset.range N, a n * hankelPower (e n) R)) =
      E * (Q L - Q R) - ∑ n ∈ Finset.range N, a n * (E *
        (hankelPower (e n) L - hankelPower (e n) R))
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum (w : ℂ) : (∑ n ∈ Finset.range N, a n * (E * hankelPower (e n) w)) =
        ∑ n ∈ Finset.range N, E * (a n * hankelPower (e n) w) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsum L, hsum R]
    ring
  · exact hLim.sub (tendsto_finsetSum _ fun j _ => (hLimU j).const_mul (a j))

/-- A point with `|arg z| ≤ φ ≤ π` satisfies `cos φ · ‖z‖ ≤ Re z`. -/
theorem cos_mul_norm_le_re_of_abs_arg_le {z : ℂ} {φ : ℝ} (hφ : φ ≤ π) (hz : |z.arg| ≤ φ) :
    Real.cos φ * ‖z‖ ≤ z.re := by
  rw [← Complex.norm_mul_cos_arg z, mul_comm (Real.cos φ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) hφ hz
  rwa [Real.cos_abs] at H

end Complex

namespace Asymptotics

set_option maxHeartbeats 2200000 in
/-- Olver, Chapter 4, Theorem 5.1, pp. 120–121: Watson's lemma on a Hankel
loop permits arbitrary complex `lam`; reciprocal-Gamma zeros cancel the corresponding
analytic powers. Both banks use the given logarithmic-plane integrand. -/
theorem watson_lemma_hankel {Q : ℂ → ℂ} {a : ℕ → ℂ} {lam : ℂ}
    {mu ρ c δ : ℝ} {S : Finset ℝ} {P : ℂ → ℝ → ℂ} {T : ℂ → ℂ}
    (_hmu : 0 < mu) (hρ : 0 < ρ) (hδ : 0 < δ) (hδhalf : δ < Real.pi / 2)
    (hQanalytic : AnalyticOnNhd ℂ Q
      {w : ℂ | w.re ≤ Real.log ρ ∧ |w.im| ≤ Real.pi})
    (hT : ∀ z : ℂ, c < z.re →
      IsImproperLaplacePrimitive
        (fun t => Q ((Real.log (ρ + t) : ℂ) - Real.pi * I) -
          Q ((Real.log (ρ + t) : ℂ) + Real.pi * I)) z S (P z) ∧
        Tendsto (P z) atTop (𝓝 (T z)))
    (hQ : HasAsymptoticExpansion
      (Filter.comap (Prod.fst : ℝ × ℝ → ℝ) (𝓝[>] 0) ⊓
        𝓟 {p : ℝ × ℝ | |p.2| ≤ Real.pi})
      (fun (n : ℕ) (p : ℝ × ℝ) =>
        exp ((((n : ℂ) + lam) / mu - 1) * ((Real.log p.1 : ℂ) + p.2 * I)))
      a (fun p => Q ((Real.log p.1 : ℂ) + p.2 * I))) :
    HasAsymptoticExpansion
      (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
        𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 2 - δ})
      (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + lam) / mu))
      (fun n => a n / Gamma (1 - ((n : ℂ) + lam) / mu))
      (hankelLaplaceTransform Q ρ T) := by
  intro N
  let e (n : ℕ) : ℂ := ((n : ℂ) + lam) / mu
  let κ := Real.cos (π / 2 - δ)
  have hκ : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let l := comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | |z.arg| ≤ π / 2 - δ}
  let l' := comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | κ * ‖z‖ ≤ z.re}
  have hl : l ≤ l' := inf_le_inf_left _ (principal_mono.mpr fun z hz =>
    cos_mul_norm_le_re_of_abs_arg_le (by linarith [Real.pi_pos]) hz)
  -- Subtract the finitely many exact Hankel moments before estimating the remainder.
  let QN (w : ℂ) := Q w - ∑ n ∈ Finset.range N, a n * hankelPower (e n) w
  let TN (z : ℂ) := T z - ∑ n ∈ Finset.range N, a n * hankelPowerTail ρ (e n) z
  have hQa : AnalyticOnNhd ℂ QN {w : ℂ | w.re ≤ Real.log ρ ∧ |w.im| ≤ π} := by
    intro w hw
    exact (hQanalytic w hw).sub (Finset.analyticAt_fun_sum _ fun n _ =>
      analyticAt_const.mul (analyticAt_hankelPower (e n) w))
  let U := {p : ℝ × ℝ | |p.2| ≤ π}
  obtain ⟨C, hC⟩ := (hQ N).isBigOWith
  have hLocal : ∀ᶠ p in comap (Prod.fst : ℝ × ℝ → ℝ) (𝓝[>] 0) ⊓ 𝓟 U,
      ‖QN ((Real.log p.1 : ℂ) + p.2 * I)‖ ≤
        C * ‖hankelPower (e N) ((Real.log p.1 : ℂ) + p.2 * I)‖ := by
    simpa only [QN, U, hankelPower, e, smul_eq_mul, mul_comm] using hC.bound
  have hEv := eventually_inf_principal.mp hLocal
  rw [eventually_comap] at hEv
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  have hε₀ : 0 < ε := hε
  let R := min ρ (ε / 2)
  have hR : 0 < R := lt_min hρ (by positivity)
  have hRρ : R ≤ ρ := min_le_left _ _
  have hLocalNorm : ∀ r ∈ Ioc 0 R, ∀ θ : ℝ, |θ| ≤ π →
      ‖QN ((Real.log r : ℂ) + θ * I)‖ ≤
        max C 0 * Real.exp (|(e N).im| * π) * r ^ ((e N).re - 1) := by
    intro r hr θ hθ
    have hrε : r < ε := hr.2.trans_lt ((min_le_right ρ (ε / 2)).trans_lt (by linarith [hε₀]))
    have hh := hsmall ⟨hr.1, hrε⟩ (r, θ) rfl hθ
    have hnorm := norm_hankelPower_log_add_mul_I_le hr.1 hθ (e N)
    exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hnorm (le_max_right C 0)).trans_eq (mul_assoc _ _ _).symm))
  let c' := max c 0
  have hPN' : ∀ z : ℂ, ∃ P' : ℝ → ℂ, c' < z.re →
      IsImproperLaplacePrimitive
        (fun t => QN ((Real.log (ρ + t) : ℂ) - π * I) -
          QN ((Real.log (ρ + t) : ℂ) + π * I)) z S P' ∧
        Tendsto P' atTop (𝓝 (TN z)) := by
    intro z
    by_cases hz : c' < z.re
    · obtain ⟨hP, hLim⟩ := hT z ((le_max_left c 0).trans_lt hz)
      obtain ⟨P', hP', hL'⟩ :=
        exists_improperLaplacePrimitive_sub_sum hρ ((le_max_right c 0).trans_lt hz) hP hLim
      exact ⟨P', fun _ => ⟨hP', hL'⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose PN hPN_all using hPN'
  have hResult := isBigO_hankelLaplaceTransform_of_cutoff_bound (c := c') hκ hQa hPN_all
    ⟨max C 0 * Real.exp (|(e N).im| * π), R,
      mul_nonneg (le_max_right _ _) (Real.exp_pos _).le, hR, hRρ, hLocalNorm⟩
  have hResult' := hResult.mono hl
  have hpositiveNorm : ∀ᶠ z : ℂ in l', 0 < ‖z‖ :=
    (show ∀ᶠ z : ℂ in comap (fun z : ℂ => ‖z‖) atTop, 0 < ‖z‖ from
      mem_comap.mpr ⟨Ioi (0 : ℝ), eventually_gt_atTop 0, Subset.rfl⟩).filter_mono inf_le_left
  have hNormScale : (fun z : ℂ => ‖z‖ ^ (-(e N).re)) =O[l] (fun z => z ^ (-e N)) := by
    simpa only [neg_re] using (isTheta_cpow_const_rpow (f := fun z : ℂ => z) (b := -e N)
      fun _ _ => (hpositiveNorm.filter_mono hl).mono fun z hz => norm_pos_iff.mp hz).symm.isBigO
  have hF : (fun z => hankelLaplaceTransform Q ρ T z -
      ∑ n ∈ Finset.range N, a n * (z ^ (-e n) / Gamma (1 - e n))) =ᶠ[l]
      hankelLaplaceTransform QN ρ TN := by
    have hZ : ∀ᶠ z : ℂ in l, 0 < z.re := by
      have hZn : ∀ᶠ z : ℂ in l', κ * ‖z‖ ≤ z.re :=
        (eventually_principal.mpr (fun z hz => hz)).filter_mono inf_le_right
      exact ((hpositiveNorm.and hZn).filter_mono hl).mono fun _ hz =>
        (mul_pos hκ hz.1).trans_le hz.2
    filter_upwards [hZ] with z hz
    exact (hankelLaplaceTransform_sub_sum hρ hQanalytic.continuousOn T a e N hz).symm
  have hFinal := (hResult'.trans hNormScale).congr' hF.symm EventuallyEq.rfl
  have he (n : ℕ) : -e n = -((n : ℂ) + lam) / mu := by simp only [e, neg_div]
  simp_rw [he] at hFinal
  -- fold the sector filter of the goal into `l`, as in `hFinal`
  change _ =O[l] _
  simpa only [e, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hFinal

end Asymptotics
