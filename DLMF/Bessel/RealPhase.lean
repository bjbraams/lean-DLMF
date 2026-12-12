/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.PhaseAsymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.CylinderMagnitude
import DLMF.Bessel.Elementary
import DLMFMathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuous real Hankel phase and its order dependence

The phase is normalized at infinity by the leading Hankel phase. The
Wronskian gives its derivative on the positive axis, and Nicholson's
integral orders this derivative by the modulus of the Bessel order.
-/

public noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Real Topology Interval

namespace DLMF.Bessel

/-- The Hankel function has real part `J` on the positive axis. -/
theorem re_hankelH1_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (hankelH1 ν x).re = (besselJ ν x).re := by
  rw [hankelH1, add_re, I_mul_re, besselY_ofReal_eq_re ν x hx]
  simp

/-- The Hankel function has imaginary part `Y` on the positive axis. -/
theorem im_hankelH1_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (hankelH1 ν x).im = (besselY ν x).re := by
  rw [hankelH1, add_im, I_mul_im, besselJ_ofReal_eq_re ν x hx]
  simp

/-- The positive-real-axis Wronskian in real derivative notation. -/
theorem wronskian_re_besselJ_besselY (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselJ ν x).re * deriv (fun t : ℝ => (besselY ν t).re) x -
      deriv (fun t : ℝ => (besselJ ν t).re) x * (besselY ν x).re = 2 / (π * x) := by
  simpa only [ODE.wronskian, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, mul_comm] using Real.wronskian_cylinder_combination ν 1 0 0 1 hx

/-- The positive-real-axis Hankel function never vanishes. -/
theorem hankelH1_ne_zero_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    hankelH1 ν x ≠ 0 := by
  intro h
  have hj : (besselJ ν x).re = 0 := by rw [← re_hankelH1_ofReal ν hx, h, zero_re]
  have hy : (besselY ν x).re = 0 := by rw [← im_hankelH1_ofReal ν hx, h, zero_im]
  have hw := wronskian_re_besselJ_besselY ν hx
  rw [hj, hy, zero_mul, mul_zero, sub_self] at hw
  exact (div_pos (by norm_num) (mul_pos Real.pi_pos hx)).ne' hw.symm

/-- Squared Hankel modulus as the sum of the squares of J and Y. -/
private theorem norm_hankelH1_sq_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖hankelH1 ν x‖ ^ 2 = (besselJ ν x ^ 2 + besselY ν x ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_hankelH1_ofReal ν hx, im_hankelH1_ofReal ν hx,
    besselJ_ofReal_eq_re ν x hx, besselY_ofReal_eq_re ν x hx, ← ofReal_pow, ← ofReal_pow,
    ← ofReal_add, ofReal_re]
  simp only [ofReal_re]
  ring

/-- The phase derivative is positive on the positive real axis. -/
theorem realHankelPhaseDeriv_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < realHankelPhaseDeriv ν x := by
  unfold realHankelPhaseDeriv
  have hn := norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx)
  positivity

/-- Phase derivative continuous in the positive argument. -/
private theorem continuousAt_realHankelPhaseDeriv_in_argument (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (realHankelPhaseDeriv ν) x := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ : ContinuousAt (fun t : ℝ => besselJ ν t) x :=
    (hasDerivAt_besselJ (ν := (ν : ℂ)) hs).continuousAt.comp_of_eq
      continuous_ofReal.continuousAt rfl
  have hY : ContinuousAt (fun t : ℝ => besselY ν t) x :=
    (hasDerivAt_besselY ν hs).continuousAt.comp_of_eq continuous_ofReal.continuousAt rfl
  have hH : ContinuousAt (fun t : ℝ => hankelH1 ν t) x :=
    hJ.add (continuousAt_const.mul hY)
  unfold realHankelPhaseDeriv
  exact continuousAt_const.div
    ((continuousAt_const.mul continuousAt_id).mul (hH.norm.pow 2))
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hx.ne')
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hankelH1_ne_zero_ofReal ν hx))))

/-- Phase derivative continuous in the real order. -/
private theorem continuousAt_realHankelPhaseDeriv_in_order (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun ρ : ℝ => realHankelPhaseDeriv ρ x) ν := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ : ContinuousAt (fun ρ : ℝ => besselJ ρ x) ν := by
    exact (analyticOnNhd_besselJ (ν, x) ⟨mem_univ _, hs⟩).continuousAt.comp_of_eq
      (by fun_prop : ContinuousAt (fun ρ : ℝ => ((ρ : ℂ), (x : ℂ))) ν) rfl
  have hY : ContinuousAt (fun ρ : ℝ => besselY ρ x) ν :=
    (continuousAt_besselY ν hs).comp_of_eq
      (by fun_prop : ContinuousAt (fun ρ : ℝ => ((ρ : ℂ), (x : ℂ))) ν) rfl
  have hH : ContinuousAt (fun ρ : ℝ => hankelH1 ρ x) ν :=
    hJ.add (continuousAt_const.mul hY)
  unfold realHankelPhaseDeriv
  exact continuousAt_const.div (continuousAt_const.mul (hH.norm.pow 2))
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hx.ne')
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hankelH1_ne_zero_ofReal ν hx))))

/-- Nicholson's positive integral gives strict decrease of the phase derivative
with the absolute order. -/
theorem realHankelPhaseDeriv_lt_of_abs_lt {ν μ x : ℝ} (hνμ : |ν| < |μ|) (hx : 0 < x) :
    realHankelPhaseDeriv μ x < realHankelPhaseDeriv ν x := by
  let G (ρ u : ℝ) := (besselK 0 ((2 * u : ℝ) : ℂ)).re *
    (Real.cosh (2 * ρ * Real.arsinh (u / x)) / Real.cosh (Real.arsinh (u / x)))
  have hI (ρ : ℝ) : IntegrableOn (G ρ) (Ioi 0) :=
    (integrableOn_and_integral_nicholson_rescaled ρ hx).1
  have hlt (u : ℝ) (hu : 0 < u) : G ν u < G μ u := by
    let v := Real.arsinh (u / x)
    have hv : 0 < v := Real.arsinh_pos_iff.mpr (div_pos hu hx)
    have hcos (ρ : ℝ) : Real.cosh (2 * ρ * v) = Real.cosh (2 * |ρ| * v) := by
      rw [← Real.cosh_abs, abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_pos hv]
    have hcmp : Real.cosh (2 * ν * v) < Real.cosh (2 * μ * v) := by
      rw [hcos ν, hcos μ]
      apply Real.cosh_strictMonoOn
      · change 0 ≤ 2 * |ν| * v
        positivity
      · change 0 ≤ 2 * |μ| * v
        positivity
      · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hνμ two_pos) hv
    obtain ⟨r, hr, he⟩ := besselK_ofReal_pos 0 (mul_pos two_pos hu)
    have hk : 0 < (besselK 0 ((2 * u : ℝ) : ℂ)).re := by
      rw [show (0 : ℂ) = (0 : ℝ) by simp, he, ofReal_re]
      exact hr
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hcmp (Real.cosh_pos _)) hk
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun u => G μ u - G ν u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact sub_nonneg.mpr (hlt u hu).le
  have hpos : 0 < ∫ u in Ioi (0 : ℝ), G μ u - G ν u := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg ((hI μ).sub (hI ν))).mpr
    have hs : Ioi (0 : ℝ) ⊆ Function.support (fun u => G μ u - G ν u) :=
      fun u hu => (sub_pos.mpr (hlt u hu)).ne'
    have hp : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) := by simp
    exact hp.trans_le (measure_mono hs)
  rw [integral_sub (hI μ) (hI ν)] at hpos
  have hm (ρ : ℝ) : x * ‖hankelH1 ρ x‖ ^ 2 = (8 / π ^ 2) * ∫ u in Ioi (0 : ℝ), G ρ u := by
    rw [norm_hankelH1_sq_ofReal ρ hx]
    exact mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ρ hx
  have hc : x * ‖hankelH1 ν x‖ ^ 2 < x * ‖hankelH1 μ x‖ ^ 2 := by
    rw [hm, hm]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hpos) (by positivity)
  have hn : 0 < ‖hankelH1 ν x‖ := norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx)
  unfold realHankelPhaseDeriv
  simp only [mul_assoc]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (mul_lt_mul_of_pos_left hc Real.pi_pos)

/-- Increasing absolute order decreases the phase derivative weakly. -/
private theorem realHankelPhaseDeriv_le_of_abs_le {ν μ x : ℝ} (hνμ : |ν| ≤ |μ|) (hx : 0 < x) :
    realHankelPhaseDeriv μ x ≤ realHankelPhaseDeriv ν x := by
  rcases hνμ.lt_or_eq with h | h
  · exact (realHankelPhaseDeriv_lt_of_abs_lt h hx).le
  · have hcos (u ρ : ℝ) : Real.cosh (2 * ρ * u) = Real.cosh (2 * |ρ| * |u|) := by
      rw [← Real.cosh_abs, abs_mul, abs_mul, abs_of_nonneg two_pos.le]
    have hr : x * ‖hankelH1 ν x‖ ^ 2 = x * ‖hankelH1 μ x‖ ^ 2 := by
      rw [norm_hankelH1_sq_ofReal ν hx, norm_hankelH1_sq_ofReal μ hx,
        mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral ν hx,
        mul_besselJ_sq_add_besselY_sq_eq_nicholson_integral μ hx]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
      rw [hcos, h, ← hcos]
    simp only [realHankelPhaseDeriv, mul_assoc]
    rw [hr]

/-- Integrable deviation of the phase derivative from one above a positive cutoff. -/
private theorem integrableOn_one_sub_realHankelPhaseDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => 1 - realHankelPhaseDeriv ν t) (Ioi x) := by
  have hc : ContinuousOn (fun t => 1 - realHankelPhaseDeriv ν t) (Ici x) := by
    intro t ht
    exact (continuousAt_const.sub
      (continuousAt_realHankelPhaseDeriv_in_argument ν (hx.trans_le ht))).continuousWithinAt
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ))) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have hig : IntegrableAtFilter (fun t : ℝ => t ^ (-(2 : ℝ))) atTop volume :=
    ⟨Ioi x, Ioi_mem_atTop x, hi⟩
  have h := (hc.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (isBigO_one_sub_realHankelPhaseDeriv ν) hig
  exact h.mono_set Ioi_subset_Ici_self

/-- The unwrapped phase fixed by its leading value at positive infinity. -/
@[expose] def realHankelPhase (ν x : ℝ) : ℝ :=
  realHankelLeadingPhase ν x + ∫ t in Ioi x, 1 - realHankelPhaseDeriv ν t

/-- The phase minus its leading affine term tends to zero at infinity. -/
theorem tendsto_realHankelPhase_sub_leading (ν : ℝ) :
    Tendsto (fun x => realHankelPhase ν x - realHankelLeadingPhase ν x) atTop (𝓝 0) := by
  simpa only [realHankelPhase, add_sub_cancel_left, id_eq] using tendsto_integral_Ioi_zero
    (f := fun t => 1 - realHankelPhaseDeriv ν t) (μ := volume) tendsto_id

/-- Differentiation of the real Hankel phase gives its Wronskian quotient. -/
theorem hasDerivAt_realHankelPhase (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realHankelPhase ν) (realHankelPhaseDeriv ν x) x := by
  have hTail :=
    (integrableOn_one_sub_realHankelPhaseDeriv ν (half_pos hx)).hasDerivAt_integral_Ioi
      (continuousAt_const.sub (continuousAt_realHankelPhaseDeriv_in_argument ν hx))
      (half_lt_self hx)
  have hL : HasDerivAt (realHankelLeadingPhase ν) 1 x :=
    ((hasDerivAt_id x).sub_const (ν * π / 2)).sub_const (π / 4)
  exact (hL.add hTail).congr_deriv (by ring)

/-- For each real order the unwrapped argument is strictly increasing on the positive axis. -/
theorem strictMonoOn_realHankelPhase (ν : ℝ) : StrictMonoOn (realHankelPhase ν) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_realHankelPhase ν hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(hasDerivAt_realHankelPhase ν hx).deriv]
    exact realHankelPhaseDeriv_pos ν hx

/-- The phase at any fixed positive argument is continuous in the order. -/
theorem continuous_realHankelPhase_in_order {x : ℝ} (hx : 0 < x) :
    Continuous (fun ν => realHankelPhase ν x) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  let A := |ν| + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B (t : ℝ) := |1 - realHankelPhaseDeriv 0 t| + |1 - realHankelPhaseDeriv A t|
  have hB : IntegrableOn B (Ioi x) :=
    (integrableOn_one_sub_realHankelPhaseDeriv 0 hx).abs.add
      (integrableOn_one_sub_realHankelPhaseDeriv A hx).abs
  have htail : ContinuousAt (fun ρ => ∫ t in Ioi x, 1 - realHankelPhaseDeriv ρ t) ν := by
    refine continuousAt_of_dominated (bound := B) ?_ ?_ hB ?_
    · exact Eventually.of_forall fun ρ =>
        (integrableOn_one_sub_realHankelPhaseDeriv ρ hx).aestronglyMeasurable
    · have hν : ∀ᶠ ρ in 𝓝 ν, |ρ| ≤ A := by
        exact (continuous_abs.continuousAt.eventually_lt_const (by dsimp [A]; linarith)).mono
          fun _ h => h.le
      filter_upwards [hν] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hx.trans ht
      have hlo := realHankelPhaseDeriv_le_of_abs_le (ν := ρ) (μ := A)
        (by rwa [abs_of_nonneg hA]) ht0
      have hhi := realHankelPhaseDeriv_le_of_abs_le (ν := 0) (μ := ρ)
        (by simp) ht0
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (1 - realHankelPhaseDeriv 0 t),
        abs_nonneg (1 - realHankelPhaseDeriv A t)],
        by linarith [le_abs_self (1 - realHankelPhaseDeriv A t),
          abs_nonneg (1 - realHankelPhaseDeriv 0 t)]⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact continuousAt_const.sub (continuousAt_realHankelPhaseDeriv_in_order ν (hx.trans ht))
  exact (show ContinuousAt (fun ρ => realHankelLeadingPhase ρ x) ν by
    unfold realHankelLeadingPhase; fun_prop).add htail

/-- Derivative of the unit complex Hankel factor on the positive axis. -/
private theorem hasDerivAt_unit_hankelH1 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => hankelH1 ν t / (‖hankelH1 ν t‖ : ℂ))
      (I * (realHankelPhaseDeriv ν x : ℂ) * (hankelH1 ν x / (‖hankelH1 ν x‖ : ℂ))) x := by
  let J (t : ℝ) := (besselJ ν t).re
  let Y (t : ℝ) := (besselY ν t).re
  let M (t : ℝ) := J t ^ 2 + Y t ^ 2
  let R (t : ℝ) := Real.sqrt (M t)
  let H (t : ℝ) : ℂ := (J t : ℂ) + I * (Y t : ℂ)
  have he (t : ℝ) (ht : 0 < t) : hankelH1 ν t = H t := by
    exact Complex.ext (by simpa [H, J, mul_re] using re_hankelH1_ofReal ν ht)
      (by simpa [H, Y, mul_im] using im_hankelH1_ofReal ν ht)
  have hnorm (t : ℝ) (ht : 0 < t) : ‖hankelH1 ν t‖ = R t := by
    change ‖hankelH1 ν t‖ = Real.sqrt (M t)
    rw [show M t = ‖hankelH1 ν t‖ ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply, re_hankelH1_ofReal ν ht,
        im_hankelH1_ofReal ν ht]
      dsimp only [M, J, Y]
      ring]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hRpos : 0 < R x := hnorm x hx ▸ norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx)
  have hR0 : (R x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hRpos.ne'
  have hRsq : R x ^ 2 = M x := Real.sq_sqrt (by dsimp only [M]; positivity)
  have hMpos : 0 < M x := hRsq ▸ sq_pos_of_pos hRpos
  have hp : (x : ℂ) ∈ slitPlane := Or.inl hx
  have hJ : HasDerivAt J (deriv J x) x :=
    (hasDerivAt_besselJ (ν := (ν : ℂ)) hp).real_of_complex.differentiableAt.hasDerivAt
  have hY : HasDerivAt Y (deriv Y x) x :=
    (hasDerivAt_besselY ν hp).real_of_complex.differentiableAt.hasDerivAt
  let B : ℝ := J x * deriv J x + Y x * deriv Y x
  have hM : HasDerivAt M (2 * B) x := by
    refine ((hJ.fun_pow 2).add (hY.fun_pow 2)).congr_deriv ?_
    dsimp only [B]
    ring
  have hR : HasDerivAt R (B / R x) x := by
    refine (hM.sqrt hMpos.ne').congr_deriv ?_
    change 2 * B / (2 * R x) = B / R x
    ring
  let H' : ℂ := (↑(deriv J x : ℝ) : ℂ) + I * (↑(deriv Y x : ℝ) : ℂ)
  have hH : HasDerivAt H H' x := hJ.ofReal_comp.add (hY.ofReal_comp.const_mul I)
  have hD : realHankelPhaseDeriv ν x * R x ^ 2 =
      J x * deriv Y x - deriv J x * Y x := by
    rw [wronskian_re_besselJ_besselY ν hx]
    unfold realHankelPhaseDeriv
    rw [hnorm x hx]
    field_simp [Real.pi_ne_zero, hx.ne', hRpos.ne']
  have hDc : (realHankelPhaseDeriv ν x : ℂ) * (R x : ℂ) ^ 2 =
      (J x : ℂ) * (↑(deriv Y x : ℝ) : ℂ) - (↑(deriv J x : ℝ) : ℂ) * (Y x : ℂ) := by
    exact_mod_cast hD
  have hRsq' : (R x : ℂ) ^ 2 = (J x : ℂ) ^ 2 + (Y x : ℂ) ^ 2 := by
    exact_mod_cast (show R x ^ 2 = J x ^ 2 + Y x ^ 2 from hRsq)
  have halg : H' * (R x : ℂ) ^ 2 - H x * (B : ℂ) =
      I * ((J x : ℂ) * (↑(deriv Y x : ℝ) : ℂ) - (↑(deriv J x : ℝ) : ℂ) * (Y x : ℂ)) * H x := by
    rw [hRsq']
    dsimp only [H', H, B]
    push_cast
    linear_combination (-((Y x : ℂ) * ((J x : ℂ) * (↑(deriv Y x : ℝ) : ℂ) -
      (↑(deriv J x : ℝ) : ℂ) * (Y x : ℂ)))) * Complex.I_sq
  have hd : HasDerivAt (fun t : ℝ => H t / (R t : ℂ))
      (I * (realHankelPhaseDeriv ν x : ℂ) * (H x / (R x : ℂ))) x := by
    refine (hH.div hR.ofReal_comp hR0).congr_deriv ?_
    rw [ofReal_div]
    calc
      _ = (H' * (R x : ℂ) ^ 2 - H x * (B : ℂ)) / (R x : ℂ) ^ 3 := by
        field_simp [hR0]
      _ = _ := by
        rw [halg, ← hDc]
        field_simp [hR0]
  have hev : (fun t : ℝ => hankelH1 ν t / (‖hankelH1 ν t‖ : ℂ)) =ᶠ[𝓝 x]
      fun t => H t / (R t : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [hnorm t ht, he t ht]
  rw [hnorm x hx, he x hx]
  exact hd.congr_of_eventuallyEq hev

/-- The continuous phase exponentiates to the unit-normalized Hankel function. -/
theorem exp_realHankelPhase_mul_I (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    exp ((realHankelPhase ν x : ℂ) * I) = hankelH1 ν x / (‖hankelH1 ν x‖ : ℂ) := by
  let V (t : ℝ) :=
    exp (-I * (realHankelPhase ν t : ℂ)) * (hankelH1 ν t / (‖hankelH1 ν t‖ : ℂ))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt V 0 t := by
    have h := (((hasDerivAt_realHankelPhase ν ht).ofReal_comp.const_mul (-I)).cexp.mul
      (hasDerivAt_unit_hankelH1 ν ht))
    exact h.congr_deriv (by ring)
  have hc : ∀ t > 0, V t = V x := by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hx
  have htPhase : Tendsto (fun t : ℝ =>
      exp (-I * (↑(realHankelPhase ν t - realHankelLeadingPhase ν t : ℝ) : ℂ))) atTop (𝓝 1) := by
    have h0 := continuous_ofReal.continuousAt.tendsto.comp (tendsto_realHankelPhase_sub_leading ν)
    have h1 := (continuous_exp.continuousAt.tendsto.comp (h0.const_mul (-I)))
    simpa only [Function.comp_def, ofReal_zero, mul_zero, exp_zero] using h1
  let F := normalizedRealHankel ν
  have hFn : Tendsto (fun t : ℝ => (‖F t‖ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h := continuous_ofReal.continuousAt.tendsto.comp (tendsto_normalizedRealHankel ν).norm
    simpa only [Function.comp_def, norm_one, ofReal_one, F] using h
  have hF : Tendsto (fun t : ℝ => F t / (‖F t‖ : ℂ)) atTop (𝓝 1) := by
    simpa only [div_one, Pi.div_def, F] using (tendsto_normalizedRealHankel ν).div hFn one_ne_zero
  have hV : Tendsto V atTop (𝓝 1) := by
    have h := htPhase.mul hF
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let a : ℝ := Real.sqrt (π * t / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hα : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hE : ‖exp (-I * (realHankelLeadingPhase ν t : ℂ))‖ = 1 := by
      rw [show -I * (realHankelLeadingPhase ν t : ℂ) =
        (↑(-realHankelLeadingPhase ν t : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    have hOf : ‖F t‖ = a * ‖hankelH1 ν t‖ := by
      simp only [F, normalizedRealHankel, norm_mul, hE, norm_real, Real.norm_of_nonneg ha.le,
        mul_one, a]
    have hPh : exp (-I * (↑(realHankelPhase ν t - realHankelLeadingPhase ν t : ℝ) : ℂ)) *
        exp (-I * (realHankelLeadingPhase ν t : ℂ)) = exp (-I * (realHankelPhase ν t : ℂ)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    change _ * (F t / (‖F t‖ : ℂ)) = V t
    rw [hOf, ofReal_mul]
    dsimp only [F, normalizedRealHankel, V]
    change _ * ((a : ℂ) * exp (-I * (realHankelLeadingPhase ν t : ℂ)) * hankelH1 ν t /
      ((a : ℂ) * (‖hankelH1 ν t‖ : ℂ))) = _
    rw [mul_assoc, mul_div_mul_left _ _ hα, ← mul_div_assoc, ← mul_assoc, hPh]
    ring
  have hconst : Tendsto V atTop (𝓝 (V x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hc t ht).symm
  have hv : V x = 1 := tendsto_nhds_unique hconst hV
  have hprod : exp ((realHankelPhase ν x : ℂ) * I) * exp (-I * (realHankelPhase ν x : ℂ)) = 1 := by
    rw [← exp_add, show (realHankelPhase ν x : ℂ) * I + -I * (realHankelPhase ν x : ℂ) = 0 by ring,
      exp_zero]
  have h := congrArg (exp ((realHankelPhase ν x : ℂ) * I) * ·) hv
  dsimp only [V] at h
  rw [← mul_assoc, hprod, one_mul, mul_one] at h
  exact h.symm

/-- At half order the normalized phase is the exact elementary phase. -/
theorem realHankelPhase_half {x : ℝ} (hx : 0 < x) :
    realHankelPhase (1 / 2) x = x - π / 2 := by
  have hd (t : ℝ) (ht : x < t) : realHankelPhaseDeriv (1 / 2) t = 1 := by
    have hz : 0 < t := hx.trans ht
    unfold realHankelPhaseDeriv
    rw [mul_assoc, norm_hankelH1_sq_ofReal _ hz,
      Real.mul_besselJ_sq_add_besselY_sq_of_abs_eq_half (by norm_num) hz]
    field_simp [Real.pi_ne_zero]
  have hi : ∫ t in Ioi x, 1 - realHankelPhaseDeriv (1 / 2) t = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
      fun t ht => by rw [hd t ht, sub_self]).trans (by simp)
  rw [realHankelPhase, hi, add_zero, realHankelLeadingPhase]
  ring

/-- The cosine of the continuous phase is the normalized first-kind Bessel value. -/
theorem cos_realHankelPhase (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.cos (realHankelPhase ν x) = (besselJ ν x).re / ‖hankelH1 ν x‖ := by
  have he := congrArg Complex.re (exp_realHankelPhase_mul_I ν hx)
  rwa [exp_ofReal_mul_I_re, div_ofReal_re, re_hankelH1_ofReal ν hx] at he

/-- The sine of the continuous phase is the normalized second-kind Bessel value. -/
theorem sin_realHankelPhase (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.sin (realHankelPhase ν x) = (besselY ν x).re / ‖hankelH1 ν x‖ := by
  have he := congrArg Complex.im (exp_realHankelPhase_mul_I ν hx)
  rwa [exp_ofReal_mul_I_im, div_ofReal_im, im_hankelH1_ofReal ν hx] at he

/-- The continuous phase tends to positive infinity. -/
theorem tendsto_realHankelPhase_atTop (ν : ℝ) : Tendsto (realHankelPhase ν) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have h := (tendsto_realHankelPhase_sub_leading ν).eventually
    (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [h, eventually_ge_atTop (b + ν * π / 2 + π / 4 + 1)] with x hx hx'
  change -1 < realHankelPhase ν x - realHankelLeadingPhase ν x at hx
  unfold realHankelLeadingPhase at hx
  linarith

/-- If the phase between the origin and the first zero lies in `(b-π,b)`, the complete
increasing zero enumeration has successive phase levels `b+nπ`. -/
theorem realHankelPhase_eq_of_ordered_zeros (ν b : ℝ) {Z : ℝ → Prop} (j : ℕ → ℝ)
    (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (Z x ↔ ∃ n, j n = x))
    (hZ : ∀ x : ℝ, 0 < x →
      (Z x ↔ ∃ k : ℤ, realHankelPhase ν x = b + (k : ℝ) * π))
    (h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), realHankelPhase ν x ∈ Ioo (b - π) b) :
    ∀ n, realHankelPhase ν (j n) = b + (n : ℝ) * π := by
  let θ := realHankelPhase ν
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x₀, hx₀, hx₀p, hx₀j⟩ :=
    (h0.and (hp.and (nhdsWithin_le_nhds (Iio_mem_nhds (hjpos 0))))).exists
  have hθm := strictMonoOn_realHankelPhase ν
  have hθj (n : ℕ) : b - π < θ (j n) :=
    hx₀.1.trans (hθm hx₀p (hjpos n) (hx₀j.trans_le (hjmono.monotone (Nat.zero_le n))))
  have hLevels (n : ℕ) : ∃ k : ℕ, θ (j n) = b + (k : ℝ) * π := by
    obtain ⟨k, hk⟩ := (hZ (j n) (hjpos n)).mp ((hjrange (j n) (hjpos n)).mpr ⟨n, rfl⟩)
    have hk0 : 0 ≤ k := by
      by_contra hn
      have hk1 : k ≤ -1 := by omega
      have hk1' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      have ht := mul_le_mul_of_nonneg_right hk1' Real.pi_pos.le
      linarith [hθj n]
    have he : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
    exact ⟨k.toNat, by simpa only [he] using hk⟩
  choose k hk using hLevels
  have hkm : StrictMono k := by
    intro m n hm
    have h := hθm (hjpos m) (hjpos n) (hjmono hm)
    change θ (j m) < θ (j n) at h
    rw [hk m, hk n] at h
    exact_mod_cast (lt_of_mul_lt_mul_right (lt_of_add_lt_add_left h) Real.pi_pos.le)
  have hks : Function.Surjective k := by
    intro n
    let L := b + (n : ℝ) * π
    obtain ⟨R, hR, hR'⟩ := ((tendsto_realHankelPhase_atTop ν).eventually_ge_atTop L).and
      (eventually_ge_atTop x₀) |>.exists
    have hc : ContinuousOn θ (Icc x₀ R) := by
      intro x hx
      exact (hasDerivAt_realHankelPhase ν (hx₀p.trans_le hx.1)).continuousAt.continuousWithinAt
    have hlo : θ x₀ ≤ L := hx₀.2.le.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hR' hc ⟨hlo, hR⟩
    have hx0 : 0 < x := hx₀p.trans_le hx.1
    have hZx : Z x := (hZ x hx0).mpr ⟨(n : ℤ), by simpa [L] using he⟩
    obtain ⟨m, hm⟩ := (hjrange x hx0).mp hZx
    rw [← hm, hk m] at he
    refine ⟨m, ?_⟩
    have hprod : ((k m : ℝ) - n) * π = 0 := by dsimp only [L] at he; linarith
    have hn := (mul_eq_zero.mp hprod).resolve_right Real.pi_ne_zero
    exact_mod_cast sub_eq_zero.mp hn
  have heq : k = id := (hkm.range_inj_of_wellFoundedLT strictMono_id).mp
    (hks.range_eq.trans range_id.symm)
  intro n
  simpa only [heq, id_eq] using hk n

/-- The phase decreases with the order on the nonpositive side, where Nicholson
orders its slope oppositely to the leading affine phase. -/
theorem realHankelPhase_lt_of_lt_nonpos {ν μ x : ℝ} (hνμ : ν < μ) (hμ : μ ≤ 0) (hx : 0 < x) :
    realHankelPhase μ x < realHankelPhase ν x := by
  have hν : ν ≤ 0 := hνμ.le.trans hμ
  have horder : |μ| < |ν| := by rw [abs_of_nonpos hν, abs_of_nonpos hμ]; linarith
  have hi : (∫ t in Ioi x, 1 - realHankelPhaseDeriv μ t) ≤
      ∫ t in Ioi x, 1 - realHankelPhaseDeriv ν t := by
    refine setIntegral_mono_on (integrableOn_one_sub_realHankelPhaseDeriv μ hx)
      (integrableOn_one_sub_realHankelPhaseDeriv ν hx) measurableSet_Ioi ?_
    intro t ht
    exact sub_le_sub_left (realHankelPhaseDeriv_lt_of_abs_lt horder (hx.trans ht)).le 1
  unfold realHankelPhase
  apply add_lt_add_of_lt_of_le _ hi
  unfold realHankelLeadingPhase
  nlinarith [mul_pos (sub_pos.mpr hνμ) Real.pi_pos]

end DLMF.Bessel
