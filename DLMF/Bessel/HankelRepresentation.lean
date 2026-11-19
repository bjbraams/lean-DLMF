/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.LogarithmicCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Gamma.HankelAndPrymConvergence
import DLMFMathlib.Analysis.Integral.BoundedExponentialSeries

/-!
# Fixed-radius Hankel representations for cylinder functions

The entire regularized `₀F₁` kernel and the lifted first-kind Bessel functions have
fixed-radius Hankel integral formulas for arbitrary complex order and logarithmic argument.
Both banks and the finite circle are explicit. Expanding the reciprocal-argument
exponential and applying the all-parameter Gamma Hankel identity retains every exceptional
integer order. The modified first kind follows by an exact quarter-turn of its logarithm.

The Bessel contour is Olver, Chapter 2, §9, synopsis O-2.22.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real Nat Topology
namespace DLMF.Bessel

set_option maxHeartbeats 800000 in
/-- Expansion of the fixed-radius Hankel banks in powers of the reciprocal argument.
The Gamma parameter and the exponential perturbation are arbitrary complex numbers. -/
theorem HankelRepresentation.hasSum_bank (a q : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasSum (fun n : ℕ => (-q) ^ n / n.factorial *
      ∫ t : ℝ in Ioi ρ, exp (-t) *
        (exp (-(a + n) * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-(a + n) * ((Real.log t : ℂ) + Real.pi * I))))
      (∫ t : ℝ in Ioi ρ, exp (-t + q / t) *
        (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) := by
  have hf := (DLMF.Gamma.inv_Gamma_eq_hankel_fixed_radius a hρ).1
  have hg : AEStronglyMeasurable (fun t : ℝ => q / (t : ℂ))
      (volume.restrict (Ioi ρ)) :=
    (measurable_const.div continuous_ofReal.measurable).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioi ρ), ‖q / (t : ℂ)‖ ≤ ‖q‖ / ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, norm_real, Real.norm_of_nonneg (hρ.le.trans ht.le)]
    exact div_le_div_of_nonneg_left (norm_nonneg q) hρ ht.le
  have hs := MeasureTheory.hasSum_integral_exp_smul_of_ae_norm_le hf hg hb
  simp only [smul_eq_mul] at hs
  have hshift (L : ℂ) (n : ℕ) : exp (-(a + n) * L) =
      exp (-a * L) * ((exp L)⁻¹) ^ n := by
    rw [show -(a + n) * L = -a * L + -((n : ℂ) * L) by ring, exp_add,
      exp_neg, exp_nat_mul, inv_pow]
  have hminus {t : ℝ} (ht : 0 < t) : exp ((Real.log t : ℂ) - Real.pi * I) = -(t : ℂ) := by
    rw [sub_eq_add_neg, exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one,
      ← ofReal_exp, Real.exp_log ht]
    ring
  have hplus {t : ℝ} (ht : 0 < t) : exp ((Real.log t : ℂ) + Real.pi * I) = -(t : ℂ) := by
    rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log ht]
    ring
  convert hs using 1
  · funext n
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := hρ.trans ht
    dsimp only
    rw [hshift, hshift, hminus ht0, hplus ht0]
    have hp : (-q) ^ n * ((-(t : ℂ))⁻¹) ^ n = (q / t) ^ n := by
      rw [← mul_pow]
      congr 1
      simp only [inv_neg, neg_mul_neg, div_eq_mul_inv]
    have hcoef := congrArg (fun z : ℂ => z / n.factorial) hp
    linear_combination hcoef * exp (-t) *
      (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
        exp (-a * ((Real.log t : ℂ) + Real.pi * I)))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [exp_add]
    ring


set_option maxHeartbeats 800000 in
/-- Expansion of the fixed-radius Hankel circle in powers of the reciprocal argument,
for every complex Gamma parameter and exponential perturbation. -/
theorem HankelRepresentation.hasSum_circle (a q : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasSum (fun n : ℕ => (-q) ^ n / n.factorial *
      ∫ θ : ℝ in -Real.pi..Real.pi, exp (ρ * exp (θ * I)) *
        exp (-(a + n) * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I)))
      (∫ θ : ℝ in -Real.pi..Real.pi, exp (ρ * exp (θ * I) - q / (ρ * exp (θ * I))) *
        exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hf := (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp
    (DLMF.Gamma.inv_Gamma_eq_hankel_fixed_radius a hρ).2.1
  have hg : AEStronglyMeasurable (fun θ : ℝ => -q / (ρ * exp (θ * I)))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    have hden : Continuous (fun θ : ℝ => (ρ : ℂ) * exp (θ * I)) := by fun_prop
    exact (measurable_const.div hden.measurable).aestronglyMeasurable
  have hb : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (-Real.pi) Real.pi),
      ‖-q / (ρ * exp (θ * I))‖ ≤ ‖q‖ / ρ := by
    exact Eventually.of_forall fun θ => by
      simp only [norm_div, norm_neg, norm_mul, norm_real, norm_exp_ofReal_mul_I,
        Real.norm_of_nonneg hρ.le, mul_one, le_refl]
  have hs := MeasureTheory.hasSum_integral_exp_smul_of_ae_norm_le hf hg hb
  simp only [smul_eq_mul] at hs
  simp only [intervalIntegral.integral_of_le hπ]
  have hshift (L : ℂ) (n : ℕ) : exp (-(a + n) * L) =
      exp (-a * L) * ((exp L)⁻¹) ^ n := by
    rw [show -(a + n) * L = -a * L + -((n : ℂ) * L) by ring, exp_add,
      exp_neg, exp_nat_mul, inv_pow]
  have hlog (θ : ℝ) : exp ((Real.log ρ : ℂ) + θ * I) = ρ * exp (θ * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hρ]
  convert hs using 1
  · funext n
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ _
    dsimp only
    rw [hshift, hlog]
    have hp : (-q) ^ n * ((ρ * exp (θ * I))⁻¹) ^ n =
        (-q / (ρ * exp (θ * I))) ^ n := by rw [← mul_pow, div_eq_mul_inv]
    have hcoef := congrArg (fun z : ℂ => z / n.factorial) hp
    linear_combination hcoef * exp (ρ * exp (θ * I)) *
      exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro θ _
    dsimp only
    rw [sub_eq_add_neg, exp_add, neg_div]
    ring


set_option maxHeartbeats 800000 in
/-- The entire regularized `₀F₁` kernel equals its fixed-radius Hankel contour integral
for every complex lower parameter, including all nonpositive integers. -/
theorem regularized0F1_eq_hankel (a q : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    regularizedHGFun (∅ : Multiset ℂ) {a} (-q) =
      ((∫ t : ℝ in Ioi ρ, exp (-t + q / t) *
        (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) +
        ∫ θ : ℝ in -Real.pi..Real.pi,
          exp (ρ * exp (θ * I) - q / (ρ * exp (θ * I))) *
            exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) /
        (2 * Real.pi * I) := by
  let B : ℂ → ℂ := fun b => ∫ t : ℝ in Ioi ρ, exp (-t) *
    (exp (-b * ((Real.log t : ℂ) - Real.pi * I)) -
      exp (-b * ((Real.log t : ℂ) + Real.pi * I)))
  let C : ℂ → ℂ := fun b => ∫ θ : ℝ in -Real.pi..Real.pi, exp (ρ * exp (θ * I)) *
    exp (-b * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))
  have hg (n : ℕ) : (Gamma (a + n))⁻¹ = (B (a + n) + C (a + n)) / (2 * Real.pi * I) :=
    (DLMF.Gamma.inv_Gamma_eq_hankel_fixed_radius (a + n) hρ).2.2
  have hs := ((HankelRepresentation.hasSum_bank a q hρ).add
    (HankelRepresentation.hasSum_circle a q hρ)).div_const (2 * Real.pi * I)
  have ht : HasSum (fun n : ℕ => (-q) ^ n / n.factorial * (Gamma (a + n))⁻¹)
      (regularizedHGFun (∅ : Multiset ℂ) {a} (-q)) := by
    convert hasSum_regularized0F1 a (-q) using 1
    funext n
    rw [regularizedHGFunCoeff_empty]
    field_simp
  exact ht.unique (by
    convert hs using 1
    funext n
    rw [hg]
    dsimp only [B, C]
    ring)


/-- Fixed-radius Hankel representation for arbitrary Bessel order, on its logarithmic cover.
Olver, Chapter 2, §9, synopsis O-2.22. -/
theorem besselJOnLog_eq_hankel (ν w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    besselJOnLog ν w = exp (ν * (w - Real.log 2)) / (2 * Real.pi * I) *
      ((∫ t : ℝ in Ioi ρ, exp (-t + exp (2 * w) / (4 * t)) *
        (exp (-(ν + 1) * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-(ν + 1) * ((Real.log t : ℂ) + Real.pi * I)))) +
        ∫ θ : ℝ in -Real.pi..Real.pi,
          exp (ρ * exp (θ * I) - exp (2 * w) / (4 * ρ * exp (θ * I))) *
            exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) *
              (I * ρ * exp (θ * I))) := by
  have harg : (exp w / 2) ^ 2 = exp (2 * w) / 4 := by
    rw [show exp (2 * w) = exp w ^ 2 by simpa using exp_nat_mul w 2, div_pow]
    norm_num
  rw [besselJOnLog, harg, regularized0F1_eq_hankel (ν + 1) (exp (2 * w) / 4) hρ]
  simp only [div_div, mul_assoc]
  ring

/-- Fixed-radius Hankel representation of the modified first kind on every logarithmic sheet,
for arbitrary complex order and positive real contour radius. -/
theorem besselIOnLog_eq_hankel (ν w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    besselIOnLog ν w = exp (ν * (w - Real.log 2)) / (2 * π * I) *
      ((∫ t : ℝ in Ioi ρ, exp (-t - exp (2 * w) / (4 * t)) *
        (exp (-(ν + 1) * ((Real.log t : ℂ) - π * I)) -
          exp (-(ν + 1) * ((Real.log t : ℂ) + π * I)))) +
        ∫ θ : ℝ in -π..π,
          exp (ρ * exp (θ * I) + exp (2 * w) / (4 * ρ * exp (θ * I))) *
            exp (-(ν + 1) * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) := by
  rw [besselIOnLog_eq_besselJOnLog, besselJOnLog_eq_hankel ν (w + I * π / 2) hρ]
  have hw : exp (2 * (w + I * π / 2)) = -exp (2 * w) := by
    rw [show 2 * (w + I * π / 2) = 2 * w + π * I by ring, exp_add, exp_pi_mul_I]
    ring
  have hp : exp (-I * π * ν / 2) * exp (ν * (w + I * π / 2 - Real.log 2)) =
      exp (ν * (w - Real.log 2)) := by rw [← exp_add]; congr 1; ring
  rw [hw, ← mul_assoc, ← mul_div_assoc, hp]
  simp only [neg_div, sub_eq_add_neg, neg_neg]

end DLMF.Bessel
