/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.LambertW.Asymptotics

import DLMF.Combinatorics.Stirling.DefinitionsAndSeries
import DLMFMathlib.Analysis.Asymptotics.SparsePowerSeries
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMFMathlib.Analysis.Complex.LagrangeBurmann
import DLMFMathlib.Analysis.Complex.LagrangeInversion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic expansions of Lambert W

DLMF 4.13.10 gives an absolutely convergent expansion at complex infinity and a bound for
its truncation at every order, for each fixed integer branch. DLMF 4.13.11 gives the
corresponding expansion of the real lower branch at zero from the left.
For the principal branch the series converges throughout the real range `x ≥ e`.

The change of variables puts the normalized correction in the Lagrange–Bürmann equation
`w = τ(1 + ℓ log(1-w))`. The coefficients follow from the first-kind Stirling series of
DLMF 26.8.8. Cauchy's estimate supplies a uniform geometric majorant on a disk independent
of the branch parameter. For the lower branch the same argument uses the real parameter
`t > 1` with `x = -t e^{-t}`. For convergence on the real principal branch, introduce the
holomorphic equation `v + ζ log v = log x` on a disk containing `ζ = 1`. Its local
Lagrange series extends to the disk by holomorphy.
-/

public noncomputable section

open Complex Filter FormalMultilinearSeries Metric Set Finset
open scoped ENNReal Nat Real Topology

namespace DLMF.Elementary

/-- The unsigned first-kind Stirling series is the series of `(-ln(1-x))^m / m!`. -/
private lemma hasSum_unsignedStirlingFirst_mul_pow_div_factorial (m : ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (Nat.stirlingFirst n m : ℝ) / n.factorial * x ^ n)
      ((-Real.log (1 - x)) ^ m / m.factorial) := by
  have h := (DLMF.Combinatorics.hasSum_signedStirlingFirst_div_factorial m
    (x := -x) (by rwa [abs_neg, ← Real.norm_eq_abs])).mul_left ((-1 : ℝ) ^ m)
  have heq : (-1 : ℝ) ^ m * (Real.log (1 + -x) ^ m / m.factorial) =
      (-Real.log (1 - x)) ^ m / m.factorial := by
    rw [← sub_eq_add_neg, neg_pow (Real.log (1 - x)), mul_div_assoc]
  rw [heq] at h
  refine h.congr_fun fun n => ?_
  by_cases hn : n < m
  · simp [Nat.stirlingFirst_eq_zero_of_lt hn,
      DLMF.Combinatorics.signedStirlingFirst_eq_zero_of_lt hn]
  have hsign : (-1 : ℝ) ^ m * (-1) ^ (n - m) * (-1) ^ n = 1 := by
    rw [← pow_add, ← pow_add, show m + (n - m) + n = 2 * n by omega, pow_mul]
    norm_num
  rw [DLMF.Combinatorics.signedStirlingFirst]
  push_cast
  rw [neg_pow x]
  linear_combination -((Nat.stirlingFirst n m : ℝ) / n.factorial * x ^ n) * hsign

/-- The real logarithm powers have their Stirling series on the unit ball. -/
private lemma hasFPowerSeriesOnBall_real_logarithmPower (m : ℕ) :
    HasFPowerSeriesOnBall (fun x : ℝ => (-Real.log (1 - x)) ^ m / m.factorial)
      (ofScalars ℝ (fun n : ℕ => (Nat.stirlingFirst n m : ℝ) / n.factorial)) 0 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
    have hnorm : ‖(r : ℝ)‖ < 1 := (Real.norm_of_nonneg (show 0 ≤ (r : ℝ) from r.2)).trans_lt hr'
    have hseries := hasSum_unsignedStirlingFirst_mul_pow_div_factorial m hnorm
    have hs := hseries.summable.tendsto_atTop_zero.norm
    refine le_radius_of_tendsto _ (l := 0) ?_
    simpa [ofScalars_norm, norm_mul, norm_pow] using hs
  · intro y hy
    have hy' : ‖y‖ < 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff] at hy
      exact hy
    simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using
      hasSum_unsignedStirlingFirst_mul_pow_div_factorial m hy'

/-- The translated unit disk lies in the right half-plane. -/
private lemma one_sub_mem_slitPlane_of_mem_unitDisk {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - w ∈ slitPlane := by
  rw [mem_ball_zero_iff] at hw
  rw [mem_slitPlane_iff]
  left
  simp only [sub_re, one_re]
  linarith [Complex.re_le_norm w]

/-- The logarithmic coordinate is holomorphic throughout the unit disk. -/
private lemma analyticOnNhd_logarithmCoordinate :
    AnalyticOnNhd ℂ (fun w : ℂ => Complex.log (1 - w)) (ball 0 1) :=
  fun _ hw => (analyticAt_const.sub analyticAt_id).clog (one_sub_mem_slitPlane_of_mem_unitDisk hw)

/-- The derivatives at zero of the complex logarithm power are unsigned Stirling numbers. -/
private lemma iteratedDeriv_logarithmPower_eq_stirlingFirst (n m : ℕ) :
    iteratedDeriv n (fun w : ℂ => (-Complex.log (1 - w)) ^ m / m.factorial) 0 =
      Nat.stirlingFirst n m := by
  let F : ℂ → ℂ := fun w => (-Complex.log (1 - w)) ^ m / m.factorial
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) :=
    fun w hw => ((analyticOnNhd_logarithmCoordinate w hw).neg.pow m).div_const
  let f : ℝ → ℝ := fun x => (-Real.log (1 - x)) ^ m / m.factorial
  have hrestrict := Complex.iteratedDeriv_comp_ofReal_of_differentiableOn
    isOpen_ball hFa.differentiableOn n (t := 0) (by simp)
  have hev : (fun x : ℝ => F x) =ᶠ[𝓝 0] fun x => (f x : ℂ) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with x hx
    dsimp only [F, f]
    have hlog : (Real.log (1 - x) : ℂ) = Complex.log (1 - (x : ℂ)) := by
      calc
        (Real.log (1 - x) : ℂ) = Complex.log ((1 - x : ℝ) : ℂ) :=
          ofReal_log (x := (1 - x : ℝ)) (sub_nonneg.mpr (show x ≤ (1 : ℝ) from hx.le))
        _ = _ := by rw [ofReal_sub, ofReal_one]
    rw [ofReal_div, ofReal_pow, ofReal_neg, hlog, ofReal_natCast]
  rw [hev.iteratedDeriv_eq, ofReal_zero] at hrestrict
  rw [← hrestrict, iteratedDeriv_eq_iteratedFDeriv]
  have h := (Complex.ofRealCLM.comp_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_real_logarithmPower m)).factorial_smul (1 : ℝ) n
  have hcoef : (n.factorial : ℂ) * ((Nat.stirlingFirst n m : ℂ) / n.factorial) =
      iteratedFDeriv ℝ n (fun x => (f x : ℂ)) 0 (fun _ => 1) := by
    simpa only [ContinuousLinearMap.compFormalMultilinearSeries_apply', Function.comp_def,
      Complex.ofRealCLM_apply, ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      nsmul_eq_mul, ofReal_div, ofReal_natCast, f] using h
  rw [← hcoef]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- The derivative of the negative logarithmic coordinate is `(1-w)⁻¹`. -/
private lemma hasDerivAt_neg_log_one_sub {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℂ => -Complex.log (1 - t)) ((1 - w)⁻¹) w := by
  have h := (((hasDerivAt_id' w).const_sub 1).clog (one_sub_mem_slitPlane_of_mem_unitDisk hw)).neg
  simpa only [Pi.neg_apply, neg_div, neg_neg, one_div] using! h

/-- The derivatives of `log(1-w)^m/(1-w)` are shifted Stirling coefficients. -/
private lemma iteratedDeriv_logarithmPower_mul_inv (n m : ℕ) :
    iteratedDeriv n (fun w : ℂ => (1 - w)⁻¹ * Complex.log (1 - w) ^ m) 0 =
      (-1) ^ m * m.factorial * (Nat.stirlingFirst (n + 1) (m + 1) : ℂ) := by
  let F : ℂ → ℂ := fun w => (1 - w)⁻¹ * Complex.log (1 - w) ^ m
  have hev : deriv (fun w : ℂ => (-Complex.log (1 - w)) ^ (m + 1) / (m + 1).factorial)
      =ᶠ[𝓝 0] fun w => ((-1 : ℂ) ^ m / m.factorial) * F w := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    have hd := ((hasDerivAt_neg_log_one_sub hw).pow (m + 1)).div_const ((m + 1).factorial : ℂ)
    have hd' := hd.deriv
    simp only [Pi.pow_apply] at hd'
    rw [hd']
    simp only [Nat.succ_sub_one, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, F, neg_pow (Complex.log (1 - w))]
    have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm, hf]
  have h := iteratedDeriv_logarithmPower_eq_stirlingFirst (n + 1) (m + 1)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field] at h
  have hsgn : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc
    iteratedDeriv n F 0 = ((-1 : ℂ) ^ m * m.factorial) *
        (((-1 : ℂ) ^ m / m.factorial) * iteratedDeriv n F 0) := by
      have hone : ((-1 : ℂ) ^ m * m.factorial) * ((-1 : ℂ) ^ m / m.factorial) = 1 := by
        calc
          _ = ((-1 : ℂ) ^ m * (-1) ^ m) * ((m.factorial : ℂ) / m.factorial) := by ring
          _ = _ := by rw [hsgn, div_self hf, mul_one]
      rw [← mul_assoc, hone, one_mul]
    _ = _ := by rw [h]

/-- The Lagrange factor for `w = τ(1 + ℓ log(1-w))`. -/
private def logarithmicCorrectionCoordinate (ℓ w : ℂ) : ℂ :=
  1 + ℓ * Complex.log (1 - w)

/-- The coefficient of `τ^(n+1)` in `-log(1-w)` for the Lagrange factor. -/
private def logarithmicCorrectionCoefficient (ℓ : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun w : ℂ => (1 - w)⁻¹ * logarithmicCorrectionCoordinate ℓ w ^ (n + 1)) 0 /
    (n + 1).factorial

/-- The Lagrange factor is analytic on the unit disk. -/
private lemma analyticOnNhd_logarithmicCorrectionCoordinate (ℓ : ℂ) :
    AnalyticOnNhd ℂ (logarithmicCorrectionCoordinate ℓ) (ball 0 1) := by
  intro w hw
  have hlog := (analyticAt_const.sub analyticAt_id).clog (one_sub_mem_slitPlane_of_mem_unitDisk hw)
  exact analyticAt_const.add (analyticAt_const.mul hlog)

/-- A uniform logarithm bound on the disk of radius `3/4`. -/
private lemma norm_log_one_sub_le_two {w : ℂ} (hw : w ∈ ball (0 : ℂ) (3 / 4)) :
    ‖Complex.log (1 - w)‖ ≤ 2 := by
  rw [mem_ball_zero_iff] at hw
  have h₁ : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := norm_log_one_add_le h₁
  rw [norm_neg, ← sub_eq_add_neg] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hinv0 : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.mpr (by linarith)
  apply h.trans
  calc
    ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖ ≤ (3 / 4 : ℝ) ^ 2 * 4 / 2 + 3 / 4 := by gcongr
    _ ≤ 2 := by norm_num

/-- For `‖ℓ‖ ≤ 1/8` the perturbation of `1` in the Lagrange factor is small. -/
private lemma norm_mul_log_one_sub_le_quarter {ℓ w : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hw : w ∈ ball (0 : ℂ) (3 / 4)) : ‖ℓ * Complex.log (1 - w)‖ ≤ 1 / 4 := by
  rw [norm_mul]
  calc ‖ℓ‖ * ‖Complex.log (1 - w)‖ ≤ (1 / 8 : ℝ) * 2 := by
        gcongr
        exact norm_log_one_sub_le_two hw
    _ = 1 / 4 := by norm_num

/-- The Lagrange factor is bounded uniformly in `ℓ` on a smaller disk. -/
private lemma norm_logarithmicCorrectionCoordinate_le_two {ℓ w : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hw : w ∈ ball (0 : ℂ) (3 / 4)) : ‖logarithmicCorrectionCoordinate ℓ w‖ ≤ 2 := by
  rw [logarithmicCorrectionCoordinate]
  have := norm_add_le (1 : ℂ) (ℓ * Complex.log (1 - w))
  rw [norm_one] at this
  linarith [norm_mul_log_one_sub_le_quarter hℓ hw]

/-- The reciprocal kernel is bounded by two on the half-unit disk. -/
private lemma norm_inv_one_sub_le_two {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) :
    ‖(1 - w)⁻¹‖ ≤ 2 := by
  rw [mem_closedBall, dist_zero_right] at hw
  have hnorm := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one] at hnorm
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

/-- Lagrange inversion gives the logarithmic correction on a parameter-independent disk. -/
private lemma hasSum_logarithmicCorrection_of_eq_mul {ℓ τ w : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8)
    (hτ : ‖τ‖ ≤ 1 / 8) (hw : ‖w‖ < 1 / 2) (heq : w = τ * logarithmicCorrectionCoordinate ℓ w) :
    HasSum (fun n : ℕ => logarithmicCorrectionCoefficient ℓ n * τ ^ (n + 1))
      (-Complex.log (1 - w)) := by
  let U := ball (0 : ℂ) (3 / 4)
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ U := closedBall_subset_ball (by norm_num)
  have hunit : U ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
  have hΨ := (analyticOnNhd_logarithmicCorrectionCoordinate ℓ).differentiableOn.mono hunit
  have hG : DifferentiableOn ℂ (fun t : ℂ => -Complex.log (1 - t)) U :=
    fun t ht => (hasDerivAt_neg_log_one_sub (hunit ht)).differentiableAt.differentiableWithinAt
  have hnonzero (t : ℂ) (ht : t ∈ U) : logarithmicCorrectionCoordinate ℓ t ≠ 0 := by
    intro hzero
    have he : (1 : ℂ) = - (ℓ * Complex.log (1 - t)) := by
      simp only [logarithmicCorrectionCoordinate] at hzero
      linear_combination hzero
    have h := congrArg norm he
    rw [norm_one, norm_neg] at h
    linarith [norm_mul_log_one_sub_le_quarter hℓ ht]
  have hderiv (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (1 / 2)) :
      ‖deriv (logarithmicCorrectionCoordinate ℓ) t‖ ≤ 1 := by
    have hd := ((hasDerivAt_neg_log_one_sub (hunit (hsub ht))).neg.const_mul ℓ).const_add 1
    have hd' : HasDerivAt (logarithmicCorrectionCoordinate ℓ) (ℓ * -((1 - t)⁻¹)) t := by
      simpa only [logarithmicCorrectionCoordinate, Pi.neg_apply, neg_neg] using! hd
    rw [hd'.deriv, norm_mul, norm_neg]
    calc ‖ℓ‖ * ‖(1 - t)⁻¹‖ ≤ (1 / 8 : ℝ) * 2 := by gcongr; exact norm_inv_one_sub_le_two ht
      _ ≤ 1 := by norm_num
  have hsmall (t : ℂ) (ht : t ∈ sphere (0 : ℂ) (1 / 2)) :
      ‖τ * logarithmicCorrectionCoordinate ℓ t‖ ≤ 1 / 4 := by
    rw [norm_mul]
    calc ‖τ‖ * ‖logarithmicCorrectionCoordinate ℓ t‖ ≤ (1 / 8 : ℝ) * 2 := by
          gcongr
          exact norm_logarithmicCorrectionCoordinate_le_two hℓ (hsub (sphere_subset_closedBall ht))
      _ = 1 / 4 := by norm_num
  have h := Complex.hasSum_lagrangeInversion_of_eq_mul (show IsOpen U from isOpen_ball)
    (by norm_num) hsub hΨ hG hnonzero hderiv hw heq (by norm_num) hsmall (by linarith)
  simp only [sub_zero, log_one, neg_zero] at h
  refine h.congr_fun fun n => ?_
  dsimp only [logarithmicCorrectionCoefficient]
  have hfun : (fun t : ℂ => (1 - t)⁻¹ * logarithmicCorrectionCoordinate ℓ t ^ (n + 1))
      =ᶠ[𝓝 0] fun t => deriv (fun s : ℂ => -Complex.log (1 - s)) t *
        logarithmicCorrectionCoordinate ℓ t ^ (n + 1) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    simp only [(hasDerivAt_neg_log_one_sub ht).deriv]
  rw [hfun.iteratedDeriv_eq]

/-- Cauchy’s estimate bounds the correction coefficients uniformly by `4^(n+1)`. -/
private lemma norm_logarithmicCorrectionCoefficient_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (n : ℕ) :
    ‖logarithmicCorrectionCoefficient ℓ n‖ ≤ (4 : ℝ) ^ (n + 1) := by
  let F : ℂ → ℂ := fun t => (1 - t)⁻¹ * logarithmicCorrectionCoordinate ℓ t ^ (n + 1)
  have hF : AnalyticOnNhd ℂ F (ball 0 1) := by
    intro t ht
    exact ((analyticAt_const.sub analyticAt_id).inv
      (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_unitDisk ht))).mul
      ((analyticOnNhd_logarithmicCorrectionCoordinate ℓ t ht).pow _)
  have hs : closure (ball (0 : ℂ) (1 / 2)) ⊆ ball 0 1 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hB (t : ℂ) (ht : t ∈ sphere (0 : ℂ) (1 / 2)) : ‖F t‖ ≤ 2 * 2 ^ (n + 1) := by
    have hclosed := sphere_subset_closedBall ht
    simp only [F, norm_mul, norm_pow]
    gcongr
    · exact norm_inv_one_sub_le_two hclosed
    · exact norm_logarithmicCorrectionCoordinate_le_two hℓ
        (closedBall_subset_ball (by norm_num) hclosed)
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    ((hF.differentiableOn.mono hs).diffContOnCl) hB
  rw [logarithmicCorrectionCoefficient, norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  apply h.trans
  have hf : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (n.le_succ)
  calc
    (n.factorial : ℝ) * (2 * 2 ^ (n + 1)) / ((1 / 2) ^ n) =
        (4 : ℝ) ^ (n + 1) * n.factorial := by
      have hfour : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [one_div, inv_pow, div_inv_eq_mul, pow_succ (4 : ℝ), pow_succ (2 : ℝ), hfour]
      ring
    _ ≤ (4 : ℝ) ^ (n + 1) * (n + 1).factorial := by gcongr

/-- The correction coefficient is a finite polynomial in `ℓ` with Stirling coefficients. -/
private lemma logarithmicCorrectionCoefficient_eq_sum (ℓ : ℂ) (n : ℕ) :
    logarithmicCorrectionCoefficient ℓ n =
      ∑ m ∈ range (n + 1), (-ℓ) ^ m * (Nat.stirlingFirst (n + 1) (m + 1) : ℂ) /
        (n + 1 - m).factorial := by
  let H : ℕ → ℂ → ℂ := fun m w => (1 - w)⁻¹ * Complex.log (1 - w) ^ m
  let a : ℕ → ℂ := fun m => ((n + 1).choose m : ℂ) * ℓ ^ m
  have hsum : (fun w : ℂ => (1 - w)⁻¹ * logarithmicCorrectionCoordinate ℓ w ^ (n + 1)) =
      fun w : ℂ => ∑ m ∈ range (n + 2), a m * H m w := by
    funext w
    rw [logarithmicCorrectionCoordinate, add_comm, add_pow (ℓ * Complex.log (1 - w)), mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_pow, mul_one, a, H]
    ring
  have hann (m : ℕ) : AnalyticAt ℂ (H m) 0 := by
    have hp : AnalyticAt ℂ (fun w : ℂ => 1 - w) 0 := analyticAt_const.sub analyticAt_id
    have hl := analyticOnNhd_logarithmCoordinate (0 : ℂ) (mem_ball_self one_pos)
    exact (hp.inv (by simp)).mul (hl.pow m)
  have hterms (m : ℕ) (_hm : m ∈ range (n + 2)) :
      ContDiffAt ℂ n (fun w : ℂ => a m * H m w) 0 :=
    (analyticAt_const.mul (hann m)).contDiffAt
  unfold logarithmicCorrectionCoefficient
  rw [hsum, iteratedDeriv_fun_sum hterms]
  simp_rw [iteratedDeriv_const_mul_field, H, iteratedDeriv_logarithmPower_mul_inv]
  rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1)]
  simp only [Nat.cast_zero, mul_zero, add_zero, sum_div]
  refine sum_congr rfl fun m hm => ?_
  simp only [a, neg_pow ℓ]
  have hchoose : ((n + 1).choose m : ℂ) * (m.factorial : ℂ) * ((n + 1 - m).factorial : ℂ) =
      ((n + 1).factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt (mem_range.mp hm))
  have h₁ : (((n + 1 - m).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : (((n + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h₁, h₂]
  linear_combination ℓ ^ m * (Nat.stirlingFirst (n + 1) (m + 1) : ℂ) * hchoose

/-- The homogeneous Lagrange term at `τ = L/ξ` equals the outer DLMF term. -/
private lemma logarithmicCorrectionCoefficient_mul_pow_eq {ξ L : ℂ} (hξ : ξ ≠ 0) (hL : L ≠ 0)
    (n : ℕ) : logarithmicCorrectionCoefficient L⁻¹ n * (L / ξ) ^ (n + 1) =
      (-1 : ℂ) ^ (n + 1) / ξ ^ (n + 1) *
        ∑ m ∈ range (n + 1), (Nat.stirlingFirst (n + 1) (n + 1 - m) : ℂ) *
          (-L) ^ (m + 1) / (m + 1).factorial := by
  rw [logarithmicCorrectionCoefficient_eq_sum, ← sum_range_reflect, sum_mul, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m < n + 1 := mem_range.mp hm
  have hidx : n + 1 - 1 - m + 1 = n + 1 - m := by omega
  have hfac : n + 1 - (n + 1 - 1 - m) = m + 1 := by omega
  have hsign : (-1 : ℂ) ^ (n + 1 - 1 - m) = (-1) ^ (n + 1) * (-1) ^ (m + 1) := by
    rw [← pow_add, show n + 1 + (m + 1) = (n + 1 - 1 - m) + 2 * (m + 1) by omega,
      pow_add, pow_mul]
    norm_num
  have hLpow : L ^ (n + 1) = L ^ (n + 1 - 1 - m) * L ^ (m + 1) := by
    rw [← pow_add, show n + 1 - 1 - m + (m + 1) = n + 1 by omega]
  rw [hidx, hfac, neg_pow L⁻¹, hsign, neg_pow L, div_pow, inv_pow, hLpow]
  have hc : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hc, hL, hξ]

/-- At the Lambert expansion's scale, a geometric majorant gives an order-`N+1` tail. -/
private lemma norm_sub_sum_range_le_of_hasSum_geometric {f : ℕ → ℂ} {s : ℂ} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 8) (hs : HasSum f s)
    (hbound : ∀ n : ℕ, ‖f n‖ ≤ (4 * a) ^ (n + 1)) (N : ℕ) :
    ‖s - ∑ n ∈ range N, f n‖ ≤ 2 * 4 ^ (N + 1) * a ^ (N + 1) := by
  have hr0 : 0 ≤ 4 * a := by positivity
  have hr : 4 * a ≤ 1 / 2 := by linarith
  calc
    _ ≤ (4 * a) ^ (N + 1) / (1 - 4 * a) :=
      hs.norm_sub_sum_range_le_geometric hr0 (by linarith) hbound N
    _ ≤ 2 * (4 * a) ^ (N + 1) := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - 4 * a)]
      nlinarith [pow_nonneg hr0 (N + 1)]
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The real part of `ξ_k` tends to infinity on every fixed branch. -/
private lemma tendsto_lambertXi_re (k : ℤ) :
    Tendsto (fun z : ℂ => (lambertXi k z).re) (Bornology.cobounded ℂ) atTop := by
  refine (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).congr fun z => ?_
  exact (re_log_add_two_pi_mul_I_mul k z).symm

/-- The modulus of `log ξ_k` tends to infinity. -/
private lemma tendsto_norm_log_lambertXi (k : ℤ) :
    Tendsto (fun z : ℂ => ‖Complex.log (lambertXi k z)‖) (Bornology.cobounded ℂ) atTop := by
  have hξ : Tendsto (fun z : ℂ => ‖lambertXi k z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_mono (fun z => Complex.re_le_norm (lambertXi k z)) (tendsto_lambertXi_re k)
  have hL : Tendsto (fun z : ℂ => (Complex.log (lambertXi k z)).re)
      (Bornology.cobounded ℂ) atTop :=
    (Real.tendsto_log_atTop.comp hξ).congr (fun z => (Complex.log_re (lambertXi k z)).symm)
  exact tendsto_atTop_mono (fun z => Complex.re_le_norm (Complex.log (lambertXi k z))) hL

/-- The principal logarithm has norm at most `ln ‖z‖ + π` when `‖z‖ ≥ 1`. -/
private lemma norm_log_le_log_norm_add_pi {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖ + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hz)]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi _)

/-- The expansion parameter `log ξ_k / ξ_k` tends to zero. -/
private lemma tendsto_log_div_lambertXi (k : ℤ) :
    Tendsto (fun z : ℂ => Complex.log (lambertXi k z) / lambertXi k z)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hξ : Tendsto (fun z : ℂ => ‖lambertXi k z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_mono (fun z => Complex.re_le_norm (lambertXi k z)) (tendsto_lambertXi_re k)
  have hlog : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
    simpa only [one_mul, pow_one, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have hπ : Tendsto (fun r : ℝ => π / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul π
  have hsum : Tendsto (fun r : ℝ => (Real.log r + π) / r) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hlog.add hπ
  refine squeeze_zero_norm' ?_ (hsum.comp hξ)
  filter_upwards [hξ.eventually_gt_atTop 1] with z hz
  rw [norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact norm_log_le_log_norm_add_pi hz.le

/-- The branch inverse supplies the two logarithmic identities for the normalized correction. -/
private lemma logarithmicCoordinates_of_one_lt_norm (k : ℤ) {z : ℂ} (hz : 1 < ‖z‖) :
    let ξ := lambertXi k z
    let L := Complex.log ξ
    let y := lambertW k z - ξ + L
    let w := (L - y) / ξ
    ξ ≠ 0 → L ≠ 0 → ‖y‖ < 1 →
      w = (L / ξ) * (1 + L⁻¹ * Complex.log (1 - w)) ∧ y = -Complex.log (1 - w) := by
  let ξ := lambertXi k z
  let L := Complex.log ξ
  let y := lambertW k z - ξ + L
  change ξ ≠ 0 → L ≠ 0 → ‖y‖ < 1 → _
  intro hξne hLne hsy
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hWne : lambertW k z ≠ 0 := by
    intro h
    have he := lambertW_equation k z (Or.inl hz0)
    rw [h, zero_mul] at he
    exact hz0 he.symm
  have hW : lambertW k z = lambertLogMapInv (ξ) := by
    dsimp only [ξ]
    rw [lambertW_eq_lambertBranchValue, lambertBranchValue_of_one_lt_norm k hz, lambertXi]
  have hΩ : ξ ∈ lambertOmegaDomain := by
    left
    simp only [ξ, lambertXi, re_log_add_two_pi_mul_I_mul]
    linarith [Real.log_pos hz]
  have hlog := (lambertLogMapInv_spec hΩ).2
  rw [lambertLogMap, ← hW] at hlog
  have hψ : Complex.exp (-(y)) = lambertW k z / ξ := by
    have hnegative : -(y) = Complex.log (lambertW k z) - L := by
      dsimp only [y]
      linear_combination -hlog
    rw [hnegative, Complex.exp_sub, Complex.exp_log hWne]
    rw [Complex.exp_log hξne]
  have he : 1 - (L - y) / ξ = lambertW k z / ξ := by
    dsimp only [y]
    field_simp [hξne]
    ring
  have hylog : y = -Complex.log (1 - (L - y) / ξ) := by
    have hsmall' : |(-(y)).im| < π := by
      have := (Complex.abs_im_le_norm (-(y))).trans_lt (by rwa [norm_neg])
      exact this.trans (by linarith [Real.pi_gt_three])
    rw [he, ← hψ, Complex.log_exp (abs_lt.mp hsmall').1 (abs_lt.mp hsmall').2.le, neg_neg]
  have hq : (L - y) / ξ = (L / ξ) *
      (1 + (L)⁻¹ * Complex.log (1 - (L - y) / ξ)) := by
    rw [← neg_eq_iff_eq_neg.mpr hylog]
    field_simp [hξne, hLne]
    exact sub_eq_add_neg _ _
  exact ⟨hq, hylog⟩

/-- At infinity the normalized Lambert correction satisfies the local Lagrange equation. -/
private lemma eventually_logarithmicCoordinates (k : ℤ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      let ξ := lambertXi k z
      let L := Complex.log ξ
      let y := lambertW k z - ξ + L
      let w := (L - y) / ξ
      ξ ≠ 0 ∧ L ≠ 0 ∧ ‖L⁻¹‖ ≤ 1 / 8 ∧ ‖L / ξ‖ ≤ 1 / 8 ∧ ‖w‖ < 1 / 2 ∧
        w = (L / ξ) * (1 + L⁻¹ * Complex.log (1 - w)) ∧ y = -Complex.log (1 - w) := by
  let ξ := lambertXi k
  let L : ℂ → ℂ := fun z => Complex.log (ξ z)
  let y : ℂ → ℂ := fun z => lambertW k z - ξ z + L z
  have hξ : Tendsto (fun z : ℂ => ‖ξ z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_mono (fun z => Complex.re_le_norm (ξ z)) (tendsto_lambertXi_re k)
  have hξinv : Tendsto (fun z : ℂ => (ξ z)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hξ
  have hy : Tendsto y (Bornology.cobounded ℂ) (𝓝 0) := lambertW_leading_asymptotic k
  have hw : Tendsto (fun z : ℂ => (L z - y z) / ξ z) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, sub_mul, sub_zero, zero_mul] using
      (tendsto_log_div_lambertXi k).sub (hy.mul hξinv)
  have hzlarge : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_cobounded_atTop
  filter_upwards [hzlarge.eventually_gt_atTop 1,
    hξ.eventually_gt_atTop 1, (tendsto_norm_log_lambertXi k).eventually_gt_atTop 8,
    (tendsto_log_div_lambertXi k).eventually
      (eventually_norm_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 8)),
    hw.eventually (eventually_norm_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    hy.eventually (eventually_norm_sub_lt 0 one_pos)] with z hz hx hL hτ hsmall hsy
  simp only [sub_zero] at hτ hsmall hsy
  have hξne : ξ z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hLne : L z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨hq, hylog⟩ := logarithmicCoordinates_of_one_lt_norm k hz hξne hLne hsy
  refine ⟨hξne, hLne, ?_, hτ.le, hsmall, hq, hylog⟩
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

/-- The series at infinity has a uniform geometric majorant in `log ξ_k / ξ_k`. -/
private lemma eventually_hasSum_and_bound_lambertAsymptoticTerm (k : ℤ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      ‖Complex.log (lambertXi k z) / lambertXi k z‖ ≤ 1 / 8 ∧
      HasSum (lambertAsymptoticTerm k z) (lambertW k z - lambertXi k z +
        Complex.log (lambertXi k z)) ∧
      (∀ n : ℕ, ‖lambertAsymptoticTerm k z n‖ ≤
        (4 * ‖Complex.log (lambertXi k z) / lambertXi k z‖) ^ (n + 1)) := by
  filter_upwards [eventually_logarithmicCoordinates k] with z hz
  let ξ := lambertXi k z
  let L := Complex.log ξ
  let y := lambertW k z - ξ + L
  let w := (L - y) / ξ
  obtain ⟨hξ, hL, hsmallL, hsmallτ, hw, hcoord, hy⟩ := hz
  have hseries : HasSum (fun n : ℕ =>
      logarithmicCorrectionCoefficient L⁻¹ n * (L / ξ) ^ (n + 1)) y := by
    have hy' : y = -Complex.log (1 - w) := hy
    rw [hy']
    exact hasSum_logarithmicCorrection_of_eq_mul hsmallL hsmallτ hw hcoord
  have heq (n : ℕ) : logarithmicCorrectionCoefficient L⁻¹ n * (L / ξ) ^ (n + 1) =
      lambertAsymptoticTerm k z n := logarithmicCorrectionCoefficient_mul_pow_eq hξ hL n
  refine ⟨hsmallτ, hseries.congr_fun (fun n => (heq n).symm), fun n => ?_⟩
  rw [← heq, norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_logarithmicCorrectionCoefficient_le hsmallL n)
    (pow_nonneg (norm_nonneg _) _)

/-- The large-argument series is eventually absolutely convergent to the branch. -/
@[dlmf 4.13.E10]
theorem lambertW_asymptotic_converges (k : ℤ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      Summable (fun n => ‖lambertAsymptoticTerm k z n‖) ∧
      HasSum (lambertAsymptoticTerm k z)
        (lambertW k z - lambertXi k z + Complex.log (lambertXi k z)) := by
  filter_upwards [eventually_hasSum_and_bound_lambertAsymptoticTerm k] with z ⟨hsmall, hsum, hbound⟩
  let r := 4 * ‖Complex.log (lambertXi k z) / lambertXi k z‖
  have hr0 : 0 ≤ r := by positivity
  have hr : r < 1 := by dsimp [r]; linarith
  have hs : Summable (fun n : ℕ => r ^ (n + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr0 hr).mul_right r
  exact ⟨hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound, hsum⟩

/-- All orders of the large-argument expansion, with a next-term logarithmic remainder. -/
@[dlmf 4.13.E10]
theorem lambertW_asymptotic (k : ℤ) (N : ℕ) :
    Asymptotics.IsBigO (Bornology.cobounded ℂ)
      (fun z => lambertW k z - lambertXi k z + Complex.log (lambertXi k z) -
        ∑ n ∈ range N, lambertAsymptoticTerm k z n)
      (fun z => (Complex.log (lambertXi k z)) ^ (N + 1) / lambertXi k z ^ (N + 1)) := by
  refine Asymptotics.IsBigO.of_bound (2 * 4 ^ (N + 1)) ?_
  filter_upwards [eventually_hasSum_and_bound_lambertAsymptoticTerm k] with z ⟨hsmall, hsum, hbound⟩
  have h := norm_sub_sum_range_le_of_hasSum_geometric (norm_nonneg _) hsmall hsum hbound N
  rw [← div_pow, norm_pow]
  exact h

/-- Every `x` between `-1/e` and zero has a parameter `t > 1` with `x = -t e^{-t}`. -/
private lemma exists_lambertLowerParameter {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    ∃ t : ℝ, 1 < t ∧ -(t * Real.exp (-t)) = x := by
  let f : ℝ → ℝ := fun t => -(t * Real.exp (-t))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa only [f, pow_one, neg_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
  obtain ⟨T, hT, hfx⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually (Ioi_mem_nhds hx.2))).exists
  have h1 : f 1 = -Real.exp (-1) := by simp only [f, one_mul]
  have ht_mem : x ∈ Icc (f 1) (f T) := ⟨h1 ▸ hx.1.le, hfx.le⟩
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc hT.le hf.continuousOn ht_mem
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht_eq⟩
  intro h
  have : f t = -Real.exp (-1) := h ▸ h1
  rw [ht_eq] at this
  exact hx.1.ne' this

/-- The large real coordinate `ln(-1/x)` tends to infinity at zero from the left. -/
private lemma tendsto_log_neg_one_div_nhdsLT_zero :
    Tendsto (fun x : ℝ => Real.log (-1 / x)) (𝓝[<] 0) atTop := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_pos.mpr (mem_Iio.mp hx)
  have hInv : Tendsto (fun x : ℝ => (-x)⁻¹) (𝓝[<] 0) atTop := tendsto_inv_nhdsGT_zero.comp hneg
  simpa only [Function.comp_def, inv_neg, neg_div, one_div] using Real.tendsto_log_atTop.comp hInv

/-- The logarithm of each positive real number `t` is at most `t/2`. -/
private lemma log_le_half_of_pos {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have hs : 0 < t / 2 := half_pos ht
  have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hsmall := Real.log_le_sub_one_of_pos hs
  rw [show t = 2 * (t / 2) by ring, Real.log_mul two_ne_zero hs.ne']
  linarith

/-- If `x = -t e^{-t}` for `t > 1`, then `W₋₁(x) = -t` and `ln(-1/x) = t - ln t`. -/
private lemma lambertLowerParameter_identities {x t : ℝ} (ht : 1 < t)
    (htx : -(t * Real.exp (-t)) = x) :
    lambertW (-1) (x : ℂ) = -(t : ℂ) ∧ Real.log (-1 / x) = t - Real.log t := by
  have ht0 : 0 < t := by linarith
  have hW : lambertW (-1) (x : ℂ) = - (t : ℂ) := by
    have heq : -t * Real.exp (-t) = x := by rw [neg_mul, htx]
    have heqC : -(t : ℂ) * (Real.exp (-t) : ℂ) = (x : ℂ) := by exact_mod_cast heq
    simpa only [ofReal_neg, heqC] using (lambertW_lower_exp_inverse (x := -t) (by linarith)).1
  have hXt : Real.log (-1 / x) = t - Real.log t := by
    rw [show -1 / x = Real.exp t / t by
      rw [← htx, Real.exp_neg]
      field_simp [ht0.ne', (Real.exp_pos t).ne']]
    rw [Real.log_div (Real.exp_ne_zero _) ht0.ne', Real.log_exp]
  exact ⟨hW, hXt⟩

/-- The lower inverse gives the logarithmic identities and the bound on the local coordinate. -/
private lemma logarithmicCoordinates_lower_of_parameter {x t : ℝ} (ht : 1 < t)
    (htx : -(t * Real.exp (-t)) = x) (hX0 : 0 < Real.log (-1 / x))
    (hLpos : 0 < Real.log (Real.log (-1 / x)))
    (hratio : Real.log t / Real.log (-1 / x) < 1 / 2) :
    let X := Real.log (-1 / x)
    let ξ := -(X : ℂ)
    let L := (Real.log X : ℂ)
    let y := lambertW (-1) x + X + L
    let w := (L - y) / ξ
    ξ ≠ 0 ∧ L ≠ 0 ∧ ‖w‖ < 1 / 2 ∧
      w = (L / ξ) * (1 + L⁻¹ * Complex.log (1 - w)) ∧ y = -Complex.log (1 - w) := by
  let X := Real.log (-1 / x)
  have ht0 : 0 < t := by linarith
  have htlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
  obtain ⟨hW, hXt⟩ := lambertLowerParameter_identities ht htx
  let ξ : ℂ := -(X : ℂ)
  let L : ℂ := (Real.log (X) : ℂ)
  let y : ℂ := lambertW (-1) (x : ℂ) + X + L
  let w : ℂ := (L - y) / ξ
  have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX0.ne'
  have hξne : ξ ≠ 0 := neg_ne_zero.mpr hXne
  have hLne : L ≠ 0 := ofReal_ne_zero.mpr hLpos.ne'
  have hy : y = L - (Real.log t : ℂ) := by
    dsimp only [y]
    rw [hW, show X = t - Real.log t from hXt]
    push_cast
    ring
  have hw : w = - ((Real.log t / X : ℝ) : ℂ) := by
    dsimp only [w, ξ]
    rw [hy, sub_sub_cancel, ofReal_div, div_neg_eq_neg_div]
  have hwratio : 1 - w = ((t / X : ℝ) : ℂ) := by
    rw [hw, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]
    congr 1
    have hXneR : X ≠ 0 := hX0.ne'
    calc
      1 + Real.log t / X = X / X + Real.log t / X := by rw [div_self hXneR]
      _ = t / X := by
        rw [← add_div]
        congr 1
        linarith [show X = t - Real.log t from hXt]
  have hylog : y = -Complex.log (1 - w) := by
    rw [hy, hwratio, ← ofReal_log (div_nonneg ht0.le hX0.le),
      Real.log_div ht0.ne' hX0.ne']
    push_cast
    ring
  have hcoord : w = (L / ξ) * (1 + L⁻¹ * Complex.log (1 - w)) := by
    rw [← neg_eq_iff_eq_neg.mpr hylog]
    dsimp only [w]
    field_simp [hξne, hLne]
    exact sub_eq_add_neg _ _
  have hw_lt : ‖w‖ < 1 / 2 := by
    rw [hw, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg htlog0 hX0.le)]
    exact hratio
  exact ⟨hξne, hLne, hw_lt, hcoord, hylog⟩

/-- On the real lower branch, the same equation holds with `ξ = -ln(-1/x)`. -/
private lemma eventually_logarithmicCoordinates_lower :
    ∀ᶠ x : ℝ in 𝓝[<] 0,
      let X := Real.log (-1 / x)
      let ξ := -(X : ℂ)
      let L := (Real.log X : ℂ)
      let y := lambertW (-1) x + X + L
      let w := (L - y) / ξ
      ξ ≠ 0 ∧ L ≠ 0 ∧ ‖L⁻¹‖ ≤ 1 / 8 ∧ ‖L / ξ‖ ≤ 1 / 8 ∧ ‖w‖ < 1 / 2 ∧
        w = (L / ξ) * (1 + L⁻¹ * Complex.log (1 - w)) ∧ y = -Complex.log (1 - w) := by
  let X : ℝ → ℝ := fun x => Real.log (-1 / x)
  have hX : Tendsto X (𝓝[<] 0) atTop := tendsto_log_neg_one_div_nhdsLT_zero
  have hL : Tendsto (Real.log ∘ X) (𝓝[<] 0) atTop := Real.tendsto_log_atTop.comp hX
  have htlog : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
    simpa only [one_mul, pow_one, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have htant : Tendsto (fun r : ℝ => (Real.log r + Real.log 2) / r) atTop (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => Real.log 2 / r) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log 2)
    simpa only [add_div, add_zero] using htlog.add hb
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (Real.exp_pos (-1))), hX.eventually_gt_atTop 0,
    hL.eventually_gt_atTop 8,
    (htlog.comp hX).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    (htant.comp hX).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hX0 hL8 hsmall hhalf
  have hL8' : (8 : ℝ) < Real.log (X x) := hL8
  have hLpos : 0 < Real.log (X x) := by linarith
  have hsmall' : Real.log (X x) / X x < 1 / 8 := hsmall
  have hhalf' : (Real.log (X x) + Real.log 2) / X x < 1 / 2 := hhalf
  obtain ⟨t, ht, htx⟩ := exists_lambertLowerParameter hx
  have ht0 : 0 < t := by linarith
  have hXt := (lambertLowerParameter_identities ht htx).2
  have htLe : t ≤ 2 * X x := by linarith [log_le_half_of_pos ht0]
  have hratio : Real.log t / X x < 1 / 2 := by
    apply lt_of_le_of_lt ?_ hhalf'
    apply div_le_div_of_nonneg_right _ hX0.le
    have hl := Real.log_le_log ht0 htLe
    rw [Real.log_mul two_ne_zero hX0.ne', add_comm] at hl
    exact hl
  obtain ⟨hξne, hLne, hw_lt, hcoord, hylog⟩ :=
    logarithmicCoordinates_lower_of_parameter ht htx hX0 hLpos hratio
  let ξ : ℂ := -(X x : ℂ)
  let L : ℂ := (Real.log (X x) : ℂ)
  refine ⟨hξne, hLne, ?_, ?_, hw_lt, hcoord, hylog⟩
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hLpos.le, inv_eq_one_div,
      div_le_iff₀ hLpos]
    linarith
  · rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hX0.le, Real.norm_of_nonneg hLpos.le]
    exact hsmall'.le

/-- DLMF 4.13.11, the real branch `W₋₁` as `x → 0-`: with `L₁ = ln (-1/x)` and `L₂ = ln L₁`,
`W₋₁(x) = -L₁ - L₂ + ∑_{n < N} L₁^{-(n+1)} ∑_{m ≤ n} s(n+1, n+1-m) (-L₂)^{m+1}/(m+1)!` up to
`O((L₂/L₁)^{N+1})`, for every order `N`, where `s` are the Stirling numbers of the first kind. -/
@[dlmf 4.13.E11]
theorem lambertW_lower_asymptotic (N : ℕ) :
    Asymptotics.IsBigO (𝓝[<] (0 : ℝ))
      (fun x => lambertW (-1) x + Real.log (-1 / x) +
        Real.log (Real.log (-1 / x)) -
        ∑ n ∈ range N, (1 : ℂ) / (Real.log (-1 / x) : ℂ) ^ (n + 1) *
          ∑ m ∈ range (n + 1), (Nat.stirlingFirst (n + 1) (n + 1 - m) : ℂ) *
            (-Real.log (Real.log (-1 / x)) : ℂ) ^ (m + 1) / (m + 1).factorial)
      (fun x => (Real.log (Real.log (-1 / x)) : ℂ) ^ (N + 1) /
        (Real.log (-1 / x) : ℂ) ^ (N + 1)) := by
  refine Asymptotics.IsBigO.of_bound (2 * 4 ^ (N + 1)) ?_
  filter_upwards [eventually_logarithmicCoordinates_lower] with x hx
  let X := Real.log (-1 / x)
  let ξ := -(X : ℂ)
  let L : ℂ := (Real.log X : ℂ)
  let y := lambertW (-1) x + X + L
  let w := (L - y) / ξ
  let f : ℕ → ℂ := fun n => (1 : ℂ) / (X : ℂ) ^ (n + 1) *
    ∑ m ∈ range (n + 1), (Nat.stirlingFirst (n + 1) (n + 1 - m) : ℂ) *
      (-Real.log X : ℂ) ^ (m + 1) / (m + 1).factorial
  obtain ⟨hξ, hL, hsmallL, hsmallτ, hw, hcoord, hy⟩ := hx
  have hy' : y = -Complex.log (1 - w) := hy
  have hseries : HasSum (fun n : ℕ =>
      logarithmicCorrectionCoefficient L⁻¹ n * (L / ξ) ^ (n + 1)) y := by
    rw [hy']
    exact hasSum_logarithmicCorrection_of_eq_mul hsmallL hsmallτ hw hcoord
  have heq (n : ℕ) : logarithmicCorrectionCoefficient L⁻¹ n * (L / ξ) ^ (n + 1) = f n := by
    rw [logarithmicCorrectionCoefficient_mul_pow_eq hξ hL]
    dsimp only [f, ξ, L]
    rw [neg_pow (X : ℂ), div_mul_eq_mul_div]
    have hp : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hX : (X : ℂ) ≠ 0 := neg_ne_zero.mp hξ
    field_simp [hp, hX]
    simp only [X, neg_div]
  have hsum : HasSum f y := hseries.congr_fun (fun n => (heq n).symm)
  have hbound (n : ℕ) : ‖f n‖ ≤ (4 * ‖L / ξ‖) ^ (n + 1) := by
    rw [← heq, norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_logarithmicCorrectionCoefficient_le hsmallL n)
      (pow_nonneg (norm_nonneg _) _)
  have hsmallτ' : ‖L / ξ‖ ≤ 1 / 8 := hsmallτ
  have h := norm_sub_sum_range_le_of_hasSum_geometric (norm_nonneg _) hsmallτ' hsum hbound N
  have hτ : ‖L / ξ‖ = ‖L / (X : ℂ)‖ := by dsimp only [ξ]; rw [norm_div, norm_div, norm_neg]
  rw [hτ] at h
  rw [← div_pow, norm_pow]
  exact h

/-- Real part at least one implies membership in the principal slit plane. -/
private lemma mem_slitPlane_of_one_le_re {v : ℂ} (hv : 1 ≤ v.re) : v ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le hv))

/-- The principal logarithm is Lipschitz on each closed right half-plane. -/
private lemma norm_log_sub_log_le {a : ℝ} (ha : 0 < a) {v w : ℂ}
    (hv : a ≤ v.re) (hw : a ≤ w.re) :
    ‖Complex.log w - Complex.log v‖ ≤ a⁻¹ * ‖w - v‖ := by
  refine (convex_halfSpace_re_ge (r := a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => z⁻¹) (fun z hz => ?_) (fun z hz => ?_) hv hw
  · exact (hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (ha.trans_le hz)))).hasDerivWithinAt
  · rw [norm_inv]
    exact (inv_le_inv₀ (ha.trans_le (hz.trans (re_le_norm z))) ha).mpr
      (hz.trans (re_le_norm z))

/-- A root over the closed parameter disk cannot touch the line `Re v = 1`. -/
private lemma one_lt_re_of_logarithmicEquation {u : ℝ} (hu : 1 < u) {ζ v : ℂ}
    (hζ : ‖ζ‖ ≤ 1) (hv : 1 ≤ v.re) (heq : v + ζ * Complex.log v = u) : 1 < v.re := by
  by_contra! h
  have hre : v.re = 1 := le_antisymm h hv
  have hlog : ‖Complex.log v‖ ≤ ‖v - 1‖ := by
    simpa using norm_log_sub_log_le one_pos (v := 1) (w := v) (by simp) hv
  have hle : ‖(u : ℂ) - v‖ ≤ ‖v - 1‖ := by
    have e : (u : ℂ) - v = ζ * Complex.log v := by rw [← heq]; ring
    rw [e, norm_mul]
    exact (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)).trans (by simpa using hlog)
  have he := Complex.sq_norm_sub_sq_re ((u : ℂ) - v)
  have he' := Complex.sq_norm_sub_sq_re (v - 1)
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, hre, sub_self, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, zero_sub, neg_sq] at he he'
  have hsq := sq_le_sq' (show -‖v - 1‖ ≤ ‖(u : ℂ) - v‖ by
    linarith [norm_nonneg (v - 1), norm_nonneg ((u : ℂ) - v)]) hle
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]

/-- The roots over the closed parameter disk stay in a bounded part of the half-plane. -/
private lemma norm_le_of_logarithmicEquation {u : ℝ} (hu : 1 < u) {ζ v : ℂ}
    (hζ : ‖ζ‖ ≤ 1) (hv : 1 ≤ v.re) (heq : v + ζ * Complex.log v = u) :
    ‖v‖ ≤ 2 * (u + π) := by
  have hn := hv.trans (re_le_norm v)
  have hn0 := zero_lt_one.trans_le hn
  have hlog := norm_log_le_log_norm_add_pi hn
  have hreal := log_le_half_of_pos hn0
  have htriangle : ‖v‖ ≤ u + ‖Complex.log v‖ := by
    calc
      ‖v‖ = ‖(u : ℂ) - ζ * Complex.log v‖ := by rw [← heq]; ring_nf
      _ ≤ ‖(u : ℂ)‖ + ‖ζ * Complex.log v‖ := norm_sub_le _ _
      _ ≤ u + ‖Complex.log v‖ := by
        rw [Complex.norm_of_nonneg (zero_lt_one.trans hu).le, norm_mul]
        simpa using mul_le_mul_of_nonneg_right hζ (norm_nonneg (Complex.log v))
  linarith

/-- Two right-half-plane roots coincide when the parameter norm is below both real parts. -/
private lemma logarithmicEquation_unique {u : ℝ} {ζ v w : ℂ}
    (hv : ‖ζ‖ < v.re) (hw : ‖ζ‖ < w.re)
    (hev : v + ζ * Complex.log v = u) (hew : w + ζ * Complex.log w = u) : v = w := by
  by_contra hne
  let a := min v.re w.re
  have hζ : ‖ζ‖ < a := lt_min hv hw
  have ha := (norm_nonneg ζ).trans_lt hζ
  have hlog := norm_log_sub_log_le ha (min_le_left v.re w.re) (min_le_right v.re w.re)
  have hnorm : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdiff : w - v = -(ζ * (Complex.log w - Complex.log v)) := by linear_combination hew - hev
  have hle : ‖w - v‖ ≤ ‖ζ‖ * (a⁻¹ * ‖w - v‖) := by
    conv_lhs => rw [hdiff, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left hlog (norm_nonneg ζ)
  have hsmall : ‖ζ‖ * a⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ ha, one_mul]
    exact hζ
  have := mul_lt_mul_of_pos_right hsmall hnorm
  rw [mul_assoc, one_mul] at this
  linarith

/-- The inverse parameter `(u-v)/log v` of the logarithmic equation. -/
private def logarithmicParameter (u : ℝ) (v : ℂ) : ℂ := ((u : ℂ) - v) / Complex.log v

/-- A point with real part greater than one cannot have zero logarithm. -/
private lemma log_ne_zero_of_one_lt_re {v : ℂ} (hv : 1 < v.re) : Complex.log v ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [log_re, zero_re] at he
  exact (Real.log_pos (hv.trans_le (re_le_norm v))).ne' he

/-- The parameter equation is equivalent to `v + ζ log v = u`. -/
private lemma logarithmicEquation_parameter {u : ℝ} {v ζ : ℂ} (hv : 1 < v.re) :
    logarithmicParameter u v = ζ ↔ v + ζ * Complex.log v = u := by
  rw [logarithmicParameter, div_eq_iff (log_ne_zero_of_one_lt_re hv)]
  constructor <;> intro h <;> linear_combination -h

/-- Differentiate the parameter quotient in the strict sense. -/
private lemma hasStrictDerivAt_logarithmicParameter (u : ℝ) {v : ℂ} (hv : 1 < v.re) :
    HasStrictDerivAt (logarithmicParameter u)
      (-(1 + logarithmicParameter u v / v) / Complex.log v) v := by
  have hlog := hasStrictDerivAt_log (mem_slitPlane_of_one_le_re hv.le)
  have hne := log_ne_zero_of_one_lt_re hv
  have h := ((hasStrictDerivAt_id v).const_sub (u : ℂ)).div hlog hne
  have heq : -(1 + logarithmicParameter u v / v) / Complex.log v =
      (-1 * Complex.log v - ((u : ℂ) - v) * v⁻¹) / Complex.log v ^ 2 := by
    unfold logarithmicParameter
    field_simp [hne]
    ring
  rw [heq]
  exact h

/-- The parameter derivative does not vanish on its domain. -/
private lemma derivative_logarithmicParameter_ne_zero {u : ℝ} {v : ℂ}
    (hv : 1 < v.re) (hp : ‖logarithmicParameter u v‖ < v.re) :
    -(1 + logarithmicParameter u v / v) / Complex.log v ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.mpr ?_) (log_ne_zero_of_one_lt_re hv)
  intro h
  have hnorm : ‖logarithmicParameter u v / v‖ < 1 := by
    rw [norm_div, div_lt_iff₀ (zero_lt_one.trans (hv.trans_le (re_le_norm v))), one_mul]
    exact hp.trans_le (re_le_norm v)
  have hneg : logarithmicParameter u v / v = -1 := by linear_combination h
  rw [hneg, norm_neg, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

/-- The right-half-plane region where the parameter norm is below the real part of `v`. -/
private def logarithmicParameterDomain (u : ℝ) : Set ℂ :=
  {v | 1 < v.re ∧ ‖logarithmicParameter u v‖ < v.re}

/-- Both strict domain inequalities persist in a neighborhood. -/
private lemma isOpen_logarithmicParameterDomain (u : ℝ) :
    IsOpen (logarithmicParameterDomain u) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have h : logarithmicParameterDomain u =
      {w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖logarithmicParameter u w‖ < w.re} := rfl
  change 1 < v.re ∧ ‖logarithmicParameter u v‖ < v.re at hv
  rw [h]
  have hcont := (hasStrictDerivAt_logarithmicParameter u hv.1).hasDerivAt.continuousAt.norm
  exact inter_mem
    ((isOpen_lt continuous_const continuous_re).mem_nhds hv.1)
    (hcont.tendsto.eventually_lt continuous_re.continuousAt.tendsto hv.2)

/-- Local invertibility makes the image of the parameter domain open. -/
private lemma isOpen_image_logarithmicParameter (u : ℝ) :
    IsOpen (logarithmicParameter u '' logarithmicParameterDomain u) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  have hd := (isOpen_logarithmicParameterDomain u).mem_nhds hv
  have hm := image_mem_map (m := logarithmicParameter u) hd
  rwa [(hasStrictDerivAt_logarithmicParameter u hv.1).map_nhds_eq
    (derivative_logarithmicParameter_ne_zero hv.1 hv.2)] at hm

/-- The half-plane roots over the closed unit disk have a closed parameter projection. -/
private lemma isClosed_logarithmicParameter_image_inter_closedBall {u : ℝ} (hu : 1 < u) :
    IsClosed (closedBall (0 : ℂ) 1 ∩ (logarithmicParameter u '' logarithmicParameterDomain u)) := by
  let O := logarithmicParameter u '' logarithmicParameterDomain u
  let B := closedBall (0 : ℂ) 1
  let C := closedBall (0 : ℂ) (2 * (u + π)) ∩ {v : ℂ | 1 ≤ v.re}
  let G := {p : ℂ × ℂ | p ∈ B ×ˢ C ∧ p.2 + p.1 * Complex.log p.2 = u}
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  have hBC : IsCompact (B ×ˢ C) := (isCompact_closedBall _ _).prod hC
  have hcont : ContinuousOn (fun p : ℂ × ℂ => p.2 + p.1 * Complex.log p.2) (B ×ˢ C) := by
    refine continuous_snd.continuousOn.add (continuous_fst.continuousOn.mul ?_)
    exact fun p hp => ((hasDerivAt_log (mem_slitPlane_of_one_le_re hp.2.2)).continuousAt.comp
      continuous_snd.continuousAt).continuousWithinAt
  have hG : IsCompact G := by
    have hclosed := hBC.isClosed.isClosed_eq hcont (continuousOn_const (c := (u : ℂ)))
    exact hBC.of_isClosed_subset hclosed fun _ hp => hp.1
  have hGproj : Prod.fst '' G = B ∩ O := by
    ext ζ
    constructor
    · rintro ⟨⟨p, v⟩, ⟨⟨hp, hv⟩, heq⟩, rfl⟩
      have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp
      have h := one_lt_re_of_logarithmicEquation hu hp' hv.2 heq
      have hparam := (logarithmicEquation_parameter h).mpr heq
      exact ⟨hp, v, ⟨h, by rw [hparam]; exact hp'.trans_lt h⟩, hparam⟩
    · rintro ⟨hp, v, hv, rfl⟩
      have heq := (logarithmicEquation_parameter (u := u) hv.1).mp rfl
      have hnorm := norm_le_of_logarithmicEquation hu (mem_closedBall_zero_iff.mp hp) hv.1.le heq
      exact ⟨⟨logarithmicParameter u v, v⟩,
        ⟨⟨hp, mem_closedBall_zero_iff.mpr hnorm, hv.1.le⟩, heq⟩, rfl⟩
  exact hGproj ▸ (hG.image continuous_fst).isClosed

/-- Connectedness of the closed parameter disk gives a root at every point of the disk. -/
private lemma closedBall_subset_image_logarithmicParameter {u : ℝ} (hu : 1 < u) :
    closedBall (0 : ℂ) 1 ⊆ logarithmicParameter u '' logarithmicParameterDomain u := by
  let O := logarithmicParameter u '' logarithmicParameterDomain u
  let B := closedBall (0 : ℂ) 1
  have hO : IsOpen O := isOpen_image_logarithmicParameter u
  have hclosed : IsClosed (B ∩ O) := isClosed_logarithmicParameter_image_inter_closedBall hu
  have hzero : (0 : ℂ) ∈ O := by
    refine ⟨(u : ℂ), ⟨by simpa using hu, ?_⟩, by simp [logarithmicParameter]⟩
    simpa [logarithmicParameter] using zero_lt_one.trans hu
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp isPreconnected_closedBall
  have hp : (Subtype.val : B → ℂ) ⁻¹' (B ∩ O) = Subtype.val ⁻¹' O := by ext v; simp
  have hc : IsClopen ((Subtype.val : B → ℂ) ⁻¹' O) :=
    ⟨hp ▸ hclosed.preimage continuous_subtype_val, hO.preimage continuous_subtype_val⟩
  have hne : ((Subtype.val : B → ℂ) ⁻¹' O).Nonempty :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, hzero⟩
  intro ζ hζ
  have hmem : (⟨ζ, hζ⟩ : B) ∈ (Subtype.val : B → ℂ) ⁻¹' O := by rw [hc.eq_univ hne]; trivial
  exact hmem

/-- The logarithmic equation has a holomorphic solution on a disk of radius greater than one. -/
private theorem exists_logarithmicEquationSolution {u : ℝ} (hu : 1 < u) :
    ∃ (R : ℝ) (v : ℂ → ℂ), 1 < R ∧ AnalyticOnNhd ℂ v (ball 0 R) ∧
      ∀ ζ ∈ ball 0 R, 1 < (v ζ).re ∧ ‖ζ‖ < (v ζ).re ∧ v ζ + ζ * Complex.log (v ζ) = u := by
  let O := logarithmicParameter u '' logarithmicParameterDomain u
  have hO : IsOpen O := isOpen_image_logarithmicParameter u
  have hBO : closedBall (0 : ℂ) 1 ⊆ O := closedBall_subset_image_logarithmicParameter hu
  obtain ⟨ε, hε, hball⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hBO
  rw [thickening_closedBall hε zero_le_one] at hball
  let R := 1 + ε
  have hR : 1 < R := by dsimp [R]; linarith
  have hRO : ball (0 : ℂ) R ⊆ O := by simpa [R, add_comm] using hball
  classical
  let v : ℂ → ℂ := fun ζ => if h : ζ ∈ O then h.choose else 0
  have hv (ζ : ℂ) (hζ : ζ ∈ O) : v ζ ∈ logarithmicParameterDomain u ∧
      logarithmicParameter u (v ζ) = ζ := by simpa [v, hζ] using hζ.choose_spec
  have hdiff : DifferentiableOn ℂ v O := by
    intro ζ hζ
    obtain ⟨hdomain, heq⟩ := hv ζ hζ
    have hd := hasStrictDerivAt_logarithmicParameter u hdomain.1
    have hn := derivative_logarithmicParameter_ne_zero hdomain.1 hdomain.2
    have hleft : ∀ᶠ w in 𝓝 (v ζ), v (logarithmicParameter u w) = w := by
      filter_upwards [(isOpen_logarithmicParameterDomain u).mem_nhds hdomain] with w hw
      obtain ⟨hw', hew⟩ := hv (logarithmicParameter u w) ⟨w, hw, rfl⟩
      have hewnorm := congrArg (fun z : ℂ => ‖z‖) hew
      have hnorm : ‖logarithmicParameter u w‖ < (v (logarithmicParameter u w)).re :=
        hewnorm.symm.le.trans_lt hw'.2
      have hw₁ : v (logarithmicParameter u w) + logarithmicParameter u w *
          Complex.log (v (logarithmicParameter u w)) = u :=
        (logarithmicEquation_parameter hw'.1).mp hew
      have hw₂ : w + logarithmicParameter u w * Complex.log w = u :=
        (logarithmicEquation_parameter (u := u) hw.1).mp rfl
      exact logarithmicEquation_unique hnorm hw.2 hw₁ hw₂
    have hdv := (hd.to_local_left_inverse hn hleft).hasDerivAt.differentiableAt
    rw [heq] at hdv
    exact hdv.differentiableWithinAt
  refine ⟨R, v, hR, (hdiff.analyticOnNhd hO).mono hRO, fun ζ hζ => ?_⟩
  obtain ⟨hdomain, heq⟩ := hv ζ (hRO hζ)
  have hnorm : ‖ζ‖ < (v ζ).re :=
    (congrArg (fun z : ℂ => ‖z‖) heq).symm.le.trans_lt hdomain.2
  exact ⟨hdomain.1, hnorm, (logarithmicEquation_parameter hdomain.1).mp heq⟩

/-- The logarithmic correction has the Lagrange series near zero for any fixed coefficient. -/
private lemma hasSum_logarithmicCorrection_near_zero (ℓ : ℂ) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ τ : ℂ, w = τ * logarithmicCorrectionCoordinate ℓ w →
      HasSum (fun n : ℕ => logarithmicCorrectionCoefficient ℓ n * τ ^ (n + 1))
        (-Complex.log (1 - w)) := by
  let Ψ := logarithmicCorrectionCoordinate ℓ
  let G : ℂ → ℂ := fun z => -Complex.log (1 - z)
  let h : ℂ → ℂ := fun z => z / Ψ z
  have hunit : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hΨ := analyticOnNhd_logarithmicCorrectionCoordinate ℓ 0 hunit
  have hΨ0 : Ψ 0 = 1 := by simp [Ψ, logarithmicCorrectionCoordinate]
  have hΨne : Ψ 0 ≠ 0 := by rw [hΨ0]; exact one_ne_zero
  have hG : AnalyticAt ℂ G 0 := (analyticOnNhd_logarithmCoordinate 0 hunit).neg
  have hh : AnalyticAt ℂ h 0 := analyticAt_id.div hΨ hΨne
  have hh0 : h 0 = 0 := zero_div _
  have hderiv : deriv h 0 = 1 := by
    have hd := ((hasDerivAt_id (0 : ℂ)).div hΨ.differentiableAt.hasDerivAt hΨne).deriv
    change deriv h 0 = (1 * Ψ 0 - 0 * deriv Ψ 0) / Ψ 0 ^ 2 at hd
    simpa [hΨ0] using hd
  have hG0 : G 0 = 0 := by simp [G]
  obtain ⟨ε, hε, hseries⟩ := Complex.hasSum_lagrangeInversion hh hh0
    (by rw [hderiv]; exact one_ne_zero) hG
  have hds (z : ℂ) : (dslope h 0 z)⁻¹ = Ψ z := by
    by_cases hz : z = 0
    · simp [hz, dslope_same, hderiv, hΨ0]
    · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, hh0, sub_zero]
      dsimp [h]
      simp only [div_eq_mul_inv]
      rw [mul_comm z (Ψ z)⁻¹, mul_assoc, mul_inv_cancel₀ hz, mul_one, inv_inv]
  have hcoef (n : ℕ) :
      iteratedDeriv n (fun z => deriv G z * (dslope h 0 z)⁻¹ ^ (n + 1)) 0 / (n + 1).factorial =
        logarithmicCorrectionCoefficient ℓ n := by
    have heq : (fun z => deriv G z * (dslope h 0 z)⁻¹ ^ (n + 1)) =ᶠ[𝓝 0]
        fun z => (1 - z)⁻¹ * logarithmicCorrectionCoordinate ℓ z ^ (n + 1) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      rw [hds, (hasDerivAt_neg_log_one_sub hz).deriv]
    rw [heq.iteratedDeriv_eq, logarithmicCorrectionCoefficient]
  filter_upwards [ball_mem_nhds (0 : ℂ) hε, hΨ.continuousAt.eventually_ne hΨne]
    with w hw hwne τ heq
  have hτ : h w = τ := (div_eq_iff hwne).mpr heq
  simpa only [hcoef, hτ, hG0, sub_zero, G] using hseries w (mem_ball_zero_iff.mp hw)

/-- The Lagrange series agrees locally with the correction on the principal branch. -/
private lemma eventually_hasSum_principalLogarithmicCorrection {x : ℝ} (hx : Real.exp 1 < x)
    {R : ℝ} (hR : 1 < R) {v : ℂ → ℂ} (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hroot : ∀ ζ ∈ ball 0 R, 1 < (v ζ).re ∧
      v ζ + ζ * Complex.log (v ζ) = Real.log x) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => lambertAsymptoticTerm 0 x n * z ^ (n + 1))
      ((Real.log (Real.log x) : ℂ) - Complex.log (v z)) := by
  let u := Real.log x
  let L : ℂ := Real.log u
  let w : ℂ → ℂ := fun z => 1 - v z / (u : ℂ)
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hu : 1 < u := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hune : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
  have hLne : L ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hu).ne'
  have hXi : lambertXi 0 (x : ℂ) = u := by simp [lambertXi, u, ← ofReal_log hx0.le]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (zero_lt_one.trans hR)
  have hv0 : v 0 = u := by simpa using (hroot 0 h0).2
  have hw0 : w 0 = 0 := by simp [w, hv0, hune]
  have hwcont : ContinuousAt w 0 := continuousAt_const.sub ((hv 0 h0).continuousAt.div_const _)
  have he := hasSum_logarithmicCorrection_near_zero L⁻¹
  rw [← hw0] at he
  filter_upwards [hwcont.tendsto.eventually he, ball_mem_nhds (0 : ℂ) (zero_lt_one.trans hR)]
    with z hz hzball
  have hvne : v z ≠ 0 := by
    intro h
    have hb := (hroot z hzball).1
    rw [h, zero_re] at hb
    exact (not_lt_of_ge zero_le_one) hb
  have hlog : Complex.log (1 - w z) = Complex.log (v z) - L := by
    have hw : 1 - w z = v z / (u : ℂ) := by simp [w]
    rw [hw, div_eq_mul_inv, ← ofReal_inv, log_mul_ofReal _ (inv_pos.mpr hu0) _ hvne,
      Real.log_inv, ofReal_neg]
    dsimp only [L]
    ring
  have heq : w z = (z * (L / (u : ℂ))) * logarithmicCorrectionCoordinate L⁻¹ (w z) := by
    rw [logarithmicCorrectionCoordinate, hlog]
    dsimp only [w]
    field_simp [hune, hLne]
    linear_combination -(hroot z hzball).2
  have hG : -Complex.log (1 - w z) = L - Complex.log (v z) := by rw [hlog]; simp [neg_sub]
  rw [← hG]
  refine (hz _ heq).congr_fun fun n => ?_
  symm
  rw [mul_pow]
  calc
    logarithmicCorrectionCoefficient L⁻¹ n * (z ^ (n + 1) * (L / (u : ℂ)) ^ (n + 1)) =
        (logarithmicCorrectionCoefficient L⁻¹ n * (L / (u : ℂ)) ^ (n + 1)) * z ^ (n + 1) := by
      ring
    _ = _ := by
      rw [logarithmicCorrectionCoefficient_mul_pow_eq hune hLne, lambertAsymptoticTerm_def, hXi]
      have hLu : Complex.log (u : ℂ) = L := (ofReal_log hu0.le).symm
      rw [hLu]

/-- On the parameter disk, the logarithmic equation has the Stirling expansion at zero. -/
private lemma hasSum_principalLogarithmicCorrection {x : ℝ} (hx : Real.exp 1 < x)
    {R : ℝ} (hR : 1 < R) {v : ℂ → ℂ} (hv : AnalyticOnNhd ℂ v (ball 0 R))
    (hroot : ∀ ζ ∈ ball 0 R, 1 < (v ζ).re ∧
      v ζ + ζ * Complex.log (v ζ) = Real.log x) {ζ : ℂ} (hζ : ζ ∈ ball 0 R) :
    HasSum (fun n : ℕ => lambertAsymptoticTerm 0 x n * ζ ^ (n + 1))
      ((Real.log (Real.log x) : ℂ) - Complex.log (v ζ)) := by
  let F : ℂ → ℂ := fun z => (Real.log (Real.log x) : ℂ) - Complex.log (v z)
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else lambertAsymptoticTerm 0 x (n - 1)
  have hF : DifferentiableOn ℂ F (ball 0 R) := by
    intro z hz
    have hcut : v z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans (hroot z hz).1))
    exact (analyticAt_const.sub ((hv z hz).clog hcut)).differentiableAt.differentiableWithinAt
  have hshift (z : ℂ) :
      HasSum (fun n : ℕ => c n * z ^ n) (F z) ↔
      HasSum (fun n : ℕ => lambertAsymptoticTerm 0 x n * z ^ (n + 1)) (F z) := by
    simpa [c] using
      (hasSum_nat_add_iff (f := fun n : ℕ => c n * z ^ n) (g := F z) 1).symm
  have hnear : ∀ᶠ z in 𝓝 0, HasSum (fun n : ℕ => c n * z ^ n) (F z) := by
    filter_upwards [eventually_hasSum_principalLogarithmicCorrection hx hR hv hroot]
      with z hz
    exact (hshift z).mpr hz
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 hnear
  exact (hshift ζ).mp (Complex.lagB_hasSum_of_differentiableOn hδ hF
    (fun z hz => hsmall (mem_ball.mp hz)) hζ)

/-- At the left endpoint all logarithmic correction terms vanish. -/
private lemma lambertW_asymptotic_hasSum_at_exp_one :
    HasSum (lambertAsymptoticTerm 0 (Real.exp 1))
      (lambertW 0 (Real.exp 1) - lambertXi 0 (Real.exp 1) +
        Complex.log (lambertXi 0 (Real.exp 1))) := by
  have hXi : lambertXi 0 (Real.exp 1) = 1 := by
    rw [lambertXi, Int.cast_zero, mul_zero, add_zero, ← ofReal_log (Real.exp_pos (1 : ℝ)).le,
      Real.log_exp, ofReal_one]
  have hW : lambertW 0 (Real.exp 1) = 1 := by
    simpa using lambertW_exp_inverse (x := 1) (by norm_num)
  rw [hXi, hW]
  have hfn : lambertAsymptoticTerm 0 (Real.exp 1) = fun _ => 0 := by
    funext n
    rw [lambertAsymptoticTerm_def, hXi]
    simp
  rw [hfn]
  simp

/-- For the real principal branch convergence already holds at e. -/
@[dlmf 4.13.E10]
theorem lambertW_asymptotic_real_converges {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Summable (fun n => ‖lambertAsymptoticTerm 0 x n‖) ∧
    HasSum (lambertAsymptoticTerm 0 x)
      (lambertW 0 x - lambertXi 0 x + Complex.log (lambertXi 0 x)) := by
  obtain rfl | hx' := hx.eq_or_lt
  · exact ⟨lambertW_asymptotic_hasSum_at_exp_one.summable.norm,
      lambertW_asymptotic_hasSum_at_exp_one⟩
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx'
  have hu : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx'
  obtain ⟨R, v, hR, hv, hroot⟩ := exists_logarithmicEquationSolution hu
  have hseries {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R) := hasSum_principalLogarithmicCorrection
    hx' hR hv (fun z hz => ⟨(hroot z hz).1, (hroot z hz).2.2⟩) hζ
  have h1 : (1 : ℂ) ∈ ball 0 R := by rwa [mem_ball_zero_iff, norm_one]
  have hs : HasSum (lambertAsymptoticTerm 0 x)
      ((Real.log (Real.log x) : ℂ) - Complex.log (v 1)) := by
    simpa using hseries h1
  refine ⟨hs.summable.norm, ?_⟩
  have hW1 : lambertW 0 (Real.exp 1) = 1 := by
    simpa using lambertW_exp_inverse (x := 1) (by norm_num)
  have hmono := lambertW_real_nonnegative.1
    (mem_Ici.mpr (Real.exp_pos 1).le) (mem_Ici.mpr hx0.le) hx'
  dsimp only at hmono
  rw [hW1, one_re] at hmono
  let y := (lambertW 0 (x : ℂ)).re
  have hy : 1 < y := hmono
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hW : (y : ℂ) = lambertW 0 (x : ℂ) := by
    apply Complex.ext
    · simp [y]
    · simpa using (lambertW_real_nonnegative.2 x hx0.le).1.symm
  have hy_eq := ((lambertW_real_nonnegative.2 x hx0.le).2.2 y).mpr hW
  have hylog : y + Real.log y = Real.log x := by
    rw [← hy_eq, Real.log_mul hy0.ne' (Real.exp_ne_zero _), Real.log_exp]; ring
  have hyeq : (y : ℂ) + (1 : ℂ) * Complex.log (y : ℂ) = (Real.log x : ℂ) := by
    rw [one_mul, ← ofReal_log hy0.le, ← ofReal_add, hylog]
  have hv1 : v 1 = lambertW 0 (x : ℂ) := by
    rw [← hW]
    exact logarithmicEquation_unique (hroot 1 h1).2.1 (by simpa using hy) (hroot 1 h1).2.2 hyeq
  have hXi : lambertXi 0 (x : ℂ) = (Real.log x : ℂ) := by
    simp [lambertXi, ← ofReal_log hx0.le]
  have heq : (Real.log (Real.log x) : ℂ) - Complex.log (v 1) =
      lambertW 0 (x : ℂ) - lambertXi 0 (x : ℂ) + Complex.log (lambertXi 0 (x : ℂ)) := by
    rw [hXi, ← ofReal_log (zero_lt_one.trans hu).le, hv1, ← hW, ← ofReal_log hy0.le]
    have hylog' := congrArg (fun t : ℝ => (t : ℂ)) hylog
    rw [ofReal_add] at hylog'
    linear_combination -hylog'
  rwa [← heq]

end DLMF.Elementary
