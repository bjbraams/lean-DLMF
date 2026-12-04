/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Darboux's continuous-boundary coefficient principle

Andrews, Askey and Roy, *Special Functions*, Theorem 6.6.1. Coefficients are
identified by actual convergent power-series expansions inside the disk.
-/

public section

open Filter Metric
open scoped Topology NNReal ENNReal

namespace Complex

/-- If two power-series sums have a difference continuous on the closed disk,
their coefficient difference is little-o of the inverse radius power.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.6.1. -/
theorem isLittleO_coeff_sub_of_continuousOn_closedBall {r : ℝ} (hr : 0 < r)
    (f g : ℂ → ℂ) (a b : ℕ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => a n * z ^ n) (f z))
    (hg : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => b n * z ^ n) (g z))
    (hcont : ContinuousOn (fun z => f z - g z) (Metric.closedBall 0 r)) :
    (fun n => a n - b n) =o[atTop] (fun n : ℕ => (r : ℂ) ^ (-(n : ℤ))) := by
  have hps0 : ∀ {h : ℂ → ℂ} {c : ℕ → ℂ},
      (∀ z : ℂ, ‖z‖ < r → HasSum (fun n => c n * z ^ n) (h z)) → ∀ {ρ : ℝ≥0},
      0 < ρ → (ρ : ℝ) < r →
      HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ c) 0 ρ := by
    intro h c hh ρ hρ hρr
    refine ⟨?_, by simpa using hρ, ?_⟩
    · refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto (l := 0) ?_
      have hs := (hh (ρ : ℂ) (by simpa using hρr)).summable.tendsto_atTop_zero.norm
      rw [norm_zero] at hs
      refine (hs.congr fun n => ?_)
      simp [norm_pow]
    · intro y hy
      have hy' : ‖y‖ < r := by
        have : ‖y‖ < ρ := by simpa using hy
        exact this.trans hρr
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hh y hy'
  have hcauchy : ∀ (f : ℂ → ℂ) {R : ℝ}, R ≠ 0 → ∀ n : ℕ,
      (cauchyPowerSeries f 0 R).coeff n =
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          circleMap 0 R θ ^ (-(n : ℤ)) * f (circleMap 0 R θ) := by
    intro f R hR n
    have h := (cauchyPowerSeries f 0 R).apply_eq_pow_smul_coeff (n := n) (z := 1)
    rw [one_pow, one_smul] at h
    rw [← h, cauchyPowerSeries_apply, circleIntegral, smul_eq_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR
    simp only [deriv_circleMap, smul_eq_mul, sub_zero, zpow_neg, zpow_natCast]
    rw [div_pow, one_pow]
    field_simp
  set c : ℕ → ℂ := fun n => a n - b n
  set h : ℂ → ℂ := fun z => f z - g z
  have hh : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => c n * z ^ n) (h z) := fun z hz => by
    simpa [c, h, sub_mul] using (hf z hz).sub (hg z hz)
  set R : ℝ≥0 := ⟨r, hr.le⟩
  have hR : 0 < R := hr
  have hdiff : DifferentiableOn ℂ h (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    set ρ : ℝ≥0 := ⟨(‖z‖ + r) / 2, by positivity⟩
    have hps := hps0 hh (ρ := ρ)
      (show (0 : ℝ) < (‖z‖ + r) / 2 by positivity) (show (‖z‖ + r) / 2 < r by linarith)
    refine (hps.analyticAt_of_mem ?_).differentiableAt.differentiableWithinAt
    have : ‖z‖ < (‖z‖ + r) / 2 := by linarith
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact this
  have hDC : DiffContOnCl ℂ h (ball 0 r) := ⟨hdiff, by rwa [closure_ball 0 hr.ne']⟩
  have hC := hDC.hasFPowerSeriesOnBall (R := R) hR
  set R₂ : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hP := hps0 hh (ρ := R₂)
    (show (0 : ℝ) < r / 2 by positivity) (show r / 2 < r by linarith)
  have heq := hP.hasFPowerSeriesAt.eq_formalMultilinearSeries hC.hasFPowerSeriesAt
  have hcoef : ∀ n, c n * (r : ℂ) ^ n = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, exp (I * ((-(n : ℝ)) : ℝ) * θ) * h (circleMap 0 r θ) := by
    intro n
    have h1 := congrArg (fun p => FormalMultilinearSeries.coeff p n) heq
    simp only [FormalMultilinearSeries.coeff_ofScalars] at h1
    rw [h1, hcauchy h
      (by simp only [R]; exact hr.ne'), mul_comm,
      ← mul_assoc, mul_comm _ (2 * Real.pi : ℂ)⁻¹, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hr0 : (r : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
    have key : (r : ℂ) ^ n * circleMap 0 r θ ^ (-(n : ℤ)) =
        exp (I * ((-(n : ℝ)) : ℝ) * θ) := by
      rw [circleMap, zero_add, zpow_neg, zpow_natCast, mul_pow, ← Complex.exp_nat_mul, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hr0, one_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    change (r : ℂ) ^ n * (circleMap 0 r θ ^ (-(n : ℤ)) * h (circleMap 0 r θ)) = _
    rw [← mul_assoc, key]
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right le_sup_left
  have ht : Tendsto (fun n => c n * (r : ℂ) ^ n) atTop (𝓝 0) := by
    set q : ℝ → ℂ := (Set.Ioc 0 (2 * Real.pi)).indicator fun θ => h (circleMap 0 r θ)
    have hRL : Tendsto (fun x : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
        exp (I * x * θ) * h (circleMap 0 r θ)) (cocompact ℝ) (𝓝 0) := by
      have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hmap : Tendsto (fun x : ℝ => -(2 * Real.pi)⁻¹ * x) (cocompact ℝ) (cocompact ℝ) :=
        (Homeomorph.mulLeft₀ _ hc).isClosedEmbedding.tendsto_cocompact
      refine ((Real.tendsto_integral_exp_smul_cocompact q).comp hmap).congr fun x => ?_
      simp only [Function.comp_apply]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      funext t
      by_cases ht : t ∈ Set.Ioc 0 (2 * Real.pi)
      · simp only [q, Set.indicator_of_mem ht, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply]
        congr 1
        push_cast
        field_simp
      · simp [q, Set.indicator_of_notMem ht]
    have := (hRL.comp hneg).const_mul (2 * Real.pi : ℂ)⁻¹
    rw [mul_zero] at this
    exact this.congr fun n => (hcoef n).symm
  have hlo := ((Asymptotics.isLittleO_one_iff ℂ).2 ht).mul_isBigO
    (Asymptotics.isBigO_refl (fun n : ℕ => (r : ℂ) ^ (-(n : ℤ))) atTop)
  refine hlo.congr (fun n => ?_) (fun n => one_mul _)
  have hr0 : (r : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ hr0, mul_one]

end Complex
