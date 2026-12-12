module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.NormalizedModes
import all DLMF.Mathieu.PeriodicExpansion.ModeParity
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricData
import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Period-integral pairings for weighted Mathieu columns

The period integral against a Mathieu kernel gives a bounded row on weighted coefficients. The
rows are dual to the normalized Mathieu columns. In particular `periodicMathieuRow_normalized`
gives one for matching indices and zero for distinct indices.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- Evaluating a normalized Mathieu column gives the mode divided by its amplitude. -/
private theorem periodicModeEvaluation_normalized {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ)
    {z : ℂ} (hz : |z.im| ≤ s) :
    periodicModeEvaluation hz (periodicNormalizedMathieuMode hs q n) =
      (periodicModeAmplitude hs q n)⁻¹ * periodicMathieuMode q n z := by
  rw [periodicNormalizedMathieuMode, map_smul, smul_eq_mul]
  congr 1
  apply periodicModeEvaluation_trigData
  exact hasSum_periodicFourier (c := s + 1)
    (isMathieuSolution_periodicMathieuMode q n).differentiable.differentiableOn
    (fun z _ => periodicMathieuMode_periodic q n z) (lt_of_le_of_lt hz (by linarith))

/-- The trigonometric mode divided by its Fourier weight on the real axis. -/
private def periodicModeKernel (s : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  periodicTrigMode m (t : ℂ) / (periodicFourierWeight s m : ℂ)

/-- The weighted trigonometric kernel varies continuously with the real argument. -/
private theorem continuous_periodicModeKernel (s : ℝ) (m : ℤ) :
    Continuous (periodicModeKernel s m) := by
  change Continuous (fun t : ℝ => periodicTrigMode m (t : ℂ) / (periodicFourierWeight s m : ℂ))
  by_cases hm : m < 0
  · simp only [periodicTrigMode, hm, ↓reduceIte]
    fun_prop
  · simp only [periodicTrigMode, hm, ↓reduceIte]
    fun_prop

/-- For nonnegative weight parameter the kernel has norm at most one. -/
private theorem norm_periodicModeKernel_le {s : ℝ} (hs : 0 ≤ s) (m : ℤ) (t : ℝ) :
    ‖periodicModeKernel s m t‖ ≤ 1 :=
  norm_periodicTrigMode_div_le (z := (t : ℂ)) (by simpa only [ofReal_im, abs_zero] using hs) m

/-- Integrating the kernels against a continuous function gives a bound uniform in frequency. -/
private theorem exists_periodicIntegralRow_bound {s : ℝ} (hs : 0 ≤ s)
    {F : ℝ → ℂ} (hF : Continuous F) :
    ∃ B : ℝ, ∀ m : ℤ, ‖∫ t in (0 : ℝ)..2 * π, periodicModeKernel s m t * F t‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨C * |2 * π - 0|, fun m => intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => ?_)⟩
  rw [uIoc_of_le (by positivity)] at ht
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_periodicModeKernel_le hs m t)).trans
    (hC t (Ioc_subset_Icc_self ht))

/-- The bounded linear functional pairing a weighted Fourier series with a continuous function. -/
private def periodicIntegralRow {s : ℝ} (hs : 0 ≤ s) {F : ℝ → ℂ} (hF : Continuous F) :
    ModeL1 →L[ℂ] ℂ :=
  modeSynthesis (fun m => ∫ t in (0 : ℝ)..2 * π, periodicModeKernel s m t * F t)
    (Classical.choose_spec (exists_periodicIntegralRow_bound hs hF))

/-- Integration against the test function commutes with weighted Fourier synthesis. -/
private theorem periodicIntegralRow_apply {s : ℝ} (hs : 0 ≤ s) {F : ℝ → ℂ} (hF : Continuous F)
    (x : ModeL1) :
    periodicIntegralRow hs hF x = ∫ t in (0 : ℝ)..2 * π,
      periodicModeEvaluation (z := (t : ℂ))
        (by simpa only [ofReal_im, abs_zero] using hs) x * F t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hF.continuousOn
  have hD := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2 * π) (μ := volume)
    (F := fun m : ℤ => fun t : ℝ => x m * periodicModeKernel s m t * F t)
    (f := fun t => periodicModeEvaluation (z := (t : ℂ))
      (by simpa only [ofReal_im, abs_zero] using hs) x * F t)
    (fun m _ => ‖x m‖ * C)
    (fun m => ((continuous_const.mul (continuous_periodicModeKernel s m)).mul
      hF).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun t ht => by
      rw [uIoc_of_le (by positivity)] at ht
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_periodicModeKernel_le hs m t)).trans
          (hC t (Ioc_subset_Icc_self ht))) (norm_nonneg _))
    (Eventually.of_forall fun _ _ => (modeL1_summable_norm x).mul_right C)
    (intervalIntegrable_const)
    (Eventually.of_forall fun t _ => by
      have ht : |((t : ℝ) : ℂ).im| ≤ s := by simpa only [ofReal_im, abs_zero] using hs
      have h := (summable_modeSynthesis (fun m => periodicModeKernel s m t)
        (norm_periodicTrigMode_div_le ht) x).of_norm.hasSum.mul_right (F t)
      simpa only [periodicModeEvaluation, modeSynthesis_apply, smul_eq_mul, periodicModeKernel]
        using h)
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hD
  rw [periodicIntegralRow, modeSynthesis_apply]
  simpa only [smul_eq_mul] using hD.tsum_eq

/-- The Mathieu coefficient obtained by integration over a period and division by `π`. -/
private def periodicMathieuExpansionCoeff (q : ℝ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (1 / π : ℂ) * ∫ t in (0 : ℝ)..2 * π, f t * periodicMathieuMode q n t

/-- The period pairing scaled to extract the coefficient of a normalized Mathieu mode. -/
private def periodicMathieuRow {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) : ModeL1 →L[ℂ] ℂ :=
  (periodicModeAmplitude hs q n * (1 / π : ℂ)) •
    periodicIntegralRow hs
      ((isMathieuSolution_periodicMathieuMode q n).differentiable.continuous.comp continuous_ofReal)

/-- The row applied to Fourier data equals the amplitude times the Mathieu expansion coefficient.
-/
private theorem periodicMathieuRow_eq_integral {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ)
    (x : ModeL1) (f : ℂ → ℂ)
    (he : ∀ t : ℝ, periodicModeEvaluation (z := (t : ℂ))
      (by simpa only [ofReal_im, abs_zero] using hs) x = f t) :
    periodicMathieuRow hs q n x = periodicModeAmplitude hs q n *
      periodicMathieuExpansionCoeff q f n := by
  simp only [periodicMathieuRow, smul_apply, smul_eq_mul,
    periodicIntegralRow_apply, he, periodicMathieuExpansionCoeff, mul_assoc, Function.comp_apply]

/-- Pairing a row with a normalized column gives the Kronecker delta. -/
private theorem periodicMathieuRow_normalized {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n m : ℤ) :
    periodicMathieuRow hs q n (periodicNormalizedMathieuMode hs q m) = if m = n then 1 else 0 := by
  let A := periodicModeAmplitude hs q m
  let f (z : ℂ) := A⁻¹ * periodicMathieuMode q m z
  rw [periodicMathieuRow_eq_integral hs q n _ f
    (fun t => periodicModeEvaluation_normalized hs q m
      (by simpa only [ofReal_im, abs_zero] using hs))]
  simp only [periodicMathieuExpansionCoeff, f, mul_assoc, intervalIntegral.integral_const_mul,
    periodicMathieuMode_integral_pair]
  by_cases h : m = n
  · subst m
    dsimp only [A]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    field_simp [periodicModeAmplitude_ne_zero, ofReal_ne_zero.mpr Real.pi_ne_zero]
  · simp only [h, ↓reduceIte, mul_zero]

end DLMF.Mathieu
