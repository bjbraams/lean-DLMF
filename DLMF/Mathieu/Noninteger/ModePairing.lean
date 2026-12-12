/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.ExpSeries
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import all DLMF.Mathieu.Noninteger.StripWeights
import all DLMF.Mathieu.Noninteger.WeightedModes
import DLMF.Mathieu.Noninteger.Eigenfunctions

/-!
# Evaluation and pairing of the weighted Mathieu modes

Evaluation of a Fourier sequence is a bounded functional on each closed strip.
The period integrals define the dual functionals for the normalized weighted
Mathieu columns by the bilinear orthogonality identity.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped ENNReal Interval Real Topology

namespace DLMF.Mathieu

/-- Factor the shifted frequency exponential into Floquet and periodic factors. -/
private theorem exp_mathieu_mode_eq (ν z : ℂ) (n : ℤ) :
    Complex.exp (I * (ν + 2 * n) * z) =
      Complex.exp (I * ν * z) * Complex.exp (2 * n * z * I) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The normalized evaluation kernel is bounded by the Floquet exponential norm. -/
private theorem mathieuEvaluationKernel_norm_le (ν : ℂ) {l u : ℝ} {z : ℂ}
    (hl : l ≤ z.im) (hu : z.im ≤ u) (n : ℤ) :
    ‖Complex.exp (I * (ν + 2 * n) * z) / (stripWeight l u n : ℂ)‖ ≤
      ‖Complex.exp (I * ν * z)‖ := by
  rw [norm_div, exp_mathieu_mode_eq, norm_mul, norm_exp_two_mul_int_mul_I,
    norm_real, Real.norm_of_nonneg (stripWeight_pos _ _ _).le]
  exact (div_le_iff₀ (stripWeight_pos _ _ _)).mpr
    (mul_le_mul_of_nonneg_left (exp_le_stripWeight hl hu n) (norm_nonneg _))

/-- Evaluation functional for weighted Mathieu Fourier data. -/
private def mathieuModeEvaluation (ν : ℂ) {l u : ℝ} {z : ℂ}
    (hl : l ≤ z.im) (hu : z.im ≤ u) : ModeL1 →L[ℂ] ℂ :=
  modeSynthesis (fun n => Complex.exp (I * (ν + 2 * n) * z) / (stripWeight l u n : ℂ))
    (mathieuEvaluationKernel_norm_le ν hl hu)

/-- Series formula for the mode evaluation functional. -/
private theorem mathieuModeEvaluation_apply (ν : ℂ) {l u : ℝ} {z : ℂ}
    (hl : l ≤ z.im) (hu : z.im ≤ u) (x : ModeL1) :
    mathieuModeEvaluation ν hl hu x =
      ∑' n : ℤ, (x n / (stripWeight l u n : ℂ)) * Complex.exp (I * (ν + 2 * n) * z) := by
  rw [mathieuModeEvaluation, modeSynthesis_apply]
  apply tsum_congr fun n => ?_
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Bound the evaluation functional using the Floquet factor. -/
private theorem norm_mathieuModeEvaluation_le (ν : ℂ) {l u : ℝ} {z : ℂ}
    (hl : l ≤ z.im) (hu : z.im ≤ u) (x : ModeL1) :
    ‖mathieuModeEvaluation ν hl hu x‖ ≤ ‖Complex.exp (I * ν * z)‖ * ‖x‖ :=
  norm_tsum_smul_le _ (mathieuEvaluationKernel_norm_le ν hl hu) x

/-- Absolute summability of the recentered Mathieu coefficients. -/
private theorem summable_norm_mathieuShiftedCoeff {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {n : ℤ} (hq : MathieuNormalSegment (ν + 2 * n) q) :
    Summable fun m : ℤ => ‖mathieuShiftedCoeff ν q n m‖ := by
  have hs : Summable (fun m : ℤ => ‖mathieuMeCoeff (ν + 2 * n) q m‖) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      summable_norm_mathieuMeCoeff_exp (intCast_ne_add_two_mul_of_not_int hν n) hq 0
  exact (Equiv.addRight (-n)).summable_iff.mpr hs

/-- Recover the shifted Mathieu function from its recentered coefficients. -/
private theorem tsum_mathieuShiftedCoeff {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) (n : ℤ) (z : ℂ) :
    (∑' m : ℤ, mathieuShiftedCoeff ν q n m * Complex.exp (I * (ν + 2 * m) * z)) =
      mathieuMe (ν + 2 * n) z q := by
  rw [mathieuMe_of_not_int (intCast_ne_add_two_mul_of_not_int hν n)]
  rw [← (Equiv.addRight n).tsum_eq
    (fun m => mathieuShiftedCoeff ν q n m * Complex.exp (I * (ν + 2 * m) * z))]
  apply tsum_congr
  intro m
  simp only [Equiv.coe_addRight, mathieuShiftedCoeff, add_sub_cancel_right]
  congr 3
  push_cast
  ring

/-- Mode scale including the strip weight at the central index. -/
private def mathieuModeAmplitude (ν q : ℂ) (l u : ℝ) (n : ℤ) : ℂ :=
  mathieuModeScale ν q n * (stripWeight l u n : ℂ)

/-- The weighted mode amplitude is nonzero. -/
private theorem mathieuModeAmplitude_ne_zero (ν q : ℂ) (l u : ℝ) (n : ℤ) :
    mathieuModeAmplitude ν q l u n ≠ 0 :=
  mul_ne_zero (mathieuModeScale_ne_zero ν q n)
    (ofReal_ne_zero.mpr (stripWeight_pos _ _ _).ne')

/-- Evaluate a normalized weighted mode as a rescaled Mathieu function. -/
private theorem mathieuModeEvaluation_normalized {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {l u : ℝ} {z : ℂ}
    (hl : l ≤ z.im) (hu : z.im ≤ u) {n : ℤ} (hq : MathieuNormalSegment (ν + 2 * n) q) :
    mathieuModeEvaluation ν hl hu (mathieuNormalizedWeightedMode hν l u n hq) =
      (mathieuModeAmplitude ν q l u n)⁻¹ * mathieuMe (ν + 2 * n) z q := by
  rw [mathieuModeEvaluation_apply, ← tsum_mathieuShiftedCoeff hν n z, ← tsum_mul_left]
  apply tsum_congr fun m => ?_
  change (((mathieuModeScale ν q n)⁻¹ *
    (((stripWeight l u m : ℂ) / stripWeight l u n) * mathieuShiftedCoeff ν q n m)) /
    (stripWeight l u m : ℂ)) * _ = _
  rw [mathieuModeAmplitude, mul_inv_rev]
  field_simp [ofReal_ne_zero.mpr (stripWeight_pos l u m).ne']

/-- Division by the strip weight does not increase the norm. -/
private theorem norm_div_stripWeight_le {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (z : ℂ) (n : ℤ) :
    ‖z / (stripWeight l u n : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_div, norm_real, Real.norm_of_nonneg (stripWeight_pos _ _ _).le]
  exact div_le_self (norm_nonneg _) (one_le_stripWeight hl hu n)

/-- Linear functional pairing Fourier data with a shifted Mathieu mode. -/
private def mathieuModeRow {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {l u : ℝ}
    (hl : l ≤ 0) (hu : 0 ≤ u) {n : ℤ} (hq : MathieuNormalSegment (ν + 2 * n) q) :
    ModeL1 →L[ℂ] ℂ :=
  modeSynthesis (fun m => mathieuModeAmplitude ν q l u n *
    (mathieuShiftedCoeff ν q n m / (stripWeight l u m : ℂ))) (by
      intro m
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_div_stripWeight_le hl hu _ m).trans
        ((summable_norm_mathieuShiftedCoeff hν hq).le_tsum m fun _ _ => norm_nonneg _))
        (norm_nonneg _))

/-- Integral formula for the Mathieu mode pairing. -/
private theorem mathieuModeRow_eq_integral {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u)
    {n : ℤ} (hq : MathieuNormalSegment (ν + 2 * n) q) (x : ModeL1)
    {f : ℂ → ℂ} (hf : Continuous (fun t : ℝ => f t))
    (hE : ∀ t : ℝ, (∑' m : ℤ, (x m / (stripWeight l u m : ℂ)) *
        Complex.exp (I * (ν + 2 * m) * t)) = f t) :
    mathieuModeRow hν hl hu hq x = mathieuModeAmplitude ν q l u n *
      ((1 / π : ℂ) * ∫ t in (0 : ℝ)..π, f t * mathieuMe (ν + 2 * n) (-t) q) := by
  let c (m : ℤ) := x m / (stripWeight l u m : ℂ)
  let d := mathieuShiftedCoeff ν q n
  have hc : Summable (fun m => ‖c m‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => norm_div_stripWeight_le hl hu (x m) m) (modeL1_summable_norm x)
  have hd : Summable (fun m => ‖d m‖) := summable_norm_mathieuShiftedCoeff hν hq
  have hcd : Summable (fun m => c m * d m) := Summable.of_norm (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (hc.mul_right (∑' j, ‖d j‖))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hd.le_tsum m fun _ _ => norm_nonneg _) (norm_nonneg _))
  have hf' : Continuous (fun t : ℝ => ∑' m : ℤ, c m * Complex.exp (I * (ν + 2 * m) * t)) := by
    simpa only [c, hE] using hf
  have he := integral_tsum_exp_series_mul_neg_cross hc hd hf' hcd.hasSum
  change (∫ t in (0 : ℝ)..π,
      (∑' m : ℤ, (x m / (stripWeight l u m : ℂ)) * Complex.exp (I * (ν + 2 * m) * t)) *
      (∑' m : ℤ, mathieuShiftedCoeff ν q n m * Complex.exp (I * (ν + 2 * m) * -(t : ℂ)))) = _
    at he
  simp_rw [hE, tsum_mathieuShiftedCoeff hν n] at he
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcanc (s : ℂ) : (1 / π : ℂ) * (π * s) = s := by
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  rw [he, hcanc, mathieuModeRow, modeSynthesis_apply, ← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [smul_eq_mul, c, d, div_eq_mul_inv]
  ring

/-- The pairing and the normalized weighted modes are biorthogonal. -/
private theorem mathieuModeRow_normalized {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u)
    {n m : ℤ} (hn : MathieuNormalSegment (ν + 2 * n) q)
    (hm : MathieuNormalSegment (ν + 2 * m) q) :
    mathieuModeRow hν hl hu hn (mathieuNormalizedWeightedMode hν l u m hm) =
      if m = n then 1 else 0 := by
  let A := mathieuModeAmplitude ν q l u m
  let f (z : ℂ) := A⁻¹ * mathieuMe (ν + 2 * m) z q
  have hF := (isFloquetSolution_mathieuMe (intCast_ne_add_two_mul_of_not_int hν m) hm).1.1
  have hfc : Continuous (fun t : ℝ => f t) := continuous_const.mul
    (hF.differentiable.continuous.comp continuous_ofReal)
  have he (t : ℝ) : (∑' j : ℤ,
      (mathieuNormalizedWeightedMode hν l u m hm j / (stripWeight l u j : ℂ)) *
        Complex.exp (I * (ν + 2 * j) * t)) = f t := by
    have e := mathieuModeEvaluation_normalized hν (z := (t : ℂ))
      (by simpa only [ofReal_im] using hl) (by simpa only [ofReal_im] using hu) hm
    simpa only [mathieuModeEvaluation_apply] using e
  rw [mathieuModeRow_eq_integral hν hl hu hn _ hfc he]
  have hInt : (∫ t in (0 : ℝ)..π, f t * mathieuMe (ν + 2 * n) (-t) q) =
      A⁻¹ * ∫ t in (0 : ℝ)..π, mathieuMe (ν + 2 * m) t q * mathieuMe (ν + 2 * n) (-t) q := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [f, mul_assoc]
  rw [hInt]
  by_cases h : m = n
  · subst m
    rw [ite_eq_left rfl, integral_mathieuMe_mul_neg (intCast_ne_add_two_mul_of_not_int hν n) hn]
    dsimp only [A]
    field_simp [mathieuModeAmplitude_ne_zero, ofReal_ne_zero.mpr Real.pi_ne_zero]
  · rw [ite_eq_right h, integral_mathieuMe_orthogonal hν h hm hn]
    simp

/-- Pairing an exponential with a reflected Mathieu function extracts a Fourier coefficient. -/
private theorem mathieuIntegral_exp_mode {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) :
    (1 / π : ℂ) * ∫ t in (0 : ℝ)..π, Complex.exp (I * ν * t) * mathieuMe (ν + 2 * n) (-t) q =
      mathieuMeCoeff (ν + 2 * n) q (-n) := by
  let c (m : ℤ) : ℂ := if m = 0 then 1 else 0
  let d := mathieuShiftedCoeff ν q n
  have hc : Summable (fun m => ‖c m‖) := summable_of_ne_finset_zero (s := {0}) fun m hm => by
    have hm' : m ≠ 0 := fun h => hm (h ▸ Finset.mem_singleton_self _)
    simp [c, hm']
  have hcd : HasSum (fun m => c m * d m) (d 0) := by
    have h := hasSum_single (f := fun m => c m * d m) (0 : ℤ) (fun m hm => by simp [c, hm])
    simpa [c] using h
  have hE (t : ℝ) : (∑' m : ℤ, c m * Complex.exp (I * (ν + 2 * m) * t)) =
      Complex.exp (I * ν * t) := by
    rw [tsum_eq_single 0]
    · simp [c]
    · intro m hm
      simp [c, hm]
  have hfc : Continuous (fun t : ℝ => ∑' m : ℤ, c m * Complex.exp (I * (ν + 2 * m) * t)) := by
    simp_rw [hE]
    fun_prop
  have he := integral_tsum_exp_series_mul_neg_cross (c := c) (d := d) hc
    (summable_norm_mathieuShiftedCoeff hν hq) hfc hcd
  have hd (t : ℝ) : (∑' m : ℤ, d m * Complex.exp (I * (ν + 2 * m) * -(t : ℂ))) =
      mathieuMe (ν + 2 * n) (-t) q := tsum_mathieuShiftedCoeff hν n (-t)
  simp_rw [hE, hd] at he
  rw [he, ← mul_assoc, one_div_mul_cancel (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
  simp [d, mathieuShiftedCoeff]

end DLMF.Mathieu
