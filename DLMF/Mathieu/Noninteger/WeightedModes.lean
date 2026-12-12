/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.ExpSeries
import all DLMF.Mathieu.Noninteger.ModeSeparation
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import all DLMF.Mathieu.Noninteger.RootIsolation
import all DLMF.Mathieu.Noninteger.StripWeights
import DLMF.Mathieu.Noninteger.Fourier

/-!
# Weighted columns of the noninteger Mathieu modes

Center each Fourier sequence at the unperturbed mode indexing its continuation. On a
fixed strip, multiplication by the exponential weights keeps both adjacent shifts bounded.
The large off-diagonal denominators then give an off-diagonal norm tending to zero after
division by the central coefficient.
-/

noncomputable section

open Complex Set Filter
open scoped ENNReal Topology

namespace DLMF.Mathieu

/-- Mathieu Fourier coefficient recentered at index n. -/
private def mathieuShiftedCoeff (ν q : ℂ) (n m : ℤ) : ℂ :=
  mathieuMeCoeff (ν + 2 * n) q (m - n)

/-- Exponential summability of Mathieu Fourier coefficients. -/
private theorem summable_norm_mathieuMeCoeff_exp {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) (hq : MathieuNormalSegment ν q) (C : ℝ) :
    Summable (fun k : ℤ => ‖mathieuMeCoeff ν q k‖ * Real.exp (C * |(k : ℝ)|)) := by
  have hh := isMeCoeffSeq_mathieuLambdaData hq
  simpa only [mathieuMeCoeff_of_not_int hν] using
    summable_norm_mul_exp_of_rec hh.1 hh.2.1 C

/-- Recurrence for the recentered Mathieu coefficients. -/
private theorem mathieuShiftedCoeff_recurrence {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) {n : ℤ} (hq : MathieuNormalSegment (ν + 2 * n) q)
    (m : ℤ) :
    (mathieuLambda (ν + 2 * n) q - mathieuDiagonal ν m) * mathieuShiftedCoeff ν q n m =
      q * mathieuShiftedCoeff ν q n (m + 1) + q * mathieuShiftedCoeff ν q n (m - 1) := by
  have h := mathieuMeCoeff_recurrence (intCast_ne_add_two_mul_of_not_int hν n) hq (m - n)
  rw [show (m - n) + 1 = m + 1 - n by omega, show m - n - 1 = m - 1 - n by omega,
    show ν + 2 * (n : ℂ) + 2 * ((m - n : ℤ) : ℂ) = ν + 2 * m by push_cast; ring] at h
  dsimp only [mathieuShiftedCoeff, mathieuDiagonal]
  linear_combination -h

/-- Summable Mathieu mode with relative strip weights. -/
private def mathieuWeightedMode {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) : ModeL1 :=
  modeL1Of (fun m => ((stripWeight l u m : ℂ) / stripWeight l u n) *
    mathieuShiftedCoeff ν q n m) (by
      have hs := summable_norm_mathieuMeCoeff_exp (intCast_ne_add_two_mul_of_not_int hν n) hq
        (2 * max |l| |u|)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => ?_) ((Equiv.addRight (-n)).summable_iff.mpr hs)
      simp only [norm_mul, norm_div, norm_real, Real.norm_of_nonneg (stripWeight_pos _ _ _).le,
        mathieuShiftedCoeff, Function.comp_apply, Equiv.coe_addRight, ← sub_eq_add_neg]
      have h := (stripWeight_div_le l u m n).trans (stripWeight_le_exp_abs l u (m - n))
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right h
        (norm_nonneg (mathieuMeCoeff (ν + 2 * n) q (m - n))))

/-- Coordinate formula for a weighted mode. -/
private theorem mathieuWeightedMode_apply {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) (m : ℤ) :
    mathieuWeightedMode hν l u n hq m =
      ((stripWeight l u m : ℂ) / stripWeight l u n) * mathieuShiftedCoeff ν q n m := rfl

/-- The central coordinate is unchanged by weighting. -/
private theorem mathieuWeightedMode_apply_self {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) :
    mathieuWeightedMode hν l u n hq n = mathieuShiftedCoeff ν q n n := by
  rw [mathieuWeightedMode_apply, div_self (ofReal_ne_zero.mpr (stripWeight_pos l u n).ne'), one_mul]

/-- The weighted Mathieu mode is nonzero. -/
private theorem mathieuWeightedMode_ne_zero {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) :
    mathieuWeightedMode hν l u n hq ≠ 0 := by
  intro h
  have hc (j : ℤ) : mathieuMeCoeff (ν + 2 * n) q j = 0 := by
    have e := congrArg (fun x : ModeL1 => x (j + n)) h
    change mathieuWeightedMode hν l u n hq (j + n) = 0 at e
    rw [mathieuWeightedMode_apply, mathieuShiftedCoeff, add_sub_cancel_right] at e
    exact (mul_eq_zero.mp e).resolve_left (div_ne_zero
      (ofReal_ne_zero.mpr (stripWeight_pos _ _ _).ne')
      (ofReal_ne_zero.mpr (stripWeight_pos _ _ _).ne'))
  have hs := hasSum_mathieuMeCoeff_sq (intCast_ne_add_two_mul_of_not_int hν n) hq
  simp only [hc, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  have hz : HasSum (fun _ : ℤ => (0 : ℂ)) 0 := by simp
  exact one_ne_zero (hs.unique hz)

/-- Control the weighted mode by the spectral gap. -/
private theorem norm_mathieuWeightedMode_mul_gap_le {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) (m : ℤ) :
    ‖mathieuWeightedMode hν l u n hq m‖ *
      ‖mathieuLambda (ν + 2 * n) q - mathieuDiagonal ν m‖ ≤
      ‖q‖ * (stripWeight l u (-1) * ‖mathieuWeightedMode hν l u n hq (m + 1)‖ +
        stripWeight l u 1 * ‖mathieuWeightedMode hν l u n hq (m - 1)‖) := by
  let W := stripWeight l u
  let v := mathieuWeightedMode hν l u n hq
  let d := mathieuLambda (ν + 2 * n) q - mathieuDiagonal ν m
  have he : v m * d = q * (((W m : ℂ) / W (m + 1)) * v (m + 1) +
      ((W m : ℂ) / W (m - 1)) * v (m - 1)) := by
    have hn (k : ℤ) : (W k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (stripWeight_pos l u k).ne'
    have hwt (k : ℤ) : ((W m : ℂ) / W k) * v k =
        ((W m : ℂ) / W n) * mathieuShiftedCoeff ν q n k := by
      rw [show v k = ((W k : ℂ) / W n) * mathieuShiftedCoeff ν q n k from rfl]
      field_simp [hn]
    rw [hwt _, hwt _, show v m = ((W m : ℂ) / W n) * mathieuShiftedCoeff ν q n m from rfl]
    linear_combination ((W m : ℂ) / W n) * mathieuShiftedCoeff_recurrence hν hq m
  have hplus : W m / W (m + 1) ≤ W (-1) := by
    simpa only [show m - (m + 1) = -1 by omega] using stripWeight_div_le l u m (m + 1)
  have hminus : W m / W (m - 1) ≤ W 1 := by
    simpa only [show m - (m - 1) = 1 by omega] using stripWeight_div_le l u m (m - 1)
  calc
    ‖v m‖ * ‖d‖ = ‖v m * d‖ := (norm_mul _ _).symm
    _ ≤ _ := by
      rw [he, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      have hn (k : ℤ) : ‖W k‖ = W k := Real.norm_of_nonneg (stripWeight_pos _ _ _).le
      simp only [norm_mul, norm_div, norm_real, hn]
      exact add_le_add (mul_le_mul_of_nonneg_right hplus (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hminus (norm_nonneg _))

/-- Bound the contribution outside the central coordinate. -/
private theorem norm_sub_central_le {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q)
    {M : ℝ} (hM : 0 < M) (hgap : ∀ m : ℤ, m ≠ n →
      M ≤ ‖mathieuLambda (ν + 2 * n) q - mathieuDiagonal ν m‖) :
    ‖mathieuWeightedMode hν l u n hq - mathieuShiftedCoeff ν q n n • modeUnit n‖ ≤
      ‖q‖ / M * (stripWeight l u (-1) + stripWeight l u 1) *
        ‖mathieuWeightedMode hν l u n hq‖ := by
  let v := mathieuWeightedMode hν l u n hq
  let W := stripWeight l u
  let r := ‖q‖ / M
  let tail := v - mathieuShiftedCoeff ν q n n • modeUnit n
  let b (m : ℤ) := r * (W (-1) * ‖v (m + 1)‖ + W 1 * ‖v (m - 1)‖)
  have hb (m : ℤ) : ‖tail m‖ ≤ b m := by
    by_cases hm : m = n
    · subst m
      have hz : tail n = 0 := by
        change v n - mathieuShiftedCoeff ν q n n * modeUnit n n = 0
        rw [modeUnit, lp.single_apply_self, mul_one,
          show v n = mathieuShiftedCoeff ν q n n from mathieuWeightedMode_apply_self hν l u n hq,
          sub_self]
      rw [hz, norm_zero]
      exact mul_nonneg (div_nonneg (norm_nonneg _) hM.le) (add_nonneg
        (mul_nonneg (stripWeight_pos _ _ _).le (norm_nonneg _))
        (mul_nonneg (stripWeight_pos _ _ _).le (norm_nonneg _)))
    · have he : tail m = v m := by
        change v m - mathieuShiftedCoeff ν q n n * modeUnit n m = v m
        rw [modeUnit, lp.single_apply_ne _ _ _ hm, mul_zero, sub_zero]
      rw [he, show b m = (‖q‖ * (W (-1) * ‖v (m + 1)‖ + W 1 * ‖v (m - 1)‖)) / M by
        dsimp only [b, r]; ring]
      exact (le_div_iff₀ hM).mpr
        ((mul_le_mul_of_nonneg_left (hgap m hm) (norm_nonneg (v m))).trans
          (norm_mathieuWeightedMode_mul_gap_le hν l u n hq m))
  have hshift (j : ℤ) : Summable (fun m : ℤ => ‖v (m + j)‖) :=
    (Equiv.addRight j).summable_iff.mpr (modeL1_summable_norm v)
  have hs : Summable b := (((hshift 1).mul_left (W (-1))).add
    ((hshift (-1)).mul_left (W 1))).mul_left r |>.congr fun m => by simp [b, sub_eq_add_neg]
  have hsumShift (j : ℤ) : (∑' m : ℤ, ‖v (m + j)‖) = ‖v‖ :=
    ((Equiv.addRight j).tsum_eq (fun m => ‖v m‖)).trans (modeL1_norm_eq v).symm
  calc
    ‖tail‖ = ∑' m, ‖tail m‖ := modeL1_norm_eq tail
    _ ≤ ∑' m, b m := (modeL1_summable_norm tail).tsum_le_tsum hb hs
    _ = r * (W (-1) + W 1) * ‖v‖ := by
      simp only [b, sub_eq_add_neg]
      rw [tsum_mul_left, Summable.tsum_add ((hshift 1).mul_left _) ((hshift (-1)).mul_left _),
        tsum_mul_left, tsum_mul_left, hsumShift 1, hsumShift (-1)]
      ring

/-- Central coefficient with fallback value one. -/
private def mathieuModeScale (ν q : ℂ) (n : ℤ) : ℂ :=
  if mathieuShiftedCoeff ν q n n = 0 then 1 else mathieuShiftedCoeff ν q n n

/-- The scaling coefficient is nonzero. -/
private theorem mathieuModeScale_ne_zero (ν q : ℂ) (n : ℤ) : mathieuModeScale ν q n ≠ 0 := by
  simp only [mathieuModeScale]
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- Weighted Mathieu mode divided by its central scale. -/
private def mathieuNormalizedWeightedMode {ν q : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    (l u : ℝ) (n : ℤ) (hq : MathieuNormalSegment (ν + 2 * n) q) : ModeL1 :=
  (mathieuModeScale ν q n)⁻¹ • mathieuWeightedMode hν l u n hq

/-- Norm convergence of the normalized modes to their central vectors. -/
private theorem tendsto_mathieuNormalizedWeightedMode_sub_norm {ν q : ℂ}
    (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q) (l u : ℝ) :
    Tendsto (fun n => ‖mathieuNormalizedWeightedMode hν l u n (hq n) - modeUnit n‖)
      cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := ‖q‖ * (stripWeight l u (-1) + stripWeight l u 1)
  let M := 1 + C / δ
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (add_nonneg
    (stripWeight_pos _ _ _).le (stripWeight_pos _ _ _).le)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hρ : C / M ≤ δ := by
    apply (div_le_iff₀ hM).mpr
    dsimp only [M]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
    linarith
  filter_upwards [eventually_mathieuLambda_gap_gt hν hq M] with n hn
  let v := mathieuWeightedMode hν l u n (hq n)
  let c := mathieuShiftedCoeff ν q n n
  have he : ‖v - c • modeUnit n‖ ≤ δ * ‖v‖ := by
    refine (norm_sub_central_le hν l u n (hq n) hM (fun m hm => (hn m hm).le)).trans ?_
    have h := mul_le_mul_of_nonneg_right hρ (norm_nonneg v)
    convert h using 1
    dsimp only [C]
    ring
  have hv : ‖v‖ ≤ 2 * ‖c‖ := by
    have ht := norm_add_le (v - c • modeUnit n) (c • modeUnit n)
    rw [sub_add_cancel, norm_smul, norm_modeUnit, mul_one] at ht
    have hh := mul_le_mul_of_nonneg_right (min_le_right (ε / 4) (1 / 2)) (norm_nonneg v)
    linarith
  have hc : c ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hv
    exact mathieuWeightedMode_ne_zero hν l u n (hq n) (norm_le_zero_iff.mp hv)
  have hsc : mathieuModeScale ν q n = c := by simp [mathieuModeScale, c, hc]
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), mathieuNormalizedWeightedMode, hsc]
  change ‖c⁻¹ • v - modeUnit n‖ < ε
  rw [show c⁻¹ • v - modeUnit n = c⁻¹ • (v - c • modeUnit n) by
    rw [smul_sub, inv_smul_smul₀ hc], norm_smul, norm_inv]
  calc
    _ ≤ ‖c‖⁻¹ * (δ * ‖v‖) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ‖c‖⁻¹ * (δ * (2 * ‖c‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hδ.le) (by positivity)
    _ = 2 * δ := by field_simp
    _ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]

end DLMF.Mathieu
