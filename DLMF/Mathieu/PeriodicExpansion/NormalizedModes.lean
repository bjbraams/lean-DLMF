module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.FourierLocalization
import all DLMF.Mathieu.PeriodicExpansion.ModeParity
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricData
import all DLMF.Mathieu.Noninteger.ModeSeparation
import all DLMF.Mathieu.Noninteger.ModeSynthesis

/-!
# Normalized periodic Mathieu columns

The weighted tail of each column is small relative to its central coordinate as the
frequency grows. Scaling by that coordinate gives a compact perturbation of the free basis.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- Bound the periodic mode away from its center. -/
private theorem norm_sub_periodicModeCenter_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ)
    {n : ℤ} (hn : n ≠ 0) :
    ‖periodicWeightedMathieuMode hs q n -
      periodicWeightedMathieuMode hs q n n • modeUnit n‖ ≤
      2 * ∑' k, periodicModeFourierTail s q n k := by
  let v := periodicWeightedMathieuMode hs q n
  let T := periodicModeFourierTail s q n
  let D := v - v n • modeUnit n
  have hh (k : ℤ) : 0 ≤ T k := by
    unfold T periodicModeFourierTail
    split_ifs
    · exact le_rfl
    · exact periodicModeFourierMass_nonneg ..
  have hD (k : ℤ) : ‖D k‖ ≤ T k + T (-k) := by
    by_cases hk : k = n
    · subst k
      change ‖v n - v n * modeUnit n n‖ ≤ _
      rw [modeUnit, lp.single_apply_self, mul_one, sub_self, norm_zero]
      exact add_nonneg (hh _) (hh _)
    change ‖v k - v n * modeUnit n k‖ ≤ _
    rw [modeUnit, lp.single_apply_ne _ _ _ hk, mul_zero, sub_zero]
    rcases eq_or_ne k (-n) with rfl | hk'
    · rw [show v (-n) = 0 from periodicWeightedMathieuMode_apply_neg_index hs q hn, norm_zero]
      exact add_nonneg (hh _) (hh _)
    have hAbs : k.natAbs ≠ n.natAbs := by
      exact fun h => (Int.natAbs_eq_natAbs_iff.mp h).elim hk hk'
    change ‖periodicWeightedMathieuMode hs q n k‖ ≤ _
    rw [norm_periodicWeightedMathieuMode_apply]
    simp only [T, periodicModeFourierTail, hAbs, ↓reduceIte, Int.natAbs_neg,
      periodicModeFourierMass, periodicFourierWeight_neg, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_periodicTrigCoeff_le _ _)
      (periodicFourierWeight_pos _ _).le
  have hT : Summable T := summable_periodicModeFourierTail hs q n
  have hT' : Summable (fun k => T (-k)) := (Equiv.neg ℤ).summable_iff.mpr hT
  calc
    ‖D‖ = ∑' k, ‖D k‖ := modeL1_norm_eq D
    _ ≤ (∑' k, (T k + T (-k))) := (modeL1_summable_norm D).tsum_le_tsum hD (hT.add hT')
    _ = _ := by
      rw [Summable.tsum_add hT hT', show (∑' k, T (-k)) = ∑' k, T k from (Equiv.neg ℤ).tsum_eq T,
        two_mul]

/-- Central periodic coefficient with fallback value one. -/
private def periodicModeAmplitude {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) : ℂ :=
  if periodicWeightedMathieuMode hs q n n = 0 then 1 else periodicWeightedMathieuMode hs q n n

/-- The periodic scaling factor never vanishes. -/
private theorem periodicModeAmplitude_ne_zero {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) :
    periodicModeAmplitude hs q n ≠ 0 := by
  unfold periodicModeAmplitude
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- Periodic mode scaled by its central amplitude. -/
private def periodicNormalizedMathieuMode {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) : ModeL1 :=
  (periodicModeAmplitude hs q n)⁻¹ • periodicWeightedMathieuMode hs q n

/-- Positivity of the total periodic Fourier mass. -/
private theorem periodicModeFourierMass_sum_pos {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) :
    0 < ∑' k, periodicModeFourierMass s q n k := by
  obtain ⟨k, hk⟩ := periodicMathieuMode_coeff_ne_zero q n
  exact (mul_pos (norm_pos_iff.mpr hk) (periodicFourierWeight_pos s k)).trans_le
    ((summable_periodicModeFourierMass hs q n).le_tsum k
      (fun j _ => periodicModeFourierMass_nonneg s q n j))

/-- Eventual estimate for the central periodic coefficient. -/
private theorem eventually_norm_periodicWeightedMode_center (q : ℝ) {s δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℤ in cofinite, let v := periodicWeightedMathieuMode hs q n
      v n ≠ 0 ∧ ‖v - v n • modeUnit n‖ ≤ 4 * δ * ‖v n‖ := by
  let C := 2 * |q| * Real.exp (2 * s)
  let R := 1 + C / δ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hC hδ.le)
  have hB : C / R ≤ δ := by
    apply (div_le_iff₀ hR).mpr
    dsimp only [R]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
    linarith
  filter_upwards [eventually_periodicMathieuEigenvalue_gap q R,
    eventually_cofinite_int_abs_ge 1] with n hn hn₀
  let v := periodicWeightedMathieuMode hs q n
  let X := ∑' k, periodicModeFourierMass s q n k
  let T := ∑' k, periodicModeFourierTail s q n k
  have hnz : n ≠ 0 := by rintro rfl; norm_num at hn₀
  have hX : 0 < X := periodicModeFourierMass_sum_pos hs q n
  have hT : T ≤ δ * X := (periodicModeFourierTail_sum_le hs q n hR
    (fun k hk => (hn k hk).le)).trans (mul_le_mul_of_nonneg_right hB hX.le)
  have he : X = ‖v n‖ + T := periodicModeFourierMass_eq_add_tail hs q hnz
  have hV : X ≤ 2 * ‖v n‖ := by
    have hh := mul_le_mul_of_nonneg_right hδ' hX.le
    linarith
  have hV₀ : v n ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hV₀, ?_⟩
  have H := norm_sub_periodicModeCenter_le hs q hnz
  change ‖v - v n • modeUnit n‖ ≤ 2 * T at H
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hV hδ.le])

/-- Normalized periodic modes approach their central vectors in norm. -/
private theorem tendsto_periodicNormalizedMathieuMode_sub_norm (q : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => ‖periodicNormalizedMathieuMode hs q n - modeUnit n‖) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε / 8) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  filter_upwards [eventually_norm_periodicWeightedMode_center q hs hδ
    (min_le_right (ε / 8) (1 / 2))] with n hn
  let v := periodicWeightedMathieuMode hs q n
  have hn₀ : v n ≠ 0 := hn.1
  have h_amp : periodicModeAmplitude hs q n = v n := by
    simp only [periodicModeAmplitude, v] at hn₀ ⊢
    rw [ite_eq_right hn₀]
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), periodicNormalizedMathieuMode, h_amp]
  change ‖(v n)⁻¹ • v - modeUnit n‖ < ε
  rw [show (v n)⁻¹ • v - modeUnit n = (v n)⁻¹ • (v - v n • modeUnit n) by
    rw [smul_sub, inv_smul_smul₀ hn₀], norm_smul, norm_inv]
  calc
    _ ≤ ‖v n‖⁻¹ * (4 * δ * ‖v n‖) := mul_le_mul_of_nonneg_left hn.2 (by positivity)
    _ = 4 * δ := by field_simp [norm_ne_zero_iff.mpr hn₀]
    _ < ε := by linarith [min_le_left (ε / 8) (1 / 2)]

end DLMF.Mathieu
