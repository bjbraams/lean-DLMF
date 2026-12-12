module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weighted trigonometric coordinates

Cosine modes have nonnegative indices and sine modes have negative indices.
This reindexes each pair of opposite Fourier frequencies without duplicating the constant mode.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- Signed trigonometric basis with sine at negative indices and cosine otherwise. -/
private def periodicTrigMode (n : ℤ) (z : ℂ) : ℂ :=
  if n < 0 then Complex.sin (-(n : ℂ) * z) else Complex.cos (n * z)

/-- The sine or cosine coefficient obtained by pairing opposite exponential frequencies. -/
private def periodicTrigCoeff (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then c 0
  else if n < 0 then I * (c (-n) - c n) else c n + c (-n)

/-- The pair of opposite Fourier moduli bounds the trigonometric coefficient. -/
private theorem norm_periodicTrigCoeff_le (c : ℤ → ℂ) (n : ℤ) :
    ‖periodicTrigCoeff c n‖ ≤ ‖c n‖ + ‖c (-n)‖ := by
  by_cases hn : n = 0
  · subst n
    simpa only [periodicTrigCoeff, ite_true, neg_zero] using
      le_add_of_nonneg_right (a := ‖c 0‖) (norm_nonneg (c 0))
  · by_cases h : n < 0
    · simp only [periodicTrigCoeff, hn, h, ↓reduceIte, norm_mul, norm_I, one_mul]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    · simpa only [periodicTrigCoeff, hn, h, ↓reduceIte] using norm_add_le (c n) (c (-n))

/-- Weighted absolute summability passes to trigonometric coefficients. -/
private theorem summable_periodicTrigCoeff_weight {c : ℤ → ℂ} {s : ℝ}
    (hs : Summable (fun n => ‖c n‖ * periodicFourierWeight s n)) :
    Summable (fun n => ‖periodicTrigCoeff c n‖ * periodicFourierWeight s n) := by
  have hn : Summable (fun n => ‖c (-n)‖ * periodicFourierWeight s n) := by
    refine ((Equiv.neg ℤ).summable_iff.mpr hs).congr fun n => ?_
    change _ * periodicFourierWeight s (-n) = _
    rw [Equiv.neg_apply, periodicFourierWeight_neg]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _)
    (periodicFourierWeight_pos _ _).le) (fun n => ?_) (hs.add hn)
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_periodicTrigCoeff_le c n)
    (periodicFourierWeight_pos _ _).le

/-- The trigonometric coefficients multiplied by their strip weights as a summable sequence. -/
private def periodicTrigData {c : ℤ → ℂ} {s : ℝ}
    (hs : Summable (fun n => ‖c n‖ * periodicFourierWeight s n)) : ModeL1 :=
  modeL1Of (fun n => (periodicFourierWeight s n : ℂ) * periodicTrigCoeff c n) (by
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (periodicFourierWeight_pos _ _).le]
    exact (summable_periodicTrigCoeff_weight hs).congr fun n => mul_comm _ _)

/-- The exponential weight bounds the trigonometric mode throughout the strip. -/
private theorem norm_periodicTrigMode_le {s : ℝ} {z : ℂ} (hz : |z.im| ≤ s) (n : ℤ) :
    ‖periodicTrigMode n z‖ ≤ periodicFourierWeight s n := by
  have h (k : ℤ) (hk : |(k : ℝ)| = |(n : ℝ)|) :
      Real.exp |((k : ℂ) * z).im| ≤ periodicFourierWeight s n := by
    rw [periodicFourierWeight, Real.exp_le_exp, mul_im, intCast_re, intCast_im, zero_mul,
      add_zero, abs_mul, hk, mul_comm s]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  by_cases hn : n < 0
  · simp only [periodicTrigMode, hn, ↓reduceIte, ← Int.cast_neg]
    exact (Complex.norm_sin_le_exp_abs_im _).trans (h (-n) (by simp))
  · simp only [periodicTrigMode, hn, ↓reduceIte]
    exact (Complex.norm_cos_le_exp_abs_im _).trans (h n rfl)

/-- Each trigonometric mode divided by its weight has norm at most one. -/
private theorem norm_periodicTrigMode_div_le {s : ℝ} {z : ℂ} (hz : |z.im| ≤ s) (n : ℤ) :
    ‖periodicTrigMode n z / (periodicFourierWeight s n : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_real, Real.norm_of_nonneg (periodicFourierWeight_pos _ _).le,
    div_le_iff₀ (periodicFourierWeight_pos _ _), one_mul]
  exact norm_periodicTrigMode_le hz n

/-- Point evaluation by synthesis of weight-normalized trigonometric modes. -/
private def periodicModeEvaluation {s : ℝ} {z : ℂ} (hz : |z.im| ≤ s) : ModeL1 →L[ℂ] ℂ :=
  modeSynthesis (fun n => periodicTrigMode n z / (periodicFourierWeight s n : ℂ))
    (norm_periodicTrigMode_div_le hz)

/-- Point evaluation is contractive in the weighted coefficient norm. -/
private theorem norm_periodicModeEvaluation_le {s : ℝ} {z : ℂ} (hz : |z.im| ≤ s) (x : ModeL1) :
    ‖periodicModeEvaluation hz x‖ ≤ ‖x‖ := by
  simpa only [periodicModeEvaluation, modeSynthesis_apply, one_mul] using
    norm_tsum_smul_le _ (norm_periodicTrigMode_div_le hz) x

/-- Two opposite exponential frequencies combine into the corresponding trigonometric pair. -/
private theorem periodicTrigMode_pair (c : ℤ → ℂ) (z : ℂ) (n : ℕ) :
    periodicTrigCoeff c n * periodicTrigMode n z +
        periodicTrigCoeff c (-(n : ℤ)) * periodicTrigMode (-(n : ℤ)) z =
      c n * Complex.exp (n * z * I) + c (-(n : ℤ)) * Complex.exp (-(n : ℂ) * z * I) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [periodicTrigCoeff, periodicTrigMode]
  have h₁ : ¬(n : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg n)
  have h₂ : (-(n : ℤ)) < 0 := neg_lt_zero.mpr (by exact_mod_cast hn)
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [periodicTrigCoeff, periodicTrigMode, h₁, h₂, hn', neg_ne_zero.mpr hn',
    ↓reduceIte, neg_neg, Int.cast_natCast, Int.cast_neg]
  rw [Complex.exp_mul_I, show -(n : ℂ) * z = -((n : ℂ) * z) by ring, Complex.exp_mul_I,
    Complex.sin_neg, Complex.cos_neg]
  ring

/-- Evaluation of the weighted trigonometric data recovers the exponential series sum. -/
private theorem periodicModeEvaluation_trigData {s : ℝ} {z v : ℂ} {c : ℤ → ℂ}
    (hz : |z.im| ≤ s) (hs : Summable (fun n => ‖c n‖ * periodicFourierWeight s n))
    (hf : HasSum (fun n : ℤ => c n * Complex.exp (n * z * I)) v) :
    periodicModeEvaluation hz (periodicTrigData hs) = v := by
  let g (n : ℤ) := periodicTrigMode n z / (periodicFourierWeight s n : ℂ)
  have he (n : ℤ) : periodicTrigData hs n • g n = periodicTrigCoeff c n * periodicTrigMode n z := by
    change ((periodicFourierWeight s n : ℂ) * periodicTrigCoeff c n) *
      (periodicTrigMode n z / (periodicFourierWeight s n : ℂ)) = _
    field_simp [ofReal_ne_zero.mpr (periodicFourierWeight_pos _ _).ne']
  have hd := (summable_modeSynthesis g (norm_periodicTrigMode_div_le hz)
    (periodicTrigData hs)).of_norm.hasSum.congr_fun (fun n => (he n).symm)
  change HasSum (fun n => periodicTrigCoeff c n * periodicTrigMode n z)
    (periodicModeEvaluation hz (periodicTrigData hs)) at hd
  have hsum := hf.nat_add_neg.congr_fun (fun n => by
    simpa only [Int.cast_natCast, Int.cast_neg] using periodicTrigMode_pair c z n)
  have hh := hd.nat_add_neg.unique hsum
  simpa only [Int.cast_zero, neg_zero, periodicTrigCoeff, ite_true, periodicTrigMode,
    lt_irrefl, ↓reduceIte, zero_mul, Complex.cos_zero, mul_one, Complex.exp_zero,
    add_right_cancel_iff] using hh

end DLMF.Mathieu
