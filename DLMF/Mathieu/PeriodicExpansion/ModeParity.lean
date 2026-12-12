module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.FourierLocalization
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricData
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import all DLMFMathlib.Analysis.Fourier.EntirePeriodic
import DLMF.Mathieu.Properties.Eigenfunctions

/-!
# Reduction of the frequency pair by parity

The two opposite central frequencies combine into a single cosine or sine coordinate.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- Reflection relates opposite Fourier coefficients. -/
private theorem periodicFourierCoeff_neg_eq {f : ℂ → ℂ}
    (hper : ∀ z, f (z + 2 * π) = f z) (n : ℤ) :
    periodicFourierCoeff f (-n) = periodicFourierCoeff (fun z => f (-z)) n := by
  let F (t : ℝ) := f t * Complex.exp (n * t * I)
  have hp : Function.Periodic F (2 * π) := fun t => by
    have H := Complex.exp_neg_int_mul_add_two_pi_mul_I (-n) (t : ℂ)
    simp only [Int.cast_neg, neg_mul, neg_neg] at H
    simp only [F, ofReal_add, ofReal_mul, ofReal_ofNat, hper, H]
  have h := hp.intervalIntegral_add_eq 0 (-(2 * Real.pi))
  simp only [zero_add, neg_add_cancel] at h
  have he (t : ℝ) : f (-(t : ℂ)) * Complex.exp (-(n * t * I)) = F (-t) := by
    simp only [F, ofReal_neg, mul_neg, neg_mul]
  simp only [periodicFourierCoeff, Int.cast_neg, neg_mul, neg_neg, he]
  rw [intervalIntegral.integral_comp_neg F, neg_zero, h]

/-- Mathieu parity determines the sign of the opposite coefficient. -/
private theorem periodicMathieuMode_coeff_neg (q : ℝ) (n k : ℤ) :
    periodicFourierCoeff (periodicMathieuMode q n) (-k) =
      if n < 0 then -periodicFourierCoeff (periodicMathieuMode q n) k
      else periodicFourierCoeff (periodicMathieuMode q n) k := by
  rw [periodicFourierCoeff_neg_eq (periodicMathieuMode_periodic q n)]
  by_cases hn : n < 0
  · simp only [hn, periodicMathieuMode, ↓reduceIte, periodicFourierCoeff, mathieuSe_neg,
      neg_mul, intervalIntegral.integral_neg, mul_neg]
  · simp only [hn, periodicMathieuMode, ↓reduceIte, periodicFourierCoeff, mathieuCe_neg]

/-- Opposite frequencies have the same weighted Fourier mass. -/
private theorem periodicModeFourierMass_neg (s q : ℝ) (n k : ℤ) :
    periodicModeFourierMass s q n (-k) = periodicModeFourierMass s q n k := by
  unfold periodicModeFourierMass
  rw [periodicFourierWeight_neg, periodicMathieuMode_coeff_neg]
  split_ifs
  · rw [norm_neg]
  · rfl

/-- The signed Mathieu mode represented by its weighted trigonometric coefficients. -/
private def periodicWeightedMathieuMode {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) : ModeL1 :=
  periodicTrigData (summable_periodicMathieuMode_coeff hs q n)

/-- The modulus of each trigonometric entry is controlled by the weighted Fourier data. -/
private theorem norm_periodicWeightedMathieuMode_apply {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n k : ℤ) :
    ‖periodicWeightedMathieuMode hs q n k‖ =
      ‖periodicTrigCoeff (periodicFourierCoeff (periodicMathieuMode q n)) k‖ *
        periodicFourierWeight s k := by
  change ‖(periodicFourierWeight s k : ℂ) * _‖ = _
  rw [norm_mul, norm_real, Real.norm_of_nonneg (periodicFourierWeight_pos _ _).le, mul_comm]

/-- At nonzero index parity eliminates the opposite trigonometric entry. -/
private theorem periodicWeightedMathieuMode_apply_neg_index {s : ℝ} (hs : 0 ≤ s)
    (q : ℝ) {n : ℤ} (hn : n ≠ 0) : periodicWeightedMathieuMode hs q n (-n) = 0 := by
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  change (periodicFourierWeight s (-n) : ℂ) * periodicTrigCoeff c (-n) = 0
  have he : c (-n) = if n < 0 then -c n else c n := periodicMathieuMode_coeff_neg q n n
  by_cases hp : n < 0
  · have hh : ¬ -n < 0 := by omega
    simp only [periodicTrigCoeff, neg_ne_zero.mpr hn, hh, ↓reduceIte, neg_neg, he,
      hp, neg_add_cancel, mul_zero]
  · have hh : -n < 0 := by omega
    simp only [periodicTrigCoeff, neg_ne_zero.mpr hn, hh, ↓reduceIte, neg_neg, he,
      hp, sub_self, mul_zero]

/-- The central trigonometric coefficient accounts for both central Fourier masses. -/
private theorem norm_periodicWeightedMathieuMode_apply_self {s : ℝ} (hs : 0 ≤ s)
    (q : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ‖periodicWeightedMathieuMode hs q n n‖ = 2 * periodicModeFourierMass s q n n := by
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  rw [norm_periodicWeightedMathieuMode_apply]
  have he : c (-n) = if n < 0 then -c n else c n := periodicMathieuMode_coeff_neg q n n
  change ‖periodicTrigCoeff c n‖ * _ = 2 * (‖c n‖ * _)
  have h (z : ℂ) : ‖z + z‖ = 2 * ‖z‖ := by rw [← two_mul, norm_mul, Complex.norm_ofNat]
  by_cases hp : n < 0
  · simp only [periodicTrigCoeff, hn, hp, ↓reduceIte, he, norm_mul, norm_I, one_mul]
    rw [show -c n - c n = -(c n + c n) by ring, norm_neg, h, mul_assoc]
  · simp only [periodicTrigCoeff, hn, hp, ↓reduceIte, he, h, mul_assoc]

/-- Total weighted mass splits into the central entry and the remaining Fourier tail. -/
private theorem periodicModeFourierMass_eq_add_tail {s : ℝ} (hs : 0 ≤ s) (q : ℝ)
    {n : ℤ} (hn : n ≠ 0) :
    (∑' k, periodicModeFourierMass s q n k) =
      ‖periodicWeightedMathieuMode hs q n n‖ + ∑' k, periodicModeFourierTail s q n k := by
  let U := periodicModeFourierMass s q n
  let P (k : ℤ) := if k = n then U n else 0
  let Q (k : ℤ) := if k = -n then U n else 0
  have hn' : n ≠ -n := by omega
  have hP : HasSum P (U n) := hasSum_ite_eq _ _
  have hQ : HasSum Q (U n) := hasSum_ite_eq _ _
  have he (k : ℤ) : P k + Q k + periodicModeFourierTail s q n k = U k := by
    rcases eq_or_ne k n with rfl | hk
    · simp [P, Q, hn', periodicModeFourierTail]
    rcases eq_or_ne k (-n) with rfl | hk'
    · simpa only [P, Q, hk, ↓reduceIte, zero_add, Int.natAbs_neg,
        periodicModeFourierTail, add_zero, U] using (periodicModeFourierMass_neg s q n n).symm
    · have hAbs : k.natAbs ≠ n.natAbs := by
        exact fun h => (Int.natAbs_eq_natAbs_iff.mp h).elim hk hk'
      simp only [P, Q, hk, hk', ↓reduceIte, periodicModeFourierTail, hAbs, zero_add, U]
  have h := ((hP.add hQ).add (summable_periodicModeFourierTail hs q n).hasSum).congr_fun
    fun k => (he k).symm
  rw [h.tsum_eq, norm_periodicWeightedMathieuMode_apply_self hs q hn, two_mul]

end DLMF.Mathieu
