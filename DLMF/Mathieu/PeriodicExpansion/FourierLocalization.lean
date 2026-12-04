module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.PeriodicExpansion.ModeData

/-!
# Weighted localization at the two central Fourier frequencies
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

private def periodicModeFourierMass (s q : ℝ) (n k : ℤ) : ℝ :=
  ‖periodicFourierCoeff (periodicMathieuMode q n) k‖ * periodicFourierWeight s k

private def periodicModeFourierTail (s q : ℝ) (n k : ℤ) : ℝ :=
  if k.natAbs = n.natAbs then 0 else periodicModeFourierMass s q n k

private theorem periodicModeFourierMass_nonneg (s q : ℝ) (n k : ℤ) :
    0 ≤ periodicModeFourierMass s q n k :=
  mul_nonneg (norm_nonneg _) (periodicFourierWeight_pos _ _).le

private theorem summable_periodicModeFourierMass {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) :
    Summable (periodicModeFourierMass s q n) :=
  periodicMathieuMode_coeff_summable hs q n

private theorem summable_periodicModeFourierTail {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) :
    Summable (periodicModeFourierTail s q n) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_periodicModeFourierMass hs q n)
  · intro k
    unfold periodicModeFourierTail
    split_ifs
    · exact le_rfl
    · exact periodicModeFourierMass_nonneg ..
  · intro k
    unfold periodicModeFourierTail
    split_ifs
    · exact periodicModeFourierMass_nonneg ..
    · exact le_rfl

private theorem periodicModeFourierMass_mul_gap_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n k : ℤ) :
    periodicModeFourierMass s q n k * |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2| ≤
      (|q| * Real.exp (2 * s)) *
        (periodicModeFourierMass s q n (k - 2) + periodicModeFourierMass s q n (k + 2)) := by
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  let W := periodicFourierWeight s
  have he := mathieuMode_fourierRecurrence (isMathieuSolution_periodicMathieuMode q n)
    (periodicMathieuMode_periodic q n) k
  have hnorm := congrArg norm he
  simp only [norm_mul, ← ofReal_intCast, ← ofReal_pow, ← ofReal_sub, norm_real,
    Real.norm_eq_abs] at hnorm
  change _ * ‖c k‖ = |q| * ‖c (k - 2) + c (k + 2)‖ at hnorm
  have h₁ : W k ≤ W (k - 2) * Real.exp (2 * s) := by
    have H := periodicFourierWeight_shift_le hs k (-2)
    norm_num [← sub_eq_add_neg, mul_comm s] at H
    exact H
  have h₂ : W k ≤ W (k + 2) * Real.exp (2 * s) := by
    have H := periodicFourierWeight_shift_le hs k 2
    norm_num [mul_comm s] at H
    exact H
  change (‖c k‖ * W k) * _ ≤ _
  calc
    _ = |q| * ‖c (k - 2) + c (k + 2)‖ * W k := by
      linear_combination W k * hnorm
    _ ≤ |q| * (‖c (k - 2)‖ + ‖c (k + 2)‖) * W k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
        (periodicFourierWeight_pos _ _).le
    _ = |q| * (‖c (k - 2)‖ * W k + ‖c (k + 2)‖ * W k) := by ring
    _ ≤ |q| * (‖c (k - 2)‖ * (W (k - 2) * Real.exp (2 * s)) +
          ‖c (k + 2)‖ * (W (k + 2) * Real.exp (2 * s))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (abs_nonneg _)
    _ = _ := by dsimp only [periodicModeFourierMass, W, c]; ring

private theorem periodicModeFourierTail_sum_le {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ)
    {R : ℝ} (hR : 0 < R)
    (hgap : ∀ k : ℤ, k.natAbs ≠ n.natAbs → R ≤ |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2|) :
    (∑' k, periodicModeFourierTail s q n k) ≤
      (2 * |q| * Real.exp (2 * s) / R) * ∑' k, periodicModeFourierMass s q n k := by
  let U := periodicModeFourierMass s q n
  let B := |q| * Real.exp (2 * s) / R
  have hB : 0 ≤ B := by positivity
  have hU := summable_periodicModeFourierMass hs q n
  have hShift (k : ℤ) : Summable (fun j => U (j + k)) :=
    (Equiv.addRight k).summable_iff.mpr hU
  have hBnd (k : ℤ) : periodicModeFourierTail s q n k ≤ B * (U (k - 2) + U (k + 2)) := by
    by_cases hk : k.natAbs = n.natAbs
    · rw [periodicModeFourierTail, ite_eq_left hk]
      exact mul_nonneg hB (add_nonneg (periodicModeFourierMass_nonneg ..)
        (periodicModeFourierMass_nonneg ..))
    · rw [periodicModeFourierTail, ite_eq_right hk]
      have h := (mul_le_mul_of_nonneg_left (hgap k hk) (periodicModeFourierMass_nonneg ..)).trans
        (periodicModeFourierMass_mul_gap_le hs q n k)
      apply (le_div_iff₀ hR).mpr at h
      simpa only [B, div_mul_eq_mul_div] using h
  have hS : Summable (fun j : ℤ => B * (U (j - 2) + U (j + 2))) :=
    by simpa only [sub_eq_add_neg] using (((hShift (-2)).add (hShift 2)).mul_left B)
  calc
    _ ≤ ∑' k : ℤ, B * (U (k - 2) + U (k + 2)) :=
      (summable_periodicModeFourierTail hs q n).tsum_le_tsum hBnd hS
    _ = _ := by
      simp only [sub_eq_add_neg]
      rw [tsum_mul_left, Summable.tsum_add (hShift (-2)) (hShift 2)]
      change B * ((∑' k, U ((Equiv.addRight (-2)) k)) + ∑' k, U ((Equiv.addRight 2) k)) = _
      rw [Equiv.tsum_eq, Equiv.tsum_eq]
      dsimp only [B, U]
      ring

end DLMF.Mathieu
