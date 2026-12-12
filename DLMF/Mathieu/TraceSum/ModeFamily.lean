module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.ModeData
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Spectra
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The four separated Mathieu mode families

The free modes in each family have successive frequencies differing by two.
Multiplication by `2 cos(2z)` is tridiagonal in these modes.
-/

noncomputable section

open Complex Set
open scoped Real ComplexConjugate

namespace DLMF.Mathieu

/-- The frequency in the selected sine or cosine parity block. -/
private def traceFrequency (sine odd : Bool) (k : ℕ) : ℕ :=
  2 * k + if odd then 1 else if sine then 2 else 0

/-- The signed index encoding the chosen trace family. -/
private def traceModeIndex (sine odd : Bool) (k : ℕ) : ℤ :=
  if sine then -(traceFrequency sine odd k : ℤ) else traceFrequency sine odd k

/-- The Mathieu mode at the signed trace index. -/
private def traceMode (sine odd : Bool) (q : ℝ) (k : ℕ) : ℂ → ℂ :=
  periodicMathieuMode q (traceModeIndex sine odd k)

/-- The characteristic value of the indexed trace mode. -/
private def traceEigenvalue (sine odd : Bool) (q : ℝ) (k : ℕ) : ℝ :=
  periodicMathieuEigenvalue q (traceModeIndex sine odd k)

/-- The unperturbed squared trace frequency. -/
private def traceSquare (sine odd : Bool) (k : ℕ) : ℝ :=
  (traceFrequency sine odd k : ℝ) ^ 2

/-- All trace frequencies except the constant cosine mode are positive. -/
private theorem traceFrequency_pos {sine odd : Bool} (k : ℕ)
    (h : sine = true ∨ odd = true ∨ k ≠ 0) :
    0 < traceFrequency sine odd k := by
  cases sine <;> cases odd <;> simp [traceFrequency] at h ⊢; omega

/-- The absolute trace index equals the corresponding frequency. -/
private theorem traceModeIndex_natAbs (sine odd : Bool) (k : ℕ) :
    (traceModeIndex sine odd k).natAbs = traceFrequency sine odd k := by
  cases sine <;> simp [traceModeIndex]

/-- The parity bit of the trace frequency equals the block flag. -/
private theorem traceModeIndex_bodd (sine odd : Bool) (k : ℕ) :
    (traceModeIndex sine odd k).natAbs.bodd = odd := by
  rw [traceModeIndex_natAbs]
  cases sine <;> cases odd <;> simp [traceFrequency, Nat.bodd_mul]

/-- Negative trace indices encode precisely the sine block. -/
private theorem traceModeIndex_neg_iff (sine odd : Bool) (k : ℕ) :
    traceModeIndex sine odd k < 0 ↔ sine = true := by
  cases sine
  · simp [traceModeIndex]
  · have h := traceFrequency_pos k (sine := true) (odd := odd) (Or.inl rfl)
    simp [traceModeIndex, h]

/-- Within each block the trace index determines the position. -/
private theorem injective_traceModeIndex (sine odd : Bool) :
    Function.Injective (traceModeIndex sine odd) := by
  intro i j h
  have H := congrArg Int.natAbs h
  rw [traceModeIndex_natAbs, traceModeIndex_natAbs] at H
  unfold traceFrequency at H
  omega

/-- Each signed frequency of the selected type has a trace index. -/
private theorem exists_traceModeIndex_eq {n : ℤ} {sine odd : Bool}
    (hs : (n < 0 ↔ sine = true)) (ho : n.natAbs.bodd = odd) :
    ∃ k : ℕ, traceModeIndex sine odd k = n := by
  have h (k : ℕ) (hk : traceFrequency sine odd k = n.natAbs) :
      traceModeIndex sine odd k = n := by
    have H := (Int.natAbs_eq_natAbs_iff.mp ((traceModeIndex_natAbs sine odd k).trans hk))
    refine H.elim id fun He => ?_
    have hb := traceModeIndex_neg_iff sine odd k
    rcases eq_or_ne n 0 with rfl | hn
    · simpa only [neg_zero] using He
    rw [He] at hb
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hbn := hs.mp hn
      have := hb.mpr hbn
      omega
    · have hbn := hb.mp (neg_lt_zero.mpr hn)
      have := hs.mpr hbn
      omega
  rcases Nat.even_or_odd' n.natAbs with ⟨j, hj | hj⟩
  · rw [hj] at ho
    simp [Nat.bodd_mul] at ho
    subst odd
    cases sine
    · exact ⟨j, h j (by simp [traceFrequency, hj])⟩
    · have hneg : n < 0 := hs.mpr rfl
      have hn' := Int.natAbs_pos.mpr hneg.ne
      have hj' : j = (j - 1) + 1 := by omega
      refine ⟨j - 1, h (j - 1) ?_⟩
      simp only [traceFrequency, Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [hj] at ho
    simp [Nat.bodd_mul] at ho
    subst odd
    exact ⟨j, h j (by simp [traceFrequency, hj])⟩

/-- The trace mode evaluates to the chosen Mathieu cosine or sine. -/
private theorem traceMode_eq (sine odd : Bool) (q : ℝ) (k : ℕ) (z : ℂ) :
    traceMode sine odd q k z = if sine then mathieuSe (traceFrequency sine odd k) z q
      else mathieuCe (traceFrequency sine odd k) z q := by
  unfold traceMode periodicMathieuMode
  simp only [traceModeIndex_neg_iff, traceModeIndex_natAbs]
  split_ifs <;> rfl

/-- The trace eigenvalue is the corresponding A or B characteristic value. -/
private theorem traceEigenvalue_eq (sine odd : Bool) (q : ℝ) (k : ℕ) :
    traceEigenvalue sine odd q k =
      if sine then mathieuB (traceFrequency sine odd k) q
      else mathieuA (traceFrequency sine odd k) q := by
  unfold traceEigenvalue periodicMathieuEigenvalue
  simp only [traceModeIndex_neg_iff, traceModeIndex_natAbs]

/-- The eigenvalues increase strictly within a fixed trace family. -/
private theorem strictMono_traceEigenvalue (sine odd : Bool) (q : ℝ) :
    StrictMono (traceEigenvalue sine odd q) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hk : traceFrequency sine odd (k + 1) = traceFrequency sine odd k + 2 := by
    unfold traceFrequency
    omega
  simp only [traceEigenvalue_eq, hk]
  cases sine
  · exact mathieuA_lt_mathieuA_add_two _ _
  · exact mathieuB_lt_mathieuB_add_two (traceFrequency_pos k (Or.inl rfl)).ne' q

/-- The squared trace frequencies are nondecreasing. -/
private theorem monotone_traceSquare (sine odd : Bool) : Monotone (traceSquare sine odd) := by
  intro i j hij
  have h : traceFrequency sine odd i ≤ traceFrequency sine odd j := by
    unfold traceFrequency
    omega
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2

/-- Squaring removes the sign from the mode index. -/
private theorem traceSquare_eq (sine odd : Bool) (k : ℕ) :
    traceSquare sine odd k = (traceModeIndex sine odd k : ℝ) ^ 2 := by
  cases sine <;> simp [traceSquare, traceModeIndex]

/-- At zero coupling each characteristic value equals its frequency squared. -/
private theorem traceEigenvalue_zero (sine odd : Bool) (k : ℕ) :
    traceEigenvalue sine odd 0 k = traceSquare sine odd k := by
  rw [traceSquare_eq]
  exact periodicMathieuEigenvalue_zero _

/-- Neighboring tridiagonal coupling with the constant cosine normalization. -/
private def traceLink (sine odd : Bool) (k : ℕ) : ℝ :=
  if sine || odd then 1 else if k = 0 then Real.sqrt 2 else 1

/-- Diagonal correction concentrated at the initial odd frequency. -/
private def traceBias (sine odd : Bool) (k : ℕ) : ℝ :=
  if k = 0 ∧ odd = true then if sine then -1 else 1 else 0

/-- The coupling weights have absolute value at most two. -/
private theorem abs_traceLink_le (sine odd : Bool) (k : ℕ) : |traceLink sine odd k| ≤ 2 := by
  unfold traceLink
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    norm_num
  · norm_num

/-- The diagonal correction has absolute value at most one. -/
private theorem abs_traceBias_le (sine odd : Bool) (k : ℕ) : |traceBias sine odd k| ≤ 1 := by
  unfold traceBias
  split_ifs <;> norm_num

/-- The free cosine mode in trace normalization. -/
private theorem traceFreeA (odd : Bool) {k : ℕ} (h : odd = true ∨ k ≠ 0) (z : ℂ) :
    traceMode false odd 0 k z = Complex.cos (traceFrequency false odd k * z) := by
  simp only [traceMode_eq, Bool.false_eq_true, ↓reduceIte]
  exact mathieuCe_q_zero (traceFrequency_pos k (Or.inr h)).ne' z

/-- The free sine mode in trace normalization. -/
private theorem traceFreeB (odd : Bool) (k : ℕ) (z : ℂ) :
    traceMode true odd 0 k z = Complex.sin (traceFrequency true odd k * z) := by
  simp only [traceMode_eq, ↓reduceIte]
  exact mathieuSe_q_zero (traceFrequency_pos k (Or.inl rfl)).ne' z

/-- The normalized constant cosine equals the reciprocal square root of two. -/
private theorem traceFreeA_zero (z : ℂ) : traceMode false false 0 0 z = (1 : ℂ) / Real.sqrt 2 := by
  simpa only [traceMode_eq, traceFrequency, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    using mathieuCe_zero_zero z

/-- Twice the cosine product is the sum of two cosines. -/
private theorem two_cos_mul_cos (w z : ℂ) :
    2 * Complex.cos w * Complex.cos z = Complex.cos (z - w) + Complex.cos (z + w) := by
  rw [Complex.cos_sub, Complex.cos_add]
  ring

/-- Twice a cosine-sine product splits into two sine modes. -/
private theorem two_cos_mul_sin (w z : ℂ) :
    2 * Complex.cos w * Complex.sin z = Complex.sin (z - w) + Complex.sin (z + w) := by
  rw [Complex.sin_sub, Complex.sin_add]
  ring

/-- The double-angle cosine acts on the first free mode by a boundary recurrence. -/
private theorem traceFreeMode_mul_cos_at_zero (sine odd : Bool) (z : ℂ) :
    2 * Complex.cos (2 * z) * traceMode sine odd 0 0 z =
      traceBias sine odd 0 * traceMode sine odd 0 0 z +
      traceLink sine odd 0 * traceMode sine odd 0 1 z := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  cases sine <;> cases odd
  · rw [traceFreeA_zero, traceFreeA false (k := 1) (Or.inr (by decide)) z]
    simp [traceFrequency, traceBias, traceLink]
    rw [← div_eq_mul_inv, div_eq_iff hc]
    linear_combination -Complex.cos (2 * z) * h2
  · simp [traceFreeA true (Or.inl rfl), traceFrequency, traceBias, traceLink]
    rw [two_cos_mul_cos, show z - 2 * z = -z by ring, Complex.cos_neg]
    rw [show z + 2 * z = 3 * z by ring]
  · simp [traceFreeB, traceFrequency, traceBias, traceLink]
    rw [two_cos_mul_sin, sub_self, Complex.sin_zero, zero_add]
    ring
  · simp [traceFreeB, traceFrequency, traceBias, traceLink]
    rw [two_cos_mul_sin, show z - 2 * z = -z by ring, Complex.sin_neg,
      show z + 2 * z = 3 * z by ring]

/-- Multiplication by the double-angle cosine couples neighboring free modes. -/
private theorem traceFreeMode_mul_cos (sine odd : Bool) (k : ℕ) (z : ℂ) :
    2 * Complex.cos (2 * z) * traceMode sine odd 0 k z =
      traceBias sine odd k * traceMode sine odd 0 k z +
      traceLink sine odd k * traceMode sine odd 0 (k + 1) z +
      (if k = 0 then 0 else
        (traceLink sine odd (k - 1) : ℂ) * traceMode sine odd 0 (k - 1) z) := by
  obtain rfl | hk := eq_or_ne k 0
  · simpa only [↓reduceIte, add_zero] using traceFreeMode_mul_cos_at_zero sine odd z
  have hBias : traceBias sine odd k = 0 := by simp [traceBias, hk]
  have hLink : traceLink sine odd k = 1 := by simp [traceLink, hk]
  have hplus : (traceFrequency sine odd k : ℂ) * z + 2 * z =
      (traceFrequency sine odd (k + 1) : ℂ) * z := by
    simp only [traceFrequency]
    push_cast
    ring
  have hminus : (traceFrequency sine odd k : ℂ) * z - 2 * z =
      (traceFrequency sine odd (k - 1) : ℂ) * z := by
    simp only [traceFrequency]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  rw [hBias, hLink]
  simp only [hk, ↓reduceIte, ofReal_zero, ofReal_one, zero_mul, zero_add, one_mul]
  cases sine
  · rw [traceFreeA odd (Or.inr hk), traceFreeA odd (k := k + 1) (Or.inr (by omega)),
      two_cos_mul_cos, hplus, hminus, add_comm]
    by_cases h : odd = true ∨ k - 1 ≠ 0
    · rw [traceFreeA odd h, show traceLink false odd (k - 1) = 1 by
        rcases h with h | h <;> simp [traceLink, h]]
      simp
    · have he : odd = false := Bool.eq_false_iff.mpr fun hodd => h (Or.inl hodd)
      have hk' : k - 1 = 0 := by tauto
      simp only [hk', he, traceLink, traceFrequency, Bool.false_eq_true, ↓reduceIte, Bool.false_or,
        traceFreeA_zero, add_zero, add_right_inj]
      norm_num [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne']
  · simp only [traceFreeB, traceLink, Bool.true_or, ↓reduceIte, ofReal_one, one_mul]
    rw [two_cos_mul_sin, hminus, hplus, add_comm]

end DLMF.Mathieu
