module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.StripExpansion
import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.FourierSeries
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMFMathlib.Analysis.Fourier.EntirePeriodic

/-!
# Periodic Mathieu expansions of trigonometric functions

The cosine and sine of `m z` expand in the periodic `mathieuCe` and `mathieuSe` modes with
coefficients from `mathieuFourierA` and `mathieuFourierB`. We separate even and odd frequencies
and account for the factor two in the constant term.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- The period integral of a sine against a Mathieu cosine vanishes by parity. -/
private theorem integral_sin_mul_mathieuCe_eq_zero (m n : ℕ) (q : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, Complex.sin (m * t) * mathieuCe n t q) = 0 := by
  simp_rw [mul_comm (Complex.sin _)]
  have hp : Function.Periodic (fun t : ℝ => mathieuCe n t q * Complex.sin (m * t)) (2 * π) := by
    simpa only [Int.cast_natCast] using
      periodic_mul_sin_int_mul (F := fun z => mathieuCe n z q) (mathieuCe_periodic_two_pi n q) m
  apply intervalIntegral_eq_zero_of_periodic_odd hp
  intro x
  simp only [ofReal_neg, mul_neg, Complex.sin_neg, mathieuCe_neg]

/-- The period integral of a cosine against a Mathieu sine vanishes by parity. -/
private theorem integral_cos_mul_mathieuSe_eq_zero (m : ℕ) {n : ℕ} (hn : n ≠ 0) (q : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, Complex.cos (m * t) * mathieuSe n t q) = 0 := by
  simp_rw [mul_comm (Complex.cos _)]
  have hp : Function.Periodic (fun t : ℝ => mathieuSe n t q * Complex.cos (m * t)) (2 * π) := by
    simpa only [Int.cast_natCast] using
      periodic_mul_cos_int_mul (F := fun z => mathieuSe n z q) (mathieuSe_periodic_two_pi hn q) m
  apply intervalIntegral_eq_zero_of_periodic_odd hp
  intro x
  simp only [ofReal_neg, mul_neg, Complex.cos_neg, mathieuSe_neg, neg_mul]

/-- The Mathieu cosine expansion sums to the given cosine with a doubled constant coefficient. -/
private theorem hasSum_cos_mathieuCe (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (if m = 0 then 2 else 1) * mathieuFourierA n m q * mathieuCe n z q)
      (Complex.cos (m * z)) := by
  let c := |z.im| + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hz : z ∈ periodicStrip c := by change |z.im| < |z.im| + 1; linarith
  have hper (w : ℂ) : Complex.cos (m * (w + 2 * π)) = Complex.cos (m * w) := by
    rw [show (m : ℂ) * (w + 2 * π) = m * w + (m : ℤ) * (2 * π) by push_cast; ring,
      Complex.cos_add_int_mul_two_pi]
  have h := (hasSum_periodicMathieu_expansion (f := fun w => Complex.cos (m * w))
    hc (by fun_prop) (fun w _ => hper w) q).1 z hz
  refine h.congr_fun fun n => ?_
  have hC :
      (if m = 0 then (2 : ℂ) else 1) * mathieuFourierA n m q =
        (1 / π : ℂ) * ∫ t in (0 : ℝ)..2 * π, Complex.cos (m * t) * mathieuCe n t q := by
    rw [mathieuFourierA_def]
    simp_rw [mul_comm (Complex.cos _)]
    split_ifs
    · ring
    · rw [one_mul]
  rw [hC, periodicMathieuNatTerm]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, add_zero]
  · simp only [hn, ↓reduceIte, integral_cos_mul_mathieuSe_eq_zero m hn q,
      mul_zero, zero_mul, add_zero]

/-- The Mathieu sine expansion over positive indices sums to the given sine. -/
private theorem hasSum_sin_mathieuSe (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => if n = 0 then 0 else mathieuFourierB n m q * mathieuSe n z q)
      (Complex.sin (m * z)) := by
  let c := |z.im| + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hz : z ∈ periodicStrip c := by change |z.im| < |z.im| + 1; linarith
  have hper (w : ℂ) : Complex.sin (m * (w + 2 * π)) = Complex.sin (m * w) := by
    rw [show (m : ℂ) * (w + 2 * π) = m * w + (m : ℤ) * (2 * π) by push_cast; ring,
      Complex.sin_add_int_mul_two_pi]
  have h := (hasSum_periodicMathieu_expansion (f := fun w => Complex.sin (m * w))
    hc (by fun_prop) (fun w _ => hper w) q).1 z hz
  refine h.congr_fun fun n => ?_
  rw [periodicMathieuNatTerm, integral_sin_mul_mathieuCe_eq_zero, mul_zero, zero_mul, zero_add]
  simp only [mathieuFourierB_def, mul_comm (Complex.sin _)]

/-- A series vanishing at all odd indices has the same sum over even indices. -/
private theorem hasSum_even_of_odd_eq_zero {u : ℕ → ℂ} {v : ℂ} (h : HasSum u v)
    (hzero : ∀ n : ℕ, u (2 * n + 1) = 0) : HasSum (fun n => u (2 * n)) v := by
  apply ((show Function.Injective (fun n : ℕ => 2 * n) from by
    intro m n h; dsimp only at h; omega).hasSum_iff (fun n hn => ?_)).mpr h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (hn ⟨k, rfl⟩).elim
  · exact hzero k

/-- A series vanishing at all even indices has the same sum over odd indices. -/
private theorem hasSum_odd_of_even_eq_zero {u : ℕ → ℂ} {v : ℂ} (h : HasSum u v)
    (hzero : ∀ n : ℕ, u (2 * n) = 0) : HasSum (fun n => u (2 * n + 1)) v := by
  apply ((show Function.Injective (fun n : ℕ => 2 * n + 1) from by
    intro m n h; dsimp only at h; omega).hasSum_iff (fun n hn => ?_)).mpr h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hzero k
  · exact (hn ⟨k, rfl⟩).elim

/-- The even-index Mathieu cosine expansion of the constant function sums to one. -/
private theorem hasSum_one_periodicMathieu (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => 2 * mathieuFourierA (2 * n) 0 q * mathieuCe (2 * n) z q) 1 := by
  have h := hasSum_even_of_odd_eq_zero (hasSum_cos_mathieuCe 0 q z) (fun n => by
    have H := mathieuFourierA_odd_even n 0 q
    rw [mul_zero] at H
    rw [H]
    simp)
  simpa only [ite_true, Nat.cast_zero, zero_mul, Complex.cos_zero] using h

/-- An even-frequency cosine expands in even-index Mathieu cosines. -/
private theorem hasSum_cos_even_periodicMathieu {m : ℕ} (hm : m ≠ 0) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierA (2 * n) (2 * m) q * mathieuCe (2 * n) z q)
      (Complex.cos (2 * m * z)) := by
  have h := hasSum_even_of_odd_eq_zero (hasSum_cos_mathieuCe (2 * m) q z) (fun n => by
    rw [mathieuFourierA_odd_even]
    simp)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show 2 * m ≠ 0 by omega, ↓reduceIte, one_mul] using h

/-- An odd-frequency cosine expands in odd-index Mathieu cosines. -/
private theorem hasSum_cos_odd_periodicMathieu (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierA (2 * n + 1) (2 * m + 1) q * mathieuCe (2 * n + 1) z q)
      (Complex.cos ((2 * m + 1) * z)) := by
  have h := hasSum_odd_of_even_eq_zero (hasSum_cos_mathieuCe (2 * m + 1) q z) (fun n => by
    rw [mathieuFourierA_even_odd]
    simp)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    show 2 * m + 1 ≠ 0 by omega, ↓reduceIte, one_mul] using h

/-- An odd-frequency sine expands in odd-index Mathieu sines. -/
private theorem hasSum_sin_odd_periodicMathieu (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierB (2 * n + 1) (2 * m + 1) q * mathieuSe (2 * n + 1) z q)
      (Complex.sin ((2 * m + 1) * z)) := by
  have h := hasSum_odd_of_even_eq_zero (hasSum_sin_mathieuSe (2 * m + 1) q z) (fun n => by
    cases n with
    | zero => simp
    | succ n =>
        simp only [show 2 * (n + 1) = 2 * n + 2 by omega, mathieuFourierB_even_odd, zero_mul,
          ite_self])
  have h' := h.congr_fun (g := fun n =>
    mathieuFourierB (2 * n + 1) (2 * m + 1) q * mathieuSe (2 * n + 1) z q)
    (fun n => by simp only [show 2 * n + 1 ≠ 0 by omega, ↓reduceIte])
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h'

/-- An even-frequency sine expands in even-index Mathieu sines. -/
private theorem hasSum_sin_even_periodicMathieu (m : ℕ) (q : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => mathieuFourierB (2 * n + 2) (2 * m + 2) q * mathieuSe (2 * n + 2) z q)
      (Complex.sin ((2 * m + 2) * z)) := by
  have h := hasSum_even_of_odd_eq_zero (hasSum_sin_mathieuSe (2 * m + 2) q z) (fun n => by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, mathieuFourierB_odd_even]
    simp)
  have he := (hasSum_nat_add_iff' (f := fun n : ℕ =>
    if 2 * n = 0 then 0 else mathieuFourierB (2 * n) (2 * m + 2) q * mathieuSe (2 * n) z q)
    1).2 (by simpa using h)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    show ∀ n : ℕ, 2 * (n + 1) = 2 * n + 2 by omega, show ∀ n : ℕ, 2 * n + 2 ≠ 0 by omega,
    ↓reduceIte, Finset.sum_range_one, mul_zero, sub_zero] using he

end DLMF.Mathieu
