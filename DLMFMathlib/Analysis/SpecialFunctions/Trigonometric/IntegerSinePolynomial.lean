/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Trigonometric
import DLMFMathlib.Algebra.BigOperators
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Basic.Complex.BigOperators

/-!
# Integer polynomials for odd multiples of sine

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 1, Lemma 1.15,
constructs a polynomial with integer coefficients taking `sin x` to `sin((2k+1)x)`.
The explicit binomial formula also records its degree and its first derivative at zero.
-/

public noncomputable section

open Finset

namespace Polynomial

/-- The integer polynomial realizing an odd multiple of sine.
Duverney Chapter 1, Lemma 1.15. -/
@[expose] def integerSinePolynomial (k : ℕ) : ℤ[X] :=
  ∑ j ∈ range (k + 1), C ((-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ)) *
    X ^ (2 * j + 1) * (1 - X ^ 2) ^ (k - j)

/-- The finite binomial formula for the odd sine polynomial.
Duverney Chapter 1, Lemma 1.15. -/
theorem integerSinePolynomial_def (k : ℕ) :
    integerSinePolynomial k = ∑ j ∈ range (k + 1),
      C ((-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ)) *
        X ^ (2 * j + 1) * (1 - X ^ 2) ^ (k - j) := rfl

/-- The exact degree of the odd sine polynomial.
Duverney Chapter 1, Lemma 1.15. -/
theorem natDegree_integerSinePolynomial (k : ℕ) :
    (integerSinePolynomial k).natDegree = 2 * k + 1 := by
  let p : ℤ[X] := 1 - X ^ 2
  have hp : p.natDegree = 2 := by
    change (1 - (X : ℤ[X]) ^ 2).natDegree = _
    rw [natDegree_sub]
    exact natDegree_X_pow_sub_C 1
  have hpL : p.leadingCoeff = -1 := by
    change (1 - (X : ℤ[X]) ^ 2).leadingCoeff = _
    rw [← neg_sub, leadingCoeff_neg, leadingCoeff_X_pow_sub_one (by decide : 0 < 2)]
  have htop : (integerSinePolynomial k).coeff (2 * k + 1) =
      (-1 : ℤ) ^ k * ∑ j ∈ range (k + 1), ((2 * k + 1).choose (2 * j + 1) : ℤ) := by
    rw [integerSinePolynomial_def, finsetSum_coeff, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    rw [mul_assoc, coeff_C_mul, show 2 * k + 1 = 2 * (k - j) + (2 * j + 1) by omega,
      coeff_X_pow_mul]
    change (-1 : ℤ) ^ j * _ * (p ^ (k - j)).coeff _ = _
    rw [← show (p ^ (k - j)).natDegree = 2 * (k - j) by
        rw [natDegree_pow, hp, mul_comm],
      coeff_natDegree, leadingCoeff_pow, hpL]
    have he : (-1 : ℤ) ^ j * (-1) ^ (k - j) = (-1) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [mul_right_comm, he]
  apply le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [integerSinePolynomial_def]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjk : j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    let Cj := C ((-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ))
    change (Cj * X ^ (2 * j + 1) * p ^ (k - j)).natDegree ≤ 2 * k + 1
    calc
      _ ≤ (Cj * X ^ (2 * j + 1)).natDegree + (p ^ (k - j)).natDegree := natDegree_mul_le
      _ ≤ (Cj.natDegree + (X ^ (2 * j + 1) : ℤ[X]).natDegree) +
          (p ^ (k - j)).natDegree :=
        Nat.add_le_add_right (natDegree_mul_le (p := Cj) (q := X ^ (2 * j + 1))) _
      _ ≤ _ := by
        simp only [Cj, natDegree_C, natDegree_X, zero_add, natDegree_pow, mul_one, hp]
        omega
  · rw [htop]
    refine mul_ne_zero (pow_ne_zero _ (by decide)) (ne_of_gt (sum_pos' ?_ ?_))
    · intro j _
      positivity
    · exact ⟨k, mem_range.mpr (Nat.lt_succ_self _), by simp⟩

/-- The odd sine polynomial vanishes at zero.
Duverney Chapter 1, Lemma 1.15. -/
theorem integerSinePolynomial_eval_zero (k : ℕ) :
    (integerSinePolynomial k).eval 0 = 0 := by
  simp [integerSinePolynomial, eval_finsetSum]

/-- Its derivative at zero is the odd multiplier.
Duverney Chapter 1, Lemma 1.15. -/
theorem derivative_integerSinePolynomial_eval_zero (k : ℕ) :
    (integerSinePolynomial k).derivative.eval 0 = (2 * k + 1 : ℤ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  norm_num only [zero_add, Nat.cast_zero, mul_one]
  rw [integerSinePolynomial_def, finsetSum_coeff, sum_eq_single 0]
  · rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp [coeff_zero_eq_eval_zero]
  · intro j _ hj
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  · simp

/-- Evaluation at `sin x` gives the sine of the odd multiple.
Duverney Chapter 1, Lemma 1.15. -/
theorem integerSinePolynomial_eval_sin (k : ℕ) (x : ℝ) :
    (integerSinePolynomial k).eval₂ (Int.castRingHom ℝ) (Real.sin x) =
      Real.sin ((2 * k + 1) * x) := by
  let F (j : ℕ) : ℂ :=
    ((Real.sin x : ℂ) * Complex.I) ^ j * (Real.cos x : ℂ) ^ (2 * k + 1 - j) *
      ((2 * k + 1).choose j : ℂ)
  have he : Complex.exp (((2 * k + 1) * x : ℝ) * Complex.I) =
      ∑ j ∈ range (2 * (k + 1)), F j := by
    rw [show (((2 * k + 1) * x : ℝ) : ℂ) * Complex.I =
        (2 * k + 1 : ℕ) * ((x : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_ofReal_mul_I, add_comm, add_pow,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  rw [sum_range_two_mul] at he
  have him := congrArg Complex.im he
  rw [Complex.exp_ofReal_mul_I_im, Complex.im_sum] at him
  rw [him]
  simp only [integerSinePolynomial, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    eval₂_sub, eval₂_one]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  change _ = (F (2 * j) + F (2 * j + 1)).im
  have hi (j : ℕ) : Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  have hi' : Complex.I ^ (2 * j + 1) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, hi]
  dsimp only [F]
  rw [Complex.add_im, mul_pow, mul_pow, hi, hi',
    show 2 * k + 1 - (2 * j + 1) = 2 * (k - j) by omega, pow_mul]
  simp only [Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  rw [show Real.cos x ^ (2 * (k - j)) = (1 - Real.sin x ^ 2) ^ (k - j) by
    rw [pow_mul, Real.cos_sq']]
  change ((((-1 : ℤ) ^ j * ((2 * k + 1).choose (2 * j + 1) : ℤ) : ℤ) : ℝ) *
    _ * _) = _
  push_cast
  ring

end Polynomial
