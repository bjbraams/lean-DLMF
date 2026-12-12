/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Complex sine and cosine at integer multiples of `π`

Complex-argument companions of Mathlib's `Real.sin_sub_nat_mul_pi` and
`Real.cos_sub_nat_mul_pi`, and related parity facts.

## Main results

* `Complex.sin_sub_nat_mul_pi`, `Complex.cos_sub_nat_mul_pi`: `sin (z - mπ) = (-1)ᵐ sin z` and
  `cos (z - mπ) = (-1)ᵐ cos z`.
* `Complex.cos_nat_mul_pi_div_two_mul_one_sub_neg_one_pow`,
  `Complex.sin_nat_mul_pi_div_two_mul_one_add_neg_one_pow`: `cos (Nπ/2) (1 - (-1)ᴺ) = 0` and
  `sin (Nπ/2) (1 + (-1)ᴺ) = 0`.
* `Complex.sin_mul_pi_ne_zero_of_im_ne_zero`: `sin (zπ) ≠ 0` for non-real `z`.
-/

public section

open scoped Real

namespace Complex

/-- `sin (z - mπ) = (-1)ᵐ sin z` for complex `z`. -/
theorem sin_sub_nat_mul_pi (z : ℂ) (m : ℕ) : sin (z - m * π) = (-1) ^ m * sin z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z - ((m + 1 : ℕ) : ℂ) * π = (z - m * π) - π by push_cast; ring, sin_sub_pi, ih]
    ring

/-- `cos (z - mπ) = (-1)ᵐ cos z` for complex `z`. -/
theorem cos_sub_nat_mul_pi (z : ℂ) (m : ℕ) : cos (z - m * π) = (-1) ^ m * cos z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z - ((m + 1 : ℕ) : ℂ) * π = (z - m * π) - π by push_cast; ring, cos_sub_pi, ih]
    ring

/-- `cos (Nπ/2) (1 - (-1)ᴺ) = 0`: the cosine vanishes at odd `N`, the factor at even `N`. -/
theorem cos_nat_mul_pi_div_two_mul_one_sub_neg_one_pow (N : ℕ) :
    cos (N * π / 2) * (1 - (-1) ^ N) = 0 := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · simp [pow_mul]
  · have hc : cos (((2 * k + 1 : ℕ) : ℂ) * π / 2) = 0 := by
      rw [show ((2 * k + 1 : ℕ) : ℂ) * π / 2 = (k : ℂ) * π + π / 2 by push_cast; ring,
        cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
    rw [hc, zero_mul]

/-- `sin (Nπ/2) (1 + (-1)ᴺ) = 0`: the sine vanishes at even `N`, the factor at odd `N`. -/
theorem sin_nat_mul_pi_div_two_mul_one_add_neg_one_pow (N : ℕ) :
    sin (N * π / 2) * (1 + (-1) ^ N) = 0 := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have hs : sin (((2 * k : ℕ) : ℂ) * π / 2) = 0 := by
      rw [show ((2 * k : ℕ) : ℂ) * π / 2 = (k : ℂ) * π by push_cast; ring]
      exact sin_nat_mul_pi k
    rw [hs, zero_mul]
  · simp [pow_succ, pow_mul]

/-- A non-real `z` is not a zero of `sin (zπ)`. -/
theorem sin_mul_pi_ne_zero_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : sin (z * π) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h0
  have := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk
  apply h; rw [this]; simp

end Complex
