/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential weights on a horizontal strip

The larger of the two boundary norms of a Fourier exponential bounds its norm everywhere
between the boundaries. The resulting weight on the integer modes is submultiplicative.
-/

noncomputable section

open Complex

namespace DLMF.Mathieu

/-- The maximum of the two exponential frequency weights on the strip boundaries. -/
private def stripWeight (l u : ℝ) (n : ℤ) : ℝ :=
  max (Real.exp (-2 * (n : ℝ) * l)) (Real.exp (-2 * (n : ℝ) * u))

/-- Both boundary exponentials are positive, so their maximum is positive. -/
private theorem stripWeight_pos (l u : ℝ) (n : ℤ) : 0 < stripWeight l u n :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

/-- The endpoint maximum controls the exponential throughout the strip. -/
private theorem exp_le_stripWeight {l u y : ℝ} (hl : l ≤ y) (hu : y ≤ u) (n : ℤ) :
    Real.exp (-2 * (n : ℝ) * y) ≤ stripWeight l u n := by
  rcases le_or_gt 0 (n : ℝ) with h | h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by linarith))).trans
      (le_max_left _ _)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by linarith))).trans
      (le_max_right _ _)

/-- On a strip containing the real axis every frequency weight is at least one. -/
private theorem one_le_stripWeight {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (n : ℤ) :
    1 ≤ stripWeight l u n := by
  simpa using exp_le_stripWeight hl hu n

/-- The larger absolute endpoint bounds the weight by a symmetric exponential. -/
private theorem stripWeight_le_exp_abs (l u : ℝ) (n : ℤ) :
    stripWeight l u n ≤ Real.exp (2 * max |l| |u| * |(n : ℝ)|) := by
  have h (y : ℝ) (hy : |y| ≤ max |l| |u|) :
      Real.exp (-2 * (n : ℝ) * y) ≤ Real.exp (2 * max |l| |u| * |(n : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ abs (-2 * (n : ℝ) * y) := le_abs_self _
      _ = 2 * |y| * |(n : ℝ)| := by simp only [abs_mul, abs_neg, abs_of_nonneg
          (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ _ := by gcongr
  exact max_le (h l (le_max_left _ _)) (h u (le_max_right _ _))

/-- The strip weight is submultiplicative under frequency addition. -/
private theorem stripWeight_add_le_mul (l u : ℝ) (n m : ℤ) :
    stripWeight l u (n + m) ≤ stripWeight l u n * stripWeight l u m := by
  have h (y : ℝ) (hy : ∀ k : ℤ, Real.exp (-2 * (k : ℝ) * y) ≤ stripWeight l u k) :
      Real.exp (-2 * ((n + m : ℤ) : ℝ) * y) ≤ stripWeight l u n * stripWeight l u m := by
    rw [show -2 * ((n + m : ℤ) : ℝ) * y = -2 * (n : ℝ) * y + -2 * (m : ℝ) * y by
      push_cast; ring, Real.exp_add]
    exact mul_le_mul (hy n) (hy m) (Real.exp_pos _).le (stripWeight_pos _ _ _).le
  exact max_le (h l fun _ => le_max_left _ _) (h u fun _ => le_max_right _ _)

/-- A ratio of weights is bounded by the weight at the frequency difference. -/
private theorem stripWeight_div_le (l u : ℝ) (n m : ℤ) :
    stripWeight l u n / stripWeight l u m ≤ stripWeight l u (n - m) := by
  apply (div_le_iff₀ (stripWeight_pos _ _ _)).mpr
  simpa only [sub_add_cancel] using stripWeight_add_le_mul l u (n - m) m

/-- The modulus of an even Fourier mode depends only on the imaginary coordinate. -/
private theorem norm_exp_two_mul_int_mul_I (m : ℤ) (z : ℂ) :
    ‖Complex.exp (2 * m * z * I)‖ = Real.exp (-2 * (m : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  norm_num [Complex.mul_re, Complex.mul_im]

end DLMF.Mathieu
