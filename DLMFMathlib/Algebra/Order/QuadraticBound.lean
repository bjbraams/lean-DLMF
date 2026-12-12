/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# A bound for a quadratic in terms of `1 + x²`

## Main results

* `abs_mul_sq_add_mul_add_le`: `|a x² + b x + c| ≤ (|a| + |b| + |c|)(1 + x²)`.
-/

public section

/-- A quadratic is bounded by the sum of the absolute values of its coefficients times
`1 + x²`: `|a x² + b x + c| ≤ (|a| + |b| + |c|)(1 + x²)`. -/
theorem abs_mul_sq_add_mul_add_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c x : K) :
    |a * x ^ 2 + b * x + c| ≤ (|a| + |b| + |c|) * (1 + x ^ 2) := by
  have h1 : |x| ≤ 1 + x ^ 2 := by
    nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
  have h2 : |a * x ^ 2 + b * x + c| ≤ |a| * x ^ 2 + |b| * |x| + |c| := by
    calc _ ≤ |a * x ^ 2| + |b * x| + |c| := abs_add_three _ _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, sq_nonneg x,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg b)]
