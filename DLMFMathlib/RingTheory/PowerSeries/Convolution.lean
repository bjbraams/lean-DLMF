/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Coefficient convolution for power series

A range form of the antidiagonal sum and its specialization to a right factor
whose lower coefficients vanish.
-/

public noncomputable section

open Finset

namespace PowerSeries

/-- The coefficient of a product, summed over the first index. -/
theorem coeff_mul_range {A : Type*} [Semiring A] (f g : PowerSeries A) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

/-- If the lower coefficients of the right factor vanish, only its current coefficient
and the constant coefficient of the left factor contribute to the convolution. -/
theorem coeff_mul_eq_first_of_lower_zero {A : Type*} [Semiring A] {f g : PowerSeries A} {n : ℕ}
    (h : ∀ i < n, coeff i g = 0) : coeff n (f * g) = coeff 0 f * coeff n g := by
  rw [coeff_mul_range, sum_range_succ']
  simp only [Nat.sub_zero]
  have hsum :
      (∑ i ∈ range n, coeff (i + 1) f * coeff (n - (i + 1)) g) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [h _ (by omega), mul_zero]
  rw [hsum, zero_add]

end PowerSeries
