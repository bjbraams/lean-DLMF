/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Coefficients of finite sums in decreasing powers

For `∑ k ≤ n, a k X^(n-k)`, the coefficient at degree `j ≤ n` is `a (n-j)`;
all higher coefficients vanish. If `a 0 = 1`, the polynomial is monic of degree `n`.
These statements apply over an arbitrary semiring, with nontriviality needed only for
the prescribed degree. They use Mathlib’s coefficient and `IsMonicOfDegree` APIs.
-/

public noncomputable section

open Polynomial Finset

namespace Polynomial

/-- The coefficient of a finite power sum listed in decreasing powers is the
corresponding reversed coefficient, or zero above its degree bound. -/
theorem coeff_sum_range_C_mul_X_pow_sub {R : Type*} [Semiring R]
    (a : ℕ → R) (n j : ℕ) :
    (∑ k ∈ range (n + 1), C (a k) * X ^ (n - k)).coeff j =
      if j ≤ n then a (n - j) else 0 := by
  rw [finsetSum_coeff]
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceIte]
    rw [sum_eq_single (n - j)]
    · simp [coeff_C_mul, coeff_X_pow, Nat.sub_sub_self hj]
    · intro k hk hne
      have hkn : k ≤ n := by simpa using mem_range.mp hk
      have hkj : j ≠ n - k := by omega
      simp [coeff_C_mul, coeff_X_pow, hkj]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim
  · simp only [hj, ↓reduceIte]
    apply sum_eq_zero
    intro k _
    have hkj : j ≠ n - k := by omega
    simp [coeff_C_mul, coeff_X_pow, hkj]

/-- A finite power sum listed in decreasing powers is monic of degree `n`
when its first coefficient is `1`. -/
theorem isMonicOfDegree_sum_range_C_mul_X_pow_sub {R : Type*}
    [Semiring R] [Nontrivial R] (a : ℕ → R) (ha : a 0 = 1) (n : ℕ) :
    IsMonicOfDegree (∑ k ∈ range (n + 1), C (a k) * X ^ (n - k)) n := by
  have hd : (∑ k ∈ range (n + 1), C (a k) * X ^ (n - k)).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_C_mul_le _ _).trans (by simp only [natDegree_X_pow]; omega)
  have hc : (∑ k ∈ range (n + 1), C (a k) * X ^ (n - k)).coeff n = 1 := by
    rw [coeff_sum_range_C_mul_X_pow_sub]
    simp [ha]
  exact (isMonicOfDegree_iff _ _).mpr ⟨hd, hc⟩

end Polynomial
