/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Classical

/-!
# The Jacobi multiplication matrix

Multiplication by the argument is tridiagonal in the Jacobi basis. The degree-zero
coefficients have their removable factors cancelled before totalization, so the
Legendre and the `alpha+beta=-1` cases are retained. Source: Kristensson,
*Second Order Differential Equations*, Chapter 5, (5.29), p. 104. The
multiplication formula follows from the cleared Jacobi recurrence, and its weighted
matrix follows from Jacobi orthogonality and integrability of polynomial products.
-/

public noncomputable section

open Complex MeasureTheory
open scoped Real

namespace DLMF.OrthogonalPolynomials.JacobiMultiplication

/-- The upper coefficient, with its removable degree-zero factor cancelled.
Kristensson, Chapter 5, (5.29), p. 104. -/
@[expose]
def upper (α β : ℂ) : ℕ → ℂ
  | 0 => 2 / (α + β + 2)
  | n + 1 => 2 * (n + 2) * (n + α + β + 2) /
      ((2 * n + α + β + 3) * (2 * n + α + β + 4))

/-- The regular degree-zero upper coefficient. -/
@[simp] theorem upper_zero (α β : ℂ) : upper α β 0 = 2 / (α + β + 2) := rfl

/-- The upper coefficient at positive degree. -/
theorem upper_succ (α β : ℂ) (n : ℕ) : upper α β (n + 1) =
    2 * (n + 2) * (n + α + β + 2) /
      ((2 * n + α + β + 3) * (2 * n + α + β + 4)) := rfl

/-- The diagonal coefficient, with the removable degree-zero factor cancelled.
Kristensson, Chapter 5, (5.29), p. 104. -/
@[expose]
def diagonal (α β : ℂ) : ℕ → ℂ
  | 0 => (β - α) / (α + β + 2)
  | n + 1 => (β ^ 2 - α ^ 2) / ((2 * n + α + β + 2) * (2 * n + α + β + 4))

/-- The regular degree-zero diagonal coefficient. -/
@[simp] theorem diagonal_zero (α β : ℂ) :
    diagonal α β 0 = (β - α) / (α + β + 2) := rfl

/-- The diagonal coefficient at positive degree. -/
theorem diagonal_succ (α β : ℂ) (n : ℕ) : diagonal α β (n + 1) =
    (β ^ 2 - α ^ 2) / ((2 * n + α + β + 2) * (2 * n + α + β + 4)) := rfl

/-- The lower coefficient vanishes at degree zero, where there is no negative-degree
polynomial. Kristensson, Chapter 5, (5.29), p. 104. -/
@[expose]
def lower (α β : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => 2 * (n + α + 1) * (n + β + 1) /
      ((2 * n + α + β + 2) * (2 * n + α + β + 3))

/-- There is no lower coefficient at degree zero. -/
@[simp] theorem lower_zero (α β : ℂ) : lower α β 0 = 0 := rfl

/-- The lower coefficient at positive degree. -/
theorem lower_succ (α β : ℂ) (n : ℕ) : lower α β (n + 1) =
    2 * (n + α + 1) * (n + β + 1) /
      ((2 * n + α + β + 2) * (2 * n + α + β + 3)) := rfl

end DLMF.OrthogonalPolynomials.JacobiMultiplication

namespace DLMF.OrthogonalPolynomials

/-- The first-degree continued Jacobi polynomial, at every complex parameter pair.
Kristensson, Chapter 5, §5.8.1, pp. 93–95. -/
theorem jacobiExtended_degree_one (α β z : ℂ) :
    jacobiExtended α β 1 z = (α - β + (α + β + 2) * z) / 2 := by
  norm_num [jacobiExtended, DLMF.Hypergeometric.pochhammer, Finset.sum_range_succ]
  ring

/-- Multiplication by the argument in the continued Jacobi basis. At degree zero
only the genuine denominator `alpha+beta+2` is excluded. At positive degree the
three displayed recurrence denominators are excluded; cleared identities remain
available at their zeros. Kristensson, Chapter 5, (5.29), p. 104. -/
theorem mul_jacobiExtended (α β : ℂ) (n : ℕ) (z : ℂ)
    (hden : if n = 0 then α + β + 2 ≠ 0 else
      (2 * n + α + β) * (2 * n + α + β + 1) * (2 * n + α + β + 2) ≠ 0) :
    z * jacobiExtended α β n z =
      JacobiMultiplication.upper α β n * jacobiExtended α β (n + 1) z +
      JacobiMultiplication.diagonal α β n * jacobiExtended α β n z +
      JacobiMultiplication.lower α β n * jacobiExtended α β (n - 1) z := by
  cases n with
  | zero =>
    simp only [ite_true] at hden
    simp only [JacobiMultiplication.upper_zero, JacobiMultiplication.diagonal_zero,
      JacobiMultiplication.lower_zero, jacobiExtended_zero, jacobiExtended_degree_one,
      zero_add, zero_mul, add_zero, mul_one]
    field_simp
    ring
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false] at hden
    have hrec := jacobiExtended_recurrence α β n z
    have ha : 2 * (n : ℂ) + α + β + 2 ≠ 0 := by
      intro he
      apply hden
      push_cast
      rw [show 2 * ((n : ℂ) + 1) + α + β = 2 * n + α + β + 2 by ring, he]
      ring
    have hb : 2 * (n : ℂ) + α + β + 3 ≠ 0 := by
      intro he
      apply hden
      push_cast
      rw [show 2 * ((n : ℂ) + 1) + α + β + 1 = 2 * n + α + β + 3 by ring, he]
      ring
    have hc : 2 * (n : ℂ) + α + β + 4 ≠ 0 := by
      intro he
      apply hden
      push_cast
      rw [show 2 * ((n : ℂ) + 1) + α + β + 2 = 2 * n + α + β + 4 by ring, he]
      ring
    simp only [JacobiMultiplication.upper_succ, JacobiMultiplication.diagonal_succ,
      JacobiMultiplication.lower_succ, Nat.add_sub_cancel]
    field_simp
    linear_combination -hrec

/-- The weighted multiplication matrix is tridiagonal, including all degree-zero
removable cases. The last integral is the squared norm `N_k`, whose Gamma value
is `jacobi_norm_all`. Kristensson, Chapter 5, (5.29), p. 104. -/
theorem integral_mul_jacobiExtended_mul_jacobiExtended {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n k : ℕ) :
    (∫ x : ℝ in (-1 : ℝ)..1, (x : ℂ) * jacobiExtended α β n x * jacobiExtended α β k x *
      (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)) =
      (if k = n + 1 then JacobiMultiplication.upper α β n else
        if k = n then JacobiMultiplication.diagonal α β n else
          if k + 1 = n then JacobiMultiplication.lower α β n else 0) *
      ∫ x : ℝ in (-1 : ℝ)..1, jacobiExtended α β k x ^ 2 *
        (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ) := by
  have hαc : -1 < (α : ℂ).re := by simpa only [ofReal_re] using hα
  let Q (j : ℕ) (x : ℝ) : ℂ := jacobiExtended α β j x * jacobiExtended α β k x *
    (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)
  let N : ℂ := ∫ x : ℝ in (-1 : ℝ)..1, jacobiExtended α β k x ^ 2 *
    (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)
  have hi (j : ℕ) : IntervalIntegrable (Q j) volume (-1) 1 := by
    simpa only [Q, jacobiExtended_eq_jacobiPolynomialP hαc] using
      intervalIntegrable_jacobi_product hα hβ j k
  have hv (j : ℕ) : (∫ x : ℝ in (-1 : ℝ)..1, Q j x) = if j = k then N else 0 := by
    by_cases hj : j = k
    · subst j
      simp only [ite_true, Q, N, pow_two]
    · simp only [hj, ite_false, Q, jacobiExtended_eq_jacobiPolynomialP hαc]
      exact jacobiPolynomialP_orthogonal hα hβ hj
  have hden : if n = 0 then (α : ℂ) + β + 2 ≠ 0 else
      (2 * n + (α : ℂ) + β) * (2 * n + (α : ℂ) + β + 1) *
        (2 * n + (α : ℂ) + β + 2) ≠ 0 := by
    split_ifs with hn
    · intro he
      have hre := congrArg Complex.re he
      norm_num at hre
      linarith
    · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      all_goals
        intro he
        have hre := congrArg Complex.re he
        norm_num at hre
        linarith
  have he : (fun x : ℝ => (x : ℂ) * jacobiExtended α β n x * jacobiExtended α β k x *
        (1 - (x : ℂ)) ^ (α : ℂ) * (1 + (x : ℂ)) ^ (β : ℂ)) =
      fun x => JacobiMultiplication.upper α β n * Q (n + 1) x +
        JacobiMultiplication.diagonal α β n * Q n x +
        JacobiMultiplication.lower α β n * Q (n - 1) x := by
    funext x
    rw [mul_jacobiExtended (α : ℂ) β n x hden]
    dsimp only [Q]
    ring
  rw [he, intervalIntegral.integral_add
    (((hi (n + 1)).const_mul _).add ((hi n).const_mul _)) ((hi (n - 1)).const_mul _),
    intervalIntegral.integral_add ((hi (n + 1)).const_mul _) ((hi n).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, hv]
  by_cases h₁ : k = n + 1
  · simp [N, h₁, show n - 1 ≠ n + 1 by omega]
  · by_cases h₂ : k = n
    · by_cases hn : n = 0
      · have hk : k = 0 := h₂.trans hn
        simp [N, hn, hk]
      · simp [N, h₂, show n - 1 ≠ n by omega]
    · by_cases h₃ : k + 1 = n
      · simp [N, h₁, h₂, h₃, show n + 1 ≠ k by omega, show n ≠ k by omega,
          show n - 1 = k by omega]
      · simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, show n - 1 ≠ k by omega]

end DLMF.OrthogonalPolynomials
