/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal polynomials for a symmetric moment functional

A real linear functional on polynomials that is positive on nonzero squares and invariant under
`X ↦ -X` defines a monic orthogonal sequence by a three-term recurrence. The determinant of its
Hankel moment matrix is the product of the squared norms of the monic polynomials.
-/

public section

open Polynomial
open scoped Polynomial

noncomputable section

namespace Polynomial.SymmetricMoments

variable (L : ℝ[X] →ₗ[ℝ] ℝ)

/-- The monic orthogonal polynomials for a positive symmetric moment functional. -/
@[expose]
def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * polynomial (n + 1) -
      C (L (polynomial (n + 1) ^ 2) / L (polynomial n ^ 2)) * polynomial n

theorem polynomial_zero : polynomial L 0 = 1 := rfl

theorem polynomial_one : polynomial L 1 = X := rfl

theorem polynomial_succ_succ (n : ℕ) :
    polynomial L (n + 2) = X * polynomial L (n + 1) -
      C (L (polynomial L (n + 1) ^ 2) / L (polynomial L n ^ 2)) * polynomial L n := rfl

private theorem polynomial_degree_monic (n : ℕ) :
    (polynomial L n).degree = n ∧ (polynomial L n).Monic := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial_zero, monic_one]
  | one => simp [polynomial_one, monic_X]
  | more n h₀ h₁ =>
    let c := L (polynomial L (n + 1) ^ 2) / L (polynomial L n ^ 2)
    have hd : (X * polynomial L (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, h₁.1]
      push_cast
      ring
    have hl : (C c * polynomial L n).degree < ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, h₀.1]
      calc _ ≤ 0 + (n : WithBot ℕ) := add_le_add_left degree_C_le _
        _ < _ := by
          rw [zero_add]
          exact_mod_cast (show n < n + 2 by omega)
    rw [polynomial_succ_succ]
    change (X * polynomial L (n + 1) - C c * polynomial L n).degree = ((n + 2 : ℕ) : WithBot ℕ) ∧ _
    rw [← hd] at hl
    rw [degree_sub_eq_left_of_degree_lt hl, hd]
    refine ⟨rfl, ?_⟩
    rw [Monic, sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt (by rwa [degree_neg])]
    exact (monic_X.mul h₁.2).leadingCoeff

theorem degree_polynomial (n : ℕ) : (polynomial L n).degree = n :=
  (polynomial_degree_monic L n).1

theorem monic_polynomial (n : ℕ) : (polynomial L n).Monic := (polynomial_degree_monic L n).2

theorem comp_neg_X_polynomial (n : ℕ) :
    (polynomial L n).comp (-X) = C ((-1 : ℝ) ^ n) * polynomial L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial_zero]
  | one => simp [polynomial_one]
  | more n h₀ h₁ =>
    rw [polynomial_succ_succ, sub_comp, mul_comp, mul_comp, X_comp, C_comp, h₀, h₁,
      pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    simp only [mul_neg_one, neg_neg, map_neg]
    ring

variable (hL : ∀ p : ℝ[X], L (p.comp (-X)) = L p)

include hL in
private theorem eq_zero_orthogonality_of_odd (n j : ℕ) (h : Odd (n + j)) :
    L (polynomial L n * X ^ j) = 0 := by
  have hP := hL (polynomial L n * X ^ j)
  rw [mul_comp, comp_neg_X_polynomial, pow_comp, X_comp,
    show (-(X : ℝ[X])) ^ j = C ((-1 : ℝ) ^ j) * X ^ j by
      rw [← neg_one_mul (X : ℝ[X]), mul_pow, map_pow]
      simp] at hP
  have hneg : (-1 : ℝ) ^ (n + j) = -1 := h.neg_one_pow
  rw [pow_add] at hneg
  rw [show C ((-1 : ℝ) ^ n) * polynomial L n * (C ((-1 : ℝ) ^ j) * X ^ j) =
      C ((-1 : ℝ) ^ n * (-1 : ℝ) ^ j) * (polynomial L n * X ^ j) by
    rw [map_mul]; ring, hneg, C_neg, map_one, neg_one_mul, map_neg] at hP
  linarith

private theorem apply_mul_eq_zero_of_degree_lt_of_monomial
    {n : ℕ} {p q : ℝ[X]} (hq : q.degree < n) (h : ∀ j < n, L (p * X ^ j) = 0) :
    L (p * q) = 0 := by
  by_cases hz : q = 0
  · simp [hz]
  have hqn : q.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hq
  rw [q.as_sum_range_C_mul_X_pow' hqn, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [show p * (C (q.coeff j) * X ^ j) = C (q.coeff j) * (p * X ^ j) by ring,
    ← smul_eq_C_mul, map_smul, h j (Finset.mem_range.mp hj), smul_zero]

private theorem apply_polynomial_mul_monomial_self_of_monomial
    (n : ℕ) (h : ∀ j < n, L (polynomial L n * X ^ j) = 0) :
    L (polynomial L n * X ^ n) = L (polynomial L n ^ 2) := by
  have hd : (X ^ n - polynomial L n).degree < (n : WithBot ℕ) := by
    calc (X ^ n - polynomial L n).degree < (X ^ n : ℝ[X]).degree :=
          degree_sub_lt_left (p := X ^ n) (q := polynomial L n)
            (by rw [degree_X_pow, degree_polynomial]) (pow_ne_zero _ X_ne_zero)
            (by rw [(monic_X_pow n).leadingCoeff, (monic_polynomial L n).leadingCoeff])
      _ = _ := degree_X_pow n
  have he := apply_mul_eq_zero_of_degree_lt_of_monomial L hd h
  rw [mul_sub, ← pow_two, map_sub, sub_eq_zero] at he
  exact he

variable (hPositive : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p ^ 2))

include hPositive in
theorem apply_sq_polynomial_pos (n : ℕ) : 0 < L (polynomial L n ^ 2) :=
  hPositive _ (monic_polynomial L n).ne_zero

include hL hPositive in
theorem apply_polynomial_mul_monomial_eq_zero (n : ℕ) :
    ∀ j < n, L (polynomial L n * X ^ j) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    intro j hj
    rw [show j = 0 by omega]
    exact eq_zero_orthogonality_of_odd L hL 1 0 odd_one
  | more n h₀ h₁ =>
    intro j hj
    have hsplit : j < n ∨ j = n ∨ j = n + 1 := by omega
    obtain hlt | heq | heq := hsplit
    · rw [polynomial_succ_succ, sub_mul, map_sub,
        show X * polynomial L (n + 1) * X ^ j = polynomial L (n + 1) * X ^ (j + 1) by
          rw [pow_succ]; ring, mul_assoc (C _), ← smul_eq_C_mul, map_smul,
        h₁ (j + 1) (by omega), h₀ j hlt]
      simp
    · subst j
      rw [polynomial_succ_succ, sub_mul, map_sub,
        show X * polynomial L (n + 1) * X ^ n = polynomial L (n + 1) * X ^ (n + 1) by
          rw [pow_succ]; ring, mul_assoc (C _), ← smul_eq_C_mul, map_smul,
        apply_polynomial_mul_monomial_self_of_monomial L _ h₁,
        apply_polynomial_mul_monomial_self_of_monomial L _ h₀, smul_eq_mul,
        div_mul_cancel₀ _ (apply_sq_polynomial_pos L hPositive n).ne']
      ring
    · subst j
      exact eq_zero_orthogonality_of_odd L hL (n + 2) (n + 1) ⟨n + 1, by omega⟩

include hL hPositive in
theorem apply_polynomial_mul_eq_zero_of_degree_lt {n : ℕ} {p : ℝ[X]} (hp : p.degree < n) :
    L (polynomial L n * p) = 0 :=
  apply_mul_eq_zero_of_degree_lt_of_monomial L hp
    (apply_polynomial_mul_monomial_eq_zero L hL hPositive n)

include hL hPositive in
theorem apply_polynomial_mul_polynomial_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    L (polynomial L m * polynomial L n) = 0 := by
  rcases ne_iff_lt_or_gt.mp hmn with h | h
  · rw [mul_comm]
    exact apply_polynomial_mul_eq_zero_of_degree_lt L hL hPositive (by
      rw [degree_polynomial]; exact_mod_cast h)
  · exact apply_polynomial_mul_eq_zero_of_degree_lt L hL hPositive (by
      rw [degree_polynomial]; exact_mod_cast h)

/-- The Hankel matrix of the moments of a functional. -/
@[expose]
def hankel (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => L (X ^ (i.val + j.val))

private theorem polynomial_eq_sum_coeff {n : ℕ} (j : Fin n) :
    polynomial L j = ∑ i : Fin n, C ((polynomial L j).coeff i) * X ^ (i : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C ((polynomial L j).coeff i) * X ^ i) n]
  exact (polynomial L j).as_sum_range_C_mul_X_pow' (by
    rw [natDegree_eq_of_degree_eq_some (degree_polynomial L j)]
    exact j.isLt)

include hL hPositive in
/-- The Hankel determinant is the product of the squared norms of the monic orthogonal
polynomials. -/
theorem det_hankel_eq_prod_apply_sq (n : ℕ) :
    (hankel L n).det = ∏ j : Fin n, L (polynomial L j ^ 2) := by
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => (polynomial L j).coeff i
  have hU₀ : U.IsUpperTriangular := by
    intro i j hij
    exact coeff_eq_zero_of_degree_lt (by
      rw [degree_polynomial]; exact_mod_cast hij)
  have hU₁ (i : Fin n) : U i i = 1 := by
    change (polynomial L i).coeff i = 1
    have h := (monic_polynomial L i).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_polynomial L i)] at h
  have hU : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU₀]; simp [hU₁]
  have hprod : U.transpose * (hankel L n * U) =
      Matrix.diagonal (fun j : Fin n => L (polynomial L j ^ 2)) := by
    ext i j
    have he (k l : Fin n) :
        L ((C (U k i) * X ^ (k : ℕ)) * (C (U l j) * X ^ (l : ℕ))) =
          U k i * (hankel L n k l * U l j) := by
      rw [show (C (U k i) * X ^ (k : ℕ)) * (C (U l j) * X ^ (l : ℕ)) =
        C (U k i) * (C (U l j) * X ^ ((k : ℕ) + (l : ℕ))) by rw [pow_add]; ring,
        ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      unfold hankel
      ring
    have heq : (U.transpose * (hankel L n * U)) i j = L (polynomial L i * polynomial L j) := by
      rw [polynomial_eq_sum_coeff L i, polynomial_eq_sum_coeff L j, Finset.sum_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, Finset.mul_sum]
      simp_rw [← he]
      rfl
    rw [heq]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, pow_two]
    · rw [Matrix.diagonal_apply_ne _ hij, apply_polynomial_mul_polynomial_eq_zero L hL hPositive
        (fun h => hij (Fin.ext h))]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU, mul_one, one_mul,
    Matrix.det_diagonal] at hdet
  exact hdet

include hL hPositive in
theorem det_hankel_pos (n : ℕ) : 0 < (hankel L n).det := by
  rw [det_hankel_eq_prod_apply_sq L hL hPositive]
  exact Finset.prod_pos fun i _ => apply_sq_polynomial_pos L hPositive i

include hL hPositive in
theorem det_hankel_succ_eq_apply_sq_mul (n : ℕ) :
    (hankel L (n + 1)).det = L (polynomial L n ^ 2) * (hankel L n).det := by
  simp only [det_hankel_eq_prod_apply_sq L hL hPositive]
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

include hL hPositive in
theorem div_apply_sq_eq_det_hankel (n : ℕ) :
    L (polynomial L (n + 1) ^ 2) / L (polynomial L n ^ 2) =
      (hankel L (n + 2)).det * (hankel L n).det / (hankel L (n + 1)).det ^ 2 := by
  have h₁ := (det_hankel_pos L hL hPositive (n + 1)).ne'
  rw [det_hankel_succ_eq_apply_sq_mul L hL hPositive (n + 1)]
  generalize he : (hankel L (n + 1)).det = d at h₁ ⊢
  field_simp [h₁, (apply_sq_polynomial_pos L hPositive n).ne']
  have hd := det_hankel_succ_eq_apply_sq_mul L hL hPositive n
  rw [he] at hd
  rw [hd]
  ring

end Polynomial.SymmetricMoments
