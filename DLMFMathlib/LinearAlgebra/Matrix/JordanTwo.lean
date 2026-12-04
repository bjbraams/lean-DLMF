/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Jordan alternatives for an invertible matrix of order two

The linear-algebra classification used for circuit matrices in Olver,
*Asymptotics and Special Functions*, Chapter 13, §2, pp. 480–482.
Mathlib supplies generalized eigenspace decomposition and TauCeti supplies
nilpotent Jordan-chain bases; the statement below records the explicit
order-two matrix alternatives.
-/

public section
namespace Matrix

/-- An invertible upper triangular matrix of order two is similar, by an invertible upper
triangular matrix, to a diagonal matrix or to a normalized Jordan block. -/
theorem exists_jordan_two_of_upperTriangular {K : Type*} [Field K] {μ t ν : K} (hμ : μ ≠ 0)
    (hν : ν ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) K, ∃ eigenvalue₁ eigenvalue₂ κ : K,
      P.det ≠ 0 ∧ eigenvalue₁ ≠ 0 ∧ eigenvalue₂ ≠ 0 ∧
        (κ = 0 ∨ (eigenvalue₁ = eigenvalue₂ ∧ κ = 1)) ∧
        !![μ, t; 0, ν] * P = P * !![eigenvalue₁, κ; 0, eigenvalue₂] := by
  by_cases hne : μ = ν
  · subst hne
    by_cases ht : t = 0
    · subst ht
      exact ⟨1, μ, μ, 0, by simp, hμ, hμ, Or.inl rfl, by simp⟩
    · refine ⟨!![t, 0; 0, 1], μ, μ, 1, by simpa [det_fin_two_of] using ht, hμ, hμ,
        Or.inr ⟨rfl, rfl⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · have hd : ν - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine ⟨!![1, t / (ν - μ); 0, 1], μ, ν, 0, by simp [det_fin_two_of], hμ, hν,
      Or.inl rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring

/-- From `C B = B J` with `B` invertible one recovers `C = B J B⁻¹`. -/
theorem eq_mul_mul_nonsing_inv_of_mul_eq {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {C B J : Matrix n n K} (hB : B.det ≠ 0) (h : C * B = B * J) : C = B * J * B⁻¹ := by
  rw [← h, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hB)]

/-- An invertible matrix of order two over an algebraically closed field is similar
either to a diagonal matrix with two nonzero eigenvalues, or to one nontrivial normalized Jordan
block. Olver, Chapter 13, §2, pp. 480–482. -/
theorem exists_jordan_two_of_det_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {C : Matrix (Fin 2) (Fin 2) K}
    (hC : C.det ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) K, ∃ eigenvalue₁ eigenvalue₂ κ : K,
      B.det ≠ 0 ∧ eigenvalue₁ ≠ 0 ∧ eigenvalue₂ ≠ 0 ∧
        (κ = 0 ∨ (eigenvalue₁ = eigenvalue₂ ∧ κ = 1)) ∧
        C = B * !![eigenvalue₁, κ; 0, eigenvalue₂] * B⁻¹ := by
  suffices H : ∃ B : Matrix (Fin 2) (Fin 2) K, ∃ μ t ν : K, B.det ≠ 0 ∧ μ ≠ 0 ∧ ν ≠ 0 ∧
      C * B = B * !![μ, t; 0, ν] by
    obtain ⟨B, μ, t, ν, hB, hμ, hν, hCB⟩ := H
    obtain ⟨P, l₁, l₂, κ, hP, h₁, h₂, hκ, hTP⟩ :=
      exists_jordan_two_of_upperTriangular (t := t) hμ hν
    refine ⟨B * P, l₁, l₂, κ, by rw [det_mul]; exact mul_ne_zero hB hP, h₁, h₂, hκ, ?_⟩
    refine eq_mul_mul_nonsing_inv_of_mul_eq (by rw [det_mul]; exact mul_ne_zero hB hP) ?_
    rw [← Matrix.mul_assoc, hCB, Matrix.mul_assoc, hTP, Matrix.mul_assoc]
  rw [det_fin_two] at hC
  by_cases hc : C 1 0 = 0
  · refine ⟨1, C 0 0, C 0 1, C 1 1, by simp, ?_, ?_, ?_⟩
    · intro h; apply hC; rw [h, hc]; ring
    · intro h; apply hC; rw [h, hc]; ring
    · rw [Matrix.mul_one, Matrix.one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc]
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root
      (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-(C 0 0 + C 1 1)) * Polynomial.X +
        Polynomial.C (C 0 0 * C 1 1 - C 0 1 * C 1 0))
      (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    have hroot : μ ^ 2 - (C 0 0 + C 1 1) * μ + (C 0 0 * C 1 1 - C 0 1 * C 1 0) = 0 := by
      have h := hμ
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at h
      linear_combination h
    refine ⟨!![μ - C 1 1, 1; C 1 0, 0], μ, 1, C 0 0 + C 1 1 - μ, ?_, ?_, ?_, ?_⟩
    · simpa [det_fin_two_of] using hc
    · rintro rfl
      apply hC
      linear_combination hroot
    · intro h
      apply hC
      linear_combination hroot + μ * h
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -hroot
      · ring

end Matrix
