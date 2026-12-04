/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The biorthogonal determinant construction

Andrews, Askey and Roy, *Special Functions*, Lemma 6.3.1 and Corollary 6.3.2,
pp. 293–294. Distinct row and column families are permitted, and positivity
and linear independence are unnecessary for the orthogonality identity itself.
-/

public noncomputable section

open MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The moment determinant whose last row consists of the column functions evaluated at `x`.
Andrews–Askey–Roy, *Special Functions*, Lemma 6.3.1 and Corollary 6.3.2.
-/
@[expose] def biorthogonalDeterminant (μ : Measure X) {n : ℕ}
    (φ : Fin n → X → ℂ) (ψ : Fin (n + 1) → X → ℂ) (x : X) : ℂ :=
  Matrix.det (fun i j : Fin (n + 1) =>
    if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else ψ j x)

/-- The defining bordered moment determinant. -/
theorem biorthogonalDeterminant_def (μ : Measure X) {n : ℕ}
    (φ : Fin n → X → ℂ) (ψ : Fin (n + 1) → X → ℂ) (x : X) :
    biorthogonalDeterminant μ φ ψ x =
      Matrix.det (fun i j : Fin (n + 1) =>
        if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else ψ j x) := rfl

/-- Expansion of a bordered moment determinant along its last row: it is a linear
combination of the border entries with coefficients independent of the border. -/
theorem det_bordered_eq_sum (μ : Measure X) {n : ℕ}
    (φ : Fin n → X → ℂ) (ψ : Fin (n + 1) → X → ℂ) (v : Fin (n + 1) → ℂ) :
    Matrix.det (fun i j : Fin (n + 1) =>
        if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else v j) =
      ∑ j : Fin (n + 1), v j * ((-1) ^ (n + j : ℕ) *
        Matrix.det ((Matrix.of fun i j : Fin (n + 1) =>
          if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else 0).submatrix
            (Fin.last n).succAbove j.succAbove)) := by
  refine (Matrix.det_succ_row (Matrix.of fun i j : Fin (n + 1) =>
    if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else v j) (Fin.last n)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (Matrix.of fun i j : Fin (n + 1) =>
        if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else v j).submatrix
          (Fin.last n).succAbove j.succAbove =
      (Matrix.of fun i j : Fin (n + 1) =>
        if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else 0).submatrix
          (Fin.last n).succAbove j.succAbove := by
    ext a b
    simp [Fin.succAbove_last]
  have hlast : (Matrix.of fun i j : Fin (n + 1) =>
      if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else v j) (Fin.last n) j = v j := by
    simp
  rw [← hsub, hlast, Fin.val_last]
  ring

/-- The bordered moment determinant is orthogonal to every row function.
Andrews–Askey–Roy, *Special Functions*, Lemma 6.3.1 and Corollary 6.3.2,
pp. 293–294. Taking the same functions in both
slots is the Gram determinant construction; no positivity assumption is needed. -/
theorem integral_mul_biorthogonalDeterminant_eq_zero (μ : Measure X) {n : ℕ}
    (φ : Fin n → X → ℂ) (ψ : Fin (n + 1) → X → ℂ)
    (hint : ∀ i j, Integrable (fun x : X => φ i x * ψ j x) μ) (k : Fin n) :
    Integrable (fun x : X => φ k x * biorthogonalDeterminant μ φ ψ x) μ ∧
      (∫ x : X, φ k x * biorthogonalDeterminant μ φ ψ x ∂μ) = 0 := by
  set c : Fin (n + 1) → ℂ := fun j => (-1) ^ (n + j : ℕ) *
    Matrix.det ((Matrix.of fun i j : Fin (n + 1) =>
      if h : i.val < n then ∫ t : X, φ ⟨i.val, h⟩ t * ψ j t ∂μ else 0).submatrix
        (Fin.last n).succAbove j.succAbove)
  have hfun : (fun x => φ k x * biorthogonalDeterminant μ φ ψ x) =
      fun x => ∑ j, c j * (φ k x * ψ j x) := by
    funext x
    rw [biorthogonalDeterminant_def, det_bordered_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint' : Integrable (fun x => φ k x * biorthogonalDeterminant μ φ ψ x) μ := by
    rw [hfun]
    exact integrable_finsetSum _ fun j _ => (hint k j).const_mul (c j)
  refine ⟨hint', ?_⟩
  rw [hfun, integral_finsetSum _ fun j _ => (hint k j).const_mul (c j)]
  simp only [integral_const_mul]
  have hdet := det_bordered_eq_sum μ φ ψ (fun j => ∫ t : X, φ k t * ψ j t ∂μ)
  simp only [mul_comm (c _)]
  rw [← hdet]
  refine Matrix.det_zero_of_row_eq (i := k.castSucc) (j := Fin.last n)
    (Fin.castSucc_lt_last k).ne ?_
  funext j
  simp

end MeasureTheory
