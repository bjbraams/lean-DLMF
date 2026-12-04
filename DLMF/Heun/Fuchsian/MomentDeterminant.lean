/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde integrals and determinants of moments

The finite determinant expansion and Fubini's theorem turn the weighted Vandermonde
integral over the Stieltjes box into a determinant of one-dimensional moments.
-/

public noncomputable section

open MeasureTheory

namespace DLMF.Heun

/-- Integrating a Vandermonde determinant against a product gives the determinant of moments. -/
theorem integral_prod_det_vandermonde {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : ℝ → ℂ)
    (hf : ∀ i (k : Fin n), Integrable (fun x : ℝ => f x * (x : ℂ) ^ k.val) (μ i)) :
    (∫ z : Fin n → ℝ, (∏ i, f (z i)) * (Matrix.vandermonde (fun i => (z i : ℂ))).det
      ∂Measure.pi μ) =
    (Matrix.of fun i (k : Fin n) => ∫ x, f x * (x : ℂ) ^ k.val ∂μ i).det := by
  let c (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hdet (A : Matrix (Fin n) (Fin n) ℂ) :
      A.det = ∑ σ : Equiv.Perm (Fin n), c σ * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    rfl
  have he (z : Fin n → ℝ) :
      (∏ i, f (z i)) * (Matrix.vandermonde (fun i => (z i : ℂ))).det =
        ∑ σ : Equiv.Perm (Fin n), c σ * ∏ i, (f (z i) * (z i : ℂ) ^ (σ i).val) := by
    rw [hdet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.vandermonde_apply, Finset.prod_mul_distrib]
    ring
  have hi (σ : Equiv.Perm (Fin n)) :
      Integrable (fun z : Fin n → ℝ => ∏ i, f (z i) * (z i : ℂ) ^ (σ i).val) (Measure.pi μ) :=
    Integrable.fintype_prod (f := fun i x => f x * (x : ℂ) ^ (σ i).val) fun i => hf i (σ i)
  simp_rw [he]
  rw [integral_finsetSum _ (fun σ _ => (hi σ).const_mul _), hdet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul]
  exact congrArg (c σ * ·) (integral_fintype_prod_eq_prod (μ := μ)
    (fun i (x : ℝ) => f x * (x : ℂ) ^ (σ i).val))

end DLMF.Heun
