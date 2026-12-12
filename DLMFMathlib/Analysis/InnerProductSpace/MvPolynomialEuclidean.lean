/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Polynomial functions on Euclidean space

Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ (Fin n)` is smooth; its
derivative is given by the partial derivatives `MvPolynomial.pderiv`, and its Laplacian is the
evaluation of TauCeti's polynomial Laplacian `MvPolynomial.laplacian`.

## Main results

* `MvPolynomial.contDiff_eval_euclidean`, `MvPolynomial.hasFDerivAt_eval_euclidean`,
  `MvPolynomial.fderiv_eval_euclidean_single`: smoothness and derivatives.
* `MvPolynomial.laplacian_eval_euclidean`: `Δ (eval · P) = eval · (laplacian P)`.
* `MvPolynomial.harmonicOnNhd_eval_euclidean`: polynomials annihilated by `laplacian` are
  harmonic functions.
-/

public section

open Laplacian InnerProductSpace

namespace MvPolynomial

variable {n : ℕ}

/-- Polynomial evaluation on Euclidean space is smooth. -/
theorem contDiff_eval_euclidean (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

/-- The derivative of a polynomial on Euclidean space, in terms of `pderiv`. -/
theorem hasFDerivAt_eval_euclidean (P : MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ
    (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P)
      (∑ j, eval (fun i => y i) (pderiv j P) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext z; simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h := hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    convert h using 1
    · funext z; simp
    · ext v
      simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- Directional derivatives along coordinate vectors are evaluations of `pderiv`. -/
theorem fderiv_eval_euclidean_single (P : MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ
    (Fin n))
    (i : Fin n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) y
      (EuclideanSpace.single i 1) = eval (fun i => y i) (pderiv i P) := by
  classical
  rw [(hasFDerivAt_eval_euclidean P y).fderiv]
  simp

/-- The Laplacian of a polynomial function is the evaluation of `laplacian`. -/
theorem laplacian_eval_euclidean (P : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ
    (Fin n)) :
    Δ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) x =
      eval (fun i => x i) (laplacian P) := by
  have hd : DifferentiableAt ℝ
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P)) x := by
    have : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) = fun y =>
        ∑ j, eval (fun i => y i) (pderiv j P) •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      funext fun y => (hasFDerivAt_eval_euclidean P y).fderiv
    rw [this]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (((contDiff_eval_euclidean (pderiv j P)).differentiable (by simp))
        x).smul_const _
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hd]
  simp only [EuclideanSpace.basisFun_apply]
  have : ∀ j, (fun y => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) y
      (EuclideanSpace.single j 1)) = fun z => eval (fun i => z i) (pderiv j P) :=
    fun j => funext fun y => fderiv_eval_euclidean_single P y j
  simp only [fderiv_eval_euclidean_single, laplacian_apply, map_sum]

/-- Harmonic polynomials give harmonic functions on Euclidean space. -/
theorem harmonicOnNhd_eval_euclidean {P : MvPolynomial (Fin n) ℝ} (hP :
    laplacian P = 0)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) s := by
  intro x _
  refine ⟨((contDiff_eval_euclidean P).of_le (by simp)).contDiffAt,
      Filter.Eventually.of_forall
    fun y => ?_⟩
  rw [laplacian_eval_euclidean, hP, map_zero]
  rfl

end MvPolynomial
