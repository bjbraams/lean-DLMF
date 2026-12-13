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
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Polynomial functions on Euclidean space

Evaluation of a real multivariate polynomial on `EuclideanSpace ℝ (Fin n)` is smooth; its
derivative is given by the partial derivatives `MvPolynomial.pderiv`, and its Laplacian is the
evaluation of TauCeti's polynomial Laplacian `MvPolynomial.laplacian`. The coordinate
derivative `MvPolynomial.fderiv_eval_euclidean_single` and the Laplacian identity
`MvPolynomial.laplacian_eval_euclidean` are TauCeti's.

## Main results

* `MvPolynomial.contDiff_eval_euclidean`, `MvPolynomial.hasFDerivAt_eval_euclidean`:
  smoothness and the derivative.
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

/-- Harmonic polynomials give harmonic functions on Euclidean space. -/
theorem harmonicOnNhd_eval_euclidean {P : MvPolynomial (Fin n) ℝ} (hP : laplacian P = 0)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin n) => eval (fun i => z i) P) s :=
  fun x _ => (harmonicOnNhd_eval_euclidean_iff P).2 hP x (Set.mem_univ x)

end MvPolynomial
