/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import DLMF.OrthogonalPolynomials.Basic.Classical

/-!
# The Legendre polynomials as real polynomials

## Main definitions

* `legendrePolynomial`: a real polynomial representing the Legendre polynomial `P_n`.

## Main results

* `legendrePolynomialP_eq_eval`: `P_n(z)` is the evaluation of the complexification of
  `legendrePolynomial n`.
-/

public section

open Complex

namespace DLMF.Legendre

open DLMF.OrthogonalPolynomials

/-- A real polynomial representing the Legendre polynomial `P_n`. -/
@[expose]
noncomputable def legendrePolynomial (n : ℕ) : Polynomial ℝ :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
    (Polynomial.C (1/2) * (1 - Polynomial.X))

/-- The defining equation of `legendrePolynomial`. -/
theorem legendrePolynomial_def (n : ℕ) :
    legendrePolynomial n =
      ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
        (Polynomial.C (1/2) * (1 - Polynomial.X)) := rfl

/-- `P_n(z)` is the evaluation of the complexified real polynomial `legendrePolynomial n`. -/
theorem legendrePolynomialP_eq_eval (n : ℕ) (z : ℂ) :
    legendrePolynomialP n z = ((legendrePolynomial n).map ofRealHom).eval z := by
  have h := aeval_shiftedLegendre_eq_legendrePolynomialP n ((1-z)/2)
  rw [show 1 - 2*((1-z)/2) = z by ring] at h
  rw [← h, legendrePolynomial, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map]
  simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [show ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  congr 1; ring

end DLMF.Legendre
