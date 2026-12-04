/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.QuadratureAndKernels
public import DLMF.OrthogonalPolynomials.ContinuedFractions
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# The continuants of the orthogonal-polynomial Jacobi fraction

Andrews, Askey and Roy, *Special Functions*, Theorems 5.5.2–5.5.4, pp. 256–258. The existing
`polynomialFraction` supplies the actual
Mathlib continuants. Its first partial numerator is the total mass and all later
partial numerators are the negatives of the monic recurrence coefficients.
-/

public section

open Polynomial MeasureTheory

namespace DLMF.OrthogonalPolynomials

/-- Numerator and denominator continuants are respectively the canonical second-kind
polynomial and the monic orthogonal polynomial. Andrews–Askey–Roy,
*Special Functions*, Theorems 5.5.2–5.5.4, pp. 256–258. Index zero is included, with numerator zero
and denominator one. -/
theorem polynomialFraction_jacobi_continuants {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic)
    {α β : ℕ → ℝ} (hfirst : p 1 = X - C (α 0))
    (hrec : ∀ n, p (n + 2) = (X - C (α (n + 1))) * p (n + 1) -
      C (β (n + 1)) * p n) (n : ℕ) (z : ℂ) :
    let F := polynomialFraction
      (fun j => if j = 0 then (μ.real Set.univ : ℂ) else -(β j : ℂ))
      (fun j => z - α j)
    F.nums n = (secondKindPolynomial μ (p n)).eval₂ (algebraMap ℝ ℂ) z ∧
      F.dens n = (p n).eval₂ (algebraMap ℝ ℂ) z := by
  intro F
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmonic 0) (h.1 0)
  induction n using Nat.twoStepInduction with
  | zero =>
    have h1 : secondKindPolynomial μ 1 = 0 := by simpa using secondKindPolynomial_C μ 1
    simp [F, hp0, h1, GenContFract.zeroth_num_eq_h, polynomialFraction]
  | one =>
    refine ⟨?_, ?_⟩
    · rw [GenContFract.first_num_eq (gp := ⟨(μ.real Set.univ : ℂ), z - α 0⟩) rfl, hfirst,
        secondKindPolynomial_X_sub_C]
      simp [F, polynomialFraction]
    · rw [polynomialFraction_dens_one, hfirst]
      simp
  | more n ih0 ih1 =>
    refine ⟨?_, ?_⟩
    · rw [GenContFract.nums_recurrence (gp := ⟨-(β (n + 1) : ℂ), z - α (n + 1)⟩) rfl ih0.1 ih1.1,
        secondKindPolynomial_recurrence h hmonic hrec n]
      simp
      ring
    · rw [polynomialFraction_dens_step, ih0.2, ih1.2, hrec n]
      simp
      ring

end DLMF.OrthogonalPolynomials
