/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Hypergeometric.Basic.GaussCoefficients
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.Derivatives
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Contiguous relations and symmetries of classical polynomials

Contiguous relations (DLMF §18.9) and symmetry properties (DLMF §18.6) of the classical
orthogonal polynomials, and `T_n` as a `₂F₁` and as a Jacobi polynomial. Identities are first
obtained on the disk `‖(1-x)/2‖ < 1` and then continued to all `x`, since the polynomials are
entire. The differential equations and three-term recurrences live in
`DLMF.OrthogonalPolynomials.Differential.JacobiEquation`.

## Main results

* `jacobi_raise_degree_beta`: DLMF 18.9.6.

* `ultrasphericalPolynomial_raise_parameter`, `ultrasphericalPolynomial_raise_parameter_sq`: DLMF
  18.9.7 and 18.9.8.
* `jacobi_reflection`, `ultrasphericalPolynomial_reflection`,
  `ultrasphericalPolynomial_even_at_zero`, `jacobi_symmetric_even_at_zero`: symmetry and values at
  `0` (DLMF Table 18.6.1).
* `chebyshevT_hypergeometric`, `chebyshevT_eq_jacobi`: `T_n` as a `₂F₁` and as a Jacobi
  polynomial (DLMF 18.7.3).

## Implementation notes

Jacobi and Gegenbauer statements retain regularity hypotheses because the project's
hypergeometric definitions do not implement continuation in singular parameters.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- Contiguous relation for `(1 + x) P_n^{(α, β + 1)}`, for `Re α > -1` (DLMF 18.9.6): `(n + α / 2 +
β / 2 + 1) * (1 + x) * jacobiPolynomialP α (β + 1) n x = (n + 1) * jacobiPolynomialP α β (n + 1)
x + (n + β + 1) * jacobiPolynomialP α β n x`. -/
@[dlmf 18.9.E6]
theorem jacobi_raise_degree_beta {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (n + α / 2 + β / 2 + 1) * (1 + x) * jacobiPolynomialP α (β + 1) n x =
      (n + 1) * jacobiPolynomialP α β (n + 1) x + (n + β + 1) * jacobiPolynomialP α β n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (n + α / 2 + β / 2 + 1) * (1 + x) * jacobiPolynomialP α (β + 1) n x) =
      fun x => (n + 1) * jacobiPolynomialP α β (n + 1) x + (n + β + 1) *
          jacobiPolynomialP α β n x := by
    refine eq_of_eqOn_half_shift_disk (by intro x _; fun_prop) (by intro x _; fun_prop) ?_
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_a_pred_b_pred (a := -(n : ℂ))
      (b := (n : ℂ) + α + (β + 1) + 1) (c := α + 1) hc hx
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hQ : jacobiPolynomialP α (β + 1) n x * ((n + 1) * n.factorial) =
        pochhammer (α + 1) n * (n + 1) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + α + (β + 1) + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      field_simp
    have hP1 : jacobiPolynomialP α β (n + 1) x * ((n + 1) * n.factorial) =
        pochhammer (α + 1) n * (α + 1 + n) *
          ₂F₁ (-(n : ℂ) - 1) ((n : ℂ) + α + (β + 1) + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ, Nat.factorial_succ]
      push_cast
      rw [show -((n : ℂ) + 1) = -(n : ℂ) - 1 by ring,
        show (n : ℂ) + 1 + α + β + 1 = (n : ℂ) + α + (β + 1) + 1 by ring]
      field_simp
    have hP0 : jacobiPolynomialP α β n x * ((n + 1) * n.factorial) =
        pochhammer (α + 1) n * (n + 1) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + α + (β + 1) + 1 - 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [show (n : ℂ) + α + (β + 1) + 1 - 1 = (n : ℂ) + α + β + 1 by ring]
      field_simp
    have hM : ((n : ℂ) + 1) * n.factorial ≠ 0 := mul_ne_zero hn1 hf
    apply mul_right_cancel₀ hM
    linear_combination ((n + α / 2 + β / 2 + 1) * (1 + x)) * hQ - (n + 1) * hP1 -
      (n + β + 1) * hP0 + (pochhammer (α + 1) n * (n + 1)) * hrel
  exact congrFun key x

/-- Contiguous relation between ultraspherical polynomials of parameters `λ` and `λ + 1`, for `-1 /
2 < lam.re` (DLMF 18.9.7): `(n + lam + 2) * ultrasphericalPolynomial lam (n + 2) x = lam *
(ultrasphericalPolynomial (lam + 1) (n + 2) x - ultrasphericalPolynomial (lam + 1) n x)`. -/
@[dlmf 18.9.E7]
theorem ultrasphericalPolynomial_raise_parameter {lam : ℂ} (hlam : -1 / 2 < lam.re)
    (n : ℕ) (x : ℂ) :
    (n + lam + 2) * ultrasphericalPolynomial lam (n + 2) x =
      lam * (ultrasphericalPolynomial (lam + 1) (n + 2) x -
          ultrasphericalPolynomial (lam + 1) n x) := by
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (n + lam + 2) * ultrasphericalPolynomial lam (n + 2) x) =
      fun x => lam * (ultrasphericalPolynomial (lam + 1) (n + 2) x -
          ultrasphericalPolynomial (lam + 1) n x) := by
    refine DLMF.Hypergeometric.eq_of_analyticOnNhd_univ_of_eqOn (by intro x _; fun_prop)
      (by intro x _; fun_prop)
      (isOpen_half_shift_disk.inter isOpen_ne :
        IsOpen ({x : ℂ | ‖(1 - x) / 2‖ < 1} ∩ {x : ℂ | x ≠ 1}))
      ⟨0, by rw [Set.mem_ofPred_eq, sub_zero, norm_div, norm_one]; norm_num, by simp⟩ ?_
    rintro x ⟨hx, hx1⟩
    have hy : (1 - x) / 2 ≠ 0 := by
      intro h
      apply hx1
      linear_combination -2 * h
    have hrel := DLMF.Hypergeometric.contiguous_ultrasphericalPolynomial_raise (a := -((n : ℂ) + 2))
      (c := lam + 1 / 2) hc hx
    have hD : 2 * ((1 - x) / 2) * (-((n : ℂ) + 2) - 2 * (lam + 1 / 2) + 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero hy) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hD
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hpoch : pochhammer (2 * lam) (n + 2) = 2 * lam * (2 * lam + 1) *
        pochhammer (2 * (lam + 1)) n := by
      rw [show n + 2 = n + 1 + 1 from rfl, pochhammer_succ_left, pochhammer_succ_left,
        show 2 * lam + 1 + 1 = 2 * (lam + 1) by ring]
      ring
    have hpoch' : pochhammer (2 * (lam + 1)) (n + 2) =
        pochhammer (2 * (lam + 1)) n * (2 * (lam + 1) + n) * (2 * (lam + 1) + (n + 1)) := by
      rw [show n + 2 = n + 1 + 1 from rfl, pochhammer_succ, pochhammer_succ]
      push_cast
      ring
    have hf2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hP0 : ultrasphericalPolynomial lam (n + 2) x * ((n + 2) * (n + 1) * n.factorial) =
        2 * lam * (2 * lam + 1) * pochhammer (2 * (lam + 1)) n *
          ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2 + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      rw [hpoch, hf2]
      push_cast
      field_simp
    have hP1 : ultrasphericalPolynomial (lam + 1) (n + 2) x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (2 * (lam + 1)) n * (2 * (lam + 1) + n) * (2 * (lam + 1) + (n + 1)) *
          ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2 + 2 * (lam + 1)) (lam + 1 + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      rw [hpoch', hf2]
      push_cast
      field_simp
    have hP2 : ultrasphericalPolynomial (lam + 1) n x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (2 * (lam + 1)) n * ((n + 2) * (n + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + 2 * (lam + 1)) (lam + 1 + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      field_simp
    have hM : ((n : ℂ) + 2) * (n + 1) * n.factorial ≠ 0 :=
      mul_ne_zero (mul_ne_zero hn2 hn1) hf
    apply mul_right_cancel₀ hM
    set q := pochhammer (2 * (lam + 1)) n with hq
    ring_nf at hrel' hP0 hP1 hP2 ⊢
    linear_combination (n + lam + 2) * hP0 - lam * hP1 + lam * hP2 + q * hrel'
  exact congrFun key x

/-- Contiguous relation for `(1 - x²) C_n^{(λ + 1)}`, for `Re λ > -1/2` (DLMF 18.9.8): `4 * lam * (n
+ lam + 1) * (1 - x ^ 2) * ultrasphericalPolynomial (lam + 1) n x = -(n + 1) * (n + 2) *
ultrasphericalPolynomial lam (n + 2) x + (n + 2 * lam) * (n + 2 * lam + 1) *
ultrasphericalPolynomial lam n x`. -/
@[dlmf 18.9.E8]
theorem ultrasphericalPolynomial_raise_parameter_sq {lam : ℂ} (hlam : -1 / 2 < lam.re)
    (n : ℕ) (x : ℂ) :
    4 * lam * (n + lam + 1) * (1 - x ^ 2) * ultrasphericalPolynomial (lam + 1) n x =
      -(n + 1) * (n + 2) * ultrasphericalPolynomial lam (n + 2) x +
      (n + 2 * lam) * (n + 2 * lam + 1) * ultrasphericalPolynomial lam n x := by
  -- the degenerate case `n = 0`, `λ = 0`
  by_cases hN : 2 * lam + n = 0
  · have hn0 : n = 0 := by
      have := congrArg Complex.re hN
      simp at this
      have h1 : (n : ℝ) < 1 := by linarith
      have h2 : n < 1 := by exact_mod_cast h1
      omega
    subst hn0
    have hl0 : lam = 0 := by simpa using hN
    subst hl0
    simp [ultrasphericalPolynomial]
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => 4 * lam * (n + lam + 1) * (1 - x ^ 2) *
      ultrasphericalPolynomial (lam + 1) n x) =
      fun x => -(n + 1) * (n + 2) * ultrasphericalPolynomial lam (n + 2) x +
        (n + 2 * lam) * (n + 2 * lam + 1) * ultrasphericalPolynomial lam n x := by
    refine eq_of_eqOn_half_shift_disk (by intro x _; fun_prop) (by intro x _; fun_prop) ?_
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_ultrasphericalPolynomial_raise_sq
        (a := -((n : ℂ) + 2))
      (c := lam + 1 / 2) hc hx
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hD : -((n : ℂ) + 2) * (-((n : ℂ) + 2) + 1) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr hn2) ?_
      intro h
      apply hn1
      linear_combination -h
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hD
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hN1 : (2 * lam + ((n : ℂ) + 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpoch : pochhammer (2 * lam) (n + 2) = 2 * lam * (2 * lam + 1) *
        pochhammer (2 * (lam + 1)) n := by
      rw [show n + 2 = n + 1 + 1 from rfl, pochhammer_succ_left, pochhammer_succ_left,
        show 2 * lam + 1 + 1 = 2 * (lam + 1) by ring]
      ring
    have hpq : pochhammer (2 * lam) n * (2 * lam + n) * (2 * lam + (n + 1)) =
        2 * lam * (2 * lam + 1) * pochhammer (2 * (lam + 1)) n := by
      rw [← hpoch, show n + 2 = n + 1 + 1 from rfl, pochhammer_succ, pochhammer_succ]
      push_cast
      ring
    have hf2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hP0 : ultrasphericalPolynomial lam (n + 2) x * ((n + 2) * (n + 1) * n.factorial) =
        2 * lam * (2 * lam + 1) * pochhammer (2 * (lam + 1)) n *
          ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2 + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      rw [hpoch, hf2]
      push_cast
      field_simp
    have hP1 : ultrasphericalPolynomial (lam + 1) n x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (2 * (lam + 1)) n * ((n + 2) * (n + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + 2 * (lam + 1)) (lam + 1 + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      field_simp
    have hP2a : ultrasphericalPolynomial lam n x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (2 * lam) n * ((n + 2) * (n + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      field_simp
    have hP2 : ultrasphericalPolynomial lam n x * ((n + 2) * (n + 1) * n.factorial) *
        ((2 * lam + n) * (2 * lam + (n + 1))) =
        2 * lam * (2 * lam + 1) * pochhammer (2 * (lam + 1)) n * ((n + 2) * (n + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := by
      linear_combination ((2 * lam + n) * (2 * lam + (n + 1))) * hP2a +
        ((n + 2) * (n + 1) * ₂F₁ (-(n : ℂ)) ((n : ℂ) + 2 * lam) (lam + 1 / 2) ((1 - x) / 2)) * hpq
    have hM : ((n : ℂ) + 2) * (n + 1) * n.factorial * ((2 * lam + n) * (2 * lam + (n + 1))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn2 hn1) hf) (mul_ne_zero hN hN1)
    apply mul_right_cancel₀ hM
    set q := pochhammer (2 * (lam + 1)) n with hq
    ring_nf at hrel' hP0 hP1 hP2 ⊢
    linear_combination ((2 * lam + n) * (2 * lam + (n + 1)) * 4 * lam *
        (n + lam + 1) * (1 - x ^ 2)) *
        hP1 + ((2 * lam + n) * (2 * lam + (n + 1)) * (n + 1) * (n + 2)) * hP0 -
      ((2 * lam + n) * (2 * lam + (n + 1))) * hP2 +
      ((2 * lam + n) * (2 * lam + (n + 1)) * (n + 1) * (n + 2) * q * 2 * lam) * hrel'
  exact congrFun key x

/-- The Jacobi polynomial of degree one. -/
theorem jacobiPolynomialP_one_eq {α : ℂ} (hα : -1 < α.re) (β x : ℂ) :
    jacobiPolynomialP α β 1 x = (α + 1) - (α + β + 2) * ((1 - x) / 2) := by
  have h : α + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold jacobiPolynomialP
  rw [ordinaryHypergeometric_eq_sum_neg_nat]
  simp [Finset.sum_range_succ, gaussHypergeometricCoeff, pochhammer_zero, pochhammer_one]
  field_simp
  ring

/-- The Gegenbauer polynomial of degree one. -/
theorem ultrasphericalPolynomial_one_eq {lam : ℂ} (hlam : -1 / 2 < lam.re) (x : ℂ) :
    ultrasphericalPolynomial lam 1 x = 2 * lam * x := by
  have h : lam + 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : (1 : ℂ) + lam * 2 ≠ 0 := by
    intro h'
    apply h
    linear_combination h' / 2
  have h3 : (2 : ℂ) * lam + 1 ≠ 0 := by
    intro h'
    apply h
    linear_combination h' / 2
  unfold ultrasphericalPolynomial
  rw [ordinaryHypergeometric_eq_sum_neg_nat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gaussHypergeometricCoeff,
      pochhammer_zero, pochhammer_one,
    Nat.cast_one, Nat.factorial_one, pow_zero, pow_one, zero_add, mul_one, div_one]
  field_simp
  ring

/-- Reflection formula of the Jacobi polynomials, for `-1 < α.re` and `-1 < β.re` (DLMF Table
18.6.1): `jacobiPolynomialP α β n (-x) = (-1 : ℂ) ^ n * jacobiPolynomialP β α n x`. -/
@[dlmf 18.6.T1]
theorem jacobi_reflection {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ) (x : ℂ) :
    jacobiPolynomialP α β n (-x) = (-1 : ℂ) ^ n * jacobiPolynomialP β α n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [jacobiPolynomialP_one_eq hα, jacobiPolynomialP_one_eq hβ]
    ring
  | more n ih0 ih1 =>
    have h1 := jacobi_recurrence (β := β) hα n (-x)
    have h2 := jacobi_recurrence (α := β) (β := α) hβ n x
    have hA : (2 * ((n : ℂ) + 2) * (n + α + β + 2) * (2 * n + α + β + 2)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_
      all_goals
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    apply mul_left_cancel₀ hA
    rw [ih0, ih1] at h1
    linear_combination h1 - (-1 : ℂ) ^ n * h2

/-- Parity of the ultraspherical polynomials, for `-1 / 2 < lam.re` (DLMF Table 18.6.1):
`ultrasphericalPolynomial lam n (-x) = (-1 : ℂ) ^ n * ultrasphericalPolynomial lam n x`. -/
@[dlmf 18.6.T1]
theorem ultrasphericalPolynomial_reflection {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) (x : ℂ) :
    ultrasphericalPolynomial lam n (-x) = (-1 : ℂ) ^ n * ultrasphericalPolynomial lam n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [ultrasphericalPolynomial_one_eq hlam, ultrasphericalPolynomial_one_eq hlam]
    ring
  | more n ih0 ih1 =>
    have h1 := ultrasphericalPolynomial_recurrence hlam n (-x)
    have h2 := ultrasphericalPolynomial_recurrence hlam n x
    have hA : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    apply mul_left_cancel₀ hA
    rw [ih0, ih1] at h1
    linear_combination h1 - (-1 : ℂ) ^ n * h2

/-- `(a+1)_{n+1} · a = (a)_n (a+n)(a+n+1)`. -/
theorem pochhammer_succ_succ_mul (a : ℂ) (n : ℕ) :
    pochhammer (a + 1) (n + 1) * a = pochhammer a n * (a + n) * (a + n + 1) := by
  have h1 := pochhammer_succ_left a (n + 1)
  have h2 := pochhammer_succ a (n + 1)
  have h3 := pochhammer_succ a n
  push_cast at h1 h2 h3
  linear_combination -h1 + h2 + (a + n + 1) * h3

/-- The value of the even-degree ultraspherical polynomial at `0`, for `-1 / 2 < lam.re` (DLMF Table
18.6.1): `ultrasphericalPolynomial lam (2 * n) 0 = (-1 : ℂ) ^ n * pochhammer lam n /
n.factorial`. -/
@[dlmf 18.6.T1]
theorem ultrasphericalPolynomial_even_at_zero {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) :
    ultrasphericalPolynomial lam (2 * n) 0 = (-1 : ℂ) ^ n * pochhammer lam n / n.factorial := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have hrec := ultrasphericalPolynomial_recurrence hlam (2 * n) 0
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have ih' : ultrasphericalPolynomial lam (2 * n) 0 * n.factorial = (-1 : ℂ) ^ n *
        pochhammer lam n := by
      rw [ih]
      field_simp
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pochhammer_succ, Nat.factorial_succ, eq_div_iff (by
      push_cast
      exact mul_ne_zero hn1 hf)]
    push_cast at hrec ⊢
    linear_combination ((n.factorial : ℂ) / 2) * hrec - ((n : ℂ) + lam) * ih'

/-- The value of the even-degree symmetric Jacobi polynomial at `0`, for `-1 < α.re` (DLMF Table
18.6.1): `jacobiPolynomialP α α (2 * n) 0 = (-1 / 4 : ℂ) ^ n * pochhammer (n + α + 1) n /
n.factorial`. -/
@[dlmf 18.6.T1]
theorem jacobi_symmetric_even_at_zero {α : ℂ} (hα : -1 < α.re) (n : ℕ) :
    jacobiPolynomialP α α (2 * n) 0 = (-1 / 4 : ℂ) ^ n * pochhammer (n + α + 1) n /
        n.factorial := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    have hrec := jacobi_recurrence (β := α) hα (2 * n) 0
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hna : ((n : ℂ) + α + 1) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hna2 : (2 * (n : ℂ) + α + 1) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have ih' : jacobiPolynomialP α α (2 * n) 0 * n.factorial = (-1 / 4 : ℂ) ^ n *
        pochhammer (n + α + 1) n := by
      rw [ih]
      field_simp
    have hpoch : pochhammer ((n : ℂ) + 1 + α + 1) (n + 1) * ((n : ℂ) + α + 1) =
        pochhammer ((n : ℂ) + α + 1) n * (2 * n + α + 1) * (2 * n + α + 2) := by
      have h := pochhammer_succ_succ_mul ((n : ℂ) + α + 1) n
      rw [show (n : ℂ) + α + 1 + 1 = (n : ℂ) + 1 + α + 1 by ring] at h
      rw [h]
      ring
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.factorial_succ, eq_div_iff (by
      push_cast
      exact mul_ne_zero hn1 hf)]
    push_cast at hrec ⊢
    have hM : (16 * ((n : ℂ) + α + 1) * (2 * n + α + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hna) hna2
    apply mul_right_cancel₀ hM
    linear_combination (n.factorial : ℂ) * hrec -
      (4 * (2 * (n : ℂ) + α + 1) ^ 2 * (2 * n + α + 2)) * ih' -
      ((-1 / 4 : ℂ) ^ (n + 1) * 16 * (2 * n + α + 1)) * hpoch

/-- Jacobi polynomials with `α = β = -1/2` in hypergeometric form. -/
theorem jacobiPolynomialP_half_half (n : ℕ) (x : ℂ) :
    jacobiPolynomialP (-1 / 2) (-1 / 2) n x =
      pochhammer (1 / 2) n / n.factorial * ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2) := by
  unfold jacobiPolynomialP
  rw [show (n : ℂ) + -1 / 2 + -1 / 2 + 1 = n by ring, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num]

/-- `(1/2)_n ≠ 0`. -/
theorem pochhammer_half_ne_zero (n : ℕ) : pochhammer (1 / 2 : ℂ) n ≠ 0 :=
  pochhammer_ne_zero_of_not_neg_nat (fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) n

/-- The three-term recurrence of `₂F₁(-n, n; 1/2; (1-x)/2)` in `n`, from the Jacobi recurrence
with `α = β = -1/2`. -/
theorem gauss_chebyshev_recurrence (n : ℕ) (x : ℂ) :
    ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2) (1 / 2) ((1 - x) / 2) =
      2 * x * ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1) (1 / 2) ((1 - x) / 2) -
        ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2) := by
  have jr := jacobi_recurrence (α := -1 / 2) (β := -1 / 2) (by norm_num) n x
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hp : pochhammer (1 / 2 : ℂ) n ≠ 0 := pochhammer_half_ne_zero n
  have hp2 : pochhammer (1 / 2 : ℂ) (n + 2) = pochhammer (1 / 2) n * (1 / 2 + n) *
      (1 / 2 + (n + 1)) := by
    rw [show n + 2 = n + 1 + 1 from rfl, pochhammer_succ, pochhammer_succ]
    push_cast
    ring
  have hf2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
    rw [show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hP2 : jacobiPolynomialP (-1 / 2) (-1 / 2) (n + 2) x * ((n + 2) * (n + 1) * n.factorial) =
      pochhammer (1 / 2) n * (1 / 2 + n) * (1 / 2 + (n + 1)) *
        ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2) (1 / 2) ((1 - x) / 2) := by
    rw [jacobiPolynomialP_half_half, hp2, hf2]
    push_cast
    field_simp
  have hP1 : jacobiPolynomialP (-1 / 2) (-1 / 2) (n + 1) x * ((n + 2) * (n + 1) * n.factorial) =
      pochhammer (1 / 2) n * (1 / 2 + n) * (n + 2) *
        ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1) (1 / 2) ((1 - x) / 2) := by
    rw [jacobiPolynomialP_half_half, pochhammer_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have hP0 : jacobiPolynomialP (-1 / 2) (-1 / 2) n x * ((n + 2) * (n + 1) * n.factorial) =
      pochhammer (1 / 2) n * ((n + 2) * (n + 1)) *
        ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2) := by
    rw [jacobiPolynomialP_half_half]
    field_simp
  have hK : (2 * ((n : ℂ) + 2) * (n + 1) * (2 * n + 1) * (n + 1 / 2) * (n + 3 / 2) *
      pochhammer (1 / 2) n) ≠ 0 := by
    have h1 : (2 * (n : ℂ) + 1) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : ((n : ℂ) + 1 / 2) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : ((n : ℂ) + 3 / 2) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [ne_eq, mul_eq_zero, hp, h1, h2, h3, hn1, hn2, or_self, not_false_eq_true,
      OfNat.ofNat_ne_zero]
  have h : (2 * ((n : ℂ) + 2) * (n + 1) * (2 * n + 1) * (n + 1 / 2) * (n + 3 / 2) *
      pochhammer (1 / 2) n) * ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2) (1 / 2) ((1 - x) / 2) =
      (2 * ((n : ℂ) + 2) * (n + 1) * (2 * n + 1) * (n + 1 / 2) * (n + 3 / 2) *
      pochhammer (1 / 2) n) * (2 * x * ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1) (1 / 2) ((1 - x) / 2) -
        ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2)) := by
    linear_combination (((n : ℂ) + 2) * (n + 1) * n.factorial) * jr -
      (2 * ((n : ℂ) + 2) * (n + 1) * (2 * n + 1)) * hP2 +
      ((2 * (n : ℂ) + 2) * (2 * n + 1) * (2 * n + 3) * x) * hP1 -
      (2 * ((n : ℂ) + 1 / 2) ^ 2 * (2 * n + 3)) * hP0
  exact mul_left_cancel₀ hK h

/-- The Chebyshev polynomial `T_n` as a terminating Gauss hypergeometric function (DLMF §18.5, after
(18.5.11)): `(Chebyshev.T ℂ n).eval x = ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2)`. -/
@[dlmf 18.5.E11_2]
theorem chebyshevT_hypergeometric (n : ℕ) (x : ℂ) :
    (Chebyshev.T ℂ n).eval x = ₂F₁ (-(n : ℂ)) (n : ℂ) (1 / 2) ((1 - x) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [ordinaryHypergeometric_eq_sum_neg_nat]
    simp [gaussHypergeometricCoeff, pochhammer_zero]
  | one =>
    rw [ordinaryHypergeometric_eq_sum_neg_nat]
    simp [Finset.sum_range_succ, gaussHypergeometricCoeff, pochhammer_zero, pochhammer_one]
    ring
  | more n ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [Chebyshev.T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [ih1, ih0, gauss_chebyshev_recurrence]

/-- The Chebyshev polynomial `T_n` as a normalized Jacobi polynomial with `α = β = -1/2` (DLMF
18.7.3): `(Chebyshev.T ℂ n).eval x = jacobiPolynomialP (-1 / 2) (-1 / 2) n x / jacobiPolynomialP
(-1 / 2) (-1 / 2) n 1`. -/
@[dlmf 18.7.E3]
theorem chebyshevT_eq_jacobi (n : ℕ) (x : ℂ) :
    (Chebyshev.T ℂ n).eval x = jacobiPolynomialP (-1 / 2) (-1 / 2) n x
        / jacobiPolynomialP (-1 / 2) (-1 / 2) n 1 := by
  rw [chebyshevT_hypergeometric, jacobiPolynomialP_half_half, jacobiPolynomialP_one,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num]
  have hp : pochhammer (1 / 2 : ℂ) n ≠ 0 := pochhammer_half_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

end DLMF.OrthogonalPolynomials
end
end
