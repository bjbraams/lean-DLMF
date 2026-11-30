/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Hypergeometric.Derivatives
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Derivatives of the classical polynomials (DLMF §18.9)

The derivative formulas of DLMF §18.9 for the classical families, including the derivatives of
the weighted polynomials. The identities for the Chebyshev polynomials `V_n`, `W_n` and the
first Jacobi derivative formulas live in
`DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities`.

## Main results

* `jacobi_raising_derivative`: DLMF 18.9.18.
* `ultrasphericalPolynomial_derivative`, `laguerrePolynomialL_derivative`: DLMF 18.9.19 and 18.9.23.
* `jacobi_weighted_derivative`, `ultrasphericalPolynomial_weighted_derivative`,
  `chebyshevU_weighted_derivative`, `laguerrePolynomialL_weighted_derivative`: derivatives of the
  weighted polynomials (DLMF 18.9.16, 18.9.20, 18.9.22, 18.9.24).
* `hermitePolynomialH_weighted_derivative`, `hermite_weighted_derivative`: DLMF 18.9.26 and 18.9.28.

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

/-- Raising differentiation formula for Jacobi polynomials, for `Re α > -1` (DLMF 18.9.18): `(2 * n
+ α + β + 2) * (1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x = (n + α + β + 1) * (α - β + (2 *
n + α + β + 2) * x) * jacobiPolynomialP α β n x - 2 * (n + 1) * (n + α + β + 1) *
jacobiPolynomialP α β (n + 1) x`. -/
@[dlmf 18.9.E18]
theorem jacobi_raising_derivative {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (2 * n + α + β + 2) * (1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x =
      (n + α + β + 1) * (α - β + (2 * n + α + β + 2) * x) * jacobiPolynomialP α β n x -
      2 * (n + 1) * (n + α + β + 1) * jacobiPolynomialP α β (n + 1) x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (2 * n + α + β + 2) * (1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x) =
      fun x => (n + α + β + 1) * (α - β + (2 * n + α + β + 2) * x) * jacobiPolynomialP α β n x -
        2 * (n + 1) * (n + α + β + 1) * jacobiPolynomialP α β (n + 1) x := by
    refine eq_of_eqOn_half_shift_disk ?_ (by intro x _; fun_prop) ?_
    · intro x _
      have hd : AnalyticAt ℂ (deriv (jacobiPolynomialP α β n)) x :=
        (analyticOnNhd_jacobiPolynomialP α β n).deriv x (Set.mem_univ x)
      fun_prop
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_jacobi_raising (a := -(n : ℂ))
      (b := (n : ℂ) + α + β + 1) (c := α + 1) hc hx
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hD : (-(n : ℂ) - 2) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hD
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hc0 : (α + 1) ≠ 0 := by simpa using hc 0
    have hP0 : jacobiPolynomialP α β n x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * ((n + 1) * (α + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      field_simp
    have hP1 : jacobiPolynomialP α β (n + 1) x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * (α + 1 + n) * (α + 1) *
          ₂F₁ (-(n : ℂ) - 1) ((n : ℂ) + α + β + 1 + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ, Nat.factorial_succ]
      push_cast
      rw [show -((n : ℂ) + 1) = -(n : ℂ) - 1 by ring,
        show (n : ℂ) + 1 + α + β + 1 = (n : ℂ) + α + β + 1 + 1 by ring]
      field_simp
    have hDd : deriv (jacobiPolynomialP α β n) x * ((n + 1) * n.factorial * (α + 1)) =
        pochhammer (α + 1) n * (n + 1) * (-(n : ℂ) * ((n : ℂ) + α + β + 1)) * (-1 / 2) *
          ₂F₁ (-(n : ℂ) + 1) ((n : ℂ) + α + β + 1 + 1) (α + 1 + 1) ((1 - x) / 2) := by
      rw [(hasDerivAt_jacobiPolynomialP hα n hx).deriv]
      field_simp
    have hM : ((n : ℂ) + 1) * n.factorial * (α + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hn1 hf) hc0
    apply mul_right_cancel₀ hM
    linear_combination ((2 * n + α + β + 2) * (1 - x ^ 2)) * hDd -
      ((n + α + β + 1) * (α - β + (2 * n + α + β + 2) * x)) * hP0 +
      (2 * (n + 1) * (n + α + β + 1)) * hP1 + (pochhammer (α + 1) n) * hrel'
  exact congrFun key x

/-- The derivative of an ultraspherical polynomial raises the parameter, for `Re λ > -1/2` (DLMF
18.9.19): `deriv (ultrasphericalPolynomial lam (n + 1)) x = 2 * lam * ultrasphericalPolynomial
(lam + 1) n x`. -/
@[dlmf 18.9.E19]
theorem ultrasphericalPolynomial_derivative {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) (x : ℂ) :
    deriv (ultrasphericalPolynomial lam (n + 1)) x = 2 * lam *
        ultrasphericalPolynomial (lam + 1) n x := by
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have hc0 : lam + 1 / 2 ≠ 0 := by simpa using hc 0
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp : pochhammer (2 * lam) (n + 1) * (n + 1 + 2 * lam) =
      2 * lam * (2 * lam + 1) * pochhammer (2 * lam + 2) n := by
    rw [pochhammer_succ_left]
    have h := pochhammer_succ (2 * lam + 1) n
    rw [pochhammer_succ_left] at h
    rw [show 2 * lam + 1 + 1 = 2 * lam + 2 by ring] at h
    linear_combination -(2 * lam) * h
  have hf : pochhammer (2 * lam) (n + 1) / ((n + 1).factorial : ℂ) * (-1 / 2) *
      (-(n + 1 : ℂ) * (n + 1 + 2 * lam) / (lam + 1 / 2)) =
      2 * lam * (pochhammer (2 * (lam + 1)) n / (n.factorial : ℂ)) := by
    calc
      _ = (pochhammer (2 * lam) (n + 1) * (n + 1 + 2 * lam)) /
          (2 * (lam + 1 / 2) * (n.factorial : ℂ)) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      _ = _ := by
        have h2 : 2 * lam + 1 ≠ 0 := by
          intro hz
          apply hc0
          linear_combination hz / 2
        rw [hp, show 2 * (lam + 1) = 2 * lam + 2 by ring,
          show 2 * (lam + 1 / 2) * (n.factorial : ℂ) = (2 * lam + 1) * n.factorial by ring,
          show 2 * lam * (2 * lam + 1) * pochhammer (2 * lam + 2) n =
            (2 * lam + 1) * (2 * lam * pochhammer (2 * lam + 2) n) by ring,
          mul_div_mul_left _ _ h2]
        ring
  have he : ultrasphericalPolynomial lam (n + 1) = fun z => pochhammer (2 * lam) (n + 1) /
      ((n + 1).factorial : ℂ) *
      ₂F₁ (-((n + 1 : ℕ) : ℂ)) ((n + 1 : ℕ) + 2 * lam) (lam + 1 / 2) ((1 - z) / 2) := rfl
  rw [he]
  simp only [deriv_const_mul_field', deriv_half_shift, deriv_gauss_neg_nat_succ n _ hc]
  rw [ultrasphericalPolynomial]
  push_cast
  rw [show (n : ℂ) + 1 + 2 * lam + 1 = n + 2 * (lam + 1) by ring,
    show lam + 1 / 2 + 1 = (lam + 1) + 1 / 2 by ring]
  linear_combination (₂F₁ (-(n : ℂ)) (n + 2 * (lam + 1)) ((lam + 1) + 1 / 2) ((1 - x) / 2)) * hf

/-- The derivative of a Laguerre polynomial raises the parameter, for `Re α > -1` (DLMF 18.9.23):
`deriv (laguerrePolynomialL α (n + 1)) x = -laguerrePolynomialL (α + 1) n x`. -/
@[dlmf 18.9.E23]
theorem laguerrePolynomialL_derivative {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    deriv (laguerrePolynomialL α (n + 1)) x = -laguerrePolynomialL (α + 1) n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hc0 : α + 1 ≠ 0 := by simpa using hc 0
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : laguerrePolynomialL α (n + 1) = fun z => pochhammer (α + 1) (n + 1) /
      ((n + 1).factorial : ℂ) *
      kummerM (-((n + 1 : ℕ) : ℂ)) (α + 1) z := rfl
  rw [he]
  simp only [deriv_const_mul_field', DLMF.Confluent.deriv_kummerM hc hc0]
  rw [laguerrePolynomialL, pochhammer_succ_left, Nat.factorial_succ]
  push_cast
  rw [show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring]
  field_simp

/-- The derivative of `e^{-x²} H_n(x)` is `-e^{-x²} H_{n+1}(x)` (DLMF 18.9.26): `deriv (fun t : ℝ =>
Real.exp (-(t ^ 2)) * aeval t (hermitePolynomialH n)) x = -Real.exp (-(x ^ 2)) * aeval x
(hermitePolynomialH (n + 1))`. -/
@[dlmf 18.9.E26]
theorem hermitePolynomialH_weighted_derivative (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(t ^ 2)) * aeval t (hermitePolynomialH n)) x =
      -Real.exp (-(x ^ 2)) * aeval x (hermitePolynomialH (n + 1)) := by
  have hd := (((hasDerivAt_id x).pow 2).neg.exp).fun_mul ((hermitePolynomialH n).hasDerivAt_aeval x)
  simp only [Pi.pow_apply, Pi.neg_apply, id_eq] at hd
  rw [hd.deriv]
  simp only [hermitePolynomialH_succ, map_sub, map_mul, map_ofNat, aeval_X, mul_one]
  ring

/-- The derivative of `e^{-x²/2} He_n(x)` is `-e^{-x²/2} He_{n+1}(x)` (DLMF 18.9.28): `deriv (fun t
: ℝ => Real.exp (-(t ^ 2) / 2) * aeval t (hermite n)) x = -Real.exp (-(x ^ 2) / 2) * aeval x
(hermite (n + 1))`. -/
@[dlmf 18.9.E28]
theorem hermite_weighted_derivative (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(t ^ 2) / 2) * aeval t (hermite n)) x =
      -Real.exp (-(x ^ 2) / 2) * aeval x (hermite (n + 1)) := by
  have hd := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).fun_mul
      ((hermite n).hasDerivAt_aeval x)
  simp only [Pi.pow_apply, Pi.neg_apply, id_eq] at hd
  rw [hd.deriv]
  simp only [hermite_succ, map_sub, map_mul, aeval_X, mul_one]
  ring

/-- The derivative of a Gegenbauer polynomial on the disk `‖(1-x)/2‖ < 1`. -/
theorem hasDerivAt_ultrasphericalPolynomial {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) {x : ℂ}
    (hx : ‖(1 - x) / 2‖ < 1) :
    HasDerivAt (ultrasphericalPolynomial lam n)
      (pochhammer (2 * lam) n / n.factorial * (-(n : ℂ) * ((n : ℂ) + 2 * lam) / (lam + 1 / 2) *
        ₂F₁ (-(n : ℂ) + 1) ((n : ℂ) + 2 * lam + 1) (lam + 1 / 2 + 1) ((1 - x) / 2) *
            (-1 / 2))) x := by
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have hF := hasDerivAt_ordinaryHypergeometric (a := -(n : ℂ)) (b := (n : ℂ) + 2 * lam) hc hx
  have hin : HasDerivAt (fun x : ℂ => (1 - x) / 2) (-1 / 2) x :=
    ((hasDerivAt_id' x).const_sub 1).div_const 2
  exact (hF.comp x hin).const_mul (pochhammer (2 * lam) n / n.factorial)

/-- The polynomial identity behind 18.9.16:
`(1-x²) P' + (β(1-x) - α(1+x)) P = -2(n+1) P^{(α-1,β-1)}_{n+1}`. -/
theorem jacobi_weighted_identity {α β : ℂ} (hα : 0 < α.re) (n : ℕ) (x : ℂ) :
    (1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x + (β * (1 - x) - α * (1 + x)) *
        jacobiPolynomialP α β n x +
      2 * (n + 1) * jacobiPolynomialP (α - 1) (β - 1) (n + 1) x = 0 := by
  have hα' : -1 < α.re := by linarith
  have hc : ∀ k : ℕ, α ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos hα
  have hc1 : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x +
      (β * (1 - x) - α * (1 + x)) * jacobiPolynomialP α β n x +
      2 * (n + 1) * jacobiPolynomialP (α - 1) (β - 1) (n + 1) x) = fun _ => 0 := by
    refine eq_of_eqOn_half_shift_disk ?_ analyticOnNhd_const ?_
    · intro x _
      have hd : AnalyticAt ℂ (deriv (jacobiPolynomialP α β n)) x :=
        (analyticOnNhd_jacobiPolynomialP α β n).deriv x (Set.mem_univ x)
      fun_prop
    intro x hx
    have hdiag := DLMF.Hypergeometric.contiguous_diagonal (a := -((n : ℂ) + 1))
      (b := (n : ℂ) + α + β) (c := α) hc hx
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hc0 : (α + 1) ≠ 0 := by simpa using hc1 0
    have hP : jacobiPolynomialP α β n x * (n.factorial * (n + 1) * (α + 1)) =
        pochhammer (α + 1) n * (n + 1) * (α + 1) *
          ₂F₁ (-((n : ℂ) + 1) + 1) ((n : ℂ) + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring]
      field_simp
    have hD : deriv (jacobiPolynomialP α β n) x * (n.factorial * (n + 1) * (α + 1)) =
        pochhammer (α + 1) n * (n + 1) * (-(n : ℂ) * ((n : ℂ) + α + β + 1)) * (-1 / 2) *
          ₂F₁ (-((n : ℂ) + 1) + 2) ((n : ℂ) + α + β + 2) (α + 2) ((1 - x) / 2) := by
      rw [(hasDerivAt_jacobiPolynomialP hα' n hx).deriv, show -((n : ℂ) + 1) + 2 =
          -(n : ℂ) + 1 by ring,
        show (n : ℂ) + α + β + 2 = (n : ℂ) + α + β + 1 + 1 by ring, show α + 2 = α + 1 + 1 by ring]
      field_simp
    have hQ : jacobiPolynomialP (α - 1) (β - 1) (n + 1) x * (n.factorial * (n + 1) * (α + 1)) =
        α * pochhammer (α + 1) n * (α + 1) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + α + β) α ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [show α - 1 + 1 = α by ring, pochhammer_succ_left, Nat.factorial_succ]
      push_cast
      rw [show (n : ℂ) + 1 + (α - 1) + (β - 1) + 1 = (n : ℂ) + α + β by ring]
      field_simp
    have hM : (n.factorial : ℂ) * (n + 1) * (α + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hf hn1) hc0
    have : ((1 - x ^ 2) * deriv (jacobiPolynomialP α β n) x + (β * (1 - x) - α * (1 + x))
        * jacobiPolynomialP α β n x +
        2 * (n + 1) * jacobiPolynomialP (α - 1) (β - 1) (n + 1) x) *
            (n.factorial * (n + 1) * (α + 1))
            = 0 := by
      linear_combination (1 - x ^ 2) * hD + (β * (1 - x) - α * (1 + x)) * hP + (2 * (n + 1)) * hQ +
        (-2 * pochhammer (α + 1) n * (n + 1)) * hdiag
    exact (mul_eq_zero.mp this).resolve_right hM
  exact congrFun key x

/-- The polynomial identity behind 18.9.20, multiplied by `2(λ-1)`:
`2(λ-1)((1-x²) C' - (2λ-1) x C) + (n+1)(n+2λ-1) C^{λ-1}_{n+1} = 0`. -/
theorem ultrasphericalPolynomial_weighted_identity {lam : ℂ} (hlam : 1 / 2 < lam.re)
    (n : ℕ) (x : ℂ) :
    2 * (lam - 1)
        * ((1 - x ^ 2) * deriv (ultrasphericalPolynomial lam n) x - (2 * lam - 1) * x *
            ultrasphericalPolynomial lam n x) +
      (n + 1) * (n + 2 * lam - 1) * ultrasphericalPolynomial (lam - 1) (n + 1) x = 0 := by
  have hlam' : -1 / 2 < lam.re := by linarith
  have hc : ∀ k : ℕ, lam - 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have hc1 : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => 2 * (lam - 1) * ((1 - x ^ 2) * deriv (ultrasphericalPolynomial lam n) x -
      (2 * lam - 1) * x * ultrasphericalPolynomial lam n x) +
      (n + 1) * (n + 2 * lam - 1) * ultrasphericalPolynomial (lam - 1) (n + 1) x) = fun _ => 0 := by
    refine eq_of_eqOn_half_shift_disk ?_ analyticOnNhd_const ?_
    · intro x _
      have hd : AnalyticAt ℂ (deriv (ultrasphericalPolynomial lam n)) x :=
        (analyticOnNhd_ultrasphericalPolynomial lam n).deriv x (Set.mem_univ x)
      fun_prop
    intro x hx
    have hdiag := DLMF.Hypergeometric.contiguous_diagonal (a := -((n : ℂ) + 1))
      (b := (n : ℂ) + 2 * lam - 1) (c := lam - 1 / 2) hc hx
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hc0 : (lam + 1 / 2) ≠ 0 := by simpa using hc1 0
    have hN : (2 * lam - 1 + (n : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (2 * lam + 1) ≠ 0 := by
      intro h
      apply hc0
      linear_combination h / 2
    have hpq : pochhammer (2 * (lam - 1)) (n + 1) * (2 * lam - 1 + n) =
        2 * (lam - 1) * (2 * lam - 1) * pochhammer (2 * lam) n := by
      rw [pochhammer_succ_left, show 2 * (lam - 1) + 1 = 2 * lam - 1 by ring, mul_assoc,
                                                                          ← pochhammer_succ,
        pochhammer_succ_left, show 2 * lam - 1 + 1 = 2 * lam by ring]
      ring
    have hM : (n.factorial : ℂ) * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hf hn1) hc0) hN
    have hP : ultrasphericalPolynomial lam n x *
        (n.factorial * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n)) =
        pochhammer (2 * lam) n * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n) *
          ₂F₁ (-((n : ℂ) + 1) + 1) ((n : ℂ) + 2 * lam - 1 + 1) (lam - 1 / 2 + 1) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      rw [show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring,
        show (n : ℂ) + 2 * lam - 1 + 1 = (n : ℂ) + 2 * lam by ring,
        show lam - 1 / 2 + 1 = lam + 1 / 2 by ring]
      field_simp
    have hD : deriv (ultrasphericalPolynomial lam n) x
        * (n.factorial * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n)) =
        pochhammer (2 * lam) n * (n + 1) * (-(n : ℂ) * ((n : ℂ) + 2 * lam)) * (-1 / 2) *
            (2 * lam - 1 + n) *
          ₂F₁ (-((n : ℂ) + 1) + 2) ((n : ℂ) + 2 * lam - 1 + 2) (lam - 1 / 2 + 2) ((1 - x) / 2) := by
      rw [(hasDerivAt_ultrasphericalPolynomial hlam' n hx).deriv,
        show -((n : ℂ) + 1) + 2 = -(n : ℂ) + 1 by ring,
        show (n : ℂ) + 2 * lam - 1 + 2 = (n : ℂ) + 2 * lam + 1 by ring,
        show lam - 1 / 2 + 2 = lam + 1 / 2 + 1 by ring]
      field_simp
    have hQ' : ultrasphericalPolynomial (lam - 1) (n + 1) x * ((n + 1) * n.factorial) =
        pochhammer (2 * (lam - 1)) (n + 1) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 2 * lam - 1) (lam - 1 / 2) ((1 - x) / 2) := by
      unfold ultrasphericalPolynomial
      rw [Nat.factorial_succ]
      push_cast
      rw [show (n : ℂ) + 1 + 2 * (lam - 1) = (n : ℂ) + 2 * lam - 1 by ring,
        show lam - 1 + 1 / 2 = lam - 1 / 2 by ring]
      field_simp
    have hQ : ultrasphericalPolynomial (lam - 1) (n + 1) x
        * (n.factorial * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n)) =
        2 * (lam - 1) * (2 * lam - 1) * pochhammer (2 * lam) n * (lam + 1 / 2) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 2 * lam - 1) (lam - 1 / 2) ((1 - x) / 2) := by
      linear_combination ((lam + 1 / 2) * (2 * lam - 1 + n)) * hQ' + ((lam + 1 / 2) *
        ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 2 * lam - 1) (lam - 1 / 2) ((1 - x) / 2)) * hpq
    have : (2 * (lam - 1) * ((1 - x ^ 2) * deriv (ultrasphericalPolynomial lam n) x -
        (2 * lam - 1) * x * ultrasphericalPolynomial lam n x) +
        (n + 1) * (n + 2 * lam - 1) * ultrasphericalPolynomial (lam - 1) (n + 1) x) *
        (n.factorial * (n + 1) * (lam + 1 / 2) * (2 * lam - 1 + n)) = 0 := by
      linear_combination (2 * (lam - 1) * (1 - x ^ 2)) * hD -
          (2 * (lam - 1) * (2 * lam - 1) * x) * hP +
        ((n + 1) * (n + 2 * lam - 1)) * hQ +
        (-4 * (lam - 1) * pochhammer (2 * lam) n * (n + 1) * (2 * lam - 1 + n)) * hdiag
    exact (mul_eq_zero.mp this).resolve_right hM
  exact congrFun key x

/-- Differentiation of the weighted Jacobi polynomial, lowering both parameters, for `0 < α` and `x
∈ Set.Ioo (-1) 1` (DLMF 18.9.16): `deriv (fun t : ℝ => (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^
(β : ℂ) * jacobiPolynomialP α β n t) x = -2 * (n + 1) * (1 - (x : ℂ)) ^ ((α : ℂ) - 1) * (1 + (x
: ℂ)) ^ ((β : ℂ) - 1) * jacobiPolynomialP (α - 1) (β - 1) (n + 1) x`. -/
@[dlmf 18.9.E16]
theorem jacobi_weighted_derivative {α β : ℝ} (hα : 0 < α) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    deriv (fun t : ℝ => (1 - (t : ℂ)) ^ (α : ℂ) * (1 + (t : ℂ)) ^ (β : ℂ) *
        jacobiPolynomialP α β n t) x =
      -2 * (n + 1) * (1 - (x : ℂ)) ^ ((α : ℂ) - 1) * (1 + (x : ℂ)) ^ ((β : ℂ) - 1) *
        jacobiPolynomialP (α - 1) (β - 1) (n + 1) x := by
  obtain ⟨hx1, hx2⟩ := hx
  have h1 : (1 - (x : ℂ)) ∈ slitPlane := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have h2 : (1 + (x : ℂ)) ∈ slitPlane := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hne1 : (1 - (x : ℂ)) ≠ 0 := slitPlane_ne_zero h1
  have hne2 : (1 + (x : ℂ)) ≠ 0 := slitPlane_ne_zero h2
  have hA : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) ^ (α : ℂ))
      ((α : ℂ) * (1 - (x : ℂ)) ^ ((α : ℂ) - 1) * (-1)) x :=
    ((((hasDerivAt_id' (x : ℂ)).const_sub 1).cpow_const (c := (α : ℂ)) h1)).comp_ofReal
  have hB : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) ^ (β : ℂ))
      ((β : ℂ) * (1 + (x : ℂ)) ^ ((β : ℂ) - 1) * 1) x :=
    ((((hasDerivAt_id' (x : ℂ)).const_add 1).cpow_const (c := (β : ℂ)) h2)).comp_ofReal
  have hP : HasDerivAt (fun t : ℝ => jacobiPolynomialP α β n t)
      (deriv (jacobiPolynomialP α β n) x) x :=
    ((analyticOnNhd_jacobiPolynomialP α β n) x
        (Set.mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal
  have hprod := (hA.mul hB).mul hP
  change deriv (((fun t : ℝ => (1 - (t : ℂ)) ^ (α : ℂ)) * fun t : ℝ => (1 + (t : ℂ)) ^ (β : ℂ)) *
    fun t : ℝ => jacobiPolynomialP α β n t) x = _
  rw [hprod.deriv]
  simp only [Pi.mul_apply]
  have hid := jacobi_weighted_identity (α := α) (β := β) (by simpa using hα) n x
  have hpowA : (1 - (x : ℂ)) ^ (α : ℂ) = (1 - (x : ℂ)) ^ ((α : ℂ) - 1) * (1 - x) := by
    rw [Complex.cpow_sub _ _ hne1, Complex.cpow_one]
    field_simp
  have hpowB : (1 + (x : ℂ)) ^ (β : ℂ) = (1 + (x : ℂ)) ^ ((β : ℂ) - 1) * (1 + x) := by
    rw [Complex.cpow_sub _ _ hne2, Complex.cpow_one]
    field_simp
  rw [hpowA, hpowB]
  linear_combination ((1 - (x : ℂ)) ^ ((α : ℂ) - 1) * (1 + (x : ℂ)) ^ ((β : ℂ) - 1)) * hid

/-- Differentiation of the weighted ultraspherical polynomial, lowering the parameter, for `1 / 2 <
lam`, `lam ≠ 1` and `x ∈ Set.Ioo (-1) 1` (DLMF 18.9.20): `deriv (fun t : ℝ => (1 - (t : ℂ) ^ 2)
^ ((lam : ℂ) - 1 / 2) * ultrasphericalPolynomial lam n t) x = -(n + 1) * (n + 2 * (lam : ℂ) - 1)
/ (2 * (lam - 1)) * (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 3 / 2) * ultrasphericalPolynomial (lam - 1)
(n + 1) x`. -/
@[dlmf 18.9.E20]
theorem ultrasphericalPolynomial_weighted_derivative {lam : ℝ} (hlam : 1 / 2 < lam)
    (hlam1 : lam ≠ 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    deriv (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2) *
        ultrasphericalPolynomial lam n t) x =
      -(n + 1) * (n + 2 * (lam : ℂ) - 1) / (2 * (lam - 1)) *
        (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 3 / 2) * ultrasphericalPolynomial (lam - 1) (n + 1) x := by
  obtain ⟨hx1, hx2⟩ := hx
  have h1 : (1 - (x : ℂ) ^ 2) ∈ slitPlane := by
    rw [show (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.mpr (by nlinarith)
  have hne1 : (1 - (x : ℂ) ^ 2) ≠ 0 := slitPlane_ne_zero h1
  have hsq : HasDerivAt (fun w : ℂ => 1 - w ^ 2) (-(2 * (x : ℂ))) x := by
    simpa using (hasDerivAt_pow 2 (x : ℂ)).const_sub 1
  have hA : HasDerivAt (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2))
      (((lam : ℂ) - 1 / 2) * (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2 - 1) * -(2 * (x : ℂ))) x :=
    (hsq.cpow_const (c := (lam : ℂ) - 1 / 2) h1).comp_ofReal
  have hC : HasDerivAt (fun t : ℝ => ultrasphericalPolynomial lam n t)
      (deriv (ultrasphericalPolynomial lam n) x) x :=
    ((analyticOnNhd_ultrasphericalPolynomial lam n) x
        (Set.mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal
  have hprod := hA.mul hC
  change deriv ((fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2)) *
    fun t : ℝ => ultrasphericalPolynomial lam n t) x = _
  rw [hprod.deriv]
  have hid := ultrasphericalPolynomial_weighted_identity (lam := lam) (by simpa using hlam) n x
  have h2 : (2 * ((lam : ℂ) - 1)) ≠ 0 := by
    have : (lam : ℂ) - 1 ≠ 0 := by
      intro h
      apply hlam1
      exact_mod_cast (sub_eq_zero.mp h)
    exact mul_ne_zero two_ne_zero this
  have hpow : (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2) =
      (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 3 / 2) * (1 - (x : ℂ) ^ 2) := by
    rw [show (lam : ℂ) - 3 / 2 = (lam : ℂ) - 1 / 2 - 1 by ring,
      Complex.cpow_sub ((lam : ℂ) - 1 / 2) 1 hne1, Complex.cpow_one]
    field_simp
  rw [hpow, show (lam : ℂ) - 1 / 2 - 1 = (lam : ℂ) - 3 / 2 by ring, div_mul_eq_mul_div,
    div_mul_eq_mul_div, eq_div_iff h2]
  linear_combination ((1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 3 / 2)) * hid

/-- Differentiation of `√(1 - x²) U_n(x)`, for `x ∈ Set.Ioo (-1) 1` (DLMF 18.9.22): `deriv (fun t :
ℝ => Real.sqrt (1 - t ^ 2) * (Chebyshev.U ℝ n).eval t) x = -(n + 1) / Real.sqrt (1 - x ^ 2) *
(Chebyshev.T ℝ (n + 1)).eval x`. -/
@[dlmf 18.9.E22]
theorem chebyshevU_weighted_derivative (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2) * (Chebyshev.U ℝ n).eval t) x =
      -(n + 1) / Real.sqrt (1 - x ^ 2) * (Chebyshev.T ℝ (n + 1)).eval x := by
  obtain ⟨hx1, hx2⟩ := hx
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 := Real.mul_self_sqrt hpos.le
  have hin : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hS : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (-(2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hin.sqrt hpos.ne'
  have hU : HasDerivAt (fun t : ℝ => (Chebyshev.U ℝ n).eval t)
      ((Chebyshev.U ℝ n).derivative.eval x) x :=
    Polynomial.hasDerivAt _ x
  have hprod := hS.mul hU
  change deriv ((fun t : ℝ => Real.sqrt (1 - t ^ 2)) * fun t : ℝ => (Chebyshev.U ℝ n).eval t) x = _
  rw [hprod.deriv]
  have hid := congrArg (Polynomial.eval x)
      (Polynomial.Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) n)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_intCast] at hid
  push_cast at hid ⊢
  field_simp
  linear_combination hid + ((Chebyshev.U ℝ n).derivative.eval x) * hsq

/-- The polynomial identity behind 18.9.24: `x L' + (α - x) L = (n+1) L^{(α-1)}_{n+1}`, from the
Kummer relation 13.3.13. -/
theorem laguerrePolynomialL_weighted_identity {α : ℂ} (hα : 0 < α.re) (n : ℕ) (x : ℂ) :
    x * deriv (laguerrePolynomialL α n) x + (α - x) * laguerrePolynomialL α n x = (n + 1)
        * laguerrePolynomialL (α - 1) (n + 1) x := by
  have hb : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hb' : ∀ k : ℕ, α ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos hα
  have hb0 : α + 1 ≠ 0 := by simpa using hb 0
  have hMd : DifferentiableAt ℂ (kummerM (-(n : ℂ)) (α + 1)) x :=
    ((hasFPowerSeriesOnBall_kummerM (a := -(n : ℂ)) hb).analyticAt_of_mem
      (by simp : x ∈ Metric.eball (0 : ℂ) ⊤)).differentiableAt
  have hderiv : deriv (laguerrePolynomialL α n) x =
      pochhammer (α + 1) n / n.factorial
          * (-(n : ℂ) / (α + 1) * kummerM (-(n : ℂ) + 1) (α + 1 + 1) x) := by
    show deriv (fun x => pochhammer (α + 1) n / n.factorial * kummerM (-(n : ℂ)) (α + 1) x) x = _
    rw [deriv_const_mul _ hMd, DLMF.Confluent.deriv_kummerM hb hb0]
  have hode := DLMF.Confluent.kummerM_ode_contiguous (a := -((n : ℂ) + 1)) (b := α) (z := x) hb'
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hM : (n.factorial : ℂ) * (n + 1) * (α + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hf hn1) hb0
  have hL : laguerrePolynomialL α n x * (n.factorial * (n + 1) * (α + 1)) =
      pochhammer (α + 1) n * (n + 1) * (α + 1) * kummerM (-((n : ℂ) + 1) + 1) (α + 1) x := by
    unfold laguerrePolynomialL
    rw [show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring]
    field_simp
  have hD : deriv (laguerrePolynomialL α n) x * (n.factorial * (n + 1) * (α + 1)) =
      pochhammer (α + 1) n * (n + 1) * (-(n : ℂ)) * kummerM (-((n : ℂ) + 1) + 2) (α + 2) x := by
    rw [hderiv, show -((n : ℂ) + 1) + 2 = -(n : ℂ) + 1 by ring, show α + 2 = α + 1 + 1 by ring]
    field_simp
  have hQ : laguerrePolynomialL (α - 1) (n + 1) x * (n.factorial * (n + 1) * (α + 1)) =
      α * pochhammer (α + 1) n * (α + 1) * kummerM (-((n : ℂ) + 1)) α x := by
    unfold laguerrePolynomialL
    rw [show α - 1 + 1 = α by ring, pochhammer_succ_left, Nat.factorial_succ]
    push_cast
    field_simp
  apply mul_right_cancel₀ hM
  linear_combination x * hD + (α - x) * hL - (n + 1) * hQ + (pochhammer (α + 1) n * (n + 1)) * hode

/-- Differentiation of the weighted Laguerre polynomial, lowering the parameter, for `0 < α` and `0
< x` (DLMF 18.9.24): `deriv (fun t : ℝ => exp (-t) * (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n
t) x = (n + 1) * exp (-x) * (x : ℂ) ^ ((α : ℂ) - 1) * laguerrePolynomialL (α - 1) (n + 1) x`. -/
@[dlmf 18.9.E24]
theorem laguerrePolynomialL_weighted_derivative {α : ℝ} (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ => exp (-t) * (t : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n t) x =
      (n + 1) * exp (-x) * (x : ℂ) ^ ((α : ℂ) - 1) * laguerrePolynomialL (α - 1) (n + 1) x := by
  have hxs : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hx0 : (x : ℂ) ≠ 0 := slitPlane_ne_zero hxs
  have hb : ∀ k : ℕ, (α : ℂ) + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith)
  have hMd : DifferentiableAt ℂ (kummerM (-(n : ℂ)) ((α : ℂ) + 1)) x :=
    ((hasFPowerSeriesOnBall_kummerM (a := -(n : ℂ)) hb).analyticAt_of_mem
      (by simp : (x : ℂ) ∈ Metric.eball (0 : ℂ) ⊤)).differentiableAt
  have hLd : DifferentiableAt ℂ (laguerrePolynomialL α n) x := by
    show DifferentiableAt ℂ (fun x => pochhammer ((α : ℂ) + 1) n / n.factorial *
      kummerM (-(n : ℂ)) ((α : ℂ) + 1) x) x
    exact hMd.const_mul _
  have hE : HasDerivAt (fun t : ℝ => exp (-(t : ℂ))) (exp (-(x : ℂ)) * -1) x :=
    ((hasDerivAt_id' (x : ℂ)).neg.cexp).comp_ofReal
  have hT : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (α : ℂ)) ((α : ℂ) * (x : ℂ) ^ ((α : ℂ) - 1) * 1) x :=
    ((hasDerivAt_id' (x : ℂ)).cpow_const (c := (α : ℂ)) hxs).comp_ofReal
  have hL : HasDerivAt (fun t : ℝ => laguerrePolynomialL α n t)
      (deriv (laguerrePolynomialL α n) x) x :=
    hLd.hasDerivAt.comp_ofReal
  have hprod := (hE.mul hT).mul hL
  change deriv (((fun t : ℝ => exp (-(t : ℂ))) * fun t : ℝ => (t : ℂ) ^ (α : ℂ)) *
    fun t : ℝ => laguerrePolynomialL α n t) x = _
  rw [hprod.deriv]
  simp only [Pi.mul_apply]
  have hid := laguerrePolynomialL_weighted_identity (α := α) (by simpa using hα) n x
  have hpow : (x : ℂ) ^ (α : ℂ) = (x : ℂ) ^ ((α : ℂ) - 1) * x := by
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    field_simp
  rw [hpow]
  linear_combination (exp (-(x : ℂ)) * (x : ℂ) ^ ((α : ℂ) - 1)) * hid

end DLMF.OrthogonalPolynomials

end
end
