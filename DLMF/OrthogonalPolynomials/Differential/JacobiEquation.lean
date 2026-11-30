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
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Differential equations and recurrences of classical polynomials

The differential equations (DLMF §18.8), three-term recurrences and first contiguous relations
(DLMF §18.9) of the classical orthogonal polynomials, and the extension of polynomial identities
from the disk `‖(1-x)/2‖ < 1` to all of `ℂ`.

## Main results

* `jacobi_differential_equation`, `ultrasphericalPolynomial_differential_equation`,
  `legendre_differential_equation`, `laguerrePolynomialL_differential_equation`,
  `hermitePolynomialH_differential_equation`, `hermite_differential_equation`: the differential
  equations of DLMF Table 18.8.1.
* `analyticOnNhd_jacobiPolynomialP`, `analyticOnNhd_ultrasphericalPolynomial`,
  `eq_of_eqOn_half_shift_disk`: Jacobi and Gegenbauer polynomials are entire, and identities
  continue from the disk.
* `jacobi_recurrence`, `ultrasphericalPolynomial_recurrence`, `laguerrePolynomialL_recurrence`,
  `hermitePolynomialH_recurrence`, `hermite_recurrence`: the three-term recurrences (DLMF 18.9.2 and
  Table 18.9.1).
* `jacobi_contiguous_sub`, `jacobi_contiguous_add`, `jacobi_raise_beta`: DLMF 18.9.3–18.9.5.

* `hermite_derivative`: DLMF 18.9.27.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- The derivative of the probabilists' Hermite polynomial, `He_{n+1}′ = (n + 1) He_n` (DLMF
18.9.27): `derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n`. -/
@[dlmf 18.9.E27]
theorem hermite_derivative (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1)]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul]
    rw [ih]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hermite_succ n]
    push_cast
    simp only [map_add, map_natCast, map_one]
    ring

/-- The terminating Gauss series has infinite radius, including singular lower parameters. -/
theorem hasFPowerSeriesOnBall_gauss_neg_nat (n : ℕ) (b c : ℂ) :
    HasFPowerSeriesOnBall (₂F₁ (-(n : ℂ)) b c)
      (FormalMultilinearSeries.ofScalars ℂ (gaussHypergeometricCoeff (-(n : ℂ)) b c)) 0 ⊤ := by
  have hz (k : ℕ) (hk : n < k) : gaussHypergeometricCoeff (-(n : ℂ)) b c k = 0 := by
    simp [gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hk]
  refine ⟨?_, by simp, ?_⟩
  · rw [FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ (n + 1)]
    intro k
    simp [FormalMultilinearSeries.ofScalars, hz (k + (n + 1)) (by omega)]
  · intro z _
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    rw [ordinaryHypergeometric_eq_sum_neg_nat]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hnk : n < k := by simpa using hk
    simp [hz k hnk]

/-- The Gauss equation for a terminating series holds at every complex point. -/
theorem gauss_neg_nat_ode (n : ℕ) (b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (z : ℂ) :
    z * (1 - z) * deriv (deriv (₂F₁ (-(n : ℂ)) b c)) z +
      (c - (-(n : ℂ) + b + 1) * z) * deriv (₂F₁ (-(n : ℂ)) b c) z +
      n * b * ₂F₁ (-(n : ℂ)) b c z = 0 := by
  have h := (hasFPowerSeriesOnBall_gauss_neg_nat n b c).ode_of_recurrence
    (A := 1) (B := -(n : ℂ) + b + 1) (C := -(n : ℂ) * b) (D := c)
    (fun k => by rw [gaussHypergeometricCoeff_recurrence hc]; ring) (z := z) (by simp)
  linear_combination h

/-- The affine substitution used in the Jacobi and Gegenbauer definitions. -/
theorem deriv_half_shift (f : ℂ → ℂ) :
    deriv (fun z => f ((1 - z) / 2)) = fun z => (-1 / 2 : ℂ) * deriv f ((1 - z) / 2) := by
  funext z
  change deriv (fun w => (fun t => f (t / 2)) (1 - w)) z = _
  rw [deriv_comp_const_sub (fun t : ℂ => f (t / 2)) 1 z]
  have he : (fun t : ℂ => f (t / 2)) = fun t => f ((1 / 2) * t) := by
    funext t
    congr 1
    ring
  rw [he, deriv_comp_mul_left]
  simp only [smul_eq_mul, show (1 / 2 : ℂ) * (1 - z) = (1 - z) / 2 by ring]
  ring

/-- The differential equation of the Jacobi polynomials, for `-1 < α.re` (DLMF Table 18.8.1): `(1 -
x ^ 2) * deriv (deriv (jacobiPolynomialP α β n)) x + (β - α - (α + β + 2) * x) * deriv
(jacobiPolynomialP α β n) x + n * (n + α + β + 1) * jacobiPolynomialP α β n x = 0`. -/
@[dlmf 18.8.T1]
theorem jacobi_differential_equation {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (1 - x ^ 2) * deriv (deriv (jacobiPolynomialP α β n)) x +
      (β - α - (α + β + 2) * x) * deriv (jacobiPolynomialP α β n) x +
      n * (n + α + β + 1) * jacobiPolynomialP α β n x = 0 := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have ho := gauss_neg_nat_ode n (n + α + β + 1) hc ((1 - x) / 2)
  have he : jacobiPolynomialP α β n = fun z => pochhammer (α + 1) n / (n.factorial : ℂ) *
      ₂F₁ (-(n : ℂ)) (n + α + β + 1) (α + 1) ((1 - z) / 2) := rfl
  rw [he]
  simp only [deriv_const_mul_field', deriv_half_shift]
  linear_combination (pochhammer (α + 1) n / (n.factorial : ℂ)) * ho

/-- The differential equation of the ultraspherical polynomials, for `-1 / 2 < lam.re` (DLMF Table
18.8.1): `(1 - x ^ 2) * deriv (deriv (ultrasphericalPolynomial lam n)) x - (2 * lam + 1) * x *
deriv (ultrasphericalPolynomial lam n) x + n * (n + 2 * lam) * ultrasphericalPolynomial lam n x
= 0`. -/
@[dlmf 18.8.T1]
theorem ultrasphericalPolynomial_differential_equation {lam : ℂ} (hlam : -1 / 2 < lam.re)
    (n : ℕ) (x : ℂ) :
    (1 - x ^ 2) * deriv (deriv (ultrasphericalPolynomial lam n)) x -
      (2 * lam + 1) * x * deriv (ultrasphericalPolynomial lam n) x + n * (n + 2 * lam) *
          ultrasphericalPolynomial lam n x
          = 0 := by
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith)
  have ho := gauss_neg_nat_ode n (n + 2 * lam) hc ((1 - x) / 2)
  have he : ultrasphericalPolynomial lam n = fun z => pochhammer (2 * lam) n / (n.factorial : ℂ) *
      ₂F₁ (-(n : ℂ)) (n + 2 * lam) (lam + 1 / 2) ((1 - z) / 2) := rfl
  rw [he]
  simp only [deriv_const_mul_field', deriv_half_shift]
  linear_combination (pochhammer (2 * lam) n / (n.factorial : ℂ)) * ho

/-- Legendre's differential equation for the Legendre polynomials (DLMF Table 18.8.1): `(1 - x ^ 2)
* deriv (deriv (legendrePolynomialP n)) x - 2 * x * deriv (legendrePolynomialP n) x + n * (n +
1) * legendrePolynomialP n x = 0`. -/
@[dlmf 18.8.T1]
theorem legendre_differential_equation (n : ℕ) (x : ℂ) :
    (1 - x ^ 2) * deriv (deriv (legendrePolynomialP n)) x -
      2 * x * deriv (legendrePolynomialP n) x + n * (n + 1) * legendrePolynomialP n x = 0 := by
  have h := jacobi_differential_equation (α := 0) (β := 0) (by norm_num) n x
  change (1 - x ^ 2) * deriv (deriv (jacobiPolynomialP 0 0 n)) x -
    2 * x * deriv (jacobiPolynomialP 0 0 n) x + n * (n + 1) * jacobiPolynomialP 0 0 n x = 0
  linear_combination h

/-- The differential equation of the Laguerre polynomials, for `-1 < α.re` (DLMF Table 18.8.1): `x *
deriv (deriv (laguerrePolynomialL α n)) x + (α + 1 - x) * deriv (laguerrePolynomialL α n) x + n
* laguerrePolynomialL α n x = 0`. -/
@[dlmf 18.8.T1]
theorem laguerrePolynomialL_differential_equation {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    x * deriv (deriv (laguerrePolynomialL α n)) x + (α + 1 - x) *
        deriv (laguerrePolynomialL α n) x + n
        * laguerrePolynomialL α n x = 0 := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have ho := (hasFPowerSeriesOnBall_kummerM (a := -(n : ℂ)) hc).ode_of_recurrence
    (A := 0) (B := 1) (C := -(n : ℂ)) (D := α + 1)
    (fun k => by rw [kummerMCoeff_recurrence hc]; ring) (z := x) (by simp)
  have he : laguerrePolynomialL α n = fun z => pochhammer (α + 1) n / (n.factorial : ℂ) *
      kummerM (-(n : ℂ)) (α + 1) z := rfl
  rw [he]
  simp only [deriv_const_mul_field']
  linear_combination (pochhammer (α + 1) n / (n.factorial : ℂ)) * ho

/-- The differential equation of the Hermite polynomials (DLMF Table 18.8.1): `derivative
(derivative (hermitePolynomialH n)) - 2 * X * derivative (hermitePolynomialH n) + C (2 * n : ℤ)
* hermitePolynomialH n = 0`. -/
@[dlmf 18.8.T1]
theorem hermitePolynomialH_differential_equation (n : ℕ) :
    derivative (derivative (hermitePolynomialH n)) - 2 * X * derivative (hermitePolynomialH n) +
      C (2 * n : ℤ) * hermitePolynomialH n = 0 := by
  have hd := congrArg derivative (hermitePolynomialH_succ n)
  rw [hermitePolynomialH_derivative] at hd
  simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X,
    zero_mul, zero_add, mul_one] at hd
  simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at hd ⊢
  linear_combination hd

/-- The differential equation of the probabilists' Hermite polynomials (DLMF Table 18.8.1):
`derivative (derivative (hermite n)) - X * derivative (hermite n) + C (n : ℤ) * hermite n = 0`. -/
@[dlmf 18.8.T1]
theorem hermite_differential_equation (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + C (n : ℤ) *
        hermite n = 0 := by
  have hd := congrArg derivative (hermite_succ n)
  rw [hermite_derivative] at hd
  simp only [derivative_sub, derivative_mul, derivative_X, one_mul] at hd
  simp only [map_add, map_natCast, map_one] at hd ⊢
  linear_combination hd

/-! ### Extension of polynomial identities from the disk `‖(1-x)/2‖ < 1`

The Gauss contiguous relations are available for `‖z‖ < 1`. The classical polynomials are
entire in `x`, so an identity between them proved for `‖(1-x)/2‖ < 1` holds everywhere. -/

/-- The set `‖(1-x)/2‖ < 1` is open. -/
theorem isOpen_half_shift_disk : IsOpen {x : ℂ | ‖(1 - x) / 2‖ < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Jacobi polynomials are entire in `x`. -/
theorem analyticOnNhd_jacobiPolynomialP (α β : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun x => jacobiPolynomialP α β n x) Set.univ := by
  intro x _
  unfold jacobiPolynomialP
  have hf : AnalyticAt ℂ (fun w : ℂ => (1 - w) / 2) x := by fun_prop (disch := norm_num)
  exact analyticAt_const.mul
    (AnalyticAt.comp (f := fun w : ℂ => (1 - w) / 2) (analyticAt_gauss_neg_nat n _ _ _) hf)

/-- Gegenbauer polynomials are entire in `x`. -/
theorem analyticOnNhd_ultrasphericalPolynomial (lam : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun x => ultrasphericalPolynomial lam n x) Set.univ := by
  intro x _
  unfold ultrasphericalPolynomial
  have hf : AnalyticAt ℂ (fun w : ℂ => (1 - w) / 2) x := by fun_prop (disch := norm_num)
  exact analyticAt_const.mul
    (AnalyticAt.comp (f := fun w : ℂ => (1 - w) / 2) (analyticAt_gauss_neg_nat n _ _ _) hf)

/-- Gegenbauer polynomials are analytic in the parameter on the half-plane `-1/2 < Re λ`. -/
theorem analyticOnNhd_ultrasphericalPolynomial_param (n : ℕ) (x : ℂ) :
    AnalyticOnNhd ℂ (fun lam => ultrasphericalPolynomial lam n x) {lam : ℂ | -1 / 2 < lam.re} := by
  intro lam hlam
  have hc : ∀ k : ℕ, lam + 1 / 2 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    have := hlam
    simp only [Set.mem_ofPred_eq] at this
    linarith)
  have heq : (fun lam => ultrasphericalPolynomial lam n x) = fun lam =>
      pochhammer (2 * lam) n / n.factorial *
      ∑ k ∈ Finset.range (n + 1),
        gaussHypergeometricCoeff (-(n : ℂ)) (n + 2 * lam) (lam + 1 / 2) k * ((1 - x) / 2) ^ k := by
    funext lam
    unfold ultrasphericalPolynomial
    rw [ordinaryHypergeometric_eq_sum_neg_nat]
  rw [heq]
  simp only [gaussHypergeometricCoeff]
  have hpoch : ∀ (m : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
      AnalyticAt ℂ (fun lam => pochhammer (f lam) m) lam := fun m f hf =>
    ((Polynomial.differentiable (ascPochhammer ℂ m)).comp hf).analyticAt lam
  refine (hpoch n (fun lam => 2 * lam) (by fun_prop)).div_const.mul ?_
  refine Finset.analyticAt_fun_sum (Finset.range (n + 1)) fun k _ => ?_
  have hne : pochhammer (lam + 1 / 2) k * k.factorial ≠ 0 :=
    mul_ne_zero (pochhammer_ne_zero_of_not_neg_nat hc k) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  exact AnalyticAt.mul
      (AnalyticAt.fun_div (f := fun lam => pochhammer (-(n : ℂ)) k * pochhammer (n + 2 * lam) k)
    (g := fun lam => pochhammer (lam + 1 / 2) k * k.factorial) (x := lam)
    (analyticAt_const.mul (hpoch k (fun lam => n + 2 * lam) (by fun_prop)))
    ((hpoch k (fun lam => lam + 1 / 2) (by fun_prop)).mul analyticAt_const) hne) analyticAt_const

/-- Gegenbauer polynomials are analytic at every point, in `fun_prop` form. -/
@[fun_prop]
theorem analyticAt_ultrasphericalPolynomial (lam : ℂ) (n : ℕ) (x : ℂ) :
    AnalyticAt ℂ (fun x => ultrasphericalPolynomial lam n x) x :=
  analyticOnNhd_ultrasphericalPolynomial lam n x (Set.mem_univ x)

/-- Jacobi polynomials are analytic at every point, in `fun_prop` form. -/
@[fun_prop]
theorem analyticAt_jacobiPolynomialP (α β : ℂ) (n : ℕ) (x : ℂ) :
    AnalyticAt ℂ (fun x => jacobiPolynomialP α β n x) x :=
  analyticOnNhd_jacobiPolynomialP α β n x (Set.mem_univ x)

/-- An identity between entire functions of `x` holds everywhere once it holds for
`‖(1-x)/2‖ < 1`. -/
theorem eq_of_eqOn_half_shift_disk {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) (h : ∀ x : ℂ, ‖(1 - x) / 2‖ < 1 → f x = g x) : f = g :=
  DLMF.Hypergeometric.eq_of_analyticOnNhd_univ_of_eqOn hf hg isOpen_half_shift_disk
    ⟨1, by simp⟩ h

/-- The three-term recurrence of the Jacobi polynomials, for `-1 < α.re` (DLMF 18.9.2): `2 * (n + 2)
* (n + α + β + 2) * (2 * n + α + β + 2) * jacobiPolynomialP α β (n + 2) x = (2 * n + α + β + 3)
* ((2 * n + α + β + 2) * (2 * n + α + β + 4) * x + α ^ 2 - β ^ 2) * jacobiPolynomialP α β (n +
1) x - 2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4) * jacobiPolynomialP α β n x`. -/
@[dlmf 18.9.E2]
theorem jacobi_recurrence {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) * jacobiPolynomialP α β (n + 2) x =
      (2 * n + α + β + 3) * ((2 * n + α + β + 2) * (2 * n + α + β + 4) * x + α ^ 2 - β ^ 2)
          * jacobiPolynomialP α β (n + 1) x -
      2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4) * jacobiPolynomialP α β n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => 2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) *
      jacobiPolynomialP α β (n + 2) x) = fun x =>
      (2 * n + α + β + 3) * ((2 * n + α + β + 2) * (2 * n + α + β + 4) * x + α ^ 2 - β ^ 2) *
        jacobiPolynomialP α β (n + 1) x -
      2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4) * jacobiPolynomialP α β n x := by
    refine eq_of_eqOn_half_shift_disk (by intro x _; fun_prop) (by intro x _; fun_prop) ?_
    intro x hx
    have hrel := DLMF.Hypergeometric.contiguous_antidiagonal (a := -((n : ℂ) + 2))
      (b := (n : ℂ) + 2 + α + β + 1) (c := α + 1) hc hx
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hp2 : pochhammer (α + 1) (n + 2) = pochhammer (α + 1) n * (α + 1 + n) *
        (α + 1 + (n + 1)) := by
      rw [show n + 2 = n + 1 + 1 from rfl, pochhammer_succ, pochhammer_succ]
      push_cast
      ring
    have hf2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hP2 : jacobiPolynomialP α β (n + 2) x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (α + 1) n * (α + 1 + n) * (α + 1 + (n + 1)) *
          ₂F₁ (-((n : ℂ) + 2)) ((n : ℂ) + 2 + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [hp2, hf2]
      push_cast
      field_simp
    have hP1 : jacobiPolynomialP α β (n + 1) x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (α + 1) n * (α + 1 + n) * (n + 2) *
          ₂F₁ (-((n : ℂ) + 1)) ((n : ℂ) + 1 + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      rw [pochhammer_succ, Nat.factorial_succ]
      push_cast
      field_simp
    have hP0 : jacobiPolynomialP α β n x * ((n + 2) * (n + 1) * n.factorial) =
        pochhammer (α + 1) n * ((n + 2) * (n + 1)) *
          ₂F₁ (-(n : ℂ)) ((n : ℂ) + α + β + 1) (α + 1) ((1 - x) / 2) := by
      unfold jacobiPolynomialP
      field_simp
    have hM : ((n : ℂ) + 2) * (n + 1) * n.factorial ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hn2 hn1) hf
    apply mul_right_cancel₀ hM
    rw [show -((n : ℂ) + 2) + 1 = -((n : ℂ) + 1) by ring,
      show (n : ℂ) + 2 + α + β + 1 - 1 = (n : ℂ) + 1 + α + β + 1 by ring,
      show -((n : ℂ) + 2) + 2 = -(n : ℂ) by ring,
      show (n : ℂ) + 2 + α + β + 1 - 2 = (n : ℂ) + α + β + 1 by ring] at hrel
    linear_combination (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2)) * hP2 -
      ((2 * n + α + β + 3) * ((2 * n + α + β + 2) * (2 * n + α + β + 4) * x + α ^ 2 - β ^ 2)) *
        hP1 +
      (2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4)) * hP0 + (pochhammer (α + 1) n) * hrel
  exact congrFun key x

/-- The three-term recurrence of the ultraspherical polynomials, for `-1 / 2 < lam.re` (DLMF Table
18.9.1): `(n + 2 : ℂ) * ultrasphericalPolynomial lam (n + 2) x = 2 * (n + lam + 1) * x *
ultrasphericalPolynomial lam (n + 1) x - (n + 2 * lam) * ultrasphericalPolynomial lam n x`. -/
@[dlmf 18.9.T1]
theorem ultrasphericalPolynomial_recurrence {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) (x : ℂ) :
    (n + 2 : ℂ) * ultrasphericalPolynomial lam (n + 2) x =
      2 * (n + lam + 1) * x * ultrasphericalPolynomial lam (n + 1) x - (n + 2 * lam)
          * ultrasphericalPolynomial lam n x := by
  -- the case `0 < Re λ`, from the normalized recurrence
  have hpos : ∀ μ : ℂ, 0 < μ.re → (n + 2 : ℂ) * ultrasphericalPolynomial μ (n + 2) x =
      2 * (n + μ + 1) * x * ultrasphericalPolynomial μ (n + 1) x - (n + 2 * μ) *
          ultrasphericalPolynomial μ n x := by
    intro μ hμ
    have h := ultrasphericalPolynomial_normalized_recurrence hμ n x
    have h1 : ∀ m : ℕ, ultrasphericalPolynomial μ m 1 = pochhammer (2 * μ) m / m.factorial := by
      intro m
      unfold ultrasphericalPolynomial
      simp
    have h2μ : ∀ k : ℕ, 2 * μ ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith)
    have hA : pochhammer (2 * μ) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat h2μ n
    have hB : 2 * μ + n ≠ 0 := by simpa only [ne_eq, eq_neg_iff_add_eq_zero] using h2μ n
    have hC : 2 * μ + (n + 1 : ℕ) ≠ 0 := by
      simpa only [ne_eq, eq_neg_iff_add_eq_zero] using h2μ (n + 1)
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hn2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    rw [h1, h1, h1, pochhammer_succ (2 * μ) (n + 1), pochhammer_succ (2 * μ) n, Nat.factorial_succ,
      Nat.factorial_succ] at h
    push_cast at h hC ⊢
    field_simp at h
    apply mul_left_cancel₀ hC
    linear_combination h
  -- continuation in the parameter over the half-plane `-1/2 < Re λ`
  have hU : IsOpen {μ : ℂ | -1 / 2 < μ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {μ : ℂ | -1 / 2 < μ.re} :=
    (convex_halfSpace_re_gt (-1 / 2)).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun μ => (n + 2 : ℂ) * ultrasphericalPolynomial μ (n + 2) x)
      {μ : ℂ | -1 / 2 < μ.re} :=
    analyticOnNhd_const.mul (analyticOnNhd_ultrasphericalPolynomial_param (n + 2) x)
  have hg : AnalyticOnNhd ℂ (fun μ => 2 * (n + μ + 1) * x * ultrasphericalPolynomial μ (n + 1) x -
      (n + 2 * μ) * ultrasphericalPolynomial μ n x) {μ : ℂ | -1 / 2 < μ.re} :=
    (((analyticOnNhd_const.mul ((analyticOnNhd_const.add analyticOnNhd_id).add
      analyticOnNhd_const)).mul analyticOnNhd_const).mul
        (analyticOnNhd_ultrasphericalPolynomial_param (n + 1) x)).sub
      ((analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).mul
        (analyticOnNhd_ultrasphericalPolynomial_param n x))
  have hev : (fun μ => (n + 2 : ℂ) * ultrasphericalPolynomial μ (n + 2) x) =ᶠ[𝓝 (1 : ℂ)]
      fun μ => 2 * (n + μ + 1) * x * ultrasphericalPolynomial μ (n + 1) x - (n + 2 * μ)
          * ultrasphericalPolynomial μ n x := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by simp)] with μ hμ
    exact hpos μ hμ
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hconn
    (show (1 : ℂ) ∈ {μ : ℂ | -1 / 2 < μ.re} by simp; norm_num) hev hlam

/-- The three-term recurrence of the Laguerre polynomials, for `-1 < α.re` (DLMF Table 18.9.1): `(n
+ 2 : ℂ) * laguerrePolynomialL α (n + 2) x = (2 * n + α + 3 - x) * laguerrePolynomialL α (n + 1)
x - (n + α + 1) * laguerrePolynomialL α n x`. -/
@[dlmf 18.9.T1]
theorem laguerrePolynomialL_recurrence {α : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (n + 2 : ℂ) * laguerrePolynomialL α (n + 2) x =
      (2 * n + α + 3 - x) * laguerrePolynomialL α (n + 1) x - (n + α + 1) *
          laguerrePolynomialL α n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hM := DLMF.Confluent.kummerM_contiguous_a (a := -((n + 1 : ℕ) : ℂ)) hc (z := x)
  rw [show -((n + 1 : ℕ) : ℂ) - 1 = -((n + 2 : ℕ) : ℂ) by push_cast; ring,
    show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at hM
  have hQ : pochhammer (α + 1) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  simp only [laguerrePolynomialL]
  rw [pochhammer_succ (α + 1) (n + 1), pochhammer_succ (α + 1) n, Nat.factorial_succ (n + 1),
    Nat.factorial_succ n]
  push_cast at hM ⊢
  field_simp
  linear_combination ((n : ℂ) + 2) * (α + 1 + n) * hM

/-- The three-term recurrence of the Hermite polynomials (DLMF Table 18.9.1): `hermitePolynomialH (n
+ 2) = 2 * X * hermitePolynomialH (n + 1) - C (2 * (n + 1) : ℤ) * hermitePolynomialH n`. -/
@[dlmf 18.9.T1]
theorem hermitePolynomialH_recurrence (n : ℕ) :
    hermitePolynomialH (n + 2) = 2 * X * hermitePolynomialH (n + 1) - C (2 * (n + 1) : ℤ) *
        hermitePolynomialH n := by
  rw [hermitePolynomialH_succ (n + 1), hermitePolynomialH_derivative]

/-- The three-term recurrence of the probabilists' Hermite polynomials (DLMF Table 18.9.1): `hermite
(n + 2) = X * hermite (n + 1) - C (n + 1 : ℤ) * hermite n`. -/
@[dlmf 18.9.T1]
theorem hermite_recurrence (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - C (n + 1 : ℤ) * hermite n := by
  rw [hermite_succ (n + 1), hermite_derivative]

/-- Contiguous relation for the difference of Jacobi polynomials with shifted parameters, for `0 <
α.re` (DLMF 18.9.3): `jacobiPolynomialP α (β - 1) (n + 1) x - jacobiPolynomialP (α - 1) β (n +
1) x = jacobiPolynomialP α β n x`. -/
@[dlmf 18.9.E3]
theorem jacobi_contiguous_sub {α β : ℂ} (hα : 0 < α.re) (n : ℕ) (x : ℂ) :
    jacobiPolynomialP α (β - 1) (n + 1) x - jacobiPolynomialP (α - 1) β (n + 1) x =
        jacobiPolynomialP α β n x := by
  have hcα : ∀ k : ℕ, α ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos hα
  have key : (fun x : ℂ => jacobiPolynomialP α (β - 1) (n + 1) x -
      jacobiPolynomialP (α - 1) β (n + 1) x) =
      fun x => jacobiPolynomialP α β n x := by
    refine eq_of_eqOn_half_shift_disk ?_ ?_ ?_
    · exact (analyticOnNhd_jacobiPolynomialP _ _ _).sub (analyticOnNhd_jacobiPolynomialP _ _ _)
    · exact analyticOnNhd_jacobiPolynomialP _ _ _
    intro x hx
    have hcc := contiguous_c (a := -((n + 1 : ℕ) : ℂ)) (b := n + α + β + 1) (c := α) hcα hx
    rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at hcc
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    unfold jacobiPolynomialP
    rw [show ((n + 1 : ℕ) : ℂ) + α + (β - 1) + 1 = n + α + β + 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) + (α - 1) + β + 1 = n + α + β + 1 by push_cast; ring,
      show α - 1 + 1 = α by ring, pochhammer_succ_left α n, pochhammer_succ (α + 1) n,
                              Nat.factorial_succ]
    push_cast at hcc ⊢
    field_simp
    linear_combination (-(pochhammer (α + 1) n)) * hcc
  exact congrFun key x

/-- Contiguous relation for Jacobi polynomials with each parameter raised, for `-1 < α.re` (DLMF
18.9.4): `(1 - x) * jacobiPolynomialP (α + 1) β n x + (1 + x) * jacobiPolynomialP α (β + 1) n x
= 2 * jacobiPolynomialP α β n x`. -/
@[dlmf 18.9.E4]
theorem jacobi_contiguous_add {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (1 - x) * jacobiPolynomialP (α + 1) β n x + (1 + x) * jacobiPolynomialP α (β + 1) n x = 2
        * jacobiPolynomialP α β n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hc0 : α + 1 ≠ 0 := by simpa using hc 0
  have key : (fun x : ℂ => (1 - x) * jacobiPolynomialP (α + 1) β n x + (1 + x)
      * jacobiPolynomialP α (β + 1) n x) =
      fun x => 2 * jacobiPolynomialP α β n x := by
    refine eq_of_eqOn_half_shift_disk ?_ ?_ ?_
    · exact ((analyticOnNhd_const.sub analyticOnNhd_id).mul
          (analyticOnNhd_jacobiPolynomialP _ _ _)).add
        ((analyticOnNhd_const.add analyticOnNhd_id).mul (analyticOnNhd_jacobiPolynomialP _ _ _))
    · exact analyticOnNhd_const.mul (analyticOnNhd_jacobiPolynomialP _ _ _)
    intro x hx
    have hsb := contiguous_shift_b (a := -(n : ℂ)) (b := n + α + β + 1) (c := α + 1) hc hx
    have hcc := contiguous_c (a := -(n : ℂ)) (b := n + α + β + 1 + 1) (c := α + 1) hc hx
    have hp : (α + 1) * pochhammer (α + 1 + 1) n = pochhammer (α + 1) n * (α + 1 + n) := by
      rw [← pochhammer_succ_left, pochhammer_succ]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    unfold jacobiPolynomialP
    rw [show (n : ℂ) + (α + 1) + β + 1 = n + α + β + 1 + 1 by ring,
      show (n : ℂ) + α + (β + 1) + 1 = n + α + β + 1 + 1 by ring]
    field_simp
    apply mul_left_cancel₀ hc0
    linear_combination (-2 * pochhammer (α + 1) n * ((1 - x) / 2)) * hcc -
        (2 * pochhammer (α + 1) n) * hsb +
      ((1 - x) * ₂F₁ (-(n : ℂ)) (n + α + β + 1 + 1) (α + 1 + 1) ((1 - x) / 2)) * hp
  exact congrFun key x

/-- Contiguous relation expressing `P_{n+1}^{(α, β)}` through polynomials with `β` raised, for `-1 <
α.re` (DLMF 18.9.5): `(2 * n + α + β + 3) * jacobiPolynomialP α β (n + 1) x = (n + α + β + 2) *
jacobiPolynomialP α (β + 1) (n + 1) x + (n + α + 1) * jacobiPolynomialP α (β + 1) n x`. -/
@[dlmf 18.9.E5]
theorem jacobi_raise_beta {α β : ℂ} (hα : -1 < α.re) (n : ℕ) (x : ℂ) :
    (2 * n + α + β + 3) * jacobiPolynomialP α β (n + 1) x =
      (n + α + β + 2) * jacobiPolynomialP α (β + 1) (n + 1) x + (n + α + 1)
          * jacobiPolynomialP α (β + 1) n x := by
  have hc : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have key : (fun x : ℂ => (2 * n + α + β + 3) * jacobiPolynomialP α β (n + 1) x) =
      fun x => (n + α + β + 2) * jacobiPolynomialP α (β + 1) (n + 1) x +
        (n + α + 1) * jacobiPolynomialP α (β + 1) n x := by
    refine eq_of_eqOn_half_shift_disk ?_ ?_ ?_
    · exact analyticOnNhd_const.mul (analyticOnNhd_jacobiPolynomialP _ _ _)
    · exact (analyticOnNhd_const.mul (analyticOnNhd_jacobiPolynomialP _ _ _)).add
        (analyticOnNhd_const.mul (analyticOnNhd_jacobiPolynomialP _ _ _))
    intro x hx
    have hab := DLMF.Hypergeometric.contiguous_ab (a := -((n + 1 : ℕ) : ℂ))
        (b := (n + 1 : ℕ) + α + β + 1)
      (c := α + 1) hc hx
    rw [show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring] at hab
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    unfold jacobiPolynomialP
    rw [show ((n + 1 : ℕ) : ℂ) + α + (β + 1) + 1 = (n + 1 : ℕ) + α + β + 1 + 1 by ring,
      show (n : ℂ) + α + (β + 1) + 1 = (n + 1 : ℕ) + α + β + 1 by push_cast; ring,
      pochhammer_succ (α + 1) n, Nat.factorial_succ]
    push_cast at hab ⊢
    field_simp
    linear_combination (pochhammer (α + 1) n * (α + 1 + n)) * hab
  exact congrFun key x

end DLMF.OrthogonalPolynomials
end
end
