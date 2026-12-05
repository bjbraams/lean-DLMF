/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Gamma.Pochhammer
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Hypergeometric.Basic.GaussCoefficients
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Topics in orthogonal polynomials (AAR Chapter 7)

Connection coefficients of Jacobi polynomials, Turán's inequalities, Vietoris's inequality,
positivity of Cesàro sums of ultraspherical polynomials, and Apéry's theorem on the
irrationality of `ζ(3)`.

## Main definitions

* `jacobiInverseCoeff`: inverse triangular Jacobi coefficients for powers of `(1-x)/2`.

## Main results

* `jacobi_monomial_inverse`: powers of `(1-x)/2` in the Jacobi basis, including
  `α + β = -1`.
* `jacobiPolynomialP_connection`: connection coefficients of Jacobi polynomials (AAR Lemma 7.1.1,
  DLMF §18.18(iv)).
* `ultrasphericalPolynomial_normalized_recurrence`, `legendrePolynomialP_recurrence`: three-term
  recurrences, DLMF Table 18.9.1.
* `turan_ultrasphericalPolynomial`, `turan_legendre`: Turán's inequalities DLMF 18.14.11 and
  18.14.10.
* `legendrePolynomialP_eq_normalized_ultrasphericalPolynomial`: DLMF 18.7.9.
* `vietoris_inequality`: Vietoris's inequality (AAR §7.3).
* `ultrasphericalPolynomial_cesaro_nonneg`: positivity of Cesàro sums of ultraspherical polynomials
  (AAR Corollary 7.6.4).
* `irrational_riemannZeta_three`: Apéry's theorem (AAR §7.7).

## Implementation notes

The Jacobi connection formula uses finite Pochhammer inversion; its regular head term keeps
the case `α + β = -1`.
-/

public section

namespace DLMF.OrthogonalPolynomials

section CesaroBinomial

open Finset PowerSeries
open scoped PowerSeries

/-- The coefficients of `(1 - X) F` above the constant term. -/
private theorem coeff_one_sub_X_mul (F : ℝ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * F) = coeff (n + 1) F - coeff n F := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

/-- The constant coefficient of `(1 - X) F`. -/
private theorem coeff_zero_one_sub_X_mul (F : ℝ⟦X⟧) : coeff 0 ((1 - X) * F) = coeff 0 F := by
  simp [sub_mul]

/-- The coefficients of `(1 - a X + X²) F` from degree two on. -/
private theorem coeff_quad_mul (a : ℝ) (F : ℝ⟦X⟧) (n : ℕ) :
    coeff (n + 2) ((1 - C a * X + X ^ 2) * F) =
      coeff (n + 2) F - a * coeff (n + 1) F + coeff n F := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]

/-- The linear coefficient of `(1 - a X + X²) F`. -/
private theorem coeff_one_quad_mul (a : ℝ) (F : ℝ⟦X⟧) :
    coeff 1 ((1 - C a * X + X ^ 2) * F) = coeff 1 F - a * coeff 0 F := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, add_zero]

/-- The constant coefficient of `(1 - a X + X²) F`. -/
private theorem coeff_zero_quad_mul (a : ℝ) (F : ℝ⟦X⟧) :
    coeff 0 ((1 - C a * X + X ^ 2) * F) = coeff 0 F := by
  simp [add_mul, sub_mul, pow_two, mul_assoc]

/-- The cosine sequence satisfies the Chebyshev recurrence. -/
private theorem cos_succ_succ_mul (θ : ℝ) (n : ℕ) :
    Real.cos ((n + 2 : ℕ) * θ) = 2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) -
      Real.cos (n * θ) := by
  have h1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
  have h2 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring


/-- The coefficient `(a)_k / k!` of `(1 - X)^(-a)`. -/
private noncomputable def binomSeriesCoeff (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

/-- The constant coefficient `(a)_0 / 0! = 1`. -/
private theorem binomSeriesCoeff_zero (a : ℝ) : binomSeriesCoeff a 0 = 1 := by
  simp [binomSeriesCoeff]

/-- Pascal's rule for `(a)_k / k!`. -/
private theorem binomSeriesCoeff_succ_sub (a : ℝ) (k : ℕ) :
    binomSeriesCoeff (a + 1) (k + 1) - binomSeriesCoeff (a + 1) k = binomSeriesCoeff a (k + 1) := by
  have h1 : (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
  simp only [binomSeriesCoeff]
  rw [h1, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The absorption rule `(k + 1) (a)_{k+1}/(k+1)! = (a + k) (a)_k / k!`. -/
private theorem succ_mul_binomSeriesCoeff (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * binomSeriesCoeff a (k + 1) = (a + k) * binomSeriesCoeff a k := by
  simp only [binomSeriesCoeff]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(1 - X) · mk (a+1)-coefficients = mk a-coefficients`. -/
private theorem one_sub_X_mul_binomSeries (a : ℝ) :
    (1 - X) * mk (binomSeriesCoeff (a + 1)) = mk (binomSeriesCoeff a) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_one_sub_X_mul]; simp [binomSeriesCoeff_zero]
  · rw [coeff_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, binomSeriesCoeff_succ_sub]


/-- The series of `2 + 2 cos((j+1)θ)`, the derivative of `-log((1-X)²(1-2cos θ X+X²))`. -/
private theorem logDeriv_series_mul (θ : ℝ) :
    (1 - X) * (1 - 2 * C (Real.cos θ) * X + X ^ 2) *
        mk (fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)) =
      2 * (1 - 2 * C (Real.cos θ) * X + X ^ 2) + 2 * ((C (Real.cos θ) - X) * (1 - X)) := by
  have hE : (1 - 2 * C (Real.cos θ) * X + X ^ 2 : ℝ⟦X⟧) = 1 - C (2 * Real.cos θ) * X + X ^ 2 := by
    rw [map_mul, map_ofNat]
  have h1 : (1 - X) * mk (fun _ : ℕ => (1 : ℝ)) = 1 := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_one_sub_X_mul]; simp
    · rw [coeff_one_sub_X_mul]; simp
  have h2 : (1 - C (2 * Real.cos θ) * X + X ^ 2) * mk (fun j : ℕ => Real.cos ((j + 1 : ℕ) * θ)) =
      C (Real.cos θ) - X := by
    ext n
    rcases n with _ | _ | n
    · rw [coeff_zero_quad_mul]; simp
    · rw [coeff_one_quad_mul]; simp
      rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.cos_two_mul]; ring
    · rw [coeff_quad_mul]
      simp only [coeff_mk, map_sub, coeff_C, coeff_X, show n + 2 ≠ 0 by omega,
        show n + 2 ≠ 1 by omega, ↓reduceIte, sub_zero]
      have := cos_succ_succ_mul θ (n + 1)
      push_cast at this ⊢
      rw [show (n : ℝ) + 2 + 1 = n + 1 + 2 by ring]
      linear_combination this
  have hmk : mk (fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)) =
      2 * mk (fun _ : ℕ => (1 : ℝ)) + 2 * mk (fun j : ℕ => Real.cos ((j + 1 : ℕ) * θ)) := by
    ext n
    simp only [coeff_mk, map_add]
    rw [show (2 : ℝ⟦X⟧) = C 2 by rw [map_ofNat], coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk]
    ring
  rw [hE, hmk]
  linear_combination (2 * (1 - C (2 * Real.cos θ) * X + X ^ 2)) * h1 + (2 * (1 - X)) * h2


/-- The Gegenbauer recurrence as a differential equation for the generating series:
`(1 - 2xX + X²) Q' = 2ν (x - X) Q`. -/
private theorem gegenbauer_series_deriv {ν x : ℝ} (Cg : ℕ → ℝ) (h0 : Cg 0 = 1)
    (h1 : Cg 1 = 2 * ν * x)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * x * Cg (n + 1) - (n + 2 * ν) * Cg n) :
    (1 - 2 * C x * X + X ^ 2) * d⁄dX (mk Cg) = 2 * C ν * ((C x - X) * mk Cg) := by
  have hlin (m : ℕ) : coeff (m + 1) ((C x - X) * mk Cg) = x * Cg (m + 1) - Cg m := by
    rw [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk]
  have hlin0 : coeff 0 ((C x - X) * mk Cg) = x * Cg 0 := by
    rw [sub_mul, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_mk, sub_zero]
  rw [show (2 : ℝ⟦X⟧) * C x = C (2 * x) by rw [map_mul, map_ofNat],
    show (2 : ℝ⟦X⟧) * C ν = C (2 * ν) by rw [map_mul, map_ofNat]]
  ext m
  rw [coeff_C_mul]
  rcases m with _ | _ | m
  · rw [coeff_zero_quad_mul, coeff_derivative, hlin0, coeff_mk, h1, h0]
    ring
  · rw [coeff_one_quad_mul, coeff_derivative, coeff_derivative, hlin, coeff_mk, coeff_mk]
    have := hrec 0
    push_cast at this ⊢
    linear_combination this
  · rw [coeff_quad_mul, coeff_derivative, coeff_derivative, coeff_derivative, hlin, coeff_mk,
      coeff_mk, coeff_mk]
    have := hrec (m + 1)
    push_cast at this ⊢
    linear_combination this

/-- The binomial series `(1 - X)^(-a)` satisfies `(1 - X) P' = a P`. -/
private theorem binomSeries_deriv (a : ℝ) :
    (1 - X) * d⁄dX (mk (binomSeriesCoeff a)) = C a * mk (binomSeriesCoeff a) := by
  ext m
  rw [coeff_C_mul]
  rcases m with _ | m
  · rw [coeff_zero_one_sub_X_mul, coeff_derivative, coeff_mk, coeff_mk]
    have := succ_mul_binomSeriesCoeff a 0
    simp only [zero_add, Nat.cast_zero, add_zero, one_mul] at this ⊢
    linarith
  · rw [coeff_one_sub_X_mul, coeff_derivative, coeff_derivative]
    simp only [coeff_mk]
    have h1 := succ_mul_binomSeriesCoeff a (m + 1)
    push_cast at h1 ⊢
    linear_combination h1

/-- AAR Lemma 7.6.3 in coefficient form: `(1 - X)^(-2ν) Σ C_k X^k` has nonnegative coefficients,
because it satisfies `F' = ν S F` with `S = Σ (2 + 2 cos((j+1)θ)) X^j`. -/
private theorem coeff_binomSeries_mul_gegenbauer_nonneg {ν θ : ℝ} (hν : 0 < ν) (Cg : ℕ → ℝ)
    (h0 : Cg 0 = 1) (h1 : Cg 1 = 2 * ν * Real.cos θ)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * Real.cos θ * Cg (n + 1) - (n + 2 * ν) * Cg n) (m : ℕ) :
    0 ≤ coeff m (mk (binomSeriesCoeff (2 * ν)) * mk Cg) := by
  set E : ℝ⟦X⟧ := 1 - 2 * C (Real.cos θ) * X + X ^ 2
  set S : ℝ⟦X⟧ := mk fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)
  set F : ℝ⟦X⟧ := mk (binomSeriesCoeff (2 * ν)) * mk Cg
  have hQ := gegenbauer_series_deriv Cg h0 h1 hrec
  have hP0 := binomSeries_deriv (2 * ν)
  rw [map_mul, map_ofNat] at hP0
  have hS : (1 - X) * E * S = 2 * E + 2 * ((C (Real.cos θ) - X) * (1 - X)) :=
    logDeriv_series_mul θ
  have hD : (1 - X) * E ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [E] at this
  have hF' : d⁄dX F = C ν * (S * F) := by
    refine mul_left_cancel₀ hD ?_
    simp only [F, Derivation.leibniz, smul_eq_mul]
    linear_combination (E * mk Cg) * hP0 + ((1 - X) * mk (binomSeriesCoeff (2 * ν))) * hQ -
      (C ν * mk (binomSeriesCoeff (2 * ν)) * mk Cg) * hS
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [F, coeff_mul, h0, binomSeriesCoeff_zero]
    · have hc := congrArg (coeff m) hF'
      rw [coeff_derivative, coeff_C_mul, coeff_mul m S F] at hc
      have hs : 0 ≤ ∑ p ∈ Finset.antidiagonal m, coeff p.1 S * coeff p.2 F :=
        Finset.sum_nonneg fun p hp => by
          have hp2 : p.2 < m + 1 := by
            have := Finset.mem_antidiagonal.mp hp; omega
          refine mul_nonneg ?_ (ih _ hp2)
          simp only [S, coeff_mk]
          nlinarith [Real.neg_one_le_cos (((p.1 + 1 : ℕ) : ℝ) * θ)]
      nlinarith [mul_nonneg hν.le hs, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- AAR Corollary 7.6.4 in abstract form. -/
private theorem binomial_gegenbauer_sum_nonneg_of_recurrence {ν θ : ℝ} (hν : 0 < ν) (Cg : ℕ → ℝ)
    (h0 : Cg 0 = 1) (h1 : Cg 1 = 2 * ν * Real.cos θ)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * Real.cos θ * Cg (n + 1) - (n + 2 * ν) * Cg n) (n : ℕ) :
    0 ≤ ∑ k ∈ range (n + 1), binomSeriesCoeff (2 * ν) (n - k) * Cg k := by
  have hc := coeff_binomSeries_mul_gegenbauer_nonneg hν Cg h0 h1 hrec n
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk Cg) * coeff j (mk (binomSeriesCoeff (2 * ν))))] at hc
  convert hc using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeff_mk]
  ring

end CesaroBinomial

end DLMF.OrthogonalPolynomials

open Complex Polynomial
open scoped Real Nat
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The pole-free head form of the finite very-well-poised cancellation. -/
theorem sum_choose_weighted_recip_pochhammer_tail {a : ℂ} (ha : -1 < a.re) (N : ℕ) :
    1 / pochhammer (a + 1) (N + 1) +
      ∑ k ∈ Finset.range (N + 1), (-1 : ℂ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℂ) *
        (a + 2 * (k + 1)) / pochhammer (a + (k + 1)) (N + 2) = 0 := by
  let g : ℕ → ℂ := fun k => (-1) ^ k * (N.choose k : ℂ) / pochhammer (a + k + 1) (N + 1)
  have hterm (k : ℕ) : (-1 : ℂ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℂ) * (a + 2 * (k + 1)) /
      pochhammer (a + (k + 1)) (N + 2) = g (k + 1) - g k := by
    have h1 : pochhammer (a + (k + 1)) (N + 2) =
        (a + (k + 1)) * pochhammer (a + (k + 1) + 1) (N + 1) := pochhammer_succ_left _ _
    have h2 : pochhammer (a + k + 1) (N + 2) =
        pochhammer (a + k + 1) (N + 1) * (a + k + 1 + (N + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using pochhammer_succ (a + k + 1) (N + 1)
    have hc : ((N + 1).choose (k + 1) : ℂ) * (k + 1) = (N + 1) * (N.choose k : ℂ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
    have hB : 1 / pochhammer (a + (k + 1) + 1) (N + 1) =
        (a + (k + 1)) / pochhammer (a + (k + 1)) (N + 2) := by
      rw [h1]
      have he : a + (k + 1) ≠ 0 := by intro he; have := congrArg re he; simp at this;
                                      linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp
    have hC : 1 / pochhammer (a + (k + 1)) (N + 1) =
        (a + k + 1 + (N + 1)) / pochhammer (a + (k + 1)) (N + 2) := by
      rw [show a + (k + 1) = a + k + 1 by ring, h2]
      have he : a + k + 1 + (N + 1) ≠ 0 := by
        intro he; have := congrArg re he; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
      field_simp
    dsimp [g]
    simp only [Nat.cast_add, Nat.cast_one] at hc ⊢
    rw [show a + k + 1 = a + (k + 1) by ring]
    simp only [one_div] at hB hC
    simp only [div_eq_mul_inv]
    rw [hB, hC,
      Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    rw [Nat.choose_succ_succ, Nat.cast_add] at hc
    have hA : pochhammer (a + (k + 1 : ℕ)) (N + 2) ≠ 0 :=
      pochhammer_ne_zero_of_not_neg_nat
          (Complex.ne_neg_natCast_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])) _
    simp only [Nat.cast_add, Nat.cast_one] at hA
    field_simp
    linear_combination -hc
  simp_rw [hterm]
  -- Mathlib’s finite telescoping identity evaluates the regularized head-and-tail sum.
  rw [Finset.sum_range_sub]
  simp [g]

/-- The finite very-well-poised cancellation underlying polynomial basis inversion. -/
theorem sum_choose_weighted_recip_pochhammer {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 2), (-1 : ℂ) ^ k * ((N + 1).choose k : ℂ) * (a + 2 * k) /
      pochhammer (a + k) (N + 2) = 0 := by
  have hh := sum_choose_weighted_recip_pochhammer_tail (by linarith : -1 < a.re) N
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  have hz : a / pochhammer a (N + 2) = 1 / pochhammer (a + 1) (N + 1) := by
    rw [pochhammer_succ_left]
    field_simp
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_zero, add_zero] at hh ⊢
  rw [hz]
  linear_combination hh

/-- Regroup a finite triangular double sum by total degree. -/
theorem sum_triangle_by_total_degree (F : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N - k + 1), F k j =
      ∑ r ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (r + 1), F k (r - k) := by
  induction N generalizing F with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih (fun k j => F (k + 1) j)]
    conv_rhs => rw [Finset.sum_range_succ']
    have hh (r : ℕ) : (∑ k ∈ Finset.range (r + 1 + 1), F k (r + 1 - k)) =
        (∑ k ∈ Finset.range (r + 1), F (k + 1) (r - k)) + F 0 (r + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (f := F 0)]
    simp only [Nat.zero_sub]
    have hz : (∑ k ∈ Finset.range 1, F k 0) = F 0 0 := by norm_num
    rw [hz]
    ring

/-- Include the degree-zero value of the finite cancellation. -/
theorem sum_choose_weighted_recip_pochhammer_eq {a : ℂ} (ha : 0 < a.re) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ k * (r.choose k : ℂ) * (a + 2 * k) /
      pochhammer (a + k) (r + 1) = if r = 0 then 1 else 0 := by
  cases r with
  | zero =>
    have ha0 : a ≠ 0 := by intro he; simp [he] at ha
    simp [pochhammer_one, ha0]
  | succ r => simpa using sum_choose_weighted_recip_pochhammer ha r

/-- Finite triangular Pochhammer inversion, including the exceptional zero base. -/
theorem sum_choose_recip_pochhammer {a : ℂ} (ha : -1 < a.re) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ k * (r.choose k : ℂ) /
      (pochhammer (a + k) k * pochhammer (a + 2 * k + 1) (r - k)) = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [pochhammer_zero]
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, pow_zero, Nat.choose_zero_right,
      one_mul, mul_zero, add_zero, pochhammer_zero, Nat.sub_zero]
    have ht (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
        (-1 : ℂ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℂ) /
          (pochhammer (a + (k + 1)) (k + 1) * pochhammer (a + 2 * (k + 1) + 1) (N + 1 - (k + 1))) =
        (-1 : ℂ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℂ) * (a + 2 * (k + 1)) /
          pochhammer (a + (k + 1)) (N + 2) := by
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hd : pochhammer (a + (k + 1)) (N + 2) =
          pochhammer (a + (k + 1)) (k + 1) * (a + 2 * (k + 1)) *
            pochhammer (a + 2 * (k + 1) + 1) (N - k) := by
        have hh := pochhammer_add (a + (k + 1)) (k + 1) (N - k + 1)
        rw [show k + 1 + (N - k + 1) = N + 2 by omega,
          show a + (k + 1) + (k + 1 : ℕ) = a + 2 * (k + 1) by push_cast; ring,
          pochhammer_succ_left (a + 2 * (k + 1)) (N - k)] at hh
        simpa only [mul_assoc] using hh
      have hz : a + 2 * (k + 1) ≠ 0 := by
        intro he; have hh := congrArg Complex.re he; simp at hh
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hd, show N + 1 - (k + 1) = N - k by omega]
      have hp1 : pochhammer (a + (k + 1)) (k + 1) ≠ 0 :=
        pochhammer_ne_zero_of_not_neg_nat
            (Complex.ne_neg_natCast_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])) _
      have hp2 : pochhammer (a + 2 * (k + 1) + 1) (N - k) ≠ 0 :=
        pochhammer_ne_zero_of_not_neg_nat
            (Complex.ne_neg_natCast_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])) _
      simp only [mul_comm] at hp1 hp2 hz ⊢
      field_simp [hp1, hp2, hz]
    rw [Finset.sum_congr rfl ht]
    simpa [add_comm] using sum_choose_weighted_recip_pochhammer_tail ha N

/-- Inverse triangular Jacobi coefficients for powers of `(1-x)/2`. -/
@[expose]
noncomputable def jacobiInverseCoeff (α β : ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ k * (n.factorial : ℂ) / (n - k).factorial * pochhammer (α + k + 1) (n - k) /
    (pochhammer (α + β + k + 1) k * pochhammer (α + β + 2 * k + 2) (n - k))

/-- `jacobiInverseCoeff` unfolds to its defining formula. -/
theorem jacobiInverseCoeff_def (α β : ℂ) (n k : ℕ) :
    jacobiInverseCoeff α β n k =
      (-1) ^ k * (n.factorial : ℂ) / (n - k).factorial * pochhammer (α + k + 1) (n - k) /
          (pochhammer (α + β + k + 1) k * pochhammer (α + β + 2 * k + 2) (n - k)) := rfl

/-- Regularity of the triangular Jacobi leading factors on the classical parameter range. -/
theorem jacobi_leading_pochhammer_ne_zero {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) (k : ℕ) :
    pochhammer (α + β + k + 1) k ≠ 0 := by
  cases k with
  | zero => simp [pochhammer_zero]
  | succ k =>
    apply pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos ?_)
    simp only [add_re, natCast_re, one_re, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]

set_option maxHeartbeats 800000 in
/-- Multiplication of the two triangular coefficient matrices reduces to a finite inversion sum. -/
theorem jacobiInverseCoeff_mul_gaussCoeff {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (n j t : ℕ) (ht : j + t ≤ n) :
    jacobiInverseCoeff α β n (j + t) * (pochhammer (α + 1) (j + t) / (j + t).factorial *
      gaussHypergeometricCoeff (-((j + t : ℕ) : ℂ)) ((j + t : ℕ) + α + β + 1) (α + 1) j) =
      (n.choose j : ℂ) * pochhammer (α + j + 1) (n - j) *
        ((-1 : ℂ) ^ t * ((n - j).choose t : ℂ) /
          (pochhammer (α + β + 2 * j + 1 + t) t *
            pochhammer (α + β + 2 * j + 2 * t + 2) (n - j - t))) := by
  have hjn : j ≤ n := by omega
  have htn : t ≤ n - j := by omega
  have hαnp : ∀ k : ℕ, α + 1 ≠ -(k : ℂ) := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hp (k : ℕ) : pochhammer (α + 1) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hαnp k
  have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsplit : pochhammer (α + β + (j + t : ℕ) + 1) (j + t) =
      pochhammer (α + β + (j + t : ℕ) + 1) j * pochhammer (α + β + 2 * j + 1 + t) t := by
    rw [pochhammer_add]
    congr 2
    push_cast
    ring
  have htop : pochhammer (α + β + (j + t : ℕ) + 1) j ≠ 0 := by
    have hh := jacobi_leading_pochhammer_ne_zero hα hβ (j + t)
    rw [hsplit] at hh
    exact left_ne_zero_of_mul hh
  have htail : pochhammer (α + β + 2 * j + 1 + t) t ≠ 0 := by
    have hh := jacobi_leading_pochhammer_ne_zero hα hβ (j + t)
    rw [hsplit] at hh
    exact right_ne_zero_of_mul hh
  have hd : pochhammer (α + β + 2 * (j + t : ℕ) + 2) (n - (j + t)) ≠ 0 := by
    apply pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos ?_)
    simp only [add_re, mul_re, natCast_re, natCast_im, re_ofNat, im_ofNat, mul_zero,
      sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (j + t)]
  have hnum : pochhammer (α + 1) (j + t) * pochhammer (α + (j + t : ℕ) + 1) (n - (j + t)) =
      pochhammer (α + 1) j * pochhammer (α + j + 1) (n - j) := by
    rw [show α + (j + t : ℕ) + 1 = α + 1 + (j + t : ℕ) by ring,
      ← pochhammer_add, Nat.add_sub_of_le ht,
      show α + j + 1 = α + 1 + j by ring, ← pochhammer_add, Nat.add_sub_of_le hjn]
  unfold jacobiInverseCoeff gaussHypergeometricCoeff
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left (by omega : j ≤ j + t),
    show j + t - j = t by omega, hsplit,
    show ((j + t : ℕ) : ℂ) + α + β + 1 = α + β + (j + t : ℕ) + 1 by ring,
    show n - (j + t) = n - j - t by omega,
    show α + β + 2 * ((j + t : ℕ) : ℂ) + 2 = α + β + 2 * j + 2 * t + 2 by push_cast; ring,
    Nat.cast_choose ℂ hjn, Nat.cast_choose ℂ htn]
  have hd' : pochhammer (α + β + 2 * j + 2 * t + 2) (n - j - t) ≠ 0 := by
    rw [show n - j - t = n - (j + t) by omega,
      show α + β + 2 * j + 2 * t + 2 = α + β + 2 * ((j + t : ℕ) : ℂ) + 2 by push_cast; ring]
    exact hd
  have hsgn : (-1 : ℂ) ^ (j + t) * (-1) ^ j = (-1) ^ t := by
    rw [pow_add]
    calc
      _ = ((-1 : ℂ) ^ j * (-1) ^ j) * (-1) ^ t := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  field_simp [hp, hf, htop, htail, hd']
  have hnum' : pochhammer (α + 1) (j + t) * pochhammer (α + (j + t : ℕ) + 1) (n - j - t) =
      pochhammer (α + 1) j * pochhammer (α + j + 1) (n - j) := by
    simpa only [Nat.sub_sub] using hnum
  calc
    _ = ((-1 : ℂ) ^ (j + t) * (-1) ^ j) *
        (pochhammer (α + 1) (j + t) * pochhammer (α + (j + t : ℕ) + 1) (n - j - t)) := by ring
    _ = _ := by rw [hsgn, hnum']; ring

/-- Powers of the shifted coordinate in the Jacobi basis, including `α + β = -1`. -/
theorem jacobi_monomial_inverse {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ) (x : ℂ) :
    ((1 - x) / 2) ^ n = ∑ k ∈ Finset.range (n + 1), jacobiInverseCoeff α β n k *
        jacobiPolynomialP α β k x := by
  have hexpand : (∑ k ∈ Finset.range (n + 1), jacobiInverseCoeff α β n k *
      jacobiPolynomialP α β k x) =
      ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.Ico j (n + 1),
        jacobiInverseCoeff α β n k * (pochhammer (α + 1) k / k.factorial *
          gaussHypergeometricCoeff (-(k : ℂ)) (k + α + β + 1) (α + 1) j)) * ((1 - x) / 2) ^ j := by
    simp_rw [jacobiPolynomialP, ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun j => Finset.Ico j (n + 1))
      (by intro k j; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hs (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (∑ k ∈ Finset.Ico j (n + 1), jacobiInverseCoeff α β n k *
          (pochhammer (α + 1) k / k.factorial *
          gaussHypergeometricCoeff (-(k : ℂ)) (k + α + β + 1) (α + 1) j)) = if j =
              n then 1 else 0 := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
    have ha : -1 < (α + β + 2 * j + 1).re := by
      simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have he : (∑ t ∈ Finset.range (n - j + 1), jacobiInverseCoeff α β n (j + t) *
        (pochhammer (α + 1) (j + t) / (j + t).factorial *
          gaussHypergeometricCoeff (-((j + t : ℕ) : ℂ)) ((j + t : ℕ) + α + β + 1) (α + 1) j)) =
        (n.choose j : ℂ) * pochhammer (α + j + 1) (n - j) *
          ∑ t ∈ Finset.range (n - j + 1), (-1 : ℂ) ^ t * ((n - j).choose t : ℂ) /
            (pochhammer ((α + β + 2 * j + 1) + t) t *
              pochhammer ((α + β + 2 * j + 1) + 2 * t + 1) (n - j - t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have htn : j + t ≤ n := by have := Finset.mem_range.mp ht; omega
      convert jacobiInverseCoeff_mul_gaussCoeff hα hβ n j t htn using 1; congr 3; ring
    rw [he, sum_choose_recip_pochhammer ha]
    by_cases hj' : j = n
    · subst j
      simp [pochhammer_zero]
    · have hr : n - j ≠ 0 := by omega
      simp [hj', hr]
  rw [hexpand]
  trans ∑ j ∈ Finset.range (n + 1), (if j = n then (1 : ℂ) else 0) * ((1 - x) / 2) ^ j
  · rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hjn
      simp [hjn]
    · simp
  · symm
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj]

/-- A finite Jacobi coefficient multiplied by the inverse basis coefficient. -/
theorem jacobi_connection_coeff_term {α β γ δ : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (hγ : -1 < γ.re) (n k j : ℕ) (hkj : k + j ≤ n) :
    (pochhammer (γ + 1) n / n.factorial *
      gaussHypergeometricCoeff (-(n : ℂ)) (n + γ + δ + 1) (γ + 1) (k + j)) *
        jacobiInverseCoeff α β (k + j) k =
    (pochhammer (n + γ + δ + 1) k * pochhammer (k + γ + 1) (n - k) /
      ((n - k).factorial * pochhammer (k + α + β + 1) k)) *
      (pochhammer (-((n - k : ℕ) : ℂ)) j * pochhammer (n + k + γ + δ + 1) j *
          pochhammer (k + α + 1) j /
        (pochhammer (k + γ + 1) j * pochhammer (2 * k + α + β + 2) j * j.factorial)) := by
  have hkn : k ≤ n := by omega
  have hγnp : ∀ r : ℕ, γ + 1 ≠ -(r : ℂ) := Complex.ne_neg_natCast_of_re_pos (by simp; linarith)
  have hp (r : ℕ) : pochhammer (γ + 1) r ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hγnp r
  have hpk (r : ℕ) : pochhammer (γ + k + 1) r ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat
        (Complex.ne_neg_natCast_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])) r
  have hf (r : ℕ) : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hlead := jacobi_leading_pochhammer_ne_zero hα hβ k
  have hshift : pochhammer (α + β + 2 * k + 2) j ≠ 0 := by
    apply pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos ?_)
    simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hγn : pochhammer (γ + 1) n = pochhammer (γ + 1) k * pochhammer (γ + k + 1) (n - k) := by
    rw [show γ + k + 1 = γ + 1 + k by ring, ← pochhammer_add, Nat.add_sub_of_le hkn]
  have hγkj : pochhammer (γ + 1) (k + j) = pochhammer (γ + 1) k * pochhammer (γ + k + 1) j := by
    rw [pochhammer_add]
    congr 2
    ring
  unfold gaussHypergeometricCoeff jacobiInverseCoeff
  rw [pochhammer_add (-(n : ℂ)) k j, pochhammer_add ((n : ℂ) + γ + δ + 1) k j,
    show -(n : ℂ) + k = -((n - k : ℕ) : ℂ) by rw [Nat.cast_sub hkn]; ring,
    DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hkn, hγn, hγkj,
    Nat.add_sub_cancel_left,
    show (n : ℂ) + γ + δ + 1 + k = n + k + γ + δ + 1 by ring,
    show (k : ℂ) + γ + 1 = γ + k + 1 by ring,
    show (k : ℂ) + α + 1 = α + k + 1 by ring,
    show (k : ℂ) + α + β + 1 = α + β + k + 1 by ring,
    show 2 * (k : ℂ) + α + β + 2 = α + β + 2 * k + 2 by ring]
  have hsgn : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  field_simp [hp, hpk, hf, hlead, hshift]
  rw [hsgn, one_mul]

/-- Connection coefficients of Jacobi polynomials, AAR Lemma 7.1.1. -/
@[dlmf 18.18.iv]
theorem jacobiPolynomialP_connection {α β γ δ : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hγ : -1 < γ) (n : ℕ) (x : ℂ) :
    jacobiPolynomialP γ δ n x =
      ∑ k ∈ Finset.range (n + 1),
        (pochhammer (n + (γ : ℂ) + δ + 1) k * pochhammer (k + (γ : ℂ) + 1) (n - k) /
          ((n - k).factorial * pochhammer (k + (α : ℂ) + β + 1) k)) *
        (∑ j ∈ Finset.range (n - k + 1),
          pochhammer (-(n - k : ℕ) : ℂ) j * pochhammer (n + k + (γ : ℂ) + δ + 1) j *
            pochhammer (k + (α : ℂ) + 1) j /
            (pochhammer (k + (γ : ℂ) + 1) j * pochhammer (2 * k + (α : ℂ) + β + 2) j *
                j.factorial)) *
        jacobiPolynomialP α β k x := by
  have hα' : -1 < (α : ℂ).re := by simpa using hα
  have hβ' : -1 < (β : ℂ).re := by simpa using hβ
  have hγ' : -1 < (γ : ℂ).re := by simpa using hγ
  have he : jacobiPolynomialP γ δ n x = ∑ l ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (l + 1),
        ((pochhammer ((γ : ℂ) + 1) n / n.factorial *
          gaussHypergeometricCoeff (-(n : ℂ)) (n + (γ : ℂ) + δ + 1) (γ + 1) l) *
            jacobiInverseCoeff α β l k) * jacobiPolynomialP α β k x := by
    rw [jacobiPolynomialP, ordinaryHypergeometric_eq_sum_neg_nat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [jacobi_monomial_inverse hα' hβ', Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he, Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun k => Finset.Ico k (n + 1))
    (by intro l k; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hkj : k + j ≤ n := by have := Finset.mem_range.mp hj; omega
  rw [jacobi_connection_coeff_term hα' hβ' hγ' n k j hkj]

/-- Coefficient recurrence for the Gegenbauer polynomials normalized at one. -/
private lemma ultrasphericalPolynomial_coeff_recurrence {lam : ℂ} (hlam : 0 < lam.re) (n k : ℕ) :
    (n + 1 + 2 * lam) * gaussHypergeometricCoeff (-(n + 2 : ℂ)) (n + 2 + 2 * lam)
        (lam + 1 / 2) (k + 1) -
      2 * (n + 1 + lam) * gaussHypergeometricCoeff (-(n + 1 : ℂ)) (n + 1 + 2 * lam)
        (lam + 1 / 2) (k + 1) +
      (n + 1) * gaussHypergeometricCoeff (-(n : ℂ)) (n + 2 * lam) (lam + 1 / 2) (k + 1) =
      -4 * (n + 1 + lam) * gaussHypergeometricCoeff (-(n + 1 : ℂ)) (n + 1 + 2 * lam)
        (lam + 1 / 2) k := by
  have hc : ∀ j : ℕ, lam + 1 / 2 ≠ -j := Complex.ne_neg_natCast_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hpk := pochhammer_ne_zero_of_not_neg_nat hc k
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hck : lam + 1 / 2 + k ≠ 0 := by
    intro he
    apply hc k
    linear_combination he
  have hp : (n + 1 + 2 * lam) *
      (pochhammer (-(n + 2 : ℂ)) (k + 1) * pochhammer (n + 2 + 2 * lam) (k + 1)) =
      -(n + 2 : ℂ) * (n + 1 + 2 * lam + k) * (n + 2 + 2 * lam + k) *
        (pochhammer (-(n + 1 : ℂ)) k * pochhammer (n + 1 + 2 * lam) k) := by
    have h := pochhammer_succ_left_mul (n + 1 + 2 * lam) (k + 1)
    rw [show (n : ℂ) + 1 + 2 * lam + 1 = n + 2 + 2 * lam by ring,
      pochhammer_succ (n + 1 + 2 * lam) k] at h
    push_cast at h
    rw [pochhammer_succ_left (-(n + 2 : ℂ)),
      show -(n + 2 : ℂ) + 1 = -(n + 1 : ℂ) by ring]
    linear_combination -(n + 2 : ℂ) * pochhammer (-(n + 1 : ℂ)) k * h
  have hm : (n + 1 : ℂ) *
      (pochhammer (-(n : ℂ)) (k + 1) * pochhammer (n + 2 * lam) (k + 1)) =
      -(n + 2 * lam) * ((k : ℂ) - n - 1) * (k - n) *
        (pochhammer (-(n + 1 : ℂ)) k * pochhammer (n + 1 + 2 * lam) k) := by
    have h := pochhammer_succ_left_mul (-(n + 1 : ℂ)) (k + 1)
    rw [show -(n + 1 : ℂ) + 1 = -(n : ℂ) by ring,
      pochhammer_succ (-(n + 1 : ℂ)) k] at h
    push_cast at h
    rw [pochhammer_succ_left (n + 2 * lam),
      show (n : ℂ) + 2 * lam + 1 = n + 1 + 2 * lam by ring]
    linear_combination -(n + 2 * lam) * pochhammer (n + 1 + 2 * lam) k * h
  simp only [gaussHypergeometricCoeff, ← mul_div_assoc]
  rw [hp, hm, pochhammer_succ (-(n + 1 : ℂ)), pochhammer_succ (n + 1 + 2 * lam),
    pochhammer_succ (lam + 1 / 2)]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  generalize hcdef : lam + 1 / 2 = c at hpk hck ⊢
  field_simp [hpk, hck, hf, hk]
  rw [← hcdef]
  ring

/-- Normalizing a Gegenbauer polynomial at one removes its Pochhammer prefactor. -/
theorem ultrasphericalPolynomial_div_at_one {lam : ℂ} (hlam : 0 < lam.re) (n : ℕ) (x : ℂ) :
    ultrasphericalPolynomial lam n x / ultrasphericalPolynomial lam n 1 =
      ₂F₁ (-(n : ℂ)) (n + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := by
  have hp : pochhammer (2 * lam) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat
    (Complex.ne_neg_natCast_of_re_pos (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hlam)) n
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ultrasphericalPolynomial, sub_self, zero_div, ordinaryHypergeometric_zero, mul_one]
  field_simp

/-- Three-term recurrence for the Gegenbauer polynomials normalized at one. -/
@[dlmf 18.9.T1]
theorem ultrasphericalPolynomial_normalized_recurrence {lam : ℂ} (hlam : 0 < lam.re)
    (n : ℕ) (x : ℂ) :
    (n + 1 + 2 * lam) * (ultrasphericalPolynomial lam (n + 2) x /
        ultrasphericalPolynomial lam (n + 2) 1) =
      2 * (n + 1 + lam) * x *
          (ultrasphericalPolynomial lam (n + 1) x / ultrasphericalPolynomial lam (n + 1) 1) -
        (n + 1) * (ultrasphericalPolynomial lam n x / ultrasphericalPolynomial lam n 1) := by
  let z := (1 - x) / 2
  let L (m k : ℕ) := gaussHypergeometricCoeff (-(m : ℂ)) (m + 2 * lam) (lam + 1 / 2) k
  let G (m : ℕ) := ultrasphericalPolynomial lam m x / ultrasphericalPolynomial lam m 1
  have hs (m : ℕ) : HasSum (fun k => L m k * z ^ k) (G m) := by
    dsimp only [G]
    rw [ultrasphericalPolynomial_div_at_one hlam, ordinaryHypergeometric_eq_sum_neg_nat]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hmk : m < k := by simpa using hk
    simp [L, gaussHypergeometricCoeff, pochhammer_neg_nat_eq_zero hmk]
  let d (k : ℕ) := (n + 1 + 2 * lam) * L (n + 2) k -
    2 * (n + 1 + lam) * L (n + 1) k + (n + 1) * L n k
  have hd0 : d 0 = 0 := by simp [d, L, gaussHypergeometricCoeff, pochhammer_zero]; ring
  have hd (k : ℕ) : d (k + 1) = -4 * (n + 1 + lam) * L (n + 1) k := by
    dsimp [d, L]
    simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      ultrasphericalPolynomial_coeff_recurrence hlam n k
  have hsum : HasSum (fun k => d k * z ^ k)
      ((n + 1 + 2 * lam) * G (n + 2) - 2 * (n + 1 + lam) * G (n + 1) +
        (n + 1) * G n) := by
    simpa only [d, sub_mul, add_mul, mul_assoc] using
      (((hs (n + 2)).mul_left (n + 1 + 2 * lam)).sub
        ((hs (n + 1)).mul_left (2 * (n + 1 + lam)))).add ((hs n).mul_left (n + 1 : ℂ))
  have hshift : HasSum (fun k => d (k + 1) * z ^ k) (-4 * (n + 1 + lam) * G (n + 1)) := by
    simpa only [hd, mul_assoc] using (hs (n + 1)).mul_left (-4 * (n + 1 + lam))
  have he := (hshift.mul_pow_shift hd0).unique hsum
  dsimp [z, G] at he
  linear_combination -he

/-- The normalized degree-one Gegenbauer polynomial is the identity function. -/
@[simp] theorem ultrasphericalPolynomial_normalized_one {lam : ℂ} (hlam : 0 < lam.re) (x : ℂ) :
    ultrasphericalPolynomial lam 1 x / ultrasphericalPolynomial lam 1 1 = x := by
  have hc : lam + 1 / 2 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  rw [ultrasphericalPolynomial_div_at_one hlam]
  have h := ordinaryHypergeometric_eq_sum_neg_nat 1 (1 + 2 * lam) (lam + 1 / 2) ((1 - x) / 2)
  norm_num only [Nat.cast_one] at h ⊢
  rw [h]
  norm_num [Finset.sum_range_succ, gaussHypergeometricCoeff, pochhammer_succ, pochhammer_zero]
  generalize hcdef : lam + 1 / 2 = c at hc ⊢
  field_simp
  rw [← hcdef]
  ring

/-- Turán's inequality for ultraspherical polynomials normalized at one
(AAR Exercise 6.23(b)). -/
@[dlmf 18.14.E11]
theorem turan_ultrasphericalPolynomial {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : |x| ≤ 1) :
    0 ≤ ((ultrasphericalPolynomial lam n x / ultrasphericalPolynomial lam n 1).re) ^ 2 -
      (ultrasphericalPolynomial lam (n - 1) x / ultrasphericalPolynomial lam (n - 1) 1).re *
        (ultrasphericalPolynomial lam (n + 1) x / ultrasphericalPolynomial lam (n + 1) 1).re := by
  let G (m : ℕ) := (ultrasphericalPolynomial lam m x / ultrasphericalPolynomial lam m 1).re
  have hl : 0 < (lam : ℂ).re := hlam
  have hG0 : G 0 = 1 := by simp [G]
  have hG1 : G 1 = x := by simp [G, ultrasphericalPolynomial_normalized_one hl]
  have hr (m : ℕ) : (m + 1 + 2 * lam) * G (m + 2) =
      2 * (m + 1 + lam) * x * G (m + 1) - (m + 1) * G m := by
    simpa [G, mul_re] using congrArg Complex.re
        (ultrasphericalPolynomial_normalized_recurrence hl m x)
  have hx2 : 0 ≤ 1 - x ^ 2 := by
    have := abs_le.mp hx
    nlinarith [sq_nonneg x]
  have hquad (u v : ℝ) : 0 ≤ u ^ 2 + v ^ 2 - 2 * x * u * v := by
    nlinarith [sq_nonneg (u - x * v), mul_nonneg hx2 (sq_nonneg v)]
  have hall : ∀ m : ℕ, 0 ≤ G (m + 1) ^ 2 - G m * G (m + 2) := by
    intro m
    induction m with
    | zero =>
      have hrec := hr 0
      norm_num [hG0, hG1] at hrec ⊢
      have hpos : 0 < 1 + 2 * lam := by linarith
      nlinarith
    | succ m ih =>
      have hrec := hr m
      have hrec' := hr (m + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hrec'
      -- The difference of successive Turán determinants is a nonnegative quadratic form.
      have hstep : (m + 2 + 2 * lam) * (G (m + 2) ^ 2 - G (m + 1) * G (m + 3)) =
          (m + 1) * (G (m + 1) ^ 2 - G m * G (m + 2)) +
          (G (m + 2) ^ 2 + G (m + 1) ^ 2 - 2 * x * G (m + 2) * G (m + 1)) := by
        have hidx : m + 1 + 2 = m + 3 := by omega
        rw [hidx] at hrec'
        linear_combination -G (m + 1) * hrec' + G (m + 2) * hrec
      have hm : (0 : ℝ) ≤ m + 1 := by positivity
      have hpos : (0 : ℝ) < m + 2 + 2 * lam := by positivity
      have hnonneg := mul_nonneg hm ih
      have hq := hquad (G (m + 2)) (G (m + 1))
      have ht : 0 ≤ G (m + 2) ^ 2 - G (m + 1) * G (m + 3) := by
        apply nonneg_of_mul_nonneg_left (by rw [mul_comm, hstep]; linarith) hpos
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa only [G, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_assoc] using hall m

/-- Legendre polynomials are the normalized Gegenbauer family at `λ = 1/2`. -/
@[dlmf 18.7.E9]
theorem legendrePolynomialP_eq_normalized_ultrasphericalPolynomial (n : ℕ) (x : ℂ) :
    legendrePolynomialP n x = ultrasphericalPolynomial (1 / 2) n x /
        ultrasphericalPolynomial (1 / 2) n 1 := by
  rw [ultrasphericalPolynomial_div_at_one (by norm_num : 0 < (1 / 2 : ℂ).re)]
  norm_num [legendrePolynomialP, jacobiPolynomialP, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- The first Legendre polynomial. -/
@[simp, dlmf 18.5.E16]
theorem legendrePolynomialP_one (x : ℂ) : legendrePolynomialP 1 x = x := by
  rw [legendrePolynomialP_eq_normalized_ultrasphericalPolynomial,
    ultrasphericalPolynomial_normalized_one (by norm_num : 0 < (1 / 2 : ℂ).re)]

/-- The three-term recurrence for Legendre polynomials, including complex arguments. -/
@[dlmf 18.9.T1]
theorem legendrePolynomialP_recurrence (n : ℕ) (x : ℂ) :
    (n + 2 : ℂ) * legendrePolynomialP (n + 2) x =
      (2 * n + 3) * x * legendrePolynomialP (n + 1) x - (n + 1) * legendrePolynomialP n x := by
  simp_rw [legendrePolynomialP_eq_normalized_ultrasphericalPolynomial]
  have h := ultrasphericalPolynomial_normalized_recurrence (by norm_num : 0 < (1 / 2 : ℂ).re) n x
  convert h using 1 <;> ring

/-- Turán's inequality for Legendre polynomials (AAR Exercise 6.22):
`P_n(x)² - P_{n-1}(x) P_{n+1}(x) ≥ 0` on `[-1,1]`. -/
@[dlmf 18.14.E10]
theorem turan_legendre {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ (legendrePolynomialP n x).re ^ 2 -
      (legendrePolynomialP (n - 1) x).re * (legendrePolynomialP (n + 1) x).re := by
  simpa only [legendrePolynomialP_eq_normalized_ultrasphericalPolynomial, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using
    turan_ultrasphericalPolynomial (lam := 1 / 2) (by norm_num) hn hx

/-- Vietoris's inequality (AAR §7.3): the cosine polynomials with coefficients
`a_{2k} = a_{2k+1} = \binom{2k}{k} / 2^{2k}` are nonnegative. -/
theorem vietoris_inequality (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθπ : θ ≤ π) :
    0 ≤ ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (2 * (k / 2)) (k / 2) / (2 : ℝ) ^ (2 * (k / 2))) * Real.cos (k * θ) := by
  sorry

/-- The complex Pochhammer symbol at a real point is real. -/
private theorem pochhammer_ofReal_eq (a : ℝ) (j : ℕ) :
    DLMF.Hypergeometric.pochhammer (a : ℂ) j = ((ascPochhammer ℝ j).eval a : ℝ) := by
  induction j with
  | zero => simp [DLMF.Hypergeometric.pochhammer_zero]
  | succ j ih =>
    rw [DLMF.Hypergeometric.pochhammer_succ, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- The Gegenbauer polynomial of degree one, for `0 < Re λ`. -/
private theorem ultrasphericalPolynomial_one_eq' {lam : ℂ} (hlam : 0 < lam.re) (x : ℂ) :
    ultrasphericalPolynomial lam 1 x = 2 * lam * x := by
  have h : lam + 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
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

/-- The unnormalized Gegenbauer recurrence, for `0 < Re λ`. -/
private theorem ultrasphericalPolynomial_recurrence' {μ : ℂ} (hμ : 0 < μ.re) (n : ℕ) (x : ℂ) :
    (n + 2 : ℂ) * ultrasphericalPolynomial μ (n + 2) x =
      2 * (n + μ + 1) * x * ultrasphericalPolynomial μ (n + 1) x - (n + 2 * μ) *
          ultrasphericalPolynomial μ n x := by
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

/-- Positivity of Cesàro sums of ultraspherical polynomials, AAR Corollary 7.6.4. -/
theorem ultrasphericalPolynomial_cesaro_nonneg {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : |x| ≤ 1) :
    0 ≤ (∑ k ∈ Finset.range (n + 1),
      pochhammer (2 * (lam : ℂ)) (n - k) / (n - k).factorial *
          ultrasphericalPolynomial lam k x).re := by
  have hcos : Real.cos (Real.arccos x) = x :=
    Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hlam' : 0 < (lam : ℂ).re := by simpa using hlam
  have h := binomial_gegenbauer_sum_nonneg_of_recurrence (θ := Real.arccos x) hlam
    (fun k => (ultrasphericalPolynomial lam k x).re) (by simp [ultrasphericalPolynomial_zero])
    (by simp only [ultrasphericalPolynomial_one_eq' hlam', hcos]; simp [Complex.mul_re])
    (fun m => by
      have h := congrArg Complex.re (ultrasphericalPolynomial_recurrence' hlam' m (x : ℂ))
      simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im,
        mul_zero, zero_mul, sub_zero, add_zero] at h
      rw [hcos]
      linear_combination h) n
  convert h using 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (2 : ℂ) * (lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; ring, pochhammer_ofReal_eq,
    show (((ascPochhammer ℝ (n - k)).eval (2 * lam) : ℝ) : ℂ) / ((n - k).factorial : ℂ) =
      ((binomSeriesCoeff (2 * lam) (n - k) : ℝ) : ℂ) by simp [binomSeriesCoeff],
    Complex.re_ofReal_mul]

/-- A real number with arbitrarily small nonzero integer linear forms `A + B ξ`, of size at
most `3 (9/10)^n`, is irrational. Andrews–Askey–Roy, *Special Functions*, Lemma 7.7.1. -/
theorem irrational_of_forall_exists_integer_linear_form {ξ : ℝ}
    (h : ∀ n : ℕ, ∃ A B : ℤ, 0 < |(A : ℝ) + B * ξ| ∧
      |(A : ℝ) + B * ξ| ≤ 3 * (9 / 10 : ℝ) ^ n) : Irrational ξ := by
  rintro ⟨q, rfl⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (inv_pos.mpr hd) (by norm_num : (0 : ℝ) < 3))
    (by norm_num : (9 / 10 : ℝ) < 1)
  obtain ⟨A, B, hpos, hle⟩ := h n
  have hint : ((A * q.den + B * q.num : ℤ) : ℝ) = ((A : ℝ) + B * q) * q.den := by
    push_cast
    rw [add_mul, mul_assoc, Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  have hne : A * q.den + B * q.num ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℤ => (z : ℝ)) h0
    simp only [hint, Int.cast_zero, mul_eq_zero, hd.ne', or_false] at this
    simp [this] at hpos
  have h1 : (1 : ℝ) ≤ |(A : ℝ) + B * q| * q.den := by
    rw [← abs_of_pos hd, ← abs_mul, ← hint]
    exact_mod_cast Int.one_le_abs hne
  have : |(A : ℝ) + B * q| < (q.den : ℝ)⁻¹ := by
    calc _ ≤ 3 * (9 / 10 : ℝ) ^ n := hle
      _ < 3 * ((q.den : ℝ)⁻¹ / 3) := by gcongr
      _ = _ := mul_div_cancel₀ _ three_ne_zero
  have h2 := mul_lt_mul_of_pos_right this hd
  rw [inv_mul_cancel₀ hd.ne'] at h2
  linarith

/-- Apéry's theorem: `ζ(3)` is irrational (AAR §7.7). -/
theorem irrational_riemannZeta_three : Irrational (riemannZeta 3).re := by
  sorry

end DLMF.OrthogonalPolynomials
