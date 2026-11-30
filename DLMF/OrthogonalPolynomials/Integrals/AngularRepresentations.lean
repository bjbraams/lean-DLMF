/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.OrthogonalPolynomials.Classical
import DLMF.Hypergeometric.IntegralRepresentations
import DLMF.Hypergeometric.Continuation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer norms, Rodrigues formulas and angular representations

Orthogonality and squared norms of the Gegenbauer polynomials (DLMF Table 18.3.1), the
Rodrigues formulas (DLMF 18.5.5) and the Dirichlet–Mehler integrals (DLMF 18.10.1–18.10.2).
The Jacobi, Laguerre, Hermite and Legendre norms live in
`DLMF.OrthogonalPolynomials.Integrals.HermiteNorms`.

## Main results

* `ultrasphericalPolynomial_orthogonality`, `ultrasphericalPolynomial_norm`: Gegenbauer
  orthogonality and squared norms, including degree zero, DLMF Table 18.3.1.
* `jacobi_rodrigues`, `laguerrePolynomialL_rodrigues`, `ultrasphericalPolynomial_rodrigues`,
  `legendre_rodrigues`: Rodrigues formulas, DLMF 18.5.5.
* `ultrasphericalPolynomial_dirichlet_integral`, `legendre_dirichlet_mehler`: DLMF 18.10.1 and
  18.10.2.

## Implementation notes

Gegenbauer orthogonality follows from symmetric Jacobi orthogonality, with the normalization
fixed by the Gamma duplication formula, including degree zero. The Rodrigues formulas
 iterate weighted derivative identities on the
open interval. The Dirichlet–Mehler integrals substitute `ψ = 2 arcsin(sin(θ/2) √t)`, write
`cos(2(n+λ)x)/cos x` as a Gauss function (DLMF 15.4.14), and close with the fractional
integral 15.6.8 and Euler's transformation 15.8.1. Integrable endpoint singularities of Beta
kernels are retained.

This module uses results of the Tau Ceti contributors; see also `CREDITS.md`.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

open DLMF.Hypergeometric (Gamma_add_nat_eq_pochhammer_mul_Gamma)

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials


/-- Duplication converts the symmetric Jacobi normalization to the Gegenbauer one. -/
private lemma ultrasphericalPolynomial_norm_constant {lam : ℝ} (hlam : 0 < lam) :
    (2 : ℂ) ^ (2 * (lam : ℂ)) * Gamma ((lam : ℂ) + 1 / 2) ^ 2 / Gamma (2 * (lam : ℂ)) ^ 2 =
      2 * (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) * Real.pi / Gamma (lam : ℂ) ^ 2 := by
  have hG : Gamma (lam : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos hlam
  have hG2 : Gamma (2 * (lam : ℂ)) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hd := Gamma_mul_Gamma_add_half (lam : ℂ)
  have hh : Gamma ((lam : ℂ) + 1 / 2) =
      Gamma (2 * (lam : ℂ)) * (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) * Real.sqrt Real.pi /
          Gamma (lam : ℂ) := by
    apply (eq_div_iff hG).mpr
    linear_combination hd
  have hs : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hp' : (2 : ℂ) ^ (2 * (lam : ℂ)) * (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) = 2 := by
    rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      show 2 * (lam : ℂ) + (1 - 2 * (lam : ℂ)) = 1 by ring, cpow_one]
  rw [hh, div_pow, mul_pow, mul_pow, hs]
  field_simp
  exact hp'

/-- Gegenbauer squared norms, including degree zero. -/
theorem ultrasphericalPolynomial_norm {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam n t ^ 2 *
      (1 - (t : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2)) =
      (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) * Real.pi * Gamma (n + 2 * (lam : ℂ)) /
        ((n + lam) * Gamma (lam : ℂ) ^ 2 * n.factorial) := by
  have ha : -1 < lam - 1 / 2 := by linarith
  have hpoch (k : ℕ) : pochhammer ((lam : ℂ) + 1 / 2) k ≠ 0 :=
    pochhammer_ne_zero_of_re_pos (by simp; linarith) k
  have he : (∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam n t ^ 2 *
      (1 - (t : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2)) =
      (pochhammer (2 * (lam : ℂ)) n / pochhammer ((lam : ℂ) + 1 / 2) n) ^ 2 *
        (∫ t : ℝ in (-1 : ℝ)..1,
            jacobiPolynomialP ((lam - 1 / 2 : ℝ) : ℂ) ((lam - 1 / 2 : ℝ) : ℂ) n t ^ 2 *
          (1 - (t : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ) * (1 + (t : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    dsimp only
    rw [ultrasphericalPolynomial_eq_jacobiPolynomialP n _ (hpoch n), mul_pow]
    have hp := mul_cpow_ofReal_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
      (show 0 ≤ 1 + t by linarith [ht.1]) ((lam : ℂ) - 1 / 2)
    push_cast at hp ⊢
    rw [show (1 - (t : ℂ)) * (1 + t) = 1 - (t : ℂ) ^ 2 by ring] at hp
    rw [hp]
    ring
  rw [he, jacobi_norm_all ha ha]
  push_cast
  have h1 := Gamma_add_nat_div_Gamma_eq (n := n) ((lam : ℂ) + 1 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by simp; linarith))
  change _ = pochhammer ((lam : ℂ) + 1 / 2) n at h1
  have h2 := Gamma_add_nat_div_Gamma_eq (n := n) (2 * (lam : ℂ))
    (Complex.ne_neg_natCast_of_re_pos (by simp; linarith))
  change _ = pochhammer (2 * (lam : ℂ)) n at h2
  have h3 := Gamma_add_nat_div_Gamma_eq (n := n) (2 * (lam : ℂ) + n)
    (Complex.ne_neg_natCast_of_re_pos (by
      simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith))
  change _ = pochhammer (2 * (lam : ℂ) + n) n at h3
  have hG (k : ℕ) : Gamma (2 * (lam : ℂ) + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hGh : Gamma ((lam : ℂ) + 1 / 2 + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hGh0 : Gamma ((lam : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG0 : Gamma (2 * (lam : ℂ)) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [show ((lam : ℂ) - 1 / 2) + ((lam : ℂ) - 1 / 2) + 1 = 2 * (lam : ℂ) by ring,
    show ((lam : ℂ) - 1 / 2) + n + 1 = (lam : ℂ) + 1 / 2 + n by ring,
    show ((lam : ℂ) - 1 / 2) + ((lam : ℂ) - 1 / 2) + n + 1 = 2 * (lam : ℂ) + n by ring,
    show ((lam : ℂ) - 1 / 2) + ((lam : ℂ) - 1 / 2) + 2 * n + 2 =
      (2 * (lam : ℂ) + (2 * n : ℕ)) + 1 by push_cast; ring,
    ← h1, ← h2, ← h3,
    show 2 * (lam : ℂ) + n + n = 2 * (lam : ℂ) + (2 * n : ℕ) by push_cast; ring,
    Gamma_add_one (2 * (lam : ℂ) + (2 * n : ℕ)) (by
      have hp : 0 < (2 * (lam : ℂ) + (2 * n : ℕ)).re := by
        simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      intro h; rw [h] at hp; simp at hp)]
  have hconst := ultrasphericalPolynomial_norm_constant hlam
  have halgebra : (Gamma (2 * (lam : ℂ) + n) / Gamma (2 * (lam : ℂ)) /
      (Gamma ((lam : ℂ) + 1 / 2 + n) / Gamma ((lam : ℂ) + 1 / 2))) ^ 2 *
        ((2 : ℂ) ^ (2 * (lam : ℂ)) * Gamma ((lam : ℂ) + 1 / 2 + n) *
          Gamma ((lam : ℂ) + 1 / 2 + n) *
          (Gamma (2 * (lam : ℂ) + (2 * n : ℕ)) / Gamma (2 * (lam : ℂ) + n)) /
          (n.factorial * ((2 * (lam : ℂ) + (2 * n : ℕ)) * Gamma (2 * (lam : ℂ) + (2 * n : ℕ))))) =
      ((2 : ℂ) ^ (2 * (lam : ℂ)) * Gamma ((lam : ℂ) + 1 / 2) ^ 2 / Gamma (2 * (lam : ℂ)) ^ 2) *
        Gamma (2 * (lam : ℂ) + n) / ((2 * (lam : ℂ) + (2 * n : ℕ)) * n.factorial) := by
    have hfield (A B C D E P q r : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
        (hC : C ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
        (A / B / (C / D)) ^ 2 * (P * C * C * (E / A) / (r * (q * E))) =
          (P * D ^ 2 / B ^ 2) * A / (q * r) := by
      field_simp
    exact hfield _ _ _ _ _ _ _ _ (hG n) hG0 hGh hGh0 (hG (2 * n))
  rw [halgebra, hconst]
  rw [show (2 * (lam : ℂ) + (2 * n : ℕ)) = 2 * ((n : ℂ) + lam) by push_cast; ring,
    add_comm (2 * (lam : ℂ)) (n : ℂ)]
  field_simp

/-- Orthogonality and norms of the ultraspherical polynomials on `[-1, 1]`, for `0 < lam` (DLMF
Table 18.3.1): `∫ x : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam m x *
ultrasphericalPolynomial lam n x * (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2) = if m = n then (2 :
ℂ) ^ (1 - 2 * (lam : ℂ)) * Real.pi * Gamma (n + 2 * (lam : ℂ)) / ((n + lam) * Gamma (lam : ℂ) ^
2 * n.factorial) else 0`. -/
@[dlmf 18.3.T1]
theorem ultrasphericalPolynomial_orthogonality {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) :
    ∫ x : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam m x * ultrasphericalPolynomial lam n x *
      (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2) =
      if m = n then (2 : ℂ) ^ (1 - 2 * (lam : ℂ)) * Real.pi * Gamma (n + 2 * (lam : ℂ)) /
        ((n + lam) * Gamma (lam : ℂ) ^ 2 * n.factorial) else 0 := by
  split_ifs with hmn
  · subst m
    simpa only [pow_two] using ultrasphericalPolynomial_norm hlam n
  · have ha : -1 < lam - 1 / 2 := by linarith
    have hpoch (k : ℕ) : pochhammer ((lam : ℂ) + 1 / 2) k ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp; linarith) k
    have he : (∫ x : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam m x *
        ultrasphericalPolynomial lam n x *
        (1 - (x : ℂ) ^ 2) ^ ((lam : ℂ) - 1 / 2)) =
        (pochhammer (2 * (lam : ℂ)) m / pochhammer ((lam : ℂ) + 1 / 2) m *
          (pochhammer (2 * (lam : ℂ)) n / pochhammer ((lam : ℂ) + 1 / 2) n)) *
          (∫ t : ℝ in (-1 : ℝ)..1,
              jacobiPolynomialP ((lam - 1 / 2 : ℝ) : ℂ) ((lam - 1 / 2 : ℝ) : ℂ) m t *
            jacobiPolynomialP ((lam - 1 / 2 : ℝ) : ℂ) ((lam - 1 / 2 : ℝ) : ℂ) n t *
            (1 - (t : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ) * (1 + (t : ℂ)) ^ ((lam - 1 / 2 : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      dsimp only
      rw [ultrasphericalPolynomial_eq_jacobiPolynomialP m _ (hpoch m),
          ultrasphericalPolynomial_eq_jacobiPolynomialP n _ (hpoch n)]
      have hp := mul_cpow_ofReal_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
        (show 0 ≤ 1 + t by linarith [ht.1]) ((lam : ℂ) - 1 / 2)
      push_cast at hp ⊢
      rw [show (1 - (t : ℂ)) * (1 + t) = 1 - (t : ℂ) ^ 2 by ring] at hp
      rw [hp]
      ring
    rw [he, jacobiPolynomialP_orthogonal ha ha hmn, mul_zero]

/-- Repeated differentiation of the Jacobi weight, using the proved weighted
derivative identity on the open interval. -/
theorem iteratedDeriv_jacobi_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    iteratedDeriv n (fun t : ℝ => (1 - (t : ℂ)) ^ (α + n : ℂ) *
      (1 + (t : ℂ)) ^ (β + n : ℂ)) x =
        (-2 : ℂ) ^ n * n.factorial * (1 - (x : ℂ)) ^ (α : ℂ) *
          (1 + (x : ℂ)) ^ (β : ℂ) * jacobiPolynomialP α β n x := by
  induction n generalizing α β x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n (fun t : ℝ => (1 - (t : ℂ)) ^ ((α : ℂ) + ((n + 1 : ℕ) : ℂ)) *
        (1 + (t : ℂ)) ^ ((β : ℂ) + ((n + 1 : ℕ) : ℂ))) =ᶠ[𝓝 x]
        (fun t : ℝ => ((-2 : ℂ) ^ n * n.factorial) *
          ((1 - (t : ℂ)) ^ (α + 1 : ℂ) * (1 + (t : ℂ)) ^ (β + 1 : ℂ) *
            jacobiPolynomialP (α + 1) (β + 1) n t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have h := ih (α := α + 1) (β := β + 1) (by linarith) (by linarith) ht
      push_cast at h
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (α : ℂ) + ((n : ℂ) + 1) = (α : ℂ) + 1 + n by ring,
        show (β : ℂ) + ((n : ℂ) + 1) = (β : ℂ) + 1 + n by ring]
      simpa only [mul_assoc] using h
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const_mul_field]
    have hD := jacobi_weighted_derivative (β := β + 1) (by linarith : 0 < α + 1) n hx
    push_cast at hD
    rw [hD]
    simp only [Nat.factorial_succ, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      add_sub_cancel_right]
    ring

/-- Repeated differentiation of the Laguerre weight on the positive half-line. -/
theorem iteratedDeriv_laguerrePolynomialL_weight {α : ℝ} (hα : -1 < α) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (α + n : ℂ)) x =
      (n.factorial : ℂ) * exp (-(x : ℂ)) * (x : ℂ) ^ (α : ℂ) * laguerrePolynomialL α n x := by
  induction n generalizing α x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n
        (fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ ((α : ℂ) + ((n + 1 : ℕ) : ℂ)))
        =ᶠ[𝓝 x] (fun t : ℝ => (n.factorial : ℂ) *
          (exp (-(t : ℂ)) * (t : ℂ) ^ (α + 1 : ℂ) * laguerrePolynomialL (α + 1) n t)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have h := ih (α := α + 1) (by linarith) ht
      push_cast at h
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (α : ℂ) + ((n : ℂ) + 1) = (α : ℂ) + 1 + n by ring]
      simpa only [mul_assoc] using h
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_const_mul_field]
    have hD := laguerrePolynomialL_weighted_derivative (by linarith : 0 < α + 1) n hx
    push_cast at hD
    rw [hD]
    simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      add_sub_cancel_right]
    ring

/-- Rodrigues' formula for the Jacobi polynomials, for `-1 < α`, `-1 < β` and `x ∈ Set.Ioo (-1) 1`
(DLMF 18.5.5): `jacobiPolynomialP α β n x = (deriv^[n] (fun t : ℝ => (1 - t) ^ (α + n) * (1 + t)
^ (β + n)) x : ℝ) / ((-2 : ℂ) ^ n * n.factorial * (1 - x : ℂ) ^ (α : ℂ) * (1 + x : ℂ) ^ (β :
ℂ))`. -/
@[dlmf 18.5.E5]
theorem jacobi_rodrigues {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiPolynomialP α β n x =
        (deriv^[n] (fun t : ℝ => (1 - t) ^ (α + n) * (1 + t) ^ (β + n)) x : ℝ) /
      ((-2 : ℂ) ^ n * n.factorial * (1 - x : ℂ) ^ (α : ℂ) * (1 + x : ℂ) ^ (β : ℂ)) := by
  let f : ℝ → ℝ := fun t => (1 - t) ^ (α + n) * (1 + t) ^ (β + n)
  have hf : ContDiffAt ℝ n f x := by
    exact ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by dsimp; linarith [hx.2])).mul
      ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by dsimp; linarith [hx.1]))
  have heq : (fun t : ℝ => f t • (1 : ℂ)) =ᶠ[𝓝 x]
      (fun t : ℝ => (1 - (t : ℂ)) ^ (α + n : ℂ) * (1 + (t : ℂ)) ^ (β + n : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simp only [f, Complex.real_smul, mul_one, ofReal_mul]
    rw [ofReal_cpow (by linarith [ht.2]), ofReal_cpow (by linarith [ht.1])]
    push_cast
    rfl
  have hd := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_smul_const hf, iteratedDeriv_jacobi_weight hα hβ n hx,
    Complex.real_smul, mul_one, iteratedDeriv_eq_iterate] at hd
  rw [hd]
  have h1 : 1 - (x : ℂ) ≠ 0 := by exact_mod_cast (show 1 - x ≠ 0 by linarith [hx.2])
  have h2 : 1 + (x : ℂ) ≠ 0 := by exact_mod_cast (show 1 + x ≠ 0 by linarith [hx.1])
  field_simp [cpow_ne_zero_iff.mpr (Or.inl h1), cpow_ne_zero_iff.mpr (Or.inl h2),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Rodrigues' formula for the Laguerre polynomials, for `-1 < α` and `0 < x` (DLMF 18.5.5):
`laguerrePolynomialL α n x = (Real.exp x * x ^ (-α) * deriv^[n] (fun t : ℝ => Real.exp (-t) * t
^ (n + α)) x / n.factorial : ℝ)`. -/
@[dlmf 18.5.E5]
theorem laguerrePolynomialL_rodrigues {α : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    laguerrePolynomialL α n x = (Real.exp x * x ^ (-α) *
      deriv^[n] (fun t : ℝ => Real.exp (-t) * t ^ (n + α)) x / n.factorial : ℝ) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (n + α)
  have hf : ContDiffAt ℝ n f x :=
    (by fun_prop : ContDiffAt ℝ n (fun t : ℝ => Real.exp (-t)) x).mul
      (Real.contDiffAt_rpow_const_of_ne hx.ne')
  have heq : (fun t : ℝ => f t • (1 : ℂ)) =ᶠ[𝓝 x]
      (fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ (α + n : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp only [f, Complex.real_smul, mul_one, ofReal_mul, ofReal_exp, ofReal_neg]
    rw [ofReal_cpow ht.le]
    push_cast
    congr 2
    ring
  have hd := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_smul_const hf, iteratedDeriv_laguerrePolynomialL_weight hα n hx,
    Complex.real_smul, mul_one, iteratedDeriv_eq_iterate] at hd
  push_cast
  rw [hd, ofReal_cpow hx.le, ofReal_neg, exp_neg, cpow_neg]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  field_simp [cpow_ne_zero_iff.mpr (Or.inl hx0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- **Rodrigues' formula for Gegenbauer polynomials** (DLMF 18.5.5, Temme §6.3): for `λ > -1/2`
and `-1 < x < 1`,
`C_n^λ(x) = (2λ)_n / ((-2)ⁿ n! (λ+1/2)_n) · (1-x²)^{1/2-λ} dⁿ/dxⁿ (1-x²)^{n+λ-1/2}`. -/
theorem ultrasphericalPolynomial_rodrigues {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    ultrasphericalPolynomial lam n x = pochhammer (2 * lam) n /
        ((-2 : ℂ) ^ n * n.factorial * pochhammer (lam + 1 / 2) n) *
      ((1 - x ^ 2) ^ (1 / 2 - lam) *
        deriv^[n] (fun t : ℝ => (1 - t ^ 2) ^ (n + lam - 1 / 2)) x : ℝ) := by
  have hα : -1 < lam - 1 / 2 := by linarith
  have hp : pochhammer ((lam : ℂ) + 1 / 2) n ≠ 0 := pochhammer_ne_zero_of_not_neg_nat
    (Complex.ne_neg_natCast_of_re_pos (by simp; linarith)) n
  have hJ := jacobi_rodrigues hα hα n hx
  rw [ultrasphericalPolynomial_eq_jacobiPolynomialP n x hp]
  push_cast at hJ ⊢
  rw [hJ]
  -- the two weights agree near `x`
  have hev : (fun t : ℝ => (1 - t) ^ (lam - 1 / 2 + n) * (1 + t) ^ (lam - 1 / 2 + n)) =ᶠ[𝓝 x]
      fun t : ℝ => (1 - t ^ 2) ^ (n + lam - 1 / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
    congr 1 <;> ring
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq n]
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have hw : ((1 - x : ℂ) ^ ((lam : ℂ) - 1 / 2)) * ((1 + x : ℂ) ^ ((lam : ℂ) - 1 / 2)) =
      (((1 - x ^ 2) ^ (lam - 1 / 2) : ℝ) : ℂ) := by
    rw [show (1 - x ^ 2) = (1 - x) * (1 + x) by ring, Real.mul_rpow h1.le h2.le]
    push_cast
    rw [Complex.ofReal_cpow h1.le, Complex.ofReal_cpow h2.le]
    push_cast; ring
  have hw' : ((1 - x ^ 2) ^ (1 / 2 - lam) : ℝ) * (1 - x ^ 2) ^ (lam - 1 / 2) = 1 := by
    rw [← Real.rpow_add (by nlinarith)]; norm_num
  have hw0 : (((1 - x ^ 2) ^ (lam - 1 / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith) _).ne'
  have hwC : (((1 - x ^ 2) ^ (1 / 2 - lam) : ℝ) : ℂ) =
      ((((1 - x ^ 2) ^ (lam - 1 / 2) : ℝ) : ℂ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Complex.ofReal_mul, hw']; simp
  rw [mul_assoc ((-2 : ℂ) ^ n * n.factorial), hw, hwC]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- **Rodrigues' formula for Legendre polynomials** (DLMF 18.5.5, Temme (6.20)):
`P_n(x) = (2ⁿ n!)⁻¹ dⁿ/dxⁿ (x² - 1)ⁿ` for `-1 < x < 1`. -/
theorem legendre_rodrigues (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    legendrePolynomialP n x = ((2 ^ n * n.factorial : ℝ)⁻¹ *
      deriv^[n] (fun t : ℝ => (t ^ 2 - 1) ^ n) x : ℝ) := by
  have h := ultrasphericalPolynomial_rodrigues (lam := 1 / 2) (by norm_num) n hx
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, ← legendre_eq_ultrasphericalPolynomial] at h
  rw [h]
  have hfun : (fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) + 1 / 2 - 1 / 2)) =
      fun t : ℝ => (-1) ^ n * (t ^ 2 - 1) ^ n := by
    funext t
    rw [show (n : ℝ) + 1 / 2 - 1 / 2 = (n : ℕ) by ring, Real.rpow_natCast, ← mul_pow]
    ring_nf
  rw [hfun, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate,
    iteratedDeriv_const_mul_field]
  simp only [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul]
  have hp1 : pochhammer (2 * (1 / 2 : ℂ)) n = n.factorial := by
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, pochhammer_nat_one]
  have hp2 : pochhammer ((1 / 2 : ℂ) + 1 / 2) n = n.factorial := by
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, pochhammer_nat_one]
  rw [hp1, hp2]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  rw [show (-2 : ℂ) ^ n = (-1) ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  field_simp

/-- The substitution `ψ = 2 arcsin(k √t)`, `k = sin(θ/2)`, maps `(0, 1)` onto `(0, θ)`. -/
private lemma dirM_subst {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) (F : ℝ → ℂ) :
    (∫ ψ : ℝ in (0 : ℝ)..θ, F ψ) = ∫ t : ℝ in (0 : ℝ)..1,
      ((Real.sin (θ / 2) / (Real.sqrt t * Real.sqrt (1 - Real.sin (θ / 2) ^ 2 * t)) : ℝ) : ℂ) *
        F (2 * Real.arcsin (Real.sin (θ / 2) * Real.sqrt t)) := by
  set k := Real.sin (θ / 2) with hk
  have hk0 : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk1 : k < 1 := by
    rw [hk, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  set g : ℝ → ℝ := fun t => 2 * Real.arcsin (k * Real.sqrt t) with hg
  set g' : ℝ → ℝ := fun t => k / (Real.sqrt t * Real.sqrt (1 - k ^ 2 * t)) with hg'
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < k * Real.sqrt t ∧ k * Real.sqrt t < k := by
    intro t ht
    have h1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have h2 : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ht.2
    exact ⟨mul_pos hk0 h1, by nlinarith⟩
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Ioo 0 1) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hs t ht
    have hsq := (Real.hasDerivAt_sqrt ht.1.ne').const_mul k
    have ha := (Real.hasDerivAt_arcsin (x := k * Real.sqrt t) (by linarith)
      (by linarith)).comp t hsq
    have := (ha.const_mul 2).hasDerivWithinAt (s := Set.Ioo 0 1)
    convert this using 1
    · rfl
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
    have : (k * Real.sqrt t) ^ 2 = k ^ 2 * t := by rw [mul_pow, hst]
    rw [this]
    have hp : 0 < Real.sqrt (1 - k ^ 2 * t) := Real.sqrt_pos.mpr (by nlinarith [ht.2])
    have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    simp only [hg']
    field_simp
  have hinj : Set.InjOn g (Set.Ioo 0 1) := by
    intro t1 ht1 t2 ht2 h
    simp only [hg] at h
    have h' : Real.arcsin (k * Real.sqrt t1) = Real.arcsin (k * Real.sqrt t2) := by linarith
    obtain ⟨a1, a2⟩ := hs t1 ht1
    obtain ⟨b1, b2⟩ := hs t2 ht2
    have := (Real.arcsin_inj (by linarith) (by linarith) (by linarith) (by linarith)).mp h'
    have hsq : Real.sqrt t1 = Real.sqrt t2 := mul_left_cancel₀ hk0.ne' this
    exact (Real.sqrt_inj ht1.1.le ht2.1.le).mp hsq
  have himg : g '' Set.Ioo 0 1 = Set.Ioo 0 θ := by
    ext ψ
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := hs t ht
      have hA : Real.arcsin k = θ / 2 := by
        rw [hk]; exact Real.arcsin_sin (by linarith) (by linarith)
      constructor
      · simp only [hg]; have := Real.arcsin_pos.mpr h1; linarith
      · simp only [hg]
        have := Real.arcsin_lt_arcsin (by linarith) h2 hk1.le
        linarith
    · rintro ⟨h1, h2⟩
      have hs0 : 0 < Real.sin (ψ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsk : Real.sin (ψ / 2) < k :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      refine ⟨(Real.sin (ψ / 2) / k) ^ 2, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_pow]; rw [div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ hsk hs0.le two_ne_zero
      · simp only [hg]
        rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hk0.ne',
          Real.arcsin_sin (by linarith) (by linarith)]
        ring
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj F
  rw [himg] at he
  rw [intervalIntegral.integral_of_le hθ.le, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, he]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hp : 0 < Real.sqrt (1 - k ^ 2 * t) := Real.sqrt_pos.mpr (by nlinarith [ht.2, hk1])
  rw [abs_of_pos (by simp only [hg']; positivity), Complex.real_smul]

/-- The integrand of 18.10.1 after the substitution `ψ = 2 arcsin(k √t)`. -/
private lemma dirM_pointwise {θ lam : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((Real.sin (θ / 2) / (Real.sqrt t * Real.sqrt (1 - Real.sin (θ / 2) ^ 2 * t)) : ℝ) : ℂ) *
      ((Real.cos ((n + lam) * (2 * Real.arcsin (Real.sin (θ / 2) * Real.sqrt t))) : ℂ) *
        (Real.cos (2 * Real.arcsin (Real.sin (θ / 2) * Real.sqrt t)) - Real.cos θ : ℂ) ^
          (lam - 1 : ℂ)) =
    (Real.sin (θ / 2) : ℂ) * ((2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ^ (lam - 1 : ℂ) *
      Gamma (1 / 2) * (regularizedGaussHGFun ((n : ℂ) + lam + 1 / 2) (1 - ((n : ℂ) + lam + 1 / 2))
        (1 / 2) (((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * t) * (t : ℂ) ^ ((1 / 2 : ℂ) - 1) *
          (1 - (t : ℂ)) ^ ((lam : ℂ) + 1 / 2 - 1 / 2 - 1)) := by
  set k := Real.sin (θ / 2) with hk
  have hk0 : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk1 : k < 1 := by
    rw [hk, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
  have hs1 : k * Real.sqrt t < 1 := by
    have : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ht.2
    nlinarith
  have hs0 : 0 < k * Real.sqrt t := mul_pos hk0 hq
  set x := Real.arcsin (k * Real.sqrt t) with hx
  have hsinx : Real.sin x = k * Real.sqrt t := Real.sin_arcsin (by linarith) hs1.le
  have hcosx : Real.cos x = Real.sqrt (1 - k ^ 2 * t) := by
    rw [hx, Real.cos_arcsin, mul_pow, hst]
  have hp : 0 < Real.sqrt (1 - k ^ 2 * t) := Real.sqrt_pos.mpr (by nlinarith [ht.2, hk1])
  have hxlt : |x| < Real.pi / 2 := by
    rw [abs_lt]; constructor
    · have := Real.arcsin_pos.mpr hs0; linarith [Real.pi_pos]
    · exact Real.arcsin_lt_pi_div_two.mpr hs1
  -- the hypergeometric form of `cos(2(n+λ)x)`
  have hF := sin_sq_cos_quotient ((n : ℂ) + lam + 1 / 2) hxlt
  have hc : ∀ j : ℕ, (1 / 2 : ℂ) ≠ -(j : ℂ) := fun j h => by
    have := congrArg Complex.re h; simp at this; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hR := regularizedGaussHypergeometricFun_eq_div_Gamma hc (a := (n : ℂ) + lam + 1 / 2)
    (b := 1 - ((n : ℂ) + lam + 1 / 2)) (((k ^ 2 : ℝ) : ℂ) * t)
  have hz : ((Real.sin x : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) * t := by
    rw [hsinx, ← ofReal_pow, mul_pow, hst]; push_cast; ring
  rw [hz] at hF
  have hg : Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hcx : (Real.cos x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by rw [hcosx]; exact hp.ne')
  have hcos : (Real.cos ((n + lam) * (2 * x)) : ℂ) = (Real.cos x : ℂ) *
      (Gamma (1 / 2) * regularizedGaussHGFun ((n : ℂ) + lam + 1 / 2) (1 - ((n : ℂ) + lam + 1 / 2))
        (1 / 2) (((k ^ 2 : ℝ) : ℂ) * t)) := by
    rw [hR, hF, ofReal_cos]
    field_simp
    congr 1; push_cast; ring
  have hcos2 : Real.cos (2 * x) = 1 - 2 * k ^ 2 * t := by
    rw [Real.cos_two_mul', hsinx]; nlinarith [Real.sin_sq_add_cos_sq x, hsinx, hst]
  have hcosθ : Real.cos θ = 1 - 2 * k ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul', ← hk]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hdiff : (Real.cos (2 * x) : ℂ) - Real.cos θ = ((2 * k ^ 2 : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) := by
    rw [hcos2, hcosθ]; push_cast; ring
  have ht1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
  rw [hcos, hdiff, mul_cpow_ofReal_nonneg (by positivity) ht1]
  have htp : (t : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((Real.sqrt t)⁻¹ : ℝ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow ht.1.le,
      Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]
  rw [htp, show (lam : ℂ) + 1 / 2 - 1 / 2 - 1 = lam - 1 by ring,
    show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, hcosx]
  have hpc : ((Real.sqrt (1 - k ^ 2 * t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  push_cast
  field_simp

/-- The real normalization `2^λ sin^{1-2λ} θ · k (2k²)^{λ-1} (1-k²)^{λ-1/2} = 1`, `k = sin(θ/2)`. -/
private lemma dirM_const_real {θ lam : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    (2 : ℝ) ^ lam * Real.sin θ ^ (1 - 2 * lam) * (Real.sin (θ / 2) *
      ((2 * Real.sin (θ / 2) ^ 2) ^ (lam - 1) *
        (1 - Real.sin (θ / 2) ^ 2) ^ (lam - 1 / 2))) = 1 := by
  set k := Real.sin (θ / 2) with hk
  set c := Real.cos (θ / 2) with hc
  have hk0 : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : Real.sin θ = 2 * k * c := by
    rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have h1 : 1 - k ^ 2 = c ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hs, h1, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.log_mul (by positivity) hc0.ne', Real.log_mul (by norm_num) hk0.ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
    show k = Real.exp (Real.log k) from (Real.exp_log hk0).symm]
  rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  rw [Real.exp_eq_one_iff]; ring

/-- Dirichlet–Mehler integral for Gegenbauer polynomials (DLMF 18.10.1), via the substitution
`ψ = 2 arcsin(sin(θ/2) √t)`, the quotient formula 15.4.14, the fractional integral 15.6.8 and
Euler's transformation 15.8.1. -/
@[dlmf 18.10.E1]
theorem ultrasphericalPolynomial_dirichlet_integral {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    ultrasphericalPolynomial lam n (Real.cos θ) / ultrasphericalPolynomial lam n 1 =
      (2 : ℂ) ^ (lam : ℂ) * Gamma (lam + 1 / 2 : ℂ) /
        (Real.sqrt Real.pi * Gamma (lam : ℂ)) * (Real.sin θ : ℂ) ^ (1 - 2 * lam : ℂ) *
      ∫ phi : ℝ in (0 : ℝ)..θ, (Real.cos ((n + lam) * phi) : ℂ) *
        (Real.cos phi - Real.cos θ : ℂ) ^ (lam - 1 : ℂ) := by
  set k := Real.sin (θ / 2) with hk
  have hk0 : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk1 : k < 1 := by
    rw [hk, ← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  set a : ℂ := (n : ℂ) + lam + 1 / 2 with ha
  set c : ℂ := (lam : ℂ) + 1 / 2 with hc
  set z : ℂ := ((k ^ 2 : ℝ) : ℂ) with hz
  have hz1 : ‖z‖ < 1 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  -- the substitution and the fractional integral
  have hI : (∫ phi : ℝ in (0 : ℝ)..θ, (Real.cos ((n + lam) * phi) : ℂ) *
        (Real.cos phi - Real.cos θ : ℂ) ^ (lam - 1 : ℂ)) =
      (k : ℂ) * ((2 * k ^ 2 : ℝ) : ℂ) ^ (lam - 1 : ℂ) * Gamma (1 / 2) *
        (Gamma (c - 1 / 2) * regularizedGaussHGFun a (1 - a) c z) := by
    rw [dirM_subst hθ hθπ]
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      (fun t ht => dirM_pointwise hθ hθπ n ht), intervalIntegral.integral_const_mul]
    congr 1
    have hfr := fractional_integral (a := a) (b := 1 - a) (c := c) (d := 1 / 2)
      (by norm_num) (by rw [hc]; simp [hlam]) hz1
    have hG : Gamma (c - 1 / 2) ≠ 0 := by
      rw [hc, show (lam : ℂ) + 1 / 2 - 1 / 2 = lam by ring]
      exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hlam)
    rw [hfr, ← mul_assoc, mul_one_div_cancel hG, one_mul]
  rw [hI, regularizedGaussHypergeometricFun_euler a (1 - a) c hz1,
    show c - a - (1 - a) = (lam : ℂ) - 1 / 2 by rw [hc]; ring,
    show c - a = -(n : ℂ) by rw [hc, ha]; ring,
    show c - (1 - a) = (n : ℂ) + 2 * lam by rw [hc, ha]; ring,
    show c - 1 / 2 = (lam : ℂ) by rw [hc]; ring]
  have hcc : ∀ j : ℕ, c ≠ -(j : ℂ) := fun j h => by
    have := congrArg Complex.re h; rw [hc] at this; simp at this
    linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  rw [regularizedGaussHypergeometricFun_eq_div_Gamma hcc]
  have hcosθ : Real.cos θ = 1 - 2 * k ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul', ← hk]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hlre : -1 / 2 < (lam : ℂ).re := by simp; linarith
  have hP : pochhammer (2 * (lam : ℂ)) n ≠ 0 := pochhammer_ne_zero_of_re_pos (by simp; linarith) n
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ultrasphericalPolynomial_at_one, ultrasphericalPolynomial,
    show (1 - ((Real.cos θ : ℝ) : ℂ)) / 2 = z by rw [hz, hcosθ]; push_cast; ring, ← hc]
  -- the constant
  have hR := dirM_const_real (lam := lam) hθ hθπ
  rw [← hk] at hR
  have hpi : Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast; ring_nf
  have hC : (2 : ℂ) ^ (lam : ℂ) * (Real.sin θ : ℂ) ^ (1 - 2 * lam : ℂ) * ((k : ℂ) *
      (((2 * k ^ 2 : ℝ) : ℂ) ^ (lam - 1 : ℂ) * (1 - z) ^ ((lam : ℂ) - 1 / 2))) = 1 := by
    have e1 : (2 : ℂ) ^ (lam : ℂ) = (((2 : ℝ) ^ lam : ℝ) : ℂ) := by
      rw [ofReal_cpow (by norm_num)]; norm_num
    have e2 : (Real.sin θ : ℂ) ^ (1 - 2 * lam : ℂ) = ((Real.sin θ ^ (1 - 2 * lam) : ℝ) : ℂ) := by
      rw [ofReal_cpow (Real.sin_nonneg_of_nonneg_of_le_pi hθ.le hθπ.le)]; push_cast; ring_nf
    have e3 : ((2 * k ^ 2 : ℝ) : ℂ) ^ (lam - 1 : ℂ) = (((2 * k ^ 2) ^ (lam - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow (by positivity)]; push_cast; ring_nf
    have e4 : (1 - z) ^ ((lam : ℂ) - 1 / 2) = (((1 - k ^ 2) ^ (lam - 1 / 2) : ℝ) : ℂ) := by
      rw [ofReal_cpow (by nlinarith), hz]; push_cast; ring_nf
    rw [e1, e2, e3, e4]
    exact_mod_cast hR
  have hg1 : Gamma (lam : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hlam)
  have hg2 : Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hc]; simp; linarith)
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi]
  field_simp
  rw [show ((2 * (lam : ℂ) - 1) / 2) = (lam : ℂ) - 1 / 2 by ring]
  linear_combination (-(₂F₁ (-(n : ℂ)) (n + 2 * lam) c z)) * hC

/-- The Dirichlet–Mehler integral for the Legendre polynomials, for `0 < θ` and `θ < Real.pi` (DLMF
18.10.2): `legendrePolynomialP n (Real.cos θ) = (Real.sqrt 2 / Real.pi * ∫ phi : ℝ in (0 :
ℝ)..θ, Real.cos ((n + 1 / 2) * phi) / Real.sqrt (Real.cos phi - Real.cos θ) : ℝ)`. -/
@[dlmf 18.10.E2]
theorem legendre_dirichlet_mehler (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    legendrePolynomialP n (Real.cos θ) = (Real.sqrt 2 / Real.pi *
      ∫ phi : ℝ in (0 : ℝ)..θ, Real.cos ((n + 1 / 2) * phi) /
          Real.sqrt (Real.cos phi - Real.cos θ) : ℝ) := by
  have h := ultrasphericalPolynomial_dirichlet_integral (lam := 1 / 2) (by norm_num) n hθ hθπ
  have h1 : ultrasphericalPolynomial ((1 / 2 : ℝ) : ℂ) n 1 = 1 := by
    rw [ultrasphericalPolynomial_at_one]
    rw [show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, pochhammer_nat_one]
    exact div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [h1, div_one, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring,
    ← legendre_eq_ultrasphericalPolynomial] at h
  rw [h]
  have hint : (∫ phi : ℝ in (0 : ℝ)..θ, (Real.cos ((n + 1 / 2) * phi) : ℂ) *
      (Real.cos phi - Real.cos θ : ℂ) ^ ((1 / 2 : ℂ) - 1)) =
      ((∫ phi : ℝ in (0 : ℝ)..θ, Real.cos ((n + 1 / 2) * phi) /
        Real.sqrt (Real.cos phi - Real.cos θ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun phi hphi => ?_
    rw [Set.uIcc_of_le hθ.le] at hphi
    have hd : 0 ≤ Real.cos phi - Real.cos θ := sub_nonneg.mpr
      (Real.cos_le_cos_of_nonneg_of_le_pi hphi.1 hθπ.le hphi.2)
    rw [show (Real.cos phi : ℂ) - Real.cos θ = ((Real.cos phi - Real.cos θ : ℝ) : ℂ) by
        push_cast; ring,
      show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hd,
      Real.rpow_neg hd, ← Real.sqrt_eq_rpow]
    push_cast; ring
  rw [hint]
  have hpi : Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast; ring_nf
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; push_cast; ring_nf
  have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, hpi, h2,
    show (1 : ℂ) - 2 * (1 / 2) = 0 by norm_num, cpow_zero]
  have hsq : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [sq]; exact_mod_cast hs
  push_cast
  field_simp
  rw [hs2, mul_comm]

end DLMF.OrthogonalPolynomials
end
end
