/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Combinatorics.SimpleGraph.MatchingPolynomial
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian Hermite-product integrals and multipartite matchings

Andrews, Askey and Roy, *Special Functions*, Theorem 6.9.4. Both the physicists'
and probabilists' normalizations are connected to the same labeled graph count.
-/

public section

open Polynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- A Gaussian product moment of probabilists' Hermite polynomials counts multipartite
perfect matchings. Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.4. -/
theorem integral_prod_hermite_eq_matchingCount {r : ℕ} (blocks : Fin r → ℕ) :
    (∫ x : ℝ, (∏ j, (Polynomial.hermite (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) *
        SimpleGraph.completeMultipartitePerfectMatchingCount blocks := by
  sorry

/-- The physicists' Hermite polynomials are rescaled probabilists' Hermite polynomials:
`H_n(x) = 2^{n/2} He_n(√2 x)`, as real polynomials. -/
theorem map_hermitePolynomialH_eq (n : ℕ) :
    (hermitePolynomialH n).map (Int.castRingHom ℝ) =
      C (Real.sqrt 2 ^ n) * ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt 2) * X) := by
  have hc : C (Real.sqrt 2) * C (Real.sqrt 2) = (2 : ℝ[X]) := by
    rw [← C_mul, Real.mul_self_sqrt (by norm_num)]
    rfl
  induction n with
  | zero => simp [hermitePolynomialH, hermite_zero]
  | succ n ih =>
    rw [hermitePolynomialH, hermite_succ]
    simp only [Polynomial.map_sub, Polynomial.map_mul, ← derivative_map, Polynomial.map_ofNat,
      Polynomial.map_X, ih]
    simp only [derivative_mul, derivative_C, derivative_comp, derivative_X, sub_comp, mul_comp,
      X_comp, pow_succ, C_mul, zero_mul, zero_add, mul_one]
    linear_combination (-C (Real.sqrt 2 ^ n) * X *
      ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt 2) * X)) * hc

/-- The physicists' normalization of the Gaussian matching integral.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.4. -/
theorem integral_prod_hermitePolynomialH_eq_matchingCount {r : ℕ}
    (blocks : Fin r → ℕ) :
    (∫ x : ℝ, (∏ j, (hermitePolynomialH (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2)) = (2 : ℝ) ^ (((∑ j, blocks j : ℕ) : ℝ) / 2) *
        Real.sqrt Real.pi * SimpleGraph.completeMultipartitePerfectMatchingCount blocks := by
  have hev (n : ℕ) (x : ℝ) : (hermitePolynomialH n).eval₂ (Int.castRingHom ℝ) x =
      Real.sqrt 2 ^ n * (hermite n).eval₂ (Int.castRingHom ℝ) (Real.sqrt 2 * x) := by
    rw [← eval_map, map_hermitePolynomialH_eq, eval_mul, eval_C, eval_comp, eval_mul, eval_C,
      eval_X, eval_map]
  set g : ℝ → ℝ := fun t => (∏ j, (hermite (blocks j)).eval₂ (Int.castRingHom ℝ) t) *
    Real.exp (-t ^ 2 / 2)
  have hpt (x : ℝ) : (∏ j, (hermitePolynomialH (blocks j)).eval₂ (Int.castRingHom ℝ) x) *
      Real.exp (-x ^ 2) = Real.sqrt 2 ^ (∑ j, blocks j) * g (Real.sqrt 2 * x) := by
    simp only [hev, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, g, mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left g, integral_prod_hermite_eq_matchingCount,
    smul_eq_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) ^ (((∑ j, blocks j : ℕ) : ℝ) / 2) = Real.sqrt 2 ^ (∑ j, blocks j) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf]
  field_simp

end DLMF.OrthogonalPolynomials
