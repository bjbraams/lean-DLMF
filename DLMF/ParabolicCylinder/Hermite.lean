/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import DLMF.ParabolicCylinder.Relations
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Parabolic cylinder functions and Hermite polynomials (DLMF 12.7.2–12.7.3)

At half-integral parameters `U(a,z)` and `V(a,z)` reduce to Hermite polynomials. This file
gives the reductions in the physicists' normalization `H_n` and relates it to the
probabilists' normalization `He_n`.

## Main results

* `aeval_hermitePolynomialH_eq_hermite_complex`: `H_n(x) = (√2)^n He_n(√2 x)` over `ℂ`.
* `parabolicCylinderU_physicists_hermite`: `U(-n - 1/2, z)` in terms of `H_n(z/√2)` (DLMF 12.7.2).
* `parabolicCylinderV_physicists_hermite`: `V(n + 1/2, z)` in terms of `H_n(iz/√2)` (DLMF 12.7.3).
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Confluent

open Polynomial

/-- Complex form of `H_n(x) = (√2)^n He_n(√2 x)`. -/
theorem aeval_hermitePolynomialH_eq_hermite_complex (n : ℕ) (x : ℂ) :
    aeval x (DLMF.OrthogonalPolynomials.hermitePolynomialH n) =
      (Real.sqrt 2 : ℂ) ^ n * aeval ((Real.sqrt 2 : ℂ) * x) (hermite n) := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd := congrArg (fun f : ℂ → ℂ => deriv f x) (funext ih)
    have hcomp : HasDerivAt (fun y : ℂ => (aeval ((Real.sqrt 2 : ℂ) * y) (hermite n) : ℂ))
        (aeval ((Real.sqrt 2 : ℂ) * x) (derivative (hermite n)) * ((Real.sqrt 2 : ℂ) * 1)) x :=
      ((hermite n).hasDerivAt_aeval ((Real.sqrt 2 : ℂ) * x)).comp x
        ((hasDerivAt_id x).const_mul (Real.sqrt 2 : ℂ))
    rw [deriv_const_mul_field, hcomp.deriv, Polynomial.deriv_aeval] at hd
    simp only [mul_one] at hd
    simp only [DLMF.OrthogonalPolynomials.hermitePolynomialH_succ, hermite_succ, map_sub, map_mul,
      map_ofNat, aeval_X, ih, hd, pow_succ]
    linear_combination (-(Real.sqrt 2:ℂ)^n * x * aeval ((Real.sqrt 2 : ℂ) * x) (hermite n)) * hs

/-- `2^{-n/2} (√2)^n = 1`. -/
theorem two_cpow_neg_half_mul_sqrt_two_pow (n : ℕ) :
    (2:ℂ)^(-(n:ℂ)/2) * (Real.sqrt 2 : ℂ)^n = 1 := by
  rw [← two_cpow_half, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ two_ne_zero]
  ring_nf; simp

/-- DLMF 12.7.2: `U(-n - 1/2, z) = 2^{-n/2} e^{-z²/4} Hₙ(z/√2)`, with the physicists' Hermite
polynomial `Hₙ`. -/
@[dlmf 12.7.E2]
theorem parabolicCylinderU_physicists_hermite (n : ℕ) (z : ℂ) :
    parabolicCylinderU (-n-1/2) z=2^(-(n:ℂ)/2)*exp (-z^2/4)*Polynomial.aeval (z/Real.sqrt 2)
        (DLMF.OrthogonalPolynomials.hermitePolynomialH n) := by
  have hs0 : (Real.sqrt 2:ℂ) ≠ 0 := by
                                      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have h := parabolicCylinderD_nat n z
  rw [parabolicCylinderD] at h
  rw [h, aeval_hermitePolynomialH_eq_hermite_complex, mul_div_cancel₀ _ hs0]
  linear_combination (-(exp (-z^2/4) * aeval z (hermite n))) * two_cpow_neg_half_mul_sqrt_two_pow n

/-- DLMF 12.7.3: `V(n + 1/2, z) = √(2/π) e^{z²/4} (-i)ⁿ 2^{-n/2} Hₙ(iz/√2)`, with the physicists'
Hermite polynomial `Hₙ`. -/
@[dlmf 12.7.E3]
theorem parabolicCylinderV_physicists_hermite (n : ℕ) (z : ℂ) :
    parabolicCylinderV (n+1/2) z=(Real.sqrt (2/π):ℂ)*exp
        (z^2/4)*(-I)^n*2^(-(n:ℂ)/2)*Polynomial.aeval
        (I*z/Real.sqrt 2) (DLMF.OrthogonalPolynomials.hermitePolynomialH n) := by
  have hs0 : (Real.sqrt 2:ℂ) ≠ 0 := by
                                      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  rw [parabolicCylinderV_nat_add_half, aeval_hermitePolynomialH_eq_hermite_complex,
      mul_div_cancel₀ _ hs0]
  linear_combination (-((Real.sqrt (2/π):ℂ)*exp (z^2/4)*(-I)^n * aeval (I*z) (hermite n))) *
    two_cpow_neg_half_mul_sqrt_two_pow n

end DLMF.Confluent
