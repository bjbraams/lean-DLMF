/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.ExpansionData
public import DLMF.Confluent.Basic.IncompleteGamma
import DLMF.Confluent.Basic.KummerContiguous
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import DLMF.Confluent.Basic.Whittaker
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.Bessel.Basic.Definitions

import ComplexAnalysis.HalfPlane
import DLMF.Confluent.Continuation
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import DLMF.Gamma.Pochhammer
import DLMF.Bessel.RegularizedSeries
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Hypergeometric.FurtherTransformations.Cubic
import DLMF.Confluent.Regularized
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Confluent.RelationsBessel

/-!
# Relations of confluent hypergeometric functions to other functions

This file expresses special cases of Kummer's, Tricomi's and Whittaker's functions through
elementary functions, error functions, incomplete gamma functions, Bessel functions and
Hermite, Laguerre and Charlier polynomials (DLMF §§13.6, 13.18). The cases of Kummer's and
Tricomi's functions through elementary, incomplete Gamma, error and modified Bessel functions
(DLMF 13.6.2–13.6.11) live in `DLMF.Confluent.RelationsBessel`.

## Main results

* `kummerM_hermite_even`, `kummerM_hermite_odd`, `kummerU_hermite`: Hermite polynomials
  (DLMF 13.6.16–13.6.18).
* `kummerU_laguerrePolynomialL`, `kummerU_charlier`, `kummerU_eq_twoFzero`: Laguerre and Charlier
  polynomials and the terminating `₂F₀` (DLMF 13.6.19–13.6.21).
* `whittakerM_sinh`, `whittakerM_exp`, `whittakerM_exp_neg`: elementary cases
  (DLMF 13.18.1–13.18.3).
* `whittakerM_lowerIncompleteGamma`, `whittakerW_upperIncompleteGamma`, `whittakerM_erf`,
  `whittakerW_erfc`: incomplete gamma and error functions (DLMF 13.18.4–13.18.7).
* `whittakerM_besselI`, `whittakerW_besselK`: modified Bessel functions (DLMF 13.18.8, 13.18.9).
* `whittakerM_hermite_even`, `whittakerM_hermite_odd`, `whittakerW_hermite`,
  `whittakerW_laguerrePolynomialL`: orthogonal polynomials (DLMF 13.18.14–13.18.17).

## Implementation notes

Identities whose left side depends only on `z²` are stated for `0 < Re z`. The parabolic
cylinder identities 13.6.12–13.6.15 and 13.18.11–13.18.13, the Airy identities 13.6.11 and
13.18.10, and the Coulomb wave identities of §13.6(vii) are not formalized here; parabolic
cylinder and Coulomb wave functions are in `DLMF.ParabolicCylinder` and
`DLMF.Coulomb.KummerRepresentation`.
-/

public section

open Complex Polynomial Filter
open scoped Real Topology ENNReal
open DLMF.OrthogonalPolynomials
open DLMF.Hypergeometric
open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

/-- `H₀(z) = 1`. -/
theorem hermitePolynomialHEval_zero (z : ℂ) : hermitePolynomialHEval 0 z = 1 := by
  simp [hermitePolynomialHEval]

/-- `H₁(z) = 2z`. -/
theorem hermitePolynomialHEval_one (z : ℂ) : hermitePolynomialHEval 1 z = 2 * z := by
  simp [hermitePolynomialHEval]

/-- `H₂(z) = 4z² - 2`. -/
theorem hermitePolynomialHEval_two (z : ℂ) : hermitePolynomialHEval 2 z = 4 * z ^ 2 - 2 := by
  simp [hermitePolynomialHEval]
  ring

/-- The three-term recurrence `H_{k+2} = 2z H_{k+1} - 2(k+1) H_k`. -/
theorem hermitePolynomialHEval_succ_succ (k : ℕ) (z : ℂ) :
    hermitePolynomialHEval (k + 2) z =
      2 * z * hermitePolynomialHEval (k + 1) z - 2 * (k + 1) * hermitePolynomialHEval k z := by
  show hermitePolynomialHEval (k + 1 + 1) z = _
  unfold hermitePolynomialHEval
  rw [hermitePolynomialH_succ (k + 1), hermitePolynomialH_derivative]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Int.coe_castRingHom]
  push_cast
  ring

/-- `H₃(z) = 8z³ - 12z`. -/
theorem hermitePolynomialHEval_three (z : ℂ) : hermitePolynomialHEval 3 z = 8 * z ^ 3 - 12 * z := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, hermitePolynomialHEval_succ_succ, hermitePolynomialHEval_two,
    hermitePolynomialHEval_one]
  push_cast
  ring

/-- The two-step recurrence `H_{k+4} = (4z² - 4k - 10) H_{k+2} - 4(k+1)(k+2) H_k`. -/
theorem hermitePolynomialHEval_two_step (k : ℕ) (z : ℂ) :
    hermitePolynomialHEval (k + 4) z =
      (4 * z ^ 2 - (4 * k + 10)) * hermitePolynomialHEval (k + 2) z -
        4 * (k + 1) * (k + 2) * hermitePolynomialHEval k z := by
  have r1 := hermitePolynomialHEval_succ_succ (k + 2) z
  have r2 := hermitePolynomialHEval_succ_succ (k + 1) z
  have r3 := hermitePolynomialHEval_succ_succ k z
  rw [show k + 2 + 2 = k + 4 by ring, show k + 2 + 1 = k + 3 by ring] at r1
  rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at r2
  push_cast at r1 r2 r3
  linear_combination r1 + 2 * z * r2 + 2 * ((k : ℂ) + 2) * r3

/-- 13.6.16 in division-free form: `H_{2n}(z) · n! = (-1)^n (2n)! M(-n, 1/2, z²)`. -/
theorem hermitePolynomialHEval_even_mul (n : ℕ) (z : ℂ) :
    hermitePolynomialHEval (2 * n) z * n.factorial =
      (-1 : ℂ) ^ n * (2 * n).factorial * kummerM (-(n : ℂ)) (1 / 2) (z ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermitePolynomialHEval_zero, kummerM_of_zero_param]
  | one =>
    rw [kummerM_eq_sum_neg_nat]
    simp [hermitePolynomialHEval_two, Finset.sum_range_succ, pochhammer_zero, pochhammer_one]
    ring
  | more n ih0 ih1 =>
    have K := kummerM_contiguous_a (a := -((n : ℂ) + 1)) (b := 1 / 2) (z := z ^ 2)
      Complex.one_div_two_ne_neg_natCast
    rw [show -((n : ℂ) + 1) - 1 = -((n : ℂ) + 2) by ring,
      show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring] at K
    have hrec := hermitePolynomialHEval_two_step (2 * n) z
    rw [show 2 * n + 4 = 2 * (n + 2) by ring, show 2 * n + 2 = 2 * (n + 1) by ring] at hrec
    have hf4 : ((2 * (n + 2)).factorial : ℂ) =
        (2 * n + 4) * (2 * n + 3) * (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 2) = 2 * n + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hf2 : ((2 * (n + 1)).factorial : ℂ) = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hn2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [show n + 2 = n + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n + 1).factorial : ℂ) = (n + 1) * n.factorial := by
      simp only [Nat.factorial_succ]
      push_cast
      ring
    rw [hf2, hn1] at ih1
    rw [hf4, hn2]
    push_cast at ih0 ih1 hrec ⊢
    linear_combination (((n : ℂ) + 2) * (n + 1) * (n.factorial : ℂ)) * hrec +
      (((n : ℂ) + 2) * (4 * z ^ 2 - 8 * n - 10)) * ih1 -
      (8 * ((n : ℂ) + 1) ^ 2 * (2 * n + 1) * (n + 2)) * ih0 -
      (4 * (-1 : ℂ) ^ n * ((2 * n).factorial : ℂ) * (2 * n + 1) * (n + 2) * (2 * n + 2)) * K

/-- 13.6.17 in division-free form: `H_{2n+1}(z) · n! = (-1)^n (2n+1)! (2z) M(-n, 3/2, z²)`. -/
theorem hermitePolynomialHEval_odd_mul (n : ℕ) (z : ℂ) :
    hermitePolynomialHEval (2 * n + 1) z * n.factorial =
      (-1 : ℂ) ^ n * (2 * n + 1).factorial * (2 * z) * kummerM (-(n : ℂ)) (3 / 2) (z ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermitePolynomialHEval_one, kummerM_of_zero_param]
  | one =>
    rw [kummerM_eq_sum_neg_nat, show 2 * 1 + 1 = 3 from rfl, hermitePolynomialHEval_three]
    simp [Finset.sum_range_succ, pochhammer_zero, pochhammer_one]
    ring
  | more n ih0 ih1 =>
    have K := kummerM_contiguous_a (a := -((n : ℂ) + 1)) (b := 3 / 2) (z := z ^ 2)
      Complex.three_div_two_ne_neg_natCast
    rw [show -((n : ℂ) + 1) - 1 = -((n : ℂ) + 2) by ring,
      show -((n : ℂ) + 1) + 1 = -(n : ℂ) by ring] at K
    have hrec := hermitePolynomialHEval_two_step (2 * n + 1) z
    rw [show 2 * n + 1 + 4 = 2 * (n + 2) + 1 by ring,
      show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring] at hrec
    have hf4 : ((2 * (n + 2) + 1).factorial : ℂ) =
        (2 * n + 5) * (2 * n + 4) * (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      rw [show 2 * (n + 2) + 1 = 2 * n + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hf2 : ((2 * (n + 1) + 1).factorial : ℂ) =
        (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hn2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [show n + 2 = n + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have hn1 : ((n + 1).factorial : ℂ) = (n + 1) * n.factorial := by
      simp only [Nat.factorial_succ]
      push_cast
      ring
    rw [hf2, hn1] at ih1
    rw [hf4, hn2]
    push_cast at ih0 ih1 hrec ⊢
    linear_combination (((n : ℂ) + 2) * (n + 1) * (n.factorial : ℂ)) * hrec +
      (((n : ℂ) + 2) * (4 * z ^ 2 - 8 * n - 14)) * ih1 -
      (8 * ((n : ℂ) + 1) ^ 2 * (2 * n + 3) * (n + 2)) * ih0 -
      (4 * (-1 : ℂ) ^ n * ((2 * n + 1).factorial : ℂ) * (2 * z) * (2 * n + 3) * (n + 2) *
        (2 * n + 2)) * K

/-- `M(-n, 1/2, z²) = (-1)ⁿ (n!/(2n)!) H_{2n}(z)` (DLMF 13.6.16), with the physicists' Hermite
polynomial. -/
@[dlmf 13.6.E16]
theorem kummerM_hermite_even (n : ℕ) (z : ℂ) :
    kummerM (-(n : ℂ)) (1 / 2) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial / (2 * n).factorial * hermitePolynomialHEval (2 * n) z := by
  have h := hermitePolynomialHEval_even_mul n z
  have hsq : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hf : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have this : ((2 * n).factorial : ℂ) * kummerM (-(n : ℂ)) (1 / 2) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial * hermitePolynomialHEval (2 * n) z := by
    linear_combination (-(-1 : ℂ) ^ n) * h -
      (((2 * n).factorial : ℂ) * kummerM (-(n : ℂ)) (1 / 2) (z ^ 2)) * hsq
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hf]
  linear_combination -this

/-- `M(-n, 3/2, z²) = (-1)ⁿ (n!/((2n+1)! 2z)) H_{2n+1}(z)` for `z ≠ 0` (DLMF 13.6.17), with the
physicists' Hermite polynomial. -/
@[dlmf 13.6.E17]
theorem kummerM_hermite_odd (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    kummerM (-(n : ℂ)) (3 / 2) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial / ((2 * n + 1).factorial * 2 * z) *
        hermitePolynomialHEval (2 * n + 1) z := by
  have h := hermitePolynomialHEval_odd_mul n z
  have hsq : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hf : ((2 * n + 1).factorial : ℂ) * 2 * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) two_ne_zero) hz
  have this : ((2 * n + 1).factorial : ℂ) * 2 * z * kummerM (-(n : ℂ)) (3 / 2) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial * hermitePolynomialHEval (2 * n + 1) z := by
    linear_combination (-(-1 : ℂ) ^ n) * h -
      (((2 * n + 1).factorial : ℂ) * 2 * z * kummerM (-(n : ℂ)) (3 / 2) (z ^ 2)) * hsq
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hf]
  linear_combination -this

/-- Tricomi U and Hermite polynomials. The left side depends only on `z ^ 2`, so the identity needs
`0 < Re z`. -/
@[dlmf 13.6.E18]
theorem kummerU_hermite (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hre : 0 < z.re) :
    kummerU (1 / 2 - n / 2) (3 / 2) (z ^ 2) =
      (2 : ℂ) ^ (-(n : ℂ)) * z⁻¹ * hermitePolynomialHEval n z := by
  have hz0 := slitPlane_ne_zero hz
  have hnp : ∀ (c : ℂ), 0 < c.re → ∀ k : ℕ, c ≠ -k := fun c hc k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h4 : ∀ m : ℕ, (2 : ℂ) ^ (-((2 * m : ℕ) : ℂ)) = ((4 : ℂ) ^ m)⁻¹ := fun m => by
    rw [cpow_neg, cpow_natCast, pow_mul]; norm_num
  have hf : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsq : ∀ m : ℕ, ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; simp
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [kummerU_kummer_transform_all _ _
      (slitPlane_ne_zero (Complex.sq_mem_slitPlane_of_re_pos hre)),
      show (1 : ℂ) / 2 - ((2 * m : ℕ) : ℂ) / 2 - 3 / 2 + 1 = -(m : ℂ) by push_cast; ring,
      show (2 : ℂ) - 3 / 2 = 1 / 2 by ring, show (1 : ℂ) - 3 / 2 = -1 / 2 by ring,
      sq_cpow_of_re_pos hre, show (2 : ℂ) * (-1 / 2) = -1 by ring, cpow_neg_one,
      kummerU_neg_nat m _ _ (hnp _ (by norm_num)), kummerM_hermite_even, pochhammer_half, h4]
    have := hf (2 * m); have := hf m
    have hsq2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [sq, hsq]
    field_simp
    linear_combination hermitePolynomialHEval (2 * m) z * hsq2
  · rw [show (1 : ℂ) / 2 - ((2 * m + 1 : ℕ) : ℂ) / 2 = -(m : ℂ) by push_cast; ring,
      kummerU_neg_nat m _ _ (hnp _ (by norm_num)), kummerM_hermite_odd m hz0,
      pochhammer_three_halves_factorial, cpow_neg, cpow_natCast, pow_succ, pow_mul]
    norm_num
    have := hf (2 * m + 1); have := hf m
    have hsq2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [sq, hsq]
    field_simp
    linear_combination hermitePolynomialHEval (2 * m + 1) z * hsq2

/-- Laguerre specialization of continued U, with a regular ordinary-M denominator. -/
@[dlmf 13.6.E19]
theorem kummerU_laguerrePolynomialL (n : ℕ) (α z : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) :
    kummerU (-(n : ℂ)) (α + 1) z =
      (-1 : ℂ) ^ n * pochhammer (α + 1) n * kummerM (-(n : ℂ)) (α + 1) z ∧
      kummerU (-(n : ℂ)) (α + 1) z = (-1 : ℂ) ^ n * n.factorial * laguerrePolynomialL α n z := by
  have h := kummerU_neg_nat n (α + 1) z hα
  refine ⟨h, ?_⟩
  rw [h, laguerrePolynomialL]
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Charlier specialization with nonzero scale and a regular ordinary-M denominator. -/
@[dlmf 13.6.E20]
theorem kummerU_charlier (n : ℕ) (z a : ℂ) (ha : a ≠ 0)
    (hz : ∀ k : ℕ, z - n + 1 ≠ -k) :
    kummerU (-(n : ℂ)) (z - n + 1) a =
      pochhammer (-z) n * kummerM (-(n : ℂ)) (z - n + 1) a ∧
      kummerU (-(n : ℂ)) (z - n + 1) a = a ^ n * DLMF.OrthogonalPolynomials.charlier a n z := by
  refine ⟨?_, ?_⟩
  · rw [kummerU_neg_nat n _ a hz]
    have hp := DLMF.Hypergeometric.pochhammer_reflect (-z) n
    rw [show 1 - -z - (n : ℂ) = z - n + 1 by ring] at hp
    have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [hp]
    linear_combination (pochhammer (-z) n * kummerM (-(n : ℂ)) (z - n + 1) a) * h1
  · rw [kummerU_neg_nat_sum, DLMF.OrthogonalPolynomials.charlier,
      DLMF.OrthogonalPolynomials.terminatingHypergeometric, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [show n + 1 - 1 - s = n - s by omega]
    have hc := pochhammer_neg_nat_sub_div n s hs'
    obtain ⟨t, rfl⟩ : ∃ t, n = s + t := ⟨n - s, by omega⟩
    rw [Nat.add_sub_cancel_left] at hc ⊢
    have hp := DLMF.Hypergeometric.pochhammer_reflect (-z) t
    rw [show 1 - -z - (t : ℂ) = z - ((s + t : ℕ) : ℂ) + 1 + s by push_cast; ring] at hp
    have hapow : a ^ (s + t) * (-a⁻¹) ^ t = (-1) ^ t * a ^ s := by
      rw [neg_pow, pow_add, inv_pow]
      field_simp
    have hsgn := neg_one_pow_add_mul_pow s t
    have h1 : ((-1 : ℂ) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; simp
    have hf2 : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
    rw [neg_pow a s, ← hc, hp]
    calc (-1 : ℂ) ^ (s + t) * (pochhammer (-((s + t : ℕ) : ℂ)) t * (-1) ^ t / t.factorial *
          ((-1) ^ t * pochhammer (-z) t) * ((-1) ^ s * a ^ s))
        = ((-1 : ℂ) ^ (s + t) * (-1) ^ s) * ((-1) ^ t * (-1) ^ t) *
            pochhammer (-((s + t : ℕ) : ℂ)) t /
          t.factorial * pochhammer (-z) t * a ^ s := by ring
      _ = _ := by
        rw [hsgn, h1]
        linear_combination (-(pochhammer (-((s + t : ℕ) : ℂ)) t * pochhammer (-z) t /
            t.factorial)) * hapow

/-- The terminating `₂F₀` expression for polynomial Tricomi U.
A nonterminating `₂F₀` is generally divergent and cannot be interpreted as
Mathlib's ordinary regularized hypergeometric power-series sum. -/
@[dlmf 13.6.E21]
theorem kummerU_eq_twoFzero (n : ℕ) (b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kummerU (-(n : ℂ)) b z =
      z ^ n * regularizedHGFun {-(n : ℂ), -(n : ℂ) - b + 1}
        (∅ : Multiset ℂ) (-z⁻¹) := by
  have hz0 := slitPlane_ne_zero hz
  have hfin : regularizedHGFun {-(n : ℂ), -(n : ℂ) - b + 1} (∅ : Multiset ℂ) (-z⁻¹) =
      ∑ k ∈ Finset.range (n + 1),
        pochhammer (-(n : ℂ)) k * pochhammer (-(n : ℂ) - b + 1) k / k.factorial * (-z⁻¹) ^ k := by
    rw [regularizedHGFun_eq_tsum, tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [regularizedHGFunCoeff, pochhammer]
    · intro k hk
      have hk' : n < k := by simpa using hk
      simp [regularizedHGFunCoeff, hk']
  rw [hfin, kummerU_neg_nat_sum, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [show n + 1 - 1 - s = n - s by omega]
  have hc := pochhammer_neg_nat_sub_div n s hs'
  have hp := DLMF.Hypergeometric.pochhammer_reflect (b + s) (n - s)
  rw [show (1 : ℂ) - (b + s) - ((n - s : ℕ) : ℂ) = -(n : ℂ) - b + 1 by
    push_cast [Nat.cast_sub hs']; ring] at hp
  obtain ⟨t, rfl⟩ : ∃ t, n = s + t := ⟨n - s, by omega⟩
  rw [Nat.add_sub_cancel_left] at hc hp ⊢
  have hzpow : z ^ (s + t) * (-z⁻¹) ^ t = (-1) ^ t * z ^ s := by
    rw [neg_pow, pow_add, inv_pow]
    field_simp
  have hsgn := neg_one_pow_add_mul_pow s t
  have hf2 : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [neg_pow z s, ← hc, hp]
  calc (-1 : ℂ) ^ (s + t) * (pochhammer (-((s + t : ℕ) : ℂ)) t * (-1) ^ t / t.factorial *
        pochhammer (b + s) t * ((-1) ^ s * z ^ s))
      = ((-1 : ℂ) ^ (s + t) * (-1) ^ s) * pochhammer (-((s + t : ℕ) : ℂ)) t *
          (-1) ^ t / t.factorial *
        pochhammer (b + s) t * z ^ s := by ring
    _ = _ := by
      rw [hsgn]
      linear_combination (-(pochhammer (-((s + t : ℕ) : ℂ)) t * (-1) ^ t * pochhammer (b + s) t /
        t.factorial)) * hzpow

/-- `M_{0,1/2}(2z) = 2 sinh z` for `z` in the slit plane (DLMF 13.18.1). -/
@[dlmf 13.18.E1]
theorem whittakerM_sinh {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM 0 (1 / 2) (2 * z) = 2 * sinh z := by
  have hz0 : z ≠ 0 := by
    intro h
    exact slitPlane_ne_zero hz (by simp [h])
  unfold whittakerM
  have hμ : (1 / 2 : ℂ) - 0 + 1 / 2 = 1 := by ring
  have hb : (1 : ℂ) + 2 * (1 / 2) = 2 := by ring
  have hr : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [hμ, hb, hr, cpow_one, kummerM_one_two z hz0]
  have : exp (-(2 * z) / 2) = exp (-z) := by ring_nf
  rw [this]
  field_simp [hz0]
  rw [← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- For `z` in the slit plane, `M_{κ,κ-1/2}(z) = W_{κ,κ-1/2}(z) = W_{κ,-κ+1/2}(z) = e^{-z/2} z^κ`
(DLMF 13.18.2). -/
@[dlmf 13.18.E2]
theorem whittakerM_exp (κ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (κ - 1 / 2) z = exp (-z / 2) * z ^ κ ∧
      whittakerW κ (κ - 1 / 2) z = exp (-z / 2) * z ^ κ ∧
      whittakerW κ (-κ + 1 / 2) z = exp (-z / 2) * z ^ κ := by
  have hz0 := slitPlane_ne_zero hz
  refine ⟨?_, ?_, ?_⟩
  · unfold whittakerM
    rw [show κ - 1 / 2 - κ + 1 / 2 = 0 by ring, kummerM_of_zero_param,
      show κ - 1 / 2 + 1 / 2 = κ by ring, mul_one]
  · unfold whittakerW
    rw [show 1 / 2 + (κ - 1 / 2) - κ = 0 by ring, kummerU_zero,
      show 1 / 2 + (κ - 1 / 2) = κ by ring, mul_one]
  · unfold whittakerW
    rw [show 1 / 2 + (-κ + 1 / 2) - κ = 1 - 2 * κ by ring,
      show 1 + 2 * (-κ + 1 / 2) = (1 - 2 * κ) + 1 by ring, kummerU_shift_one _ hz, mul_assoc,
      ← cpow_add _ _ hz0]
    congr 2
    ring

/-- An exponential Whittaker-M specialization with a regular denominator parameter. -/
@[dlmf 13.18.E3]
theorem whittakerM_exp_neg (κ : ℂ) {z : ℂ}
    (hκ : ∀ k : ℕ, -2 * κ ≠ -k) :
    whittakerM κ (-κ - 1 / 2) z = exp (z / 2) * z ^ (-κ) := by
  unfold whittakerM
  rw [show -κ - 1 / 2 - κ + 1 / 2 = -2 * κ by ring, show 1 + 2 * (-κ - 1 / 2) = -2 * κ by ring,
    kummerM_self hκ, show -κ - 1 / 2 + 1 / 2 = -κ by ring]
  have : exp (-z / 2) * exp z = exp (z / 2) := by rw [← exp_add]; ring_nf
  rw [← this]
  ring

/-- Whittaker M and the lower incomplete Gamma function. At `μ = 0` the right side is the
removable limit `2μ γ(2μ,z) → 1`, which the totalized `lowerIncompleteGamma` does not take. -/
@[dlmf 13.18.E4]
theorem whittakerM_lowerIncompleteGamma (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hμ : ∀ k : ℕ, 1 + 2 * μ ≠ -k) (hμ0 : μ ≠ 0) :
    whittakerM (μ - 1 / 2) μ z =
      2 * μ * exp (z / 2) * z ^ (1 / 2 - μ) * lowerIncompleteGamma (2 * μ) z := by
  have hz0 := slitPlane_ne_zero hz
  unfold whittakerM lowerIncompleteGamma
  have hden : ∀ k : ℕ, 2 * μ + 1 ≠ -k := fun k h => hμ k (by rw [← h]; ring)
  rw [kummerM_kummer_transform hden, show 2 * μ + 1 - 2 * μ = 1 by ring, neg_neg,
    show μ - (μ - 1 / 2) + 1 / 2 = 1 by ring, show 2 * μ + 1 = 1 + 2 * μ by ring]
  have hp : z ^ (1 / 2 - μ) * z ^ (2 * μ) = z ^ (μ + 1 / 2) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have he : exp (z / 2) * exp (-z) = exp (-z / 2) := by rw [← exp_add]; ring_nf
  have h2 : (2 : ℂ) * μ ≠ 0 := mul_ne_zero two_ne_zero hμ0
  rw [← hp, ← he]
  field_simp

/-- `W_{μ-1/2,μ}(z) = e^{z/2} z^{1/2-μ} Γ(2μ, z)` for `z` in the slit plane (DLMF 13.18.5). -/
@[dlmf 13.18.E5]
theorem whittakerW_upperIncompleteGamma (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerW (μ - 1 / 2) μ z =
      exp (z / 2) * z ^ (1 / 2 - μ) * upperIncompleteGamma (2 * μ) z := by
  have hz0 := slitPlane_ne_zero hz
  unfold whittakerW upperIncompleteGamma
  rw [kummerU_kummer_transform_all (1 - 2 * μ) _ (slitPlane_ne_zero hz), show 1 / 2 + μ -
      (μ - 1 / 2) = 1 by ring,
    show 1 - 2 * μ - (1 - 2 * μ) + 1 = 1 by ring, show (2 : ℂ) - (1 - 2 * μ) = 1 + 2 * μ by ring,
    show (1 : ℂ) - (1 - 2 * μ) = 2 * μ by ring]
  have hp : z ^ (1 / 2 - μ) * z ^ (2 * μ) = z ^ (1 / 2 + μ) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have he : exp (z / 2) * exp (-z) = exp (-z / 2) := by rw [← exp_add]; ring_nf
  rw [← hp, ← he]
  ring

/-- Whittaker function and error functions. The left side depends only on `z ^ 2`, so the identity
needs `0 < Re z`. -/
@[dlmf 13.18.E6]
theorem whittakerM_erf {z : ℂ} (hz : z ∈ slitPlane) (hre : 0 < z.re) :
    whittakerM (-1 / 4) (1 / 4) (z ^ 2) =
      (1 / 2) * exp (z ^ 2 / 2) * (Real.sqrt π : ℂ) * z ^ (1 / 2 : ℂ) * erf z := by
  have hz0 := slitPlane_ne_zero hz
  have h32 : ∀ k : ℕ, (3 / 2 : ℂ) ≠ -k := fun k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  unfold whittakerM
  rw [show (1 / 4 : ℂ) - (-1 / 4) + 1 / 2 = 1 by ring,
    show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by ring, kummerM_kummer_transform h32,
    show (3 / 2 : ℂ) - 1 = 1 / 2 by ring, kummerM_erf hz0,
    sq_cpow_of_re_pos hre, show (2 : ℂ) * (1 / 4 + 1 / 2) = 1 + 1 / 2 by ring,
    cpow_add _ _ hz0, cpow_one]
  have he : exp (-z ^ 2 / 2) * exp (z ^ 2) = exp (z ^ 2 / 2) := by rw [← exp_add]; ring_nf
  rw [← he]
  field_simp

/-- Whittaker function and error functions. The left side depends only on `z ^ 2`, so the identity
needs `0 < Re z`. -/
@[dlmf 13.18.E7]
theorem whittakerW_erfc {z : ℂ} (hz : z ∈ slitPlane) (hre : 0 < z.re) :
    whittakerW (-1 / 4) (1 / 4) (z ^ 2) =
      exp (z ^ 2 / 2) * (Real.sqrt π : ℂ) * z ^ (1 / 2 : ℂ) * erfc z := by
  have hz0 := slitPlane_ne_zero hz
  have hz2 := slitPlane_ne_zero (Complex.sq_mem_slitPlane_of_re_pos hre)
  unfold whittakerW
  rw [show (1 / 2 : ℂ) + 1 / 4 - -1 / 4 = 1 by ring, show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by ring,
    kummerU_kummer_transform_all 1 (3 / 2) hz2, show (1 : ℂ) - 3 / 2 + 1 = 1 / 2 by ring,
    show (2 : ℂ) - 3 / 2 = 1 / 2 by ring, kummerU_erfc hz hre, sq_cpow_of_re_pos hre,
    sq_cpow_of_re_pos hre, show (2 : ℂ) * (1 / 2 + 1 / 4) = 1 + 1 / 2 by ring,
    show (2 : ℂ) * (1 - 3 / 2) = -1 by ring, cpow_neg_one, cpow_add _ _ hz0, cpow_one]
  have he : exp (-z ^ 2 / 2) * exp (z ^ 2) = exp (z ^ 2 / 2) := by
    rw [← exp_add]; ring_nf
  rw [← he]
  field_simp

/-- `M_{0,ν}(2z) = 2^{2ν+1/2} Γ(1 + ν) √z I_ν(z)` for `z` in the slit plane and `2ν + 1 ∉ -ℕ`
(DLMF 13.18.8). -/
@[dlmf 13.18.E8]
theorem whittakerM_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hν : ∀ k : ℕ, 1 + 2 * ν ≠ -k) :
    whittakerM 0 ν (2 * z) =
      (2 : ℂ) ^ (2 * ν + 1 / 2) * Gamma (1 + ν) * z ^ (1 / 2 : ℂ) * besselI ν z := by
  have hz0 := slitPlane_ne_zero hz
  unfold whittakerM
  rw [show ν - 0 + 1 / 2 = ν + 1 / 2 by ring, show 1 + 2 * ν = 2 * ν + 1 by ring,
    kummerM_besselI ν z hz hν]
  have h2 : (2 * z) ^ (ν + 1 / 2) = (2 : ℂ) ^ (ν + 1 / 2) * z ^ (ν + 1 / 2) := by
    have := ofReal_mul_cpow_of_pos (r := 2) two_pos hz0 (ν + 1 / 2)
    simpa using this
  have h3 : (z / 2) ^ (-ν) = (2 : ℂ) ^ ν * z ^ (-ν) := by
    have := ofReal_mul_cpow_of_pos (r := 1 / 2) (by norm_num) hz0 (-ν)
    rw [show ((1 / 2 : ℝ) : ℂ) * z = z / 2 by push_cast; ring] at this
    rw [this]
    have h2arg : (2 : ℂ).arg ≠ π := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne
    have h12 : ((1 / 2 : ℝ) : ℂ) ^ (-ν) = (2 : ℂ) ^ ν := by
      rw [cpow_neg, show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
        inv_cpow _ _ h2arg, inv_inv]
    rw [h12]
  have h4 : (2 : ℂ) ^ (ν + 1 / 2) * (2 : ℂ) ^ ν = (2 : ℂ) ^ (2 * ν + 1 / 2) := by
    rw [← cpow_add _ _ two_ne_zero]; ring_nf
  have h5 : z ^ (ν + 1 / 2) * z ^ (-ν) = z ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have he : exp (-(2 * z) / 2) * exp z = 1 := by rw [← exp_add]; ring_nf; simp
  rw [h2, h3, ← h4, ← h5]
  linear_combination (2 : ℂ) ^ (ν + 1 / 2) * 2 ^ ν * z ^ (ν + 1 / 2) * z ^ (-ν) *
    Gamma (1 + ν) * besselI ν z * he

/-- `W_{0,ν}(2z) = (2z/π)^{1/2} K_ν(z)` for `z` in the slit plane (DLMF 13.18.9). -/
@[dlmf 13.18.E9]
theorem whittakerW_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerW 0 ν (2 * z) =
      ((2 * z) / π) ^ (1 / 2 : ℂ) * besselK ν z := by
  have hz0 := slitPlane_ne_zero hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hU := kummerU_besselK ν z hz
  rw [whittakerW, show 1 / 2 + ν - 0 = ν + 1 / 2 by ring, show 1 + 2 * ν = 2 * ν + 1 by ring, hU]
  have hsplit :
      ((2 * z) / π) ^ (1 / 2 : ℂ) = ((1 / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (2 * z) ^ (1 / 2 : ℂ) := by
    rw [← ofReal_mul_cpow' (by positivity) h2z]; push_cast; ring_nf
  have hsq : ((1 / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 / (Real.sqrt π : ℂ) := by
    rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / π),
      ← Real.sqrt_eq_rpow, Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_one]
    push_cast; ring
  have hp : (2 * z) ^ (1 / 2 + ν) * (2 * z) ^ (-ν) = (2 * z) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ h2z]; ring_nf
  have he : exp (-(2 * z) / 2) * exp z = 1 := by rw [← exp_add]; ring_nf; simp
  rw [hsplit, hsq]
  linear_combination (1 / (Real.sqrt π : ℂ) * (2 * z) ^ (1 / 2 + ν) * (2 * z) ^ (-ν) *
    besselK ν z) * he + (1 / (Real.sqrt π : ℂ) * besselK ν z) * hp

/-- Whittaker function and Hermite polynomials. The left side depends only on `z ^ 2`, so the
identity needs `0 < Re z`. -/
@[dlmf 13.18.E14]
theorem whittakerM_hermite_even (n : ℕ) {z : ℂ} (hre : 0 < z.re) :
    whittakerM (1 / 4 + n) (-1 / 4) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial / (2 * n).factorial * exp (-z ^ 2 / 2) *
        z ^ (1 / 2 : ℂ) * hermitePolynomialHEval (2 * n) z := by
  unfold whittakerM
  rw [show (-1 / 4 : ℂ) - (1 / 4 + n) + 1 / 2 = -(n : ℂ) by ring,
    show (1 : ℂ) + 2 * (-1 / 4) = 1 / 2 by ring, kummerM_hermite_even,
    sq_cpow_of_re_pos hre, show (2 : ℂ) * (-1 / 4 + 1 / 2) = 1 / 2 by ring]
  ring

/-- Whittaker function and Hermite polynomials. The left side depends only on `z ^ 2`, so the
identity needs `0 < Re z`. -/
@[dlmf 13.18.E15]
theorem whittakerM_hermite_odd (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hre : 0 < z.re) :
    whittakerM (3 / 4 + n) (1 / 4) (z ^ 2) =
      (-1 : ℂ) ^ n * n.factorial / (2 * n + 1).factorial *
        exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) / 2 * hermitePolynomialHEval (2 * n + 1) z := by
  have hz0 := slitPlane_ne_zero hz
  unfold whittakerM
  rw [show (1 / 4 : ℂ) - (3 / 4 + n) + 1 / 2 = -(n : ℂ) by ring,
    show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by ring, kummerM_hermite_odd n hz0,
    sq_cpow_of_re_pos hre, show (2 : ℂ) * (1 / 4 + 1 / 2) = 1 + 1 / 2 by ring,
    cpow_add _ _ hz0, cpow_one]
  have hf : ((2 * n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Whittaker function and Hermite polynomials. The left side depends only on `z ^ 2`, so the
identity needs `0 < Re z`. -/
@[dlmf 13.18.E16]
theorem whittakerW_hermite (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hre : 0 < z.re) :
    whittakerW (1 / 4 + n / 2) (1 / 4) (z ^ 2) =
      (2 : ℂ) ^ (-(n : ℂ)) * exp (-z ^ 2 / 2) * z ^ (1 / 2 : ℂ) * hermitePolynomialHEval n z := by
  have hz0 := slitPlane_ne_zero hz
  unfold whittakerW
  rw [show (1 / 2 : ℂ) + 1 / 4 - (1 / 4 + n / 2) = 1 / 2 - n / 2 by ring,
    show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by ring, kummerU_hermite n hz hre, sq_cpow_of_re_pos hre,
    show (2 : ℂ) * (1 / 2 + 1 / 4) = 1 + 1 / 2 by ring, cpow_add _ _ hz0, cpow_one]
  field_simp

/-- Laguerre specialization of W with a regular Kummer-M denominator. -/
@[dlmf 13.18.E17]
theorem whittakerW_laguerrePolynomialL (α : ℂ) (n : ℕ) {z : ℂ}
    (hα : ∀ k : ℕ, α + 1 ≠ -k) :
    whittakerW (α / 2 + 1 / 2 + n) (α / 2) z =
      (-1 : ℂ) ^ n * pochhammer (α + 1) n * whittakerM (α / 2 + 1 / 2 + n) (α / 2) z ∧
      whittakerW (α / 2 + 1 / 2 + n) (α / 2) z =
        (-1 : ℂ) ^ n * n.factorial * exp (-z / 2) * z ^ (α / 2 + 1 / 2) *
            laguerrePolynomialL α n z := by
  obtain ⟨h1, h2⟩ := kummerU_laguerrePolynomialL n α z hα
  unfold whittakerW whittakerM
  rw [show 1 / 2 + α / 2 - (α / 2 + 1 / 2 + n) = -(n : ℂ) by ring,
    show α / 2 - (α / 2 + 1 / 2 + n) + 1 / 2 = -(n : ℂ) by ring,
    show 1 + 2 * (α / 2) = α + 1 by ring, show 1 / 2 + α / 2 = α / 2 + 1 / 2 by ring]
  refine ⟨?_, ?_⟩
  · rw [h1]; ring
  · rw [h2]; ring

end DLMF.Confluent
