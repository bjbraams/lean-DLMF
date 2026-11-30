/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Confluent.Basic.KummerProperties

/-!
# Classical continued fractions (DLMF §18.13)

The Chebyshev, Legendre, Laguerre and Hermite polynomials as denominators of continued
fractions (DLMF §18.13), using Mathlib's generalized continued fractions and continuants.

## Main definitions

* `polynomialFraction`: a generalized continued fraction with zero integer part and prescribed
  partial numerators and denominators.

## Main results

* `chebyshevT_continued_fraction`, `chebyshevU_continued_fraction`: DLMF 18.13.1 and 18.13.2.
* `legendre_continued_fraction`: DLMF 18.13.3.
* `laguerrePolynomialL_continued_fraction`: DLMF 18.13.4.
* `hermitePolynomialH_continued_fraction`: DLMF 18.13.5.
-/

public section

open Complex Polynomial MeasureTheory Filter
open scoped Real Nat Topology
open DLMF.Hypergeometric
open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- A generalized continued fraction with zero integer part and prescribed
partial numerators and denominators, using Mathlib's continuants. -/
@[expose]
def polynomialFraction (a b : ℕ → ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.ofStream (fun k => ⟨a k, b k⟩)

/-- The initial denominator does not depend on the first partial numerator. -/
theorem polynomialFraction_dens_one (a b : ℕ → ℂ) :
    (polynomialFraction a b).dens 1 = b 0 :=
  GenContFract.first_den_eq (g := polynomialFraction a b) (gp := ⟨a 0, b 0⟩) (by rfl)

/-- Mathlib's denominator recurrence specialized to the prescribed stream. -/
theorem polynomialFraction_dens_step (a b : ℕ → ℂ) (n : ℕ) :
    (polynomialFraction a b).dens (n + 2) =
      b (n + 1) * (polynomialFraction a b).dens (n + 1) +
        a (n + 1) * (polynomialFraction a b).dens n :=
  GenContFract.dens_recurrence (g := polynomialFraction a b) (n := n)
    (gp := ⟨a (n + 1), b (n + 1)⟩) (by rfl) rfl rfl

/-- The Chebyshev polynomials `T_n` as denominators of a continued fraction (DLMF 18.13.1):
`(polynomialFraction (fun _ => -1) (fun k => if k = 0 then x else 2 * x)).dens n = (Chebyshev.T
ℂ n).eval x`. -/
@[dlmf 18.13.E1]
theorem chebyshevT_continued_fraction (n : ℕ) (x : ℂ) :
    (polynomialFraction (fun _ => -1) (fun k => if k = 0 then x else 2 * x)).dens n =
      (Chebyshev.T ℂ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [polynomialFraction_dens_one]
  | more n ih0 ih1 =>
    rw [polynomialFraction_dens_step, ih0, ih1]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

/-- The Chebyshev polynomials `U_n` as denominators of a continued fraction (DLMF 18.13.2):
`(polynomialFraction (fun _ => -1) (fun _ => 2 * x)).dens n = (Chebyshev.U ℂ n).eval x`. -/
@[dlmf 18.13.E2]
theorem chebyshevU_continued_fraction (n : ℕ) (x : ℂ) :
    (polynomialFraction (fun _ => -1) (fun _ => 2 * x)).dens n = (Chebyshev.U ℂ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [polynomialFraction_dens_one]
  | more n ih0 ih1 =>
    rw [polynomialFraction_dens_step, ih0, ih1]
    push_cast
    rw [Chebyshev.U_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

/-- The Legendre polynomials as denominators of a continued fraction (DLMF 18.13.3):
`(polynomialFraction (fun k => if k = 0 then a else -(k : ℂ) / (k + 1)) (fun k => (2 * k + 1 :
ℂ) / (k + 1) * x)).dens n = legendrePolynomialP n x`. -/
@[dlmf 18.13.E3]
theorem legendre_continued_fraction (a : ℂ) (n : ℕ) (x : ℂ) :
    (polynomialFraction (fun k => if k = 0 then a else -(k : ℂ) / (k + 1))
      (fun k => (2 * k + 1 : ℂ) / (k + 1) * x)).dens n = legendrePolynomialP n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendrePolynomialP_zero]
  | one => simp [polynomialFraction_dens_one]
  | more n ih0 ih1 =>
    rw [polynomialFraction_dens_step, ih0, ih1]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    push_cast
    have hn : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    calc
      _ = ((2 * n + 3) * x * legendrePolynomialP (n + 1) x - (n + 1) *
          legendrePolynomialP n x) / (n + 2)
          := by ring
      _ = _ := (div_eq_iff hn).mpr (by linear_combination -(legendrePolynomialP_recurrence n x))

/-- The Laguerre polynomials `L_n^{(0)}` as denominators of a continued fraction (DLMF 18.13.4):
`(polynomialFraction (fun k => if k = 0 then a else -(k : ℂ) / (k + 1)) (fun k => (2 * k + 1 -
x) / (k + 1))).dens n = laguerrePolynomialL 0 n x`. -/
@[dlmf 18.13.E4]
theorem laguerrePolynomialL_continued_fraction (a : ℂ) (n : ℕ) (x : ℂ) :
    (polynomialFraction (fun k => if k = 0 then a else -(k : ℂ) / (k + 1))
      (fun k => (2 * k + 1 - x) / (k + 1))).dens n = laguerrePolynomialL 0 n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 : laguerrePolynomialL 0 1 x = 1 - x := by
      rw [laguerrePolynomialL, show -((1 : ℕ) : ℂ) = -(1 : ℂ) by norm_num,
        show -(1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, kummerM_eq_sum_neg_nat]
      simp [Finset.sum_range_succ, pochhammer_one, pochhammer_zero]
      ring
    rw [polynomialFraction_dens_one, h1]
    simp
  | more n ih0 ih1 =>
    rw [polynomialFraction_dens_step, ih0, ih1]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    push_cast
    have hn : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have hrec := laguerrePolynomialL_recurrence (α := 0) (by simp) n x
    calc
      _ = ((2 * n + 3 - x) * laguerrePolynomialL 0 (n + 1) x - (n + 1) *
          laguerrePolynomialL 0 n x) / (n + 2)
          := by ring
      _ = _ := (div_eq_iff hn).mpr (by linear_combination -hrec)

/-- The Hermite polynomials as denominators of a continued fraction (DLMF 18.13.5):
`(polynomialFraction (fun k => if k = 0 then 1 else -2 * (k : ℂ)) (fun _ => 2 * x)).dens n =
aeval x (hermitePolynomialH n)`. -/
@[dlmf 18.13.E5]
theorem hermitePolynomialH_continued_fraction (n : ℕ) (x : ℂ) :
    (polynomialFraction (fun k => if k = 0 then 1 else -2 * (k : ℂ))
      (fun _ => 2 * x)).dens n = aeval x (hermitePolynomialH n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [polynomialFraction_dens_one, hermitePolynomialH_one, map_mul,
             map_ofNat, aeval_X]
  | more n ih0 ih1 =>
    rw [polynomialFraction_dens_step, ih0, ih1, hermitePolynomialH_recurrence]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
      map_sub, map_mul, map_ofNat, aeval_X, aeval_C]
    push_cast
    ring


end DLMF.OrthogonalPolynomials
