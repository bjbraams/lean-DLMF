/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
import DLMF.Hypergeometric.Basic.Pochhammer
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.Algebra.Group.ForwardDiff

/-!
# The finite classical Karlsson–Minton sum

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
(7.73)–(7.93), in particular (7.80), pp. 7-15–7-17.
Integral shifts have total weight `M`; all retained lower factors, rather
than every possible lower factor, are required nonzero.

## Main results

* `generalizedHypergeometricTruncated_karlsson_minton`: The terminating classical Karlsson–Minton
  evaluation, Rao–Lakshminarayanan (7.80)
-/

public noncomputable section

open Finset Polynomial
open scoped Nat

namespace DLMF.Hypergeometric

/-- The terminating classical Karlsson–Minton evaluation,
Rao–Lakshminarayanan (7.80). Empty parameter lists are allowed. -/
theorem generalizedHypergeometricTruncated_karlsson_minton {p : ℕ}
    (b : Fin p → ℂ) (m : Fin p → ℕ)
    (hreg : ∀ k ≤ ∑ i, m i, pochhammerProduct (parametersOfFin b) k ≠ 0) :
    generalizedHypergeometricTruncated (∑ i, m i)
      (-((∑ i, m i : ℕ) : ℂ) ::ₘ parametersOfFin (fun i => b i + (m i : ℂ)))
      (parametersOfFin b) 1 =
        (-1 : ℂ) ^ (∑ i, m i) * ((∑ i, m i : ℕ).factorial : ℂ) /
          ∏ i, pochhammer (b i) (m i) := by
  let M := ∑ i, m i
  let D := ∏ i, pochhammer (b i) (m i)
  let Q (i : Fin p) := (ascPochhammer ℂ (m i)).comp (X + C (b i))
  let P := ∏ i, Q i
  have hQ (i : Fin p) : (Q i).Monic :=
    (monic_ascPochhammer ℂ (m i)).comp (monic_X_add_C (b i))
      (by simp)
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => hQ i
  have hdeg : P.natDegree = M := by
    change (∏ i, Q i).natDegree = _
    rw [natDegree_prod_of_monic Finset.univ Q (fun i _ => hQ i)]
    simp [Q, natDegree_comp, ascPochhammer_natDegree, M]
  have hPeval (k : ℕ) : P.eval (k : ℂ) = ∏ i, pochhammer (b i + (k : ℂ)) (m i) := by
    change (∏ i, Q i).eval (k : ℂ) = _
    rw [eval_prod]
    simp [Q, eval_comp, pochhammer, add_comm]
  have hprod (v : Fin p → ℂ) (k : ℕ) :
      pochhammerProduct (parametersOfFin v) k = ∏ i, pochhammer (v i) k := by
    simp [pochhammerProduct, parametersOfFin, List.map_ofFn, List.prod_ofFn]
  have hm (i : Fin p) : m i ≤ M := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
  have hregi (k : ℕ) (hk : k ≤ M) (i : Fin p) : pochhammer (b i) k ≠ 0 := by
    have h := hreg k hk
    rw [hprod] at h
    exact fun hi => h (prod_eq_zero (mem_univ i) hi)
  have hratio (k : ℕ) (hk : k ≤ M) (i : Fin p) :
      pochhammer (b i + (m i : ℂ)) k / pochhammer (b i) k =
        pochhammer (b i + (k : ℂ)) (m i) / pochhammer (b i) (m i) := by
    have h := pochhammer_add (b i) (m i) k
    rw [Nat.add_comm (m i) k, pochhammer_add] at h
    field_simp [hregi k hk i, hregi (m i) (hm i) i]
    linear_combination -h
  have hbin (k : ℕ) : pochhammer (-(M : ℂ)) k / (k ! : ℂ) =
      (-1 : ℂ) ^ k * (M.choose k : ℂ) := by
    rw [pochhammer_neg_coe_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have hcoeff (k : ℕ) (hk : k ∈ range (M + 1)) :
      generalizedHypergeometricCoeff (-(M : ℂ) ::ₘ parametersOfFin
        (fun i => b i + (m i : ℂ))) (parametersOfFin b) k =
        (-1 : ℂ) ^ k * (M.choose k : ℂ) * P.eval (k : ℂ) / D := by
    have hk' : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hC :
        pochhammerProduct (-(M : ℂ) ::ₘ parametersOfFin (fun i => b i + (m i : ℂ))) k =
          pochhammer (-(M : ℂ)) k * pochhammerProduct
            (parametersOfFin (fun i => b i + (m i : ℂ))) k := by
      simp only [pochhammerProduct, Multiset.map_cons, Multiset.prod_cons]
    rw [generalizedHypergeometricCoeff, hC, mul_comm (pochhammer (-(M : ℂ)) k),
      ← div_mul_div_comm, hbin, hprod, hprod, ← prod_div_distrib, hPeval]
    have hRat : (∏ i, pochhammer (b i + (m i : ℂ)) k / pochhammer (b i) k) =
        (∏ i, pochhammer (b i + (k : ℂ)) (m i)) / D := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i _ => hratio k hk' i
    rw [hRat]
    ring
  have hAlt := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum M P.eval (1 : ℂ) 0
  have hDiff := P.fwdDiff_iter_degree_eq_factorial
  rw [hdeg, show P.leadingCoeff = 1 from hP, one_smul] at hDiff
  rw [hDiff] at hAlt
  have hS : (∑ k ∈ range (M + 1), (-1 : ℂ) ^ k * (M.choose k : ℂ) * P.eval (k : ℂ)) =
      (-1 : ℂ) ^ M * (M ! : ℂ) := by
    simpa only [zero_add, nsmul_eq_mul, mul_one, Pi.natCast_apply] using hAlt.symm
  change generalizedHypergeometricTruncated M (-(M : ℂ) ::ₘ parametersOfFin
      (fun i => b i + (m i : ℂ))) (parametersOfFin b) 1 = (-1 : ℂ) ^ M * (M ! : ℂ) / D
  rw [generalizedHypergeometricTruncated]
  simp only [one_pow, mul_one]
  rw [sum_congr rfl hcoeff, ← sum_div, hS]

end DLMF.Hypergeometric
