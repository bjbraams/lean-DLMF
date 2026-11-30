/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialEquations
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# The ordinary terminating hypergeometric differential equation

Temme, *Special Functions* (1996), Chapter 5, (5.29)–(5.30), pp. 124–125. Lower poles beyond the
retained polynomial degree are
allowed. At such parameters the finite ordinary polynomial differs from the
Gamma-product totalization of the principal continued function.

## Main results

* `generalizedHypergeometricTruncated_theta_ode`: A terminating ordinary polynomial solves the theta
  equation whenever every retained denominator is nonzero, Temme (5.29)–(5.30)
-/

public noncomputable section

open Complex Filter Set Finset Polynomial FormalMultilinearSeries
open scoped Topology ENNReal

namespace DLMF.Hypergeometric

/-- A terminating ordinary polynomial solves the theta equation whenever every
retained denominator is nonzero, Temme (5.29)–(5.30).
No global lower-parameter exclusion or bound on the numbers of parameters is needed. -/
theorem generalizedHypergeometricTruncated_theta_ode (N : ℕ) (a b : Multiset ℂ)
    (hupper : -(N : ℂ) ∈ a)
    (hreg : ∀ k ≤ N, pochhammerProduct b k ≠ 0) (z : ℂ) :
    GeneralizedODESolution a b (generalizedHypergeometricTruncated N a b) z := by
  have hzero (k : ℕ) (hk : N < k) : generalizedHypergeometricCoeff a b k = 0 := by
    have hP : pochhammerProduct a k = 0 := by
      unfold pochhammerProduct
      apply Multiset.prod_eq_zero
      exact Multiset.mem_map.mpr ⟨-(N : ℂ), hupper, pochhammer_neg_nat_eq_zero hk⟩
    simp only [generalizedHypergeometricCoeff, hP, zero_div]
  have hr : (ofScalars ℂ (generalizedHypergeometricCoeff a b)).radius = ⊤ := by
    apply radius_eq_top_of_eventually_eq_zero
    filter_upwards [eventually_gt_atTop N] with k hk
    exact ofScalars_eq_zero_of_scalar_zero ℂ (hzero k hk)
  have hs (w : ℂ) : HasSum (fun k => generalizedHypergeometricCoeff a b k * w ^ k)
      (generalizedHypergeometricTruncated N a b w) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [hzero k (by omega), zero_mul]
  have hp : HasFPowerSeriesOnBall (generalizedHypergeometricTruncated N a b)
      (ofScalars ℂ (generalizedHypergeometricCoeff a b)) 0 ⊤ := by
    constructor
    · simp [hr]
    · simp
    · intro w _
      simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm]
        using hs w
  have hprod (c : Multiset ℂ) (k : ℕ) : pochhammerProduct c (k + 1) =
      pochhammerProduct c k * (c.map fun x => x + (k : ℂ)).prod := by
    unfold pochhammerProduct
    rw [← Multiset.prod_map_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => pochhammer_succ x k)
  have hcoef (k : ℕ) : (generalizedThetaB b).eval ((k + 1 : ℕ) : ℂ) *
      generalizedHypergeometricCoeff a b (k + 1) =
      (generalizedThetaA a).eval (k : ℂ) * generalizedHypergeometricCoeff a b k := by
    simp only [generalizedThetaB, generalizedThetaA, eval_mul, eval_X, eval_multiset_prod,
      Multiset.map_map, Function.comp_def, eval_add, eval_C]
    push_cast
    simp_rw [show ∀ x : ℂ, (k : ℂ) + 1 + (x - 1) = x + k by intro x; ring,
      show ∀ x : ℂ, (k : ℂ) + x = x + k by intro x; ring]
    by_cases hk : k < N
    · unfold generalizedHypergeometricCoeff
      rw [hprod a k, hprod b k, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hbk : (b.map fun x => x + (k : ℂ)).prod ≠ 0 := by
        exact right_ne_zero_of_mul (hprod b k ▸ hreg (k + 1) (by omega))
      have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have hnat : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
      field_simp [hreg k (by omega), hbk, hfac, hnat]
      ring
    · by_cases hkN : k = N
      · subst k
        have hA : (a.map fun x => x + (N : ℂ)).prod = 0 := by
          apply Multiset.prod_eq_zero
          exact Multiset.mem_map.mpr ⟨-(N : ℂ), hupper, neg_add_cancel _⟩
        simp [hzero (N + 1) (by omega), hA]
      · simp [hzero k (by omega), hzero (k + 1) (by omega)]
  have hL := hasSum_thetaPoly hp (generalizedThetaB b) (z := z) (by simp)
  have hR := hasSum_thetaPoly hp (generalizedThetaA a) (z := z) (by simp)
  have hshift : HasSum (fun k : ℕ => (generalizedThetaB b).eval ((k + 1 : ℕ) : ℂ) *
      generalizedHypergeometricCoeff a b (k + 1) * z ^ k)
      (thetaPoly (generalizedThetaA a) (generalizedHypergeometricTruncated N a b) z) := by
    simpa only [hcoef] using hR
  exact hL.unique (HasSum.mul_pow_shift hshift (by simp [generalizedThetaB]))

end DLMF.Hypergeometric
