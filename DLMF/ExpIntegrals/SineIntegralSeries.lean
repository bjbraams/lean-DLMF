/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.ExponentialIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.Elementary.CubicValues
import DLMF.Bessel.RegularizedSeries
import DLMF.Hypergeometric.Transformations
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import ToMathlib.Analysis.SpecialFunctions.HypergeometricBeta

/-!
# The sine integral as a hypergeometric function

## Main results

* `Real.sinIntegral_eq_regularizedHGFun`: `Si(x) = x ₁F₂(1/2; 3/2, 3/2; -x²/4)` (Duverney (3.19)),
  in regularized form `Si(x) = (π/4) x 𝐅(1/2; 3/2, 3/2; -x²/4)`.

## References

* D. Duverney, *An Introduction to Hypergeometric Functions*, Chapter 3.
-/

public section

open Complex Filter DLMF.Hypergeometric
open scoped Topology Nat Real
open DLMF.Bessel

namespace DLMF.Confluent

/-- **The sine integral as a `₁F₂`** (Duverney (3.19)): in regularized form,
`Si(x) = (π/4) x 𝐅(1/2; 3/2, 3/2; -x²/4)`, i.e. `Si(x) = x ₁F₂(1/2; 3/2, 3/2; -x²/4)` since
`Γ(3/2)² = π/4`. -/
theorem Real.sinIntegral_eq_regularizedHGFun (x : ℝ) :
    (DLMF.Confluent.Real.sinIntegral x : ℂ) =
      π / 4 * x * regularizedHGFun {1 / 2} {3 / 2, 3 / 2} (-((x : ℂ) ^ 2) / 4) := by
  have h := (DLMF.Confluent.Real.hasSum_sinIntegral x).mapL Complex.ofRealCLM
  rw [Complex.regularizedHGFun_eq_tsum, ← tsum_mul_left]
  refine (h.tsum_eq.symm.trans (tsum_congr fun n => ?_))
  simp only [ofRealCLM_apply, regularizedHGFunCoeff,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.prod_cons]
  have hp : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) = ((2 * n)! : ℂ) / (4 ^ n * n !) := by
    have h1 := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (1 / 2 : ℂ) (fun k hk => by
      have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    rw [← h1, Gamma_nat_add_half]
    have : Gamma (1 / 2 : ℂ) ≠ 0 := Gamma_ne_zero (fun k hk => by
      have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    field_simp
  have hG : Gamma ((3 / 2 : ℂ) + n) = ((2 * (n + 1))! : ℂ) / (4 ^ (n + 1) * (n + 1)!) *
      Gamma (1 / 2) := by
    rw [show (3 / 2 : ℂ) + n = 1 / 2 + ((n + 1 : ℕ) : ℂ) by push_cast; ring, Gamma_nat_add_half]
  have hpi : Gamma (1 / 2 : ℂ) ^ 2 = π := by
    rw [Complex.Gamma_one_half_eq, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow, ← ofReal_pow,
      Real.sq_sqrt Real.pi_pos.le]
  rw [hp, hG]
  have hs : Gamma (1 / 2 : ℂ) ≠ 0 := Gamma_ne_zero (fun k hk => by
    have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2 * (n + 1))! = (2 * n + 2) * ((2 * n + 1) * (2 * n)!) by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ],
    show (2 * n + 1)! = (2 * n + 1) * (2 * n)! from Nat.factorial_succ _, Nat.factorial_succ n]
  have hf : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf' : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show (-((x : ℂ) ^ 2) / 4) ^ n = (-1) ^ n * (x : ℂ) ^ (2 * n) / 4 ^ n by
    rw [div_pow, neg_pow, ← pow_mul]]
  push_cast
  field_simp
  rw [hpi]
  ring

end DLMF.Confluent

end
