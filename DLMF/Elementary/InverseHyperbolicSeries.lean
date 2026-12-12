/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Hypergeometric.Clausen
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.Hypergeometric.DiffEq
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Data.Nat.Choose.Cast

/-!
# Hypergeometric series for the inverse hyperbolic sine

Duverney, *An Introduction to Hypergeometric Functions*, Appendix C,
equations (C.7)–(C.10), gives the real `arsinh` and its square as hypergeometric
functions, including the alternating reciprocal central-binomial expansion.
On `|x| < 1`, the Gauss contiguous identity identifies the derivative of the
negative-square primitive with Mathlib's derivative of `Real.arsinh`. Clausen's
proved square formula and the principal series bridge give the square identity
and its central-binomial coefficients, with the original normalizations.

## Main results

* `arsinh_eq_ordinaryHypergeometric`: the Gauss representation of the real inverse.
* `arsinh_sq_eq_generalizedHypergeometric`: its principal generalized square.
* `hasSum_arsinh_sq`: the alternating reciprocal central-binomial series.
-/

public noncomputable section

open Complex Filter Set DLMF.Hypergeometric
open scoped Topology

namespace DLMF.Elementary

/-- On the unit disk, the derivative of the negative-square Gauss primitive is a
principal inverse square root. -/
private theorem hasDerivAt_mul_ordinaryHypergeometric_neg_sq {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => w * ordinaryHypergeometric
      (1 / 2 : ℂ) (1 / 2) (3 / 2) (-w * w))
      ((1 + z * z) ^ (-(1 / 2 : ℂ))) z := by
  have hz2 : ‖-z * z‖ < 1 := by
    rw [norm_mul, norm_neg]
    nlinarith [norm_nonneg z]
  have hf := DLMF.Hypergeometric.hasDerivAt_ordinaryHypergeometric
    (a := (1 / 2 : ℂ)) (b := 1 / 2) (c := 3 / 2)
    Complex.three_div_two_ne_neg_natCast hz2
  simp only [DLMF.Hypergeometric.half_add_one_eq_three_halves,
    DLMF.Hypergeometric.three_halves_add_one_eq_five_halves] at hf
  have hg : HasDerivAt (fun w : ℂ => -w * w) (-z - z) z := by
    simpa only [Pi.neg_apply, id_eq, neg_mul, one_mul, mul_one, sub_eq_add_neg] using
      (hasDerivAt_id z).neg.fun_mul (hasDerivAt_id z)
  have hp := (hasDerivAt_id z).fun_mul
    (hf.comp z (h := fun w : ℂ => -w * w) hg)
  have hi := ordinaryHypergeometric_arcsin_ident hz2
  rw [show (1 : ℂ) - (-z * z) = 1 + z * z by ring] at hi
  apply hp.congr_deriv
  simp only [id_eq, Function.comp_apply]
  linear_combination hi

/-- Clausen's half-parameter square series converges at a negative real square. -/
private theorem hasSum_clausen_half_neg_sq {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => clausenCoeff (1 / 2) (1 / 2) n * (-(x : ℂ) ^ 2) ^ n)
      (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) (3 / 2) (-(x : ℂ) ^ 2) ^ 2) := by
  have hz : ‖-(x : ℂ) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg x]
  have hc : ∀ k : ℕ, (1 / 2 : ℂ) + 1 / 2 + 1 / 2 ≠ -(k : ℂ) := by
    convert Complex.three_div_two_ne_neg_natCast using 1; norm_num
  have hd : ∀ k : ℕ, 2 * (1 / 2 : ℂ) + 2 * (1 / 2) ≠ -(k : ℂ) := by
    intro k hk
    have hh := congrArg Complex.re hk
    norm_num at hh
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  simpa only [show (1 / 2 : ℂ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num] using
    clausen_formula hc hd hz

/-- The principal real inverse hyperbolic sine as a Gauss hypergeometric function.
Duverney Appendix C, (C.7). -/
theorem arsinh_eq_ordinaryHypergeometric {x : ℝ} (hx : |x| < 1) :
    (Real.arsinh x : ℂ) = x * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) (3 / 2)
      (-(x : ℂ) ^ 2) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) * ordinaryHypergeometric
    (1 / 2 : ℂ) (1 / 2) (3 / 2) (-(t : ℂ) * t)
  let A : ℝ → ℂ := fun t => (Real.arsinh t : ℂ)
  have hsqrt (t : ℝ) : ((1 : ℂ) + (t : ℂ) * t) ^ (-(1 / 2 : ℂ)) =
      ((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) := by
    rw [show (1 : ℂ) + (t : ℂ) * t = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + t ^ 2),
      Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt F (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) t := by
    have h := (hasDerivAt_mul_ordinaryHypergeometric_neg_sq
      (z := (t : ℂ)) (by simpa [Real.norm_eq_abs] using abs_lt.mpr ht)).comp_ofReal
    rw [hsqrt] at h
    exact h
  have hA (t : ℝ) (_ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt A (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_arsinh t).ofReal_comp
  have he := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hA t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv.trans (hA t ht).deriv.symm)
    (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
    (by simp [F, A])
  have h := he (abs_lt.mp hx)
  simpa only [F, A, neg_mul, pow_two] using h.symm

/-- The square of inverse hyperbolic sine as a generalized hypergeometric function.
Duverney Appendix C, (C.8). -/
theorem arsinh_sq_eq_generalizedHypergeometric {x : ℝ} (hx : |x| < 1) :
    ((Real.arsinh x : ℂ) ^ 2) = (x : ℂ) ^ 2 *
      DLMF.Hypergeometric.generalizedHypergeometric {1, 1, 1} {2, 3 / 2}
        (-(x : ℂ) ^ 2) := by
  have hz : ‖-(x : ℂ) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg x]
  have hb : LowerParametersRegular {(2 : ℂ), 3 / 2} := by
    intro w hw n hn
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · have he := congrArg Complex.re hn
      norm_num at he
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact Complex.three_div_two_ne_neg_natCast n hn
  have hg := hasSum_generalizedHypergeometric_of_norm_lt_one
    (a := {(1 : ℂ), 1, 1}) (b := {2, 3 / 2}) (by simp) hb hz
  have he : ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) (3 / 2) (-(x : ℂ) ^ 2) ^ 2 =
      generalizedHypergeometric {1, 1, 1} {2, 3 / 2} (-(x : ℂ) ^ 2) := by
    apply (hasSum_clausen_half_neg_sq hx).unique
    apply hg.congr_fun
    intro n
    have hc : clausenCoeff (1 / 2) (1 / 2) n =
        generalizedHypergeometricCoeff {(1 : ℂ), 1, 1} {2, 3 / 2} n := by
      simp only [generalizedHypergeometricCoeff, pochhammerProduct, clausenCoeff,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton,
        show (2 : ℂ) * (1 / 2) = 1 by norm_num,
        show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
        show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num,
        show (1 : ℂ) + 1 = 2 by norm_num]
      ring
    rw [hc]
  rw [arsinh_eq_ordinaryHypergeometric hx, mul_pow, he]

/-- The alternating central-binomial series of inverse-hyperbolic-sine squared.
Duverney Appendix C, (C.9)–(C.10). -/
theorem hasSum_arsinh_sq {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (2 * x) ^ (2 * (n + 1)) /
      (2 * (n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)))
      (Real.arsinh x ^ 2) := by
  have h := (hasSum_clausen_half_neg_sq hx).mul_left ((x : ℂ) ^ 2)
  have hv : (x : ℂ) ^ 2 * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) (3 / 2)
      (-(x : ℂ) ^ 2) ^ 2 = ((Real.arsinh x ^ 2 : ℝ) : ℂ) := by
    rw [← mul_pow, ← arsinh_eq_ordinaryHypergeometric hx, ofReal_pow]
  rw [hv] at h
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n => ?_
  rw [clausenCoeff_half]
  have hch : ((2 * (n + 1)).choose (n + 1) : ℂ) =
      ((2 * n + 2).factorial : ℂ) / ((n + 1).factorial * (n + 1).factorial) := by
    simpa only [show 2 * (n + 1) = 2 * n + 2 by omega,
      show 2 * n + 2 - (n + 1) = n + 1 by omega] using
      Nat.cast_choose ℂ (by omega : n + 1 ≤ 2 * (n + 1))
  push_cast
  rw [hch, show 2 * n + 2 = (2 * n + 1) + 1 by omega,
    Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n]
  have hf : ((2 * n + 1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * n + 1)
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  have hp : ((2 : ℂ) * x) ^ (2 * (n + 1)) =
      (4 : ℂ) ^ n * 4 * ((x : ℂ) ^ 2) ^ n * (x : ℂ) ^ 2 := by
    rw [mul_pow, pow_mul (2 : ℂ) 2 (n + 1), pow_mul (x : ℂ) 2 (n + 1),
      show (2 : ℂ) ^ 2 = 4 by norm_num, pow_succ (4 : ℂ) n,
      pow_succ ((x : ℂ) ^ 2) n]
    ring
  rw [hp, neg_pow ((x : ℂ) ^ 2) n,
    show (2 : ℂ) * n + 1 + 1 = 2 * ((n : ℂ) + 1) by ring]
  field_simp [hf, hfn, hn]
  ring

end DLMF.Elementary
