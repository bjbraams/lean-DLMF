/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Parameter derivatives of Pochhammer symbols

The polynomial `(s)_m` has a simple zero at `s = -n` whenever `n < m`. Factoring out
its unique vanishing linear factor evaluates the derivative without a gamma quotient.
At regular parameters its logarithmic derivative is a difference of digamma values.

## Main results

* `hasDerivAt_pochhammer`: Logarithmic derivative of the Pochhammer symbol
* `hasDerivAt_pochhammer_neg_nat_of_lt`: The derivative of the rising factorial at its simple
  negative-integer zero
-/

public noncomputable section

namespace DLMF.Hypergeometric

open Complex

/-- Logarithmic derivative of the Pochhammer symbol. -/
theorem hasDerivAt_pochhammer {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) (n : ℕ) :
    HasDerivAt (fun y => pochhammer y n) (pochhammer x n * (digamma (x + n) - digamma x)) x := by
  induction n with
  | zero => simpa only [pochhammer_zero, Nat.cast_zero, add_zero, sub_self, mul_zero]
      using hasDerivAt_const x (1 : ℂ)
  | succ n ih =>
    have hxn : x + n ≠ 0 := fun hn => hx n (eq_neg_of_add_eq_zero_left hn)
    have hxnreg (k : ℕ) : x + n ≠ -(k : ℂ) := fun hk =>
      hx (n + k) (by push_cast; linear_combination hk)
    have hψ : digamma (x + ((n + 1 : ℕ) : ℂ)) =
        digamma (x + n) + (x + n)⁻¹ := by
      convert digamma_apply_add_one (x + n) hxnreg using 2; push_cast; ring
    simp_rw [pochhammer_succ]
    have hd : pochhammer x n * (x + n) *
        (digamma (x + ((n + 1 : ℕ) : ℂ)) - digamma x) =
        (pochhammer x n * (digamma (x + n) - digamma x)) * (x + n) +
          pochhammer x n * 1 := by
      rw [hψ]
      field_simp
      ring
    rw [hd]
    simpa only [id_eq] using ih.fun_mul ((hasDerivAt_id x).add_const (n : ℂ))

/-- The derivative of the rising factorial at its simple negative-integer zero. -/
theorem hasDerivAt_pochhammer_neg_nat_of_lt {n m : ℕ} (hm : n < m) :
    HasDerivAt (fun s : ℂ => pochhammer s m)
      ((-1 : ℂ) ^ n * n.factorial * (m - n - 1).factorial) (-(n : ℂ)) := by
  have heq : (fun s : ℂ => pochhammer s m) = fun s =>
      pochhammer s n * (s + n) * pochhammer (s + (n + 1 : ℕ)) (m - n - 1) := by
    funext s
    have h := pochhammer_add s (n + 1) (m - n - 1)
    rw [show (n + 1) + (m - n - 1) = m by omega, pochhammer_succ] at h
    exact h
  have hp := (Polynomial.hasDerivAt (ascPochhammer ℂ n) (-(n : ℂ)))
  have h1 : HasDerivAt (fun s : ℂ => s + n) 1 (-(n : ℂ)) :=
    (hasDerivAt_id _).add_const _
  have h2 := (Polynomial.hasDerivAt (ascPochhammer ℂ (m - n - 1))
    (-(n : ℂ) + ((n + 1 : ℕ) : ℂ))).comp (-(n : ℂ))
      ((hasDerivAt_id (-(n : ℂ))).add_const ((n + 1 : ℕ) : ℂ))
  have h := (hp.mul h1).mul h2
  have e1 : -(n : ℂ) + ((n + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  rw [heq]
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, e1, neg_add_cancel, mul_zero,
    zero_add, mul_one, zero_mul, add_zero]
  change pochhammer (-(n : ℂ)) n * pochhammer 1 (m - n - 1) = _
  rw [pochhammer_nat_one, pochhammer_neg_coe_nat, Nat.descFactorial_self]


end DLMF.Hypergeometric
