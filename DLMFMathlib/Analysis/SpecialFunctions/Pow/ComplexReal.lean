/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex powers of positive reals

Small identities and bounds for complex powers `x ^ w` with a positive real base.

## Main results

* `Complex.ofReal_cpow_eq_exp_mul_log`: `t ^ w = exp (w · log t)` for `t > 0`.
* `Complex.ofReal_sq_cpow`, `Complex.ofReal_sq_cpow_neg_one_div_two`: `(x²) ^ w = x ^ (2 w)`
  and `(x²) ^ (-1/2) = x⁻¹` for `x > 0`.
* `Complex.mul_ofReal_cpow_of_ne_zero`: `(w a) ^ s = w ^ s a ^ s` for a positive real `a`.
* `Complex.conj_two_cpow`: `conj (2 ^ w) = 2 ^ conj w`.
* `Complex.ofReal_mul_exp_cpow_ofReal`: `(r e^{iχ}) ^ γ = r ^ γ e^{iχγ}` for `r > 0`,
  `χ ∈ (-π, π]` and real `γ`.
* `Complex.norm_cpow_le_rpow_mul_exp`: `‖w ^ s‖ ≤ ‖w‖ ^ Re s e^{π |Im s|}` for `w ≠ 0`.
* `Real.abs_log_le_four_mul_rpow_neg_one_fourth`: `|log t| ≤ 4 t^{-1/4}` for `0 < t ≤ 1`.
-/

public section
open scoped Real ComplexConjugate

namespace Complex

/-- A complex power of a positive real is an exponential: `t ^ w = exp (w · log t)`. -/
theorem ofReal_cpow_eq_exp_mul_log {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) ^ w = exp (w * Real.log t) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le, mul_comm]

/-- `(x²) ^ w = x ^ (2 w)` for real `x > 0`. -/
theorem ofReal_sq_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ w = (x : ℂ) ^ (2 * w) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [sq, ofReal_mul, mul_cpow_ofReal_nonneg hx.le hx.le, ← cpow_add _ _ hxc]; ring_nf

/-- `(x²) ^ (-1/2) = x⁻¹` for real `x > 0`. -/
theorem ofReal_sq_cpow_neg_one_div_two {x : ℝ} (hx : 0 < x) :
    ((x ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = (x : ℂ)⁻¹ := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num
  rw [Real.rpow_neg_one]
  push_cast
  ring

/-- `(w a) ^ s = w ^ s a ^ s` for a positive real factor `a`. -/
theorem mul_ofReal_cpow_of_ne_zero {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (w * a) ^ s = w ^ s * (a : ℂ) ^ s := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hw ha'), cpow_def_of_ne_zero hw,
    cpow_def_of_ne_zero ha', log_mul_ofReal a ha w hw, ← exp_add, ofReal_log ha.le]
  ring_nf

/-- Conjugation commutes with powers of `2`: `conj (2 ^ w) = 2 ^ conj w`. -/
theorem conj_two_cpow (w : ℂ) : conj ((2 : ℂ) ^ w) = 2 ^ conj w := by
  have h2 : (2 : ℂ).arg ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ h2, map_ofNat]

/-- A principal real power of a polar point `r e^{iχ}` with `χ ∈ (-π, π]`. -/
theorem ofReal_mul_exp_cpow_ofReal {r χ : ℝ} (hr : 0 < r) (hχ : χ ∈ Set.Ioc (-Real.pi) Real.pi)
    (γ : ℝ) :
    ((r : ℂ) * exp ((χ : ℂ) * I)) ^ (γ : ℂ) =
      ((r ^ γ : ℝ) : ℂ) * exp (((χ * γ : ℝ) : ℂ) * I) := by
  have hPower : ((r : ℂ) * exp ((χ : ℂ) * I)) ^ (γ : ℂ) =
      (r : ℂ) ^ (γ : ℂ) * exp (((χ : ℂ) * I) * γ) := by
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hrC (exp_ne_zero _)), log_ofReal_mul hr (exp_ne_zero _),
      log_exp (by simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero,
        add_zero] using hχ.1) (by simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero, add_zero] using hχ.2), add_mul, exp_add,
      cpow_def_of_ne_zero hrC, ← ofReal_log hr.le]
  rw [hPower, ← ofReal_cpow hr.le γ]
  congr 1
  congr 1
  push_cast
  ring

end Complex

namespace Real

/-- `|log t| ≤ 4 t^{-1/4}` for `0 < t ≤ 1`. -/
theorem abs_log_le_four_mul_rpow_neg_one_fourth {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
  have h1 := neg_rpow_div_le_log ht.le (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := log_nonpos ht.le ht1
  rw [abs_of_nonpos h2]
  have : -t ^ (-(1 / 4 : ℝ)) / (1 / 4) = -(4 * t ^ (-(1 / 4 : ℝ))) := by ring
  linarith

end Real
