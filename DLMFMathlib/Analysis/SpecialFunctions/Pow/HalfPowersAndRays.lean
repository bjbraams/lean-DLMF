/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Half powers of `2` and points on rays

Complex half powers of `2`, and points `r e^{iy}` on rays of the complex plane.

## Main results

* `Complex.two_cpow_half`, `Complex.two_cpow_intCast_div_two`: `2^{1/2} = √2` and
  `2^{k/2} = (√2)^k` for integers `k`.
* `Complex.ofReal_mul_exp_mem_slitPlane`: `r e^{iy}` lies in the slit plane for `r > 0` and
  `|y| < π`.
* `Complex.norm_pow_div_sq_add_one_le`: a bound for `tᵐ/(t² + 1)` at `t = r e^{iy}` from a
  lower bound of the denominator.
* `Complex.re_sq_eq_norm_sq_mul_cos`: `re (z²) = ‖z‖² cos (2 arg z)`.
-/

public section

open scoped Real

namespace Complex

/-- `2^{1/2} = √2` as complex numbers. -/
theorem two_cpow_half : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  norm_num

/-- `2^{k/2} = (√2)^k` for every integer `k`. -/
theorem two_cpow_intCast_div_two (k : ℤ) : (2 : ℂ) ^ ((k : ℂ) / 2) = (Real.sqrt 2 : ℂ) ^ k := by
  rw [show (k : ℂ) / 2 = (k : ℂ) * (1 / 2) by ring, cpow_int_mul, two_cpow_half]

/-- `r e^{iy}` lies in the slit plane for `r > 0` and `|y| < π`. -/
theorem ofReal_mul_exp_mem_slitPlane {r y : ℝ} (hr : 0 < r) (hy : |y| < π) :
    (r : ℂ) * exp (y * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hs : Real.sin y = 0
  · left
    have hy0 : y = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le y])
      (by linarith [le_abs_self y])).mp hs
    subst hy0; simp [hr]
  · right
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_ne_zero hr.ne' hs

/-- `‖tᵐ/(t² + 1)‖ ≤ rᵐ/c` at `t = r e^{iy}`, `r ≥ 0`, when `c ≤ ‖t² + 1‖` for all `r` and all
`|y| ≤ |θ|`. -/
theorem norm_pow_div_sq_add_one_le {θ c : ℝ} (hc0 : 0 < c)
    (hc : ∀ r y : ℝ, |y| ≤ |θ| → c ≤ ‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖) (m : ℕ) {r : ℝ}
    (hr : 0 ≤ r) {y : ℝ} (hy : |y| ≤ |θ|) :
    ‖((r : ℂ) * exp (y * I)) ^ m / (((r : ℂ) * exp (y * I)) ^ 2 + 1)‖ ≤ 1 / c * r ^ m := by
  have hden := hc r y hy
  rw [norm_div, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hr,
    norm_exp_ofReal_mul_I, mul_one, div_le_iff₀ (hc0.trans_le hden)]
  rw [show 1 / c * r ^ m * ‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖ =
    r ^ m * (‖((r : ℂ) * exp (y * I)) ^ 2 + 1‖ / c) by ring]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div hc0).mpr hden)

/-- `re (z²) = ‖z‖² cos (2 arg z)`. -/
theorem re_sq_eq_norm_sq_mul_cos (z : ℂ) : (z ^ 2).re = ‖z‖ ^ 2 * Real.cos (2 * arg z) := by
  rw [Real.cos_two_mul, pow_two, mul_re]
  have hc := norm_mul_cos_arg z
  have hs := norm_mul_sin_arg z
  have hsc := Real.sin_sq_add_cos_sq (arg z)
  rw [← hc, ← hs]
  nlinarith [hsc]

end Complex
