/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal powers on logarithmic strips

On the strip `-π < im w ≤ π`, the principal power of `exp w` agrees with the corresponding
exponential. A nonnegative real factor can be split off, including the totalized case zero.
The square-root specialization fixes the exact branch of half-power normalizations.

The real-factor identity uses `TauCeti.ofReal_mul_cpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex`; the strip condition uses Mathlib's `log_exp`.
-/

public noncomputable section

open Set
open scoped Real

namespace Complex

/-- On the principal logarithmic strip, an arbitrary complex power of an exponential
is the exponential of the product. The upper edge is included and the lower edge excluded. -/
theorem exp_cpow_of_im_mem_Ioc {w : ℂ} (hw : w.im ∈ Ioc (-π) π) (s : ℂ) :
    exp w ^ s = exp (w * s) := by
  rw [cpow_def_of_ne_zero (exp_ne_zero w), log_exp hw.1 hw.2]

/-- A principal power of a nonnegative real multiple of an exponential splits on the
principal logarithmic strip, including real factor zero and exponent zero. -/
theorem ofReal_mul_exp_cpow_of_im_mem_Ioc {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w.im ∈ Ioc (-π) π) (s : ℂ) :
    ((r : ℂ) * exp w) ^ s = (r : ℂ) ^ s * exp (w * s) := by
  -- TauCeti's real-factor identity preserves zero factors and arbitrary complex exponents.
  rw [TauCeti.ofReal_mul_cpow hr, exp_cpow_of_im_mem_Ioc hw]

/-- The principal half power of a nonnegative real multiple of an exponential is the
positive real square root times the half exponential on the principal logarithmic strip. -/
theorem ofReal_mul_exp_cpow_half {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w.im ∈ Ioc (-π) π) :
    ((r : ℂ) * exp w) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * exp (w / 2) := by
  rw [ofReal_mul_exp_cpow_of_im_mem_Ioc hr hw]
  have hp : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat, Real.sqrt_eq_rpow] using
      (ofReal_cpow hr (1 / 2)).symm
  rw [hp]
  congr 2
  ring

end Complex

