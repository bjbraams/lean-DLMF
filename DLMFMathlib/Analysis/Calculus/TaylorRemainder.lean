/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.Calculus.Taylor.Integral
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Norm estimates for multivariable Taylor remainders

For a `C^(n+1)` map between real normed spaces, the order-`n` Taylor remainder is
`O(‖h‖^(n+1))` and hence `o(‖h‖^n)` as the increment `h` tends to zero.
The big-O estimate applies TauCeti's Taylor theorem after translating the base point.

## Main results

* `ContDiffAt.isBigO_sub_sum_iteratedFDeriv_add`: bound the next-order remainder.
* `ContDiffAt.isLittleO_sub_sum_iteratedFDeriv`: the resulting Peano estimate.
-/

public noncomputable section

open Filter Asymptotics
open scoped Topology

namespace ContDiffAt
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A `C^(n+1)` map has Taylor remainder `O(‖h‖^(n+1))` at its center. -/
theorem isBigO_sub_sum_iteratedFDeriv_add {f : E → F} {p : E} (n : ℕ)
    (hf : ContDiffAt ℝ (n + 1) f p) :
    (fun h : E => f (p + h) - ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f p (fun _ => h)) =O[𝓝 0]
        (fun h : E => ‖h‖ ^ (n + 1)) := by
  have hc : Continuous (fun h : E => p + h) := by fun_prop
  have hadd : Tendsto (fun h : E => p + h) (𝓝 0) (𝓝 p) := by
    simpa only [add_zero] using hc.tendsto (0 : E)
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (hf.isBigO_sub_sum_iteratedFDeriv (n := n)).comp_tendsto hadd

/-- A `C^(n+1)` map has Taylor remainder `o(‖h‖^n)` at its center. -/
theorem isLittleO_sub_sum_iteratedFDeriv {f : E → F} {p : E} (n : ℕ)
    (hf : ContDiffAt ℝ (n + 1) f p) :
    (fun h : E => f (p + h) - ∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f p (fun _ => h)) =o[𝓝 0]
        (fun h : E => ‖h‖ ^ n) :=
  (hf.isBigO_sub_sum_iteratedFDeriv_add n).trans_isLittleO
    (isLittleO_norm_pow_norm_pow n.lt_succ_self)
end ContDiffAt
