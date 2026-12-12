/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE

/-!
# Entire functions vanishing on a real interval

By the identity theorem, an entire function that vanishes on a nonempty open interval of the
real axis vanishes identically.

## Main results

* `Differentiable.eq_zero_of_forall_mem_Ioo_ofReal_eq_zero`: an entire function vanishing at
  every point of a real interval `(a, b)` with `a < b` is zero.
-/

public section

open Filter Set
open scoped Topology

/-- An entire function vanishing on a nonempty open real interval `(a, b)` vanishes
identically. -/
theorem Differentiable.eq_zero_of_forall_mem_Ioo_ofReal_eq_zero {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {a b : ℝ} (hab : a < b)
    (h0 : ∀ x ∈ Ioo a b, F x = 0) (z : ℂ) : F z = 0 := by
  have hA : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  set c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hfr : ∃ᶠ w in 𝓝[≠] (c : ℂ), F w = 0 := by
    refine (Complex.tendsto_ofReal_nhdsNE c).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hc.1 hc.2)] with x hx
    exact h0 x hx
  exact hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _) hfr
    (mem_univ z)
