/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic

/-!
# Arithmetic of improper integrals on a half-line

Addition, multiplication by constants, and congruence preserve the finite
integrability and convergence of right-tail improper integrals.
-/

public noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace DLMF.Core

/-- Convergent improper integrals add. -/
theorem HasIntegralAtTop.add {f g : ℝ → ℂ} {a : ℝ} {u v : ℂ}
    (hf : HasIntegralAtTop f a u)
    (hg : HasIntegralAtTop g a v) :
    HasIntegralAtTop (fun t => f t + g t) a (u + v) := by
  refine ⟨fun _ hR => (hf.intervalIntegrable hR).add (hg.intervalIntegrable hR), ?_⟩
  refine (hf.tendsto.add hg.tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  rw [intervalIntegral.integral_add (hf.intervalIntegrable hR) (hg.intervalIntegrable hR)]

/-- Improper integrals scale by constants. -/
theorem HasIntegralAtTop.const_mul {f : ℝ → ℂ} {a : ℝ} {u : ℂ}
    (hf : HasIntegralAtTop f a u)
    (c : ℂ) : HasIntegralAtTop (fun t => c*f t) a (c*u) := by
  refine ⟨fun R hR => (hf.intervalIntegrable hR).const_mul c, ?_⟩
  refine (hf.tendsto.const_mul c).congr' (Eventually.of_forall fun R => ?_)
  exact (intervalIntegral.integral_const_mul c f).symm

/-- Changing the integrand off the half-line does not change the improper integral. -/
theorem HasIntegralAtTop.congr {f g : ℝ → ℂ} {a : ℝ} {u : ℂ}
    (hf : HasIntegralAtTop f a u)
    (h : ∀ t, a ≤ t → f t = g t) : HasIntegralAtTop g a u := by
  refine ⟨fun R hR => (hf.intervalIntegrable hR).congr fun t ht => ?_, hf.tendsto.congr' ?_⟩
  · rw [uIoc_of_le hR] at ht
    exact h t ht.1.le
  · filter_upwards [eventually_ge_atTop a] with R hR
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    exact h t ht.1

end DLMF.Core
