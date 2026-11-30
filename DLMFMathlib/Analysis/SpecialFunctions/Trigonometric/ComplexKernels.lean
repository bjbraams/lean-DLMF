/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Continuity and uniform nonvanishing of complex trigonometric kernels

The binomial kernel `(1 - a sin² z)^s` is continuous near zero for all complex
parameters. If `1 - a` lies in the principal slit plane, the real-argument
quadratic kernel stays uniformly away from zero. The underlying bound applies
on the whole real segment `0 ≤ u ≤ 1`. Mathlib's `starConvex_one_slitPlane`
keeps the segment in the principal slit plane, and compactness gives a positive
minimum of the norm.

## Main results

* `Complex.eventually_continuousAt_one_sub_mul_sin_sq_cpow`: local continuity.
* `Complex.exists_pos_le_norm_one_sub_mul`: a positive bound on the segment.
* `Complex.exists_pos_le_norm_one_sub_mul_sin_sq`: its trigonometric specialization.
-/

public noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- `(1 - a sin²θ)^s` is continuous near `θ = 0`. -/
theorem eventually_continuousAt_one_sub_mul_sin_sq_cpow (a s : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (fun θ => (1 - a * Complex.sin θ ^ 2) ^ s) z := by
  have hc : Continuous fun θ : ℂ => 1 - a * Complex.sin θ ^ 2 := by fun_prop
  have h0 : (fun θ : ℂ => 1 - a * Complex.sin θ ^ 2) 0 ∈ slitPlane := by simp
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds h0)] with z hz
  exact (hc.continuousAt).cpow continuousAt_const hz

/-- A complex segment from one to a slit-plane point stays uniformly away from zero. -/
theorem exists_pos_le_norm_one_sub_mul {a : ℂ} (ha : 1 - a ∈ slitPlane) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - a * u‖ := by
  obtain ⟨u0, hu0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one)
    (by fun_prop : Continuous fun u : ℝ => ‖1 - a * (u : ℂ)‖).continuousOn
  have hmem : 1 - a * u0 ∈ slitPlane := by
    have h := starConvex_one_slitPlane.add_smul_mem (y := -a)
      (by simpa only [sub_eq_add_neg] using ha) hu0.1 hu0.2
    simpa only [Complex.real_smul, mul_neg, sub_eq_add_neg, mul_comm] using h
  exact ⟨‖1 - a * u0‖, norm_pos_iff.2 (slitPlane_ne_zero hmem), fun u hu => hmin hu⟩

/-- The real-argument quadratic sine kernel has a uniform positive norm bound
when `1 - a` lies in the principal slit plane. -/
theorem exists_pos_le_norm_one_sub_mul_sin_sq {a : ℂ} (ha : 1 - a ∈ slitPlane) :
    ∃ δ > 0, ∀ θ : ℝ, δ ≤ ‖1 - a * (Real.sin θ : ℂ) ^ 2‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_norm_one_sub_mul ha
  refine ⟨δ, hδ, fun θ => ?_⟩
  simpa only [Complex.ofReal_pow] using
    h (Real.sin θ ^ 2) ⟨sq_nonneg _, Real.sin_sq_le_one θ⟩

end Complex
