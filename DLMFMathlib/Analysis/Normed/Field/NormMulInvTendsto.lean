/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Blow-up of a quotient at an isolated zero of the denominator

For continuous `g` and `h` on a nontrivially normed field, `‖h w / g w‖` tends to infinity on a
punctured neighbourhood of `z` exactly when `g z = 0`, provided the zero of `g` at `z` is
isolated and `h z ≠ 0` there. This characterizes the poles of reciprocal functions such as
`csc`, `sec` and `cot`.

## Main results

* `tendsto_norm_mul_inv_nhdsNE_atTop_iff`
-/

public section

open Filter Topology

/-- A product with a reciprocal has norm tending to infinity exactly at an isolated zero: for `g`
and `h` continuous at `z`, with the zero of `g` at `z` isolated and `h z ≠ 0` there,
`‖h w · (g w)⁻¹‖ → ∞` as `w → z`, `w ≠ z`, if and only if `g z = 0`. -/
theorem tendsto_norm_mul_inv_nhdsNE_atTop_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g h : 𝕜 → 𝕜} {z : 𝕜}
    (hgc : ContinuousAt g z) (hhc : ContinuousAt h z)
    (hiso : g z = 0 → ∀ᶠ w in 𝓝[≠] z, g w ≠ 0) (hh : g z = 0 → h z ≠ 0) :
    Tendsto (fun w => ‖h w * (g w)⁻¹‖) (𝓝[≠] z) atTop ↔ g z = 0 := by
  constructor
  · intro ht
    by_contra hz
    have hc : ContinuousAt (fun w => ‖h w * (g w)⁻¹‖) z :=
      (hhc.mul (hgc.inv₀ hz)).norm
    exact not_tendsto_atTop_of_tendsto_nhds (hc.tendsto.mono_left nhdsWithin_le_nhds) ht
  · intro hz
    have h0 : Tendsto (fun w => ‖g w‖) (𝓝[≠] z) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have := (hgc.norm).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
        simpa [hz] using this
      · filter_upwards [hiso hz] with w hw
        exact norm_pos_iff.mpr hw
    have hinv := tendsto_inv_nhdsGT_zero.comp h0
    have hn : Tendsto (fun w => ‖h w‖) (𝓝[≠] z) (𝓝 ‖h z‖) :=
      (hhc.norm).tendsto.mono_left nhdsWithin_le_nhds
    have := hn.pos_mul_atTop (norm_pos_iff.mpr (hh hz)) hinv
    refine this.congr' (Eventually.of_forall fun w => ?_)
    simp [norm_inv]
