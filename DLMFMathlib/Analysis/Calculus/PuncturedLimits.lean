/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ContinuousOn

/-!
# Limits at punctured neighbourhoods and analytic extension

## Main results

* `ContinuousAt.tendsto_nhdsNE_of_forall_ne_eq`: a function agreeing off `z₀` with a function
  continuous at `z₀` tends to its value along `𝓝[≠] z₀`.
* `not_exists_analyticAt_eventuallyEq_of_tendsto_sub_mul`: if `(z - z₀) f(z) → L ≠ 0` along
  `𝓝[≠] z₀`, then `f` has no analytic extension at `z₀`.
-/

public section

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A function agreeing off `z₀` with a function `g` continuous at `z₀` tends to `g z₀` along
the punctured neighbourhoods of `z₀`. -/
theorem ContinuousAt.tendsto_nhdsNE_of_forall_ne_eq {f g : 𝕜 → 𝕜} {z₀ : 𝕜}
    (hg : ContinuousAt g z₀) (h : ∀ z, z ≠ z₀ → f z = g z) :
    Tendsto f (𝓝[≠] z₀) (𝓝 (g z₀)) :=
  (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun z hz => (h z hz).symm)

/-- If `(z - z₀) f(z) → L` with `L ≠ 0` along the punctured neighbourhoods of `z₀`, then `f`
agrees near `z₀` (off `z₀`) with no function analytic at `z₀`. -/
theorem not_exists_analyticAt_eventuallyEq_of_tendsto_sub_mul {f : 𝕜 → 𝕜} {z₀ L : 𝕜}
    (hL : L ≠ 0) (h : Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 L)) :
    ¬ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g z₀ ∧ f =ᶠ[𝓝[≠] z₀] g := by
  rintro ⟨g, hg, hfg⟩
  have h2 : Tendsto (fun z => (z - z₀) * g z) (𝓝[≠] z₀) (𝓝 0) := by
    have : ContinuousAt (fun z => (z - z₀) * g z) z₀ :=
      (continuousAt_id.sub continuousAt_const).mul hg.continuousAt
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 0) :=
    h2.congr' (hfg.mono fun z hz => by simp [hz])
  exact hL (tendsto_nhds_unique h h3)
