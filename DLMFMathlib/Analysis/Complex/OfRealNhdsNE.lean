/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The real embedding on punctured neighbourhoods

The embedding `ℝ → ℂ` maps the punctured neighbourhood filter of a real point `x` into the
punctured neighbourhood filter of `(x : ℂ)`. This is the step that lets the identity theorem
for holomorphic functions start from an identity on real points near `x`.

## Main results

* `Complex.tendsto_ofReal_nhdsNE`: `(↑) : ℝ → ℂ` tends to `𝓝[≠] (x : ℂ)` along `𝓝[≠] x`.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- The real embedding maps the punctured neighbourhoods of a real point `x` into the punctured
neighbourhoods of `(x : ℂ)`. -/
theorem tendsto_ofReal_nhdsNE (x : ℝ) :
    Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hr => by simpa using hr)

end Complex
