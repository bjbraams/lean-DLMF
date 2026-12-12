/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Singularities

/-!
# Ordinary and at most regular points of second-order equations

For a normalized second-order equation `w'' + c₁ w' + c₀ w = 0` with coefficient vector
`![c₀, c₁]`, a point `z₀` is at most regular when `(z - z₀)² c₀` and `(z - z₀) c₁` agree off
`z₀` with functions analytic at `z₀`, and ordinary when `c₀` and `c₁` are analytic at `z₀`.

## Main results

* `Complex.linearODEAtMostRegularAt_two`: an at most regular point from analytic extensions of
  the weighted coefficients.
* `Complex.linearODEOrdinaryAt_two`: an ordinary point from analytic coefficients.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- A point `z₀` is at most regular for `w'' + c₁ w' + c₀ w = 0` when `(z - z₀)² c₀(z)` and
`(z - z₀) c₁(z)` agree, for `z ≠ z₀`, with functions analytic at `z₀`. -/
theorem linearODEAtMostRegularAt_two {c₀ c₁ g₀ g₁ : ℂ → ℂ} {z₀ : ℂ} (hg₀ : AnalyticAt ℂ g₀ z₀)
    (hg₁ : AnalyticAt ℂ g₁ z₀) (h₀ : ∀ z, z ≠ z₀ → (z - z₀) ^ 2 * c₀ z = g₀ z)
    (h₁ : ∀ z, z ≠ z₀ → (z - z₀) * c₁ z = g₁ z) :
    LinearODEAtMostRegularAt ![c₀, c₁] z₀ :=
  Fin.forall_fin_two.2
    ⟨⟨g₀, hg₀, eventually_nhdsWithin_of_forall fun z hz => by simpa using h₀ z hz⟩,
      ⟨g₁, hg₁, eventually_nhdsWithin_of_forall fun z hz => by simpa using h₁ z hz⟩⟩

/-- A point where both coefficients of `w'' + c₁ w' + c₀ w = 0` are analytic is ordinary. -/
theorem linearODEOrdinaryAt_two {c₀ c₁ : ℂ → ℂ} {z₀ : ℂ} (h₀ : AnalyticAt ℂ c₀ z₀)
    (h₁ : AnalyticAt ℂ c₁ z₀) : LinearODEOrdinaryAt ![c₀, c₁] z₀ :=
  Fin.forall_fin_two.2 ⟨⟨c₀, h₀, by simp⟩, ⟨c₁, h₁, by simp⟩⟩

end Complex
