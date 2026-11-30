/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Analytic coordinates for a coalescing saddle pair

Olver, *Asymptotics and Special Functions*, Chapter 9, §11, pp. 351–352. A cubic critical
point `p 0` at `0` (vanishing first and second derivatives, nonzero third derivative) is
reduced analytically with its parameter `a` to `w^3/3 - ζ(a) w + c(a)`; the theorem is local
and asserts no global contour deformation.

## Main results

* `Complex.exists_analytic_cubic_saddle_coordinates`: the parameter-dependent cubic normal
  form.
* `Complex.cubic_saddle_values`: the mean and difference of the two saddle values.
* `Complex.analyticAt_cubic_transformed_amplitude`: a transformed amplitude is analytic.
-/

public noncomputable section
open Set Filter
open scoped Topology
namespace Complex

/-- The parameter-dependent cubic normal form at an order-three critical point: near
`(0, 0)` there are analytic `T`, `ζ`, `c` with `T 0 0 = 0`, `ζ 0 = 0`, `c 0 = p 0 0`,
`p'''(0) · (∂_w T(0, 0))^3 = 2`, `∂_w T ≠ 0` and `p a (T a w) = w^3/3 - ζ(a) w + c(a)`.
Olver, Chapter 9, §11, pp. 351–352. -/
theorem exists_analytic_cubic_saddle_coordinates {p : ℂ → ℂ → ℂ}
    (hp : AnalyticAt ℂ (fun v : ℂ × ℂ => p v.1 v.2) (0, 0))
    (hfirst : deriv (p 0) 0 = 0) (hsecond : iteratedDeriv 2 (p 0) 0 = 0)
    (hthird : iteratedDeriv 3 (p 0) 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℂ → ℂ → ℂ, ∃ ζ c : ℂ → ℂ,
      AnalyticOnNhd ℂ (fun v : ℂ × ℂ => T v.1 v.2)
        (Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ∧
      AnalyticOnNhd ℂ ζ (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ c (Metric.ball 0 ε) ∧
      T 0 0 = 0 ∧ ζ 0 = 0 ∧ c 0 = p 0 0 ∧
      iteratedDeriv 3 (p 0) 0 * deriv (T 0) 0 ^ 3 = 2 ∧
      (∀ a ∈ Metric.ball 0 ε, ∀ w ∈ Metric.ball 0 ε, deriv (T a) w ≠ 0 ∧
        p a (T a w) = w ^ 3 / 3 - ζ a * w + c a) := by
  sorry

/-- If `v^2 = ζ`, the cubic values at the two saddles `T(±v)` have mean `c` and difference
`4 v^3 / 3`.
Olver, Chapter 9, §11, pp. 351–352. -/
theorem cubic_saddle_values {p T : ℂ → ℂ} {ζ c v : ℂ} (hv : v ^ 2 = ζ)
    (hplus : p (T v) = v ^ 3 / 3 - ζ * v + c)
    (hminus : p (T (-v)) = (-v) ^ 3 / 3 - ζ * (-v) + c) :
    (p (T v) + p (T (-v))) / 2 = c ∧
      p (T (-v)) - p (T v) = 4 / 3 * v ^ 3 := by
  rw [hplus, hminus, ← hv]
  constructor <;> ring

/-- The partial derivative `∂_w T(a, w)` of a jointly analytic function is jointly analytic. -/
theorem analyticAt_deriv_partial {T : ℂ → ℂ → ℂ} {a w : ℂ}
    (hT : AnalyticAt ℂ (fun v : ℂ × ℂ => T v.1 v.2) (a, w)) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (T v.1) v.2) (a, w) := by
  set T₂ : ℂ × ℂ → ℂ := fun v => T v.1 v.2
  have hF : AnalyticAt ℂ (fun v => fderiv ℂ T₂ v ((0, 1) : ℂ × ℂ)) (a, w) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _ |>.comp hT.fderiv
  refine hF.congr ?_
  filter_upwards [hT.eventually_analyticAt] with v hv
  have hlin : HasDerivAt (fun y : ℂ => ((v.1, y) : ℂ × ℂ)) ((0, 1) : ℂ × ℂ) v.2 :=
    HasDerivAt.prodMk (hasDerivAt_const v.2 v.1) (hasDerivAt_id v.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun y : ℂ => ((v.1, y) : ℂ × ℂ)) (x := v.2)
    hv.differentiableAt.hasFDerivAt hlin).deriv.symm

/-- If `q` is jointly analytic at `(a, T a w)` and `T` is jointly analytic at `(a, w)`, then
the transformed amplitude `q(a, T(a, w)) ∂_w T(a, w)` is jointly analytic at `(a, w)`.
This is a composition fact; it is applied with the cubic coordinate `T` of
`exists_analytic_cubic_saddle_coordinates`. Olver, Chapter 9, §11, p. 352. -/
theorem analyticAt_cubic_transformed_amplitude {q T : ℂ → ℂ → ℂ} {a w : ℂ}
    (hq : AnalyticAt ℂ (fun v : ℂ × ℂ => q v.1 v.2) (a, T a w))
    (hT : AnalyticAt ℂ (fun v : ℂ × ℂ => T v.1 v.2) (a, w)) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => q v.1 (T v.1 v.2) * deriv (T v.1) v.2) (a, w) := by
  have hpair : AnalyticAt ℂ (fun v : ℂ × ℂ => ((v.1, T v.1 v.2) : ℂ × ℂ)) (a, w) :=
    analyticAt_fst.prod hT
  exact (hq.comp_of_eq hpair rfl).mul (analyticAt_deriv_partial hT)


end Complex
