/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Normalized principal continuation of generalized hypergeometric functions

## Main definitions

* `PrincipalContinuation`: a normalized regularized continuation for `p = q + 1`.
* `regularizedGeneralizedHypergeometric`: the regularized principal function, DLMF 16.2.5; for
  `p > q + 1` it is only the totalized series, and Barnes values should be used instead.
* `generalizedHypergeometric`: the ordinary principal function, valid for regular lower parameters.
* `generalizedHypergeometricLower`: values on the lower side of the cut.

## Main results

* `regularizedGeneralizedHypergeometric_def`, `regularizedGeneralizedHypergeometric_of_card_ne`,
  `generalizedHypergeometric_def`, `generalizedHypergeometricLower_def`: the defining equations.

The existence of a principal continuation, `nonempty_principalContinuation`, is proved in
`DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval

namespace DLMF.Hypergeometric

/-- A normalized regularized continuation of `q+1Fq` (`p = q + 1`): a function analytic on the cut
plane `ℂ ∖ [1, ∞)` that agrees with the regularized series `Complex.regularizedHGFun a b` on the
open unit disk, takes on the cut `(1, ∞)` its limits from the upper half-plane, and takes the
totalized series value at `1`. Such a continuation exists for all parameters
(`nonempty_principalContinuation`). -/
structure PrincipalContinuation (a b : Multiset ℂ) where
  /-- Principal values, with an upper-side cut convention. -/
  value : ℂ → ℂ
  /-- Analytic continuation on the plane cut from one to positive infinity. -/
  analytic : AnalyticOnNhd ℂ value cutPlane
  /-- The original germ on the open unit disk. -/
  germ : ∀ z, ‖z‖ < 1 → value z = Complex.regularizedHGFun a b z
  /-- Upper cut values away from the singular endpoint. -/
  upper_boundary : ∀ x : ℝ, 1 < x →
    Tendsto value (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (value x))
  /-- At the endpoint only the totalized series value is retained; convergence is separate. -/
  one : value 1 = Complex.regularizedHGFun a b 1

/-- The regularized principal generalized hypergeometric function
`𝐅(a; b; z) = ∑ (a₁)ₖ ⋯ (a_p)ₖ / (Γ(b₁ + k) ⋯ Γ(b_q + k)) zᵏ / k!`, DLMF 16.2.5. For `p = q + 1`
it is the value of a `PrincipalContinuation` (analytic on `ℂ ∖ [1, ∞)`, upper-side values on the
cut); for `p ≤ q` it is the entire series, and for `p > q + 1` it is only Mathlib's totalized
sum of the series (the junk value `0` wherever the series diverges); use the Barnes values there.
-/
@[expose,
  dlmf 16.2.E5]
def regularizedGeneralizedHypergeometric (a b : Multiset ℂ) (z : ℂ) : ℂ := by
  classical
  exact if a.card = b.card + 1 then
    if hF : Nonempty (PrincipalContinuation a b) then (Classical.choice hF).value z
    else Complex.regularizedHGFun a b z
  else Complex.regularizedHGFun a b z

/-- The principal generalized hypergeometric function `pFq(a; b; z) = Γ(b₁) ⋯ Γ(b_q) 𝐅(a; b; z)`,
DLMF 16.2.1 continued as in 16.2.5. It is the classical function when no lower parameter is a
non-positive integer; otherwise the Gamma product is the junk value `0` at the poles. -/
@[expose]
def generalizedHypergeometric (a b : Multiset ℂ) (z : ℂ) : ℂ := gammaProduct b *
    regularizedGeneralizedHypergeometric a b z

/-- Values of `pFq` on the lower side of the cut `(1, ∞)`, obtained by conjugating the parameters
and the argument of the upper-side principal function. -/
@[expose]
def generalizedHypergeometricLower (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  star (generalizedHypergeometric (a.map star) (b.map star) (star z))

/-- The defining case split of `regularizedGeneralizedHypergeometric`: a chosen principal
continuation when `p = q + 1`, the series otherwise. -/
theorem regularizedGeneralizedHypergeometric_def (a b : Multiset ℂ) (z : ℂ) :
    regularizedGeneralizedHypergeometric a b z =
      open Classical in
      if a.card = b.card + 1 then
        if hF : Nonempty (PrincipalContinuation a b) then (Classical.choice hF).value z
        else Complex.regularizedHGFun a b z
      else Complex.regularizedHGFun a b z := rfl

/-- Away from `p = q + 1`, the regularized function is the series. -/
theorem regularizedGeneralizedHypergeometric_of_card_ne {a b : Multiset ℂ}
    (h : a.card ≠ b.card + 1) (z : ℂ) :
    regularizedGeneralizedHypergeometric a b z = Complex.regularizedHGFun a b z := by
  rw [regularizedGeneralizedHypergeometric_def]
  simp [h]

/-- `pFq` is the Gamma product of the lower parameters times the regularized function. -/
theorem generalizedHypergeometric_def (a b : Multiset ℂ) (z : ℂ) :
    generalizedHypergeometric a b z = gammaProduct b * regularizedGeneralizedHypergeometric a b z :=
  rfl

/-- The lower-side values are conjugates of the upper-side values at conjugate data. -/
theorem generalizedHypergeometricLower_def (a b : Multiset ℂ) (z : ℂ) :
    generalizedHypergeometricLower a b z =
      star (generalizedHypergeometric (a.map star) (b.map star) (star z)) := rfl

end DLMF.Hypergeometric
