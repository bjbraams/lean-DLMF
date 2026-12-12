/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Core.Basic

/-!
# Conventions for the Airy functions

Oriented ray, arc and contour integrals, the Airy variable `ζ` with its logarithm and
numerically satisfactory pairs, as used throughout DLMF §9.2 and §§9.4–9.14.

## Main definitions

* `rayIntegral`, `arcIntegral`, `contourIntegral`: ray, arc and contour integrals.
* `airyZetaComplex`: the principal Airy change of variable `ζ = (2/3) z^{3/2}`
  (DLMF 9.6.1, 9.7.1).
* `airyLogZeta`: the logarithm of `ζ` inherited from the logarithm of `z`.
* `IsWellConditionedPairOn`: a quantitative notion of a numerically satisfactory pair.

## Implementation notes

Oscillatory integrals are stated as limits of finite integrals, not as totalized Bochner
integrals. Complex powers of the Bessel argument use an explicit logarithmic coordinate,
so that the substitution `ζ = 2 z^(3/2)/3` retains its analytically continued branch.
Improper integrals (`improperAtTop`, `improperAtBot`), principal values
(`principalValueIoi`, `HasPrincipalValueIoi`), sector filters (`sector`) and straight-segment
primitives use the canonical definitions in `DLMF.Core.Basic`; Bessel functions on the
logarithmic plane are the canonical `DLMF.Bessel.besselJOnLog` and its companions.
-/

public noncomputable section
open Complex Filter Set MeasureTheory
open scoped Real Topology
open DLMF.Core

namespace DLMF.Airy

/-- An oriented ray integral with its Jacobian, starting at radius `r`. -/
@[expose]
def rayIntegral (f : ℂ → ℂ) (θ r : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi r, exp (θ * I) * f ((t : ℂ) * exp (θ * I))
/-- A unit-circle arc, with its oriented tangent. -/
@[expose]
def arcIntegral (f : ℂ → ℂ) (α β : ℝ) : ℂ :=
  ∫ θ : ℝ in α..β, I * exp (θ * I) * f (exp (θ * I))
/-- A contour from infinity at angle `α` to infinity at angle `β`, avoiding zero at radius one. -/
@[expose]
def contourIntegral (f : ℂ → ℂ) (α β : ℝ) : ℂ :=
  -rayIntegral f α 1 + arcIntegral f α β + rayIntegral f β 1
/-- Principal Airy change of variable. -/
@[expose,
  dlmf 9.6.E1, dlmf 9.7.E1]
def airyZetaComplex (z : ℂ) : ℂ := 2 / 3 * z ^ (3 / 2 : ℂ)
/-- The logarithm of ζ inherited from the logarithm of z, before reduction modulo `2πi`. -/
@[expose]
def airyLogZeta (z : ℂ) : ℂ := log (2 / 3 : ℂ) + 3 / 2 * log z
/-- A basis is uniformly separated in its value/derivative matrix after column normalization.
This quantitative version of numerical independence also accommodates oscillatory pairs. -/
@[expose]
def IsWellConditionedPairOn (f g : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ s,
    ‖f z‖ * ‖deriv g z‖ + ‖deriv f z‖ * ‖g z‖ ≤
      C * ‖f z * deriv g z - deriv f z * g z‖

/-! ### Defining lemmas -/

/-- The defining formula of `rayIntegral`. -/
theorem rayIntegral_def (f : ℂ → ℂ) (θ r : ℝ) :
    rayIntegral f θ r = ∫ t : ℝ in Ioi r, exp (θ * I) * f ((t : ℂ) * exp (θ * I)) := rfl

/-- The defining formula of `arcIntegral`. -/
theorem arcIntegral_def (f : ℂ → ℂ) (α β : ℝ) :
    arcIntegral f α β = ∫ θ : ℝ in α..β, I * exp (θ * I) * f (exp (θ * I)) := rfl

/-- The defining formula of `contourIntegral`. -/
theorem contourIntegral_def (f : ℂ → ℂ) (α β : ℝ) :
    contourIntegral f α β = -rayIntegral f α 1 + arcIntegral f α β + rayIntegral f β 1 := rfl

/-- `ζ = (2/3) z^{3/2}` with the principal power (DLMF 9.6.1, 9.7.1). -/
theorem airyZetaComplex_def (z : ℂ) : airyZetaComplex z = 2 / 3 * z ^ (3 / 2 : ℂ) := rfl

/-- `log ζ = log(2/3) + (3/2) log z`, before reduction modulo `2πi`. -/
theorem airyLogZeta_def (z : ℂ) : airyLogZeta z = log (2 / 3 : ℂ) + 3 / 2 * log z := rfl

/-- The defining property of `IsWellConditionedPairOn`. -/
theorem isWellConditionedPairOn_iff (f g : ℂ → ℂ) (s : Set ℂ) :
    IsWellConditionedPairOn f g s ↔ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ s,
      ‖f z‖ * ‖deriv g z‖ + ‖deriv f z‖ * ‖g z‖ ≤
        C * ‖f z * deriv g z - deriv f z * g z‖ := Iff.rfl

end DLMF.Airy
