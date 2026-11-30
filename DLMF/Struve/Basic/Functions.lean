/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Struve functions, power series and inhomogeneous equations (DLMF §11.2)

## Main definitions

* `struveCoeff`: the reciprocal Gamma coefficients of the Struve series.
* `struveHCore`, `struveH`, `struveHOnLog`: the entire normalized series, the principal Struve
  function `𝐇_ν(z)` (DLMF 11.2.1) and its continuation on the logarithmic plane.
* `struveLCore`, `struveL`, `struveLOnLog`: the same for the modified Struve function `𝐋_ν(z)`
  (DLMF 11.2.2).
* `struveQuadratic`: a common signed regularized-series representation of `𝐇_ν` and `𝐋_ν`.
* `struveK`, `struveM`: the auxiliary functions `𝐊_ν = 𝐇_ν - Y_ν` and `𝐌_ν = 𝐋_ν - I_ν`
  (DLMF 11.2.5–11.2.6).
* `besselResidual`: the ordinary or modified Bessel operator with its singularity cleared.
* `StruveEquation`, `IsStruveSolutionOn`: the inhomogeneous Bessel equations DLMF 11.2.7 and
  11.2.9.

## Implementation notes

The coefficients use reciprocal Gamma functions, so the series retain the exceptional orders
at the zeros of `1/Γ`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open MeasureTheory DLMF.Bessel

namespace DLMF.Struve

/-- The ordinary or modified Bessel differential operator, with its singularity cleared. -/
@[expose]
def besselResidual (ν σ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * iteratedDeriv 2 f z + z * deriv f z - (σ * z ^ 2 + ν ^ 2) * f z

/-- The defining formula of `besselResidual`. -/
theorem besselResidual_def (ν σ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    besselResidual ν σ f z =
      z ^ 2 * iteratedDeriv 2 f z + z * deriv f z - (σ * z ^ 2 + ν ^ 2) * f z := rfl

/-- Reciprocal gamma coefficients; zeros of reciprocal gamma retain exceptional orders. -/
@[expose]
def struveCoeff (ν : ℂ) (n : ℕ) : ℂ :=
  1 / (Gamma (n + 3 / 2) * Gamma (n + ν + 3 / 2))

/-- The defining formula of `struveCoeff`. -/
theorem struveCoeff_def (ν : ℂ) (n : ℕ) :
    struveCoeff ν n = 1 / (Gamma (n + 3 / 2) * Gamma (n + ν + 3 / 2)) := rfl

/-- The entire normalized ordinary Struve series for complex order `ν` and argument `z`.
Its coefficient is `(-1)^n / (Γ(n+3/2) Γ(n+ν+3/2))` multiplying `(z/2)^(2n)`.
Reciprocal Gamma coefficients retain the exceptional orders. -/
@[expose]
def struveHCore (ν z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * (z / 2) ^ (2 * n) * struveCoeff ν n

/-- The defining formula of `struveHCore`. -/
theorem struveHCore_def (ν z : ℂ) :
    struveHCore ν z = ∑' n : ℕ, (-1) ^ n * (z / 2) ^ (2 * n) * struveCoeff ν n := rfl

/-- The ordinary Struve function `𝐇_ν(z)` of DLMF 11.2.1 for complex `ν` and `z`.
The normalization is `(z/2)^(ν+1) * struveHCore ν z`, with the principal complex
power; values at zero use Mathlib's totalized power convention. -/
@[expose,
  dlmf 11.2.E1]
def struveH (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * struveHCore ν z

/-- The defining formula of `struveH`. -/
theorem struveH_def (ν z : ℂ) :
    struveH ν z = (z / 2) ^ (ν + 1) * struveHCore ν z := rfl

/-- The ordinary Struve function on the logarithmic plane, with `z = exp w`.
The power factor is `exp((ν+1)(w-log 2))`; the entire core is evaluated at `exp w`.
The lifted logarithmic coordinate specifies the branch without reducing its argument. -/
@[expose]
def struveHOnLog (ν w : ℂ) : ℂ :=
  exp ((ν + 1) * (w - log 2)) * struveHCore ν (exp w)

/-- The defining formula of `struveHOnLog`. -/
theorem struveHOnLog_def (ν w : ℂ) :
    struveHOnLog ν w = exp ((ν + 1) * (w - log 2)) * struveHCore ν (exp w) := rfl

/-- The entire normalized modified Struve series for complex order `ν` and argument `z`.
Its coefficient is `1 / (Γ(n+3/2) Γ(n+ν+3/2))` multiplying `(z/2)^(2n)`.
Reciprocal Gamma coefficients retain the exceptional orders. -/
@[expose]
def struveLCore (ν z : ℂ) : ℂ :=
  ∑' n : ℕ, 1 * (z / 2) ^ (2 * n) * struveCoeff ν n

/-- The defining formula of `struveLCore`. -/
theorem struveLCore_def (ν z : ℂ) :
    struveLCore ν z = ∑' n : ℕ, 1 * (z / 2) ^ (2 * n) * struveCoeff ν n := rfl

/-- The modified Struve function `𝐋_ν(z)` of DLMF 11.2.2 for complex `ν` and `z`.
The normalization is `(z/2)^(ν+1) * struveLCore ν z`, with the principal complex
power; values at zero use Mathlib's totalized power convention. -/
@[expose,
  dlmf 11.2.E2]
def struveL (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * struveLCore ν z

/-- The defining formula of `struveL`. -/
theorem struveL_def (ν z : ℂ) :
    struveL ν z = (z / 2) ^ (ν + 1) * struveLCore ν z := rfl

/-- The modified Struve function on the logarithmic plane, with `z = exp w`.
The power factor is `exp((ν+1)(w-log 2))`; the entire core is evaluated at `exp w`.
The lifted logarithmic coordinate specifies the branch without reducing its argument. -/
@[expose]
def struveLOnLog (ν w : ℂ) : ℂ :=
  exp ((ν + 1) * (w - log 2)) * struveLCore ν (exp w)

/-- The defining formula of `struveLOnLog`. -/
theorem struveLOnLog_def (ν w : ℂ) :
    struveLOnLog ν w = exp ((ν + 1) * (w - log 2)) * struveLCore ν (exp w) := rfl

/-- A common signed regularized-series representation of the ordinary and modified Struve functions.
-/
@[expose]
def struveQuadratic (ν σ z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2,ν + 3 / 2} (σ * z ^ 2 / 4)

/-- The defining formula of `struveQuadratic`. -/
theorem struveQuadratic_def (ν σ z : ℂ) :
    struveQuadratic ν σ z =
      (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2,ν + 3 / 2} (σ * z ^ 2 / 4) := rfl

/-- The auxiliary ordinary Struve function `H_ν(z) - Y_ν(z)`. -/
@[expose,
  dlmf 11.2.E5]
def struveK (ν z : ℂ) : ℂ :=
  struveH ν z - besselY ν z

/-- The defining formula of `struveK`. -/
theorem struveK_def (ν z : ℂ) :
    struveK ν z = struveH ν z - besselY ν z := rfl

/-- The auxiliary modified Struve function `L_ν(z) - I_ν(z)`. -/
@[expose,
  dlmf 11.2.E6]
def struveM (ν z : ℂ) : ℂ :=
  struveL ν z - besselI ν z

/-- The defining formula of `struveM`. -/
theorem struveM_def (ν z : ℂ) :
    struveM ν z = struveL ν z - besselI ν z := rfl

/-- The ordinary or modified inhomogeneous Bessel equation defining a Struve solution, with the
DLMF reciprocal-Gamma forcing term. -/
@[expose,
  dlmf 11.2.E7, dlmf 11.2.E9]
def StruveEquation (ν : ℂ) (modified : Bool) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  iteratedDeriv 2 f z + deriv f z / z + ((if modified then -1 else 1) - ν ^ 2 / z ^ 2) * f z =
      (z / 2) ^ (ν - 1) / (Real.sqrt π * Gamma (ν + 1 / 2))

/-- The defining condition of `StruveEquation`. -/
theorem struveEquation_iff (ν : ℂ) (modified : Bool) (f : ℂ → ℂ) (z : ℂ) :
    StruveEquation ν modified f z ↔
      iteratedDeriv 2 f z + deriv f z / z + ((if modified then -1 else 1) - ν ^ 2 / z ^ 2) * f z =
        (z / 2) ^ (ν - 1) / (Real.sqrt π * Gamma (ν + 1 / 2)) := Iff.rfl

/-- An analytic function on S satisfying the ordinary or modified Struve differential equation at
each point of S. -/
@[expose]
def IsStruveSolutionOn (ν : ℂ) (modified : Bool) (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ z ∈ S, StruveEquation ν modified f z

/-- The defining condition of `IsStruveSolutionOn`. -/
theorem isStruveSolutionOn_iff (ν : ℂ) (modified : Bool) (f : ℂ → ℂ) (S : Set ℂ) :
    IsStruveSolutionOn ν modified f S ↔
      AnalyticOnNhd ℂ f S ∧ ∀ z ∈ S, StruveEquation ν modified f z := Iff.rfl

end DLMF.Struve
