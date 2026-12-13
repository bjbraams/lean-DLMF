/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real Legendre elliptic integrals

This file defines the complete and incomplete Legendre elliptic integrals of the first, second
and third kinds for a real parameter `m = k²` (DLMF §19.2, Temme §12.2).

## Main definitions

* `Real.completeEllipticKOfParameter`, `Real.completeEllipticEOfParameter`: the complete integrals
  `K(m)` and `E(m)` (DLMF 19.2.8).
* `Real.incompleteEllipticFOfParameter`, `Real.incompleteEllipticEOfParameter`: the incomplete
  integrals `F(φ|m)` and `E(φ|m)` (DLMF 19.2.4–19.2.5).
* `Real.incompleteEllipticPiOfParameter`, `Real.completeEllipticPiOfParameter`: the integrals of the
  third kind `Π(φ, n, m)` and `Π(n, m)`, with DLMF's argument order (DLMF 19.2.7).
* `piIntegrand`: the integrand of the third kind.
* `piZeroPrimitive`: a smooth antiderivative of `(cos²φ + c² sin²φ)⁻¹`.

## Main results

* `continuous_one_sub_mul_sin_sq_rpow`: continuity of the integrands `(1 - m sin²θ)^p`.

## Upstream results

Positivity of the base, `0 < 1 - m sin²θ` for `m < 1`, is `TauCeti.one_sub_mul_sin_sq_pos` from
`TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds`.

-/

public noncomputable section

open Real Set Filter
open scoped Topology

namespace DLMF.EllipticIntegrals

/-- Upper bound for the base `1 - m sin²θ`. -/
theorem one_sub_mul_sin_sq_le {m : ℝ} (θ : ℝ) : 1 - m * sin θ ^ 2 ≤ 1 + |m| := by
  nlinarith [sin_sq_le_one θ, sq_nonneg (sin θ), abs_nonneg m, neg_abs_le m, le_abs_self m]

/-- For `m < 1`, `θ ↦ (1 - m sin²θ)^p` is continuous. -/
theorem continuous_one_sub_mul_sin_sq_rpow {m : ℝ} (hm : m < 1) (p : ℝ) :
    Continuous fun θ : ℝ => (1 - m * sin θ ^ 2) ^ p :=
  (by fun_prop : Continuous fun θ : ℝ => 1 - m * sin θ ^ 2).rpow_const
    fun θ => Or.inl (TauCeti.one_sub_mul_sin_sq_pos hm θ).ne'

/-- The complete elliptic integral of the first kind in Legendre's form, with parameter
`m = k²`: `K(m) = ∫₀^{π/2} (1 - m sin²θ)^{-1/2} dθ` (DLMF 19.2.8). -/
@[expose,
  dlmf 19.2.E8]
def Real.completeEllipticKOfParameter (m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(π / 2),
    (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)

/-- The defining equation of `completeEllipticKOfParameter`. -/
theorem Real.completeEllipticKOfParameter_def (m : ℝ) :
    completeEllipticKOfParameter m =
      ∫ θ in (0 : ℝ)..(π / 2), (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) := rfl

/-- The complete elliptic integral of the second kind, with parameter `m = k²`:
`E(m) = ∫₀^{π/2} (1 - m sin²θ)^{1/2} dθ` (DLMF 19.2.8). -/
@[expose,
  dlmf 19.2.E8]
def Real.completeEllipticEOfParameter (m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(π / 2),
    (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ)

/-- The defining equation of `completeEllipticEOfParameter`. -/
theorem Real.completeEllipticEOfParameter_def (m : ℝ) :
    completeEllipticEOfParameter m =
      ∫ θ in (0 : ℝ)..(π / 2), (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) := rfl

/-- Legendre's incomplete integral of the first kind `F(φ|m) = ∫₀^φ (1 - m sin²θ)^{-1/2} dθ`
(DLMF 19.2.4, Temme (12.15)). -/
@[expose,
  dlmf 19.2.E4]
def Real.incompleteEllipticFOfParameter (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ,
    (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)

/-- The defining equation of `incompleteEllipticFOfParameter`. -/
theorem Real.incompleteEllipticFOfParameter_def (φ m : ℝ) :
    incompleteEllipticFOfParameter φ m =
      ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) := rfl

/-- Legendre's incomplete integral of the second kind `E(φ|m) = ∫₀^φ (1 - m sin²θ)^{1/2} dθ`
(DLMF 19.2.5, Temme (12.16)). -/
@[expose,
  dlmf 19.2.E5]
def Real.incompleteEllipticEOfParameter (φ m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ,
    (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ)

/-- The defining equation of `incompleteEllipticEOfParameter`. -/
theorem Real.incompleteEllipticEOfParameter_def (φ m : ℝ) :
    incompleteEllipticEOfParameter φ m = ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) := rfl

/-- The integrand `(1 - n sin²θ)⁻¹ (1 - m sin²θ)^{-1/2}` of the third kind. -/
@[expose]
def piIntegrand (n m θ : ℝ) : ℝ := (1 - n * sin θ ^ 2)⁻¹ * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ)

/-- The defining equation of `piIntegrand`. -/
theorem piIntegrand_def (n m θ : ℝ) :
    piIntegrand n m θ = (1 - n * sin θ ^ 2)⁻¹ * (1 - m * sin θ ^ 2) ^ (-(1 / 2) : ℝ) := rfl

/-- Legendre's incomplete integral of the third kind in the parameter `m = k²`, with DLMF's
argument order (amplitude, characteristic `n = α²`, parameter):
`Π(φ, n, m) = ∫₀^φ (1 - n sin²θ)⁻¹ (1 - m sin²θ)^{-1/2} dθ` (DLMF 19.2.7, Temme (12.17)),
used here for `n < 1`, `m < 1` where no principal value is needed. -/
@[expose,
  dlmf 19.2.E7]
def Real.incompleteEllipticPiOfParameter (φ n m : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, piIntegrand n m θ

/-- The defining equation of `incompleteEllipticPiOfParameter`. -/
theorem Real.incompleteEllipticPiOfParameter_def (φ n m : ℝ) :
    incompleteEllipticPiOfParameter φ n m = ∫ θ in (0 : ℝ)..φ, piIntegrand n m θ := rfl

/-- The complete integral of the third kind `Π(n, m) = Π(π/2, n, m)` (DLMF 19.2.7). -/
@[expose]
def Real.completeEllipticPiOfParameter (n m : ℝ) : ℝ :=
    Real.incompleteEllipticPiOfParameter (π / 2) n m

/-- The defining equation of `completeEllipticPiOfParameter`. -/
theorem Real.completeEllipticPiOfParameter_def (n m : ℝ) :
    completeEllipticPiOfParameter n m = Real.incompleteEllipticPiOfParameter (π / 2) n m := rfl

/-- A smooth antiderivative of `(cos²φ + c² sin²φ)⁻¹`, equal to `arctan(c tan φ)/c` on
`(-π/2, π/2)`. -/
@[expose]
def piZeroPrimitive (c φ : ℝ) : ℝ :=
  (φ - arctan ((1 - c) * sin φ * cos φ / (cos φ ^ 2 + c * sin φ ^ 2))) / c

/-- The defining equation of `piZeroPrimitive`. -/
theorem piZeroPrimitive_def (c φ : ℝ) :
    piZeroPrimitive c φ =
      (φ - arctan ((1 - c) * sin φ * cos φ / (cos φ ^ 2 + c * sin φ ^ 2))) / c := rfl

end DLMF.EllipticIntegrals
