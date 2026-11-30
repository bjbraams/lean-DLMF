/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# The von Mises distribution function (Temme §11.5)

The von Mises angular distribution function
`F(θ,κ) = (2π I₀(κ))⁻¹ ∫_{-π}^θ e^{κ cos t} dt` of Temme, *Special Functions* (1996), (11.86),
normalized by TauCeti's real modified Bessel function `Real.besselI 0` through
`2π I₀(κ) = ∫_{-π}^{π} e^{κ cos t} dt` (Temme (11.85)).

## Main definitions

* `Real.vonMisesCDF`: the distribution function `F(θ,κ)`, defined for all real `θ, κ`.

## Main results

* `Real.vonMisesCDF_def`: the defining integral.
* `Real.vonMisesCDF_neg_pi`, `Real.vonMisesCDF_pi`: `F(-π,κ) = 0` and `F(π,κ) = 1`.

The expansions (11.87)–(11.89) are in `DLMF.Statistical.VonMises`.
-/

public noncomputable section
open MeasureTheory
open scoped Real
namespace DLMF.Statistical

/-- The von Mises angular distribution function
`F(θ,κ) = (2π I₀(κ))⁻¹ ∫_{-π}^θ e^{κ cos t} dt` (Temme (11.86)). For `κ ≥ 0` it is the
cumulative distribution function on `[-π,π]` of the von Mises law with mean direction `0` and
concentration `κ`; the same formula defines it for every real `θ` and `κ`. -/
@[expose]
def Real.vonMisesCDF (θ κ : ℝ) : ℝ :=
  (∫ t : ℝ in -Real.pi..θ, Real.exp (κ * Real.cos t)) /
    (2 * Real.pi * Real.besselI 0 κ)

/-- The defining integral of the von Mises distribution function, Temme (11.86). -/
theorem Real.vonMisesCDF_def (θ κ : ℝ) :
    Real.vonMisesCDF θ κ =
      (∫ t : ℝ in -Real.pi..θ, Real.exp (κ * Real.cos t)) /
        (2 * Real.pi * Real.besselI 0 κ) := rfl

/-- The von Mises distribution function vanishes at the left endpoint: `F(-π,κ) = 0`. -/
@[simp] theorem Real.vonMisesCDF_neg_pi (κ : ℝ) : Real.vonMisesCDF (-Real.pi) κ = 0 := by
  simp [Real.vonMisesCDF]

/-- The von Mises distribution function is `1` at the right endpoint: `F(π,κ) = 1`, by
`∫_{-π}^{π} e^{κ cos t} dt = 2π I₀(κ)` (Temme (11.85)). -/
@[simp] theorem Real.vonMisesCDF_pi (κ : ℝ) : Real.vonMisesCDF Real.pi κ = 1 := by
  have h := _root_.Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [Real.vonMisesCDF, h]
  exact div_self (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (ne_of_gt (_root_.Real.besselI_zero_left_pos κ)))

end DLMF.Statistical
