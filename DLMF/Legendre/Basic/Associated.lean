/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Functions

/-!
# Associated Legendre, Ferrers and conical functions (DLMF §§14.3, 14.20)

## Main definitions

* `legendreBranchPower`: the power `(z² - 1)^{c/2}`, continued from `z > 1`.
* `associatedP`: `P^μ_ν(z) = ((z+1)/(z-1))^{μ/2} 𝐅(ν+1, -ν; 1-μ; (1-z)/2)` (DLMF 14.3.6).
* `olverQ`: Olver's `𝑸^μ_ν` (DLMF 14.3.10), regularized before multiplying by Gamma so that
  exceptional parameters are retained.
* `associatedQ`: the classical `Q^μ_ν` (DLMF 14.3.7).
* `LegendreQRegular`: the condition `ν + μ ∉ {-1, -2, …}`.
* `ferrersW1`, `ferrersW2`: the auxiliary functions `w₁`, `w₂` of DLMF 14.3.13–14.3.14.
* `ferrersQ`: the Ferrers function `𝖰^μ_ν` (DLMF 14.3.12).
* `conicalP`, `conicalQHat`: the conical function `𝖯^{-μ}_{-1/2+iτ}` and Dunster's companion
  `𝖰̂^{-μ}_{-1/2+iτ}` (DLMF 14.20.2).

## Implementation notes

The representation of `𝖰^μ_ν` through `w₁` and `w₂` supplies integer-order values without
division by `sin(μπ)`. The properties of these functions are in `DLMF.Legendre.Associated` and
`DLMF.Legendre.Conical`.
-/

public noncomputable section

open Complex DLMF.Hypergeometric

open scoped Real

namespace DLMF.Legendre

/-- The branch power `(z² - 1)^{μ/2} = exp(μ/2 (log(z - 1) + log(z + 1)))` with principal
logarithms. It is analytic on `ℂ ∖ (-∞, 1]` and equals the real power `(x² - 1)^{μ/2}` for real
`x > 1`; it is the power used in DLMF 14.3.7 and 14.3.10. -/
@[expose]
def legendreBranchPower (μ z : ℂ) : ℂ :=
  exp (μ/2*(log (z-1)+log (z+1)))

/-- The defining equation of `legendreBranchPower`. -/
theorem legendreBranchPower_def (μ z : ℂ) :
    legendreBranchPower μ z = exp (μ/2*(log (z-1)+log (z+1))) := rfl

/-- DLMF 14.3.6: the associated Legendre function of the first kind, `P^μ_ν(z) =
((z+1)/(z-1))^{μ/2} 𝐅(ν+1, -ν; 1-μ; (1-z)/2)` with principal branches and the regularized
hypergeometric function `𝐅`. -/
@[expose,
  dlmf 14.3.E6]
def associatedP (ν μ z : ℂ) : ℂ :=
  exp (μ/2*(log (z+1)-log (z-1)))*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-z)/2)

/-- The defining equation of `associatedP`. -/
theorem associatedP_def (ν μ z : ℂ) :
    associatedP ν μ z =
      exp (μ/2*(log (z+1)-log (z-1)))*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-z)/2) :=
  rfl

/-- DLMF 14.3.10: Olver's associated Legendre function of the second kind,
`𝑸^μ_ν(z) = √π (z² - 1)^{μ/2} / (2^{ν+1} z^{ν+μ+1}) 𝐅((ν+μ+2)/2, (ν+μ+1)/2; ν+3/2; 1/z²)`, with
the branch power `legendreBranchPower`, the principal power `z^{ν+μ+1}` and the regularized
hypergeometric function `𝐅`. It is analytic on `ℂ ∖ (-∞, 1]` and defined for all complex `ν`,
`μ`; unlike `Q^μ_ν` it has no poles in `ν + μ`. -/
@[expose,
  dlmf 14.3.E10]
def olverQ (ν μ z : ℂ) : ℂ :=
  Real.sqrt π*legendreBranchPower μ z/(2^(ν+1)*z^(ν+μ+1))*
    regularizedGaussHypergeometric ((ν+μ+2)/2) ((ν+μ+1)/2) (ν+3/2) (1/z^2)

/-- The defining equation of `olverQ`. -/
theorem olverQ_def (ν μ z : ℂ) :
    olverQ ν μ z =
      Real.sqrt π*legendreBranchPower μ z/(2^(ν+1)*z^(ν+μ+1))*
        regularizedGaussHypergeometric ((ν+μ+2)/2) ((ν+μ+1)/2) (ν+3/2) (1/z^2) := rfl

/-- DLMF 14.3.7: the associated Legendre function of the second kind
`Q^μ_ν(z) = e^{μπi} Γ(ν+μ+1) 𝑸^μ_ν(z)` on `ℂ ∖ (-∞, 1]`. DLMF defines it for
`ν + μ ∉ {-1, -2, …}` (`LegendreQRegular`); at those parameters Lean's `Γ(ν+μ+1) = 0` makes the
value `0`. -/
@[expose,
  dlmf 14.3.E7]
def associatedQ (ν μ z : ℂ) : ℂ :=
  exp (μ*π*I)*Gamma (ν+μ+1)*olverQ ν μ z

/-- The defining equation of `associatedQ`. -/
theorem associatedQ_def (ν μ z : ℂ) :
    associatedQ ν μ z = exp (μ*π*I)*Gamma (ν+μ+1)*olverQ ν μ z := rfl

/-- The parameter condition `ν + μ ∉ {-1, -2, -3, …}` under which the classical `Q^μ_ν` and Ferrers
`𝖰^μ_ν` are defined. -/
@[expose]
def LegendreQRegular (ν μ : ℂ) : Prop :=
  ∀ n : ℕ, ν+μ ≠ -(n+1)

/-- The defining property of `LegendreQRegular`. -/
theorem legendreQRegular_iff (ν μ : ℂ) :
    LegendreQRegular ν μ ↔ ∀ n : ℕ, ν+μ ≠ -(n+1) := Iff.rfl

/-- DLMF 14.3.13: the even Ferrers auxiliary function `w₁(ν, μ, x) = 2^μ Γ((ν+μ+1)/2)/Γ((ν-μ+2)/2)
(1-x²)^{-μ/2} 𝐅(-(ν+μ)/2, (ν-μ+1)/2; 1/2; x²)`. -/
@[expose,
  dlmf 14.3.E13]
def ferrersW1 (ν μ : ℂ) (x : ℝ) : ℂ :=
  2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)*(1-x^2:ℂ)^(-μ/2)*
    regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) (x^2)

/-- The defining equation of `ferrersW1`. -/
theorem ferrersW1_def (ν μ : ℂ) (x : ℝ) :
    ferrersW1 ν μ x =
      2^μ*Gamma ((ν+μ+1)/2)/Gamma ((ν-μ+2)/2)*(1-x^2:ℂ)^(-μ/2)*
        regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) (x^2) := rfl

/-- DLMF 14.3.14: the odd Ferrers auxiliary function `w₂(ν, μ, x) = 2^μ Γ((ν+μ+2)/2)/Γ((ν-μ+1)/2) x
(1-x²)^{-μ/2} 𝐅((1-ν-μ)/2, (ν-μ+2)/2; 3/2; x²)`. -/
@[expose,
  dlmf 14.3.E14]
def ferrersW2 (ν μ : ℂ) (x : ℝ) : ℂ :=
  2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)*x*(1-x^2:ℂ)^(-μ/2)*
    regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) (x^2)

/-- The defining equation of `ferrersW2`. -/
theorem ferrersW2_def (ν μ : ℂ) (x : ℝ) :
    ferrersW2 ν μ x =
      2^μ*Gamma ((ν+μ+2)/2)/Gamma ((ν-μ+1)/2)*x*(1-x^2:ℂ)^(-μ/2)*
        regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) (x^2) := rfl

/-- DLMF 14.3.12: the Ferrers function of the second kind on `(-1, 1)`,
`𝖰^μ_ν(x) = -(π/2) sin((ν+μ)π/2) w₁(ν, μ, x) + (π/2) cos((ν+μ)π/2) w₂(ν, μ, x)`, with `w₁`, `w₂`
of DLMF 14.3.13–14.3.14. This form gives the values at integer `μ` without the division by
`sin(μπ)` of DLMF 14.3.2. DLMF requires `ν + μ ∉ {-1, -2, …}` (`LegendreQRegular`); at those
parameters the Gamma factors of `w₁`, `w₂` take Lean's value `Γ = 0`. -/
@[expose,
  dlmf 14.3.E12]
def ferrersQ (ν μ : ℂ) (x : ℝ) : ℂ :=
  -π/2*sin ((ν+μ)*π/2)*ferrersW1 ν μ x+π/2*cos ((ν+μ)*π/2)*ferrersW2 ν μ x

/-- The defining equation of `ferrersQ`. -/
theorem ferrersQ_def (ν μ : ℂ) (x : ℝ) :
    ferrersQ ν μ x = -π/2*sin ((ν+μ)*π/2)*ferrersW1 ν μ x+π/2*cos ((ν+μ)*π/2)*ferrersW2 ν μ x := rfl

/-- The conical Ferrers function `𝖯^{-μ}_{-1/2+iτ}(x)`, i.e. `ferrersP (-1/2 + iτ) (-μ) x`, for real
`τ, μ, x`. -/
@[expose]
def conicalP (τ μ x : ℝ) : ℂ :=
  ferrersP (-1/2+I*τ) (-μ) x

/-- The defining equation of `conicalP`. -/
theorem conicalP_def (τ μ x : ℝ) :
    conicalP τ μ x = ferrersP (-1/2+I*τ) (-μ) x := rfl

/-- DLMF 14.20.2: Dunster's conical function
`𝖰̂^{-μ}_{-1/2+iτ}(x) = ℜ(e^{μπi} 𝖰^{-μ}_{-1/2+iτ}(x)) - (π/2) sin(μπ) 𝖯^{-μ}_{-1/2+iτ}(x)` for
real `τ`, `μ` and `x ∈ (-1, 1)`. -/
@[expose,
  dlmf 14.20.E2]
def conicalQHat (τ μ x : ℝ) : ℂ :=
  ((exp (μ*π*I)*ferrersQ (-1/2+I*τ) (-μ) x).re:ℂ)-π/2*Real.sin (μ*π)*conicalP τ μ x

/-- The defining equation of `conicalQHat`. -/
theorem conicalQHat_def (τ μ x : ℝ) :
    conicalQHat τ μ x =
      ((exp (μ*π*I)*ferrersQ (-1/2+I*τ) (-μ) x).re:ℂ)-π/2*Real.sin (μ*π)*conicalP τ μ x := rfl

end DLMF.Legendre
