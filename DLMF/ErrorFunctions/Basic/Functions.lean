/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.Confluent.Basic.ErrorFunctions

/-!
# Complex error, Fresnel, Dawson and Gaussian primitives

Definitions of the entire functions of DLMF §7.2, of the alternative notations of DLMF §7.1,
of the repeated integrals of `erfc` (DLMF §7.18) and of the Voigt functions (DLMF §7.19).
The complex error functions `erf` and `erfc` themselves are defined in
`DLMF.Confluent.Basic.ErrorFunctions`.

## Main definitions

* `faddeevaW`: the Faddeeva function `w(z)` (DLMF 7.2.3).
* `dawsonF`: Dawson's integral `F(z)` (DLMF 7.2.5).
* `fresnelC`, `fresnelS`, `fresnelTail`: the Fresnel integrals `C(z)`, `S(z)` and
  `ℱ(z)` (DLMF 7.2.6–7.2.8).
* `fresnelAuxiliaryFComplex`, `fresnelAuxiliaryGComplex`: the auxiliary functions `f(z)`, `g(z)`
  (DLMF 7.2.10, 7.2.11).
* `goodwinStatonG`: the Goodwin–Staton integral `G(z)` on the slit plane (DLMF 7.2.12).
* `gaussianTail`, `gaussianCdf`, `scaledErf`, `dawsonPrimitive`: the alternative notations
  `Q`, `P`, `Erf` and `Erfi` of DLMF §7.1.
* `fresnelC1`, `fresnelS1`, `fresnelC2`, `fresnelS2`: the alternative Fresnel normalizations of
  DLMF §7.1.
* `iteratedErfc`: the repeated integrals `iⁿ erfc(z)` (DLMF 7.18.1, 7.18.2); only indices
  `n ≥ -1` are meaningful.
* `Real.voigtU`, `Real.voigtV`: the Voigt functions for `t > 0` (DLMF 7.19.1, 7.19.2).
* `Real.voigtH`: the line-broadening function for `a > 0` (DLMF 7.19.4).
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric
open MeasureTheory

open DLMF.Core

namespace DLMF.Confluent

/-- The Faddeeva function `w(z) = e^{-z²} erfc(-iz)` (DLMF 7.2.3), entire in `z`. -/
@[expose,
  dlmf 7.2.E3]
def faddeevaW (z : ℂ) : ℂ :=
  exp (-z ^ 2) * erfc (-I * z)

/-- The defining formula of `faddeevaW`. -/
theorem faddeevaW_def (z : ℂ) : faddeevaW z = exp (-z ^ 2) * erfc (-I * z) := rfl

/-- Dawson's integral `F(z) = e^{-z²} ∫₀^z e^{t²} dt` (DLMF 7.2.5), entire in `z`; the integral
is taken along the segment from `0` to `z` (`DLMF.Core.primitive`). -/
@[expose,
  dlmf 7.2.E5]
def dawsonF (z : ℂ) : ℂ :=
  exp (-z ^ 2) * primitive (fun t => exp (t ^ 2)) z

/-- The defining formula of `dawsonF`. -/
theorem dawsonF_def (z : ℂ) : dawsonF z = exp (-z ^ 2) * primitive (fun t => exp (t ^ 2)) z :=
  rfl

/-- The Fresnel cosine integral `C(z) = ∫₀^z cos(πt²/2) dt` (DLMF 7.2.7), entire in `z`, the
integral taken along the segment from `0` to `z`. -/
@[expose,
  dlmf 7.2.E7]
def fresnelC (z : ℂ) : ℂ :=
  primitive (fun t => cos (π * t ^ 2 / 2)) z

/-- The defining formula of `fresnelC`. -/
theorem fresnelC_def (z : ℂ) : fresnelC z = primitive (fun t => cos (π * t ^ 2 / 2)) z := rfl

/-- The Fresnel sine integral `S(z) = ∫₀^z sin(πt²/2) dt` (DLMF 7.2.8), entire in `z`, the
integral taken along the segment from `0` to `z`. -/
@[expose,
  dlmf 7.2.E8]
def fresnelS (z : ℂ) : ℂ :=
  primitive (fun t => sin (π * t ^ 2 / 2)) z

/-- The defining formula of `fresnelS`. -/
theorem fresnelS_def (z : ℂ) : fresnelS z = primitive (fun t => sin (π * t ^ 2 / 2)) z := rfl

/-- The Fresnel tail `ℱ(z) = (1 + i)/2 - C(z) - i S(z)` (DLMF 7.2.6), entire in `z`; for real
`z` it is `∫_z^∞ e^{πit²/2} dt`. -/
@[expose,
  dlmf 7.2.E6]
def fresnelTail (z : ℂ) : ℂ :=
  (1 + I) / 2 - fresnelC z - I * fresnelS z

/-- The defining formula of `fresnelTail`. -/
theorem fresnelTail_def (z : ℂ) : fresnelTail z = (1 + I) / 2 - fresnelC z - I * fresnelS z :=
  rfl

/-- The auxiliary Fresnel function
`f(z) = (1/2 - S(z)) cos(πz²/2) - (1/2 - C(z)) sin(πz²/2)` (DLMF 7.2.10), entire in `z`.
On the real line it is `fresnelAuxiliaryF` (`fresnelAuxiliaryFComplex_ofReal`). -/
@[expose,
  dlmf 7.2.E10]
def fresnelAuxiliaryFComplex (z : ℂ) : ℂ :=
  (1 / 2 - fresnelS z) * cos (π * z ^ 2 / 2) - (1 / 2 - fresnelC z) * sin (π * z ^ 2 / 2)

/-- The defining formula of `fresnelAuxiliaryFComplex`. -/
theorem fresnelAuxiliaryFComplex_def (z : ℂ) :
    fresnelAuxiliaryFComplex z =
      (1 / 2 - fresnelS z) * cos (π * z ^ 2 / 2) - (1 / 2 - fresnelC z) * sin (π * z ^ 2 / 2) :=
  rfl

/-- The auxiliary Fresnel function
`g(z) = (1/2 - C(z)) cos(πz²/2) + (1/2 - S(z)) sin(πz²/2)` (DLMF 7.2.11), entire in `z`.
On the real line it is `fresnelAuxiliaryG` (`fresnelAuxiliaryGComplex_ofReal`). -/
@[expose,
  dlmf 7.2.E11]
def fresnelAuxiliaryGComplex (z : ℂ) : ℂ :=
  (1 / 2 - fresnelC z) * cos (π * z ^ 2 / 2) + (1 / 2 - fresnelS z) * sin (π * z ^ 2 / 2)

/-- The defining formula of `fresnelAuxiliaryGComplex`. -/
theorem fresnelAuxiliaryGComplex_def (z : ℂ) :
    fresnelAuxiliaryGComplex z =
      (1 / 2 - fresnelC z) * cos (π * z ^ 2 / 2) + (1 / 2 - fresnelS z) * sin (π * z ^ 2 / 2) :=
  rfl

/-- The Goodwin–Staton integral `G(z) = ∫₀^∞ e^{-t²}/(t + z) dt` (DLMF 7.2.12), meaningful for
`|ph z| < π`. On the closed negative real axis the integrand is singular and the Bochner
integral may take the junk value `0`. -/
@[expose,
  dlmf 7.2.E12]
def goodwinStatonG (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 2) / (t + z)

/-- The defining integral of `goodwinStatonG`. -/
theorem goodwinStatonG_def (z : ℂ) :
    goodwinStatonG z = ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) ^ 2) / (t + z) := rfl

/-- The upper Gaussian tail `Q(z) = erfc(z/√2)/2` of DLMF §7.1 (7.1 notation `Q`). -/
@[expose]
def gaussianTail (z : ℂ) : ℂ :=
  erfc (z / Real.sqrt 2) / 2

/-- The defining formula of `gaussianTail`. -/
theorem gaussianTail_def (z : ℂ) : gaussianTail z = erfc (z / Real.sqrt 2) / 2 := rfl

/-- The Gaussian distribution function `P(z) = Φ(z) = erfc(-z/√2)/2` of DLMF §7.1. -/
@[expose]
def gaussianCdf (z : ℂ) : ℂ :=
  erfc (-z / Real.sqrt 2) / 2

/-- The defining formula of `gaussianCdf`. -/
theorem gaussianCdf_def (z : ℂ) : gaussianCdf z = erfc (-z / Real.sqrt 2) / 2 := rfl

/-- The notation `Erf z = (√π/2) erf z = ∫₀^z e^{-t²} dt` of DLMF §7.1. -/
@[expose]
def scaledErf (z : ℂ) : ℂ :=
  Real.sqrt π / 2 * erf z

/-- The defining formula of `scaledErf`. -/
theorem scaledErf_def (z : ℂ) : scaledErf z = Real.sqrt π / 2 * erf z := rfl

/-- The notation `Erfi z = e^{z²} F(z) = ∫₀^z e^{t²} dt` of DLMF §7.1, without the factor
`2/√π` of the usual `erfi`. -/
@[expose]
def dawsonPrimitive (z : ℂ) : ℂ :=
  exp (z ^ 2) * dawsonF z

/-- The defining formula of `dawsonPrimitive`. -/
theorem dawsonPrimitive_def (z : ℂ) : dawsonPrimitive z = exp (z ^ 2) * dawsonF z := rfl

/-- The Fresnel normalization `C₁(z) = C(√(2/π) z) = √(2/π) ∫₀^z cos t² dt` of DLMF §7.1. -/
@[expose]
def fresnelC1 (z : ℂ) : ℂ :=
  fresnelC (Real.sqrt (2 / π) * z)

/-- The defining formula of `fresnelC1`. -/
theorem fresnelC1_def (z : ℂ) : fresnelC1 z = fresnelC (Real.sqrt (2 / π) * z) := rfl

/-- The Fresnel normalization `S₁(z) = S(√(2/π) z) = √(2/π) ∫₀^z sin t² dt` of DLMF §7.1. -/
@[expose]
def fresnelS1 (z : ℂ) : ℂ :=
  fresnelS (Real.sqrt (2 / π) * z)

/-- The defining formula of `fresnelS1`. -/
theorem fresnelS1_def (z : ℂ) : fresnelS1 z = fresnelS (Real.sqrt (2 / π) * z) := rfl

/-- The Fresnel normalization `C₂(z) = C((2z/π)^{1/2})` of DLMF §7.1, with the principal square
root; for `z > 0` it is `(2π)^{-1/2} ∫₀^z t^{-1/2} cos t dt`. -/
@[expose]
def fresnelC2 (z : ℂ) : ℂ :=
  fresnelC ((2 * z / π) ^ (1 / 2 : ℂ))

/-- The defining formula of `fresnelC2`. -/
theorem fresnelC2_def (z : ℂ) : fresnelC2 z = fresnelC ((2 * z / π) ^ (1 / 2 : ℂ)) := rfl

/-- The Fresnel normalization `S₂(z) = S((2z/π)^{1/2})` of DLMF §7.1, with the principal square
root; for `z > 0` it is `(2π)^{-1/2} ∫₀^z t^{-1/2} sin t dt`. -/
@[expose]
def fresnelS2 (z : ℂ) : ℂ :=
  fresnelS ((2 * z / π) ^ (1 / 2 : ℂ))

/-- The defining formula of `fresnelS2`. -/
theorem fresnelS2_def (z : ℂ) : fresnelS2 z = fresnelS ((2 * z / π) ^ (1 / 2 : ℂ)) := rfl

/-- The repeated integrals of the complementary error function (DLMF 7.18.1–7.18.2):
`i⁻¹erfc z = (2/√π) e^{-z²}` and, for `n ≥ 0`,
`iⁿerfc z = (2/√π) ∫₀^∞ tⁿ/n! e^{-(z+t)²} dt`, which equals `∫_z^∞ iⁿ⁻¹erfc t dt` and gives
`i⁰erfc = erfc`. Indices `n ≤ -2` have no meaning in DLMF and take the junk value `0`. -/
@[expose,
  dlmf 7.18.E1, dlmf 7.18.E2]
def iteratedErfc (n : ℤ) (z : ℂ) : ℂ :=
  if n = -1 then 2 / Real.sqrt π * exp (-z ^ 2) else if n < 0 then 0 else
    2 / Real.sqrt π *
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n.toNat / (n.toNat.factorial : ℂ) * exp (-(z + t) ^ 2))

/-- The defining formula of `iteratedErfc`. -/
theorem iteratedErfc_def (n : ℤ) (z : ℂ) :
    iteratedErfc n z =
      if n = -1 then 2 / Real.sqrt π * exp (-z ^ 2) else if n < 0 then 0 else
        2 / Real.sqrt π *
          (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n.toNat / (n.toNat.factorial : ℂ) * exp (-(z + t) ^ 2)) :=
  rfl

/-- For `n ≥ 0`, `iⁿerfc z = (2/√π) ∫₀^∞ tⁿ/n! e^{-(z+t)²} dt` (DLMF 7.18.2). -/
theorem iteratedErfc_natCast (n : ℕ) (z : ℂ) :
    iteratedErfc n z =
      2 / Real.sqrt π *
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ n / (n.factorial : ℂ) * exp (-(z + t) ^ 2)) := by
  have h1 : (n : ℤ) ≠ -1 := by omega
  have h2 : ¬ (n : ℤ) < 0 := by omega
  simp only [iteratedErfc_def, h1, h2, ite_false, Int.toNat_natCast]

/-- The Voigt function `U(x,t) = (4πt)^{-1/2} ∫_ℝ e^{-(x-y)²/(4t)}/(1 + y²) dy`
(DLMF 7.19.1), meaningful for `t > 0`; for `t ≤ 0` the prefactor `1/√(4πt)` is the junk
value `0`. -/
@[expose,
  dlmf 7.19.E1]
def Real.voigtU (x t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * π * t) * (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2))

/-- The defining integral of `Real.voigtU`. -/
theorem Real.voigtU_def (x t : ℝ) :
    Real.voigtU x t =
      1 / Real.sqrt (4 * π * t) * (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)) :=
  rfl

/-- The Voigt function `V(x,t) = (4πt)^{-1/2} ∫_ℝ y e^{-(x-y)²/(4t)}/(1 + y²) dy`
(DLMF 7.19.2), meaningful for `t > 0`; for `t ≤ 0` it is the junk value `0`. -/
@[expose,
  dlmf 7.19.E2]
def Real.voigtV (x t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * π * t) * (∫ y : ℝ, y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2))

/-- The defining integral of `Real.voigtV`. -/
theorem Real.voigtV_def (x t : ℝ) :
    Real.voigtV x t =
      1 / Real.sqrt (4 * π * t) *
        (∫ y : ℝ, y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)) :=
  rfl

/-- The line-broadening function `H(a,u) = (a/π) ∫_ℝ e^{-t²}/((u - t)² + a²) dt`
(DLMF 7.19.4), meaningful for `a > 0`; at `a = 0` it is the junk value `0`. -/
@[expose,
  dlmf 7.19.E4]
def Real.voigtH (a u : ℝ) : ℝ :=
  a / π * (∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2))

/-- The defining integral of `Real.voigtH`. -/
theorem Real.voigtH_def (a u : ℝ) :
    Real.voigtH a u = a / π * (∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2)) := rfl

end DLMF.Confluent
