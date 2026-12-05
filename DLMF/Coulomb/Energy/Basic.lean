/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Coulomb functions in the variables `r`, `ε`: definitions

DLMF §33.14 reparametrizes the Coulomb wave equation as
`w'' + (ε + 2/r - ℓ(ℓ+1)/r²) w = 0` (33.14.1) with `r = -ηρ`, `ε = 1/η²`, and defines the
regular solution `f(ε,ℓ;r)`, the irregular solution `h(ε,ℓ;r)` and their energy-normalized forms
`s(ε,ℓ;r)`, `c(ε,ℓ;r)`. All of them are real functions of real `ε`, `r` and `ℓ ∈ ℕ`
(except `s`, `c`, which become imaginary when `A(ε,ℓ) < 0`). This file gives the
definitions of DLMF §§33.14–33.20.

## Main definitions

* `coulombKappa ε r`: the quantity `κ` of 33.14.6, with the upper sign `κ = i ε^{-1/2}` for
  `ε > 0` (DLMF: the sign is immaterial). For `ε < 0` the sign follows the sign of `r`
  (`r = 0` takes the `r < 0` branch). At `ε = 0` it is the junk value `0`.
* `coulombEnergyFKummer κ ℓ r`: the complex expression
  `(2r)^{ℓ+1} e^{-r/κ} M(ℓ+1-κ,2ℓ+2,2r/κ)/(2ℓ+1)!` of 33.14.5 as a function of `κ`.
* `coulombEnergyF ε ℓ r`: for `ε ≠ 0` the real part of `coulombEnergyFKummer (coulombKappa ε r) ℓ r`
  (the expression is real, `DLMF.Coulomb.ofReal_coulombEnergyF`); for `ε = 0` the confluent limit
  `(2r)^{ℓ+1} ₀F̃₁(;2ℓ+2;-2r)`, which DLMF 33.20.1–33.20.2 identifies with Bessel functions and
  which is the value of the power series 33.19.1 at `ε = 0`.
* `coulombSFactor ε r`: `S(ε,r)` of 33.14.8.
* `coulombEnergyHFormula ε ℓ r`: the complex right-hand side of 33.14.7, with Whittaker's functions
  written through Kummer's `M` and Tricomi's `U`
  (`W_{κ,ℓ+1/2}(z) = e^{-z/2} z^{ℓ+1} U(ℓ+1-κ,2ℓ+2,z)`, `M_{κ,ℓ+1/2}` likewise).
* `coulombEnergyH ε ℓ r`: the real part of `coulombEnergyHFormula`, except at `ε = 0` and at the
  poles of `Γ(ℓ+1-κ)` (`ε = -1/n²`, `n ≥ ℓ+1`, `r > 0`, where 33.14.7 is a removable `∞ · 0`), where
  it is the limit in `ε` from the right (DLMF: `h` is analytic in `ε ≠ 0`, and its value at
  `ε = 0` is the limit 33.20.1–33.20.2; for `r > 0` the formula vanishes at the poles, which
  accumulate at `ε = 0`). Existence of these limits is a theorem.
* `coulombAProd ε ℓ = ∏_{k=0}^{ℓ} (1 + εk²)` (33.14.11), `coulombBFactor ε ℓ` (33.14.10).
* `coulombEnergyS`, `coulombEnergyC`: complex valued, `s = (B/2)^{1/2} f`, `c = (2B)^{-1/2} h` with
  principal powers (33.14.9), so that they are imaginary when `B < 0`, as DLMF states.
* `turningPointR ε ℓ` (33.14.3) and `hydrogenRadial n ℓ r` (`φ_{n,ℓ}`, 33.14.14).
* `coulombZeta`, `coulombXi`, `coulombKNorm`: `ζ_ℓ(ν,r)`, `ξ_ℓ(ν,r)` of 33.16.9 and `K(ν,ℓ)` of
  33.16.16. The argument `e^{iπ} 2r/ν` of `ξ` is the negative real `-(2r/ν)`, on which the
  principal branch takes `ph = π`.
* `coulombAlpha`, `coulombGammaCoeff`, `coulombBetaCoeff`, `coulombDeltaCoeff`: the coefficients
  `α_k`, `γ_k`, `β_k`, `δ_k` of 33.19.2–33.19.7; `coulombCkp`: `C_{k,p}` of 33.20.6.
-/

public section

open Complex Filter
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-- The quantity `κ` of DLMF 33.14.6: `(-ε)^{-1/2}` for `ε < 0`, `r > 0`; `-(-ε)^{-1/2}` for
`ε < 0`, `r ≤ 0`; and `i ε^{-1/2}` (upper sign; DLMF: the choice is immaterial) for `ε > 0`.
The value at `ε = 0` (where DLMF leaves `κ` undefined) is `0`. -/
@[expose,
  dlmf 33.14.E6]
def coulombKappa (ε r : ℝ) : ℂ :=
  if ε < 0 then (if 0 < r then (((-ε) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    else ((-((-ε) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))
  else I * ((ε ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- The defining formula of `coulombKappa`. -/
theorem coulombKappa_def (ε r : ℝ) :
    coulombKappa ε r = if ε < 0 then (if 0 < r then (((-ε) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      else ((-((-ε) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))
    else I * ((ε ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := rfl

/-- The Kummer form `(2r)^{ℓ+1} e^{-r/κ} M(ℓ+1-κ, 2ℓ+2, 2r/κ) / (2ℓ+1)!` of DLMF 33.14.5, as a
function of `κ`. -/
@[expose]
def coulombEnergyFKummer (κ : ℂ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (2 * r : ℂ) ^ (ℓ + 1) * exp (-(r : ℂ) / κ) *
    kummerM (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ) / (2 * ℓ + 1)!

/-- The defining formula of `coulombEnergyFKummer`. -/
theorem coulombEnergyFKummer_def (κ : ℂ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyFKummer κ ℓ r = (2 * r : ℂ) ^ (ℓ + 1) * exp (-(r : ℂ) / κ) *
      kummerM (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ) / (2 * ℓ + 1)! := rfl

/-- **The regular Coulomb function** `f(ε,ℓ;r)` (DLMF 33.14.4–33.14.5), for real `ε`, `r` and
`ℓ ∈ ℕ`: for `ε ≠ 0` the (real) value of `(2r)^{ℓ+1} e^{-r/κ} M(ℓ+1-κ,2ℓ+2,2r/κ)/(2ℓ+1)!` with
`κ` from 33.14.6, and for `ε = 0` its confluent limit `(2r)^{ℓ+1} ₀F̃₁(;2ℓ+2;-2r)`
(equal to `(2r)^{1/2} J_{2ℓ+1}((8r)^{1/2})` for `r > 0`, DLMF 33.20.1). -/
@[expose,
  dlmf 33.14.E5]
def coulombEnergyF (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  if ε = 0 then ((2 * r : ℂ) ^ (ℓ + 1) *
      regularizedHGFun 0 {(2 * ℓ + 2 : ℂ)} (-(2 * r))).re
  else (coulombEnergyFKummer (coulombKappa ε r) ℓ r).re

/-- The defining formula of `coulombEnergyF`. -/
theorem coulombEnergyF_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyF ε ℓ r = if ε = 0 then ((2 * r : ℂ) ^ (ℓ + 1) *
        regularizedHGFun 0 {(2 * ℓ + 2 : ℂ)} (-(2 * r))).re
    else (coulombEnergyFKummer (coulombKappa ε r) ℓ r).re := rfl

/-- The function `S(ε,r)` of DLMF 33.14.8: `2 cos(π|ε|^{-1/2})` (`ε < 0`, `r > 0`), `0`
(`ε < 0`, `r ≤ 0`), `exp(πε^{-1/2})` (`ε > 0`, `r > 0`), `exp(-πε^{-1/2})` (`ε > 0`,
`r ≤ 0`). DLMF leaves `r = 0` and `ε = 0` undefined. -/
@[expose,
  dlmf 33.14.E8]
def coulombSFactor (ε r : ℝ) : ℝ :=
  if ε < 0 then (if 0 < r then 2 * Real.cos (π * |ε| ^ (-(1 / 2 : ℝ))) else 0)
  else if 0 < r then Real.exp (π * ε ^ (-(1 / 2 : ℝ)))
  else Real.exp (-(π * ε ^ (-(1 / 2 : ℝ))))

/-- The defining formula of `coulombSFactor`. -/
theorem coulombSFactor_def (ε r : ℝ) :
    coulombSFactor ε r =
      if ε < 0 then (if 0 < r then 2 * Real.cos (π * |ε| ^ (-(1 / 2 : ℝ))) else 0)
    else if 0 < r then Real.exp (π * ε ^ (-(1 / 2 : ℝ)))
    else Real.exp (-(π * ε ^ (-(1 / 2 : ℝ)))) := rfl

/-- The bracketed Whittaker form of DLMF 33.14.7 as a function of `κ` and of the value `S` of
`S(ε,r)`: `Γ(ℓ+1-κ)/(π κ^ℓ) (W_{κ,ℓ+1/2}(2r/κ) + (-1)^ℓ S Γ(ℓ+1+κ)/(2(2ℓ+1)!) M_{κ,ℓ+1/2}(2r/κ))`,
with `W_{κ,ℓ+1/2}(z) = e^{-z/2} z^{ℓ+1} U(ℓ+1-κ,2ℓ+2,z)` and
`M_{κ,ℓ+1/2}(z) = e^{-z/2} z^{ℓ+1} M(ℓ+1-κ,2ℓ+2,z)` (DLMF 13.14.2–13.14.3, principal branch). -/
@[expose]
def coulombEnergyHKappa (κ : ℂ) (S : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Gamma (ℓ + 1 - κ) / (π * κ ^ ℓ) *
    (exp (-(2 * r / κ) / 2) * (2 * r / κ) ^ (ℓ + 1) * kummerU (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ) +
      (-1) ^ ℓ * S * Gamma (ℓ + 1 + κ) / (2 * (2 * ℓ + 1)!) *
        (exp (-(2 * r / κ) / 2) * (2 * r / κ) ^ (ℓ + 1) *
          kummerM (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ)))

/-- The defining formula of `coulombEnergyHKappa`. -/
theorem coulombEnergyHKappa_def (κ : ℂ) (S : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyHKappa κ S ℓ r = Gamma (ℓ + 1 - κ) / (π * κ ^ ℓ) *
      (exp (-(2 * r / κ) / 2) * (2 * r / κ) ^ (ℓ + 1) *
          kummerU (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ) +
        (-1) ^ ℓ * S * Gamma (ℓ + 1 + κ) / (2 * (2 * ℓ + 1)!) *
          (exp (-(2 * r / κ) / 2) * (2 * r / κ) ^ (ℓ + 1) *
            kummerM (ℓ + 1 - κ) (2 * ℓ + 2) (2 * r / κ))) := rfl

/-- The complex right-hand side of DLMF 33.14.7 with `κ` from 33.14.6 and `S(ε,r)` from
33.14.8. -/
@[expose]
def coulombEnergyHFormula (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  coulombEnergyHKappa (coulombKappa ε r) (coulombSFactor ε r) ℓ r

/-- The defining formula of `coulombEnergyHFormula`. -/
theorem coulombEnergyHFormula_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyHFormula ε ℓ r =
      coulombEnergyHKappa (coulombKappa ε r) (coulombSFactor ε r) ℓ r := rfl

/-- **The irregular Coulomb function** `h(ε,ℓ;r)` (DLMF 33.14.7), for real `ε`, `r ≠ 0`:
the real part of `coulombEnergyHFormula ε ℓ r`, except at `ε = 0` and at the poles of `Γ(ℓ+1-κ)`
(`ε = -1/n²` with `n ≥ ℓ+1` and `r > 0`), where 33.14.7 is a removable `∞ · 0` and `h` is the limit
of the formula as `e` decreases to the point (DLMF §33.14(iii): `h` is analytic in `ε ≠ 0`, so at
a pole this is also the two-sided limit; 33.20.1–33.20.2 give the value at `ε = 0`). The limit at
`ε = 0` is taken from `e > 0`: for `r > 0` the formula takes the value `0` at the poles
`e = -1/n²` (where `Gamma` takes its junk value `0`), which accumulate at `0`. The value at `r = 0`
is junk. -/
@[expose,
  dlmf 33.14.E7]
def coulombEnergyH (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ := by
  classical
  exact if ε = 0 ∨ ∃ m : ℕ, (ℓ : ℂ) + 1 - coulombKappa ε r = -(m : ℂ) then
    limUnder (𝓝[>] ε) (fun e => (coulombEnergyHFormula e ℓ r).re)
  else (coulombEnergyHFormula ε ℓ r).re

/-- `A(ε,ℓ) = ∏_{k=0}^{ℓ} (1 + εk²)` (DLMF 33.14.11). -/
@[expose,
  dlmf 33.14.E11]
def coulombAProd (ε : ℝ) (ℓ : ℕ) : ℝ := ∏ k ∈ Finset.range (ℓ + 1), (1 + ε * (k : ℝ) ^ 2)

/-- The defining formula of `coulombAProd`. -/
theorem coulombAProd_def (ε : ℝ) (ℓ : ℕ) :
    coulombAProd ε ℓ = ∏ k ∈ Finset.range (ℓ + 1), (1 + ε * (k : ℝ) ^ 2) := rfl

/-- `B(ε,ℓ) = A(ε,ℓ) (1 - exp(-2π/ε^{1/2}))^{-1}` for `ε > 0` and `A(ε,ℓ)` for `ε ≤ 0`
(DLMF 33.14.10). -/
@[expose,
  dlmf 33.14.E10]
def coulombBFactor (ε : ℝ) (ℓ : ℕ) : ℝ :=
  if 0 < ε then coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε)))
  else coulombAProd ε ℓ

/-- The defining formula of `coulombBFactor`. -/
theorem coulombBFactor_def (ε : ℝ) (ℓ : ℕ) :
    coulombBFactor ε ℓ = if 0 < ε then coulombAProd ε ℓ / (1 - Real.exp (-(2 * π / Real.sqrt ε)))
    else coulombAProd ε ℓ := rfl

/-- **The energy-normalized regular Coulomb function** `s(ε,ℓ;r) = (B(ε,ℓ)/2)^{1/2} f(ε,ℓ;r)`
(DLMF 33.14.9), complex valued with the principal square root: it is imaginary when
`B(ε,ℓ) < 0` (DLMF §33.14(iv)). -/
@[expose,
  dlmf 33.14.E9]
def coulombEnergyS (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((coulombBFactor ε ℓ / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * coulombEnergyF ε ℓ r

/-- The defining formula of `coulombEnergyS`. -/
theorem coulombEnergyS_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyS ε ℓ r =
      ((coulombBFactor ε ℓ / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * coulombEnergyF ε ℓ r := rfl

/-- **The energy-normalized irregular Coulomb function** `c(ε,ℓ;r) = (2B(ε,ℓ))^{-1/2} h(ε,ℓ;r)`
(DLMF 33.14.9), complex valued with the principal power; junk (`0`) when `B(ε,ℓ) = 0`. -/
@[expose,
  dlmf 33.14.E9]
def coulombEnergyC (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  ((2 * coulombBFactor ε ℓ : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * coulombEnergyH ε ℓ r

/-- The defining formula of `coulombEnergyC`. -/
theorem coulombEnergyC_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyC ε ℓ r =
      ((2 * coulombBFactor ε ℓ : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * coulombEnergyH ε ℓ r := rfl

/-- The outer turning point `r_tp(ε,ℓ) = ((1 + εℓ(ℓ+1))^{1/2} - 1)/ε` of 33.14.1, for `ε > 0`
(DLMF 33.14.3). -/
@[expose,
  dlmf 33.14.E3]
def turningPointR (ε : ℝ) (ℓ : ℕ) : ℝ := (Real.sqrt (1 + ε * (ℓ * (ℓ + 1))) - 1) / ε

/-- The defining formula of `turningPointR`. -/
theorem turningPointR_def (ε : ℝ) (ℓ : ℕ) :
    turningPointR ε ℓ = (Real.sqrt (1 + ε * (ℓ * (ℓ + 1))) - 1) / ε := rfl

/-- The hydrogenic radial function
`φ_{n,ℓ}(r) = (-1)^{ℓ+1+n} (2/n³)^{1/2} s(-1/n², ℓ; r)` (DLMF 33.14.14), written with the real
square root `(B/2)^{1/2}` of `s`; for `n ≥ ℓ+1`, the range in DLMF, `B(-1/n²,ℓ) > 0` and this is
exactly DLMF's `φ_{n,ℓ}` (`DLMF.Coulomb.hydrogenRadial_eq_coulombEnergyS`). -/
@[expose,
  dlmf 33.14.E14]
def hydrogenRadial (n ℓ : ℕ) (r : ℝ) : ℝ :=
  (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
    Real.sqrt (coulombBFactor (-1 / (n : ℝ) ^ 2) ℓ / 2) * coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r

/-- The defining formula of `hydrogenRadial`. -/
theorem hydrogenRadial_def (n ℓ : ℕ) (r : ℝ) :
    hydrogenRadial n ℓ r = (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
      Real.sqrt (coulombBFactor (-1 / (n : ℝ) ^ 2) ℓ / 2) *
        coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r := rfl

/-- `ζ_ℓ(ν,r) = W_{ν,ℓ+1/2}(2r/ν)` (DLMF 33.16.9), written as
`e^{-z/2} z^{ℓ+1} U(ℓ+1-ν, 2ℓ+2, z)` with `z = 2r/ν` (principal branch). -/
@[expose,
  dlmf 33.16.E9]
def coulombZeta (ℓ : ℕ) (ν r : ℝ) : ℂ :=
  exp (-(2 * r / ν : ℂ) / 2) * (2 * r / ν : ℂ) ^ (ℓ + 1) *
    kummerU (ℓ + 1 - ν) (2 * ℓ + 2) (2 * r / ν)

/-- The defining formula of `coulombZeta`. -/
theorem coulombZeta_def (ℓ : ℕ) (ν r : ℝ) :
    coulombZeta ℓ ν r = exp (-(2 * r / ν : ℂ) / 2) * (2 * r / ν : ℂ) ^ (ℓ + 1) *
      kummerU (ℓ + 1 - ν) (2 * ℓ + 2) (2 * r / ν) := rfl

/-- `ξ_ℓ(ν,r) = Re(e^{iπν} W_{-ν,ℓ+1/2}(e^{iπ} 2r/ν))` (DLMF 33.16.9). The argument
`e^{iπ} 2r/ν` is the complex number `-(2r/ν)`; for `2r/ν > 0` it lies on the negative real axis,
where the principal branch takes `ph = π` (the value from the upper half-plane), as DLMF's
`e^{iπ}` prescribes. -/
@[expose,
  dlmf 33.16.E9]
def coulombXi (ℓ : ℕ) (ν r : ℝ) : ℝ :=
  (exp (I * π * ν) *
    (exp (-(-(2 * r / ν : ℂ)) / 2) * (-(2 * r / ν : ℂ)) ^ (ℓ + 1) *
      kummerU (ℓ + 1 + ν) (2 * ℓ + 2) (-(2 * r / ν : ℂ)))).re

/-- The defining formula of `coulombXi`. -/
theorem coulombXi_def (ℓ : ℕ) (ν r : ℝ) :
    coulombXi ℓ ν r = (exp (I * π * ν) *
      (exp (-(-(2 * r / ν : ℂ)) / 2) * (-(2 * r / ν : ℂ)) ^ (ℓ + 1) *
        kummerU (ℓ + 1 + ν) (2 * ℓ + 2) (-(2 * r / ν : ℂ)))).re := rfl

/-- `K(ν,ℓ) = (ν² Γ(ν+ℓ+1) Γ(ν-ℓ))^{-1/2}` (DLMF 33.16.16), with the real power; it is the
intended value when `Γ(ν-ℓ) > 0`, that is when `A(-1/ν², ℓ) > 0`. -/
@[expose,
  dlmf 33.16.E16]
def coulombKNorm (ν : ℝ) (ℓ : ℕ) : ℝ :=
  (ν ^ 2 * Real.Gamma (ν + ℓ + 1) * Real.Gamma (ν - ℓ)) ^ (-(1 / 2 : ℝ))

/-- The defining formula of `coulombKNorm`. -/
theorem coulombKNorm_def (ν : ℝ) (ℓ : ℕ) :
    coulombKNorm ν ℓ = (ν ^ 2 * Real.Gamma (ν + ℓ + 1) * Real.Gamma (ν - ℓ)) ^ (-(1 / 2 : ℝ)) := rfl

/-- The coefficients `α_k` of the power series 33.19.1 of `f(ε,ℓ;r)` (DLMF 33.19.2):
`α₀ = 2^{ℓ+1}/(2ℓ+1)!`, `α₁ = -α₀/(ℓ+1)` and
`k(k+2ℓ+1) α_k + 2α_{k-1} + εα_{k-2} = 0` for `k ≥ 2`. -/
@[expose,
  dlmf 33.19.E2]
def coulombAlpha (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 2 ^ (ℓ + 1) / (2 * ℓ + 1)!
  | 1 => -(2 ^ (ℓ + 1) / (2 * ℓ + 1)!) / (ℓ + 1)
  | k + 2 => -(2 * coulombAlpha ε ℓ (k + 1) + ε * coulombAlpha ε ℓ k) /
      (((k : ℝ) + 2) * ((k : ℝ) + 2 + 2 * ℓ + 1))

/-- The coefficients `γ_k` of DLMF 33.19.3–33.19.4: `γ₀ = γ₁ = 1` and
`γ_k - γ_{k-1} + (1/4)(k-1)(k-2ℓ-2) ε γ_{k-2} = 0` for `k ≥ 2`. -/
@[expose,
  dlmf 33.19.E4]
def coulombGammaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => coulombGammaCoeff ε ℓ (k + 1) -
      ((k : ℝ) + 1) * ((k : ℝ) + 2 - 2 * ℓ - 2) * ε * coulombGammaCoeff ε ℓ k / 4

/-- The coefficients `β_k` of DLMF 33.19.7: `β₀ = β₁ = 0` and
`β_k - β_{k-1} + (1/4)(k-1)(k-2ℓ-2) ε β_{k-2} + (1/2)(k-1) ε γ_{k-2} = 0` for `k ≥ 2`. -/
@[expose,
  dlmf 33.19.E7]
def coulombBetaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => coulombBetaCoeff ε ℓ (k + 1) -
      ((k : ℝ) + 1) * ((k : ℝ) + 2 - 2 * ℓ - 2) * ε * coulombBetaCoeff ε ℓ k / 4 -
      ((k : ℝ) + 1) * ε * coulombGammaCoeff ε ℓ k / 2

/-- The coefficients `δ_k` of DLMF 33.19.5–33.19.6:
`δ₀ = (β_{2ℓ+1} - 2(ψ(2ℓ+2) + ψ(1)) A(ε,ℓ)) α₀`, `δ₁ = (β_{2ℓ+2} - 2(ψ(2ℓ+3) + ψ(2)) A(ε,ℓ)) α₁`
and `k(k+2ℓ+1) δ_k + 2δ_{k-1} + εδ_{k-2} + 2(2k+2ℓ+1) A(ε,ℓ) α_k = 0` for `k ≥ 2`. -/
@[expose,
  dlmf 33.19.E5]
def coulombDeltaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => (coulombBetaCoeff ε ℓ (2 * ℓ + 1) -
      2 * (digamma (2 * ℓ + 2) + digamma 1).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 0
  | 1 => (coulombBetaCoeff ε ℓ (2 * ℓ + 2) -
      2 * (digamma (2 * ℓ + 3) + digamma 2).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 1
  | k + 2 => -(2 * coulombDeltaCoeff ε ℓ (k + 1) + ε * coulombDeltaCoeff ε ℓ k +
      2 * (2 * ((k : ℝ) + 2) + 2 * ℓ + 1) * coulombAProd ε ℓ * coulombAlpha ε ℓ (k + 2)) /
      (((k : ℝ) + 2) * ((k : ℝ) + 2 + 2 * ℓ + 1))

/-- The coefficients `C_{k,p}` of DLMF 33.20.6: `C_{0,0} = 1`, `C_{k,p} = 0` unless
`2k ≤ p ≤ 3k`, and `C_{k,p} = (-(2ℓ+p) C_{k-1,p-2} + C_{k-1,p-3})/(4p)` for `k > 0`,
`2k ≤ p ≤ 3k` (terms with negative second index are `0`). -/
@[expose,
  dlmf 33.20.E6]
def coulombCkp (ℓ : ℕ) : ℕ → ℕ → ℝ
  | 0, p => if p = 0 then 1 else 0
  | k + 1, p => if 2 * (k + 1) ≤ p ∧ p ≤ 3 * (k + 1) then
      (-(2 * (ℓ : ℝ) + p) * (if 2 ≤ p then coulombCkp ℓ k (p - 2) else 0) +
        (if 3 ≤ p then coulombCkp ℓ k (p - 3) else 0)) / (4 * p)
    else 0

/-! ### Defining and equation lemmas -/

/-- Away from `ε = 0` and from the poles of `Γ(ℓ+1-κ)`, `h(ε,ℓ;r)` is the real part of the
right-hand side of DLMF 33.14.7. -/
theorem coulombEnergyH_of_not_exceptional {ε : ℝ} {ℓ : ℕ} {r : ℝ}
    (h : ¬(ε = 0 ∨ ∃ m : ℕ, (ℓ : ℂ) + 1 - coulombKappa ε r = -(m : ℂ))) :
    coulombEnergyH ε ℓ r = (coulombEnergyHFormula ε ℓ r).re := by
  unfold coulombEnergyH
  simp only [h, ↓reduceIte]

/-- At `ε = 0` and at the poles of `Γ(ℓ+1-κ)`, `h(ε,ℓ;r)` is the limit of the real part of
the right-hand side of DLMF 33.14.7 as `e` decreases to `ε`. -/
theorem coulombEnergyH_of_exceptional {ε : ℝ} {ℓ : ℕ} {r : ℝ}
    (h : ε = 0 ∨ ∃ m : ℕ, (ℓ : ℂ) + 1 - coulombKappa ε r = -(m : ℂ)) :
    coulombEnergyH ε ℓ r = limUnder (𝓝[>] ε) (fun e => (coulombEnergyHFormula e ℓ r).re) := by
  unfold coulombEnergyH
  simp only [h, ↓reduceIte]

/-- `α₀ = 2^{ℓ+1}/(2ℓ+1)!` (DLMF 33.19.2). -/
theorem coulombAlpha_zero (ε : ℝ) (ℓ : ℕ) :
    coulombAlpha ε ℓ 0 = 2 ^ (ℓ + 1) / (2 * ℓ + 1)! := rfl

/-- `α₁ = -α₀/(ℓ+1)` (DLMF 33.19.2). -/
theorem coulombAlpha_one (ε : ℝ) (ℓ : ℕ) :
    coulombAlpha ε ℓ 1 = -(2 ^ (ℓ + 1) / (2 * ℓ + 1)!) / (ℓ + 1) := rfl

/-- The recurrence DLMF 33.19.2, `k(k+2ℓ+1) α_k + 2α_{k-1} + εα_{k-2} = 0`, solved for `α_k`. -/
theorem coulombAlpha_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombAlpha ε ℓ (k + 2) = -(2 * coulombAlpha ε ℓ (k + 1) + ε * coulombAlpha ε ℓ k) /
      (((k : ℝ) + 2) * ((k : ℝ) + 2 + 2 * ℓ + 1)) := rfl

/-- `γ₀ = 1` (DLMF 33.19.4). -/
theorem coulombGammaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombGammaCoeff ε ℓ 0 = 1 := rfl

/-- `γ₁ = 1` (DLMF 33.19.4). -/
theorem coulombGammaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombGammaCoeff ε ℓ 1 = 1 := rfl

/-- The recurrence DLMF 33.19.4, solved for `γ_k`. -/
theorem coulombGammaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombGammaCoeff ε ℓ (k + 2) = coulombGammaCoeff ε ℓ (k + 1) -
      ((k : ℝ) + 1) * ((k : ℝ) + 2 - 2 * ℓ - 2) * ε * coulombGammaCoeff ε ℓ k / 4 := rfl

/-- `β₀ = 0` (DLMF 33.19.7). -/
theorem coulombBetaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombBetaCoeff ε ℓ 0 = 0 := rfl

/-- `β₁ = 0` (DLMF 33.19.7). -/
theorem coulombBetaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombBetaCoeff ε ℓ 1 = 0 := rfl

/-- The recurrence DLMF 33.19.7, solved for `β_k`. -/
theorem coulombBetaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombBetaCoeff ε ℓ (k + 2) = coulombBetaCoeff ε ℓ (k + 1) -
      ((k : ℝ) + 1) * ((k : ℝ) + 2 - 2 * ℓ - 2) * ε * coulombBetaCoeff ε ℓ k / 4 -
      ((k : ℝ) + 1) * ε * coulombGammaCoeff ε ℓ k / 2 := rfl

/-- `δ₀ = (β_{2ℓ+1} - 2(ψ(2ℓ+2) + ψ(1)) A(ε,ℓ)) α₀` (DLMF 33.19.6). -/
theorem coulombDeltaCoeff_zero (ε : ℝ) (ℓ : ℕ) :
    coulombDeltaCoeff ε ℓ 0 = (coulombBetaCoeff ε ℓ (2 * ℓ + 1) -
      2 * (digamma (2 * ℓ + 2) + digamma 1).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 0 := rfl

/-- `δ₁ = (β_{2ℓ+2} - 2(ψ(2ℓ+3) + ψ(2)) A(ε,ℓ)) α₁` (DLMF 33.19.6). -/
theorem coulombDeltaCoeff_one (ε : ℝ) (ℓ : ℕ) :
    coulombDeltaCoeff ε ℓ 1 = (coulombBetaCoeff ε ℓ (2 * ℓ + 2) -
      2 * (digamma (2 * ℓ + 3) + digamma 2).re * coulombAProd ε ℓ) * coulombAlpha ε ℓ 1 := rfl

/-- The recurrence DLMF 33.19.5, solved for `δ_k`. -/
theorem coulombDeltaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombDeltaCoeff ε ℓ (k + 2) =
      -(2 * coulombDeltaCoeff ε ℓ (k + 1) + ε * coulombDeltaCoeff ε ℓ k +
        2 * (2 * ((k : ℝ) + 2) + 2 * ℓ + 1) * coulombAProd ε ℓ * coulombAlpha ε ℓ (k + 2)) /
      (((k : ℝ) + 2) * ((k : ℝ) + 2 + 2 * ℓ + 1)) := rfl

/-- `C_{0,p} = 1` for `p = 0` and `0` otherwise (DLMF 33.20.6). -/
theorem coulombCkp_zero (ℓ p : ℕ) : coulombCkp ℓ 0 p = if p = 0 then 1 else 0 := rfl

/-- The recurrence DLMF 33.20.6 for `C_{k+1,p}`, with the terms of negative second index and
those outside `2(k+1) ≤ p ≤ 3(k+1)` equal to `0`. -/
theorem coulombCkp_succ (ℓ k p : ℕ) :
    coulombCkp ℓ (k + 1) p = if 2 * (k + 1) ≤ p ∧ p ≤ 3 * (k + 1) then
      (-(2 * (ℓ : ℝ) + p) * (if 2 ≤ p then coulombCkp ℓ k (p - 2) else 0) +
        (if 3 ≤ p then coulombCkp ℓ k (p - 3) else 0)) / (4 * p)
    else 0 := rfl

end DLMF.Coulomb
