/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exponential, trigonometric and hyperbolic integral functions

Definitions of the functions of DLMF §6.2. The generalized exponential integral `E_p`, and
hence `E₁ = expIntegralE 1`, is defined in the confluent hypergeometric area.

## Main definitions

* `expIntegralEin`: the entire complementary exponential integral `Ein(z)` (DLMF 6.2.3).
* `Real.expIntegralEi`: the real exponential integral `Ei(x)` (DLMF 6.2.5), totalized at `0`.
* `Real.logIntegralLi`: the real logarithmic integral `li(x)` (DLMF 6.2.8).
* `sinIntegral`, `sinIntegralTail`: the sine integrals `Si(z)` and `si(z)` (DLMF 6.2.9, 6.2.10).
* `cosIntegralCin`, `cosIntegral`: the entire `Cin(z)` and the principal `Ci(z)` (DLMF 6.2.12,
  6.2.13).
* `sinhIntegral`, `coshIntegral`: the entire `Shi(z)` and the principal `Chi(z)` (DLMF 6.2.15,
  6.2.16).
* `sinIntegralAuxiliaryF`, `sinIntegralAuxiliaryG`: the auxiliary functions `f(z)`, `g(z)` (DLMF
  6.2.17, 6.2.18).
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval

namespace DLMF.Confluent

/-- The complementary exponential integral
`Ein(z) = ∫₀^z (1 - e^{-t})/t dt = ∑_{k ≥ 0} (-1)^k z^{k+1}/((k+1)! (k+1))` (DLMF 6.2.3, 6.6.4),
an entire function, defined by its everywhere convergent Maclaurin series. -/
@[expose,
  dlmf 6.2.E3]
def expIntegralEin (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(k+1) / ((k+1).factorial * (k+1 : ℂ))

/-- Unfolds `expIntegralEin` to its defining expression. -/
theorem expIntegralEin_def (z : ℂ) :
    expIntegralEin z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(k+1) / ((k+1).factorial * (k+1 : ℂ)) := rfl

/-- The sine integral `Si(z) = ∫₀^z sin t / t dt = ∑_{k ≥ 0} (-1)^k z^{2k+1}/((2k+1)! (2k+1))`
(DLMF 6.2.9, 6.6.5), an odd entire function, defined by its everywhere convergent Maclaurin
series. -/
@[expose,
  dlmf 6.2.E9]
def sinIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ))

/-- Unfolds `sinIntegral` to its defining expression. -/
theorem sinIntegral_def (z : ℂ) :
    sinIntegral z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ)) := rfl

/-- The complementary cosine integral
`Cin(z) = ∫₀^z (1 - cos t)/t dt = ∑_{k ≥ 0} (-1)^k z^{2k+2}/((2k+2)! (2k+2))` (DLMF 6.2.12),
an even entire function, defined by its everywhere convergent Maclaurin series. -/
@[expose,
  dlmf 6.2.E12]
def cosIntegralCin (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ))

/-- Unfolds `cosIntegralCin` to its defining expression. -/
theorem cosIntegralCin_def (z : ℂ) :
    cosIntegralCin z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ)) := rfl

/-- The cosine integral `Ci(z) = -Cin(z) + ln z + γ` (DLMF 6.2.13) with the principal logarithm:
analytic on the slit plane `ℂ \ (-∞, 0]`. On the negative real axis `log z = ln|z| + πi` is the
boundary value from the upper half-plane, and at `z = 0` the totalized `log 0 = 0` gives
`cosIntegral 0 = γ`. -/
@[expose,
  dlmf 6.2.E13]
def cosIntegral (z : ℂ) : ℂ :=
  -cosIntegralCin z + log z + Real.eulerMascheroniConstant

/-- Unfolds `cosIntegral` to its defining expression. -/
theorem cosIntegral_def (z : ℂ) :
    cosIntegral z =
      -cosIntegralCin z + log z + Real.eulerMascheroniConstant := rfl

/-- The sine integral `si(z) = Si(z) - π/2 = -∫_z^∞ sin t / t dt` (DLMF 6.2.10), an entire
function. -/
@[expose,
  dlmf 6.2.E10]
def sinIntegralTail (z : ℂ) : ℂ :=
  sinIntegral z - π/2

/-- Unfolds `sinIntegralTail` to its defining expression. -/
theorem sinIntegralTail_def (z : ℂ) :
    sinIntegralTail z =
      sinIntegral z - π/2 := rfl

/-- The hyperbolic sine integral `Shi(z) = ∫₀^z sinh t / t dt = ∑_{k ≥ 0} z^{2k+1}/((2k+1)! (2k+1))`
(DLMF 6.2.15), an odd entire function, defined by its Maclaurin series. -/
@[expose,
  dlmf 6.2.E15]
def sinhIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ))

/-- Unfolds `sinhIntegral` to its defining expression. -/
theorem sinhIntegral_def (z : ℂ) :
    sinhIntegral z =
      ∑' k : ℕ, z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ)) := rfl

/-- The hyperbolic cosine integral
`Chi(z) = γ + ln z + ∑_{k ≥ 0} z^{2k+2}/((2k+2)! (2k+2))` (DLMF 6.2.16), with the
principal logarithm: analytic on the slit plane `ℂ \ (-∞, 0]`, with the upper boundary value
`log z = ln|z| + πi` on the negative real axis, and `coshIntegral 0 = γ` from the totalized
`log 0 = 0`. -/
@[expose,
  dlmf 6.2.E16]
def coshIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + log z + ∑' k : ℕ, z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ))

/-- Unfolds `coshIntegral` to its defining expression. -/
theorem coshIntegral_def (z : ℂ) :
    coshIntegral z =
      Real.eulerMascheroniConstant + log z +
        ∑' k : ℕ, z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ)) := rfl

/-- The real exponential integral `Ei(x) = γ + ln|x| - Ein(-x)` (DLMF 6.2.5), for real
`x ≠ 0`; for `x > 0` it is the principal value `⨍_{-∞}^x e^t/t dt`, and for `x < 0` it equals
`-E₁(-x)`. At `x = 0`, where `Ei` has a logarithmic singularity, the totalized `Real.log 0 = 0`
gives `Real.expIntegralEi 0 = γ`. -/
@[expose,
  dlmf 6.2.E5]
def Real.expIntegralEi (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log |x| - (DLMF.Confluent.expIntegralEin (-x)).re

/-- Unfolds `expIntegralEi` to its defining expression. -/
theorem Real.expIntegralEi_def (x : ℝ) :
    Real.expIntegralEi x =
      Real.eulerMascheroniConstant + Real.log |x| - (DLMF.Confluent.expIntegralEin (-x)).re := rfl

/-- The real logarithmic integral `li(x) = Ei(ln x)` (DLMF 6.2.8), the principal value
`⨍₀^x dt / ln t` for `x > 0`, `x ≠ 1`, with a logarithmic singularity at `x = 1`. The totalized
values are `li(1) = li(0) = Ei(0) = γ`, and for `x < 0`, since `Real.log x = ln|x|`,
`li(x) = li(-x)`. -/
@[expose,
  dlmf 6.2.E8]
def Real.logIntegralLi (x : ℝ) : ℝ :=
  Real.expIntegralEi (Real.log x)

/-- Unfolds `logIntegralLi` to its defining expression. -/
theorem Real.logIntegralLi_def (x : ℝ) :
    Real.logIntegralLi x =
      Real.expIntegralEi (Real.log x) := rfl

/-- The auxiliary function `f(z) = Ci(z) sin z - si(z) cos z` (DLMF 6.2.17), with the principal
`Ci`: analytic on the slit plane `ℂ \ (-∞, 0]`, with the upper boundary value on the negative
real axis. -/
@[expose,
  dlmf 6.2.E17]
def sinIntegralAuxiliaryF (z : ℂ) : ℂ :=
  cosIntegral z * sin z - sinIntegralTail z * cos z

/-- Unfolds `sinIntegralAuxiliaryF` to its defining expression. -/
theorem sinIntegralAuxiliaryF_def (z : ℂ) :
    sinIntegralAuxiliaryF z =
      cosIntegral z * sin z - sinIntegralTail z * cos z := rfl

/-- The auxiliary function `g(z) = -Ci(z) cos z - si(z) sin z` (DLMF 6.2.18), with the principal
`Ci`: analytic on the slit plane `ℂ \ (-∞, 0]`, with the upper boundary value on the negative
real axis. -/
@[expose,
  dlmf 6.2.E18]
def sinIntegralAuxiliaryG (z : ℂ) : ℂ :=
  -cosIntegral z * cos z - sinIntegralTail z * sin z

/-- Unfolds `sinIntegralAuxiliaryG` to its defining expression. -/
theorem sinIntegralAuxiliaryG_def (z : ℂ) :
    sinIntegralAuxiliaryG z =
      -cosIntegral z * cos z - sinIntegralTail z * sin z := rfl

end DLMF.Confluent
