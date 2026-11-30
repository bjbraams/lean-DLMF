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

/-- The entire complementary exponential integral. -/
@[expose,
  dlmf 6.2.E3]
def expIntegralEin (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(k+1) / ((k+1).factorial * (k+1 : ℂ))

/-- Unfolds `expIntegralEin` to its defining expression. -/
theorem expIntegralEin_def (z : ℂ) :
    expIntegralEin z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(k+1) / ((k+1).factorial * (k+1 : ℂ)) := rfl

/-- The entire sine integral. -/
@[expose,
  dlmf 6.2.E9]
def sinIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ))

/-- Unfolds `sinIntegral` to its defining expression. -/
theorem sinIntegral_def (z : ℂ) :
    sinIntegral z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ)) := rfl

/-- The entire complementary cosine integral. -/
@[expose,
  dlmf 6.2.E12]
def cosIntegralCin (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ))

/-- Unfolds `cosIntegralCin` to its defining expression. -/
theorem cosIntegralCin_def (z : ℂ) :
    cosIntegralCin z =
      ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ)) := rfl

/-- Principal cosine integral. -/
@[expose,
  dlmf 6.2.E13]
def cosIntegral (z : ℂ) : ℂ :=
  -cosIntegralCin z + log z + Real.eulerMascheroniConstant

/-- Unfolds `cosIntegral` to its defining expression. -/
theorem cosIntegral_def (z : ℂ) :
    cosIntegral z =
      -cosIntegralCin z + log z + Real.eulerMascheroniConstant := rfl

/-- The shifted sine integral si. -/
@[expose,
  dlmf 6.2.E10]
def sinIntegralTail (z : ℂ) : ℂ :=
  sinIntegral z - π/2

/-- Unfolds `sinIntegralTail` to its defining expression. -/
theorem sinIntegralTail_def (z : ℂ) :
    sinIntegralTail z =
      sinIntegral z - π/2 := rfl

/-- The entire hyperbolic sine integral. -/
@[expose,
  dlmf 6.2.E15]
def sinhIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ))

/-- Unfolds `sinhIntegral` to its defining expression. -/
theorem sinhIntegral_def (z : ℂ) :
    sinhIntegral z =
      ∑' k : ℕ, z^(2*k+1) / ((2*k+1).factorial * (2*k+1 : ℂ)) := rfl

/-- Principal hyperbolic cosine integral. -/
@[expose,
  dlmf 6.2.E16]
def coshIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + log z + ∑' k : ℕ, z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ))

/-- Unfolds `coshIntegral` to its defining expression. -/
theorem coshIntegral_def (z : ℂ) :
    coshIntegral z =
      Real.eulerMascheroniConstant + log z +
        ∑' k : ℕ, z^(2*k+2) / ((2*k+2).factorial * (2*k+2 : ℂ)) := rfl

/-- Real Ei, with a totalized value at zero outside its mathematical domain. -/
@[expose,
  dlmf 6.2.E5]
def Real.expIntegralEi (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log |x| - (DLMF.Confluent.expIntegralEin (-x)).re

/-- Unfolds `expIntegralEi` to its defining expression. -/
theorem Real.expIntegralEi_def (x : ℝ) :
    Real.expIntegralEi x =
      Real.eulerMascheroniConstant + Real.log |x| - (DLMF.Confluent.expIntegralEin (-x)).re := rfl

/-- Real logarithmic integral, singular at x=1. -/
@[expose,
  dlmf 6.2.E8]
def Real.logIntegralLi (x : ℝ) : ℝ :=
  Real.expIntegralEi (Real.log x)

/-- Unfolds `logIntegralLi` to its defining expression. -/
theorem Real.logIntegralLi_def (x : ℝ) :
    Real.logIntegralLi x =
      Real.expIntegralEi (Real.log x) := rfl

/-- Auxiliary sine/cosine integral f. -/
@[expose,
  dlmf 6.2.E17]
def sinIntegralAuxiliaryF (z : ℂ) : ℂ :=
  cosIntegral z * sin z - sinIntegralTail z * cos z

/-- Unfolds `sinIntegralAuxiliaryF` to its defining expression. -/
theorem sinIntegralAuxiliaryF_def (z : ℂ) :
    sinIntegralAuxiliaryF z =
      cosIntegral z * sin z - sinIntegralTail z * cos z := rfl

/-- Auxiliary sine/cosine integral g. -/
@[expose,
  dlmf 6.2.E18]
def sinIntegralAuxiliaryG (z : ℂ) : ℂ :=
  -cosIntegral z * cos z - sinIntegralTail z * sin z

/-- Unfolds `sinIntegralAuxiliaryG` to its defining expression. -/
theorem sinIntegralAuxiliaryG_def (z : ℂ) :
    sinIntegralAuxiliaryG z =
      -cosIntegral z * cos z - sinIntegralTail z * sin z := rfl

end DLMF.Confluent
