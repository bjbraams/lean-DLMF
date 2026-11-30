/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions

/-!
# Quadratic cylinder equations, amplitudes and phases

This file defines the cylinder differential equations of DLMF §12.2 and §12.15 as predicates,
together with the second solution `UBar` and the modulus and phase functions of DLMF 12.2.22–
12.2.23 on the real axis.

## Main definitions

* `IsQuadraticCylinderSolution`: the equation `f″(z) + (az² + bz + c)f(z) = 0` (DLMF 12.2.1).
* `IsOscillatoryCylinderSolution`: the equation `f″(z) + (z²/4 - a)f(z) = 0` (DLMF 12.2.3).
* `parabolicCylinderUBar`, `parabolicCylinderUBarDeriv`: the solution `Ū(a,z)` of DLMF 12.2.21 and
  its derivative.
* `parabolicCylinderF`, `parabolicCylinderTheta`: the modulus and phase of `U(a,x) + iŪ(a,x)` (DLMF
  12.2.22).
* `parabolicCylinderG`, `parabolicCylinderPsi`: the modulus and phase of `U′(a,x) + iŪ′(a,x)` (DLMF
  12.2.23).
* `IsGeneralizedCylinderSolution`: the generalized cylinder equation (DLMF 12.15.1).

## Implementation notes

The equations are written with totalized iterated derivatives. `parabolicCylinderUBar` is meaningful
only away from positive half-integral parameters; the bar does not denote complex conjugation. The
phases are principal representatives; a continuous lift differs by integral multiples of `2π`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric

namespace DLMF.Confluent

/-- The scalar quadratic-potential equation `f″(z) + (az²+bz+c)f(z) = 0`, written using totalized
iterated derivatives. -/
@[expose,
  dlmf 12.2.E1]
def IsQuadraticCylinderSolution (a b c : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z, iteratedDeriv 2 f z+(a*z^2+b*z+c)*f z=0

/-- Unfolds `IsQuadraticCylinderSolution` to its defining condition. -/
theorem isQuadraticCylinderSolution_iff (a b c : ℂ) (f : ℂ → ℂ) :
    IsQuadraticCylinderSolution a b c f ↔
      ∀ z, iteratedDeriv 2 f z+(a*z^2+b*z+c)*f z=0 := Iff.rfl

/-- The oscillatory Weber equation `f″(z) + (z²/4-a)f(z) = 0`, written using totalized iterated
derivatives. -/
@[expose,
  dlmf 12.2.E3]
def IsOscillatoryCylinderSolution (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z, iteratedDeriv 2 f z+(z^2/4-a)*f z=0

/-- Unfolds `IsOscillatoryCylinderSolution` to its defining condition. -/
theorem isOscillatoryCylinderSolution_iff (a : ℂ) (f : ℂ → ℂ) :
    IsOscillatoryCylinderSolution a f ↔
      ∀ z, iteratedDeriv 2 f z+(z^2/4-a)*f z=0 := Iff.rfl

/-- The barred U solution; meaningful only away from positive half-integral parameters, not complex
conjugation. -/
@[expose,
  dlmf 12.2.E21]
def parabolicCylinderUBar (a z : ℂ) : ℂ :=
  Gamma (1/2-a)*parabolicCylinderV a z

/-- Unfolds `parabolicCylinderUBar` to its defining expression. -/
theorem parabolicCylinderUBar_def (a z : ℂ) :
    parabolicCylinderUBar a z =
      Gamma (1/2-a)*parabolicCylinderV a z := rfl

/-- The derivative of the Gamma-normalized second cylinder solution: `Γ(1/2-a) V′(a,z)`. -/
@[expose]
def parabolicCylinderUBarDeriv (a z : ℂ) : ℂ :=
  Gamma (1/2-a)*parabolicCylinderVDeriv a z

/-- Unfolds `parabolicCylinderUBarDeriv` to its defining expression. -/
theorem parabolicCylinderUBarDeriv_def (a z : ℂ) :
    parabolicCylinderUBarDeriv a z =
      Gamma (1/2-a)*parabolicCylinderVDeriv a z := rfl

/-- The modulus of the complex pair `U(a,x) + i UBar(a,x)` on the real axis. -/
@[expose,
  dlmf 12.2.E22]
def parabolicCylinderF (a x : ℝ) : ℝ :=
  ‖parabolicCylinderU a x+I*parabolicCylinderUBar a x‖

/-- Unfolds `parabolicCylinderF` to its defining expression. -/
theorem parabolicCylinderF_def (a x : ℝ) :
    parabolicCylinderF a x =
      ‖parabolicCylinderU a x+I*parabolicCylinderUBar a x‖ := rfl

/-- Principal phase representative; a continuous lift differs by integral multiples of two pi. -/
@[expose,
  dlmf 12.2.E22]
def parabolicCylinderTheta (a x : ℝ) : ℝ :=
  arg ((parabolicCylinderU a x+I*parabolicCylinderUBar a x))

/-- Unfolds `parabolicCylinderTheta` to its defining expression. -/
theorem parabolicCylinderTheta_def (a x : ℝ) :
    parabolicCylinderTheta a x =
      arg ((parabolicCylinderU a x+I*parabolicCylinderUBar a x)) := rfl

/-- The modulus of the derivative pair `U′(a,x) + i UBar′(a,x)` on the real axis. -/
@[expose,
  dlmf 12.2.E23]
def parabolicCylinderG (a x : ℝ) : ℝ :=
  ‖parabolicCylinderUDeriv a x+I*parabolicCylinderUBarDeriv a x‖

/-- Unfolds `parabolicCylinderG` to its defining expression. -/
theorem parabolicCylinderG_def (a x : ℝ) :
    parabolicCylinderG a x =
      ‖parabolicCylinderUDeriv a x+I*parabolicCylinderUBarDeriv a x‖ := rfl

/-- Principal phase representative; a continuous lift differs by integral multiples of two pi. -/
@[expose,
  dlmf 12.2.E23]
def parabolicCylinderPsi (a x : ℝ) : ℝ :=
  arg (-(parabolicCylinderUDeriv a x+I*parabolicCylinderUBarDeriv a x))

/-- Unfolds `parabolicCylinderPsi` to its defining expression. -/
theorem parabolicCylinderPsi_def (a x : ℝ) :
    parabolicCylinderPsi a x =
      arg (-(parabolicCylinderUDeriv a x+I*parabolicCylinderUBarDeriv a x)) := rfl

/-- The generalized cylinder equation with nonzero exponent parameter `lam`, evaluated at the
specified argument. -/
@[expose,
  dlmf 12.15.E1]
def IsGeneralizedCylinderSolution (ν lam : ℂ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  lam ≠ 0 ∧ iteratedDeriv 2 f z+(ν+1/lam-z^lam/lam^2)*f z=0

/-- Unfolds `IsGeneralizedCylinderSolution` to its defining condition. -/
theorem isGeneralizedCylinderSolution_iff (ν lam : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    IsGeneralizedCylinderSolution ν lam f z ↔
      lam ≠ 0 ∧ iteratedDeriv 2 f z+(ν+1/lam-z^lam/lam^2)*f z=0 := Iff.rfl

end DLMF.Confluent
