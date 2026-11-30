/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler domains, kernels and integral branches of Appell functions

The Euler integrals of DLMF §16.15 define branches of the Appell functions beyond the domains
of their double series. All powers in the kernels are principal on the stated domains.

## Main definitions

* `appellEulerDomain`, `AppellSquareSlit`, `appellTriangle`: the domains of the Euler integrals.
* `appellF1EulerKernel`, `appellF2EulerKernel`, `appellF3EulerKernel`, `appellF4EulerKernel`: the
  kernels.
* `appellF1Euler`, `appellF2Euler`, `appellF3Euler`, `appellF4Euler`: the Euler-integral branches,
  DLMF 16.15.1–16.15.4.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open MeasureTheory

namespace DLMF.Hypergeometric

/-- Natural principal cut plane for the two separate Euler denominator factors. -/
@[expose]
def appellEulerDomain : Set (ℂ × ℂ) := {p | 1-p.1∈slitPlane ∧ 1-p.2∈slitPlane}

/-- The square-integral denominator stays on its principal branch at every integration point. -/
@[expose]
def AppellSquareSlit (p : ℂ × ℂ) : Prop :=
  ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,1-(u:ℂ)*p.1-(v:ℂ)*p.2∈slitPlane

/-- The defining property of `AppellSquareSlit`. -/
theorem appellSquareSlit_iff (p : ℂ × ℂ) :
    AppellSquareSlit p ↔ ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,1-(u:ℂ)*p.1-(v:ℂ)*p.2∈slitPlane := Iff.rfl

/-- Euler's integration triangle, including its measure-zero boundary. -/
@[expose]
def appellTriangle : Set (ℝ × ℝ) := {p | 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1}

/-- The Euler kernel for F1, with all powers principal on their stated domain. -/
@[expose]
def appellF1EulerKernel (a b b' c x y : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(a-1)*((1-u:ℝ):ℂ)^(c-a-1)/(1-u*x)^b/(1-u*y)^b'

/-- The Euler kernel for F2. -/
@[expose]
def appellF2EulerKernel (a b b' c c' x y : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1:ℂ)^(b-1)*(p.2:ℂ)^(b'-1)*((1-p.1:ℝ):ℂ)^(c-b-1)*
    ((1-p.2:ℝ):ℂ)^(c'-b'-1)/(1-p.1*x-p.2*y)^a

/-- The simplex Euler kernel for F3. -/
@[expose]
def appellF3EulerKernel (a a' b b' c x y : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1:ℂ)^(b-1)*(p.2:ℂ)^(b'-1)*((1-p.1-p.2:ℝ):ℂ)^(c-b-b'-1)/
    (1-p.1*x)^a/(1-p.2*y)^a'

/-- The transformed Euler kernel for F4. -/
@[expose]
def appellF4EulerKernel (a b c c' x y : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1:ℂ)^(a-1)*(p.2:ℂ)^(b-1)*((1-p.1:ℝ):ℂ)^(c-a-1)*
    ((1-p.2:ℝ):ℂ)^(c'-b-1)/(1-p.1*x)^(c+c'-a-1)/(1-p.2*y)^(c+c'-b-1)/
    (1-p.1*x-p.2*y)^(a+b-c-c'+1)

/-- The Euler integral branch of F1, distinct from its totalized double series. -/
@[expose,
  dlmf 16.15.E1]
def appellF1Euler (a b b' c x y : ℂ) : ℂ :=
  Gamma c/(Gamma a*Gamma (c-a))*∫ u in (0:ℝ)..1,appellF1EulerKernel a b b' c x y u

/-- The Euler square-integral branch of F2. -/
@[expose,
  dlmf 16.15.E2]
def appellF2Euler (a b b' c c' x y : ℂ) : ℂ :=
  Gamma c*Gamma c'/(Gamma b*Gamma b'*Gamma (c-b)*Gamma (c'-b'))*
    ∫ p in Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1,appellF2EulerKernel a b b' c c' x y p

/-- The Euler simplex-integral branch of F3. -/
@[expose,
  dlmf 16.15.E3]
def appellF3Euler (a a' b b' c x y : ℂ) : ℂ :=
  Gamma c/(Gamma b*Gamma b'*Gamma (c-b-b'))*
    ∫ p in appellTriangle,appellF3EulerKernel a a' b b' c x y p

/-- The Euler branch at the transformed arguments x(1-y),y(1-x). -/
@[expose,
  dlmf 16.15.E4]
def appellF4Euler (a b c c' x y : ℂ) : ℂ :=
  Gamma c*Gamma c'/(Gamma a*Gamma b*Gamma (c-a)*Gamma (c'-b))*
    ∫ p in Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1,appellF4EulerKernel a b c c' x y p

end DLMF.Hypergeometric
