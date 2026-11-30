/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer

/-!
# Appell and Horn series, domains and differential operators

The Appell functions are totalized double series `∑ₘₙ cₘₙ xᵐ yⁿ`; their continuations are
represented by analytic germs.

## Main definitions

* `appellF1Coeff`, `appellF2Coeff`, `appellF3Coeff`: the double-series coefficients.
* `appellF1`, `appellF2`, `appellF3`: Appell's `F₁`, `F₂`, `F₃`, DLMF 16.13.1–16.13.3.
* `hornG2`, `hornG3`: Horn's `G₂`, `G₃` in the Gamma-ratio normalization, DLMF 16.14.5–16.14.6.
* `AppellRegular`: the denominator parameters avoid the nonpositive integers.
* `appellBidisc`, `appellDiamond`, `appellF4Domain`: the domains of absolute convergence.
* `appellDx`, `appellDy`, `appellThetaX`, `appellThetaY`: partial derivatives and Euler operators.
* `IsAppellContinuation`, `IsAppellBranchAt`: analytic continuation of two-variable germs along
  paths.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open MeasureTheory

namespace DLMF.Hypergeometric

/-- Appell denominator parameters avoid every nonpositive integer. -/
@[expose]
def AppellRegular (c : ℂ) : Prop := ∀ n : ℕ,c≠ -(n:ℂ)

/-- The defining property of `AppellRegular`. -/
theorem appellRegular_iff (c : ℂ) :
    AppellRegular c ↔ ∀ n : ℕ,c≠ -(n:ℂ) := Iff.rfl

/-- Bidisc of absolute convergence for F1 and F3. -/
@[expose]
def appellBidisc : Set (ℂ × ℂ) := {p | ‖p.1‖<1 ∧ ‖p.2‖<1}

/-- Diamond of absolute convergence for F2. -/
@[expose]
def appellDiamond : Set (ℂ × ℂ) := {p | ‖p.1‖+‖p.2‖<1}

/-- Exact open convergence region of F4. -/
@[expose]
def appellF4Domain : Set (ℂ × ℂ) := {p | Real.sqrt ‖p.1‖+Real.sqrt ‖p.2‖<1}

/-- The first-variable derivative of a bivariate complex function. -/
@[expose]
def appellDx (f : ℂ→ℂ→ℂ) (x y : ℂ) : ℂ := deriv (fun t => f t y) x

/-- The defining equation of `appellDx`. -/
theorem appellDx_def (f : ℂ→ℂ→ℂ) (x y : ℂ) :
    appellDx f x y = (deriv (fun t => f t y) x : ℂ) := rfl

/-- The second-variable derivative of a bivariate complex function. -/
@[expose]
def appellDy (f : ℂ→ℂ→ℂ) (x y : ℂ) : ℂ := deriv (f x) y

/-- The defining equation of `appellDy`. -/
theorem appellDy_def (f : ℂ→ℂ→ℂ) (x y : ℂ) :
    appellDy f x y = (deriv (f x) y : ℂ) := rfl

/-- The first Euler operator in two variables. -/
@[expose]
def appellThetaX (f : ℂ→ℂ→ℂ) : ℂ→ℂ→ℂ := fun x y => x*appellDx f x y

/-- The defining equation of `appellThetaX`. -/
theorem appellThetaX_def (f : ℂ→ℂ→ℂ) :
    appellThetaX f = (fun x y => x*appellDx f x y : ℂ→ℂ→ℂ) := rfl

/-- The second Euler operator in two variables. -/
@[expose]
def appellThetaY (f : ℂ→ℂ→ℂ) : ℂ→ℂ→ℂ := fun x y => y*appellDy f x y

/-- The defining equation of `appellThetaY`. -/
theorem appellThetaY_def (f : ℂ→ℂ→ℂ) :
    appellThetaY f = (fun x y => y*appellDy f x y : ℂ→ℂ→ℂ) := rfl

/-- Analytic continuation of a two-variable germ along a continuous parameterized path.
This is the two-variable domain analogue of TauCeti.IsAnalyticContinuationAlong. -/
structure IsAppellContinuation (F : ℝ→(ℂ × ℂ→ℂ)) (γ : ℝ→ℂ × ℂ) : Prop where
  /-- The path is continuous on `[0,1]`. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- Each germ `F t` is analytic at the path point `γ t`. -/
  analyticAt : ∀ t∈Icc 0 1,AnalyticAt ℂ (F t) (γ t)
  /-- Nearby germs agree near the path: `F u = F t` near `γ u` for `u` close to `t`. -/
  locallyEq : ∀ t∈Icc 0 1,∀ᶠ u in 𝓝[Icc 0 1] t,F u=ᶠ[𝓝 (γ u)] F t

/-- A chosen branch is reached from a seed germ by a specified analytic continuation. -/
@[expose]
def IsAppellBranchAt (seed : ℂ × ℂ→ℂ) (p : ℂ × ℂ) (f : ℂ × ℂ→ℂ) : Prop :=
  ∃ γ : ℝ→ℂ × ℂ,∃ F : ℝ→(ℂ × ℂ→ℂ),IsAppellContinuation F γ ∧ γ 0=(0,0) ∧ γ 1=p ∧
    F 0=ᶠ[𝓝 (0,0)] seed ∧ F 1=ᶠ[𝓝 p] f

/-- Appell F1 double-series coefficient. -/
@[expose,
  dlmf 16.13.E1]
def appellF1Coeff (a b b' c : ℂ) (m n : ℕ) : ℂ :=
  pochhammer a (m+n)*pochhammer b m*pochhammer b' n/(pochhammer c (m+n)*(m !*n !))

/-- Appell F2 double-series coefficient. -/
@[expose,
  dlmf 16.13.E2]
def appellF2Coeff (a b b' c c' : ℂ) (m n : ℕ) : ℂ :=
  pochhammer a (m+n)*pochhammer b m*pochhammer b' n/(pochhammer c m*pochhammer c' n*(m !*n !))

/-- Appell F3 double-series coefficient. -/
@[expose,
  dlmf 16.13.E3]
def appellF3Coeff (a a' b b' c : ℂ) (m n : ℕ) : ℂ :=
  pochhammer a m*pochhammer a' n*pochhammer b m*pochhammer b' n/(pochhammer c (m+n)*(m !*n !))

/-- Appell's F₁ as the totalized double series `∑ₘₙ cₘₙ xᵐ yⁿ` (DLMF 16.13.E1);
continuations are represented by analytic germs. -/
@[expose,
  dlmf 16.13.E1]
def appellF1 (a b b' c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,appellF1Coeff a b b' c p.1 p.2*x^p.1*y^p.2

/-- Appell's F₂ as the totalized double series `∑ₘₙ cₘₙ xᵐ yⁿ` (DLMF 16.13.E2);
continuations are represented by analytic germs. -/
@[expose,
  dlmf 16.13.E2]
def appellF2 (a b b' c c' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,appellF2Coeff a b b' c c' p.1 p.2*x^p.1*y^p.2

/-- Appell's F₃ as the totalized double series `∑ₘₙ cₘₙ xᵐ yⁿ` (DLMF 16.13.E3);
continuations are represented by analytic germs. -/
@[expose,
  dlmf 16.13.E3]
def appellF3 (a a' b b' c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,appellF3Coeff a a' b b' c p.1 p.2*x^p.1*y^p.2

/-- Horn G2 in the gamma-ratio normalization. -/
@[expose,
  dlmf 16.14.E5]
def hornG2 (a a' b b' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,Gamma (a+p.1)*Gamma (a'+p.2)*Gamma (b+p.2-p.1)*Gamma (b'+p.1-p.2)/
    (Gamma a*Gamma a'*Gamma b*Gamma b'*(p.1 !*p.2 !))*x^p.1*y^p.2

/-- Horn G3 in the gamma-ratio normalization. -/
@[expose,
  dlmf 16.14.E6]
def hornG3 (a a' x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,Gamma (a+2*p.2-p.1)*Gamma (a'+2*p.1-p.2)/
    (Gamma a*Gamma a'*(p.1 !*p.2 !))*x^p.1*y^p.2

end DLMF.Hypergeometric
