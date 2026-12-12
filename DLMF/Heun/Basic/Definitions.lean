/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import DLMF.AlgebraicAnalytic.ODE.Basic

/-!
# Heun functions: definitions (DLMF Chapter 31)

This file holds the definitions of DLMF Chapter 31 (namespace `DLMF.Heun`).

## Main definitions

* `IsLinearODE2On p r w s`: `w'' + p w' + r w = 0` on `s`, with genuine differentiability, the
  shape of every second-order equation of the chapter.
* `IsHeunSolutionOn a q α β γ δ ε w s`: Heun's equation, DLMF 31.2.1. The exponent parameter `ε` is
  explicit and Fuchs's relation `α + β + 1 = γ + δ + ε` is a hypothesis wherever DLMF needs it.
  `heunODECoeff` is the same equation in the form of `Complex.linearODEValue`.
* `heunNormalCoeff`: the normal form, DLMF 31.2.3–31.2.4.
* `heunRecurrenceP`, `heunRecurrenceQ`, `heunRecurrenceR`, `heunLocalCoeff`: the coefficients of the
  three-term recurrence (31.3.4) and the Maclaurin coefficients `c_j` of the local solution
  (31.3.2–31.3.3).
* `heunLocal a q α β γ δ z = ∑ c_j z^j`: the local Heun function `Hl`, DLMF 31.3.1, with
  `ε = α + β + 1 - γ - δ` (`heunEpsilon`) and radius of convergence `min(1, |a|)`
  (`heunLocalRadius`).
* `IsHeunFunctionOn`, `IsHeunEigenvalue01`, `heunFunction01`, `heunContinuedFractionApprox`: Heun
  functions, the eigenvalue predicate, the continued Heun function (by choice) and the continued
  fraction 31.4.2 (§31.4).
* `heunPolyMatrix`, `heunPoly`: the tridiagonal matrix 31.5.1 and Heun polynomials 31.5.2.
* `IsPathMultiplicative`: path-multiplicative solutions, DLMF 31.6.1.
* `localBranchCpow`, `pochhammerLoop`, `continuedPathIntegral`: continuously continued branches,
  the Pochhammer double loop, and integration along a path of the analytic continuation of a
  germ (via TauCeti's `IsAnalyticContinuationAlong`).
* `heunOperator`, `heunWeight`, `heunConcomitantP`: Heun's operator and the data of §31.10.
* `heunHypergeometricK`, `heunHypergeometricL`, `heunHypergeometricM`, `heunHypergeometricP5`,
  `heunHypergeometricP6`: the coefficients and Fuchs–Frobenius solutions of the hypergeometric
  expansions of §31.11.
* `IsConfluentHeunSolutionOn`, `IsDoublyConfluentHeunSolutionOn`, `IsBiconfluentHeunSolutionOn`,
  `IsTriconfluentHeunSolutionOn`: the confluent forms 31.12.1–31.12.4; `HasIrregularRankAt` and
  `HasIrregularRankAtInfinity` give the rank of an irregular singularity.
* `IsFuchsianSolutionOn`, `fuchsianNormalCoeff`: the general Fuchsian equation 31.14.1 and its
  normal form.
* `IsVanVleckStieltjes`, `stieltjesPoly`, `stieltjesG`, `stieltjesWeight`, `stieltjesInner`:
  Stieltjes and Van Vleck polynomials (§31.15).

## Implementation notes

Outside the disk `|z| < min(1, |a|)`, and when `aγ = 0` or `γ ∈ {-1, -2, …}` (where a
denominator `R_j` vanishes), the `tsum` and the totalized divisions in `heunLocal` are junk
values. The biconfluent equation carries the sign as corrected in DLMF 1.0.7, and
`heunHypergeometricK`, `heunHypergeometricM` follow the corrections of DLMF 1.1.7.

The basic properties of Heun's equation (singularities, exponents, normal and trigonometric
forms and the automorphisms of §31.2) are in `DLMF.Heun.Basic.Equation`.
-/

public section

open Complex Filter Set Polynomial
open scoped Topology Real

noncomputable section

namespace DLMF.Heun

/-! ### Second-order linear equations -/

/-- `w'' + p w' + r w = 0` on `s`: the homogeneous case of
`AlgebraicAnalytic.IsLinearODE2SolutionOn` (DLMF 1.13.1). `w` is differentiable at every point of
`s` and its derivative has derivative `-(p w' + r w)` there; genuine differentiability is
required, so totalized derivatives cannot make a nonsolution satisfy the equation. -/
abbrev IsLinearODE2On (p r : ℂ → ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  AlgebraicAnalytic.IsLinearODE2SolutionOn p r 0 w s

namespace IsLinearODE2On

variable {p r w : ℂ → ℂ} {s : Set ℂ}

/-- The solution is differentiable at every point of the domain. -/
theorem differentiableAt (h : IsLinearODE2On p r w s) : ∀ z ∈ s, DifferentiableAt ℂ w z :=
  AlgebraicAnalytic.IsLinearODE2SolutionOn.differentiableAt h

/-- The first derivative has the derivative prescribed by the differential equation. -/
theorem hasDerivAt_deriv (h : IsLinearODE2On p r w s) :
    ∀ z ∈ s, HasDerivAt (deriv w) (-(p z * deriv w z) - r z * w z) z :=
  AlgebraicAnalytic.IsLinearODE2SolutionOn.hasDerivAt_deriv_of_homogeneous h

/-- A solution from differentiability and the prescribed second derivative. -/
theorem mk (hd : ∀ z ∈ s, DifferentiableAt ℂ w z)
    (h2 : ∀ z ∈ s, HasDerivAt (deriv w) (-(p z * deriv w z) - r z * w z) z) :
    IsLinearODE2On p r w s :=
  AlgebraicAnalytic.IsLinearODE2SolutionOn.of_homogeneous hd h2

end IsLinearODE2On

/-! ### Heun's equation (§31.2) -/

/-- The exponent parameter `ε` determined by Fuchs's relation `α + β + 1 = γ + δ + ε`
(DLMF 31.2.1). -/
@[expose]
def heunEpsilon (α β γ δ : ℂ) : ℂ := α + β + 1 - γ - δ

/-- The defining formula of `heunEpsilon`. -/
theorem heunEpsilon_def (α β γ δ : ℂ) :
    heunEpsilon α β γ δ = α + β + 1 - γ - δ := rfl

/-- The coefficient of `w'` in Heun's equation (DLMF 31.2.1):
`γ/z + δ/(z-1) + ε/(z-a)`. Junk values (division by zero) at `z ∈ {0, 1, a}`. -/
@[expose]
def heunCoeffP (a γ δ ε : ℂ) (z : ℂ) : ℂ := γ / z + δ / (z - 1) + ε / (z - a)

/-- The defining formula of `heunCoeffP`. -/
theorem heunCoeffP_def (a γ δ ε : ℂ) (z : ℂ) :
    heunCoeffP a γ δ ε z = γ / z + δ / (z - 1) + ε / (z - a) := rfl

/-- The coefficient of `w` in Heun's equation (DLMF 31.2.1):
`(αβz - q)/(z(z-1)(z-a))`. Junk values at `z ∈ {0, 1, a}`. -/
@[expose]
def heunCoeffR (a q α β : ℂ) (z : ℂ) : ℂ := (α * β * z - q) / (z * (z - 1) * (z - a))

/-- The defining formula of `heunCoeffR`. -/
theorem heunCoeffR_def (a q α β : ℂ) (z : ℂ) :
    heunCoeffR a q α β z = (α * β * z - q) / (z * (z - 1) * (z - a)) := rfl

/-- DLMF 31.2.1, Heun's equation
`w'' + (γ/z + δ/(z-1) + ε/(z-a)) w' + (αβz - q)/(z(z-1)(z-a)) w = 0` on `s`. The Fuchs
relation `α + β + 1 = γ + δ + ε` is not built in; theorems assume it where DLMF does. The set
`s` should avoid the singular points `0, 1, a`. -/
@[expose,
  dlmf 31.2.E1]
def IsHeunSolutionOn (a q α β γ δ ε : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (heunCoeffP a γ δ ε) (heunCoeffR a q α β) w s

/-- `IsHeunSolutionOn` holds exactly when its defining condition holds. -/
theorem isHeunSolutionOn_iff (a q α β γ δ ε : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsHeunSolutionOn a q α β γ δ ε w s ↔
      IsLinearODE2On (heunCoeffP a γ δ ε) (heunCoeffR a q α β) w s := Iff.rfl

/-- Heun's equation (DLMF 31.2.1) as a normalized operator for `Complex.linearODEValue`:
index `0` is the coefficient of `w`, index `1` that of `w'`. -/
@[expose]
def heunODECoeff (a q α β γ δ ε : ℂ) : Fin 2 → ℂ → ℂ :=
  ![heunCoeffR a q α β, heunCoeffP a γ δ ε]

/-- The defining formula of `heunODECoeff`. -/
theorem heunODECoeff_def (a q α β γ δ ε : ℂ) :
    heunODECoeff a q α β γ δ ε = ![heunCoeffR a q α β, heunCoeffP a γ δ ε] := rfl

/-- DLMF 31.2.4: the coefficient `A` of the normal form (31.2.3). -/
@[expose,
  dlmf 31.2.E4]
def heunNormalA (a q γ δ ε : ℂ) : ℂ := -(γ * δ / 2) - γ * ε / (2 * a) + q / a

/-- The defining formula of `heunNormalA`. -/
theorem heunNormalA_def (a q γ δ ε : ℂ) :
    heunNormalA a q γ δ ε = -(γ * δ / 2) - γ * ε / (2 * a) + q / a := rfl

/-- DLMF 31.2.4: the coefficient `B` of the normal form (31.2.3). -/
@[expose,
  dlmf 31.2.E4]
def heunNormalB (a q α β γ δ ε : ℂ) : ℂ :=
  γ * δ / 2 - δ * ε / (2 * (a - 1)) - (q - α * β) / (a - 1)

/-- The defining formula of `heunNormalB`. -/
theorem heunNormalB_def (a q α β γ δ ε : ℂ) :
    heunNormalB a q α β γ δ ε = γ * δ / 2 - δ * ε / (2 * (a - 1)) - (q - α * β) / (a - 1) := rfl

/-- DLMF 31.2.4: the coefficient `C` of the normal form (31.2.3). -/
@[expose,
  dlmf 31.2.E4]
def heunNormalC (a q α β γ δ ε : ℂ) : ℂ :=
  γ * ε / (2 * a) + δ * ε / (2 * (a - 1)) - (a * α * β - q) / (a * (a - 1))

/-- The defining formula of `heunNormalC`. -/
theorem heunNormalC_def (a q α β γ δ ε : ℂ) :
    heunNormalC a q α β γ δ ε =
      γ * ε / (2 * a) + δ * ε / (2 * (a - 1)) - (a * α * β - q) / (a * (a - 1)) := rfl

/-- DLMF 31.2.4: the coefficients `D, E, F` of the normal form, `D = ½γ(½γ - 1)` (with `γ`
replaced by `δ`, `ε` for `E`, `F`). -/
@[expose,
  dlmf 31.2.E4]
def heunNormalD (γ : ℂ) : ℂ := γ / 2 * (γ / 2 - 1)

/-- The defining formula of `heunNormalD`. -/
theorem heunNormalD_def (γ : ℂ) :
    heunNormalD γ = γ / 2 * (γ / 2 - 1) := rfl

/-- DLMF 31.2.3: the right-hand side coefficient of the normal form
`W'' = (A/z + B/(z-1) + C/(z-a) + D/z² + E/(z-1)² + F/(z-a)²) W`. -/
@[expose,
  dlmf 31.2.E3]
def heunNormalCoeff (a q α β γ δ ε : ℂ) (z : ℂ) : ℂ :=
  heunNormalA a q γ δ ε / z + heunNormalB a q α β γ δ ε / (z - 1) +
    heunNormalC a q α β γ δ ε / (z - a) + heunNormalD γ / z ^ 2 +
    heunNormalD δ / (z - 1) ^ 2 + heunNormalD ε / (z - a) ^ 2

/-- The defining formula of `heunNormalCoeff`. -/
theorem heunNormalCoeff_def (a q α β γ δ ε : ℂ) (z : ℂ) :
    heunNormalCoeff a q α β γ δ ε z =
      heunNormalA a q γ δ ε / z + heunNormalB a q α β γ δ ε / (z - 1) +
        heunNormalC a q α β γ δ ε / (z - a) + heunNormalD γ / z ^ 2 +
        heunNormalD δ / (z - 1) ^ 2 + heunNormalD ε / (z - a) ^ 2 := rfl

/-! ### The local solution `Hl` (§31.3) -/

/-- DLMF 31.3.4: `P_j = (j - 1 + α)(j - 1 + β)`. -/
@[expose,
  dlmf 31.3.E4]
def heunRecurrenceP (α β : ℂ) (j : ℕ) : ℂ := ((j : ℂ) - 1 + α) * ((j : ℂ) - 1 + β)

/-- The defining formula of `heunRecurrenceP`. -/
theorem heunRecurrenceP_def (α β : ℂ) (j : ℕ) :
    heunRecurrenceP α β j = ((j : ℂ) - 1 + α) * ((j : ℂ) - 1 + β) := rfl

/-- DLMF 31.3.4: `Q_j = j((j - 1 + γ)(1 + a) + aδ + ε)`, with `ε = α + β + 1 - γ - δ`. -/
@[expose,
  dlmf 31.3.E4]
def heunRecurrenceQ (a α β γ δ : ℂ) (j : ℕ) : ℂ :=
  (j : ℂ) * (((j : ℂ) - 1 + γ) * (1 + a) + a * δ + heunEpsilon α β γ δ)

/-- The defining formula of `heunRecurrenceQ`. -/
theorem heunRecurrenceQ_def (a α β γ δ : ℂ) (j : ℕ) :
    heunRecurrenceQ a α β γ δ j =
      (j : ℂ) * (((j : ℂ) - 1 + γ) * (1 + a) + a * δ + heunEpsilon α β γ δ) := rfl

/-- DLMF 31.3.4: `R_j = a(j + 1)(j + γ)`. -/
@[expose,
  dlmf 31.3.E4]
def heunRecurrenceR (a γ : ℂ) (j : ℕ) : ℂ := a * ((j : ℂ) + 1) * ((j : ℂ) + γ)

/-- The defining formula of `heunRecurrenceR`. -/
theorem heunRecurrenceR_def (a γ : ℂ) (j : ℕ) :
    heunRecurrenceR a γ j = a * ((j : ℂ) + 1) * ((j : ℂ) + γ) := rfl

/-- The Maclaurin coefficients `c_j` of `Hl(a, q; α, β, γ, δ; z)` (DLMF 31.3.1–31.3.3):
`c₀ = 1`, `c₁ = q/(aγ)` and `c_{j+1} = ((Q_j + q)c_j - P_j c_{j-1})/R_j` for `j ≥ 1`. When a
denominator vanishes the totalized division gives `0`. -/
@[expose]
def heunLocalCoeff (a q α β γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => q / (a * γ)
  | (j + 2) => ((heunRecurrenceQ a α β γ δ (j + 1) + q) * heunLocalCoeff a q α β γ δ (j + 1) -
      heunRecurrenceP α β (j + 1) * heunLocalCoeff a q α β γ δ j) / heunRecurrenceR a γ (j + 1)

/-- The guaranteed radius `min(1, |a|)` of the disk on which the Maclaurin series of `Hl` converges
(DLMF 31.3.1 with the singularities `1` and `a`; DLMF's standing assumption `|a| ≥ 1` makes it
`1`, but the eight local solutions of §31.3(ii) use parameters such as `1 - a` and `1/a`). -/
@[expose]
def heunLocalRadius (a : ℂ) : ℝ := min 1 ‖a‖

/-- The defining formula of `heunLocalRadius`. -/
theorem heunLocalRadius_def (a : ℂ) :
    heunLocalRadius a = min 1 ‖a‖ := rfl

/-- DLMF 31.3.1: the local Heun function `Hl(a, q; α, β, γ, δ; z) = ∑_{j ≥ 0} c_j z^j`, the
solution of Heun's equation with exponent `0` at `z = 0` normalized by `Hl(0) = 1`; here
`ε = α + β + 1 - γ - δ`. Meaningful for `a ≠ 0`, `γ ∉ {0, -1, -2, …}` and
`|z| < min(1, |a|)`; the series can also converge beyond this disk, for example
when it terminates. A nonsummable series has totalized sum zero. -/
@[expose,
  dlmf 31.3.E1]
def heunLocal (a q α β γ δ : ℂ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, heunLocalCoeff a q α β γ δ j * z ^ j

/-- The defining formula of `heunLocal`. -/
theorem heunLocal_def (a q α β γ δ : ℂ) (z : ℂ) :
    heunLocal a q α β γ δ z = ∑' j : ℕ, heunLocalCoeff a q α β γ δ j * z ^ j := rfl

/-! ### Heun functions (§31.4) and polynomials (§31.5) -/

/-- DLMF 31.4.3 (finite singularities): `w` is a Heun function for the pair `s₁, s₂` on the
preconnected open set `U ∋ s₁, s₂`: a nontrivial solution of Heun's equation on `U` minus the
singular points that is analytic on all of `U`, in particular at `s₁` and `s₂`. DLMF also allows
`s = ∞` (a Fuchs–Frobenius solution at infinity); that case is not covered by this predicate. -/
@[expose,
  dlmf 31.4.E3]
def IsHeunFunctionOn (a q α β γ δ ε : ℂ) (s₁ s₂ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ s₁ ∈ U ∧ s₂ ∈ U ∧ AnalyticOnNhd ℂ w U ∧
    IsHeunSolutionOn a q α β γ δ ε w (U \ {0, 1, a}) ∧ ∃ z ∈ U, w z ≠ 0

/-- `IsHeunFunctionOn` holds exactly when its defining condition holds. -/
theorem isHeunFunctionOn_iff (a q α β γ δ ε : ℂ) (s₁ s₂ : ℂ) (w : ℂ → ℂ) (U : Set ℂ) :
    IsHeunFunctionOn a q α β γ δ ε s₁ s₂ w U ↔
      IsOpen U ∧ IsPreconnected U ∧ s₁ ∈ U ∧ s₂ ∈ U ∧ AnalyticOnNhd ℂ w U ∧
        IsHeunSolutionOn a q α β γ δ ε w (U \ {0, 1, a}) ∧ ∃ z ∈ U, w z ≠ 0 := Iff.rfl

/-- DLMF §31.4: for `|a| > 1`, the accessory parameter `q` is an eigenvalue for `(0, 1)` if the
normalized Taylor germ at zero extends as a solution analytic throughout `|z| < |a|`.
In particular its extension at `1` agrees with the Taylor germ on the unit disk. -/
@[expose,
  dlmf 31.4]
def IsHeunEigenvalue01 (a q α β γ δ : ℂ) : Prop :=
  1 < ‖a‖ ∧ ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w (Metric.ball 0 ‖a‖) ∧
    w =ᶠ[𝓝 0] heunLocal a q α β γ δ ∧
    IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) w (Metric.ball 0 ‖a‖ \ {0, 1})

/-- `IsHeunEigenvalue01` holds exactly when its defining condition holds. -/
theorem isHeunEigenvalue01_iff (a q α β γ δ : ℂ) :
    IsHeunEigenvalue01 a q α β γ δ ↔
      1 < ‖a‖ ∧ ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w (Metric.ball 0 ‖a‖) ∧
        w =ᶠ[𝓝 0] heunLocal a q α β γ δ ∧
        IsHeunSolutionOn a q α β γ δ (heunEpsilon α β γ δ) w (Metric.ball 0 ‖a‖ \ {0, 1}) := Iff.rfl

open Classical in
/-- DLMF 31.4.1: the Heun function `(0,1)Hf_m(a, q_m; α, β, γ, δ; z)`, the analytic continuation
of `Hl(a, q_m; α, β, γ, δ; z)` to the disk `|z| < |a|` when `q = q_m` is an eigenvalue. Defined by
choice of an analytic function on the disk agreeing with `Hl` near `0` (unique by the identity
theorem); `0` outside the disk or if no such continuation exists. The index `m` of DLMF is not
modelled: the eigenvalue `q` itself is the argument. -/
@[expose,
  dlmf 31.4.E1]
def heunFunction01 (a q α β γ δ : ℂ) (z : ℂ) : ℂ :=
  if h : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 ‖a‖) ∧
      f =ᶠ[𝓝 0] heunLocal a q α β γ δ then
    if z ∈ Metric.ball (0 : ℂ) ‖a‖ then h.choose z else 0
  else 0

open Classical in
/-- The defining formula of `heunFunction01`. -/
theorem heunFunction01_def (a q α β γ δ : ℂ) (z : ℂ) :
    heunFunction01 a q α β γ δ z =
      if h : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 ‖a‖) ∧
          f =ᶠ[𝓝 0] heunLocal a q α β γ δ then
        if z ∈ Metric.ball (0 : ℂ) ‖a‖ then h.choose z else 0
      else 0 := rfl

/-- The tails of the continued fraction (31.4.2): `heunContinuedFractionTail a q α β γ δ m k` is
`R_k P_{k+1}/(Q_{k+1} + q - R_{k+1} P_{k+2}/(Q_{k+2} + q - ⋯))` truncated after `m` levels. -/
@[expose]
def heunContinuedFractionTail (a q α β γ δ : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | (m + 1), k => heunRecurrenceR a γ k * heunRecurrenceP α β (k + 1) /
      (heunRecurrenceQ a α β γ δ (k + 1) + q - heunContinuedFractionTail a q α β γ δ m (k + 1))

/-- DLMF 31.4.2: the `m`-th approximant of the continued fraction
`aγP₁/(Q₁ + q - R₁P₂/(Q₂ + q - R₂P₃/(Q₃ + q - ⋯)))`. -/
@[expose,
  dlmf 31.4.E2]
def heunContinuedFractionApprox (a q α β γ δ : ℂ) (m : ℕ) : ℂ :=
  a * γ * heunRecurrenceP α β 1 /
      (heunRecurrenceQ a α β γ δ 1 + q - heunContinuedFractionTail a q α β γ δ m 1)

/-- The defining formula of `heunContinuedFractionApprox`. -/
theorem heunContinuedFractionApprox_def (a q α β γ δ : ℂ) (m : ℕ) :
    heunContinuedFractionApprox a q α β γ δ m =
      a * γ * heunRecurrenceP α β 1 /
          (heunRecurrenceQ a α β γ δ 1 + q - heunContinuedFractionTail a q α β γ δ m 1) := rfl

/-- DLMF 31.5.1: the `(n+1) × (n+1)` tridiagonal matrix with first row `(0, aγ, 0, …)` and row
`j ≥ 1` equal to `(…, P_j, -Q_j, R_j, …)` (columns `j - 1, j, j + 1`), for `α = -n`. Its
eigenvalues are the `q_{n,m}`, `m = 0, …, n`. -/
@[expose,
  dlmf 31.5.E1]
def heunPolyMatrix (a β γ δ : ℂ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i k =>
    if (i : ℕ) = 0 then (if (k : ℕ) = 1 then a * γ else 0)
    else if (k : ℕ) + 1 = i then heunRecurrenceP (-(n : ℂ)) β i
    else if (k : ℕ) = i then -heunRecurrenceQ a (-(n : ℂ)) β γ δ i
    else if (k : ℕ) = i + 1 then heunRecurrenceR a γ i
    else 0

/-- The entries of `heunPolyMatrix`. -/
theorem heunPolyMatrix_apply (a β γ δ : ℂ) (n : ℕ) (i k : Fin (n + 1)) :
    heunPolyMatrix a β γ δ n i k =
      if (i : ℕ) = 0 then (if (k : ℕ) = 1 then a * γ else 0)
      else if (k : ℕ) + 1 = i then heunRecurrenceP (-(n : ℂ)) β i
      else if (k : ℕ) = i then -heunRecurrenceQ a (-(n : ℂ)) β γ δ i
      else if (k : ℕ) = i + 1 then heunRecurrenceR a γ i
      else 0 := rfl

/-- DLMF 31.5.2: the Heun polynomial `Hp_{n,m}(a, q; -n, β, γ, δ; z)` as the truncation of the
series of `Hl(a, q; -n, β, γ, δ; z)` after degree `n`; for an eigenvalue `q = q_{n,m}` of
`heunPolyMatrix` the series terminates and `heunPoly` equals `Hl`. -/
@[expose,
  dlmf 31.5.E2]
def heunPoly (a q β γ δ : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (heunLocalCoeff a q (-(n : ℂ)) β γ δ j) * X ^ j

/-- The defining formula of `heunPoly`. -/
theorem heunPoly_def (a q β γ δ : ℂ) (n : ℕ) :
    heunPoly a q β γ δ n =
      ∑ j ∈ Finset.range (n + 1), C (heunLocalCoeff a q (-(n : ℂ)) β γ δ j) * X ^ j := rfl

/-! ### Expansions in series of hypergeometric functions (§31.11) -/

/-- DLMF 31.11.6 (as corrected in DLMF 1.1.7):
`K_j = (j+α-μ-1)(j+β-μ-1)(j+γ-μ-1)(j-μ)/((2j+λ-μ-1)(2j+λ-μ-2))`; `j` is complex so that
`j = -1` is allowed. -/
@[expose,
  dlmf 31.11.E6]
def heunHypergeometricK (α β γ lam μ : ℂ) (j : ℂ) : ℂ :=
  (j + α - μ - 1) * (j + β - μ - 1) * (j + γ - μ - 1) * (j - μ) /
    ((2 * j + lam - μ - 1) * (2 * j + lam - μ - 2))

/-- The defining formula of `heunHypergeometricK`. -/
theorem heunHypergeometricK_def (α β γ lam μ : ℂ) (j : ℂ) :
    heunHypergeometricK α β γ lam μ j =
      (j + α - μ - 1) * (j + β - μ - 1) * (j + γ - μ - 1) * (j - μ) /
        ((2 * j + lam - μ - 1) * (2 * j + lam - μ - 2)) := rfl

/-- DLMF 31.11.7: `L_j = a(λ+j)(μ-j) - q + (j+α-μ)(j+β-μ)(j+γ-μ)(j+λ)/((2j+λ-μ)(2j+λ-μ+1))
+ (j-α+λ)(j-β+λ)(j-γ+λ)(j-μ)/((2j+λ-μ)(2j+λ-μ-1))`. -/
@[expose,
  dlmf 31.11.E7]
def heunHypergeometricL (a q α β γ lam μ : ℂ) (j : ℂ) : ℂ :=
  a * (lam + j) * (μ - j) - q +
    (j + α - μ) * (j + β - μ) * (j + γ - μ) * (j + lam) /
      ((2 * j + lam - μ) * (2 * j + lam - μ + 1)) +
    (j - α + lam) * (j - β + lam) * (j - γ + lam) * (j - μ) /
      ((2 * j + lam - μ) * (2 * j + lam - μ - 1))

/-- The defining formula of `heunHypergeometricL`. -/
theorem heunHypergeometricL_def (a q α β γ lam μ : ℂ) (j : ℂ) :
    heunHypergeometricL a q α β γ lam μ j =
      a * (lam + j) * (μ - j) - q +
        (j + α - μ) * (j + β - μ) * (j + γ - μ) * (j + lam) /
          ((2 * j + lam - μ) * (2 * j + lam - μ + 1)) +
        (j - α + lam) * (j - β + lam) * (j - γ + lam) * (j - μ) /
          ((2 * j + lam - μ) * (2 * j + lam - μ - 1)) := rfl

/-- DLMF 31.11.8 (as corrected in DLMF 1.1.7):
`M_j = (j-α+λ+1)(j-β+λ+1)(j-γ+λ+1)(j+λ)/((2j+λ-μ+1)(2j+λ-μ+2))`. -/
@[expose,
  dlmf 31.11.E8]
def heunHypergeometricM (α β γ lam μ : ℂ) (j : ℂ) : ℂ :=
  (j - α + lam + 1) * (j - β + lam + 1) * (j - γ + lam + 1) * (j + lam) /
    ((2 * j + lam - μ + 1) * (2 * j + lam - μ + 2))

/-- The defining formula of `heunHypergeometricM`. -/
theorem heunHypergeometricM_def (α β γ lam μ : ℂ) (j : ℂ) :
    heunHypergeometricM α β γ lam μ j =
      (j - α + lam + 1) * (j - β + lam + 1) * (j - γ + lam + 1) * (j + lam) /
        ((2 * j + lam - μ + 1) * (2 * j + lam - μ + 2)) := rfl

/-- DLMF 31.11.4–31.11.5: the coefficients of the expansion 31.11.1, `c₀ = 1`,
`L₀c₀ + M₀c₁ = 0` and `K_j c_{j-1} + L_j c_j + M_j c_{j+1} = 0` (`j ≥ 1`), solved forward
(totalized division). -/
@[expose]
def heunHypergeometricCoeff (a q α β γ lam μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(heunHypergeometricL a q α β γ lam μ 0 / heunHypergeometricM α β γ lam μ 0)
  | (j + 2) => -((heunHypergeometricK α β γ lam μ ((j : ℂ) + 1) *
                 heunHypergeometricCoeff a q α β γ lam μ j +
      heunHypergeometricL a q α β γ lam μ ((j : ℂ) + 1) *
          heunHypergeometricCoeff a q α β γ lam μ (j + 1)) /
      heunHypergeometricM α β γ lam μ ((j : ℂ) + 1))

/-- DLMF 31.11.3_1 (added in DLMF 1.1.7): the Fuchs–Frobenius solution at `∞` of the P-symbol
31.11.2, `P_j^5 = (λ)_j(1-γ+λ)_j/(1+λ-μ)_{2j} z^{-λ-j} ₂F₁(λ+j, 1-γ+λ+j; 1+λ-μ+2j; 1/z)`
(principal power, `|z| > 1`). -/
@[expose,
  dlmf 31.11.E3_1]
def heunHypergeometricP5 (γ lam μ : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (ascPochhammer ℂ j).eval lam * (ascPochhammer ℂ j).eval (1 - γ + lam) /
      (ascPochhammer ℂ (2 * j)).eval (1 + lam - μ) * z ^ (-lam - j) *
    ordinaryHypergeometric (lam + j) (1 - γ + lam + j) (1 + lam - μ + 2 * j) (1 / z)

/-- The defining formula of `heunHypergeometricP5`. -/
theorem heunHypergeometricP5_def (γ lam μ : ℂ) (j : ℕ) (z : ℂ) :
    heunHypergeometricP5 γ lam μ j z =
      (ascPochhammer ℂ j).eval lam * (ascPochhammer ℂ j).eval (1 - γ + lam) /
          (ascPochhammer ℂ (2 * j)).eval (1 + lam - μ) * z ^ (-lam - j) *
        ordinaryHypergeometric (lam + j) (1 - γ + lam + j) (1 + lam - μ + 2 * j) (1 / z) := rfl

/-- DLMF 31.11.3_2 (added in DLMF 1.1.7): the other Fuchs–Frobenius solution at `∞`,
`P_j^6 = (λ-μ)_{2j}/((1-μ)_j(γ-μ)_j) z^{-μ+j} ₂F₁(μ-j, 1-γ+μ-j; 1-λ+μ-2j; 1/z)`. -/
@[expose,
  dlmf 31.11.E3_2]
def heunHypergeometricP6 (γ lam μ : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (ascPochhammer ℂ (2 * j)).eval (lam - μ) /
      ((ascPochhammer ℂ j).eval (1 - μ) * (ascPochhammer ℂ j).eval (γ - μ)) * z ^ (-μ + j) *
    ordinaryHypergeometric (μ - j) (1 - γ + μ - j) (1 - lam + μ - 2 * j) (1 / z)

/-- The defining formula of `heunHypergeometricP6`. -/
theorem heunHypergeometricP6_def (γ lam μ : ℂ) (j : ℕ) (z : ℂ) :
    heunHypergeometricP6 γ lam μ j z =
      (ascPochhammer ℂ (2 * j)).eval (lam - μ) /
          ((ascPochhammer ℂ j).eval (1 - μ) * (ascPochhammer ℂ j).eval (γ - μ)) * z ^ (-μ + j) *
        ordinaryHypergeometric (μ - j) (1 - γ + μ - j) (1 - lam + μ - 2 * j) (1 / z) := rfl

/-- The tails of the continued fraction 31.11.13:
`(K_k/M_k)/(L_k/M_k - (K_{k+1}/M_{k+1})/(L_{k+1}/M_{k+1} - ⋯))`, `m` levels. -/
@[expose]
def heunHypergeometricContinuedFractionTail (a q α β γ lam μ : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | (m + 1), k => heunHypergeometricK α β γ lam μ k / heunHypergeometricM α β γ lam μ k /
      (heunHypergeometricL a q α β γ lam μ k / heunHypergeometricM α β γ lam μ k -
        heunHypergeometricContinuedFractionTail a q α β γ lam μ m (k + 1))

/-- DLMF 31.11.13: the `m`-th approximant of
`L₀/M₀ - (K₁/M₁)/(L₁/M₁ - (K₂/M₂)/(L₂/M₂ - ⋯))`. -/
@[expose,
  dlmf 31.11.E13]
def heunHypergeometricContinuedFractionApprox (a q α β γ lam μ : ℂ) (m : ℕ) : ℂ :=
  heunHypergeometricL a q α β γ lam μ 0 / heunHypergeometricM α β γ lam μ 0 -
      heunHypergeometricContinuedFractionTail a q α β γ lam μ m 1

/-- The defining formula of `heunHypergeometricContinuedFractionApprox`. -/
theorem heunHypergeometricContinuedFractionApprox_def (a q α β γ lam μ : ℂ) (m : ℕ) :
    heunHypergeometricContinuedFractionApprox a q α β γ lam μ m =
      heunHypergeometricL a q α β γ lam μ 0 / heunHypergeometricM α β γ lam μ 0 -
          heunHypergeometricContinuedFractionTail a q α β γ lam μ m 1 := rfl

/-! ### Contour integrals with continued branches, path-multiplicative solutions -/

/-- The branch of `u ↦ u ^ s` near `u = c ≠ 0` that takes the principal value `c ^ s` at `u = c`:
`exp(s (log c + log(u/c)))`, analytic for `u/c ∉ (-∞, 0]`. Used for integrands "with principal
values at the beginning" of a contour (DLMF 31.9.2). -/
@[expose]
def localBranchCpow (c s u : ℂ) : ℂ := cexp (s * (Complex.log c + Complex.log (u / c)))

/-- The defining formula of `localBranchCpow`. -/
theorem localBranchCpow_def (c s u : ℂ) :
    localBranchCpow c s u = cexp (s * (Complex.log c + Complex.log (u / c))) := rfl

/-- The Pochhammer double loop `(p₂+, p₁+, p₂-, p₁-)` based at `ζ`, parametrized by `[0, 1]`:
four full circles through `ζ`, centred at `p₂` (positive), `p₁` (positive), `p₂` (negative) and
`p₁` (negative). For `p₁ = 0`, `p₂ = 1` and `ζ ∈ (0, 1)` this is the contour `(1+, 0+, 1-, 0-)`
of DLMF 31.9.2 (compare Figure 5.12.3); it encloses no other singularity when the remaining
singular points lie outside both circles. -/
@[expose]
def pochhammerLoop (p₁ p₂ ζ : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 4 then p₂ + (ζ - p₂) * cexp (2 * π * I * (4 * t))
  else if t ≤ 1 / 2 then p₁ + (ζ - p₁) * cexp (2 * π * I * (4 * t - 1))
  else if t ≤ 3 / 4 then p₂ + (ζ - p₂) * cexp (-(2 * π * I * (4 * t - 2)))
  else p₁ + (ζ - p₁) * cexp (-(2 * π * I * (4 * t - 3)))

/-- The defining formula of `pochhammerLoop`. -/
theorem pochhammerLoop_def (p₁ p₂ ζ : ℂ) (t : ℝ) :
    pochhammerLoop p₁ p₂ ζ t =
      if t ≤ 1 / 4 then p₂ + (ζ - p₂) * cexp (2 * π * I * (4 * t))
      else if t ≤ 1 / 2 then p₁ + (ζ - p₁) * cexp (2 * π * I * (4 * t - 1))
      else if t ≤ 3 / 4 then p₂ + (ζ - p₂) * cexp (-(2 * π * I * (4 * t - 2)))
      else p₁ + (ζ - p₁) * cexp (-(2 * π * I * (4 * t - 3))) := rfl

open Classical in
/-- The integral `∫_γ f(t) dt` along a path `γ : [0, 1] → ℂ` of the analytic continuation along
`γ` of the germ of `f` at `γ 0`: the branches are continued continuously along the path and agree
with `f` at the beginning (DLMF 31.9.2, 31.10.1). The continuation is chosen (its values on the
path are unique); the integral is `0` if `f` does not continue along `γ`. -/
@[expose]
def continuedPathIntegral (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  if h : ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
      F 0 =ᶠ[𝓝 (γ 0)] f then
    ∫ t in (0 : ℝ)..1, h.choose t (γ t) * deriv γ t
  else 0

open Classical in
/-- The defining formula of `continuedPathIntegral`. -/
theorem continuedPathIntegral_def (γ : ℝ → ℂ) (f : ℂ → ℂ) :
    continuedPathIntegral γ f =
      if h : ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
          F 0 =ᶠ[𝓝 (γ 0)] f then
        ∫ t in (0 : ℝ)..1, h.choose t (γ t) * deriv γ t
      else 0 := rfl

/-- DLMF 31.6.1: `w` is path-multiplicative with exponent `ν` along the closed path `γ`: the
analytic continuation of the germ of `w` at `γ 0` along `γ` returns as `e^{2νπi} w`. DLMF takes
for `γ` a simple closed contour encircling the two singularities `s₁, s₂ ∈ {0, 1, a}` once in the
positive sense but not the third; that choice is left to the user of the predicate. -/
@[expose,
  dlmf 31.6.E1]
def IsPathMultiplicative (γ : ℝ → ℂ) (ν : ℂ) (w : ℂ → ℂ) : Prop :=
  γ 1 = γ 0 ∧ ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
    F 0 =ᶠ[𝓝 (γ 0)] w ∧ F 1 =ᶠ[𝓝 (γ 0)] fun z => cexp (2 * ν * π * I) * w z

/-- `IsPathMultiplicative` holds exactly when its defining condition holds. -/
theorem isPathMultiplicative_iff (γ : ℝ → ℂ) (ν : ℂ) (w : ℂ → ℂ) :
    IsPathMultiplicative γ ν w ↔
      γ 1 = γ 0 ∧ ∃ F : ℝ → ℂ → ℂ, TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1) ∧
        F 0 =ᶠ[𝓝 (γ 0)] w ∧ F 1 =ᶠ[𝓝 (γ 0)] fun z => cexp (2 * ν * π * I) * w z := Iff.rfl

/-! ### Heun's operator (§31.10) -/

/-- DLMF 31.10.4: Heun's operator
`𝒟_z = z(z-1)(z-a) d²/dz² + (γ(z-1)(z-a) + δz(z-a) + εz(z-1)) d/dz + αβz`. Heun's equation is
`𝒟_z w = q w`. -/
@[expose,
  dlmf 31.10.E4]
def heunOperator (a α β γ δ ε : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (z - 1) * (z - a) * deriv (deriv w) z +
    (γ * (z - 1) * (z - a) + δ * z * (z - a) + ε * z * (z - 1)) * deriv w z + α * β * z * w z

/-- The defining formula of `heunOperator`. -/
theorem heunOperator_def (a α β γ δ ε : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    heunOperator a α β γ δ ε w z =
      z * (z - 1) * (z - a) * deriv (deriv w) z +
        (γ * (z - 1) * (z - a) + δ * z * (z - a) + ε * z * (z - 1)) * deriv w z + α * β * z * w z :=
  rfl

/-- DLMF 31.10.2: the weight `ρ(t) = t^{γ-1}(t-1)^{δ-1}(t-a)^{ε-1}` with principal powers (any
other branch is a constant multiple). -/
@[expose,
  dlmf 31.10.E2]
def heunWeight (a γ δ ε : ℂ) (t : ℂ) : ℂ :=
  t ^ (γ - 1) * (t - 1) ^ (δ - 1) * (t - a) ^ (ε - 1)

/-- The defining formula of `heunWeight`. -/
theorem heunWeight_def (a γ δ ε : ℂ) (t : ℂ) :
    heunWeight a γ δ ε t = t ^ (γ - 1) * (t - 1) ^ (δ - 1) * (t - a) ^ (ε - 1) := rfl

/-- DLMF 31.10.6: `p(t) = t^γ (t-1)^δ (t-a)^ε = t(t-1)(t-a)ρ(t)`, principal powers. -/
@[expose,
  dlmf 31.10.E6]
def heunConcomitantP (a γ δ ε : ℂ) (t : ℂ) : ℂ := t ^ γ * (t - 1) ^ δ * (t - a) ^ ε

/-- The defining formula of `heunConcomitantP`. -/
theorem heunConcomitantP_def (a γ δ ε : ℂ) (t : ℂ) :
    heunConcomitantP a γ δ ε t = t ^ γ * (t - 1) ^ δ * (t - a) ^ ε := rfl

/-! ### Confluent forms (§31.12) and ranks of irregular singularities -/

/-- DLMF 31.12.1, the confluent Heun equation
`w'' + (γ/z + δ/(z-1) + ε) w' + (αz - q)/(z(z-1)) w = 0`. -/
@[expose,
  dlmf 31.12.E1]
def IsConfluentHeunSolutionOn (q α γ δ ε : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (fun z => γ / z + δ / (z - 1) + ε) (fun z => (α * z - q) / (z * (z - 1))) w s

/-- `IsConfluentHeunSolutionOn` holds exactly when its defining condition holds. -/
theorem isConfluentHeunSolutionOn_iff (q α γ δ ε : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsConfluentHeunSolutionOn q α γ δ ε w s ↔
      IsLinearODE2On (fun z => γ / z + δ / (z - 1) + ε) (fun z => (α * z - q) / (z * (z - 1)))
        w s :=
  Iff.rfl

/-- DLMF 31.12.2, the doubly-confluent Heun equation
`w'' + (δ/z² + γ/z + 1) w' + (αz - q)/z² w = 0`. -/
@[expose,
  dlmf 31.12.E2]
def IsDoublyConfluentHeunSolutionOn (q α γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (fun z => δ / z ^ 2 + γ / z + 1) (fun z => (α * z - q) / z ^ 2) w s

/-- `IsDoublyConfluentHeunSolutionOn` holds exactly when its defining condition holds. -/
theorem isDoublyConfluentHeunSolutionOn_iff (q α γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsDoublyConfluentHeunSolutionOn q α γ δ w s ↔
      IsLinearODE2On (fun z => δ / z ^ 2 + γ / z + 1) (fun z => (α * z - q) / z ^ 2) w s := Iff.rfl

/-- DLMF 31.12.3, the biconfluent Heun equation (sign as corrected in DLMF 1.0.7)
`w'' - (γ/z + δ + z) w' + (αz - q)/z w = 0`. -/
@[expose,
  dlmf 31.12.E3]
def IsBiconfluentHeunSolutionOn (q α γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (fun z => -(γ / z + δ + z)) (fun z => (α * z - q) / z) w s

/-- `IsBiconfluentHeunSolutionOn` holds exactly when its defining condition holds. -/
theorem isBiconfluentHeunSolutionOn_iff (q α γ δ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsBiconfluentHeunSolutionOn q α γ δ w s ↔
      IsLinearODE2On (fun z => -(γ / z + δ + z)) (fun z => (α * z - q) / z) w s := Iff.rfl

/-- DLMF 31.12.4, the triconfluent Heun equation `w'' + (γ + z) z w' + (αz - q) w = 0`. -/
@[expose,
  dlmf 31.12.E4]
def IsTriconfluentHeunSolutionOn (q α γ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (fun z => (γ + z) * z) (fun z => α * z - q) w s

/-- `IsTriconfluentHeunSolutionOn` holds exactly when its defining condition holds. -/
theorem isTriconfluentHeunSolutionOn_iff (q α γ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsTriconfluentHeunSolutionOn q α γ w s ↔
      IsLinearODE2On (fun z => (γ + z) * z) (fun z => α * z - q) w s := Iff.rfl

/-- The equation `w'' + p w' + r w = 0` has an irregular singularity of rank `k ≥ 1` at infinity:
`k` is the least integer with `p(z) = O(z^{k-1})` and `r(z) = O(z^{2k-2})` as `z → ∞` (Poincaré's
rank; rank `0` would be an at most regular point). -/
@[expose]
def HasIrregularRankAtInfinity (p r : ℂ → ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧
    (p =O[Bornology.cobounded ℂ] fun z => z ^ ((k : ℤ) - 1)) ∧
    (r =O[Bornology.cobounded ℂ] fun z => z ^ (2 * (k : ℤ) - 2)) ∧
    ¬((p =O[Bornology.cobounded ℂ] fun z => z ^ ((k : ℤ) - 2)) ∧
      (r =O[Bornology.cobounded ℂ] fun z => z ^ (2 * (k : ℤ) - 4)))

/-- `HasIrregularRankAtInfinity` holds exactly when its defining condition holds. -/
theorem hasIrregularRankAtInfinity_iff (p r : ℂ → ℂ) (k : ℕ) :
    HasIrregularRankAtInfinity p r k ↔
      1 ≤ k ∧
        (p =O[Bornology.cobounded ℂ] fun z => z ^ ((k : ℤ) - 1)) ∧
        (r =O[Bornology.cobounded ℂ] fun z => z ^ (2 * (k : ℤ) - 2)) ∧
        ¬((p =O[Bornology.cobounded ℂ] fun z => z ^ ((k : ℤ) - 2)) ∧
          (r =O[Bornology.cobounded ℂ] fun z => z ^ (2 * (k : ℤ) - 4))) := Iff.rfl

/-- The equation `w'' + p w' + r w = 0` has an irregular singularity of rank `k ≥ 1` at the
finite point `z₀`: `k` is the least integer with `p(z) = O((z-z₀)^{-k-1})` and
`r(z) = O((z-z₀)^{-2k-2})` as `z → z₀` (the image of `HasIrregularRankAtInfinity` under
`z - z₀ = 1/u`). -/
@[expose]
def HasIrregularRankAt (p r : ℂ → ℂ) (z₀ : ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧
    (p =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-(k : ℤ) - 1)) ∧
    (r =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-2 * (k : ℤ) - 2)) ∧
    ¬((p =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-(k : ℤ))) ∧
      (r =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-2 * (k : ℤ))))

/-- `HasIrregularRankAt` holds exactly when its defining condition holds. -/
theorem hasIrregularRankAt_iff (p r : ℂ → ℂ) (z₀ : ℂ) (k : ℕ) :
    HasIrregularRankAt p r z₀ k ↔
      1 ≤ k ∧
        (p =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-(k : ℤ) - 1)) ∧
        (r =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-2 * (k : ℤ) - 2)) ∧
        ¬((p =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-(k : ℤ))) ∧
          (r =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (-2 * (k : ℤ)))) := Iff.rfl

/-! ### The general Fuchsian equation (§31.14) and Stieltjes polynomials (§31.15) -/

/-- DLMF 31.14.1: the coefficient `∑_j γ_j/(z - a_j)` of `w'` in the general Fuchsian equation
with finite singularities `a_1, …, a_N`. -/
@[expose]
def fuchsianCoeffP {N : ℕ} (a γ : Fin N → ℂ) (z : ℂ) : ℂ := ∑ j, γ j / (z - a j)

/-- The defining formula of `fuchsianCoeffP`. -/
theorem fuchsianCoeffP_def {N : ℕ} (a γ : Fin N → ℂ) (z : ℂ) :
    fuchsianCoeffP a γ z = ∑ j, γ j / (z - a j) := rfl

/-- DLMF 31.14.1: the coefficient `∑_j q_j/(z - a_j)` of `w` in the general Fuchsian equation. -/
@[expose]
def fuchsianCoeffR {N : ℕ} (a q : Fin N → ℂ) (z : ℂ) : ℂ := ∑ j, q j / (z - a j)

/-- The defining formula of `fuchsianCoeffR`. -/
theorem fuchsianCoeffR_def {N : ℕ} (a q : Fin N → ℂ) (z : ℂ) :
    fuchsianCoeffR a q z = ∑ j, q j / (z - a j) := rfl

/-- DLMF 31.14.1: the general second-order Fuchsian equation with regular singularities at the
`a_j` and at `∞`,
`w'' + (∑_j γ_j/(z - a_j)) w' + (∑_j q_j/(z - a_j)) w = 0`, `∑_j q_j = 0` (the last condition is
a hypothesis of the theorems, not part of the predicate). -/
@[expose,
  dlmf 31.14.E1]
def IsFuchsianSolutionOn {N : ℕ} (a γ q : Fin N → ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop :=
  IsLinearODE2On (fuchsianCoeffP a γ) (fuchsianCoeffR a q) w s

/-- `IsFuchsianSolutionOn` holds exactly when its defining condition holds. -/
theorem isFuchsianSolutionOn_iff {N : ℕ} (a γ q : Fin N → ℂ) (w : ℂ → ℂ) (s : Set ℂ) :
    IsFuchsianSolutionOn a γ q w s ↔
      IsLinearODE2On (fuchsianCoeffP a γ) (fuchsianCoeffR a q) w s := Iff.rfl

/-- DLMF 31.14.5: `q̃_j = ½ ∑_{k ≠ j} γ_j γ_k/(a_j - a_k) - q_j`. -/
@[expose,
  dlmf 31.14.E5]
def fuchsianNormalQ {N : ℕ} (a γ q : Fin N → ℂ) (j : Fin N) : ℂ :=
  (1 / 2) * ∑ k ∈ Finset.univ.erase j, γ j * γ k / (a j - a k) - q j

/-- The defining formula of `fuchsianNormalQ`. -/
theorem fuchsianNormalQ_def {N : ℕ} (a γ q : Fin N → ℂ) (j : Fin N) :
    fuchsianNormalQ a γ q j =
      (1 / 2) * ∑ k ∈ Finset.univ.erase j, γ j * γ k / (a j - a k) - q j := rfl

/-- DLMF 31.14.5: `γ̃_j = (γ_j/2)(γ_j/2 - 1)`. -/
@[expose,
  dlmf 31.14.E5]
def fuchsianNormalGamma {N : ℕ} (γ : Fin N → ℂ) (j : Fin N) : ℂ := γ j / 2 * (γ j / 2 - 1)

/-- The defining formula of `fuchsianNormalGamma`. -/
theorem fuchsianNormalGamma_def {N : ℕ} (γ : Fin N → ℂ) (j : Fin N) :
    fuchsianNormalGamma γ j = γ j / 2 * (γ j / 2 - 1) := rfl

/-- DLMF 31.14.4: the right-hand side coefficient `∑_j (γ̃_j/(z - a_j)² + q̃_j/(z - a_j))` of the
normal form `W'' = (…) W`. -/
@[expose,
  dlmf 31.14.E4]
def fuchsianNormalCoeff {N : ℕ} (a γ q : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j, (fuchsianNormalGamma γ j / (z - a j) ^ 2 + fuchsianNormalQ a γ q j / (z - a j))

/-- The defining formula of `fuchsianNormalCoeff`. -/
theorem fuchsianNormalCoeff_def {N : ℕ} (a γ q : Fin N → ℂ) (z : ℂ) :
    fuchsianNormalCoeff a γ q z =
      ∑ j, (fuchsianNormalGamma γ j / (z - a j) ^ 2 + fuchsianNormalQ a γ q j / (z - a j)) := rfl

/-- The polynomial `∏_j (X - a_j)`. -/
@[expose]
def fuchsianPi {N : ℕ} (a : Fin N → ℂ) : ℂ[X] := ∏ j, (X - C (a j))

/-- The defining formula of `fuchsianPi`. -/
theorem fuchsianPi_def {N : ℕ} (a : Fin N → ℂ) :
    fuchsianPi a = ∏ j, (X - C (a j)) := rfl

/-- The polynomial `∑_j γ_j ∏_{k ≠ j} (X - a_k)`, i.e. `∏_k (X - a_k) · ∑_j γ_j/(X - a_j)`. -/
@[expose]
def fuchsianGammaPoly {N : ℕ} (a γ : Fin N → ℂ) : ℂ[X] :=
  ∑ j, C (γ j) * ∏ k ∈ Finset.univ.erase j, (X - C (a k))

/-- The defining formula of `fuchsianGammaPoly`. -/
theorem fuchsianGammaPoly_def {N : ℕ} (a γ : Fin N → ℂ) :
    fuchsianGammaPoly a γ = ∑ j, C (γ j) * ∏ k ∈ Finset.univ.erase j, (X - C (a k)) := rfl

/-- DLMF 31.15.1 cleared of denominators: the polynomial `S` solves
`w'' + (∑_j γ_j/(z - a_j)) w' + Φ(z)/∏_j (z - a_j) w = 0`, i.e.
`∏(X - a_j) S'' + (∑_j γ_j ∏_{k≠j}(X - a_k)) S' + Φ S = 0`. -/
@[expose,
  dlmf 31.15.E1]
def IsStieltjesEquation {N : ℕ} (a γ : Fin N → ℂ) (Φ S : ℂ[X]) : Prop :=
  fuchsianPi a * derivative (derivative S) + fuchsianGammaPoly a γ * derivative S + Φ * S = 0

/-- `IsStieltjesEquation` holds exactly when its defining condition holds. -/
theorem isStieltjesEquation_iff {N : ℕ} (a γ : Fin N → ℂ) (Φ S : ℂ[X]) :
    IsStieltjesEquation a γ Φ S ↔
      fuchsianPi a * derivative (derivative S) + fuchsianGammaPoly a γ * derivative S + Φ * S = 0 :=
  Iff.rfl

/-- §31.15(i): `V` is a Van Vleck polynomial with Stieltjes polynomial `S` of degree `n`:
`deg V ≤ N - 2`, `deg S = n` and (31.15.1) holds with `Φ = V`. -/
@[expose,
  dlmf 31.15.i]
def IsVanVleckStieltjes {N : ℕ} (a γ : Fin N → ℂ) (n : ℕ) (V S : ℂ[X]) : Prop :=
  V.natDegree ≤ N - 2 ∧ S.natDegree = n ∧ S ≠ 0 ∧ IsStieltjesEquation a γ V S

/-- `IsVanVleckStieltjes` holds exactly when its defining condition holds. -/
theorem isVanVleckStieltjes_iff {N : ℕ} (a γ : Fin N → ℂ) (n : ℕ) (V S : ℂ[X]) :
    IsVanVleckStieltjes a γ n V S ↔
      V.natDegree ≤ N - 2 ∧ S.natDegree = n ∧ S ≠ 0 ∧ IsStieltjesEquation a γ V S := Iff.rfl

/-- DLMF 31.15.4: `G(ζ_1, …, ζ_n) = ∏_k ∏_ℓ (ζ_k - a_ℓ)^{γ_ℓ/2} ∏_{j > k} (ζ_k - ζ_j)`, principal
powers. -/
@[expose,
  dlmf 31.15.E4]
def stieltjesG {N n : ℕ} (a γ : Fin N → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  ∏ k, ((∏ ℓ, (ζ k - a ℓ) ^ (γ ℓ / 2)) * ∏ j ∈ Finset.univ.filter (fun j => k < j), (ζ k - ζ j))

/-- The defining formula of `stieltjesG`. -/
theorem stieltjesG_def {N n : ℕ} (a γ : Fin N → ℂ) (ζ : Fin n → ℂ) :
    stieltjesG a γ ζ =
      ∏ k, ((∏ ℓ, (ζ k - a ℓ) ^ (γ ℓ / 2)) *
        ∏ j ∈ Finset.univ.filter (fun j => k < j), (ζ k - ζ j)) :=
  rfl

/-- The number of zeros of `S` (with multiplicity) in the open real interval `(x, y)`. -/
@[expose]
def rootsIn (S : ℂ[X]) (x y : ℝ) : ℕ :=
  (S.roots.filter fun z => z.im = 0 ∧ x < z.re ∧ z.re < y).card

/-- The defining formula of `rootsIn`. -/
theorem rootsIn_def (S : ℂ[X]) (x y : ℝ) :
    rootsIn S x y = (S.roots.filter fun z => z.im = 0 ∧ x < z.re ∧ z.re < y).card := rfl

/-- §31.15(iii): `S` is a monic Stieltjes polynomial with zero distribution `m`: it has degree
`n = ∑ m_j` with exactly `m_j` zeros in `(a_j, a_{j+1})`, for real increasing `a_j`. -/
@[expose]
def IsStieltjesOfIndex {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) (S : ℂ[X]) : Prop :=
  S.Monic ∧ (∃ V : ℂ[X], IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ))
      (∑ j, m j) V S) ∧
    ∀ j : Fin N, rootsIn S (a j.castSucc) (a j.succ) = m j

/-- `IsStieltjesOfIndex` holds exactly when its defining condition holds. -/
theorem isStieltjesOfIndex_iff {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) (S : ℂ[X]) :
    IsStieltjesOfIndex a γ m S ↔
      S.Monic ∧ (∃ V : ℂ[X], IsVanVleckStieltjes (fun j => (a j : ℂ)) (fun j => (γ j : ℂ))
          (∑ j, m j) V S) ∧
        ∀ j : Fin N, rootsIn S (a j.castSucc) (a j.succ) = m j := Iff.rfl

open Classical in
/-- §31.15(iii): the Stieltjes polynomial `S_𝐦` with `m_j` zeros in `(a_j, a_{j+1})`, defined by
choice when it exists uniquely (DLMF: always, under 31.15.5–31.15.6), and `0` otherwise. -/
@[expose,
  dlmf 31.15.iii]
def stieltjesPoly {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) : ℂ[X] :=
  if h : ∃! S, IsStieltjesOfIndex a γ m S then h.exists.choose else 0

open Classical in
/-- The defining formula of `stieltjesPoly`. -/
theorem stieltjesPoly_def {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) :
    stieltjesPoly a γ m = if h : ∃! S, IsStieltjesOfIndex a γ m S then h.exists.choose else 0 := rfl

/-- DLMF 31.15.10: the box `Q = (a_1, a_2) × ⋯ × (a_{N-1}, a_N)` (here indexed from `0`). -/
@[expose,
  dlmf 31.15.E10]
def stieltjesBox {N : ℕ} (a : Fin (N + 1) → ℝ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun j => Ioo (a j.castSucc) (a j.succ)

/-- The defining formula of `stieltjesBox`. -/
theorem stieltjesBox_def {N : ℕ} (a : Fin (N + 1) → ℝ) :
    stieltjesBox a = Set.univ.pi fun j => Ioo (a j.castSucc) (a j.succ) := rfl

/-- DLMF 31.15.12: the weight
`ρ(z) = ∏_j ∏_k |z_j - a_k|^{γ_k - 1} · ∏_{j<k} (z_k - z_j)` on `Q`. -/
@[expose,
  dlmf 31.15.E12]
def stieltjesWeight {N : ℕ} (a γ : Fin (N + 1) → ℝ) (z : Fin N → ℝ) : ℝ :=
  (∏ j, ∏ k, |z j - a k| ^ (γ k - 1)) *
    ∏ j, ∏ k ∈ Finset.univ.filter (fun k => j < k), (z k - z j)

/-- The defining formula of `stieltjesWeight`. -/
theorem stieltjesWeight_def {N : ℕ} (a γ : Fin (N + 1) → ℝ) (z : Fin N → ℝ) :
    stieltjesWeight a γ z =
      (∏ j, ∏ k, |z j - a k| ^ (γ k - 1)) *
        ∏ j, ∏ k ∈ Finset.univ.filter (fun k => j < k), (z k - z j) := rfl

/-- DLMF 31.15.8: the product `S_𝐦(z_1) ⋯ S_𝐦(z_{N-1})`. -/
@[expose,
  dlmf 31.15.E8]
def stieltjesProduct {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) (z : Fin N → ℝ) : ℂ :=
  ∏ j, (stieltjesPoly a γ m).eval (z j : ℂ)

/-- The defining formula of `stieltjesProduct`. -/
theorem stieltjesProduct_def {N : ℕ} (a γ : Fin (N + 1) → ℝ) (m : Fin N → ℕ) (z : Fin N → ℝ) :
    stieltjesProduct a γ m z = ∏ j, (stieltjesPoly a γ m).eval (z j : ℂ) := rfl

/-- DLMF 31.15.11: the inner product `(f, g)_ρ = ∫_Q f(z) conj(g(z)) ρ(z) dz`. -/
@[expose,
  dlmf 31.15.E11]
def stieltjesInner {N : ℕ} (a γ : Fin (N + 1) → ℝ) (f g : (Fin N → ℝ) → ℂ) : ℂ :=
  ∫ z in stieltjesBox a, f z * (starRingEnd ℂ) (g z) * (stieltjesWeight a γ z : ℂ)

/-- The defining formula of `stieltjesInner`. -/
theorem stieltjesInner_def {N : ℕ} (a γ : Fin (N + 1) → ℝ) (f g : (Fin N → ℝ) → ℂ) :
    stieltjesInner a γ f g =
      ∫ z in stieltjesBox a, f z * (starRingEnd ℂ) (g z) * (stieltjesWeight a γ z : ℂ) := rfl

end DLMF.Heun
