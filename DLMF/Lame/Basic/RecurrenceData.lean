/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Basic.Equations

/-!
# Lamé recurrences, Fourier coefficients, stability and asymptotic data

The coefficients of the three-term recurrences for the Fourier coefficients of Lamé functions
(DLMF §§29.3(iii), 29.6), the continued fractions of DLMF 29.3.10, Fourier coefficients in the
variable `φ`, stability (DLMF §29.9) and the asymptotic parameter `κ` of DLMF 29.7.2.

## Main definitions

* `LameRecurrence`: the eight three-term recurrences of DLMF 29.3.11–29.3.17 and 29.6.11,
  29.6.26, 29.6.41, 29.6.56, with coefficients `LameRecurrence.alpha`, `LameRecurrence.beta`,
  `LameRecurrence.gamma` and the predicate `LameRecurrence.Satisfies`.
* `lameContinuedFractionLeft`, `lameContinuedFractionRight`: the finite continued fractions of DLMF
  29.3.10.
* `Real.lameCosCoeff`, `Real.lameSinCoeff`: the Fourier coefficients of a real function in
  `φ = π/2 - am(x, k)`, defined by the Fourier integrals.
* `Real.IsLameStable`: all real solutions are bounded (DLMF §29.9).
* `lameKappa`: the parameter `κ = k(ν(ν+1))^{1/2}` of DLMF 29.7.2.
* `lameODECoeff`: the coefficients of Lamé's equation in the form of `Complex.linearODEValue`.
-/

public noncomputable section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Set Filter
open scoped Real Topology

open DLMF.EllipticIntegrals.Real

namespace DLMF.Lame

/-! ### Three-term recurrences and continued fractions (§§29.3(iii), 29.6) -/

/-- The eight three-term recurrences of DLMF §§29.3(iii) and 29.6: `A0` (29.3.11–29.3.12, for
`a^{2m}`, coefficients `A_{2p}`), `A1` (29.3.13–29.3.14, `a^{2m+1}`, `A_{2p+1}`), `B1`
(29.3.15–29.3.16, `b^{2m+1}`, `B_{2p+1}`), `B2` (29.3.17, `b^{2m+2}`, `B_{2p+2}`), `C0`
(29.6.11, `a^{2m}`, `C_{2p}`), `C1` (29.6.26, `a^{2m+1}`, `C_{2p+1}`), `D1` (29.6.41,
`b^{2m+1}`, `D_{2p+1}`) and `D2` (29.6.56, `b^{2m+2}`, `D_{2p+2}`). -/
inductive LameRecurrence
  | A0 | A1 | B1 | B2 | C0 | C1 | D1 | D2
  deriving DecidableEq

namespace LameRecurrence

/-- The coefficient `α_p` (DLMF 29.3.11, 29.3.14, 29.3.16, 29.3.17, 29.6.11, 29.6.26, 29.6.41,
29.6.56). -/
@[expose,
  dlmf 29.3.E11, dlmf 29.3.E14, dlmf 29.3.E16, dlmf 29.3.E17, dlmf 29.6.E11, dlmf 29.6.E26,
  dlmf 29.6.E41, dlmf 29.6.E56]
def alpha : LameRecurrence → ℝ → ℝ → ℕ → ℝ
  | A0, ν, k, p =>
      if p = 0 then (ν - 1) * (ν + 2) * k ^ 2 else (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2
  | A1, ν, k, p => (ν - 2 * p - 2) * (ν + 2 * p + 3) * k ^ 2 / 2
  | B1, ν, k, p => (ν - 2 * p - 2) * (ν + 2 * p + 3) * k ^ 2 / 2
  | B2, ν, k, p => (ν - 2 * p - 3) * (ν + 2 * p + 4) * k ^ 2 / 2
  | C0, ν, k, p =>
      if p = 0 then ν * (ν + 1) * k ^ 2 else (ν - 2 * p) * (ν + 2 * p + 1) * k ^ 2 / 2
  | C1, ν, k, p => (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2
  | D1, ν, k, p => (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2
  | D2, ν, k, p => (ν - 2 * p - 2) * (ν + 2 * p + 3) * k ^ 2 / 2

/-- The coefficient `β_p` (DLMF 29.3.12, 29.3.13, 29.3.15, 29.3.17, 29.6.11, 29.6.26, 29.6.41,
29.6.56). -/
@[expose,
  dlmf 29.3.E12, dlmf 29.3.E13, dlmf 29.3.E15, dlmf 29.3.E17, dlmf 29.6.E11, dlmf 29.6.E26,
  dlmf 29.6.E41, dlmf 29.6.E56]
def beta : LameRecurrence → ℝ → ℝ → ℕ → ℝ
  | A0, _, k, p => 4 * p ^ 2 * (2 - k ^ 2)
  | A1, ν, k, p =>
      if p = 0 then 2 - k ^ 2 + ν * (ν + 1) * k ^ 2 / 2 else (2 * p + 1) ^ 2 * (2 - k ^ 2)
  | B1, ν, k, p =>
      if p = 0 then 2 - k ^ 2 - ν * (ν + 1) * k ^ 2 / 2 else (2 * p + 1) ^ 2 * (2 - k ^ 2)
  | B2, _, k, p => (2 * p + 2) ^ 2 * (2 - k ^ 2)
  | C0, _, k, p => 4 * p ^ 2 * (2 - k ^ 2)
  | C1, ν, k, p =>
      if p = 0 then 2 - k ^ 2 + ν * (ν + 1) * k ^ 2 / 2 else (2 * p + 1) ^ 2 * (2 - k ^ 2)
  | D1, ν, k, p =>
      if p = 0 then 2 - k ^ 2 - ν * (ν + 1) * k ^ 2 / 2 else (2 * p + 1) ^ 2 * (2 - k ^ 2)
  | D2, _, k, p => (2 * p + 2) ^ 2 * (2 - k ^ 2)

/-- The coefficient `γ_p` (DLMF 29.3.12, 29.3.14, 29.3.16, 29.3.17, 29.6.11, 29.6.26, 29.6.41,
29.6.56). -/
@[expose,
  dlmf 29.3.E12, dlmf 29.3.E14, dlmf 29.3.E16, dlmf 29.3.E17, dlmf 29.6.E11, dlmf 29.6.E26,
  dlmf 29.6.E41, dlmf 29.6.E56]
def gamma : LameRecurrence → ℝ → ℝ → ℕ → ℝ
  | A0, ν, k, p => (ν - 2 * p + 2) * (ν + 2 * p - 1) * k ^ 2 / 2
  | A1, ν, k, p => (ν - 2 * p + 1) * (ν + 2 * p) * k ^ 2 / 2
  | B1, ν, k, p => (ν - 2 * p + 1) * (ν + 2 * p) * k ^ 2 / 2
  | B2, ν, k, p => (ν - 2 * p) * (ν + 2 * p + 1) * k ^ 2 / 2
  | C0, ν, k, p => (ν - 2 * p + 1) * (ν + 2 * p) * k ^ 2 / 2
  | C1, ν, k, p => (ν - 2 * p) * (ν + 2 * p + 1) * k ^ 2 / 2
  | D1, ν, k, p => (ν - 2 * p) * (ν + 2 * p + 1) * k ^ 2 / 2
  | D2, ν, k, p => (ν - 2 * p - 1) * (ν + 2 * p + 2) * k ^ 2 / 2

/-- `c` satisfies the three-term recurrence `r` with eigenparameter `H` (DLMF 29.6.3–29.6.4 and
their analogues): `(β₀ - H)c₀ + α₀c₁ = 0` and
`γ_p c_{p-1} + (β_p - H)c_p + α_p c_{p+1} = 0` for `p ≥ 1`. The index `p` of `c` is the
position in the coefficient list (`c p = A_{2p}`, `A_{2p+1}`, `B_{2p+2}`, …). -/
@[expose]
def Satisfies (r : LameRecurrence) (ν k H : ℝ) (c : ℕ → ℝ) : Prop :=
  (r.beta ν k 0 - H) * c 0 + r.alpha ν k 0 * c 1 = 0 ∧
    ∀ p : ℕ, r.gamma ν k (p + 1) * c p + (r.beta ν k (p + 1) - H) * c (p + 1) +
      r.alpha ν k (p + 1) * c (p + 2) = 0

/-- `Satisfies` holds exactly when its defining condition holds. -/
theorem satisfies_iff (r : LameRecurrence) (ν k H : ℝ) (c : ℕ → ℝ) :
    Satisfies r ν k H c ↔
      (r.beta ν k 0 - H) * c 0 + r.alpha ν k 0 * c 1 = 0 ∧
        ∀ p : ℕ, r.gamma ν k (p + 1) * c p + (r.beta ν k (p + 1) - H) * c (p + 1) +
          r.alpha ν k (p + 1) * c (p + 2) = 0 := Iff.rfl

end LameRecurrence

/-- The left side of the continued-fraction equation 29.3.10 (finite):
`β_p - H - α_{p-1}γ_p/(β_{p-1} - H - ⋯ - α₀γ₁/(β₀ - H))`. -/
@[expose,
  dlmf 29.3.E10]
def lameContinuedFractionLeft (r : LameRecurrence) (ν k H : ℝ) : ℕ → ℝ
  | 0 => r.beta ν k 0 - H
  | p + 1 => r.beta ν k (p + 1) - H - r.alpha ν k p * r.gamma ν k (p + 1) /
               lameContinuedFractionLeft r ν k H p

/-- The truncation at depth `d` of the right side of 29.3.10:
`α_pγ_{p+1}/(β_{p+1} - H - α_{p+1}γ_{p+2}/(β_{p+2} - H - ⋯))` with `d` partial denominators. -/
@[expose,
  dlmf 29.3.E10]
def lameContinuedFractionRight (r : LameRecurrence) (ν k H : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | p, d + 1 => r.alpha ν k p * r.gamma ν k (p + 1) /
      (r.beta ν k (p + 1) - H - lameContinuedFractionRight r ν k H (p + 1) d)

/-! ### Fourier coefficients (§29.6) -/

/-- The cosine Fourier coefficient of a real function `w` in the variable `φ = π/2 - am(x, k)`
of 29.2.5, `(4/π) ∫₀^K w(x) cos(jφ(x)) ρ(x) dx` with `ρ = dn(x, k)` (`weighted`; this is
`(4/π) ∫₀^{π/2} w cos(jφ) dφ`, giving `A_j` in 29.6.1 and 29.6.16) or `ρ = 1` (giving `C_j` in
29.6.8 and 29.6.23, where `w/dn` is expanded). -/
@[expose]
def Real.lameCosCoeff (w : ℝ → ℝ) (k : ℝ) (weighted : Bool) (j : ℕ) : ℝ :=
  4 / π * ∫ x in (0 : ℝ)..completeEllipticKOfParameter (k ^ 2),
    w x * Real.cos (j * Real.lamePhi x k) *
        (if weighted then Real.jacobiDnOfParameter x (k ^ 2) else 1)

/-- The defining formula of `Real.lameCosCoeff`. -/
theorem Real.lameCosCoeff_def (w : ℝ → ℝ) (k : ℝ) (weighted : Bool) (j : ℕ) :
    Real.lameCosCoeff w k weighted j =
      4 / π * ∫ x in (0 : ℝ)..completeEllipticKOfParameter (k ^ 2),
        w x * Real.cos (j * Real.lamePhi x k) *
            (if weighted then Real.jacobiDnOfParameter x (k ^ 2) else 1) := rfl

/-- The sine Fourier coefficient `(4/π) ∫₀^K w(x) sin(jφ(x)) ρ(x) dx` (`ρ = dn` if `weighted`,
giving `B_j` in 29.6.31 and 29.6.46; `ρ = 1` giving `D_j` in 29.6.38 and 29.6.53). -/
@[expose]
def Real.lameSinCoeff (w : ℝ → ℝ) (k : ℝ) (weighted : Bool) (j : ℕ) : ℝ :=
  4 / π * ∫ x in (0 : ℝ)..completeEllipticKOfParameter (k ^ 2),
    w x * Real.sin (j * Real.lamePhi x k) *
        (if weighted then Real.jacobiDnOfParameter x (k ^ 2) else 1)

/-- The defining formula of `Real.lameSinCoeff`. -/
theorem Real.lameSinCoeff_def (w : ℝ → ℝ) (k : ℝ) (weighted : Bool) (j : ℕ) :
    Real.lameSinCoeff w k weighted j =
      4 / π * ∫ x in (0 : ℝ)..completeEllipticKOfParameter (k ^ 2),
        w x * Real.sin (j * Real.lamePhi x k) *
            (if weighted then Real.jacobiDnOfParameter x (k ^ 2) else 1) := rfl

/-! ### Stability (§29.9) -/

/-- Lamé's equation 29.2.1 with parameters `k, h, ν` is stable if all its real solutions are
bounded on `ℝ` (DLMF §29.9). -/
@[expose,
  dlmf 29.9]
def Real.IsLameStable (h ν k : ℝ) : Prop :=
  ∀ w : ℝ → ℝ, Real.IsLameSolution h ν k w → ∃ C, ∀ x, |w x| ≤ C

/-- `Real.IsLameStable` holds exactly when its defining condition holds. -/
theorem Real.isLameStable_iff (h ν k : ℝ) :
    Real.IsLameStable h ν k ↔
      ∀ w : ℝ → ℝ, Real.IsLameSolution h ν k w → ∃ C, ∀ x, |w x| ≤ C := Iff.rfl

/-! ### Asymptotic coefficients (§29.7(i)) -/

/-- `κ = k(ν(ν+1))^{1/2}` (DLMF 29.7.2). -/
@[expose,
  dlmf 29.7.E2]
def lameKappa (ν k : ℝ) : ℝ := k * Real.sqrt (ν * (ν + 1))

/-- The defining formula of `lameKappa`. -/
theorem lameKappa_def (ν k : ℝ) :
    lameKappa ν k = k * Real.sqrt (ν * (ν + 1)) := rfl

/-- The coefficients of Lamé's equation 29.2.1 in the form of `Complex.linearODEValue`
(index `0`: coefficient of `w`, index `1`: coefficient of `w'`). -/
@[expose]
def lameODECoeff (h ν k : ℂ) : Fin 2 → ℂ → ℂ :=
  ![fun z => h - ν * (ν + 1) * k ^ 2 * jacobiSn z k ^ 2, fun _ => 0]

/-- The defining formula of `lameODECoeff`. -/
theorem lameODECoeff_def (h ν k : ℂ) :
    lameODECoeff h ν k = ![fun z => h - ν * (ν + 1) * k ^ 2 * jacobiSn z k ^ 2, fun _ => 0] := rfl

end DLMF.Lame
