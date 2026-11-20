/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Legendre
public import DLMF.EllipticIntegrals.LegendreIdentities
public import DLMF.EllipticIntegrals.Symmetric
public import DLMF.EllipticIntegrals.Inequalities
public import DLMF.JacobiElliptic.Related
import DLMF.EllipticIntegrals.LegendrePrincipalValue
import DLMF.EllipticIntegrals.LegendreThirdKindAddition
import DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAddition

/-!
# Addition theorems for Legendre's integrals

This file proves the addition and duplication theorems for Legendre's elliptic integrals of the
first, second and third kinds (DLMF §19.11), for real modulus `k` with `k² < 1` and real
amplitudes, the setting of DLMF's qualifications in §19.11(i). The Legendre integrals are the
complex DLMF integrals `incompleteEllipticF`, `incompleteEllipticE`, `incompleteEllipticPi` (and
`completeEllipticK`, `completeEllipticE`, `completeEllipticPi`) at real arguments; `R_C` is
`symmetricEllipticRC`.

## Main definitions

* `ellDeltaReal`: `Δ(θ) = √(1 - k² sin²θ)`.
* `additionSin`, `additionCos`: `sin ψ` and `cos ψ` for the addition of `θ` and `φ`
  (DLMF 19.11.3–19.11.4).
* `duplicationSin`, `duplicationCos`: `sin ψ` and `cos ψ` for the duplication of `θ`
  (DLMF 19.11.14–19.11.15).

## Main results

* `addition_sin_sq_add_cos_sq`, `addition_tan_half`: consistency of DLMF 19.11.3–19.11.4.
* `incompleteEllipticF_add`, `incompleteEllipticE_add`: DLMF 19.11.1 and 19.11.2.
* `incompleteEllipticPi_add`: DLMF 19.11.5–19.11.6.
* `symmetricEllipticRC_addition_eq_arctan`: DLMF 19.11.6_5.
* `incompleteEllipticF_eq_completeEllipticK_sub`, `incompleteEllipticE_eq_completeEllipticE_sub`,
  `incompleteEllipticPi_eq_completeEllipticPi_sub`: the complete-integral cases DLMF
  19.11.7–19.11.11.
* `incompleteEllipticF_duplication`, `incompleteEllipticE_duplication`,
  `incompleteEllipticPi_duplication`: the duplication formulas DLMF 19.11.12–19.11.13 and
  19.11.16–19.11.17.
* `duplication_half_angle`, `duplication_half_angle'`: the remaining formulas of DLMF 19.11.15.

## Implementation notes

DLMF defines `ψ` by `sin ψ` (19.11.3) and lists `cos ψ` (19.11.4) as a further property. For
`θ, φ ∈ [0, π/2]` both formulas are needed to fix `ψ ∈ [0, π]`, since the sine alone does not
distinguish `ψ` from `π - ψ`; the theorems take `ψ ∈ [0, π]` with both `sin ψ` and `cos ψ` given,
and `addition_sin_sq_add_cos_sq` shows that such a `ψ` exists. Likewise for the duplication
formulas, with (19.11.14) and the first formula of (19.11.15).

DLMF warns that "care has to be taken with the multivalued functions in (19.11.5)". With DLMF's
principal `R_C` (Cauchy principal value for a negative second argument) the formula (19.11.5)
holds numerically (mpmath, 3000 random samples) exactly when `α² < 1` and
`α² (1 - cos θ cos φ cos ψ) < 1`, the region of (19.11.6_5), and fails outside it. The theorems
are stated on this region, with `θ, φ ∈ (0, π/2)` so that the cosecants are finite. The
duplication formula (19.11.16) is the case `φ = θ`, with the condition
`α² (1 - cos²θ cos ψ) < 1`; (19.11.10) holds for all real `α² < 1`. In (19.11.6_5) DLMF allows
`α² = k²`, where `δ = 0` and the right side is a limit; the theorem assumes `k² < α²`.

## References

* NIST DLMF §19.11.
-/

public noncomputable section

open Complex Set
open scoped Real

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-- `Δ(θ) = √(1 - k² sin²θ)` (DLMF 19.11.3), real. -/
@[expose]
def ellDeltaReal (k θ : ℝ) : ℝ := Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- The right side of (19.11.3): `sin ψ` for the addition of `θ` and `φ`. -/
@[expose]
def additionSin (k θ φ : ℝ) : ℝ :=
  (Real.sin θ * Real.cos φ * ellDeltaReal k φ + Real.sin φ * Real.cos θ * ellDeltaReal k θ) /
    (1 - k ^ 2 * Real.sin θ ^ 2 * Real.sin φ ^ 2)

/-- The right side of the first formula (19.11.4): `cos ψ` for the addition of `θ` and `φ`. -/
@[expose]
def additionCos (k θ φ : ℝ) : ℝ :=
  (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * ellDeltaReal k θ * ellDeltaReal k φ) /
    (1 - k ^ 2 * Real.sin θ ^ 2 * Real.sin φ ^ 2)

/-! ### §19.11(i) General formulas -/

/-- DLMF 19.11.3–19.11.4 (consistency): `sin²ψ + cos²ψ = 1` for the expressions (19.11.3) and
(19.11.4), real `k² < 1`, all real `θ, φ`; hence an amplitude `ψ` with these sine and cosine
exists. -/
@[dlmf 19.11.E3, dlmf 19.11.E4]
theorem addition_sin_sq_add_cos_sq {k : ℝ} (hk : k ^ 2 < 1) (θ φ : ℝ) :
    additionSin k θ φ ^ 2 + additionCos k θ φ ^ 2 = 1 := by
  set a := Real.sin θ
  set b := Real.cos θ
  set c := Real.sin φ
  set d := Real.cos φ
  set P := ellDeltaReal k θ
  set Q := ellDeltaReal k φ
  have hP : P ^ 2 = 1 - k ^ 2 * a ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ])
  have hQ : Q ^ 2 = 1 - k ^ 2 * c ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one φ])
  have hab : a ^ 2 + b ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcd : c ^ 2 + d ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have ha1 : a ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hc1 : c ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hac : a ^ 2 * c ^ 2 ≤ 1 := by
    calc a ^ 2 * c ^ 2 ≤ 1 * 1 := mul_le_mul ha1 hc1 (sq_nonneg c) zero_le_one
      _ = 1 := by ring
  have hD : 1 - k ^ 2 * a ^ 2 * c ^ 2 ≠ 0 := by
    have : k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 := by
      calc k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left hac (sq_nonneg k)
        _ = k ^ 2 := by ring
    intro h; nlinarith
  unfold additionSin additionCos
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD)]
  linear_combination (Q ^ 2 * a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) * hP +
    (-a ^ 4 * c ^ 2 * k ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2) * hQ +
    (-a ^ 2 * c ^ 2 * k ^ 2 + c ^ 2 + d ^ 2) * hab + (-a ^ 2 * c ^ 2 * k ^ 2 + 1) * hcd

/-- DLMF 19.11.4, second formula: `tan(ψ/2) = ((sin θ) Δ(φ) + (sin φ) Δ(θ))/(cos θ + cos φ)`,
for an amplitude `ψ` with `sin ψ`, `cos ψ` given by (19.11.3), (19.11.4); real `k² < 1`,
`cos θ + cos φ ≠ 0`. -/
@[dlmf 19.11.E4]
theorem addition_tan_half {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hs : Real.sin ψ = additionSin k θ φ)
    (hc : Real.cos ψ = additionCos k θ φ) (hθφ : Real.cos θ + Real.cos φ ≠ 0) :
    Real.tan (ψ / 2) =
      (Real.sin θ * ellDeltaReal k φ + Real.sin φ * ellDeltaReal k θ) /
        (Real.cos θ + Real.cos φ) := by
  have htan : Real.tan (ψ / 2) = Real.sin ψ / (1 + Real.cos ψ) := by
    obtain ⟨u, rfl⟩ : ∃ u, ψ = 2 * u := ⟨ψ / 2, by ring⟩
    rw [show 2 * u / 2 = u by ring, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    by_cases hc0 : Real.cos u = 0
    · simp [hc0]
    · field_simp
      ring
  rw [htan, hs, hc]
  unfold additionSin additionCos
  set a := Real.sin θ
  set b := Real.cos θ
  set c := Real.sin φ
  set d := Real.cos φ
  set P := ellDeltaReal k θ
  set Q := ellDeltaReal k φ
  have hP : P ^ 2 = 1 - k ^ 2 * a ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ])
  have hQ : Q ^ 2 = 1 - k ^ 2 * c ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one φ])
  have hab : a ^ 2 + b ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcd : c ^ 2 + d ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have ha1 : a ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hc1 : c ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hac : a ^ 2 * c ^ 2 ≤ 1 := by
    calc a ^ 2 * c ^ 2 ≤ 1 * 1 := mul_le_mul ha1 hc1 (sq_nonneg c) zero_le_one
      _ = 1 := by ring
  have hD : 1 - k ^ 2 * a ^ 2 * c ^ 2 ≠ 0 := by
    have : k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 := by
      calc k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left hac (sq_nonneg k)
        _ = k ^ 2 := by ring
    intro h; nlinarith
  rw [show 1 + (b * d - a * c * P * Q) / (1 - k ^ 2 * a ^ 2 * c ^ 2) =
      (1 - k ^ 2 * a ^ 2 * c ^ 2 + (b * d - a * c * P * Q)) / (1 - k ^ 2 * a ^ 2 * c ^ 2) by
    rw [add_div, div_self hD], div_div_div_cancel_right₀ hD]
  by_cases h0 : 1 - k ^ 2 * a ^ 2 * c ^ 2 + (b * d - a * c * P * Q) = 0
  · have key : ((a * Q + c * P) * (b + d)) ^ 2 + (a ^ 2 - c ^ 2) ^ 2 = 0 := by
      linear_combination
        (4 * Q ^ 2 * a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 + 2 * b * c ^ 2 * d + c ^ 2 * d ^ 2) * hP +
        (-4 * a ^ 4 * c ^ 2 * k ^ 2 + a ^ 2 * b ^ 2 + 2 * a ^ 2 * b * d + 4 * a ^ 2 * c ^ 2 +
          a ^ 2 * d ^ 2) * hQ +
        (2 * P * Q * a * c - 2 * a ^ 2 * c ^ 2 * k ^ 2 + a ^ 2 + c ^ 2) * hab +
        (2 * P * Q * a * c - 2 * a ^ 2 * c ^ 2 * k ^ 2 + a ^ 2 + c ^ 2) * hcd +
        (4 * P * Q * a * c - 4 * a ^ 2 * c ^ 2 * k ^ 2 + 2 * a ^ 2 + 2 * c ^ 2) * h0
    have hsq : ((a * Q + c * P) * (b + d)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((a * Q + c * P) * (b + d)), sq_nonneg (a ^ 2 - c ^ 2)]
    have hN : a * Q + c * P = 0 := by
      rcases mul_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hsq) with h | h
      · exact h
      · exact absurd h hθφ
    rw [h0, hN, div_zero, zero_div]
  · rw [div_eq_div_iff h0 hθφ]
    linear_combination (Q * a * c ^ 2) * hP + (P * a ^ 2 * c) * hQ + (P * c) * hab + (Q * a) * hcd

open DLMF.Elliptic in
/-- For `θ, φ ∈ [0, π/2]` and `ψ ∈ [0, π]` with `cos ψ` given by (19.11.4),
`am(F(θ) + F(φ)) = ψ`: the cosine addition formula for `cn` (DLMF 22.8.2). -/
private lemma jacobiAmOfParameter_add_eq_of_additionCos {k θ φ ψ : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Icc 0 (π / 2)) (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π)
    (hc : Real.cos ψ = additionCos k θ φ) :
    Real.jacobiAmOfParameter
        (Real.incompleteEllipticFOfParameter θ (k ^ 2) +
        Real.incompleteEllipticFOfParameter φ (k ^ 2)) (k ^ 2) = ψ := by
  set m := k ^ 2 with hmdef
  have hm : m < 1 := hk
  have hF := Real.strictMono_incompleteEllipticFOfParameter hm
  set u := Real.incompleteEllipticFOfParameter θ m
  set v := Real.incompleteEllipticFOfParameter φ m
  have hF0 : Real.incompleteEllipticFOfParameter 0 m = 0 := by
      simp [Real.incompleteEllipticFOfParameter]
  have hu0 : 0 ≤ u := hF0 ▸ hF.monotone hθ.1
  have hv0 : 0 ≤ v := hF0 ▸ hF.monotone hφ.1
  have huK : u ≤ Real.completeEllipticKOfParameter m :=
      Real.incompleteEllipticFOfParameter_pi_div_two m ▸ hF.monotone hθ.2
  have hvK : v ≤ Real.completeEllipticKOfParameter m :=
      Real.incompleteEllipticFOfParameter_pi_div_two m ▸ hF.monotone hφ.2
  have hamle : ∀ a b : ℝ, a ≤ b → Real.jacobiAmOfParameter a m ≤ Real.jacobiAmOfParameter b m := by
    intro a b hab
    rw [← hF.le_iff_le, Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hm,
        Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hm]
    exact hab
  have h1 : 0 ≤ Real.jacobiAmOfParameter (u + v) m := by
    have := hamle 0 (u + v) (by linarith)
    rwa [Real.jacobiAmOfParameter_zero hm] at this
  have h2 : Real.jacobiAmOfParameter (u + v) m ≤ π := by
    have := hamle (u + v) (0 + 2 * Real.completeEllipticKOfParameter m) (by linarith)
    rwa [Real.jacobiAmOfParameter_add_two_completeEllipticKOfParameter hm,
        Real.jacobiAmOfParameter_zero hm, zero_add] at this
  have hamu : Real.jacobiAmOfParameter u m = θ :=
      Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm θ
  have hamv : Real.jacobiAmOfParameter v m = φ :=
      Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm φ
  have hcos : Real.cos (Real.jacobiAmOfParameter (u + v) m) = additionCos k θ φ := by
    have := Real.jacobiCnOfParameter_add hm u v
    simp only [Real.jacobiCnOfParameter, Real.jacobiSnOfParameter, Real.jacobiDnOfParameter,
        hamu, hamv] at this
    rw [this, additionCos, ellDeltaReal, ellDeltaReal, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact Real.injOn_cos ⟨h1, h2⟩ hψ (hcos.trans hc.symm)

/-- DLMF 19.11.1: `F(θ, k) + F(φ, k) = F(ψ, k)` for real `k² < 1`, `θ, φ ∈ [0, π/2]`, with `ψ ∈
[0, π]` given by (19.11.3) and (19.11.4).
Stronger than DLMF, which additionally assumes `Real.sin ψ =
DLMF.EllipticIntegrals.additionSin k θ φ`. -/
@[dlmf 19.11.E1 "stronger than DLMF: redundant hypotheses omitted",
  dlmf 19.11.E3 "stronger than DLMF: redundant hypotheses omitted"]
theorem incompleteEllipticF_add' {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π)
    (hc : Real.cos ψ = additionCos k θ φ) :
    incompleteEllipticF θ k + incompleteEllipticF φ k = incompleteEllipticF ψ k := by
  have hk' : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [incompleteEllipticF_eq_ofReal hk' hk.le, incompleteEllipticF_eq_ofReal hk' hk.le,
    incompleteEllipticF_eq_ofReal hk' hk.le,
        ← jacobiAmOfParameter_add_eq_of_additionCos hk hθ hφ hψ hc,
    DLMF.Elliptic.Real.incompleteEllipticFOfParameter_jacobiAmOfParameter hk]
  push_cast; rfl

set_option linter.unusedVariables false in
/-- DLMF 19.11.1: `F(θ, k) + F(φ, k) = F(ψ, k)` for real `k² < 1`, `θ, φ ∈ [0, π/2]`, with
`ψ ∈ [0, π]` given by (19.11.3) and (19.11.4). -/
@[dlmf 19.11.E1, dlmf 19.11.E3]
theorem incompleteEllipticF_add {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = additionSin k θ φ)
    (hc : Real.cos ψ = additionCos k θ φ) :
    incompleteEllipticF θ k + incompleteEllipticF φ k = incompleteEllipticF ψ k := by
  exact incompleteEllipticF_add' (k := k) (θ := θ) (φ := φ) (ψ := ψ) (hk := hk) (hθ := hθ) (hφ :=
    hφ) (hψ := hψ) (hc := hc)

/-- DLMF 19.11.2: `E(θ, k) + E(φ, k) = E(ψ, k) + k² sin θ sin φ sin ψ`, hypotheses as in
(19.11.1).
Stronger than DLMF, which additionally assumes `Real.sin ψ =
DLMF.EllipticIntegrals.additionSin k θ φ`. -/
@[dlmf 19.11.E2 "stronger than DLMF: redundant hypotheses omitted",
  dlmf 19.11.E3 "stronger than DLMF: redundant hypotheses omitted"]
theorem incompleteEllipticE_add' {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π)
    (hc : Real.cos ψ = additionCos k θ φ) :
    incompleteEllipticE θ k + incompleteEllipticE φ k =
      incompleteEllipticE ψ k + k ^ 2 * Real.sin θ * Real.sin φ * Real.sin ψ := by
  have hk' : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hA := jacobiAmOfParameter_add_eq_of_additionCos hk hθ hφ hψ hc
  have hm : k ^ 2 < 1 := hk
  have H := DLMF.JacobiElliptic.Real.jacobiEpsilon_add hm
    (DLMF.Elliptic.Real.incompleteEllipticFOfParameter θ (k ^ 2))
        (DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ (k ^ 2))
  rw [← DLMF.JacobiElliptic.Real.incompleteEllipticEOfParameter_jacobiAmOfParameter hm,
    ← DLMF.JacobiElliptic.Real.incompleteEllipticEOfParameter_jacobiAmOfParameter hm,
    ← DLMF.JacobiElliptic.Real.incompleteEllipticEOfParameter_jacobiAmOfParameter hm, hA,
    DLMF.Elliptic.Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm,
        DLMF.Elliptic.Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm] at H
  simp only [DLMF.Elliptic.Real.jacobiSnOfParameter, hA,
      DLMF.Elliptic.Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hm] at H
  rw [incompleteEllipticE_eq_ofReal hk' hk.le, incompleteEllipticE_eq_ofReal hk' hk.le,
    incompleteEllipticE_eq_ofReal hk' hk.le, H]
  push_cast; ring

set_option linter.unusedVariables false in
/-- DLMF 19.11.2: `E(θ, k) + E(φ, k) = E(ψ, k) + k² sin θ sin φ sin ψ`, hypotheses as in
(19.11.1). -/
@[dlmf 19.11.E2, dlmf 19.11.E3]
theorem incompleteEllipticE_add {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = additionSin k θ φ)
    (hc : Real.cos ψ = additionCos k θ φ) :
    incompleteEllipticE θ k + incompleteEllipticE φ k =
      incompleteEllipticE ψ k + k ^ 2 * Real.sin θ * Real.sin φ * Real.sin ψ := by
  exact incompleteEllipticE_add' (k := k) (θ := θ) (φ := φ) (ψ := ψ) (hk := hk) (hθ := hθ) (hφ :=
    hφ) (hψ := hψ) (hc := hc)

open DLMF.Elliptic in
set_option linter.unusedVariables false in
/-- DLMF 19.11.5–19.11.6: `Π(θ, α², k) + Π(φ, α², k) = Π(ψ, α², k) - α² R_C(γ - δ, γ)` with
`γ = (csc²θ - α²)(csc²φ - α²)(csc²ψ - α²)`, `δ = α²(1 - α²)(α² - k²)`; real `k² < 1`,
`θ, φ ∈ (0, π/2)`, `ψ` as in (19.11.1), on the branch region `α² < 1`,
`α²(1 - cos θ cos φ cos ψ) < 1` (see the module docstring). -/
@[dlmf 19.11.E5, dlmf 19.11.E6]
theorem incompleteEllipticPi_add {k θ φ ψ α2 : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Ioo 0 (π / 2))
    (hφ : φ ∈ Ioo 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = additionSin k θ φ)
    (hc : Real.cos ψ = additionCos k θ φ) (hα : α2 < 1)
    (hαψ : α2 * (1 - Real.cos θ * Real.cos φ * Real.cos ψ) < 1) :
    let γ := (1 / Real.sin θ ^ 2 - α2) * (1 / Real.sin φ ^ 2 - α2) * (1 / Real.sin ψ ^ 2 - α2)
    let δ := α2 * (1 - α2) * (α2 - k ^ 2)
    incompleteEllipticPi θ α2 k + incompleteEllipticPi φ α2 k =
      incompleteEllipticPi ψ α2 k - α2 * symmetricEllipticRC ((γ - δ : ℝ) : ℂ) ((γ : ℝ) : ℂ) := by
  let m := k ^ 2
  let u := Real.incompleteEllipticFOfParameter θ m
  let v := Real.incompleteEllipticFOfParameter φ m
  let K := Real.completeEllipticKOfParameter m
  have hF := Real.strictMono_incompleteEllipticFOfParameter hk
  have hF0 : Real.incompleteEllipticFOfParameter 0 m = 0 := by
    simp only [Real.incompleteEllipticFOfParameter, intervalIntegral.integral_same]
  have hu : u ∈ Ioo 0 K := by
    constructor
    · rw [← hF0]
      exact hF hθ.1
    · rw [show K = Real.incompleteEllipticFOfParameter (π / 2) m from
        (Real.incompleteEllipticFOfParameter_pi_div_two m).symm]
      exact hF hθ.2
  have hv : v ∈ Ioo 0 K := by
    constructor
    · rw [← hF0]
      exact hF hφ.1
    · rw [show K = Real.incompleteEllipticFOfParameter (π / 2) m from
        (Real.incompleteEllipticFOfParameter_pi_div_two m).symm]
      exact hF hφ.2
  have hAm₁ : Real.jacobiAmOfParameter u m = θ :=
    Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hk θ
  have hAm₂ : Real.jacobiAmOfParameter v m = φ :=
    Real.jacobiAmOfParameter_incompleteEllipticFOfParameter hk φ
  have hAm₃ : Real.jacobiAmOfParameter (u + v) m = ψ :=
    jacobiAmOfParameter_add_eq_of_additionCos hk
      ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hψ hc
  have hbranch : 0 < 1 - α2 * (1 - Real.jacobiCnOfParameter u m * Real.jacobiCnOfParameter v m *
      Real.jacobiCnOfParameter (u + v) m) := by
    simp only [Real.jacobiCnOfParameter, hAm₁, hAm₂, hAm₃]
    exact sub_pos.mpr hαψ
  have H := incompleteEllipticPiOfParameter_comp_jacobiAmOfParameter_add (m := m)
    (sq_nonneg k) hk hα hu hv hbranch
  dsimp only at H ⊢
  simp only [Real.jacobiSnOfParameter, hAm₁, hAm₂, hAm₃] at H
  have hk' : (k : ℂ) ^ 2 = (m : ℂ) := by simp only [m, ofReal_pow]
  rw [incompleteEllipticPi_eq_ofReal hk' hk.le hα,
    incompleteEllipticPi_eq_ofReal hk' hk.le hα, incompleteEllipticPi_eq_ofReal hk' hk.le hα]
  exact H

/-- The symmetric relations of the addition theorem: with `A = sin²θ`, `B = sin²φ`,
`C = sin²ψ` and `p = cos θ cos φ cos ψ`, `A + B + C - k²ABC = 2(1 - p)` and
`AB + BC + CA - (1 + k²)ABC = (1 - p)²`. -/
private lemma addition_symmetric_relations {k : ℝ} (hk : k ^ 2 < 1) (θ φ : ℝ) :
    let A := Real.sin θ ^ 2
    let B := Real.sin φ ^ 2
    let C := additionSin k θ φ ^ 2
    let p := Real.cos θ * Real.cos φ * additionCos k θ φ
    A + B + C - k ^ 2 * A * B * C = 2 * (1 - p) ∧
      A * B + B * C + C * A - (1 + k ^ 2) * A * B * C = (1 - p) ^ 2 := by
  intro A B C p
  simp only [A, B, C, p, additionSin, additionCos]
  set a := Real.sin θ
  set b := Real.cos θ
  set c := Real.sin φ
  set d := Real.cos φ
  set P := ellDeltaReal k θ
  set Q := ellDeltaReal k φ
  have hP : P ^ 2 = 1 - k ^ 2 * a ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ])
  have hQ : Q ^ 2 = 1 - k ^ 2 * c ^ 2 := Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one φ])
  have hab : b ^ 2 + a ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have hcd : d ^ 2 + c ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have ha1 : a ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hc1 : c ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hac : a ^ 2 * c ^ 2 ≤ 1 := by
    calc a ^ 2 * c ^ 2 ≤ 1 * 1 := mul_le_mul ha1 hc1 (sq_nonneg c) zero_le_one
      _ = 1 := by ring
  have hD : 1 - k ^ 2 * a ^ 2 * c ^ 2 ≠ 0 := by
    have : k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 := by
      calc k ^ 2 * (a ^ 2 * c ^ 2) ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left hac (sq_nonneg k)
        _ = k ^ 2 := by ring
    intro h; nlinarith
  have hab' : b ^ 2 + a ^ 2 - 1 = 0 := by linarith
  have hcd' : d ^ 2 + c ^ 2 - 1 = 0 := by linarith
  have hP' : P ^ 2 - (1 - k ^ 2 * a ^ 2) = 0 := by linarith
  have hQ' : Q ^ 2 - (1 - k ^ 2 * c ^ 2) = 0 := by linarith
  have I1 : (a ^ 2 + c ^ 2) * (1 - k ^ 2 * a ^ 2 * c ^ 2) + (a * d * Q + c * b * P) ^ 2 -
      (2 * (1 - k ^ 2 * a ^ 2 * c ^ 2) - 2 * b * d * (b * d - a * c * P * Q)) = 0 := by
    linear_combination (P^2*c^2 + 2*d^2) * hab' + (Q^2*a^2 - 2*a^2 + 2) * hcd' +
      (-a^2*c^2 + c^2) * hP' + (-a^2*c^2 + a^2) * hQ'
  have I2 : a ^ 2 * c ^ 2 * (1 - k ^ 2 * a ^ 2 * c ^ 2) ^ 2 + (a * d * Q + c * b * P) ^ 2 *
      (a ^ 2 + c ^ 2 - (1 + k ^ 2) * a ^ 2 * c ^ 2) -
      ((1 - k ^ 2 * a ^ 2 * c ^ 2) - b * d * (b * d - a * c * P * Q)) ^ 2 = 0 := by
    linear_combination (-P^2*Q^2*a^2*c^2*d^2 - P^2*a^2*c^4*k^2 - P^2*a^2*c^4 + P^2*a^2*c^2 +
        P^2*c^4 + 2*P*Q*a*b*c*d^3 - 2*a^2*c^2*d^2*k^2 + a^2*d^4 - b^2*d^4 - d^4 + 2*d^2) * hab' +
      (P^2*Q^2*a^4*c^2 - P^2*Q^2*a^2*c^2 - 2*P*Q*a^3*b*c*d + 2*P*Q*a*b*c*d - Q^2*a^4*c^2*k^2 -
        Q^2*a^4*c^2 + Q^2*a^4 + Q^2*a^2*c^2 + 2*a^4*c^2*k^2 + a^4*c^2 - a^4*d^2 - a^4 -
        2*a^2*c^2*k^2 - 2*a^2*c^2 + 2*a^2*d^2 + c^2 - d^2 + 1) * hcd' +
      (-Q^2*a^4*c^4 + Q^2*a^4*c^2 + Q^2*a^2*c^4 - Q^2*a^2*c^2 + a^4*c^4*k^2 + a^4*c^4 -
        a^4*c^2 - a^2*c^4*k^2 - 2*a^2*c^4 + a^2*c^2 + c^4) * hP' +
      (a^6*c^4*k^2 - a^6*c^2*k^2 - a^4*c^2 + a^4) * hQ'
  generalize hden : 1 - k ^ 2 * a ^ 2 * c ^ 2 = den at hD I1 I2 ⊢
  constructor
  · field_simp
    linear_combination den * I1 + (a * d * Q + c * b * P) ^ 2 * hden
  · field_simp
    linear_combination I2


/-- DLMF 19.11.6_5: for `θ, φ ∈ (0, π/2)`, `ψ` as in (19.11.1), and `k² < α² < min(1, (1 - cos θ
cos φ cos ψ)⁻¹)`, `R_C(γ - δ, γ) = -δ^{-1/2} arctan(√δ sin θ sin φ sin ψ / (α² - 1 - α² cos θ
cos φ cos ψ))`. (DLMF allows `k² = α²`, where `δ = 0` and the right side is a limit; here `k²
< α²`.)
Stronger than DLMF, which additionally assumes `ψ ∈ Set.Icc 0 Real.pi`. -/
@[dlmf 19.11.E6 "stronger than DLMF: redundant hypotheses omitted"]
theorem symmetricEllipticRC_addition_eq_arctan' {k θ φ ψ α2 : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2)) (hφ : φ ∈ Ioo 0 (π / 2))
    (hs : Real.sin ψ = additionSin k θ φ) (hc : Real.cos ψ = additionCos k θ φ)
    (hkα : k ^ 2 < α2) (hα : α2 < 1)
    (hαψ : α2 * (1 - Real.cos θ * Real.cos φ * Real.cos ψ) < 1) :
    let γ := (1 / Real.sin θ ^ 2 - α2) * (1 / Real.sin φ ^ 2 - α2) * (1 / Real.sin ψ ^ 2 - α2)
    let δ := α2 * (1 - α2) * (α2 - k ^ 2)
    symmetricEllipticRC ((γ - δ : ℝ) : ℂ) ((γ : ℝ) : ℂ) =
      ((-1 / Real.sqrt δ * Real.arctan (Real.sqrt δ * Real.sin θ * Real.sin φ * Real.sin ψ /
        (α2 - 1 - α2 * Real.cos θ * Real.cos φ * Real.cos ψ)) : ℝ) : ℂ) := by
  intro γ δ
  obtain ⟨h1, h2⟩ := addition_symmetric_relations hk θ φ
  rw [← hs, ← hc] at h1 h2
  have ha0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have he0 : 0 < Real.sin ψ := by
    rw [hs, additionSin]
    have hP : 0 < ellDeltaReal k θ := Real.sqrt_pos.mpr (by
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
    have hQ : 0 < ellDeltaReal k φ := Real.sqrt_pos.mpr (by
      nlinarith [Real.sin_sq_le_one φ, sq_nonneg (Real.sin φ)])
    have hden : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 * Real.sin φ ^ 2 := by
      have ha1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hc1 : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
      have : Real.sin θ ^ 2 * Real.sin φ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg k]
    positivity
  have hα0 : 0 < α2 := lt_of_le_of_lt (sq_nonneg k) hkα
  have hδ : 0 < δ := by
    have : 0 < 1 - α2 := by linarith
    have : 0 < α2 - k ^ 2 := by linarith
    positivity
  have hDn0 : α2 - 1 - α2 * Real.cos θ * Real.cos φ * Real.cos ψ < 0 := by nlinarith
  have hγδ : γ - δ = (α2 - 1 - α2 * Real.cos θ * Real.cos φ * Real.cos ψ) ^ 2 /
      (Real.sin θ * Real.sin φ * Real.sin ψ) ^ 2 := by
    simp only [γ, δ]
    field_simp
    linear_combination (-α2) * h1 + α2 ^ 2 * h2
  set Dn := α2 - 1 - α2 * Real.cos θ * Real.cos φ * Real.cos ψ with hDn
  set S := Real.sin θ * Real.sin φ * Real.sin ψ with hS
  have hS0 : 0 < S := by positivity
  have hpos : 0 < γ - δ := by rw [hγδ]; have := hDn0.ne; positivity
  rw [(symmetricEllipticRC_of_lt (x := γ - δ) (y := γ) hpos.le (by linarith)).2 hpos,
    show γ - (γ - δ) = δ by ring]
  congr 1
  have hsq : Real.sqrt (δ / (γ - δ)) = Real.sqrt δ * S / -Dn := by
    have key : δ / (γ - δ) = (Real.sqrt δ * S / -Dn) ^ 2 := by
      have h3 := Real.sq_sqrt hδ.le
      rw [hγδ]
      field_simp
      rw [h3]
    rw [key]
    exact Real.sqrt_sq (div_nonneg (by positivity) (by linarith))
  rw [hsq, show Real.sqrt δ * Real.sin θ * Real.sin φ * Real.sin ψ / Dn =
      -(Real.sqrt δ * S / -Dn) by rw [hS, div_neg, neg_neg]; ring, Real.arctan_neg]
  ring

set_option linter.unusedVariables false in
/-- DLMF 19.11.6_5: for `θ, φ ∈ (0, π/2)`, `ψ` as in (19.11.1), and
`k² < α² < min(1, (1 - cos θ cos φ cos ψ)⁻¹)`,
`R_C(γ - δ, γ) = -δ^{-1/2} arctan(√δ sin θ sin φ sin ψ / (α² - 1 - α² cos θ cos φ cos ψ))`.
(DLMF allows `k² = α²`, where `δ = 0` and the right side is a limit; here `k² < α²`.) -/
@[dlmf 19.11.E6_5]
theorem symmetricEllipticRC_addition_eq_arctan {k θ φ ψ α2 : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2)) (hφ : φ ∈ Ioo 0 (π / 2)) (hψ : ψ ∈ Icc 0 π)
    (hs : Real.sin ψ = additionSin k θ φ) (hc : Real.cos ψ = additionCos k θ φ)
    (hkα : k ^ 2 < α2) (hα : α2 < 1)
    (hαψ : α2 * (1 - Real.cos θ * Real.cos φ * Real.cos ψ) < 1) :
    let γ := (1 / Real.sin θ ^ 2 - α2) * (1 / Real.sin φ ^ 2 - α2) * (1 / Real.sin ψ ^ 2 - α2)
    let δ := α2 * (1 - α2) * (α2 - k ^ 2)
    symmetricEllipticRC ((γ - δ : ℝ) : ℂ) ((γ : ℝ) : ℂ) =
      ((-1 / Real.sqrt δ * Real.arctan (Real.sqrt δ * Real.sin θ * Real.sin φ * Real.sin ψ /
        (α2 - 1 - α2 * Real.cos θ * Real.cos φ * Real.cos ψ)) : ℝ) : ℂ) := by
  exact symmetricEllipticRC_addition_eq_arctan' (k := k) (θ := θ) (φ := φ) (ψ := ψ) (α2 := α2) (hk
    := hk) (hθ := hθ) (hφ := hφ) (hs := hs) (hc := hc) (hkα := hkα) (hα := hα) (hαψ := hαψ)

/-! ### §19.11(ii) Case `ψ = π/2` -/

/-- The substitution `θ ↦ π/2 - arctan(k' tan θ)` of (19.11.9) maps `dθ/Δ(θ)` to `-dθ/Δ(θ)`:
`(1 - m sin²(π/2 - arctan(c tan θ)))^{-1/2} · d/dθ(π/2 - arctan(c tan θ)) = -(1 - m sin²θ)^{-1/2}`,
`c = √(1 - m)`, for `cos θ > 0`. -/
private lemma complement_subst_integrand_F {m θ : ℝ} (hm : m < 1) (hcos : 0 < Real.cos θ) :
    (1 - m * Real.sin (π / 2 - Real.arctan (Real.sqrt (1 - m) * Real.tan θ)) ^ 2) ^ (-(1 / 2) : ℝ) *
        (-(Real.sqrt (1 - m) * (1 / Real.cos θ ^ 2)) /
          (1 + (Real.sqrt (1 - m) * Real.tan θ) ^ 2)) =
      -(1 - m * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) := by
  set c := Real.sqrt (1 - m) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  set D := 1 - m * Real.sin θ ^ 2 with hD
  have hD0 : 0 < D := DLMF.Elliptic.one_sub_mul_sin_sq_pos hm θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hco : Real.cos θ ≠ 0 := hcos.ne'
  have hx2 : 1 + (c * Real.tan θ) ^ 2 = D / Real.cos θ ^ 2 := by
    have h1 : (c * Real.tan θ) ^ 2 = c ^ 2 * Real.sin θ ^ 2 / Real.cos θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; ring
    rw [h1, hc2, eq_div_iff (pow_ne_zero 2 hco), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hco), hD]
    linear_combination hsc
  have hsin : Real.sin (π / 2 - Real.arctan (c * Real.tan θ)) ^ 2 = Real.cos θ ^ 2 / D := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity), hx2]
    field_simp
  have hbase : 1 - m * (Real.cos θ ^ 2 / D) = c ^ 2 / D := by
    rw [hc2, eq_div_iff hD0.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hD0.ne', hD]
    linear_combination (-m) * hsc
  rw [hsin, hbase, rpow_neg_half_eq_inv_sqrt (by positivity), rpow_neg_half_eq_inv_sqrt hD0.le, hx2,
    Real.sqrt_div' _ hD0.le, Real.sqrt_sq hc.le]
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  set r := Real.sqrt D with hr
  rw [← hsD2]
  field_simp

/-- Real form of (19.11.7): `F(φ | m) = K(m) - F(π/2 - arctan(√(1-m) tan φ) | m)` for `m < 1`
and `0 ≤ φ < π/2`. -/
private lemma incompleteEllipticFOfParameter_eq_completeEllipticKOfParameter_sub {m φ : ℝ}
    (hm : m < 1) (hφ0 : 0 ≤ φ)
    (hφ : φ < π / 2) :
    DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ m =
        DLMF.Elliptic.Real.completeEllipticKOfParameter m -
      DLMF.Elliptic.Real.incompleteEllipticFOfParameter
          (π / 2 - Real.arctan (Real.sqrt (1 - m) * Real.tan φ)) m := by
  set c := Real.sqrt (1 - m) with hcdef
  set G : ℝ → ℝ := fun θ => (1 - m * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) with hG
  have hGc : Continuous G := DLMF.Elliptic.continuous_one_sub_mul_sin_sq_rpow hm _
  set f : ℝ → ℝ := fun θ => π / 2 - Real.arctan (c * Real.tan θ) with hf
  set f' : ℝ → ℝ := fun θ => -(c * (1 / Real.cos θ ^ 2)) / (1 + (c * Real.tan θ) ^ 2) with hf'
  have hcos : ∀ θ ∈ uIcc 0 φ, 0 < Real.cos θ := by
    intro θ hθ
    rw [uIcc_of_le hφ0] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hderiv : ∀ θ ∈ uIcc 0 φ, HasDerivAt f (f' θ) θ := by
    intro θ hθ
    have h := (((Real.hasDerivAt_tan (hcos θ hθ).ne').const_mul c).arctan).const_sub (π / 2)
    convert h using 1
    simp only [hf']
    ring
  have hcont' : ContinuousOn f' (uIcc 0 φ) := by
    intro θ hθ
    have hc0 := (hcos θ hθ).ne'
    have htan : ContinuousAt Real.tan θ := Real.continuousAt_tan.mpr hc0
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hf']
    refine ContinuousAt.div ?_ ?_ (by positivity)
    · exact (continuousAt_const.mul (continuousAt_const.div
        (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hc0))).neg
    · exact continuousAt_const.add ((continuousAt_const.mul htan).pow 2)
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont' hGc
  have hpt : ∀ θ ∈ uIcc 0 φ, (G ∘ f) θ * f' θ = -G θ := fun θ hθ =>
    complement_subst_integrand_F hm (hcos θ hθ)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg] at hsub
  have hf0 : f 0 = π / 2 := by simp [hf]
  rw [hf0, ← intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable 0 (f φ))
    (hGc.intervalIntegrable 0 (π / 2))] at hsub
  unfold DLMF.Elliptic.Real.incompleteEllipticFOfParameter
      DLMF.Elliptic.Real.completeEllipticKOfParameter
  simp only [hG, hf] at hsub ⊢
  linarith

/-- The substitution of (19.11.9) in the second-kind integrand:
`(1 - m sin²(π/2 - arctan(c tan θ)))^{1/2} · d/dθ(π/2 - arctan(c tan θ)) = -(1 - m) D^{-1/2}/D`,
`D = 1 - m sin²θ`, `c = √(1 - m)`, for `cos θ > 0`. -/
private lemma complement_subst_integrand_E {m θ : ℝ} (hm : m < 1) (hcos : 0 < Real.cos θ) :
    (1 - m * Real.sin (π / 2 - Real.arctan (Real.sqrt (1 - m) * Real.tan θ)) ^ 2) ^ (1 / 2 : ℝ) *
        (-(Real.sqrt (1 - m) * (1 / Real.cos θ ^ 2)) /
          (1 + (Real.sqrt (1 - m) * Real.tan θ) ^ 2)) =
      -((1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ / (1 - m * Real.sin θ ^ 2)) := by
  set c := Real.sqrt (1 - m) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  set D := 1 - m * Real.sin θ ^ 2 with hD
  have hD0 : 0 < D := DLMF.Elliptic.one_sub_mul_sin_sq_pos hm θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hco : Real.cos θ ≠ 0 := hcos.ne'
  have hx2 : 1 + (c * Real.tan θ) ^ 2 = D / Real.cos θ ^ 2 := by
    have h1 : (c * Real.tan θ) ^ 2 = c ^ 2 * Real.sin θ ^ 2 / Real.cos θ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; ring
    rw [h1, hc2, eq_div_iff (pow_ne_zero 2 hco), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hco), hD]
    linear_combination hsc
  have hsin : Real.sin (π / 2 - Real.arctan (c * Real.tan θ)) ^ 2 = Real.cos θ ^ 2 / D := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity), hx2]
    field_simp
  have hbase : 1 - m * (Real.cos θ ^ 2 / D) = c ^ 2 / D := by
    rw [hc2, eq_div_iff hD0.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hD0.ne', hD]
    linear_combination (-m) * hsc
  rw [hsin, hbase, rpow_half_eq_sqrt, hx2, Real.sqrt_div' _ hD0.le, Real.sqrt_sq hc.le, ← hc2]
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  set r := Real.sqrt D with hr
  rw [← hsD2]
  field_simp

/-- `d/dθ [m sin θ cos θ / Δ(θ)] = Δ(θ) - (1 - m)/Δ(θ)³`, `Δ = √(1 - m sin²θ)`, `m < 1`. -/
private lemma hasDerivAt_mul_sin_mul_cos_div_sqrt {m : ℝ} (hm : m < 1) (θ : ℝ) :
    HasDerivAt (fun θ => m * Real.sin θ * Real.cos θ * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹)
      (Real.sqrt (1 - m * Real.sin θ ^ 2) -
        (1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ / (1 - m * Real.sin θ ^ 2)) θ := by
  have hD0 : 0 < 1 - m * Real.sin θ ^ 2 := DLMF.Elliptic.one_sub_mul_sin_sq_pos hm θ
  have h1 : HasDerivAt (fun θ => 1 - m * Real.sin θ ^ 2)
      (-(m * (2 * Real.sin θ * Real.cos θ))) θ := by
    have := (((Real.hasDerivAt_sin θ).pow 2).const_mul m).const_sub 1
    convert this using 1
    simp
  have h2 := h1.sqrt hD0.ne'
  have hs : 0 < Real.sqrt (1 - m * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hD0
  have h3 := h2.inv hs.ne'
  have h4 : HasDerivAt (fun θ => m * Real.sin θ * Real.cos θ)
      (m * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
    have := ((Real.hasDerivAt_sin θ).const_mul m).mul (Real.hasDerivAt_cos θ)
    convert this using 1
    ring
  have h := h4.mul h3
  convert h using 1
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs2 : Real.sqrt (1 - m * Real.sin θ ^ 2) ^ 2 = 1 - m * Real.sin θ ^ 2 := Real.sq_sqrt hD0.le
  set r := Real.sqrt (1 - m * Real.sin θ ^ 2) with hr
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  simp only [Pi.inv_apply]
  rw [← hr, ← hs2]
  field_simp
  rw [hc2]
  ring_nf
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hs2]
  ring

/-- `∫₀^φ (1 - m)/Δ³ = E(φ | m) - m sin φ cos φ/Δ(φ)`, `m < 1`. -/
private lemma integral_one_sub_div_sqrt_cube {m : ℝ} (hm : m < 1) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..φ, (1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ / (1 - m * Real.sin θ ^ 2) =
      DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ m -
        m * Real.sin φ * Real.cos φ * (Real.sqrt (1 - m * Real.sin φ ^ 2))⁻¹ := by
  have hpos := DLMF.Elliptic.one_sub_mul_sin_sq_pos hm
  have hc1 : Continuous fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2) := by fun_prop
  have hc2 : Continuous fun θ : ℝ =>
      (1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ / (1 - m * Real.sin θ ^ 2) := by
    refine Continuous.div (continuous_const.mul (hc1.inv₀ fun θ =>
      (Real.sqrt_pos.mpr (hpos θ)).ne')) (by fun_prop) fun θ => (hpos θ).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_mul_sin_mul_cos_div_sqrt hm θ) ((hc1.sub hc2).intervalIntegrable 0 φ)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 φ) (hc2.intervalIntegrable 0 φ)]
    at hftc
  have hE : ∫ θ in (0 : ℝ)..φ, Real.sqrt (1 - m * Real.sin θ ^ 2) =
      DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ m := by
    unfold DLMF.Elliptic.Real.incompleteEllipticEOfParameter
    exact intervalIntegral.integral_congr fun θ _ => (rpow_half_eq_sqrt _).symm
  simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero] at hftc
  linarith

/-- Real form of (19.11.8): `E(φ | m) = E(m) - E(θ | m) + m sin θ sin φ` with
`θ = π/2 - arctan(√(1-m) tan φ)`, for `m < 1` and `0 ≤ φ < π/2`. -/
private lemma incompleteEllipticEOfParameter_eq_completeEllipticEOfParameter_sub {m φ : ℝ}
    (hm : m < 1) (hφ0 : 0 ≤ φ)
    (hφ : φ < π / 2) :
    DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ m =
        DLMF.Elliptic.Real.completeEllipticEOfParameter m -
      DLMF.Elliptic.Real.incompleteEllipticEOfParameter
          (π / 2 - Real.arctan (Real.sqrt (1 - m) * Real.tan φ)) m +
      m * Real.sin (π / 2 - Real.arctan (Real.sqrt (1 - m) * Real.tan φ)) * Real.sin φ := by
  set c := Real.sqrt (1 - m) with hcdef
  set G : ℝ → ℝ := fun θ => (1 - m * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) with hG
  have hGc : Continuous G := DLMF.Elliptic.continuous_one_sub_mul_sin_sq_rpow hm _
  set f : ℝ → ℝ := fun θ => π / 2 - Real.arctan (c * Real.tan θ) with hf
  set f' : ℝ → ℝ := fun θ => -(c * (1 / Real.cos θ ^ 2)) / (1 + (c * Real.tan θ) ^ 2) with hf'
  have hcos : ∀ θ ∈ uIcc 0 φ, 0 < Real.cos θ := by
    intro θ hθ
    rw [uIcc_of_le hφ0] at hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hderiv : ∀ θ ∈ uIcc 0 φ, HasDerivAt f (f' θ) θ := by
    intro θ hθ
    have h := (((Real.hasDerivAt_tan (hcos θ hθ).ne').const_mul c).arctan).const_sub (π / 2)
    convert h using 1
    simp only [hf']
    ring
  have hcont' : ContinuousOn f' (uIcc 0 φ) := by
    intro θ hθ
    have hc0 := (hcos θ hθ).ne'
    have htan : ContinuousAt Real.tan θ := Real.continuousAt_tan.mpr hc0
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hf']
    refine ContinuousAt.div ?_ ?_ (by positivity)
    · exact (continuousAt_const.mul (continuousAt_const.div
        (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hc0))).neg
    · exact continuousAt_const.add ((continuousAt_const.mul htan).pow 2)
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont' hGc
  have hpt : ∀ θ ∈ uIcc 0 φ, (G ∘ f) θ * f' θ =
      -((1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ / (1 - m * Real.sin θ ^ 2)) :=
    fun θ hθ => complement_subst_integrand_E hm (hcos θ hθ)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg,
    integral_one_sub_div_sqrt_cube hm φ] at hsub
  have hf0 : f 0 = π / 2 := by simp [hf]
  rw [hf0, ← intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable 0 (f φ))
    (hGc.intervalIntegrable 0 (π / 2))] at hsub
  -- `sin θ₀ = cos φ / Δ(φ)`
  have hcφ : 0 < Real.cos φ := hcos φ (by rw [uIcc_of_le hφ0]; exact ⟨hφ0, le_rfl⟩)
  have hsinθ : Real.sin (f φ) = Real.cos φ * (Real.sqrt (1 - m * Real.sin φ ^ 2))⁻¹ := by
    have hc2 : c ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
    have hsc := Real.sin_sq_add_cos_sq φ
    have hD0 := DLMF.Elliptic.one_sub_mul_sin_sq_pos hm φ
    have hx2 : 1 + (c * Real.tan φ) ^ 2 = (1 - m * Real.sin φ ^ 2) / Real.cos φ ^ 2 := by
      have h1 : (c * Real.tan φ) ^ 2 = c ^ 2 * Real.sin φ ^ 2 / Real.cos φ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; ring
      rw [h1, hc2, eq_div_iff (pow_ne_zero 2 hcφ.ne'), add_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hcφ.ne')]
      linear_combination hsc
    simp only [hf]
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hx2, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hcφ.le]
    field_simp
  unfold DLMF.Elliptic.Real.incompleteEllipticEOfParameter
      DLMF.Elliptic.Real.completeEllipticEOfParameter
  unfold DLMF.Elliptic.Real.incompleteEllipticEOfParameter at hsub
  rw [hsinθ]
  simp only [hG, hf] at hsub ⊢
  linarith

/-- DLMF 19.11.7, 19.11.9: `F(φ, k) = K(k) - F(θ, k)` when `tan θ = 1/(k' tan φ)`, for real
`k² < 1` and `θ, φ ∈ (0, π/2)`. -/
@[dlmf 19.11.E7, dlmf 19.11.E9]
theorem incompleteEllipticF_eq_completeEllipticK_sub {k θ φ : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2))
    (hφ : φ ∈ Ioo 0 (π / 2)) (hθφ : Real.tan θ = 1 / (Real.sqrt (1 - k ^ 2) * Real.tan φ)) :
    incompleteEllipticF φ k = completeEllipticK k - incompleteEllipticF θ k := by
  have hk' : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have htanφ : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hθeq : θ = π / 2 - Real.arctan (Real.sqrt (1 - k ^ 2) * Real.tan φ) := by
    rw [← Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2, hθφ, one_div,
      Real.arctan_inv_of_pos (by positivity)]
  have hk2 : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [incompleteEllipticF_eq_ofReal hk2 hk.le, incompleteEllipticF_eq_ofReal hk2 hk.le,
    completeEllipticK_eq_ofReal hk2 hk.le, hθeq,
    incompleteEllipticFOfParameter_eq_completeEllipticKOfParameter_sub hk hφ.1.le hφ.2]
  push_cast
  ring

/-- DLMF 19.11.8, 19.11.9: `E(φ, k) = E(k) - E(θ, k) + k² sin θ sin φ` when
`tan θ = 1/(k' tan φ)`, hypotheses as in (19.11.7). -/
@[dlmf 19.11.E8, dlmf 19.11.E9]
theorem incompleteEllipticE_eq_completeEllipticE_sub {k θ φ : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2))
    (hφ : φ ∈ Ioo 0 (π / 2)) (hθφ : Real.tan θ = 1 / (Real.sqrt (1 - k ^ 2) * Real.tan φ)) :
    incompleteEllipticE φ k = completeEllipticE k - incompleteEllipticE θ k + k ^ 2 * Real.sin θ *
        Real.sin φ := by
  have hk' : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have htanφ : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hθeq : θ = π / 2 - Real.arctan (Real.sqrt (1 - k ^ 2) * Real.tan φ) := by
    rw [← Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2, hθφ, one_div,
      Real.arctan_inv_of_pos (by positivity)]
  have hk2 : ((k : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [incompleteEllipticE_eq_ofReal hk2 hk.le, incompleteEllipticE_eq_ofReal hk2 hk.le,
    completeEllipticE_eq_ofReal hk2 hk.le, hθeq,
    incompleteEllipticEOfParameter_eq_completeEllipticEOfParameter_sub hk hφ.1.le hφ.2]
  push_cast
  ring

/-- DLMF 19.11.10–19.11.11 (with 19.11.9):
`Π(φ, α², k) = Π(α², k) - Π(θ, α², k) - α² R_C(γ - δ, γ)`,
`γ = (1 - α²)(csc²θ - α²)(csc²φ - α²)`, `δ = α²(1 - α²)(α² - k²)`, for real `k² < 1`,
`α² < 1` and `θ, φ ∈ (0, π/2)` with `tan θ = 1/(k' tan φ)`. -/
@[dlmf 19.11.E10, dlmf 19.11.E11]
theorem incompleteEllipticPi_eq_completeEllipticPi_sub {k θ φ α2 : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2)) (hφ : φ ∈ Ioo 0 (π / 2))
    (hθφ : Real.tan θ = 1 / (Real.sqrt (1 - k ^ 2) * Real.tan φ)) (hα : α2 < 1) :
    let γ := (1 - α2) * (1 / Real.sin θ ^ 2 - α2) * (1 / Real.sin φ ^ 2 - α2)
    let δ := α2 * (1 - α2) * (α2 - k ^ 2)
    incompleteEllipticPi φ α2 k =
      completeEllipticPi α2 k - incompleteEllipticPi θ α2 k -
        α2 * symmetricEllipticRC ((γ - δ : ℝ) : ℂ) ((γ : ℝ) : ℂ) := by
  let c : ℝ → ℝ := fun v => 1 / Real.sin v ^ 2
  let l := c θ - 1
  let m := c φ - 1
  let y := 1 - k ^ 2
  let p := 1 - α2
  have hy : 0 < y := sub_pos.mpr hk
  have hp : 0 < p := sub_pos.mpr hα
  have hl : 0 < l := sub_pos.mpr (one_lt_csc_sq hθ.1 hθ.2)
  have hm : 0 < m := sub_pos.mpr (one_lt_csc_sq hφ.1 hφ.2)
  have hc (v : ℝ) (hv : v ∈ Ioo 0 (π / 2)) : c v - 1 = (1 / Real.tan v) ^ 2 := by
    have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2, Real.pi_pos])
    dsimp only [c]
    rw [Real.tan_eq_sin_div_cos, one_div_div, div_pow]
    apply (mul_right_cancel₀ (pow_ne_zero 2 hs.ne'))
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq v]
  have hs : 0 < √y := Real.sqrt_pos.mpr hy
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hθ' : Real.tan θ * (√y * Real.tan φ) = 1 :=
    (eq_div_iff (mul_pos hs htan).ne').mp hθφ
  have hTanMul : Real.tan θ * Real.tan φ = 1 / √y := by
    apply (eq_div_iff hs.ne').mpr
    linear_combination hθ'
  have hlm : l * m = y * 1 := by
    change (c θ - 1) * (c φ - 1) = _
    rw [hc θ hθ, hc φ hφ, ← mul_pow, div_mul_div_comm, one_mul, hTanMul,
      one_div_div, div_one, Real.sq_sqrt hy.le, mul_one]
  have hdom : CarlsonNonnegDomain (0 : ℝ) y 1 :=
    ⟨le_rfl, hy.le, zero_le_one, fun _ => ⟨hy, zero_lt_one⟩, fun h => absurd h hy.ne'⟩
  have hμ : (0 : ℝ) + m = (√((0 + l) * y * 1) + √(0 * (y + l) * (1 + l))) ^ 2 / l ^ 2 := by
    simp only [zero_add, zero_mul, Real.sqrt_zero, add_zero]
    rw [Real.sq_sqrt (by positivity)]
    apply (eq_div_iff (pow_ne_zero 2 hl.ne')).mpr
    linear_combination l * hlm
  have hJ := symmetricEllipticRJ_add_symmetricEllipticRJ hdom hp hl hm hμ
  have hF := symmetricEllipticRF_addition_zero hy (by norm_num : (0 : ℝ) < 1) hl hm hlm
  have hySlit (v : ℝ) :
      1 - (k : ℂ) ^ 2 * (Real.sin v : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (DLMF.Elliptic.one_sub_mul_sin_sq_pos hk v)
  have hP (v : ℝ) (hv : v ∈ Ioo 0 (π / 2)) :
      incompleteEllipticPi v α2 k =
        symmetricEllipticRF ((c v - 1 : ℝ) : ℂ) ((c v - k ^ 2 : ℝ) : ℂ) (c v) +
          (α2 : ℂ) / 3 *
            symmetricEllipticRJ ((c v - 1 : ℝ) : ℂ) ((c v - k ^ 2 : ℝ) : ℂ)
              (c v) (c v - α2 : ℝ) := by
    have hav : α2 ≠ c v := (hα.trans (one_lt_csc_sq hv.1 hv.2)).ne
    simpa only [ofReal_sub, ofReal_pow, ofReal_one] using
      (incompleteEllipticPi_eq_symmetricEllipticRF_add_RJ hv.1 hv.2.le (hySlit v) hav)
  have hySlit' : 1 - (k : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr hy
  have hC := completeEllipticPi_eq_symmetricEllipticRF_add_RJ hySlit' hα.ne
  rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub] at hC
  change completeEllipticPi α2 k = symmetricEllipticRF 0 y 1 +
    (α2 : ℂ) / 3 * symmetricEllipticRJ 0 y 1 p at hC
  have hθy : y + l = c θ - k ^ 2 := by dsimp only [y, l]; ring
  have hφy : y + m = c φ - k ^ 2 := by dsimp only [y, m]; ring
  have hθz : 1 + l = c θ := by dsimp only [l]; ring
  have hφz : 1 + m = c φ := by dsimp only [m]; ring
  have hθp : p + l = c θ - α2 := by dsimp only [p, l]; ring
  have hφp : p + m = c φ - α2 := by dsimp only [p, m]; ring
  have hδ : (p - 0) * (p - y) * (p - 1) = α2 * (1 - α2) * (α2 - k ^ 2) := by
    dsimp only [p, y]; ring
  dsimp only at hJ ⊢
  rw [hδ, hθy, hφy, hθz, hφz, hθp, hφp] at hJ
  rw [hθy, hφy, hθz, hφz] at hF
  simp only [zero_add, ofReal_zero, ofReal_one] at hJ
  rw [hP φ hφ, hP θ hθ, hC]
  linear_combination hF + (α2 : ℂ) / 3 * hJ

/-! ### §19.11(iii) Duplication formulas -/

/-- The right side of (19.11.14): `sin ψ` for the duplication of `θ`. -/
@[expose]
def duplicationSin (k θ : ℝ) : ℝ :=
  Real.sin (2 * θ) * ellDeltaReal k θ / (1 - k ^ 2 * Real.sin θ ^ 4)

/-- The right side of the first formula (19.11.15): `cos ψ` for the duplication of `θ`. -/
@[expose]
def duplicationCos (k θ : ℝ) : ℝ :=
  (Real.cos (2 * θ) + k ^ 2 * Real.sin θ ^ 4) / (1 - k ^ 2 * Real.sin θ ^ 4)

/-- (19.11.14), (19.11.15) are (19.11.3), (19.11.4) with `φ = θ`. -/
private lemma duplicationSin_eq_additionSin (k θ : ℝ) : duplicationSin k θ = additionSin k θ θ := by
  unfold duplicationSin additionSin
  rw [Real.sin_two_mul]
  ring

/-- (19.11.15), first formula, is the first formula of (19.11.4) with `φ = θ`. -/
private lemma duplicationCos_eq_additionCos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    duplicationCos k θ = additionCos k θ θ := by
  unfold duplicationCos additionCos
  have hP : ellDeltaReal k θ ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
    Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one θ])
  rw [Real.cos_two_mul, show Real.sin θ * Real.sin θ * ellDeltaReal k θ * ellDeltaReal k θ =
    Real.sin θ ^ 2 * ellDeltaReal k θ ^ 2 by ring, hP]
  have := Real.sin_sq_add_cos_sq θ
  congr 1
  · nlinarith
  · ring

/-- DLMF 19.11.12: `F(ψ, k) = 2F(θ, k)` for real `k² < 1`, `θ ∈ [0, π/2]`, with `ψ ∈ [0, π]`
given by (19.11.14) and the first formula of (19.11.15). -/
@[dlmf 19.11.E12, dlmf 19.11.E14]
theorem incompleteEllipticF_duplication {k θ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = duplicationSin k θ)
        (hc : Real.cos ψ = duplicationCos k θ) :
    incompleteEllipticF ψ k = 2 * incompleteEllipticF θ k := by
  rw [duplicationSin_eq_additionSin] at hs
  rw [duplicationCos_eq_additionCos hk] at hc
  rw [← incompleteEllipticF_add hk hθ hθ hψ hs hc]
  ring

/-- DLMF 19.11.13: `E(ψ, k) = 2E(θ, k) - k² sin²θ sin ψ`, hypotheses as in (19.11.12). -/
@[dlmf 19.11.E13, dlmf 19.11.E14]
theorem incompleteEllipticE_duplication {k θ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = duplicationSin k θ)
        (hc : Real.cos ψ = duplicationCos k θ) :
    incompleteEllipticE ψ k = 2 * incompleteEllipticE θ k - k ^ 2 * Real.sin θ ^ 2 *
        Real.sin ψ := by
  rw [duplicationSin_eq_additionSin] at hs
  rw [duplicationCos_eq_additionCos hk] at hc
  have h := incompleteEllipticE_add hk hθ hθ hψ hs hc
  linear_combination -h

/-- Half-angle tangent: `tan(ψ/2) = sin ψ/(1 + cos ψ)` when `1 + cos ψ ≠ 0`. -/
private lemma tan_half_eq_sin_div_one_add_cos {ψ : ℝ} (h : 1 + Real.cos ψ ≠ 0) :
    Real.tan (ψ / 2) = Real.sin ψ / (1 + Real.cos ψ) := by
  have hc : Real.cos (ψ / 2) ≠ 0 := by
    intro h0
    apply h
    have : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [this, h0]; ring
  have hs : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hcc : 1 + Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 := by
    have : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [this]; ring
  rw [Real.tan_eq_sin_div_cos, hs, hcc]
  field_simp

/-- DLMF 19.11.15 (remaining formulas): for `ψ ∈ [0, π]` with `sin ψ`, `cos ψ` given by
(19.11.14) and the first formula of (19.11.15), real `k² < 1` and `θ ∈ [0, π/2)`:
`tan(ψ/2) = (tan θ) Δ(θ)`, `sin θ = (sin ψ)/√((1 + cos ψ)(1 + Δ(ψ)))`,
`cos θ = √((cos ψ + Δ(ψ))/(1 + Δ(ψ)))`, `tan θ = tan(ψ/2) √((1 + cos ψ)/(cos ψ + Δ(ψ)))`. This is
stronger than DLMF, which assumes `ψ ∈ [0, π]`. -/
@[dlmf 19.11.E15]
theorem duplication_half_angle' {k θ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Ico 0 (π / 2))
    (hs : Real.sin ψ = duplicationSin k θ) (hc : Real.cos ψ = duplicationCos k θ) :
    Real.tan (ψ / 2) = Real.tan θ * ellDeltaReal k θ ∧
      Real.sin θ = Real.sin ψ / Real.sqrt ((1 + Real.cos ψ) * (1 + ellDeltaReal k ψ)) ∧
      Real.cos θ = Real.sqrt ((Real.cos ψ + ellDeltaReal k ψ) / (1 + ellDeltaReal k ψ)) ∧
      Real.tan θ =
        Real.tan (ψ / 2) * Real.sqrt ((1 + Real.cos ψ) / (Real.cos ψ + ellDeltaReal k ψ)) := by
  set s := Real.sin θ with hs_def
  set c := Real.cos θ with hc_def
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcpos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hx1 : s ^ 2 < 1 := by nlinarith
  have hk0 : 0 ≤ k ^ 2 := sq_nonneg k
  have hkx : k ^ 2 * s ^ 2 < 1 := by nlinarith [sq_nonneg s]
  set D := ellDeltaReal k θ with hD_def
  have hD2 : D ^ 2 = 1 - k ^ 2 * s ^ 2 := by
    rw [hD_def, ellDeltaReal, Real.sq_sqrt (by linarith)]
  have hDpos : 0 < D := Real.sqrt_pos.2 (by linarith)
  set Q := 1 - k ^ 2 * s ^ 4 with hQ_def
  have hQpos : 0 < Q := by nlinarith [sq_nonneg s, mul_nonneg hk0 (sq_nonneg s)]
  set N := 1 - 2 * k ^ 2 * s ^ 2 + k ^ 2 * s ^ 4 with hN_def
  have hNpos : 0 < N := by
    have : s ^ 2 * (2 - s ^ 2) ≤ 1 := by nlinarith [sq_nonneg (1 - s ^ 2)]
    nlinarith [mul_nonneg hk0 (sq_nonneg s), mul_le_mul_of_nonneg_left this hk0]
  have hsinψ : Real.sin ψ = 2 * s * c * D / Q := by
    rw [hs, duplicationSin, Real.sin_two_mul]
  have hcosψ : Real.cos ψ = (c ^ 2 - s ^ 2 + k ^ 2 * s ^ 4) / Q := by
    rw [hc, duplicationCos, Real.cos_two_mul]
    congr 1; nlinarith
  have h1c : 1 + Real.cos ψ = 2 * c ^ 2 / Q := by
    rw [hcosψ]; field_simp; nlinarith
  have hΔψ : ellDeltaReal k ψ = N / Q := by
    rw [ellDeltaReal, hsinψ]
    rw [show 1 - k ^ 2 * (2 * s * c * D / Q) ^ 2 = (N / Q) ^ 2 by
      field_simp
      have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
      rw [hc2, hD2, hQ_def, hN_def]
      ring]
    exact Real.sqrt_sq (div_pos hNpos hQpos).le
  have h1Δ : 1 + ellDeltaReal k ψ = 2 * D ^ 2 / Q := by
    rw [hΔψ, hD2]; field_simp; ring
  have hcΔ : Real.cos ψ + ellDeltaReal k ψ = 2 * c ^ 2 * D ^ 2 / Q := by
    rw [hΔψ, hcosψ, hD2]; field_simp
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc2, hN_def]; ring
  have hthalf : Real.tan (ψ / 2) = s * D / c := by
    rw [tan_half_eq_sin_div_one_add_cos (by rw [h1c]; positivity), hsinψ, h1c]
    field_simp
  have htanθ : Real.tan θ = s / c := Real.tan_eq_sin_div_cos θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hthalf, htanθ]; ring
  · rw [h1c, h1Δ, hsinψ]
    rw [show 2 * c ^ 2 / Q * (2 * D ^ 2 / Q) = (2 * c * D / Q) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  · rw [hcΔ, h1Δ]
    rw [show 2 * c ^ 2 * D ^ 2 / Q / (2 * D ^ 2 / Q) = c ^ 2 by field_simp,
      Real.sqrt_sq hcpos.le]
  · rw [h1c, hcΔ, hthalf, htanθ]
    rw [show 2 * c ^ 2 / Q / (2 * c ^ 2 * D ^ 2 / Q) = (1 / D) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
    field_simp

/-- DLMF 19.11.15 (remaining formulas): for `ψ ∈ [0, π]` with `sin ψ`, `cos ψ` given by
(19.11.14) and the first formula of (19.11.15), real `k² < 1` and `θ ∈ [0, π/2)`:
`tan(ψ/2) = (tan θ) Δ(θ)`, `sin θ = (sin ψ)/√((1 + cos ψ)(1 + Δ(ψ)))`,
`cos θ = √((cos ψ + Δ(ψ))/(1 + Δ(ψ)))`, `tan θ = tan(ψ/2) √((1 + cos ψ)/(cos ψ + Δ(ψ)))`. -/
@[dlmf 19.11.E15]
theorem duplication_half_angle {k θ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Ico 0 (π / 2))
    (_hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = duplicationSin k θ)
    (hc : Real.cos ψ = duplicationCos k θ) :
    Real.tan (ψ / 2) = Real.tan θ * ellDeltaReal k θ ∧
      Real.sin θ = Real.sin ψ / Real.sqrt ((1 + Real.cos ψ) * (1 + ellDeltaReal k ψ)) ∧
      Real.cos θ = Real.sqrt ((Real.cos ψ + ellDeltaReal k ψ) / (1 + ellDeltaReal k ψ)) ∧
      Real.tan θ =
        Real.tan (ψ / 2) * Real.sqrt ((1 + Real.cos ψ) / (Real.cos ψ + ellDeltaReal k ψ)) :=
  duplication_half_angle' hk hθ hs hc

/-- DLMF 19.11.16–19.11.17: `Π(ψ, α², k) = 2Π(θ, α², k) + α² R_C(γ - δ, γ)`,
`γ = (csc²θ - α²)²(csc²ψ - α²)`, `δ = α²(1 - α²)(α² - k²)`, for real `k² < 1`,
`θ ∈ (0, π/2)`, `ψ` as in (19.11.12), on the branch region `α² < 1`,
`α²(1 - cos²θ cos ψ) < 1` (see the module docstring). -/
@[dlmf 19.11.E16, dlmf 19.11.E17]
theorem incompleteEllipticPi_duplication {k θ ψ α2 : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Ioo 0 (π / 2))
    (hψ : ψ ∈ Icc 0 π) (hs : Real.sin ψ = duplicationSin k θ) (hc : Real.cos ψ = duplicationCos k θ)
    (hα : α2 < 1) (hαψ : α2 * (1 - Real.cos θ ^ 2 * Real.cos ψ) < 1) :
    let γ := (1 / Real.sin θ ^ 2 - α2) ^ 2 * (1 / Real.sin ψ ^ 2 - α2)
    let δ := α2 * (1 - α2) * (α2 - k ^ 2)
    incompleteEllipticPi ψ α2 k =
      2 * incompleteEllipticPi θ α2 k + α2 *
          symmetricEllipticRC ((γ - δ : ℝ) : ℂ) ((γ : ℝ) : ℂ) := by
  have H := incompleteEllipticPi_add hk hθ hθ hψ
    (hs.trans (duplicationSin_eq_additionSin k θ)) (hc.trans (duplicationCos_eq_additionCos hk θ))
    hα (by simpa only [pow_two, mul_assoc] using hαψ)
  dsimp only at H ⊢
  simp only [pow_two] at H ⊢
  linear_combination -H

end DLMF.EllipticIntegrals
