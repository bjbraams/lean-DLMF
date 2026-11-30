/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.Inequalities
import DLMF.JacobiElliptic.Related
import DLMF.EllipticIntegrals.LegendrePrincipalValue
import DLMF.EllipticIntegrals.LegendreThirdKindAddition
import DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAddition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.Elliptic.JacobiIdentities
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.JacobiElliptic.Basic.EpsilonProperties
import DLMF.Elliptic.Basic.Jacobi

/-!
# General addition formulas for Legendre's integrals (DLMF §19.11(i))

The addition formulas for `F`, `E` and `Π` and the related algebraic identities, for real
modulus `k` with `k² < 1` and real amplitudes. The conditions on the region of (19.11.5) are
discussed in `DLMF.EllipticIntegrals.Addition`.

## Main definitions

* `ellipticDeltaReal`: `Δ(θ) = √(1 - k² sin²θ)`.
* `additionSin`, `additionCos`: `sin ψ` and `cos ψ` for the addition of `θ` and `φ`
  (DLMF 19.11.3–19.11.4).

## Main results

* `addition_sin_sq_add_cos_sq`, `addition_tan_half`: consistency of DLMF 19.11.3–19.11.4.
* `incompleteEllipticF_add`, `incompleteEllipticE_add`: DLMF 19.11.1 and 19.11.2.
* `incompleteEllipticPi_add`: DLMF 19.11.5–19.11.6.
* `symmetricEllipticRC_addition_eq_arctan`: DLMF 19.11.6_5.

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
def ellipticDeltaReal (k θ : ℝ) : ℝ := Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- The right side of (19.11.3): `sin ψ` for the addition of `θ` and `φ`. -/
@[expose]
def additionSin (k θ φ : ℝ) : ℝ :=
  (Real.sin θ * Real.cos φ * ellipticDeltaReal k φ +
      Real.sin φ * Real.cos θ * ellipticDeltaReal k θ) /
    (1 - k ^ 2 * Real.sin θ ^ 2 * Real.sin φ ^ 2)

/-- The right side of the first formula (19.11.4): `cos ψ` for the addition of `θ` and `φ`. -/
@[expose]
def additionCos (k θ φ : ℝ) : ℝ :=
  (Real.cos θ * Real.cos φ -
      Real.sin θ * Real.sin φ * ellipticDeltaReal k θ * ellipticDeltaReal k φ) /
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
  set P := ellipticDeltaReal k θ
  set Q := ellipticDeltaReal k φ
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
      (Real.sin θ * ellipticDeltaReal k φ + Real.sin φ * ellipticDeltaReal k θ) /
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
  set P := ellipticDeltaReal k θ
  set Q := ellipticDeltaReal k φ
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
    rw [this, additionCos, ellipticDeltaReal, ellipticDeltaReal, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow]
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

-- `_hs` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 19.11.1: `F(θ, k) + F(φ, k) = F(ψ, k)` for real `k² < 1`, `θ, φ ∈ [0, π/2]`, with
`ψ ∈ [0, π]` given by (19.11.3) and (19.11.4). -/
@[dlmf 19.11.E1, dlmf 19.11.E3]
theorem incompleteEllipticF_add {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (_hs : Real.sin ψ = additionSin k θ φ)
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

-- `_hs` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 19.11.2: `E(θ, k) + E(φ, k) = E(ψ, k) + k² sin θ sin φ sin ψ`, hypotheses as in
(19.11.1). -/
@[dlmf 19.11.E2, dlmf 19.11.E3]
theorem incompleteEllipticE_add {k θ φ ψ : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Icc 0 (π / 2))
    (hφ : φ ∈ Icc 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (_hs : Real.sin ψ = additionSin k θ φ)
    (hc : Real.cos ψ = additionCos k θ φ) :
    incompleteEllipticE θ k + incompleteEllipticE φ k =
      incompleteEllipticE ψ k + k ^ 2 * Real.sin θ * Real.sin φ * Real.sin ψ := by
  exact incompleteEllipticE_add' (k := k) (θ := θ) (φ := φ) (ψ := ψ) (hk := hk) (hθ := hθ) (hφ :=
    hφ) (hψ := hψ) (hc := hc)

open DLMF.Elliptic in
-- `_hs` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 19.11.5–19.11.6: `Π(θ, α², k) + Π(φ, α², k) = Π(ψ, α², k) - α² R_C(γ - δ, γ)` with
`γ = (csc²θ - α²)(csc²φ - α²)(csc²ψ - α²)`, `δ = α²(1 - α²)(α² - k²)`; real `k² < 1`,
`θ, φ ∈ (0, π/2)`, `ψ` as in (19.11.1), on the branch region `α² < 1`,
`α²(1 - cos θ cos φ cos ψ) < 1` (see the module docstring). -/
@[dlmf 19.11.E5, dlmf 19.11.E6]
theorem incompleteEllipticPi_add {k θ φ ψ α2 : ℝ} (hk : k ^ 2 < 1) (hθ : θ ∈ Ioo 0 (π / 2))
    (hφ : φ ∈ Ioo 0 (π / 2)) (hψ : ψ ∈ Icc 0 π) (_hs : Real.sin ψ = additionSin k θ φ)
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
  set P := ellipticDeltaReal k θ
  set Q := ellipticDeltaReal k φ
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
    have hP : 0 < ellipticDeltaReal k θ := Real.sqrt_pos.mpr (by
      nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)])
    have hQ : 0 < ellipticDeltaReal k φ := Real.sqrt_pos.mpr (by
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

-- `_hψ` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 19.11.6_5: for `θ, φ ∈ (0, π/2)`, `ψ` as in (19.11.1), and
`k² < α² < min(1, (1 - cos θ cos φ cos ψ)⁻¹)`,
`R_C(γ - δ, γ) = -δ^{-1/2} arctan(√δ sin θ sin φ sin ψ / (α² - 1 - α² cos θ cos φ cos ψ))`.
(DLMF allows `k² = α²`, where `δ = 0` and the right side is a limit; here `k² < α²`.) -/
@[dlmf 19.11.E6_5]
theorem symmetricEllipticRC_addition_eq_arctan {k θ φ ψ α2 : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Ioo 0 (π / 2)) (hφ : φ ∈ Ioo 0 (π / 2)) (_hψ : ψ ∈ Icc 0 π)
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

end DLMF.EllipticIntegrals
