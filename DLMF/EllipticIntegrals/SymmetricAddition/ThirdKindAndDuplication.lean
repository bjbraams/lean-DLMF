/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds
public import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.SymmetricAddition.ThirdKindAddition
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import Carlson.Elliptic.ZeroVariable
import DLMF.EllipticIntegrals.LegendreIdentities
import Carlson.TwoVariable.Reduction
import DLMF.EllipticIntegrals.Symmetric
import Carlson.TwoVariable.R.ElementaryValues
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Symmetric elliptic addition: third kind and duplication

The `RJ` and `RC` addition formulas, zero-argument cases and duplication
formulas retain the real nonnegative domain of DLMF §19.26.

## Main results

* `symmetricEllipticRJ_duplication`.
* `symmetricEllipticRC_add_symmetricEllipticRC`.
* `symmetricEllipticRC_addition_pq`: weighted addition, including principal values.
* `symmetricEllipticRF_duplication`.
* `duplicationLambda`.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- DLMF 19.26.11 with 19.26.12: `R_C(x + λ, y + λ) + R_C(x + μ, y + μ) = R_C(x, y)` for
`λ > 0`, `y > 0`, `x ≥ 0`, where `x + μ = λ^{-2} (√(x + λ) y + √x (y + λ))²`. -/
@[dlmf 19.26.E11, dlmf 19.26.E12]
theorem symmetricEllipticRC_add_symmetricEllipticRC {x y l m : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hl : 0 < l)
    (hμ : x + m = (√(x + l) * y + √x * (y + l)) ^ 2 / l ^ 2) :
    symmetricEllipticRC ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) + symmetricEllipticRC ((x + m : ℝ) : ℂ)
        ((y + m : ℝ) : ℂ) =
      symmetricEllipticRC x y := by
  have hnn : ∀ r : ℝ, 0 ≤ r → ¬ IsNegReal (r : ℂ) := fun r hr ⟨_, h⟩ => by
    simp at h; linarith
  have hsx := Real.sq_sqrt hx
  have hsxl := Real.sq_sqrt (show 0 ≤ x + l by linarith)
  have hsx0 := Real.sqrt_nonneg x
  have hsxl0 : 0 < √(x + l) := Real.sqrt_pos.mpr (by linarith)
  have hm : 0 < m := by
    have hl2 : 0 < l ^ 2 := by positivity
    rw [eq_div_iff hl2.ne'] at hμ
    have : (√(x + l) * y + √x * (y + l)) ^ 2 > x * l ^ 2 := by
      have hB : (√x * (y + l)) ^ 2 = x * (y + l) ^ 2 := by rw [mul_pow, hsx]
      have hA : 0 < (√(x + l) * y) ^ 2 := by positivity
      have hAB : 0 ≤ (√(x + l) * y) * (√x * (y + l)) :=
        mul_nonneg (by positivity) (mul_nonneg hsx0 (by linarith))
      have hxl : x * l ^ 2 ≤ x * (y + l) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hx
      nlinarith
    nlinarith
  have hμ' : x + m = (√((x + l) * y * y) + √(x * (y + l) * (y + l))) ^ 2 / l ^ 2 := by
    rw [hμ, show (x + l) * y * y = (x + l) * (y * y) by ring, Real.sqrt_mul (by linarith),
      Real.sqrt_mul_self hy.le, show x * (y + l) * (y + l) = x * ((y + l) * (y + l)) by ring,
      Real.sqrt_mul hx, Real.sqrt_mul_self (by linarith)]
  have h := symmetricEllipticRF_add_symmetricEllipticRF (x := x) (y := y) (z := y)
    ⟨hx, hy.le, hy.le, fun _ => ⟨hy, hy⟩, fun h0 => absurd h0 hy.ne'⟩ hl hm hμ'
  rw [symmetricEllipticRC_eq_symmetricEllipticRF _ (hnn _ (by linarith)),
      symmetricEllipticRC_eq_symmetricEllipticRF _ (hnn _ (by linarith)),
    symmetricEllipticRC_eq_symmetricEllipticRF _ (hnn _ hy.le)]
  exact h

/-- DLMF 19.26.12 (second equation): `x + μ = λ^{-2} (√(x + λ) y + √x (y + λ))²` implies
`y + μ = (y (y + λ)/λ²) (√x + √(x + λ))²`. -/
@[dlmf 19.26.E12]
theorem symmetricEllipticRC_addition_mu {x y l m : ℝ} (hx : 0 ≤ x) (hl : 0 < l)
    (hμ : x + m = (√(x + l) * y + √x * (y + l)) ^ 2 / l ^ 2) :
    y + m = y * (y + l) / l ^ 2 * (√x + √(x + l)) ^ 2 := by
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have hs := Real.sq_sqrt hx
  have hr := Real.sq_sqrt (show 0 ≤ x + l by linarith)
  rw [eq_div_iff hl2] at hμ
  have h2 : (y + m) * l ^ 2 = y * (y + l) * (√x + √(x + l)) ^ 2 := by
    linear_combination hμ - (l * y) * hr + (l * y + l ^ 2) * hs
  rw [div_mul_eq_mul_div, eq_div_iff hl2]
  exact h2

/-- DLMF 19.26.13: `R_C(α², α² - θ) + R_C(β², β² - θ) = R_C(σ², σ² - θ)`,
`σ = (αβ + θ)/(α + β)`, where `0 < γ² - θ < γ²` for `γ = α, β, σ`, except that `σ² - θ` can be
`0`. **Corrected**: we also assume `α, β > 0` (DLMF's conditions do not fix the signs of `α, β`;
the identity fails for `α = -2, β = 3, θ = 3/2`). -/
@[dlmf 19.26.E13]
theorem symmetricEllipticRC_addition_theta {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα₁ : 0 < α ^ 2 - θ) (hα₂ : α ^ 2 - θ < α ^ 2) (hβ₁ : 0 < β ^ 2 - θ) :
    let σ := (α * β + θ) / (α + β)
    symmetricEllipticRC ((α ^ 2 : ℝ) : ℂ) ((α ^ 2 - θ : ℝ) : ℂ) +
        symmetricEllipticRC ((β ^ 2 : ℝ) : ℂ)
        ((β ^ 2 - θ : ℝ) : ℂ) =
      symmetricEllipticRC ((σ ^ 2 : ℝ) : ℂ) ((σ ^ 2 - θ : ℝ) : ℂ) := by
  let σ := (α * β + θ) / (α + β)
  have hd : 0 < α + β := by linarith
  have hθ : 0 < θ := by linarith
  have hs : 0 < σ := div_pos (by positivity) hd
  have hsα : σ < α := (div_lt_iff₀ hd).mpr (by nlinarith [hα₁])
  have hsβ : σ < β := (div_lt_iff₀ hd).mpr (by nlinarith [hβ₁])
  have hσ : σ * (α + β) = α * β + θ := div_mul_cancel₀ _ hd.ne'
  have hprod : (σ ^ 2 - θ) * (α + β) ^ 2 = (α ^ 2 - θ) * (β ^ 2 - θ) := by
    dsimp only [σ]
    field_simp
    ring
  have hy : 0 < σ ^ 2 - θ := by
    by_contra h
    have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg (α + β))
    rw [hprod] at hn
    exact (not_le_of_gt (mul_pos hα₁ hβ₁)) hn
  let l := α ^ 2 - σ ^ 2
  let m := β ^ 2 - σ ^ 2
  have hl : 0 < l := by dsimp only [l]; nlinarith
  have h1 : σ ^ 2 + l = α ^ 2 := by dsimp only [l]; ring
  have h2 : σ ^ 2 - θ + l = α ^ 2 - θ := by dsimp only [l]; ring
  have h3 : σ ^ 2 + m = β ^ 2 := by dsimp only [m]; ring
  have h4 : σ ^ 2 - θ + m = β ^ 2 - θ := by dsimp only [m]; ring
  have hnum : α * (σ ^ 2 - θ) + σ * (α ^ 2 - θ) = β * l := by
    dsimp only [l]
    linear_combination (α + σ) * hσ
  have hμ : σ ^ 2 + m = (√(σ ^ 2 + l) * (σ ^ 2 - θ) +
      √(σ ^ 2) * (σ ^ 2 - θ + l)) ^ 2 / l ^ 2 := by
    rw [h1, h2, h3, Real.sqrt_sq hα.le, Real.sqrt_sq hs.le, hnum]
    field_simp
  have H := symmetricEllipticRC_add_symmetricEllipticRC (sq_nonneg σ) hy hl hμ
  rw [h1, h2, h3, h4] at H
  exact H

/-- DLMF 19.26.15 (last equation): `η - ξ = p + q - 2y` under `(p - x)(q - x) = (y - x)²`,
`ξ = y²/x`, `η = pq/x`, `x ≠ 0`. -/
@[dlmf 19.26.E15]
theorem symmetricEllipticRC_addition_eta_sub_xi {x y p q : ℝ} (hx : x ≠ 0)
    (hpq : (p - x) * (q - x) = (y - x) ^ 2) :
    p * q / x - y ^ 2 / x = p + q - 2 * y := by
  field_simp
  linear_combination hpq

/-- The arctangent expression for the degenerate symmetric integral with a positive square
difference. -/
private lemma mul_symmetricEllipticRC_eq_arctan_of_pos {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (a : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 + a ^ 2 : ℝ) =
      (Real.arctan (a / s) : ℂ) := by
  have h : s ^ 2 < s ^ 2 + a ^ 2 := by nlinarith
  rw [(symmetricEllipticRC_of_lt (sq_nonneg s) h).2 (by positivity),
    add_sub_cancel_left, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq hs.le, Real.sqrt_sq ha.le]
  push_cast
  field_simp [ofReal_ne_zero.mpr ha.ne']

/-- The arctangent expression with the sign of the square root included in both sides. -/
private lemma mul_symmetricEllipticRC_eq_arctan {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (a : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 + a ^ 2 : ℝ) =
      (Real.arctan (a / s) : ℂ) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := mul_symmetricEllipticRC_eq_arctan_of_pos hs (neg_pos.mpr ha)
    simp only [neg_sq, ofReal_neg, neg_mul, neg_div, Real.arctan_neg, neg_inj] at h
    exact h
  · simp
  · exact mul_symmetricEllipticRC_eq_arctan_of_pos hs ha

/-- The logarithmic expression for a negative square difference and a positive square root. -/
private lemma two_mul_mul_symmetricEllipticRC_eq_log_of_pos {s a : ℝ} (hs : 0 ≤ s)
    (ha : 0 < a) (h : s ^ 2 - a ^ 2 ≠ 0) :
    2 * (a : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 - a ^ 2 : ℝ) =
      (Real.log ((s + a) / (s - a)) : ℂ) := by
  have hf : (s + a) * (s - a) = s ^ 2 - a ^ 2 := by ring
  have hsplus : s + a ≠ 0 := by positivity
  have hsminus : s - a ≠ 0 := by
    intro hz
    exact h (by rw [← hf, hz, mul_zero])
  have hh := neg_two_mul_symmetricEllipticRC_eq_log_abs (sq_nonneg s) h
    (show s ^ 2 - a ^ 2 < s ^ 2 by nlinarith)
  have hlog := Real.log_mul hsplus hsminus
  rw [hf] at hlog
  rw [Real.sqrt_sq hs, sub_sub_cancel, Real.sqrt_sq ha.le, Real.log_abs, hlog] at hh
  push_cast at hh
  rw [eq_div_iff (ofReal_ne_zero.mpr ha.ne')] at hh
  rw [Real.log_div hsplus hsminus]
  push_cast
  linear_combination -hh

/-- The logarithmic expression with a signed square root, including principal values. -/
private lemma two_mul_mul_symmetricEllipticRC_eq_log {s a : ℝ} (hs : 0 ≤ s)
    (h : s ^ 2 - a ^ 2 ≠ 0) :
    2 * (a : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 - a ^ 2 : ℝ) =
      (Real.log ((s + a) / (s - a)) : ℂ) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h₁ := two_mul_mul_symmetricEllipticRC_eq_log_of_pos hs (neg_pos.mpr ha)
      (by simpa only [neg_sq] using h)
    rw [neg_sq, ofReal_neg, mul_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg,
      ← inv_div, Real.log_inv, ofReal_neg, neg_inj] at h₁
    exact h₁
  · have hs₀ : s ≠ 0 := by rintro rfl; simp at h
    simp [hs₀]
  · exact two_mul_mul_symmetricEllipticRC_eq_log_of_pos hs ha h

/-- When the argument differences are positive, the weighted degenerate integrals combine
by addition of their arctangents. -/
private lemma symmetricEllipticRC_addition_pq_of_add_sq {s a b : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hy : 0 ≤ s ^ 2 - a * b) :
    let r := (s ^ 2 - a * b) / s
    ((a * (a + b) : ℝ) : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 + a ^ 2 : ℝ) +
      ((b * (a + b) : ℝ) : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 + b ^ 2 : ℝ) =
        (((a + b) ^ 2 : ℝ) : ℂ) * symmetricEllipticRC (r ^ 2 : ℝ) (r ^ 2 + (a + b) ^ 2 : ℝ) := by
  let r := (s ^ 2 - a * b) / s
  have harctan : (Real.arctan (a / s) : ℂ) + (Real.arctan (b / s) : ℂ) =
      ((a + b : ℝ) : ℂ) * symmetricEllipticRC (r ^ 2 : ℝ) (r ^ 2 + (a + b) ^ 2 : ℝ) := by
    rcases hy.eq_or_lt with hy | hy
    · have hab : a * b = s ^ 2 := by linarith
      have hr : r = 0 := by dsimp [r]; rw [hab, sub_self, zero_div]
      have hinv : b / s = (a / s)⁻¹ := by
        field_simp
        exact (mul_comm b a).trans hab
      have hc : 0 < a + b := by
        have hb : 0 < b := (mul_pos_iff_of_pos_left ha).mp (hab ▸ sq_pos_of_pos hs)
        linarith
      have hRC := (symmetricEllipticRC_of_lt (x := 0) (y := (a + b) ^ 2)
        le_rfl (by positivity)).1
      simp only [ofReal_zero, zero_div, Real.sqrt_zero, Real.arccos_zero, sub_zero,
        Real.sqrt_sq hc.le] at hRC
      rw [← ofReal_add, hinv, Real.arctan_inv_of_pos (div_pos ha hs), hr]
      simp only [add_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, ofReal_zero, hRC]
      push_cast
      have hc' : (a : ℂ) + b ≠ 0 := by exact_mod_cast hc.ne'
      field_simp [hc']
    · have hprod : a / s * (b / s) = a * b / s ^ 2 := by ring
      have hlt : a / s * (b / s) < 1 := by
        rw [hprod, div_lt_one (sq_pos_of_pos hs)]
        linarith
      have harg : (a / s + b / s) / (1 - a / s * (b / s)) = (a + b) / r := by
        dsimp only [r]
        field_simp
      rw [← ofReal_add, Real.arctan_add hlt, harg,
        mul_symmetricEllipticRC_eq_arctan (div_pos hy hs) (a + b)]
  change _ = (((a + b) ^ 2 : ℝ) : ℂ) *
    symmetricEllipticRC (r ^ 2 : ℝ) (r ^ 2 + (a + b) ^ 2 : ℝ)
  push_cast
  push_cast at harctan
  have hA := mul_symmetricEllipticRC_eq_arctan hs a
  have hB := mul_symmetricEllipticRC_eq_arctan hs b
  push_cast at hA hB
  linear_combination ((a : ℂ) + b) * (hA + hB + harctan)

/-- When the argument differences are negative, the weighted degenerate integrals combine
by multiplication of the logarithmic ratios. -/
private lemma symmetricEllipticRC_addition_pq_of_sub_sq {s a b : ℝ} (hs : 0 < s)
    (hy : 0 ≤ s ^ 2 + a * b) (hp : s ^ 2 - a ^ 2 ≠ 0) (hq : s ^ 2 - b ^ 2 ≠ 0) :
    let r := (s ^ 2 + a * b) / s
    ((-a * (a + b) : ℝ) : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 - a ^ 2 : ℝ) +
      ((-b * (a + b) : ℝ) : ℂ) * symmetricEllipticRC (s ^ 2 : ℝ) (s ^ 2 - b ^ 2 : ℝ) =
        ((-((a + b) ^ 2) : ℝ) : ℂ) *
          symmetricEllipticRC (r ^ 2 : ℝ) (r ^ 2 - (a + b) ^ 2 : ℝ) := by
  let r := (s ^ 2 + a * b) / s
  have hη : r ^ 2 - (a + b) ^ 2 = (s ^ 2 - a ^ 2) * (s ^ 2 - b ^ 2) / s ^ 2 := by
    dsimp only [r]
    field_simp
    ring
  have hr : r ^ 2 - (a + b) ^ 2 ≠ 0 := by rw [hη]; positivity
  have hab : (s + a) / (s - a) * ((s + b) / (s - b)) =
      (r + (a + b)) / (r - (a + b)) := by
    rw [div_mul_div_comm]
    have hone : (s + a) * (s + b) = s * (r + (a + b)) := by
      dsimp only [r]
      field_simp
      ring
    have htwo : (s - a) * (s - b) = s * (r - (a + b)) := by
      dsimp only [r]
      field_simp
      ring
    rw [hone, htwo, mul_div_mul_left _ _ hs.ne']
  have hsap : s + a ≠ 0 := by intro h; apply hp; linear_combination (s - a) * h
  have hsam : s - a ≠ 0 := by intro h; apply hp; linear_combination (s + a) * h
  have hsbp : s + b ≠ 0 := by intro h; apply hq; linear_combination (s - b) * h
  have hsbm : s - b ≠ 0 := by intro h; apply hq; linear_combination (s + b) * h
  have hlog : (Real.log ((s + a) / (s - a)) : ℂ) + (Real.log ((s + b) / (s - b)) : ℂ) =
      (Real.log ((r + (a + b)) / (r - (a + b))) : ℂ) := by
    rw [← hab, Real.log_mul (div_ne_zero hsap hsam) (div_ne_zero hsbp hsbm), ofReal_add]
  rw [← two_mul_mul_symmetricEllipticRC_eq_log hs.le hp,
    ← two_mul_mul_symmetricEllipticRC_eq_log hs.le hq,
    ← two_mul_mul_symmetricEllipticRC_eq_log (s := r) (div_nonneg hy hs.le) hr] at hlog
  change _ = ((-((a + b) ^ 2) : ℝ) : ℂ) *
    symmetricEllipticRC (r ^ 2 : ℝ) (r ^ 2 - (a + b) ^ 2 : ℝ)
  push_cast at hlog ⊢
  linear_combination -((a : ℂ) + b) / 2 * hlog

/-- DLMF 19.26.14 with 19.26.15: `(p - y) R_C(x, p) + (q - y) R_C(x, q) = (η - ξ) R_C(ξ, η)`, for
`y ≥ 0`, `p, q ∈ ℝ \ {0}` with `(p - x)(q - x) = (y - x)²`, `ξ = y²/x`, `η = pq/x`. DLMF writes
`x ≥ 0` but divides by `x`; we assume `x > 0`. (`R_C` with a negative second argument is the
Cauchy principal value.) -/
@[dlmf 19.26.E14, dlmf 19.26.E15]
theorem symmetricEllipticRC_addition_pq {x y p q : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hp : p ≠ 0)
    (hq : q ≠ 0) (hpq : (p - x) * (q - x) = (y - x) ^ 2) :
    let ξ := y ^ 2 / x
    let η := p * q / x
    ((p - y : ℝ) : ℂ) * symmetricEllipticRC x p + ((q - y : ℝ) : ℂ) * symmetricEllipticRC x q =
      ((η - ξ : ℝ) : ℂ) * symmetricEllipticRC ξ η := by
  let s := √x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hX : s ^ 2 = x := Real.sq_sqrt hx.le
  have hC := symmetricEllipticRC_addition_eta_sub_xi hx.ne' hpq
  have hξ : (y / s) ^ 2 = y ^ 2 / x := by rw [div_pow, hX]
  rcases lt_trichotomy (p - x) 0 with hA | hA | hA
  · let a := √(x - p)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hA' : a ^ 2 = x - p := Real.sq_sqrt (by linarith)
    let b := (y - x) / a
    have hab : a * b = y - x := by
      dsimp only [b]
      field_simp
    have hB : b ^ 2 = x - q := by
      dsimp only [b]
      rw [div_pow, hA', div_eq_iff (show x - p ≠ 0 by linarith)]
      linear_combination -hpq
    have hp' : s ^ 2 - a ^ 2 = p := by rw [hX, hA']; ring
    have hq' : s ^ 2 - b ^ 2 = q := by rw [hX, hB]; ring
    have h := symmetricEllipticRC_addition_pq_of_sub_sq hs
      (by simpa only [hX, hab, add_sub_cancel] using hy)
      (fun h => hp (hp' ▸ h)) (fun h => hq (hq' ▸ h))
    dsimp only at h ⊢
    have hr : (s ^ 2 + a * b) / s = y / s := by rw [hX, hab]; ring
    have hP : -a * (a + b) = p - y := by linear_combination -hA' - hab
    have hQ : -b * (a + b) = q - y := by linear_combination -hB - hab
    have hsum : -((a + b) ^ 2) = p * q / x - y ^ 2 / x := by
      rw [hC]
      linear_combination -hA' - hB - 2 * hab
    have hη : y ^ 2 / x - (a + b) ^ 2 = p * q / x := by linarith
    rw [hp', hq', hr, hX, hP, hQ, hξ, hη, hsum] at h
    exact h
  · have hP : p = x := sub_eq_zero.mp hA
    have hY : y = x := by
      rw [hA, zero_mul, eq_comm, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hpq
      exact hpq
    subst p y
    have hxq : x * q / x = q := mul_div_cancel_left₀ _ hx.ne'
    have hxx : x ^ 2 / x = x := by rw [pow_two, mul_div_cancel_left₀ _ hx.ne']
    simp [hxq, hxx]
  · let a := √(p - x)
    have ha : 0 < a := Real.sqrt_pos.mpr hA
    have hA' : a ^ 2 = p - x := Real.sq_sqrt hA.le
    let b := (x - y) / a
    have hab : a * b = x - y := by
      dsimp only [b]
      field_simp
    have hB : b ^ 2 = q - x := by
      dsimp only [b]
      rw [div_pow, hA', div_eq_iff hA.ne']
      linear_combination -hpq
    have hp' : s ^ 2 + a ^ 2 = p := by rw [hX, hA']; ring
    have hq' : s ^ 2 + b ^ 2 = q := by rw [hX, hB]; ring
    have h := symmetricEllipticRC_addition_pq_of_add_sq (b := b) hs ha
      (by simpa only [hX, hab, sub_sub_cancel] using hy)
    dsimp only at h ⊢
    have hr : (s ^ 2 - a * b) / s = y / s := by rw [hX, hab, sub_sub_cancel]
    have hP : a * (a + b) = p - y := by linear_combination hA' + hab
    have hQ : b * (a + b) = q - y := by linear_combination hB + hab
    have hsum : (a + b) ^ 2 = p * q / x - y ^ 2 / x := by
      rw [hC]
      linear_combination hA' + hB + 2 * hab
    have hη : y ^ 2 / x + (a + b) ^ 2 = p * q / x := by linarith
    rw [hp', hq', hr, hX, hP, hQ, hξ, hη, hsum] at h
    exact h

/-! ### §19.26(ii) Case `x = 0` -/

/-! ### §19.26(iii) Duplication formulas -/

/-- DLMF 19.26.19: `λ = √x √y + √y √z + √z √x` (principal square roots). -/
@[expose,
  dlmf 19.26.E19]
def duplicationLambda (x y z : ℂ) : ℂ :=
  x ^ (1 / 2 : ℂ) * y ^ (1 / 2 : ℂ) + y ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) +
    z ^ (1 / 2 : ℂ) * x ^ (1 / 2 : ℂ)

/-- DLMF's `λ` is `lean-codes`' `Carlson.dupLambda`. -/
theorem duplicationLambda_eq_dupLambda (x y z : ℂ) :
    duplicationLambda x y z = Carlson.dupLambda x y z := by
  unfold duplicationLambda Carlson.dupLambda; ring

/-- DLMF 19.26.18 (first equality), **stronger than DLMF**:
`R_F(x, y, z) = 2 R_F(x + λ, y + λ, z + λ)` for all `x, y, z ∈ ℂ \ (-∞, 0]`
(DLMF: positive `x, y, z`). From `lean-codes`' `Carlson.carlsonRF_duplication`. -/
@[dlmf 19.26.E18]
theorem symmetricEllipticRF_duplication {x y z : ℂ} (hx : x ∈ slitPlane) (hy : y ∈ slitPlane)
    (hz : z ∈ slitPlane) :
    symmetricEllipticRF x y z = 2 * symmetricEllipticRF (x + duplicationLambda x y z)
      (y + duplicationLambda x y z) (z + duplicationLambda x y z) := by
  rw [duplicationLambda_eq_dupLambda, symmetricEllipticRF_eq_carlsonRF hx hy hz,
    symmetricEllipticRF_eq_carlsonRF (Carlson.add_dupLambda_mem hx hy hz)
      (by rw [← Carlson.dupLambda_comm_left]; exact Carlson.add_dupLambda_mem hy hx hz)
      (by rw [← Carlson.dupLambda_comm_right, ← Carlson.dupLambda_comm_left]
          exact Carlson.add_dupLambda_mem hz hx hy)]
  exact Carlson.carlsonRF_duplication hx hy hz

/-- DLMF 19.26.18 (first equality) at one vanishing variable:
`R_F(0, y, z) = 2 R_F(λ, y + λ, z + λ)` with `λ = √y √z`, for `y, z ∈ ℂ \ (-∞, 0]`. From
`lean-codes`' `Carlson.carlsonRK_duplication`. Together with `symmetricEllipticRF_duplication` and
the symmetry of `R_F` this covers DLMF's domain (positive variables, at most one zero). -/
@[dlmf 19.26.E18]
theorem symmetricEllipticRF_duplication_zero {y z : ℂ} (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRF 0 y z = 2 * symmetricEllipticRF (0 + duplicationLambda 0 y z)
      (y + duplicationLambda 0 y z) (z + duplicationLambda 0 y z) := by
  have hL : duplicationLambda 0 y z = y ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) := by
    simp [duplicationLambda]
  have hm : y ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) ∈ slitPlane :=
    Carlson.mul_mem_slitPlane_of_re_pos (Carlson.re_cpow_half_pos hy) (Carlson.re_cpow_half_pos hz)
  have hadd : ∀ a b : ℂ, a ∈ slitPlane → b ∈ slitPlane →
      a + a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) ∈ slitPlane := by
    intro a b ha hb
    have he : a + a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) =
        a ^ (1 / 2 : ℂ) * (a ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ)) := by
      linear_combination (-1 : ℂ) * Carlson.cpow_half_sq a
    rw [he]
    refine Carlson.mul_mem_slitPlane_of_re_pos (Carlson.re_cpow_half_pos ha) ?_
    rw [add_re]; linarith [Carlson.re_cpow_half_pos ha, Carlson.re_cpow_half_pos hb]
  have hz' : z + y ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) ∈ slitPlane := by
    rw [mul_comm]; exact hadd z y hz hy
  have hrot : ∀ a b c : ℂ, symmetricEllipticRF a b c = symmetricEllipticRF b c a := fun a b c => by
    rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  rw [hL, zero_add, hrot (y ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ)),
    symmetricEllipticRF_zero_eq_pi_div_two_mul_carlsonRK hy hz,
    symmetricEllipticRF_eq_carlsonRF (hadd y z hy hz) hz' hm, Carlson.carlsonRK_duplication hy hz]

/-- The slit plane `ℂ \ (-∞, 0]` is closed under division by `4`. -/
private lemma div_four_mem_slitPlane {a : ℂ} (ha : a ∈ slitPlane) : a / 4 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at ha ⊢
  rcases ha with h | h
  · left; simp only [div_re]; norm_num; positivity
  · right; simp only [div_im]; norm_num; exact h

/-- `(1/4)^{-1/2} = 2`. -/
private lemma one_quarter_cpow_neg_half : ((1 / 4 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = 2 := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h]; push_cast; ring

/-- DLMF 19.26.18 (second equality), **stronger than DLMF**:
`2 R_F(x + λ, y + λ, z + λ) = R_F((x + λ)/4, (y + λ)/4, (z + λ)/4)` for all
`x, y, z ∈ ℂ \ (-∞, 0]`, by homogeneity (`Carlson.carlsonRF_mul_of_pos`). -/
@[dlmf 19.26.E18]
theorem symmetricEllipticRF_duplication_quarter {x y z : ℂ} (hx : x ∈ slitPlane)
    (hy : y ∈ slitPlane)
    (hz : z ∈ slitPlane) :
    2 * symmetricEllipticRF (x + duplicationLambda x y z) (y + duplicationLambda x y z)
        (z + duplicationLambda x y z) =
      symmetricEllipticRF ((x + duplicationLambda x y z) / 4) ((y + duplicationLambda x y z) / 4)
        ((z + duplicationLambda x y z) / 4) := by
  rw [duplicationLambda_eq_dupLambda]
  have h1 := Carlson.add_dupLambda_mem hx hy hz
  have h2 : y + Carlson.dupLambda x y z ∈ slitPlane := by
    rw [← Carlson.dupLambda_comm_left]; exact Carlson.add_dupLambda_mem hy hx hz
  have h3 : z + Carlson.dupLambda x y z ∈ slitPlane := by
    rw [← Carlson.dupLambda_comm_right, ← Carlson.dupLambda_comm_left]
    exact Carlson.add_dupLambda_mem hz hx hy
  have hq : ∀ w : ℂ, w / 4 = ((1 / 4 : ℝ) : ℂ) * w := fun w => by push_cast; ring
  rw [symmetricEllipticRF_eq_carlsonRF h1 h2 h3,
    symmetricEllipticRF_eq_carlsonRF (div_four_mem_slitPlane h1) (div_four_mem_slitPlane h2)
      (div_four_mem_slitPlane h3), hq, hq, hq,
    Carlson.carlsonRF_mul_of_pos (by norm_num) h1 h2 h3, one_quarter_cpow_neg_half]

/-- Differentiating duplication of `R_F` gives duplication of `R_D`, including a zero first
argument. The other two arguments are positive. -/
lemma symmetricEllipticRD_duplication_of_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    let l := √x * √y + √y * √z + √z * √x
    symmetricEllipticRD x y z = 2 *
        symmetricEllipticRD ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
      ((3 / (√z * (z + l)) : ℝ) : ℂ) := by
  let l : ℝ → ℝ := fun w => √x * √y + √y * √w + √w * √x
  let d := (√x + √y) / (2 * √z)
  have hsx : 0 ≤ √x := Real.sqrt_nonneg _
  have hsy : 0 < √y := Real.sqrt_pos.mpr hy
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hl (w : ℝ) (hw : 0 < w) : 0 < l w := by dsimp only [l]; positivity
  have hX : 0 < x + l z := by linarith [hl z hz]
  have hY : 0 < y + l z := by linarith [hl z hz]
  have hZ : 0 < z + l z := by linarith [hl z hz]
  have hD : HasDerivAt l d z := by
    have H := (((Real.hasDerivAt_sqrt hz.ne').const_mul (√y)).const_add (√x * √y)).add
      ((Real.hasDerivAt_sqrt hz.ne').mul_const (√x))
    convert H using 1
    dsimp only [d]
    ring
  have HC := (hasDerivAt_carlsonRF_translate_right hD hX hY hZ).const_mul (2 : ℂ)
  have hev : (fun w : ℝ => symmetricEllipticRF x y w) =ᶠ[𝓝 z] fun w : ℝ =>
      2 * Carlson.carlsonRF (x + l w : ℝ) (y + l w : ℝ) (w + l w : ℝ) := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    have hwc := ofReal_mem_slitPlane.mpr hw
    have hyc := ofReal_mem_slitPlane.mpr hy
    have hscale : duplicationLambda x y w = ((l w : ℝ) : ℂ) := by
      unfold duplicationLambda
      rw [Carlson.ofReal_cpow_half hx, Carlson.ofReal_cpow_half hy.le,
          Carlson.ofReal_cpow_half hw.le]
      dsimp only [l]; push_cast; ring
    have H : symmetricEllipticRF x y w = 2 *
        symmetricEllipticRF (x + l w : ℝ) (y + l w : ℝ) (w + l w : ℝ) := by
      by_cases hx0 : x = 0
      · subst x
        have H := symmetricEllipticRF_duplication_zero hyc hwc
        simp only [ofReal_zero] at hscale
        rw [hscale] at H
        simpa only [ofReal_zero, zero_add, ← ofReal_add] using H
      · have H := symmetricEllipticRF_duplication
          (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm hx0))) hyc hwc
        rw [hscale] at H
        simpa only [← ofReal_add] using H
    rw [H, symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr (by linarith [hl w hw]))
      (ofReal_mem_slitPlane.mpr (by linarith [hl w hw]))
          (ofReal_mem_slitPlane.mpr (by linarith [hl w hw]))]
  have HE := ((hasDerivAt_symmetricEllipticRF_right_real hx hy hz).congr_of_eventuallyEq
      hev.symm).unique HC
  rw [← inv_cpow_half_eq_cpow_neg_half, ← inv_cpow_half_eq_cpow_neg_half,
      ← inv_cpow_half_eq_cpow_neg_half,
    Carlson.ofReal_cpow_half hX.le, Carlson.ofReal_cpow_half hY.le,
        Carlson.ofReal_cpow_half hZ.le] at HE
  have HR : symmetricEllipticRD x y z = 2 *
      symmetricEllipticRD (x + l z : ℝ) (y + l z : ℝ) (z + l z : ℝ) +
      ((6 * d * (√(x + l z) * √(y + l z) * √(z + l z))⁻¹ : ℝ) : ℂ) := by
    push_cast at HE ⊢
    simp only [mul_inv_rev]
    linear_combination (-6 : ℂ) * HE
  have hA : 0 < √x + √y := by positivity
  have hB : 0 < √x + √z := by positivity
  have hC : 0 < √y + √z := by positivity
  have heX : x + l z = (√x + √y) * (√x + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hx]
  have heY : y + l z = (√x + √y) * (√y + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hy.le]
  have heZ : z + l z = (√x + √z) * (√y + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hz.le]
  have hS : √(x + l z) * √(y + l z) * √(z + l z) = (√x + √y) * (z + l z) := by
    rw [heX, heY, heZ, Real.sqrt_mul hA.le, Real.sqrt_mul hA.le, Real.sqrt_mul hB.le]
    calc _ = Real.sqrt (√x + √y) ^ 2 * Real.sqrt (√x + √z) ^ 2 * Real.sqrt (√y + √z) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, Real.sq_sqrt hC.le]; ring
  have hcorr : 6 * d * (√(x + l z) * √(y + l z) * √(z + l z))⁻¹ = 3 / (√z * (z + l z)) := by
    rw [hS]
    dsimp only [d]
    field_simp
    ring
  change symmetricEllipticRD x y z = 2 *
      symmetricEllipticRD (x + l z : ℝ) (y + l z : ℝ) (z + l z : ℝ) + _
  rw [HR, hcorr]

/-- DLMF 19.26.20: `R_D(x, y, z) = 2 R_D(x + λ, y + λ, z + λ) + 3/(√z (z + λ))`, `λ` as in
(19.26.19), under the standing assumptions with `z > 0`. -/
@[dlmf 19.26.E20]
theorem symmetricEllipticRD_duplication {x y z : ℝ} (h : CarlsonNonnegDomain x y z) (hz : 0 < z) :
    let l := √x * √y + √y * √z + √z * √x
    symmetricEllipticRD x y z = 2 *
        symmetricEllipticRD ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
      ((3 / (√z * (z + l)) : ℝ) : ℂ) := by
  rcases h with ⟨hx, hy, _, hx0, hy0⟩
  by_cases hyz : y = 0
  · subst y
    have hx' : 0 < x := by
      by_contra hh
      have hxx : x = 0 := by linarith
      exact (hx0 hxx).1.ne' rfl
    have H := symmetricEllipticRD_duplication_of_nonneg (x := (0 : ℝ)) (by norm_num) hx' hz
    simp only [Real.sqrt_zero, zero_mul, mul_zero, zero_add, add_zero] at H
    simpa only [ofReal_zero, symmetricEllipticRD_comm, Real.sqrt_zero, zero_mul, mul_zero,
      zero_add, add_zero, mul_comm] using H
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hyz)
    exact symmetricEllipticRD_duplication_of_nonneg hx hy' hz


/-- The real duplication formula for `R_G` with the last two arguments positive. -/
lemma symmetricEllipticRG_duplication_of_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    let l := √x * √y + √y * √z + √z * √x
    2 * symmetricEllipticRG x y z = 4 *
        symmetricEllipticRG ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) -
      l * symmetricEllipticRF x y z - √x - √y - √z := by
  let l := √x * √y + √y * √z + √z * √x
  have hl : 0 < l := by dsimp only [l]; positivity
  have hX : 0 < x + l := by linarith
  have hY : 0 < y + l := by linarith
  have hZ : 0 < z + l := by linarith
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hsZ : 0 < √(z + l) := Real.sqrt_pos.mpr hZ
  have hA : 0 < √x + √y := by positivity
  have heX : x + l = (√x + √y) * (√x + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hx]
  have heY : y + l = (√x + √y) * (√y + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hy.le]
  have heZ : z + l = (√x + √z) * (√y + √z) := by
    dsimp only [l]; nlinarith [Real.sq_sqrt hz.le]
  have hprod : √(x + l) * √(y + l) = (√x + √y) * √(z + l) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hA.le (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY.le, Real.sq_sqrt hZ.le]
    rw [heX, heY, heZ]
    ring
  have hratio : √(x + l) * √(y + l) / √(z + l) = √x + √y := by
    rw [hprod, mul_div_cancel_right₀ _ hsZ.ne']
  have hdif : (x - z) * (y - z) = (√x - √z) * (√y - √z) * (z + l) := by
    calc _ = (√x ^ 2 - √z ^ 2) * (√y ^ 2 - √z ^ 2) := by
           rw [Real.sq_sqrt hx, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
         _ = _ := by rw [heZ]; ring
  have hscalar : -√x * √y / √z + 2 * (√(x + l) * √(y + l) / √(z + l)) +
      (x - z) * (y - z) / (√z * (z + l)) = √x + √y + √z := by
    rw [hratio, hdif]
    field_simp
    nlinarith [Real.sq_sqrt hz.le]
  have hxC : IsCarlsonArgument (x : ℂ) := by
    by_cases h : x = 0
    · exact Or.inr (by simp [h])
    · exact Or.inl (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm h)))
  have hG := two_mul_symmetricEllipticRG hxC (ofReal_mem_slitPlane.mpr hy)
      (ofReal_mem_slitPlane.mpr hz)
  have hGs := two_mul_symmetricEllipticRG (Or.inl (ofReal_mem_slitPlane.mpr hX))
    (ofReal_mem_slitPlane.mpr hY) (ofReal_mem_slitPlane.mpr hZ)
  rw [← inv_cpow_half_eq_cpow_neg_half, Carlson.ofReal_cpow_half hx, Carlson.ofReal_cpow_half hy.le,
    Carlson.ofReal_cpow_half hz.le] at hG
  rw [← inv_cpow_half_eq_cpow_neg_half, Carlson.ofReal_cpow_half hX.le,
      Carlson.ofReal_cpow_half hY.le,
    Carlson.ofReal_cpow_half hZ.le] at hGs
  have hscale : duplicationLambda x y z = (l : ℂ) := by
    unfold duplicationLambda
    rw [Carlson.ofReal_cpow_half hx, Carlson.ofReal_cpow_half hy.le, Carlson.ofReal_cpow_half hz.le]
    dsimp only [l]; push_cast; ring
  have hRF : symmetricEllipticRF x y z = 2 *
      symmetricEllipticRF (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) := by
    by_cases hx0 : x = 0
    · subst x
      have H := symmetricEllipticRF_duplication_zero (ofReal_mem_slitPlane.mpr hy)
          (ofReal_mem_slitPlane.mpr hz)
      simp only [ofReal_zero] at hscale
      rw [hscale] at H
      simpa only [ofReal_zero, zero_add, ← ofReal_add] using H
    · have H := symmetricEllipticRF_duplication
        (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm hx0)))
        (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hz)
      rw [hscale] at H
      simpa only [← ofReal_add] using H
  have hRD := symmetricEllipticRD_duplication_of_nonneg hx hy hz
  change symmetricEllipticRD x y z = 2 * symmetricEllipticRD (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) +
    ((3 / (√z * (z + l)) : ℝ) : ℂ) at hRD
  have hSC := congrArg (fun r : ℝ => (r : ℂ)) hscalar
  change 2 * symmetricEllipticRG x y z = 4 *
      symmetricEllipticRG (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) -
    l * symmetricEllipticRF x y z - √x - √y - √z
  push_cast at hG hGs hRF hRD hSC ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hSC hRD
  linear_combination hG - 2 * hGs + ((z : ℂ) + l) * hRF -
    (1 / 3 : ℂ) * ((x : ℂ) - z) * ((y : ℂ) - z) * hRD - hSC

/-- DLMF 19.26.21: `2 R_G(x, y, z) = 4 R_G(x + λ, y + λ, z + λ) - λ R_F(x, y, z) - √x - √y - √z`,
`λ` as in (19.26.19), under the standing assumptions. -/
@[dlmf 19.26.E21]
theorem symmetricEllipticRG_duplication {x y z : ℝ} (h : CarlsonNonnegDomain x y z) :
    let l := √x * √y + √y * √z + √z * √x
    2 * symmetricEllipticRG x y z = 4 *
        symmetricEllipticRG ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) -
      l * symmetricEllipticRF x y z - √x - √y - √z := by
  rcases h with ⟨hx, hy, hz, hx0, hy0⟩
  by_cases hz0 : z = 0
  · subst z
    have hx' : 0 < x := by
      by_contra hh
      have hxx : x = 0 := by linarith
      exact (hx0 hxx).2.ne' rfl
    have hy' : 0 < y := by
      by_contra hh
      have hyy : y = 0 := by linarith
      exact (hy0 hyy).ne' rfl
    have H := symmetricEllipticRG_duplication_of_nonneg (x := (0 : ℝ)) (by norm_num) hx' hy'
    simp only [Real.sqrt_zero, zero_mul, mul_zero, zero_add, add_zero] at H ⊢
    simpa only [ofReal_zero, sub_zero, symmetricEllipticRG_comm_left,
        symmetricEllipticRG_comm_right,
      symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right, add_comm,
          add_left_comm, add_assoc,
          mul_comm] using H
  · have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    by_cases hyz : y = 0
    · subst y
      have hx' : 0 < x := by
        by_contra hh
        have hxx : x = 0 := by linarith
        exact (hx0 hxx).1.ne' rfl
      have H := symmetricEllipticRG_duplication_of_nonneg (x := (0 : ℝ)) (by norm_num) hx' hz'
      simp only [Real.sqrt_zero, zero_mul, mul_zero, zero_add, add_zero] at H ⊢
      simpa only [ofReal_zero, sub_zero, symmetricEllipticRG_comm_left,
          symmetricEllipticRF_comm_left,
        add_comm, add_left_comm, add_assoc, mul_comm] using H
    · exact symmetricEllipticRG_duplication_of_nonneg hx (lt_of_le_of_ne hy (Ne.symm hyz)) hz'

/-- DLMF 19.26.23 (identities): with `α, β` as in (19.26.23),
`β ± α = (√p ± √x)(√p ± √y)(√p ± √z)` (either sign throughout) and
`β² - α² = (p - x)(p - y)(p - z)`, for `x, y, z, p ≥ 0`. -/
@[dlmf 19.26.E23]
theorem symmetricEllipticRJ_duplication_alpha_beta {x y z p : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 ≤ p) :
    let l := √x * √y + √y * √z + √z * √x
    let α := p * (√x + √y + √z) + √x * √y * √z
    let β := √p * (p + l)
    β + α = (√p + √x) * (√p + √y) * (√p + √z) ∧ β - α = (√p - √x) * (√p - √y) * (√p - √z) ∧
      β ^ 2 - α ^ 2 = (p - x) * (p - y) * (p - z) := by
  have hP := Real.sq_sqrt hp
  have hX := Real.sq_sqrt hx
  have hY := Real.sq_sqrt hy
  have hZ := Real.sq_sqrt hz
  have h1 : √p * (p + (√x * √y + √y * √z + √z * √x)) + (p * (√x + √y + √z) + √x * √y * √z) =
      (√p + √x) * (√p + √y) * (√p + √z) := by
    linear_combination (-(√p) - √x - √y - √z) * hP
  have h2 : √p * (p + (√x * √y + √y * √z + √z * √x)) - (p * (√x + √y + √z) + √x * √y * √z) =
      (√p - √x) * (√p - √y) * (√p - √z) := by
    linear_combination (-(√p) + √x + √y + √z) * hP
  refine ⟨h1, h2, ?_⟩
  rw [sq_sub_sq, h1, h2]
  conv_rhs => rw [← hP, ← hX, ← hY, ← hZ]
  ring

/-- DLMF 19.26.22 with 19.26.23: `R_J(x, y, z, p) = 2 R_J(x + λ, y + λ, z + λ, p + λ)
+ 3 R_C(α², β²)`, `α = p(√x + √y + √z) + √x√y√z`, `β = √p (p + λ)`, `λ` as in (19.26.19),
under the standing assumptions and `p > 0`. -/
@[dlmf 19.26.E22, dlmf 19.26.E23]
theorem symmetricEllipticRJ_duplication {x y z p : ℝ} (h : CarlsonNonnegDomain x y z) (hp : 0 < p) :
    let l := √x * √y + √y * √z + √z * √x
    let α := p * (√x + √y + √z) + √x * √y * √z
    let β := √p * (p + l)
    symmetricEllipticRJ x y z p = 2 *
        symmetricEllipticRJ ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ)
      ((p + l : ℝ) : ℂ) + 3 * symmetricEllipticRC ((α ^ 2 : ℝ) : ℂ) ((β ^ 2 : ℝ) : ℂ) := by
  have ⟨hx, hy, hz, h₀x, h₀y⟩ := h
  let l := √x * √y + √y * √z + √z * √x
  let α := p * (√x + √y + √z) + √x * √y * √z
  let β := √p * (p + l)
  have hl : 0 < l := by
    dsimp only [l]
    rcases hx.eq_or_lt with rfl | hx
    · obtain ⟨hy, hz⟩ := h₀x rfl
      positivity
    · rcases hy.eq_or_lt with rfl | hy
      · have hz := h₀y rfl
        positivity
      · positivity
  have e₁ : x + l = (√x + √y) * (√x + √z) := by
    dsimp only [l]
    linear_combination -(Real.sq_sqrt hx)
  have e₂ : y + l = (√x + √y) * (√y + √z) := by
    dsimp only [l]
    linear_combination -(Real.sq_sqrt hy)
  have e₃ : z + l = (√x + √z) * (√y + √z) := by
    dsimp only [l]
    linear_combination -(Real.sq_sqrt hz)
  let k := (√x + √y) * (√x + √z) * (√y + √z)
  have hQ : √((x + l) * (y + l) * (z + l)) = k := by
    rw [e₁, e₂, e₃, show (√x + √y) * (√x + √z) * ((√x + √y) * (√y + √z)) *
      ((√x + √z) * (√y + √z)) = k ^ 2 by dsimp only [k]; ring]
    exact Real.sqrt_sq (by positivity)
  have hP : √(x * y * z) = √x * √y * √z := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ x * y), Real.sqrt_mul hx]
  have hM : l = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 / l ^ 2 -
      l - x - y - z := by
    rw [hP, hQ, show √x * √y * √z + k = (√x + √y + √z) * l by dsimp only [k, l]; ring,
      mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hl.ne')]
    dsimp only [l]
    linear_combination -(Real.sq_sqrt hx) - (Real.sq_sqrt hy) - (Real.sq_sqrt hz)
  have hEq := symmetricEllipticRJ_add_symmetricEllipticRJ h hp hl hl
    ((symmetricElliptic_addition_mu_iff h hl).mpr hM)
  dsimp only at hEq
  have hβ : β ^ 2 = p * (p + l) * (p + l) := by
    dsimp only [β]
    rw [mul_pow, Real.sq_sqrt hp.le]
    ring
  have hαβ : β ^ 2 - α ^ 2 = (p - x) * (p - y) * (p - z) :=
    (symmetricEllipticRJ_duplication_alpha_beta hx hy hz hp.le).2.2
  rw [← hβ, show β ^ 2 - (p - x) * (p - y) * (p - z) = α ^ 2 by
    linear_combination hαβ] at hEq
  change _ = 2 * _ + 3 * symmetricEllipticRC (α ^ 2 : ℝ) (β ^ 2 : ℝ)
  linear_combination -hEq

/-- DLMF 19.26.24: the inverse of `z + λ = (√z + √x)(√z + √y)` (and its permutations):
`z = (ξζ + ηζ - ξη)²/(4ξηζ)`, `(ξ, η, ζ) = (x + λ, y + λ, z + λ)`, `λ` as in (19.26.19), for
`x, y, z ≥ 0` at most one of them `0`; the formulas for `x`, `y` follow by permutation. -/
@[dlmf 19.26.E24]
theorem symmetricElliptic_duplication_inverse {x y z : ℝ} (h : CarlsonNonnegDomain x y z) :
    let l := √x * √y + √y * √z + √z * √x
    let ξ := x + l; let η := y + l; let ζ := z + l
    z = (ξ * ζ + η * ζ - ξ * η) ^ 2 / (4 * ξ * η * ζ) := by
  intro l ξ η ζ
  obtain ⟨hx, hy, hz, h0x, h0y⟩ := h
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt hy
  have hc := Real.sq_sqrt hz
  have pos : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → (u = 0 → v ≠ 0) → 0 < √u + √v := by
    intro u v hu hv huv
    rcases hu.eq_or_lt with hu0 | hu0
    · have := huv hu0.symm
      have : 0 < √v := Real.sqrt_pos.mpr (lt_of_le_of_ne hv (Ne.symm this))
      positivity
    · have : 0 < √u := Real.sqrt_pos.mpr hu0
      positivity
  have hab : 0 < √x + √y := pos hx hy (fun h => (h0x h).1.ne')
  have hac : 0 < √x + √z := pos hx hz (fun h => (h0x h).2.ne')
  have hbc : 0 < √y + √z := pos hy hz (fun h => (h0y h).ne')
  have e1 : ξ = (√x + √y) * (√x + √z) := by
    simp only [ξ, l]; linear_combination -ha
  have e2 : η = (√x + √y) * (√y + √z) := by
    simp only [η, l]; linear_combination -hb
  have e3 : ζ = (√x + √z) * (√y + √z) := by
    simp only [ζ, l]; linear_combination -hc
  set K := (√x + √y) * (√x + √z) * (√y + √z)
  have hK : K ≠ 0 := by positivity
  have hN : ξ * ζ + η * ζ - ξ * η = 2 * √z * K := by rw [e1, e2, e3]; ring
  have hD : 4 * ξ * η * ζ = 4 * K ^ 2 := by rw [e1, e2, e3]; ring
  rw [hN, hD, show (2 * √z * K) ^ 2 / (4 * K ^ 2) = √z ^ 2 by field_simp; ring, hc]

/-- DLMF 19.26.25: `R_C(x, y) = 2 R_C(x + λ, y + λ)`, `λ = y + 2√x√y`, for `x ≥ 0`, `y > 0`. -/
@[dlmf 19.26.E25]
theorem symmetricEllipticRC_duplication {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    let l := y + 2 * √x * √y
    symmetricEllipticRC x y = 2 * symmetricEllipticRC ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) := by
  let l := y + 2 * √x * √y
  have hl : 0 < l := by dsimp [l]; positivity
  have hnn (r : ℝ) (hr : 0 < r) : ¬ IsNegReal (r : ℂ) :=
    not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hr)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = (√r : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hr, ← Real.sqrt_eq_rpow]
  have hdup : duplicationLambda (x : ℂ) y y = (l : ℂ) := by
    unfold duplicationLambda
    rw [hroot x hx, hroot y hy.le]
    dsimp [l]
    have hy2 : (√y : ℂ) * √y = (y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hy.le
    rw [hy2]
    push_cast
    ring
  change symmetricEllipticRC x y = 2 * symmetricEllipticRC ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ)
  rw [symmetricEllipticRC_eq_symmetricEllipticRF _ (hnn y hy),
    symmetricEllipticRC_eq_symmetricEllipticRF _ (hnn (y + l) (by linarith))]
  by_cases hx0 : x = 0
  · subst x
    have h := symmetricEllipticRF_duplication_zero (ofReal_mem_slitPlane.mpr hy)
      (ofReal_mem_slitPlane.mpr hy)
    change duplicationLambda 0 (y : ℂ) y = (l : ℂ) at hdup
    rw [hdup] at h
    simpa only [zero_add, Complex.ofReal_add, ofReal_zero] using h
  · have h := symmetricEllipticRF_duplication
        (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm hx0)))
      (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hy)
    simpa only [hdup, ← Complex.ofReal_add] using h

/-- DLMF 19.26.26: `R_C(x², y²) = R_C(a², a y)`, `a = (x + y)/2`, for
`x = 0` or `ℜ x > 0`, and `ℜ y > 0`. The first squared argument must avoid the negative
real cut; a nonzero purely imaginary `x` is outside this domain. -/
@[dlmf 19.26.E26]
theorem symmetricEllipticRC_sq_eq {x y : ℂ} (hx : x = 0 ∨ 0 < x.re) (hy : 0 < y.re) :
    symmetricEllipticRC (x ^ 2) (y ^ 2) =
        symmetricEllipticRC (((x + y) / 2) ^ 2) ((x + y) / 2 * y) := by
  have hy2 : y ^ 2 ∈ slitPlane := by
    simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos hy hy
  have hy0 : y ≠ 0 := slitPlane_ne_zero (Or.inl hy)
  have ha : 0 < ((x + y) / 2).re := by rcases hx with rfl | hx <;>
                                       simp only [add_re, div_ofNat_re, zero_re] <;> linarith
  have ha2 : ((x + y) / 2) ^ 2 ∈ slitPlane := by
    simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos ha ha
  have hay : (x + y) / 2 * y ∈ slitPlane := Carlson.mul_mem_slitPlane_of_re_pos ha hy
  rcases hx with rfl | hx
  · simp only [zero_pow two_ne_zero, zero_add] at *
    have hleft : symmetricEllipticRC 0 (y ^ 2) = (π / 2) * y⁻¹ := by
      rw [symmetricEllipticRC_eq_symmetricEllipticRF _ (not_isNegReal_of_mem_slitPlane hy2),
        symmetricEllipticRF_zero_left hy2 hy2]
      have hv : (![y ^ 2, y ^ 2] : Fin 2 → ℂ) = fun _ => y ^ 2 := by
        funext i; fin_cases i <;> rfl
      rw [hv, symmetricEllipticR_const _ _ hy2 (Gamma_ne_zero_of_re_pos (by norm_num))]
      rw [show -(1 / 2 : ℂ) = -(2⁻¹) by norm_num, cpow_neg, sq_cpow_two_inv hy]
    have hμarg : ∀ i : Fin 2, arg ((y / 2) ^ 2) + arg ((![1, 2] : Fin 2 → ℂ) i) ∈ Ioo (-π) π := by
      intro i
      have harg2 : arg (2 : ℂ) = 0 := arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      fin_cases i
      · change arg ((y / 2) ^ 2) + arg 1 ∈ Ioo (-π) π
        rw [arg_one, add_zero]
        exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp ha2).1⟩
      · change arg ((y / 2) ^ 2) + arg 2 ∈ Ioo (-π) π
        rw [harg2, add_zero]
        exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp ha2).1⟩
    have htwo : (2 : ℂ) ∈ slitPlane := Or.inl (by norm_num)
    have H := symmetricEllipticR_mul (1 / 2) ![1 / 2, 1]
      (vec2_mem_carlsonRSlitDomain one_mem_slitPlane htwo) ha2 hμarg
    have hv : (fun i => (y / 2) ^ 2 * (![1, 2] : Fin 2 → ℂ) i) = ![(y / 2) ^ 2, y / 2 * y] := by
      funext i; fin_cases i <;> simp; ring
    rw [hv, ← symmetricEllipticRC_eq_symmetricEllipticR ha2 hay,
      ← symmetricEllipticRC_eq_symmetricEllipticR one_mem_slitPlane htwo,
      symmetricEllipticRC_eq_carlsonRC one_mem_slitPlane htwo] at H
    have hconst := Carlson.TwoVariable.pi_eq_four_mul_carlsonRC.1
    have hhalf : ((y / 2) ^ 2) ^ (-(1 / 2) : ℂ) = (y / 2)⁻¹ := by
      rw [show -(1 / 2 : ℂ) = -(2⁻¹) by norm_num, cpow_neg,
                                          sq_cpow_two_inv (by simpa only [div_ofNat_re] using
                                                                (half_pos hy))]
    rw [hhalf] at H
    rw [hleft, H]
    field_simp
    linear_combination hconst
  · rw [symmetricEllipticRC_eq_carlsonRC
      (by simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos hx hx) hy2,
      symmetricEllipticRC_eq_carlsonRC ha2 hay]
    exact Carlson.TwoVariable.carlsonRC_sq_eq x y hx hy

/-- DLMF 19.26.27: `R_C(x², x² - θ) = 2 R_C(s², s² - θ)`, `s = x + √(x² - θ)`, `θ ≠ x², s²`.
**Corrected from the printed DLMF formula**: we also assume `ℜ x > 0` and
`x² - θ ∈ ℂ \ (-∞, 0]`. DLMF's conditions do not suffice: the identity fails for `x = -2`,
`θ = -3` (the left side depends on `x²` only), and for `x = 1`, `θ = 2`, where the left side is
a Cauchy principal value (19.2.20) but the right side is not (they differ by `-π i/(2√θ)`).
The proof reuses lean-codes' `Carlson.TwoVariable.carlsonRC_sq_eq` and
`Carlson.TwoVariable.carlsonRC_mul_of_pos`.
Checked numerically at 3000 random complex points under the stated hypotheses. -/
@[dlmf 19.26.E27]
theorem symmetricEllipticRC_duplication_theta {x θ : ℂ} (hx : 0 < x.re)
    (hθx : x ^ 2 - θ ∈ slitPlane) :
    let s := x + (x ^ 2 - θ) ^ (1 / 2 : ℂ)
    symmetricEllipticRC (x ^ 2) (x ^ 2 - θ) = 2 * symmetricEllipticRC (s ^ 2) (s ^ 2 - θ) := by
  let y := (x ^ 2 - θ) ^ (1 / 2 : ℂ)
  have hy : 0 < y.re := Carlson.re_cpow_half_pos hθx
  have hy2 : y ^ 2 = x ^ 2 - θ := by
    dsimp only [y]
    rw [pow_two, cpow_half_mul_cpow_half]
  have hs : 0 < (x + y).re := by simp only [add_re]; linarith
  have ha : 0 < ((x + y) / 2).re := by simp only [div_ofNat_re]; linarith
  have he : (x + y) ^ 2 - θ = (x + y) * (2 * y) := by linear_combination -hy2
  have h1 := Carlson.TwoVariable.carlsonRC_sq_eq x y hx hy
  rw [hy2] at h1
  have hscale := Carlson.TwoVariable.carlsonRC_mul_of_pos (l := (1 / 4 : ℝ))
    (x := (x + y) ^ 2) (y := (x + y) ^ 2 - θ)
    (by norm_num) (by simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos hs hs)
    (he ▸ Carlson.mul_mem_slitPlane_of_re_pos hs (by simp [hy]))
  have hsarg : ((1 / 4 : ℝ) : ℂ) * (x + y) ^ 2 = ((x + y) / 2) ^ 2 := by push_cast; ring
  have hsarg2 : ((1 / 4 : ℝ) : ℂ) * ((x + y) ^ 2 - θ) = (x + y) / 2 * y := by
    rw [he]; push_cast; ring
  rw [hsarg, hsarg2, one_quarter_cpow_neg_half] at hscale
  change symmetricEllipticRC (x ^ 2) (x ^ 2 - θ) =
    2 * symmetricEllipticRC ((x + y) ^ 2) ((x + y) ^ 2 - θ)
  have hright := he ▸ Carlson.mul_mem_slitPlane_of_re_pos hs (by simp [hy])
  rw [symmetricEllipticRC_eq_carlsonRC
      (by simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos hx hx) hθx,
    symmetricEllipticRC_eq_carlsonRC
      (by simpa only [pow_two] using Carlson.mul_mem_slitPlane_of_re_pos hs hs) hright]
  exact h1.trans hscale

end DLMF.EllipticIntegrals
