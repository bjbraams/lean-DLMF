/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Carlson.Elliptic.Addition
public import Carlson.Elliptic.Applications
public import Carlson.R.SlitDeriv
public import DLMF.EllipticIntegrals.SymmetricNodeDerivatives
public import Carlson.Elliptic.ZeroVariable
public import Carlson.TwoVariable.QuadraticHybrid
public import Carlson.TwoVariable.R.ElementaryValues
public import Carlson.TwoVariable.Reduction
public import DLMF.EllipticIntegrals.Symmetric
public import DLMF.EllipticIntegrals.SymmetricRCAddition

/-!
# Symmetric elliptic addition: first and second kinds

The real nonnegative Carlson domain supports the `RF`, `RD` and `RG` addition
formulas and Euler's algebraic relation between their parameters
(DLMF 19.26.1–19.26.10).

## Main results

* `CarlsonNonnegDomain`.
* `symmetricEllipticRF_add_symmetricEllipticRF`.
* `symmetricEllipticRD_add_symmetricEllipticRD`.
* `symmetricEllipticRG_add_symmetricEllipticRG`.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- DLMF 19.26.i.p1: the standing assumption of §19.26: `x, y, z ≥ 0`, at most one of them `0`
(and `λ > 0`, assumed separately). -/
@[expose]
def CarlsonNonnegDomain (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ (x = 0 → 0 < y ∧ 0 < z) ∧ (y = 0 → 0 < z)

/-! ### §19.26(i) General formulas -/

/-- Identity under the stated parameter and domain assumptions: `√(a * b * c) = √a * √b * √c`. -/
private lemma sqrt_mul_mul_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b * c) = √a * √b * √c := by
  rw [Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha]

/-- Identity under the stated parameter and domain assumptions: `(b ^ 2 + m) * l ^ 2 = (B * a * c
+ b * A * C) ^ 2 ∧ (c ^ 2 + m) * l ^ 2 = (C * a * b + c * A * B) ^ 2`. -/
private lemma addition_algebra_perm {a b c A B C l m : ℝ} (hA : A ^ 2 = a ^ 2 + l)
    (hB : B ^ 2 = b ^ 2 + l)
    (hC : C ^ 2 = c ^ 2 + l) (h : (a ^ 2 + m) * l ^ 2 = (A * b * c + a * B * C) ^ 2) :
    (b ^ 2 + m) * l ^ 2 = (B * a * c + b * A * C) ^ 2 ∧
      (c ^ 2 + m) * l ^ 2 = (C * a * b + c * A * B) ^ 2 := by
  constructor
  · linear_combination h + (b ^ 2 * (c - C) * (C + c)) * hA - (a ^ 2 * (c - C) * (C + c)) * hB +
      (l * (a - b) * (a + b)) * hC
  · linear_combination h + (c ^ 2 * (b - B) * (B + b)) * hA +
      (C ^ 2 * a ^ 2 - a ^ 2 * c ^ 2 - c ^ 2 * l) * hB + (a ^ 2 * l) * hC

/-- DLMF 19.26.2 ("corresponding equations for `y + μ` and `z + μ` obtained by permuting
`x, y, z`"): under the standing assumptions, the `x`-form of (19.26.2) implies the `y`- and
`z`-forms. -/
@[dlmf 19.26.E2]
theorem symmetricElliptic_addition_mu_perm {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    y + m = (√((y + l) * x * z) + √(y * (x + l) * (z + l))) ^ 2 / l ^ 2 ∧
      z + m = (√((z + l) * x * y) + √(z * (x + l) * (y + l))) ^ 2 / l ^ 2 := by
  obtain ⟨hx, hy, hz, -, -⟩ := h
  have hxl : 0 ≤ x + l := by linarith
  have hyl : 0 ≤ y + l := by linarith
  have hzl : 0 ≤ z + l := by linarith
  rw [sqrt_mul_mul_of_nonneg hxl hy, sqrt_mul_mul_of_nonneg hx hyl] at hμ
  rw [sqrt_mul_mul_of_nonneg hyl hx, sqrt_mul_mul_of_nonneg hy hxl, sqrt_mul_mul_of_nonneg hzl hx,
    sqrt_mul_mul_of_nonneg hz hxl]
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt hy
  have hc := Real.sq_sqrt hz
  rw [eq_div_iff hl2] at hμ
  rw [eq_div_iff hl2, eq_div_iff hl2]
  have key := addition_algebra_perm (a := √x) (b := √y) (c := √z) (l := l) (m := m)
    (by rw [Real.sq_sqrt hxl, ha]) (by rw [Real.sq_sqrt hyl, hb]) (by rw [Real.sq_sqrt hzl, hc])
    (by rw [ha]; exact hμ)
  rw [hb, hc] at key
  exact key

/-- Algebraic identity behind the square-root addition formula. -/
private lemma sqrt_addition_algebraic_identity {a b c A B C l : ℝ} (hA : A ^ 2 = a ^ 2 + l)
    (hC : C ^ 2 = c ^ 2 + l) :
    c * (A * B * (C * a * b + c * A * B) * l +
      (A * b * c + a * B * C) * (B * a * c + b * A * C) * C) =
    A ^ 2 * (C * a * b + c * A * B) ^ 2 +
      (B * a * c + b * A * C) ^ 2 * C ^ 2 -
      A ^ 2 * (B * a * c + b * A * C) ^ 2 := by
  linear_combination
    (-(A ^ 2 * B ^ 2 * c ^ 2) + A ^ 2 * C ^ 2 * b ^ 2 - C ^ 4 * b ^ 2 +
      C ^ 2 * b ^ 2 * c ^ 2 + C ^ 2 * b ^ 2 * l) * hA +
    (-(A * B * C * a * b * c) - C ^ 2 * a ^ 2 * b ^ 2 - C ^ 2 * b ^ 2 * l) * hC

/-- The defining shifted-square equation yields its nonnegative square root. -/
private lemma sqrt_add_mul_eq_of_shifted_sq {q r s l m : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hl : 0 < l) (hm : 0 < m)
    (he : q + m = (√((q + l) * r * s) + √(q * (r + l) * (s + l))) ^ 2 / l ^ 2) :
    √(q + m) * l = √(q + l) * √r * √s + √q * √(r + l) * √(s + l) := by
  have hqL : 0 ≤ q + l := by linarith
  have hrL : 0 ≤ r + l := by linarith
  have hsL : 0 ≤ s + l := by linarith
  rw [sqrt_mul_mul_of_nonneg hqL hr, sqrt_mul_mul_of_nonneg hq hrL] at he
  have hl2 : l ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hl2] at he
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ q + m)]
  exact he

/-- DLMF 19.26.3 with 19.26.4: with `(ξ, η, ζ) = (x + λ, y + λ, z + λ)` and
`(ξ', η', ζ') = (x + μ, y + μ, z + μ)`, `√z = (ξζ' + η'ζ - ξη')/(√(ξηζ') + √(ξ'η'ζ))` (and the
permuted formulas for `√x`, `√y`). -/
@[dlmf 19.26.E3, dlmf 19.26.E4]
theorem symmetricElliptic_addition_sqrt_z {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l)
    (hm : 0 < m)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    let ξ := x + l; let η := y + l; let ζ := z + l
    let ξ' := x + m; let η' := y + m; let ζ' := z + m
    √z = (ξ * ζ' + η' * ζ - ξ * η') / (√(ξ * η * ζ') + √(ξ' * η' * ζ)) := by
  have hx := h.1
  have hy := h.2.1
  have hz := h.2.2.1
  have hxL : 0 < x + l := by linarith
  have hyL : 0 < y + l := by linarith
  have hzL : 0 < z + l := by linarith
  have hxM : 0 < x + m := by linarith
  have hyM : 0 < y + m := by linarith
  have hzM : 0 < z + m := by linarith
  have hl0 : l ≠ 0 := ne_of_gt hl
  have hp := symmetricElliptic_addition_mu_perm h hl hμ
  have hU := sqrt_add_mul_eq_of_shifted_sq hx hy hz hl hm hμ
  have hV := sqrt_add_mul_eq_of_shifted_sq hy hx hz hl hm hp.1
  have hW := sqrt_add_mul_eq_of_shifted_sq hz hx hy hl hm hp.2
  have hA : √(x + l) ^ 2 = √x ^ 2 + l := by rw [Real.sq_sqrt hxL.le, Real.sq_sqrt hx]
  have hC : √(z + l) ^ 2 = √z ^ 2 + l := by rw [Real.sq_sqrt hzL.le, Real.sq_sqrt hz]
  have ha := sqrt_addition_algebraic_identity (a := √x) (b := √y) (c := √z)
    (A := √(x + l)) (B := √(y + l)) (C := √(z + l)) (l := l) hA hC
  rw [← hU, ← hV, ← hW] at ha
  have he : √z * (√(x + l) * √(y + l) * √(z + m) + √(x + m) * √(y + m) * √(z + l)) =
      √(x + l) ^ 2 * √(z + m) ^ 2 + √(y + m) ^ 2 * √(z + l) ^ 2 -
        √(x + l) ^ 2 * √(y + m) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl0)
    linear_combination ha
  have hd : 0 < √(x + l) * √(y + l) * √(z + m) + √(x + m) * √(y + m) * √(z + l) :=
    by positivity
  dsimp only
  rw [sqrt_mul_mul_of_nonneg hxL.le hyL.le,
    sqrt_mul_mul_of_nonneg hxM.le hyM.le, eq_div_iff (ne_of_gt hd)]
  rw [Real.sq_sqrt hxL.le, Real.sq_sqrt hzM.le, Real.sq_sqrt hyM.le,
    Real.sq_sqrt hzL.le] at he
  exact he

/-- DLMF 19.26.4 (the note): `ξζ' + η'ζ - ξη' = ξ'ζ + ηζ' - ξ'η`, an identity for all
`x, y, z, λ, μ`. -/
@[dlmf 19.26.E4]
theorem symmetricElliptic_addition_note (x y z l m : ℝ) :
    (x + l) * (z + m) + (y + m) * (z + l) - (x + l) * (y + m) =
      (x + m) * (z + l) + (y + l) * (z + m) - (x + m) * (y + l) := by
  ring

/-- `R_F(0, y, z) = (π/2) R_K(y, z)` with `lean-codes`' `Carlson.TwoVariable.carlsonRK`. -/
theorem symmetricEllipticRF_zero_eq_pi_div_two_mul_carlsonRK {y z : ℂ} (hy : y ∈ slitPlane)
    (hz : z ∈ slitPlane) :
    symmetricEllipticRF 0 y z = (π / 2 : ℂ) * Carlson.TwoVariable.carlsonRK y z := by
  rw [symmetricEllipticRF_zero_left hy hz,
      symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hy hz)]
  unfold Carlson.TwoVariable.carlsonRK Carlson.TwoVariable.pair
  congr 2; ring

/-- DLMF 19.26.16: for `x = 0` (then `λμ = yz`, 19.26.ii.p1),
`R_F(λ, y + λ, z + λ) = R_F(0, y, z) - R_F(μ, y + μ, z + μ)`, `λ, μ, y, z > 0`. From
`lean-codes`' `Carlson.carlsonRF_add_carlsonRF_zero` (Carlson (9.7-17)). -/
@[dlmf 19.26.E16]
theorem symmetricEllipticRF_addition_zero {y z l m : ℝ} (hy : 0 < y) (hz : 0 < z) (hl : 0 < l)
    (hm : 0 < m) (hlm : l * m = y * z) :
    symmetricEllipticRF (l : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) =
      symmetricEllipticRF 0 y z -
          symmetricEllipticRF (m : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) := by
  have hs : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ slitPlane := fun r hr => ofReal_mem_slitPlane.mpr hr
  have H := Carlson.carlsonRF_add_carlsonRF_zero hy hz hl hm hlm
  have hrot : ∀ a b c : ℂ, symmetricEllipticRF a b c = symmetricEllipticRF b c a := fun a b c => by
    rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  rw [hrot (l : ℂ), hrot (m : ℂ),
      symmetricEllipticRF_zero_eq_pi_div_two_mul_carlsonRK (hs y hy) (hs z hz),
    symmetricEllipticRF_eq_carlsonRF (hs _ (by linarith)) (hs _ (by linarith)) (hs l hl),
    symmetricEllipticRF_eq_carlsonRF (hs _ (by linarith)) (hs _ (by linarith)) (hs m hm), ← H]
  ring

/-- Identity under the stated parameter and domain assumptions: `l * (l * m - (x * y + x * z + y *
z)) = 2 * √(x * y * z) * (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ∧ l ^ 2 * (l + m + x
+ y + z) = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2`. -/
private lemma addition_parameter_identities {x y z l m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hl : 0 < l)
    (h5 : m = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 / l ^ 2 - l - x - y - z) :
    l * (l * m - (x * y + x * z + y * z)) =
        2 * √(x * y * z) * (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ∧
      l ^ 2 * (l + m + x + y + z) = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 := by
  have hP := Real.sq_sqrt (show 0 ≤ x * y * z by positivity)
  have hQ := Real.sq_sqrt (show 0 ≤ (x + l) * (y + l) * (z + l) by
    have : 0 ≤ x + l := by linarith
    have : 0 ≤ y + l := by linarith
    have : 0 ≤ z + l := by linarith
    positivity)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have h2 : l ^ 2 * (l + m + x + y + z) = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 := by
    rw [h5]; field_simp; ring
  refine ⟨?_, h2⟩
  linear_combination h2 + hQ - hP

/-- DLMF 19.26.5: (19.26.2) is equivalent to
`μ = λ^{-2} (√(xyz) + √((x + λ)(y + λ)(z + λ)))² - λ - x - y - z`. -/
@[dlmf 19.26.E5]
theorem symmetricElliptic_addition_mu_iff {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l) :
    x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2 ↔
      m = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 / l ^ 2 - l - x - y - z := by
  obtain ⟨hx, hy, hz, -, -⟩ := h
  have hxl : 0 ≤ x + l := by linarith
  have hyl : 0 ≤ y + l := by linarith
  have hzl : 0 ≤ z + l := by linarith
  rw [sqrt_mul_mul_of_nonneg hxl hy, sqrt_mul_mul_of_nonneg hx hyl, sqrt_mul_mul_of_nonneg hx hy,
    sqrt_mul_mul_of_nonneg hxl hyl]
  have hl2 : l ^ 2 ≠ 0 := by positivity
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt hy
  have hc := Real.sq_sqrt hz
  have hA := Real.sq_sqrt hxl
  have hB := Real.sq_sqrt hyl
  have hC := Real.sq_sqrt hzl
  have alg : (√(x + l) * √y * √z + √x * √(y + l) * √(z + l)) ^ 2 -
      (√x * √y * √z + √(x + l) * √(y + l) * √(z + l)) ^ 2 + l ^ 2 * (l + √y ^ 2 + √z ^ 2) = 0 := by
    have hA' : √(x + l) ^ 2 = √x ^ 2 + l := by rw [hA, ha]
    have hB' : √(y + l) ^ 2 = √y ^ 2 + l := by rw [hB, hb]
    have hC' : √(z + l) ^ 2 = √z ^ 2 + l := by rw [hC, hc]
    linear_combination ((-(√(y + l) * √(z + l)) + √y * √z) * (√(y + l) * √(z + l) + √y * √z)) *
      hA' - (√(z + l) ^ 2 * l) * hB' - (l * (√y ^ 2 + l)) * hC'
  rw [hb, hc] at alg
  have key : (√(x + l) * √y * √z + √x * √(y + l) * √(z + l)) ^ 2 / l ^ 2 - x =
      (√x * √y * √z + √(x + l) * √(y + l) * √(z + l)) ^ 2 / l ^ 2 - l - x - y - z := by
    field_simp
    linear_combination alg
  constructor
  · intro h'; rw [← key]; linarith
  · intro h'; rw [h', ← key]; ring

/-- DLMF 19.26.6: (19.26.2) implies `(λμ - xy - xz - yz)² = 4xyz(λ + μ + x + y + z)`. -/
@[dlmf 19.26.E6]
theorem symmetricElliptic_addition_quadratic {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    (l * m - x * y - x * z - y * z) ^ 2 = 4 * x * y * z * (l + m + x + y + z) := by
  have h5 := (symmetricElliptic_addition_mu_iff h hl).mp hμ
  obtain ⟨hx, hy, hz, -, -⟩ := h
  obtain ⟨h1, h2⟩ := addition_parameter_identities hx hy hz hl h5
  have hP := Real.sq_sqrt (show 0 ≤ x * y * z by positivity)
  have hl2 : l ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hl2 ?_
  linear_combination (l * (l * m - (x * y + x * z + y * z)) + 2 * √(x * y * z) *
      (√(x * y * z) + √((x + l) * (y + l) * (z + l)))) * h1 +
    4 * (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 * hP - 4 * (x * y * z) * h2

/-- Identity under the stated parameter and domain assumptions:
`symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) + symmetricEllipticRF ((x
+ m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) = symmetricEllipticRF x y z`. -/
private lemma symmetricEllipticRF_addition_of_pos {x y z l m : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hl : 0 < l)
    (hm : 0 < m)
    (h5 : m = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 / l ^ 2 - l - x - y - z) :
    symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        symmetricEllipticRF ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) =
      symmetricEllipticRF x y z := by
  have hs : ∀ r : ℝ, 0 < r → (r : ℂ) ∈ slitPlane := fun r hr => ofReal_mem_slitPlane.mpr hr
  obtain ⟨h1, h2⟩ := addition_parameter_identities hx.le hy.le hz.le hl h5
  set P := √(x * y * z)
  set Q := √((x + l) * (y + l) * (z + l))
  have hPQ : 0 ≤ P + Q := by positivity
  have hsq : √(l + m + x + y + z) = (P + Q) / l := by
    rw [show l + m + x + y + z = ((P + Q) / l) ^ 2 by
      rw [div_pow, eq_div_iff (by positivity)]; linear_combination h2,
      Real.sqrt_sq (by positivity)]
  have h13 : l * m - x * y - x * z - y * z = 2 * P * √(l + m + x + y + z) := by
    rw [hsq]; field_simp; linear_combination h1
  rw [symmetricEllipticRF_eq_carlsonRF (hs _ (by linarith)) (hs _ (by linarith))
      (hs _ (by linarith)),
    symmetricEllipticRF_eq_carlsonRF (hs _ (by linarith)) (hs _ (by linarith)) (hs _ (by linarith)),
    symmetricEllipticRF_eq_carlsonRF (hs x hx) (hs y hy) (hs z hz)]
  exact Carlson.carlsonRF_add_carlsonRF hx hy hz hl hm h13

/-- Identity under the stated parameter and domain assumptions:
`symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) + symmetricEllipticRF ((x
+ m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) = symmetricEllipticRF x y z`. -/
private lemma symmetricEllipticRF_addition_of_nonneg_left {x y z l m : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) (hz : 0 < z)
    (hl : 0 < l) (hm : 0 < m)
    (h5 : m = (√(x * y * z) + √((x + l) * (y + l) * (z + l))) ^ 2 / l ^ 2 - l - x - y - z) :
    symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        symmetricEllipticRF ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) =
      symmetricEllipticRF x y z := by
  rcases hx.eq_or_lt with h0 | hx'
  · subst h0
    obtain ⟨h1, -⟩ := addition_parameter_identities le_rfl hy.le hz.le hl h5
    have hlm : l * m = y * z := by
      have : l * (l * m - y * z) = 0 := by simpa using h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hl.ne'
      · linarith
    have H := symmetricEllipticRF_addition_zero hy hz hl hm hlm
    simp only [zero_add, ofReal_zero]
    rw [H]; ring
  · exact symmetricEllipticRF_addition_of_pos hx' hy hz hl hm h5

/-- DLMF 19.26.1 with 19.26.2: the addition theorem
`R_F(x + λ, y + λ, z + λ) + R_F(x + μ, y + μ, z + μ) = R_F(x, y, z)`, where `λ, μ > 0` and
`x + μ = λ^{-2} (√((x + λ) y z) + √(x (y + λ)(z + λ)))²` (19.26.2; the permuted equations for
`y + μ`, `z + μ` follow, `symmetricElliptic_addition_mu_perm`). -/
@[dlmf 19.26.E1, dlmf 19.26.E2]
theorem symmetricEllipticRF_add_symmetricEllipticRF {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l)
    (hm : 0 < m)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        symmetricEllipticRF ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) =
      symmetricEllipticRF x y z := by
  have h5 := (symmetricElliptic_addition_mu_iff h hl).mp hμ
  obtain ⟨hx, hy, hz, h0x, h0y⟩ := h
  have hrot : ∀ a b c : ℂ, symmetricEllipticRF a b c = symmetricEllipticRF b c a := fun a b c => by
    rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  rcases hy.eq_or_lt with hy0 | hy'
  · -- `y = 0`: then `x, z > 0`
    have hx' : 0 < x := hx.lt_of_ne (fun hx0 => (h0x hx0.symm).1.ne' hy0.symm)
    have hz' : 0 < z := (h0y hy0.symm)
    have H := symmetricEllipticRF_addition_of_nonneg_left hy hx' hz' hl hm (by
      rw [h5, show y * x * z = x * y * z by ring,
        show (y + l) * (x + l) * (z + l) = (x + l) * (y + l) * (z + l) by ring]; ring)
    rw [symmetricEllipticRF_comm_left ((x + l : ℝ) : ℂ),
        symmetricEllipticRF_comm_left ((x + m : ℝ) : ℂ),
      symmetricEllipticRF_comm_left (x : ℂ)] at H
    exact H
  rcases hz.eq_or_lt with hz0 | hz'
  · -- `z = 0`: then `x, y > 0`
    have hx' : 0 < x := hx.lt_of_ne (fun hx0 => (h0x hx0.symm).2.ne' hz0.symm)
    have H := symmetricEllipticRF_addition_of_nonneg_left hz hx' hy' hl hm (by
      rw [h5, show z * x * y = x * y * z by ring,
        show (z + l) * (x + l) * (y + l) = (x + l) * (y + l) * (z + l) by ring]; ring)
    rw [hrot ((z + l : ℝ) : ℂ), hrot ((z + m : ℝ) : ℂ), hrot (z : ℂ)] at H
    exact H
  · exact symmetricEllipticRF_addition_of_nonneg_left hx hy' hz' hl hm h5

/-- The canonical node derivative expressed using the continued Carlson `R_F`. -/
lemma hasDerivAt_carlsonRF_right {x y z : ℂ} (hx : x ∈ slitPlane) (hy : y ∈ slitPlane)
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => Carlson.carlsonRF x y w) (-(1 / 6) * symmetricEllipticRD x y z) z := by
  apply (hasDerivAt_symmetricEllipticRF_right hx hy hz).congr_of_eventuallyEq
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
  exact (symmetricEllipticRF_eq_carlsonRF hx hy hw).symm

open scoped Classical in
/-- The real final-variable derivative of `R_F` also holds when its first variable is zero. -/
lemma hasDerivAt_symmetricEllipticRF_right_real {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun w : ℝ => symmetricEllipticRF x y w)
        (-(1 / 6) * symmetricEllipticRD x y z) z := by
  classical
  have hyc := ofReal_mem_slitPlane.mpr hy
  have hzc := ofReal_mem_slitPlane.mpr hz
  by_cases hx0 : x = 0
  · subst x
    have H := (Carlson.hasDerivAt_regCarlsonR_update (-(1 / 2))
      (![1 / 2, 1 / 2] : Fin 2 → ℂ) (vec2_mem_carlsonRSlitDomain hyc hzc) 1).const_mul (π / 2 : ℂ)
    have he : Dirichlet.addDirichletUnit (![1 / 2, 1 / 2] : Fin 2 → ℂ) 1 = ![1 / 2, 3 / 2] := by
      funext i; fin_cases i <;> norm_num [Dirichlet.addDirichletUnit]
    have H' : HasDerivAt (fun w : ℂ => symmetricEllipticRF 0 y w)
        ((π / 2 : ℂ) * (-(1 / 2) * (1 / 2) * Carlson.regCarlsonR (-(1 / 2) - 1)
          (Dirichlet.addDirichletUnit (![1 / 2, 1 / 2] : Fin 2 → ℂ) 1) ![(y : ℂ), z])) (z : ℂ) := by
      apply H.congr_of_eventuallyEq
      filter_upwards [isOpen_slitPlane.mem_nhds hzc] with w hw
      rw [symmetricEllipticRF_zero_left hyc hw,
          symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hyc hw),
          Carlson.carlsonR]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      congr 2
      funext i; fin_cases i <;> simp [Function.update]
    refine H'.comp_ofReal.congr_deriv ?_
    simp only [ofReal_zero]
    rw [he, symmetricEllipticRD_zero_left hyc hzc,
        symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hyc hzc), Carlson.carlsonR]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Carlson.Gamma_two']
    ring
  · have hxc := ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm hx0))
    exact (hasDerivAt_symmetricEllipticRF_right hxc hyc hzc).comp_ofReal

/-- A variable common translation and a variable final coordinate separate in the derivative
of `R_F`. The two contributions are the diagonal derivative and `-R_D/6`. -/
lemma hasDerivAt_carlsonRF_translate_right {x y z l' : ℝ} {l : ℝ → ℝ}
    (hl : HasDerivAt l l' z) (hx : 0 < x + l z) (hy : 0 < y + l z) (hz : 0 < z + l z) :
    HasDerivAt (fun w : ℝ => Carlson.carlsonRF (x + l w : ℝ) (y + l w : ℝ) (w + l w : ℝ))
      (-(1 / 2) * (l' : ℂ) * ((x + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
        ((y + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * ((z + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ) -
        (1 / 6) * symmetricEllipticRD (x + l z : ℝ) (y + l z : ℝ) (z + l z : ℝ)) z := by
  let p : Fin 3 → ℂ := ![((x + l z : ℝ) : ℂ), ((y + l z : ℝ) : ℂ), ((z + l z : ℝ) : ℂ)]
  let F : (Fin 3 → ℂ) → ℂ := Carlson.carlsonR (-1 / 2) (fun _ => 1 / 2)
  let v : Fin 3 → ℂ := fun _ => 1
  let e : Fin 3 → ℂ := ![0, 0, 1]
  have hp : p ∈ Carlson.carlsonRSlitDomain :=
    vec3_mem_carlsonRSlitDomain (ofReal_mem_slitPlane.mpr hx) (ofReal_mem_slitPlane.mpr hy)
        (ofReal_mem_slitPlane.mpr hz)
  have hF : DifferentiableAt ℂ F p := by
    have HF : AnalyticAt ℂ F p := by
      unfold F Carlson.carlsonR
      exact analyticAt_const.mul (Carlson.analyticOnNhd_regCarlsonR (-1 / 2) (fun _ => 1 / 2) p hp)
    exact HF.differentiableAt
  let L := fderiv ℂ F p
  have hv : HasDerivAt (fun w : ℂ => p + w • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add p
  have HV := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hfv : (F ∘ fun w : ℂ => p + w • v) = fun w =>
      Carlson.carlsonRF (w + (x + l z : ℝ)) (w + (y + l z : ℝ)) (w + (z + l z : ℝ)) := by
    funext w
    change Carlson.carlsonR (-1 / 2) (fun _ : Fin 3 => (1 / 2 : ℂ)) (p + w • v) =
      Carlson.carlsonR (-1 / 2) (fun _ : Fin 3 => (1 / 2 : ℂ))
        ![w + (x + l z : ℝ), w + (y + l z : ℝ), w + (z + l z : ℝ)]
    congr 1
    funext i; fin_cases i <;> simp [p, v, smul_eq_mul] <;> ring
  rw [hfv] at HV
  have HT := Carlson.hasDerivAt_carlsonRF_add (l := 0)
    (x := ((x + l z : ℝ) : ℂ)) (y := ((y + l z : ℝ) : ℂ)) (z := ((z + l z : ℝ) : ℂ))
    (by simpa only [zero_add] using (ofReal_mem_slitPlane.mpr hx))
    (by simpa only [zero_add] using (ofReal_mem_slitPlane.mpr hy))
    (by simpa only [zero_add] using (ofReal_mem_slitPlane.mpr hz))
  have hLV : L v = -(1 / 2) * (((x + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
      ((y + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * ((z + l z : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) := by
    convert HV.unique HT using 1; simp only [zero_add]
    ring
  have he : HasDerivAt (fun w : ℂ => ![p 0, p 1, w]) e (p 2) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
  have HE := hF.hasFDerivAt.comp_hasDerivAt_of_eq (p 2) he (by funext i; fin_cases i <;> rfl)
  have hfe : (F ∘ fun w : ℂ => ![p 0, p 1, w]) = fun w => Carlson.carlsonRF (p 0) (p 1) w := rfl
  rw [hfe] at HE
  have hLE : L e = -(1 / 6) * symmetricEllipticRD (p 0) (p 1) (p 2) :=
    HE.unique (hasDerivAt_carlsonRF_right (hp 0) (hp 1) (hp 2))
  have hN : HasDerivAt (fun w : ℝ =>
      ![((x + l w : ℝ) : ℂ), ((y + l w : ℝ) : ℂ), ((w + l w : ℝ) : ℂ)])
      ((l' : ℂ) • v + e) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [v, e] using (hl.const_add x).ofReal_comp
    · simpa [v, e] using (hl.const_add y).ofReal_comp
    · convert ((hasDerivAt_id z).add hl).ofReal_comp using 1 <;> simp [v, e]; ring
  have HC := hF.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt_of_eq z hN rfl
  change HasDerivAt _ (L ((l' : ℂ) • v + e)) z at HC
  rw [map_add, map_smul, hLV, hLE] at HC
  refine HC.congr_deriv ?_
  simp only [smul_eq_mul, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Differentiation of the first-kind addition theorem gives the third-kind addition
formula, including a possible zero first argument. -/
lemma symmetricEllipticRD_add_of_nonneg {x y z l m : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hl : 0 < l) (hm : 0 < m)
    (hmu : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    symmetricEllipticRD (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) +
        symmetricEllipticRD (x + m : ℝ) (y + m : ℝ) (z + m : ℝ) =
      symmetricEllipticRD x y z - ((3 / √(z * (z + l) * (z + m)) : ℝ) : ℂ) := by
  let u := √(x + l) * √y
  let v := √x * √(y + l)
  let M : ℝ → ℝ := fun w => (u * √w + v * √(w + l)) ^ 2 / l ^ 2 - x
  let d := 2 * (u * √z + v * √(z + l)) * (u / (2 * √z) + v / (2 * √(z + l))) / l ^ 2
  have hxL : 0 < x + l := by linarith
  have hyL : 0 < y + l := by linarith
  have hzL : 0 < z + l := by linarith
  have hxM : 0 < x + m := by linarith
  have hyM : 0 < y + m := by linarith
  have hzM : 0 < z + m := by linarith
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hszL : 0 < √(z + l) := Real.sqrt_pos.mpr hzL
  have hszM : 0 < √(z + m) := Real.sqrt_pos.mpr hzM
  have heq : M z = m := by
    rw [sqrt_mul_mul_of_nonneg hxL.le hy.le,
      sqrt_mul_mul_of_nonneg hx hyL.le] at hmu
    dsimp only [M, u, v]
    linarith
  have hM : HasDerivAt M d z := by
    have H := (((Real.hasDerivAt_sqrt hz.ne').const_mul u).add
      (((hasDerivAt_id z).add_const l).sqrt hzL.ne' |>.const_mul v)).pow 2
    convert (H.div_const (l ^ 2)).sub_const x using 1 <;> simp [M, d]
    ring
  have hdom (w : ℝ) (hw : 0 < w) : CarlsonNonnegDomain x y w :=
    ⟨hx, hy.le, hw.le, fun _ => ⟨hy, hw⟩, fun hh => False.elim (hy.ne' hh)⟩
  have hev : (fun w : ℝ => symmetricEllipticRF x y w) =ᶠ[𝓝 z] fun w : ℝ =>
      Carlson.carlsonRF (x + l : ℝ) (y + l : ℝ) (w + l : ℝ) +
      Carlson.carlsonRF (x + M w : ℝ) (y + M w : ℝ) (w + M w : ℝ) := by
    have hMpos : ∀ᶠ w in 𝓝 z, 0 < M w := hM.continuousAt.eventually
      (eventually_gt_nhds (show 0 < M z by rw [heq]; exact hm))
    filter_upwards [eventually_gt_nhds hz, hMpos] with w hw hMw
    have H := symmetricEllipticRF_add_symmetricEllipticRF (hdom w hw) hl hMw (m := M w) (by
      rw [sqrt_mul_mul_of_nonneg hxL.le hy.le,
        sqrt_mul_mul_of_nonneg hx hyL.le]
      dsimp only [M, u, v]; ring)
    rw [symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hxL)
        (ofReal_mem_slitPlane.mpr hyL)
      (ofReal_mem_slitPlane.mpr (by linarith)),
      symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr (by linarith))
        (ofReal_mem_slitPlane.mpr (by linarith)) (ofReal_mem_slitPlane.mpr (by linarith))] at H
    exact H.symm
  have HL := hasDerivAt_carlsonRF_translate_right (x := x) (y := y) (z := z)
    (hasDerivAt_const z l) hxL hyL hzL
  have HM := hasDerivAt_carlsonRF_translate_right hM
    (by rw [heq]; exact hxM) (by rw [heq]; exact hyM) (by rw [heq]; exact hzM)
  have HE := ((hasDerivAt_symmetricEllipticRF_right_real hx hy hz).congr_of_eventuallyEq
      hev.symm).unique
    (HL.add HM)
  simp only [ofReal_zero, mul_zero, zero_mul, zero_sub, heq] at HE
  rw [← inv_cpow_half_eq_cpow_neg_half, ← inv_cpow_half_eq_cpow_neg_half,
      ← inv_cpow_half_eq_cpow_neg_half,
    Carlson.ofReal_cpow_half hxM.le, Carlson.ofReal_cpow_half hyM.le,
    Carlson.ofReal_cpow_half hzM.le] at HE
  have hU := sqrt_add_mul_eq_of_shifted_sq hx hy.le hz.le hl hm hmu
  have hV := sqrt_add_mul_eq_of_shifted_sq hy.le hx hz.le hl hm
    ((symmetricElliptic_addition_mu_perm (hdom z hz) hl hmu).1)
  have hd : d * (√z * √(z + l)) = √(x + m) * √(y + m) := by
    dsimp only [d, u, v]
    apply mul_right_cancel₀ (pow_ne_zero 2 hl.ne')
    calc _ = (√(x + l) * √y * √z + √x * √(y + l) * √(z + l)) *
        (√(y + l) * √x * √z + √y * √(x + l) * √(z + l)) := by field_simp; ring
         _ = _ := by rw [← hU, ← hV]; ring
  have hs : d * (√(x + m) * √(y + m) * √(z + m))⁻¹ = (√(z * (z + l) * (z + m)))⁻¹ := by
    rw [sqrt_mul_mul_of_nonneg hz.le hzL.le]
    apply (mul_right_inj' (show √z * √(z + l) * √(z + m) ≠ 0 by positivity)).mp
    field_simp
    nlinarith [hd]
  have hSC := congrArg (fun r : ℝ => (r : ℂ)) hs
  push_cast at HE hSC ⊢
  simp only [mul_inv_rev] at hSC
  linear_combination (6 : ℂ) * HE - (3 : ℂ) * hSC

/-- DLMF 19.26.7: `R_D(x + λ, y + λ, z + λ) + R_D(x + μ, y + μ, z + μ)
= R_D(x, y, z) - 3/√(z (z + λ)(z + μ))`, with `λ, μ` as in (19.26.1)–(19.26.2) and `z > 0`
(`R_D`'s third argument is nonzero). -/
@[dlmf 19.26.E7]
theorem symmetricEllipticRD_add_symmetricEllipticRD {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hz : 0 < z)
    (hl : 0 < l) (hm : 0 < m)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    symmetricEllipticRD ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        symmetricEllipticRD ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) =
      symmetricEllipticRD x y z - ((3 / √(z * (z + l) * (z + m)) : ℝ) : ℂ) := by
  rcases h with ⟨hx, hy, _, hx0, hy0⟩
  by_cases hyz : y = 0
  · subst y
    have hx' : 0 < x := by
      by_contra hh
      have hxx : x = 0 := by linarith
      exact (hx0 hxx).1.ne' rfl
    have hdom : CarlsonNonnegDomain x 0 z := ⟨hx, le_rfl, hz.le, hx0, hy0⟩
    have hp := (symmetricElliptic_addition_mu_perm hdom hl hμ).1
    have H := symmetricEllipticRD_add_of_nonneg (x := 0) (by norm_num) hx' hz hl hm hp
    simpa only [ofReal_zero, symmetricEllipticRD_comm] using H
  · exact symmetricEllipticRD_add_of_nonneg hx (lt_of_le_of_ne hy (Ne.symm hyz)) hz hl hm hμ

/-- Polynomial identity behind the square-root correction in second-kind addition. -/
private lemma rg_addition_root_algebra {a b c A B C l : ℝ}
    (hA : A ^ 2 = a ^ 2 + l) (hB : B ^ 2 = b ^ 2 + l) (hC : C ^ 2 = c ^ 2 + l) :
    (A * b * c + a * B * C) * (B * a * c + b * A * C) * c * C -
      (C * a * b + c * A * B) * (A * B * c ^ 3 + a * b * C ^ 3) +
      (a ^ 2 - c ^ 2) * (b ^ 2 - c ^ 2) * l ^ 2 = 0 := by
  linear_combination (-B ^ 2 * c ^ 4 + C ^ 2 * b ^ 2 * c ^ 2) * hA +
    (C ^ 2 * a ^ 2 * c ^ 2 - a ^ 2 * c ^ 4 - c ^ 4 * l) * hB +
    (-C ^ 2 * a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 * c ^ 2 - a ^ 2 * b ^ 2 * l +
      a ^ 2 * c ^ 2 * l + b ^ 2 * c ^ 2 * l) * hC

/-- The second-kind addition theorem when its final two arguments are positive. -/
lemma symmetricEllipticRG_add_of_nonneg {x y z l m : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hl : 0 < l) (hm : 0 < m)
    (hmu : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    2 * symmetricEllipticRG (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) +
        2 * symmetricEllipticRG (x + m : ℝ) (y + m : ℝ) (z + m : ℝ) =
      2 * symmetricEllipticRG x y z + l * symmetricEllipticRF (x + l : ℝ) (y + l : ℝ) (z + l : ℝ) +
        m * symmetricEllipticRF (x + m : ℝ) (y + m : ℝ) (z + m : ℝ) +
            (√(l + m + x + y + z) : ℂ) := by
  have hdom : CarlsonNonnegDomain x y z := ⟨hx, hy.le, hz.le, fun _ => ⟨hy, hz⟩,
    fun hh => False.elim (hy.ne' hh)⟩
  have hxL : 0 < x + l := by linarith
  have hyL : 0 < y + l := by linarith
  have hzL : 0 < z + l := by linarith
  have hxM : 0 < x + m := by linarith
  have hyM : 0 < y + m := by linarith
  have hzM : 0 < z + m := by linarith
  have hs : 0 < l + m + x + y + z := by linarith
  have hU := sqrt_add_mul_eq_of_shifted_sq hx hy.le hz.le hl hm hmu
  have hp := symmetricElliptic_addition_mu_perm hdom hl hmu
  have hV := sqrt_add_mul_eq_of_shifted_sq hy.le hx hz.le hl hm hp.1
  have hW := sqrt_add_mul_eq_of_shifted_sq hz.le hx hy.le hl hm hp.2
  have hsum := (addition_parameter_identities hx hy.le hz.le hl
      ((symmetricElliptic_addition_mu_iff hdom hl).mp hmu)).2
  rw [sqrt_mul_mul_of_nonneg hx hy.le, sqrt_mul_mul_of_nonneg hxL.le hyL.le] at hsum
  have hS : √(l + m + x + y + z) * l = √x * √y * √z + √(x + l) * √(y + l) * √(z + l) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hs.le]
    linear_combination hsum
  have hdif : (x - z) * (y - z) = (√x ^ 2 - √z ^ 2) * (√y ^ 2 - √z ^ 2) := by
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
  have hscalar : √(x + l) * √(y + l) / √(z + l) + √(x + m) * √(y + m) / √(z + m) - √x * √y / √z +
      (x - z) * (y - z) / √(z * (z + l) * (z + m)) = √(l + m + x + y + z) := by
    have hU' := (eq_div_iff hl.ne').mpr hU
    have hV' := (eq_div_iff hl.ne').mpr hV
    have hW' := (eq_div_iff hl.ne').mpr hW
    have hS' := (eq_div_iff hl.ne').mpr hS
    rw [hdif, sqrt_mul_mul_of_nonneg hz.le hzL.le]
    apply (mul_right_inj' (show √z * √(z + l) * √(z + m) * l ^ 2 ≠ 0 by positivity)).mp
    field_simp
    rw [hU', hV', hW', hS']
    field_simp
    have hA : √(x + l) ^ 2 = √x ^ 2 + l := by rw [Real.sq_sqrt hxL.le, Real.sq_sqrt hx]
    have hB : √(y + l) ^ 2 = √y ^ 2 + l := by rw [Real.sq_sqrt hyL.le, Real.sq_sqrt hy.le]
    have hC : √(z + l) ^ 2 = √z ^ 2 + l := by rw [Real.sq_sqrt hzL.le, Real.sq_sqrt hz.le]
    have H := rg_addition_root_algebra hA hB hC
    linear_combination H +
        (√(z + l) ^ 2 * √x ^ 2 * √y ^ 2 - √z ^ 2 * √(x + l) ^ 2 * √(y + l) ^ 2) * hC
  have hxC : IsCarlsonArgument (x : ℂ) := by
    by_cases hh : x = 0
    · exact Or.inr (by simp [hh])
    · exact Or.inl (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx (Ne.symm hh)))
  have hG := two_mul_symmetricEllipticRG hxC (ofReal_mem_slitPlane.mpr hy)
      (ofReal_mem_slitPlane.mpr hz)
  have hGL := two_mul_symmetricEllipticRG (Or.inl (ofReal_mem_slitPlane.mpr hxL))
    (ofReal_mem_slitPlane.mpr hyL) (ofReal_mem_slitPlane.mpr hzL)
  have hGM := two_mul_symmetricEllipticRG (Or.inl (ofReal_mem_slitPlane.mpr hxM))
    (ofReal_mem_slitPlane.mpr hyM) (ofReal_mem_slitPlane.mpr hzM)
  rw [← inv_cpow_half_eq_cpow_neg_half, Carlson.ofReal_cpow_half hx,
    Carlson.ofReal_cpow_half hy.le, Carlson.ofReal_cpow_half hz.le] at hG
  rw [← inv_cpow_half_eq_cpow_neg_half, Carlson.ofReal_cpow_half hxL.le,
    Carlson.ofReal_cpow_half hyL.le, Carlson.ofReal_cpow_half hzL.le] at hGL
  rw [← inv_cpow_half_eq_cpow_neg_half, Carlson.ofReal_cpow_half hxM.le,
    Carlson.ofReal_cpow_half hyM.le, Carlson.ofReal_cpow_half hzM.le] at hGM
  have hRF := symmetricEllipticRF_add_symmetricEllipticRF hdom hl hm hmu
  have hRD := symmetricEllipticRD_add_of_nonneg hx hy hz hl hm hmu
  have hSC := congrArg (fun r : ℝ => (r : ℂ)) hscalar
  push_cast at hG hGL hGM hRF hRD hSC ⊢
  simp only [div_eq_mul_inv] at hSC hRD
  linear_combination hGL + hGM - hG + (z : ℂ) * hRF -
    (1 / 3 : ℂ) * ((x : ℂ) - z) * ((y : ℂ) - z) * hRD + hSC

/-- DLMF 19.26.8: `2R_G(x + λ, …) + 2R_G(x + μ, …) = 2R_G(x, y, z) + λ R_F(x + λ, …)
+ μ R_F(x + μ, …) + √(λ + μ + x + y + z)`, with `λ, μ` as in (19.26.1)–(19.26.2). -/
@[dlmf 19.26.E8]
theorem symmetricEllipticRG_add_symmetricEllipticRG {x y z l m : ℝ}
    (h : CarlsonNonnegDomain x y z) (hl : 0 < l)
    (hm : 0 < m)
    (hμ : x + m = (√((x + l) * y * z) + √(x * (y + l) * (z + l))) ^ 2 / l ^ 2) :
    2 * symmetricEllipticRG ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        2 * symmetricEllipticRG ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) =
      2 * symmetricEllipticRG x y z +
        l * symmetricEllipticRF ((x + l : ℝ) : ℂ) ((y + l : ℝ) : ℂ) ((z + l : ℝ) : ℂ) +
        m * symmetricEllipticRF ((x + m : ℝ) : ℂ) ((y + m : ℝ) : ℂ) ((z + m : ℝ) : ℂ) +
        ((√(l + m + x + y + z) : ℝ) : ℂ) := by
  by_cases hz0 : z = 0
  · rcases h with ⟨hx, hy, hz, hx0, hy0⟩
    subst z
    have hx' : 0 < x := by
      by_contra hh
      have hxx : x = 0 := by linarith
      exact (hx0 hxx).2.ne' rfl
    have hy' : 0 < y := by
      by_contra hh
      have hyy : y = 0 := by linarith
      exact (hy0 hyy).ne' rfl
    have hdom : CarlsonNonnegDomain x y 0 := ⟨hx, hy, le_rfl, hx0, hy0⟩
    have hp := (symmetricElliptic_addition_mu_perm hdom hl hμ).2
    have H := symmetricEllipticRG_add_of_nonneg (x := 0) (by norm_num) hx' hy' hl hm hp
    simpa only [ofReal_zero, zero_add, add_zero, symmetricEllipticRG_comm_left,
        symmetricEllipticRG_comm_right,
      symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right, add_comm, add_left_comm,
          add_assoc] using H
  · rcases h with ⟨hx, hy, hz, hx0, hy0⟩
    have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
    by_cases hyz : y = 0
    · subst y
      have hx' : 0 < x := by
        by_contra hh
        have hxx : x = 0 := by linarith
        exact (hx0 hxx).1.ne' rfl
      have hdom : CarlsonNonnegDomain x 0 z := ⟨hx, le_rfl, hz, hx0, hy0⟩
      have hp := (symmetricElliptic_addition_mu_perm hdom hl hμ).1
      have H := symmetricEllipticRG_add_of_nonneg (x := 0) (by norm_num) hx' hz' hl hm hp
      simpa only [ofReal_zero, zero_add, add_zero, symmetricEllipticRG_comm_left,
        symmetricEllipticRF_comm_left, add_comm, add_left_comm, add_assoc] using H
    · exact symmetricEllipticRG_add_of_nonneg hx (lt_of_le_of_ne hy (Ne.symm hyz)) hz' hl hm hμ

end DLMF.EllipticIntegrals
