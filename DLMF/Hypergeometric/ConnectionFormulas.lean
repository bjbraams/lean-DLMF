/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.LogConnectionsRecipGamma
public import DLMF.Hypergeometric.CubicTools
public import DLMFMathlib.Analysis.Complex.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Logarithmic and cubic connection formulas (DLMF §15.8)

## Main results

* `logarithmic_connection_one_div_one_sub`, `logarithmic_connection_one_sub`,
  `logarithmic_connection_one_sub_recip`: the logarithmic cases DLMF 15.8.9–15.8.11.
* `cubic_connection`: the cubic connection formula 15.8.32 on the ray `x < -1`.

## Implementation notes

The quadratic connection formulas 15.8.24–15.8.28 are in
`DLMF.Hypergeometric.QuadraticConnections`, which this module imports. The logarithmic formulas
are stated on intersections of convergence regions. Nonintegrality assumptions avoid products
involving the totalized value of digamma at its poles; the companion module
`DLMF.Hypergeometric.LogConnectionsRecipGamma` gives the formulas without these restrictions, using
derivatives of the entire reciprocal Gamma function. Finite sums use `range m`, including the empty
sum at `m = 0`.

The cubic connection formula 15.8.32 is proved in the variable `u = 1/ζ` with the tools of
`DLMF.Hypergeometric.CubicTools`: Goursat's cubic transformation near `u = 0`, the connection
15.10.17 continued in `a`, the identity theorem on `{Im u > 0, |u| < 1}`, and a check of
principal branches on the image of the ray `x < -1`.
-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Hypergeometric
/-- Formula under the stated hypotheses: `regularizedGaussHGFun a b (a + b + m) z = (1 / (Gamma (a
+ m) * Gamma (b + m))) * (∑ k ∈ Finset.range m, pochhammer a k * pochhammer b k * ((m - k -
1).factorial : ℂ)/ (k.factorial : ℂ) * (z - 1) ^ k) - (z - 1) ^ m / (Gamma a * Gamma b) * ∑' k : ℕ,
pochhammer (a + m) k * pochhammer (b + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * (1 -
z) ^ k * (log (1
- z) - digamma (k + 1) - digamma (k + m + 1)+ digamma (a + k + m) + digamma (b + k + m))`. -/
@[dlmf 15.8.E10]
theorem logarithmic_connection_one_sub {a b z : ℂ} (m : ℕ)
    (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (hb : ∀ k : ℕ, b ≠ -(k : ℂ))
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    regularizedGaussHGFun a b (a + b + m) z =
      (1 / (Gamma (a + m) * Gamma (b + m))) *
        (∑ k ∈ Finset.range m, pochhammer a k * pochhammer b k * ((m - k - 1).factorial : ℂ)/
          (k.factorial : ℂ) * (z - 1) ^ k) -
      (z - 1) ^ m / (Gamma a * Gamma b) * ∑' k : ℕ,
        pochhammer (a + m) k * pochhammer (b + m) k /
            ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
          (1 - z) ^ k * (log (1 - z) - digamma (k + 1) - digamma (k + m + 1)+
            digamma (a + k + m) + digamma (b + k + m)) := by
  rw [logarithmic_connection_one_sub_recipGamma m hz hw]
  congr 1
  simp only [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hA := DLMF.Gamma.recip_Gamma_mul_digamma_add_nat (k + m)
    (not_neg_nat_add_nat ha (k + m))
  have hB := DLMF.Gamma.recip_Gamma_mul_digamma_add_nat (k + m)
    (not_neg_nat_add_nat hb (k + m))
  simp only [Nat.cast_add, ← add_assoc] at hA hB
  linear_combination
    -(pochhammer (a + m) k * pochhammer (b + m) k /
      ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * (1 - z) ^ k * (Gamma b)⁻¹) * hA -
    (pochhammer (a + m) k * pochhammer (b + m) k /
      ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * (1 - z) ^ k * (Gamma a)⁻¹) * hB


/-- Formula under the stated hypotheses: `regularizedGaussHGFun a (a + m) c z = (1 - z) ^ (-a) /
(Gamma (a + m) * Gamma (c - a)) * (∑ k ∈ Finset.range m, pochhammer a k * pochhammer (c - a - m) k *
((m - k - 1).factorial : ℂ)/ (k.factorial : ℂ) * ((z - 1)⁻¹) ^ k) + (-1 : ℂ) ^ m * (1 - z) ^ (-a -
m) / (Gamma a * Gamma (c - a - m)) * ∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k * (log (1 - z) + digamma (k + 1) +
digamma (k + m + 1) - digamma (a + k + m) - digamma (c - a + k))`. -/
@[dlmf 15.8.E9]
theorem logarithmic_connection_one_div_one_sub {a c z : ℂ} (m : ℕ)
    (ha : ∀ k : ℤ, a ≠ (k : ℂ)) (hca : ∀ k : ℤ, c - a ≠ (k : ℂ))
    (hz : ‖z‖ < 1) (hw : 1 < ‖1 - z‖) :
    regularizedGaussHGFun a (a + m) c z =
      (1 - z) ^ (-a) / (Gamma (a + m) * Gamma (c - a)) *
        (∑ k ∈ Finset.range m, pochhammer a k * pochhammer (c - a - m) k *
            ((m - k - 1).factorial : ℂ)/
          (k.factorial : ℂ) * ((z - 1)⁻¹) ^ k) +
      (-1 : ℂ) ^ m * (1 - z) ^ (-a - m) / (Gamma a * Gamma (c - a - m)) *
        ∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          (log (1 - z) + digamma (k + 1) + digamma (k + m + 1) - digamma (a + k + m) -
              digamma (c - a + k))
            := by
  have h1z : 1 - z ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hz1 : z - 1 ≠ 0 := by intro h; apply h1z; linear_combination -h
  have hzlt : ‖z‖ < ‖z - 1‖ := by rw [norm_sub_rev]; linarith
  have hζ : ‖z / (z - 1)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith [norm_nonneg z])]; exact hzlt
  have h1ζ : 1 - z / (z - 1) = (1 - z)⁻¹ := by field_simp; ring
  have hζ1 : z / (z - 1) - 1 = (z - 1)⁻¹ := by field_simp; ring
  have h1ζn : ‖1 - z / (z - 1)‖ < 1 := by
    rw [h1ζ, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have ha' : ∀ k : ℕ, a ≠ -(k : ℂ) := fun k h => ha (-k) (by rw [h]; push_cast; ring)
  have hb' : ∀ k : ℕ, c - a - m ≠ -(k : ℂ) := fun k h =>
    hca (m - k) (by push_cast; linear_combination h)
  have hp := regularized_pfaff a (a + m) c hz (by rwa [show z / (z - 1) = z / (z - 1) from rfl])
  rw [hp, show c - (a + m) = c - a - m by ring]
  have hE := logarithmic_connection_one_sub (a := a) (b := c - a - m) (z := z / (z - 1)) m ha' hb'
    hζ h1ζn
  rw [show a + (c - a - m) + m = c by ring, h1ζ, hζ1, show c - a - m + m = c - a by ring] at hE
  rw [hE]
  have hlog : log (1 - z)⁻¹ = -log (1 - z) := by
    rw [log_inv]
    · intro h
      have hre : 0 < (1 - z).re := by
        have := (re_le_norm z).trans_lt hz
        simp only [sub_re, one_re]; linarith
      have := (arg_eq_pi_iff.mp h).1
      linarith
  rw [hlog]
  have hpow : (1 - z) ^ (-a - m) = (1 - z) ^ (-a) * ((1 - z)⁻¹) ^ m := by
    rw [cpow_sub _ _ h1z, cpow_natCast, inv_pow, div_eq_mul_inv]
  have hzm : ((z - 1)⁻¹) ^ m = (-1) ^ m * ((1 - z)⁻¹) ^ m := by
    rw [show z - 1 = -(1 - z) by ring, inv_neg, neg_pow]
  rw [hpow, hzm]
  have hdig : ∀ k : ℕ, digamma (c - a - m + k + m) = digamma (c - a + k) := fun k => by
    congr 1; ring
  simp only [hdig]
  rw [show (∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          (log (1 - z) + digamma (k + 1) + digamma (k + m + 1) - digamma (a + k + m) -
            digamma (c - a + k))) =
      -∑' k : ℕ, pochhammer (a + m) k * pochhammer (c - a) k /
          ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) * ((1 - z)⁻¹) ^ k *
          (-log (1 - z) - digamma (k + 1) - digamma (k + m + 1) + digamma (a + k + m) +
            digamma (c - a + k)) by
    rw [← tsum_neg]; exact tsum_congr fun k => by ring]
  ring

/-- Formula under the stated hypotheses: `regularizedGaussHGFun a b (a + b + m) z = z ^ (-a) /
Gamma (a + m) * (∑ k ∈ Finset.range m, pochhammer a k * ((m - k - 1).factorial : ℂ)/ ((k.factorial :
ℂ) * Gamma (b + m - k)) * (1 - 1 / z) ^ k) - z ^ (-a) / Gamma a * ∑' k : ℕ, pochhammer (a + m) k /
((k.factorial : ℂ) * ((k + m).factorial : ℂ) * Gamma (b - k)) * (-1 : ℂ) ^ k * (1 - 1 / z) ^
(k + m) * (log ((1 - z) / z) - digamma (k + 1) - digamma (k + m + 1)+ digamma (a + k + m) +
digamma (b - k))`. -/
@[dlmf 15.8.E11]
theorem logarithmic_connection_one_sub_recip {a b z : ℂ} (m : ℕ)
    (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (hb : ∀ k : ℤ, b ≠ (k : ℂ))
    (hz : ‖z‖ < 1) (hw : ‖1 - 1 / z‖ < 1) :
    regularizedGaussHGFun a b (a + b + m) z =
      z ^ (-a) / Gamma (a + m) *
        (∑ k ∈ Finset.range m, pochhammer a k * ((m - k - 1).factorial : ℂ)/
          ((k.factorial : ℂ) * Gamma (b + m - k)) * (1 - 1 / z) ^ k) -
      z ^ (-a) / Gamma a * ∑' k : ℕ,
        pochhammer (a + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ) * Gamma (b - k)) *
          (-1 : ℂ) ^ k * (1 - 1 / z) ^ (k + m) *
              (log ((1 - z) / z) - digamma (k + 1) - digamma (k + m + 1)+
            digamma (a + k + m) + digamma (b - k)) := by
  rw [logarithmic_connection_one_sub_recip_recipGamma m hz hw]
  congr 1
  simp only [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have hA := DLMF.Gamma.recip_Gamma_mul_digamma_add_nat (k + m)
    (not_neg_nat_add_nat ha (k + m))
  have hB := DLMF.Gamma.recipGammaDeriv_one_eq (not_neg_nat_of_not_int_sub hb k)
  simp only [Nat.cast_add, ← add_assoc] at hA
  linear_combination
    -(pochhammer (a + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
      (-1 : ℂ) ^ k * (1 - 1 / z) ^ (k + m) * (Gamma (b - k))⁻¹) * hA -
    (pochhammer (a + m) k / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) *
      (-1 : ℂ) ^ k * (1 - 1 / z) ^ (k + m) * (Gamma a)⁻¹) * hB


/-- DLMF 15.8.32 on the ray `x < -1`, for all `a` with `2a + 2/3, a + 1/3 ∉ -ℕ`. -/
@[dlmf 15.8.E32]
theorem cubic_connection {a : ℂ} {x : ℝ} (hx : x < -1)
    (hc : ∀ k : ℕ, 2 * a + 2 / 3 ≠ -(k : ℂ)) (ha : ∀ k : ℕ, a + 1 / 3 ≠ -(k : ℂ)) :
    let z : ℂ := x
    let ζ := exp (2 * Real.pi * I / 3) * (1 - z) / (z - exp (4 * Real.pi * I / 3))
    (1 - z ^ 3) ^ a / (-z) ^ (3 * a) *
      (₂F₁ a (a + 1 / 3) (2 / 3) ((z⁻¹) ^ 3) / (Gamma (a + 2 / 3) * Gamma (2 / 3)) +
        exp (Real.pi * I / 3) / (z * Gamma a * Gamma (4 / 3)) *
            ₂F₁ (a + 1 / 3) (a + 2 / 3) (4 / 3) ((z⁻¹) ^
          3)) =
      (3 : ℂ) ^ (3 * a / 2 + 1 / 2) * exp (a * Real.pi * I / 2) * Gamma (a + 1 / 3) * (1 - ζ) ^ a /
        (2 * Real.pi * Gamma (2 * a + 2 / 3) * (-ζ) ^ (2 * a)) *
            ₂F₁ (a + 1 / 3) (3 * a) (2 * a + 2 / 3) (1
          / ζ) := by
  intro z ζ
  simp only [ζ, z, CubicTransformation.exp_two_pi_I_div_three,
      CubicTransformation.exp_four_pi_I_div_three]
  have ht : ((Real.sqrt 3 : ℂ) * I) ^ 2 = -3 := CubicTransformation.sqrt_three_mul_I_sq
  set t : ℂ := (Real.sqrt 3 : ℂ) * I with htdef
  set X : ℂ := (x : ℂ) with hXdef
  have him_t : t.im = Real.sqrt 3 := by simp [htdef]
  have hre_t : t.re = 0 := by simp [htdef]
  have hω : -1 + t ≠ 0 := by
    intro h; have := congrArg im h; simp [him_t] at this
  have h1 : 1 - X ≠ 0 := by
    intro h; have := congrArg re h; simp [hXdef] at this; linarith
  have hxm : 2 * X + 1 + t ≠ 0 := by
    intro h; have := congrArg im h; simp [him_t, hXdef] at this
  have hX0 : X ≠ 0 := by rw [hXdef]; exact_mod_cast (show x ≠ 0 by linarith)
  -- the point `u = 1/ζ`
  set Y : ℝ := -(Real.sqrt 3 / 2) * (x + 1) / (1 - x) with hY
  have hu : 1 / ((-1 + t) / 2 * (1 - X) / (X - (-1 - t) / 2)) = 1 / 2 - t / 2 * (X + 1) / (1 - X) :=
    CubicTransformation.segment_inv ht hω h1 hxm
  set u : ℂ := 1 / 2 - t / 2 * (X + 1) / (1 - X) with hudef
  have huY : u = 1 / 2 + (Y : ℂ) * I := by
    rw [hudef, hY, htdef, hXdef]; push_cast; ring
  have hY0 : 0 < Y := by
    rw [hY]; apply div_pos _ (by linarith)
    nlinarith [CubicTransformation.sqrt_three_pos]
  have hY1 : Y < Real.sqrt 3 / 2 := by
    rw [hY, div_lt_iff₀ (by linarith)]; nlinarith [CubicTransformation.sqrt_three_pos]
  have hure : u.re = 1 / 2 := by rw [huY]; simp
  have huim : 0 < u.im := by rw [huY]; simpa using hY0
  have hun : ‖u‖ < 1 := by
    have hns : normSq u < 1 := by
      rw [huY, normSq_apply]; simp
      nlinarith [CubicTransformation.sqrt_three_sq, CubicTransformation.sqrt_three_pos]
    rw [normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg u]
  have hu0 : u ≠ 0 := by rintro h; rw [h] at huim; simp at huim
  have hζ : (-1 + t) / 2 * (1 - X) / (X - (-1 - t) / 2) = 1 / u := by
    rw [← hu, one_div_one_div]
  rw [hu, hζ]
  have hmain := CubicTransformation.cubic_upper_half hc ha huim hun
  rw [← htdef, CubicTransformation.segment_variable ht h1 hX0] at hmain
  have hrel := CubicTransformation.segment_relation ht h1 hX0 hu0
  have hcp := CubicTransformation.cpow (a := a) hx hure huim hun (by rw [← htdef]; exact hrel)
  rw [← htdef] at hcp
  have hB : ₂F₁ a (a + 1 / 3) (2 / 3) (X⁻¹ ^ 3) / (Gamma (a + 2 / 3) * Gamma (2 / 3)) +
      exp (Real.pi * I / 3) / (X * Gamma a * Gamma (4 / 3)) *
        ₂F₁ (a + 1 / 3) (a + 2 / 3) (4 / 3) (X⁻¹ ^ 3) =
      Real.sqrt 3 * Gamma (a + 1 / 3) / (2 * π * Gamma (2 * a + 2 / 3)) *
        (1 + (-1 - t) / 2 * u) ^ (3 * a) * ₂F₁ (a + 1 / 3) (3 * a) (2 * a + 2 / 3) u := by
    rw [← hmain]; ring
  rw [hB]
  linear_combination (Gamma (a + 1 / 3) / (2 * π * Gamma (2 * a + 2 / 3)) *
    ₂F₁ (a + 1 / 3) (3 * a) (2 * a + 2 / 3) u) * hcp

end DLMF.Hypergeometric
