/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.PeriodsPolesZeros

/-!
# Theta products and Jacobi addition formulas

Mixed theta-function product identities `θ_p(0)θ_q(0) θ_p(u+v)θ_q(u-v) = …`, derived from
Watson's formulas (DLMF 20.7.13) and the Landen-type products, and the addition theorems
DLMF 22.8.1–22.8.12 for the twelve Jacobian elliptic functions that follow from them.

## Main results

* `jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub`,
  `jacobiThetaThreeTau_add_mul_jacobiThetaFourTau_sub`,
  `jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub`: mixed theta addition identities.
* `jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub`,
  `jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub`,
  `jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub`: forms of DLMF 20.7.6–20.7.9.
* `jacobiThetaTau_zero_ne_zero_and_pow_four`: nonvanishing of the theta constants and Jacobi's
  identity `θ₃⁴ = θ₂⁴ + θ₄⁴`.
* `jacobiSn_add`, `jacobiCn_add`, `jacobiDn_add`: the addition theorems DLMF 22.8.1–22.8.3.
* `jacobiCd_add`, `jacobiSd_add`, `jacobiNd_add`, `jacobiDc_add`, `jacobiNc_add`,
  `jacobiSc_add`, `jacobiNs_add`, `jacobiDs_add`, `jacobiCs_add`: the quotient addition
  theorems DLMF 22.8.4–22.8.12.

## Implementation notes

The addition theorems hold at points `u`, `v` where the functions involved are finite
(`IsJacobiRegular`) and the printed denominator is nonzero.
-/

public section

open Complex DLMF.Elliptic

open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaOneTau (x - π / 2) τ =
-jacobiThetaTwoTau x τ`. -/
private lemma jacobiThetaOneTau_sub_pi_div_two (x τ : ℂ) :
    jacobiThetaOneTau (x - π / 2) τ = -jacobiThetaTwoTau x τ := by
  rw [jacobiThetaOneTau, sub_add_cancel]

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaThreeTau (x - π / 2) τ
= jacobiThetaFourTau x τ`. -/
private lemma jacobiThetaThreeTau_sub_pi_div_two (x τ : ℂ) :
    jacobiThetaThreeTau (x - π / 2) τ = jacobiThetaFourTau x τ := by
  rw [jacobiThetaFourTau, show x + π / 2 = (x - π / 2) + π by ring, jacobiThetaThreeTau_add_pi]

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaTwoTau (x - π / 2) τ =
jacobiThetaOneTau x τ`. -/
private lemma jacobiThetaTwoTau_sub_pi_div_two (x τ : ℂ) :
    jacobiThetaTwoTau (x - π / 2) τ = jacobiThetaOneTau x τ := by
  rw [jacobiThetaOneTau, show x + π / 2 = (x - π / 2) + π by ring, jacobiThetaTwoTau_add_pi,
    neg_neg]

/-- Mixed addition identity (pairs `{1,4}`, `{2,3}`):
`θ₂(0)θ₃(0) θ₁(u+v)θ₄(u-v) = θ₁θ₄(u) θ₂θ₃(v) + θ₂θ₃(u) θ₁θ₄(v)`. -/
theorem jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoTau 0 τ * jacobiThetaThreeTau 0 τ *
        (jacobiThetaOneTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaOneTau u τ * jacobiThetaFourTau u τ *
          (jacobiThetaTwoTau v τ * jacobiThetaThreeTau v τ) +
        jacobiThetaTwoTau u τ * jacobiThetaThreeTau u τ *
          (jacobiThetaOneTau v τ * jacobiThetaFourTau v τ) := by
  have h := DLMF.Theta.jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub u v τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau] at h
  exact h

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaThreeTau z τ *
jacobiThetaFourTau w τ = jacobiThetaFourTau (z + w) (2 * τ) * jacobiThetaFourTau (z - w) (2 *
τ) - jacobiThetaOneTau (z + w) (2 * τ) * jacobiThetaOneTau (z - w) (2 * τ)`. -/
private lemma jacobiThetaThreeTau_mul_jacobiThetaFourTau_eq_two_mul (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ * jacobiThetaFourTau w τ =
      jacobiThetaFourTau (z + w) (2 * τ) * jacobiThetaFourTau (z - w) (2 * τ) -
        jacobiThetaOneTau (z + w) (2 * τ) * jacobiThetaOneTau (z - w) (2 * τ) := by
  have h := DLMF.Theta.jacobiThetaThreeTau_mul_jacobiThetaThreeTau z (w + π / 2) τ hτ
  rw [jacobiThetaThreeTau_add_pi_div_two, show z + (w + π / 2) = (z + w) + π / 2 by ring,
    show z - (w + π / 2) = (z - w) - π / 2 by ring, jacobiThetaThreeTau_add_pi_div_two,
    jacobiThetaThreeTau_sub_pi_div_two, jacobiThetaTwoTau_add_pi_div_two,
        jacobiThetaTwoTau_sub_pi_div_two] at h
  linear_combination h

/-- Mixed addition identity (pairs `{3,4}`, `{1,2}`). -/
theorem jacobiThetaThreeTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau 0 τ * jacobiThetaFourTau 0 τ *
        (jacobiThetaThreeTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaThreeTau u τ * jacobiThetaFourTau u τ *
          (jacobiThetaThreeTau v τ * jacobiThetaFourTau v τ) -
        jacobiThetaOneTau u τ * jacobiThetaTwoTau u τ *
          (jacobiThetaOneTau v τ * jacobiThetaTwoTau v τ) := by
  have F := jacobiThetaThreeTau_mul_jacobiThetaFourTau_eq_two_mul (u + v) (u - v) τ hτ
  rw [show u + v + (u - v) = 2 * u by ring, show u + v - (u - v) = 2 * v by ring] at F
  have l0 := DLMF.Theta.jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
  have l4u := DLMF.Theta.jacobiThetaThreeTau_mul_jacobiThetaFourTau u τ hτ
  have l4v := DLMF.Theta.jacobiThetaThreeTau_mul_jacobiThetaFourTau v τ hτ
  have l1u := DLMF.Theta.jacobiThetaOneTau_mul_jacobiThetaTwoTau u τ hτ
  have l1v := DLMF.Theta.jacobiThetaOneTau_mul_jacobiThetaTwoTau v τ hτ
  simp only [DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at l0 l4u l4v l1u l1v
  rw [l0, l4u, l4v, l1u, l1v, F]; ring

/-- Mixed addition identity (pairs `{2,4}`, `{1,3}`). -/
theorem jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoTau 0 τ * jacobiThetaFourTau 0 τ *
        (jacobiThetaTwoTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaTwoTau u τ * jacobiThetaFourTau u τ *
          (jacobiThetaTwoTau v τ * jacobiThetaFourTau v τ) -
        jacobiThetaOneTau u τ * jacobiThetaThreeTau u τ *
          (jacobiThetaOneTau v τ * jacobiThetaThreeTau v τ) := by
  have h := DLMF.Theta.jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub u v τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaFourNullTau] at h
  exact h

/-- `θ₄(0)² θ₄(u+v) θ₄(u-v) = θ₄(u)² θ₄(v)² - θ₁(u)² θ₁(v)²` (alternative form of 20.7.9). -/
theorem jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourTau 0 τ ^ 2 * (jacobiThetaFourTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaFourTau u τ ^ 2 * jacobiThetaFourTau v τ ^ 2 -
        jacobiThetaOneTau u τ ^ 2 * jacobiThetaOneTau v τ ^ 2 := by
  have h9 := DLMF.Theta.jacobiThetaFourTau_add_mul_sub u v τ hτ
  have a2u := DLMF.Theta.jacobiTheta_sq_three_four u τ hτ
  have a2v := DLMF.Theta.jacobiTheta_sq_three_four v τ hτ
  have a3u := DLMF.Theta.jacobiTheta_sq_two_four u τ hτ
  have a3v := DLMF.Theta.jacobiTheta_sq_two_four v τ hτ
  have j := DLMF.Theta.jacobiThetaNull_fourth_power τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at h9 a2u a2v a3u a3v j
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  have hc : jacobiThetaFourTau 0 τ ^ 4 ≠ 0 := pow_ne_zero _ h4
  apply mul_left_cancel₀ hc
  set a := jacobiThetaTwoTau 0 τ
  set b := jacobiThetaThreeTau 0 τ
  set c := jacobiThetaFourTau 0 τ
  linear_combination c ^ 4 * h9 -
    (b ^ 2 * jacobiThetaFourTau v τ ^ 2 - a ^ 2 * jacobiThetaOneTau v τ ^ 2) * a2u
    - c ^ 2 * jacobiThetaThreeTau u τ ^ 2 * a2v
    + (a ^ 2 * jacobiThetaFourTau v τ ^ 2 - b ^ 2 * jacobiThetaOneTau v τ ^ 2) * a3u
    + c ^ 2 * jacobiThetaTwoTau u τ ^ 2 * a3v
    + (jacobiThetaFourTau u τ ^ 2 * jacobiThetaFourTau v τ ^ 2 -
      jacobiThetaOneTau u τ ^ 2 * jacobiThetaOneTau v τ ^ 2) * j

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaArgument (u + v) k =
jacobiThetaArgument u k + jacobiThetaArgument v k`. -/
lemma jacobiThetaArgument_add (u v k : ℂ) : jacobiThetaArgument (u + v) k =
    jacobiThetaArgument u k + jacobiThetaArgument v k := by
  simp only [jacobiThetaArgument]; ring

/-- Nonvanishing under the stated hypotheses:
`jacobiThetaFourTau (jacobiThetaArgument z k) (jacobiTau k) ≠ 0`. -/
lemma jacobiThetaFourTau_jacobiThetaArgument_ne_zero {z k : ℂ} (h : IsJacobiRegular .n z k) :
    jacobiThetaFourTau (jacobiThetaArgument z k) (jacobiTau k) ≠ 0 := by
  intro h'; apply h; simp [jacobiLetterTheta, h']

local notation "θ₁" => jacobiThetaOneTau
local notation "θ₂" => jacobiThetaTwoTau
local notation "θ₃" => jacobiThetaThreeTau
local notation "θ₄" => jacobiThetaFourTau

/-- Identity under the stated parameter and domain assumptions: `θ₄ (x - π / 2) τ = θ₃ x τ`. -/
private lemma jacobiThetaFourTau_sub_pi_div_two (x τ : ℂ) : θ₄ (x - π / 2) τ = θ₃ x τ := by
  rw [jacobiThetaFourTau, sub_add_cancel]

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₃ 0 τ * (θ₂ (x + y) τ *
θ₃ (x - y) τ) = θ₂ x τ * θ₃ x τ * (θ₂ y τ * θ₃ y τ) - θ₁ x τ * θ₄ x τ * (θ₁ y τ * θ₄ y τ)`. -/
theorem jacobiThetaTwoTau_add_mul_jacobiThetaThreeTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₃ 0 τ * (θ₂ (x + y) τ * θ₃ (x - y) τ) =
      θ₂ x τ * θ₃ x τ * (θ₂ y τ * θ₃ y τ) - θ₁ x τ * θ₄ x τ * (θ₁ y τ * θ₄ y τ) := by
  have h := jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub x (y + π / 2) τ hτ
  rw [show x + (y + π / 2) = (x + y) + π / 2 by ring,
    show x - (y + π / 2) = (x - y) - π / 2 by ring,
    jacobiThetaOneTau_add_pi_div_two, jacobiThetaFourTau_sub_pi_div_two,
        jacobiThetaOneTau_add_pi_div_two,
    jacobiThetaTwoTau_add_pi_div_two, jacobiThetaThreeTau_add_pi_div_two,
        jacobiThetaFourTau_add_pi_div_two] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₃ 0 τ * (θ₃ (x + y) τ *
θ₂ (x - y) τ) = θ₂ x τ * θ₃ x τ * (θ₂ y τ * θ₃ y τ) + θ₁ x τ * θ₄ x τ * (θ₁ y τ * θ₄ y τ)`. -/
lemma jacobiThetaThreeTau_add_mul_jacobiThetaTwoTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₃ 0 τ * (θ₃ (x + y) τ * θ₂ (x - y) τ) =
      θ₂ x τ * θ₃ x τ * (θ₂ y τ * θ₃ y τ) + θ₁ x τ * θ₄ x τ * (θ₁ y τ * θ₄ y τ) := by
  have h := jacobiThetaTwoTau_add_mul_jacobiThetaThreeTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₃ 0 τ * (θ₄ (x + y) τ *
θ₁ (x - y) τ) = θ₁ x τ * θ₄ x τ * (θ₂ y τ * θ₃ y τ) - θ₂ x τ * θ₃ x τ * (θ₁ y τ * θ₄ y τ)`. -/
lemma jacobiThetaFourTau_add_mul_jacobiThetaOneTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₃ 0 τ * (θ₄ (x + y) τ * θ₁ (x - y) τ) =
      θ₁ x τ * θ₄ x τ * (θ₂ y τ * θ₃ y τ) - θ₂ x τ * θ₃ x τ * (θ₁ y τ * θ₄ y τ) := by
  have h := jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₄ 0 τ * (θ₄ (x + y) τ *
θ₂ (x - y) τ) = θ₂ x τ * θ₄ x τ * (θ₂ y τ * θ₄ y τ) + θ₁ x τ * θ₃ x τ * (θ₁ y τ * θ₃ y τ)`. -/
lemma jacobiThetaFourTau_add_mul_jacobiThetaTwoTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₄ 0 τ * (θ₄ (x + y) τ * θ₂ (x - y) τ) =
      θ₂ x τ * θ₄ x τ * (θ₂ y τ * θ₄ y τ) + θ₁ x τ * θ₃ x τ * (θ₁ y τ * θ₃ y τ) := by
  have h := jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₄ 0 τ * (θ₁ (x + y) τ *
θ₃ (x - y) τ) = θ₂ x τ * θ₄ x τ * (θ₁ y τ * θ₃ y τ) + θ₁ x τ * θ₃ x τ * (θ₂ y τ * θ₄ y τ)`. -/
theorem jacobiThetaOneTau_add_mul_jacobiThetaThreeTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₄ 0 τ * (θ₁ (x + y) τ * θ₃ (x - y) τ) =
      θ₂ x τ * θ₄ x τ * (θ₁ y τ * θ₃ y τ) + θ₁ x τ * θ₃ x τ * (θ₂ y τ * θ₄ y τ) := by
  have h := jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub x (y + π / 2) τ hτ
  rw [show x + (y + π / 2) = (x + y) + π / 2 by ring,
    show x - (y + π / 2) = (x - y) - π / 2 by ring,
    jacobiThetaTwoTau_add_pi_div_two, jacobiThetaFourTau_sub_pi_div_two,
        jacobiThetaOneTau_add_pi_div_two,
    jacobiThetaTwoTau_add_pi_div_two, jacobiThetaThreeTau_add_pi_div_two,
        jacobiThetaFourTau_add_pi_div_two] at h
  linear_combination -h

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ * θ₄ 0 τ * (θ₃ (x + y) τ *
θ₁ (x - y) τ) = θ₁ x τ * θ₃ x τ * (θ₂ y τ * θ₄ y τ) - θ₂ x τ * θ₄ x τ * (θ₁ y τ * θ₃ y τ)`. -/
lemma jacobiThetaThreeTau_add_mul_jacobiThetaOneTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₂ 0 τ * θ₄ 0 τ * (θ₃ (x + y) τ * θ₁ (x - y) τ) =
      θ₁ x τ * θ₃ x τ * (θ₂ y τ * θ₄ y τ) - θ₂ x τ * θ₄ x τ * (θ₁ y τ * θ₃ y τ) := by
  have h := jacobiThetaOneTau_add_mul_jacobiThetaThreeTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `θ₃ 0 τ * θ₄ 0 τ * (θ₄ (x + y) τ *
θ₃ (x - y) τ) = θ₃ x τ * θ₄ x τ * (θ₃ y τ * θ₄ y τ) + θ₁ x τ * θ₂ x τ * (θ₁ y τ * θ₂ y τ)`. -/
private lemma jacobiThetaFourTau_add_mul_jacobiThetaThreeTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₃ 0 τ * θ₄ 0 τ * (θ₄ (x + y) τ * θ₃ (x - y) τ) =
      θ₃ x τ * θ₄ x τ * (θ₃ y τ * θ₄ y τ) + θ₁ x τ * θ₂ x τ * (θ₁ y τ * θ₂ y τ) := by
  have h := jacobiThetaThreeTau_add_mul_jacobiThetaFourTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

/-- Identity under the stated parameter and domain assumptions: `jacobiThetaShiftFactor (x + y) τ *
jacobiThetaShiftFactor (x - y) τ = jacobiThetaShiftFactor x τ ^ 2`. -/
private lemma jacobiThetaShiftFactor_add_mul_sub (x y τ : ℂ) :
    jacobiThetaShiftFactor (x + y) τ * jacobiThetaShiftFactor (x - y) τ =
        jacobiThetaShiftFactor x τ ^ 2 := by
  simp only [jacobiThetaShiftFactor, sq, ← exp_add]; congr 1; ring

/-- Identity under the stated parameter and domain assumptions: `θ₃ 0 τ * θ₄ 0 τ * (θ₂ (x + y) τ *
θ₁ (x - y) τ) = θ₁ x τ * θ₂ x τ * (θ₃ y τ * θ₄ y τ) - θ₃ x τ * θ₄ x τ * (θ₁ y τ * θ₂ y τ)`. -/
lemma jacobiThetaTwoTau_add_mul_jacobiThetaOneTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₃ 0 τ * θ₄ 0 τ * (θ₂ (x + y) τ * θ₁ (x - y) τ) =
      θ₁ x τ * θ₂ x τ * (θ₃ y τ * θ₄ y τ) - θ₃ x τ * θ₄ x τ * (θ₁ y τ * θ₂ y τ) := by
  have h := jacobiThetaThreeTau_add_mul_jacobiThetaFourTau_sub (x + π * τ / 2) y τ hτ
  rw [show x + π * τ / 2 + y = (x + y) + π * τ / 2 by ring,
    show x + π * τ / 2 - y = (x - y) + π * τ / 2 by ring, jacobiThetaThreeTau_add_pi_mul_div_two,
    jacobiThetaFourTau_add_pi_mul_div_two, jacobiThetaThreeTau_add_pi_mul_div_two,
        jacobiThetaFourTau_add_pi_mul_div_two,
    jacobiThetaOneTau_add_pi_mul_div_two, jacobiThetaTwoTau_add_pi_mul_div_two] at h
  have hm := jacobiThetaShiftFactor_add_mul_sub x y τ
  have hS : I * jacobiThetaShiftFactor x τ ^ 2 ≠ 0 :=
    mul_ne_zero I_ne_zero (pow_ne_zero _ (exp_ne_zero _))
  apply mul_left_cancel₀ hS
  linear_combination h - I * θ₃ 0 τ * θ₄ 0 τ * (θ₂ (x + y) τ * θ₁ (x - y) τ) * hm

/-- Identity under the stated parameter and domain assumptions: `θ₃ 0 τ * θ₄ 0 τ * (θ₁ (x + y) τ *
θ₂ (x - y) τ) = θ₁ x τ * θ₂ x τ * (θ₃ y τ * θ₄ y τ) + θ₃ x τ * θ₄ x τ * (θ₁ y τ * θ₂ y τ)`. -/
theorem jacobiThetaOneTau_add_mul_jacobiThetaTwoTau_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    θ₃ 0 τ * θ₄ 0 τ * (θ₁ (x + y) τ * θ₂ (x - y) τ) =
      θ₁ x τ * θ₂ x τ * (θ₃ y τ * θ₄ y τ) + θ₃ x τ * θ₄ x τ * (θ₁ y τ * θ₂ y τ) := by
  have h := jacobiThetaTwoTau_add_mul_jacobiThetaOneTau_sub x (-y) τ hτ
  rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOneTau_neg, jacobiThetaTwoTau_neg,
    jacobiThetaThreeTau_neg, jacobiThetaFourTau_neg] at h
  linear_combination h

section
variable (x y τ : ℂ) (hτ : 0 < τ.im)
include hτ

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ ≠ 0 ∧ θ₃ 0 τ ≠ 0 ∧ θ₄ 0 τ
≠ 0 ∧ θ₃ 0 τ ^ 4 = θ₂ 0 τ ^ 4 + θ₄ 0 τ ^ 4`. -/
theorem jacobiThetaTau_zero_ne_zero_and_pow_four :
    θ₂ 0 τ ≠ 0 ∧ θ₃ 0 τ ≠ 0 ∧ θ₄ 0 τ ≠ 0 ∧ θ₃ 0 τ ^ 4 = θ₂ 0 τ ^ 4 + θ₄ 0 τ ^ 4 := by
  have j := DLMF.Theta.jacobiThetaNull_fourth_power τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at j
  exact ⟨jacobiThetaTwoTau_zero_ne_zero hτ, jacobiThetaThreeTau_zero_ne_zero hτ,
    jacobiThetaFourTau_zero_ne_zero hτ, j⟩

/-- Identity under the stated parameter and domain assumptions: `θ₃ 0 τ ^ 2 * (θ₃ (x + y) τ * θ₃
(x - y) τ) = θ₃ x τ ^ 2 * θ₃ y τ ^ 2 + θ₁ x τ ^ 2 * θ₁ y τ ^ 2`. -/
theorem jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub : θ₃ 0 τ ^ 2 *
    (θ₃ (x + y) τ * θ₃ (x - y) τ) =
    θ₃ x τ ^ 2 * θ₃ y τ ^ 2 + θ₁ x τ ^ 2 * θ₁ y τ ^ 2 := by
  have h := DLMF.Theta.jacobiThetaThreeTau_add_mul_sub x y τ hτ
  have ex := DLMF.Theta.jacobiTheta_sq_three_four x τ hτ
  have ey := DLMF.Theta.jacobiTheta_sq_two_three y τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at h ex ey
  obtain ⟨-, -, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  apply mul_left_cancel₀ (pow_ne_zero 2 h4)
  linear_combination θ₃ 0 τ ^ 2 * h + θ₃ y τ ^ 2 * ex + θ₁ x τ ^ 2 * ey

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ ^ 2 * (θ₂ (x + y) τ * θ₂
(x - y) τ) = θ₂ x τ ^ 2 * θ₂ y τ ^ 2 - θ₁ x τ ^ 2 * θ₁ y τ ^ 2`. -/
theorem jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub : θ₂ 0 τ ^ 2 *
    (θ₂ (x + y) τ * θ₂ (x - y) τ) =
    θ₂ x τ ^ 2 * θ₂ y τ ^ 2 - θ₁ x τ ^ 2 * θ₁ y τ ^ 2 := by
  have h := DLMF.Theta.jacobiThetaTwoTau_add_mul_sub x y τ hτ
  have ex := DLMF.Theta.jacobiTheta_sq_two_four x τ hτ
  have ey := DLMF.Theta.jacobiTheta_sq_two_three y τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at h ex ey
  obtain ⟨-, -, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  apply mul_left_cancel₀ (pow_ne_zero 2 h4)
  linear_combination θ₂ 0 τ ^ 2 * h + θ₂ y τ ^ 2 * ex - θ₁ x τ ^ 2 * ey

/-- Identity under the stated parameter and domain assumptions: `θ₂ 0 τ ^ 2 * (θ₁ (x + y) τ * θ₁
(x - y) τ) = θ₁ x τ ^ 2 * θ₂ y τ ^ 2 - θ₂ x τ ^ 2 * θ₁ y τ ^ 2`. -/
private lemma jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two : θ₂ 0 τ ^ 2 *
    (θ₁ (x + y) τ * θ₁ (x - y) τ) =
    θ₁ x τ ^ 2 * θ₂ y τ ^ 2 - θ₂ x τ ^ 2 * θ₁ y τ ^ 2 := by
  have h := DLMF.Theta.jacobiThetaOneTau_add_mul_sub x y τ hτ
  have ex := DLMF.Theta.jacobiTheta_sq_two_three x τ hτ
  have ey := DLMF.Theta.jacobiTheta_sq_two_three y τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at h ex ey
  obtain ⟨-, -, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  apply mul_left_cancel₀ (pow_ne_zero 2 h4)
  linear_combination θ₂ 0 τ ^ 2 * h + θ₂ y τ ^ 2 * ex - θ₂ x τ ^ 2 * ey

/-- Identity under the stated parameter and domain assumptions: `θ₄ 0 τ ^ 2 * (θ₁ (x + y) τ * θ₁
(x - y) τ) = θ₁ x τ ^ 2 * θ₄ y τ ^ 2 - θ₄ x τ ^ 2 * θ₁ y τ ^ 2`. -/
lemma jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_four : θ₄ 0 τ ^ 2 *
    (θ₁ (x + y) τ * θ₁ (x - y) τ) =
    θ₁ x τ ^ 2 * θ₄ y τ ^ 2 - θ₄ x τ ^ 2 * θ₁ y τ ^ 2 := by
  have h := jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ
  have ex := DLMF.Theta.jacobiTheta_sq_two_four x τ hτ
  have ey := DLMF.Theta.jacobiTheta_sq_two_four y τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at ex ey
  obtain ⟨h2, -, -, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination θ₄ 0 τ ^ 2 * h - θ₁ x τ ^ 2 * ey + θ₁ y τ ^ 2 * ex

/-- Identity under the stated parameter and domain assumptions: `θ₄ 0 τ ^ 4 * (θ₂ (x + y) τ * θ₂
(x - y) τ) = θ₂ 0 τ ^ 2 * (θ₄ x τ ^ 2 * θ₄ y τ ^ 2) - θ₃ 0 τ ^ 2 * (θ₁ x τ ^ 2 * θ₄ y τ ^ 2 +
θ₄ x τ ^ 2 * θ₁ y τ ^ 2) + θ₂ 0 τ ^ 2 * (θ₁ x τ ^ 2 * θ₁ y τ ^ 2)`. -/
lemma jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub_four : θ₄ 0 τ ^ 4 *
    (θ₂ (x + y) τ * θ₂ (x - y) τ) =
    θ₂ 0 τ ^ 2 * (θ₄ x τ ^ 2 * θ₄ y τ ^ 2) -
      θ₃ 0 τ ^ 2 * (θ₁ x τ ^ 2 * θ₄ y τ ^ 2 + θ₄ x τ ^ 2 * θ₁ y τ ^ 2) +
      θ₂ 0 τ ^ 2 * (θ₁ x τ ^ 2 * θ₁ y τ ^ 2) := by
  have h := jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ
  have ex := DLMF.Theta.jacobiTheta_sq_two_four x τ hτ
  have ey := DLMF.Theta.jacobiTheta_sq_two_four y τ hτ
  simp only [DLMF.Theta.jacobiThetaTwoNullTau, DLMF.Theta.jacobiThetaThreeNullTau,
    DLMF.Theta.jacobiThetaFourNullTau] at ex ey
  obtain ⟨h2, -, -, j⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination θ₄ 0 τ ^ 4 * h + θ₁ x τ ^ 2 * θ₁ y τ ^ 2 * j -
    (θ₂ 0 τ ^ 2 * θ₄ y τ ^ 2 - θ₃ 0 τ ^ 2 * θ₁ y τ ^ 2) * ex - θ₄ 0 τ ^ 2 * θ₂ x τ ^ 2 * ey

end

/-- A nonzero Jacobi addition denominator gives a nonzero product of the shifted
theta factors for the `·n` quotients. -/
private theorem jacobiThetaFourTau_add_mul_sub_ne_zero {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : θ₄ x τ ≠ 0) (hy : θ₄ y τ ≠ 0)
    (hden : (1 - jacobiModulusOfTau τ ^ 2 *
      jacobiGlaisher .s .n x τ ^ 2 * jacobiGlaisher .s .n y τ ^ 2) ≠ 0) :
    θ₄ (x + y) τ * θ₄ (x - y) τ ≠ 0 := by
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  intro hzero
  apply hden
  simp only [jacobiModulusOfTau, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte]
  field_simp
  linear_combination -jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub x y τ hτ +
    θ₄ 0 τ ^ 2 * hzero

/-- A nonzero Jacobi addition denominator gives a nonzero product of the shifted
theta factors for the `·d` quotients. -/
private theorem jacobiThetaThreeTau_add_mul_sub_ne_zero {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : θ₃ x τ ≠ 0) (hy : θ₃ y τ ≠ 0)
    (hden : (1 + jacobiModulusOfTau τ ^ 2 * jacobiComodulusOfTau τ ^ 2 *
      jacobiGlaisher .s .d x τ ^ 2 * jacobiGlaisher .s .d y τ ^ 2) ≠ 0) :
    θ₃ (x + y) τ * θ₃ (x - y) τ ≠ 0 := by
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  intro hzero
  apply hden
  simp only [jacobiModulusOfTau, jacobiComodulusOfTau, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte]
  field_simp
  linear_combination -jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ +
    θ₃ 0 τ ^ 2 * hzero

/-- A nonzero Jacobi addition denominator gives a nonzero product of the shifted
theta factors for the `·c` quotients. -/
private theorem jacobiThetaTwoTau_add_mul_sub_ne_zero {x y τ : ℂ} (hτ : 0 < τ.im)
    (hx : θ₂ x τ ≠ 0) (hy : θ₂ y τ ≠ 0)
    (hden : (1 - jacobiComodulusOfTau τ ^ 2 *
      jacobiGlaisher .s .c x τ ^ 2 * jacobiGlaisher .s .c y τ ^ 2) ≠ 0) :
    θ₂ (x + y) τ * θ₂ (x - y) τ ≠ 0 := by
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  intro hzero
  apply hden
  simp only [jacobiComodulusOfTau, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte]
  field_simp
  linear_combination -jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ +
    θ₂ 0 τ ^ 2 * hzero

/-- DLMF 22.8.1: an addition theorem for `sn`, at points `u`, `v` where the functions
`·n` are finite (`IsJacobiRegular .n`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E1]
theorem jacobiSn_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .n u k) (hv : IsJacobiRegular .n v k)
    (hden : (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) ≠ 0) :
    jacobiSn (u + v) k =
      (jacobiSn u k * jacobiCn v k * jacobiDn v k + jacobiSn v k * jacobiCn u k *
        jacobiDn u k) / (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hu
  have hv' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hv
  rw [eq_div_iff hden]
  simp only [jacobiSn, jacobiCn, jacobiDn, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  have M := jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have N := jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have hD := jacobiThetaFourTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp : jacobiThetaFourTau (x + y) τ ≠ 0 := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(jacobiThetaTwoTau 0 τ * jacobiThetaThreeTau 0 τ *
    jacobiThetaOneTau (x + y) τ)) * N +
    jacobiThetaFourTau 0 τ ^ 2 * jacobiThetaFourTau (x + y) τ * M

/-- DLMF 22.8.2: an addition theorem for `cn`, at points `u`, `v` where the functions
`·n` are finite (`IsJacobiRegular .n`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E2]
theorem jacobiCn_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .n u k) (hv : IsJacobiRegular .n v k)
    (hden : (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) ≠ 0) :
    jacobiCn (u + v) k =
      (jacobiCn u k * jacobiCn v k - jacobiSn u k * jacobiDn u k * jacobiSn v k *
        jacobiDn v k) / (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hu
  have hv' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hv
  rw [eq_div_iff hden]
  simp only [jacobiSn, jacobiCn, jacobiDn, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  have M := jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have N := jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have hD := jacobiThetaFourTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp : jacobiThetaFourTau (x + y) τ ≠ 0 := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(jacobiThetaTwoTau 0 τ * jacobiThetaTwoTau (x + y) τ)) * N +
    jacobiThetaFourTau 0 τ * jacobiThetaFourTau (x + y) τ * M

/-- DLMF 22.8.3: an addition theorem for `dn`, at points `u`, `v` where the functions
`·n` are finite (`IsJacobiRegular .n`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E3]
theorem jacobiDn_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .n u k) (hv : IsJacobiRegular .n v k)
    (hden : (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) ≠ 0) :
    jacobiDn (u + v) k =
      (jacobiDn u k * jacobiDn v k - k ^ 2 * jacobiSn u k * jacobiCn u k * jacobiSn v k *
        jacobiCn v k) / (1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hu
  have hv' := jacobiThetaFourTau_jacobiThetaArgument_ne_zero hv
  rw [eq_div_iff hden]
  simp only [jacobiSn, jacobiCn, jacobiDn, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  have M := jacobiThetaThreeTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have N := jacobiThetaFourTau_add_mul_jacobiThetaFourTau_sub x y τ hτ
  have hD := jacobiThetaFourTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp : jacobiThetaFourTau (x + y) τ ≠ 0 := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(jacobiThetaThreeTau 0 τ * jacobiThetaThreeTau (x + y) τ)) * N +
    jacobiThetaFourTau 0 τ * jacobiThetaFourTau (x + y) τ * M

/-- Regularity of the `·d` quotients forces the associated third theta factor to be nonzero. -/
private theorem jacobiThetaThreeTau_argument_ne_zero {u k : ℂ}
    (h : IsJacobiRegular .d u k) :
    θ₃ (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
  intro hzero
  apply h
  simp [jacobiLetterTheta, hzero]

/-- Regularity of the `·c` quotients forces the associated second theta factor to be nonzero. -/
private theorem jacobiThetaTwoTau_argument_ne_zero {u k : ℂ}
    (h : IsJacobiRegular .c u k) :
    θ₂ (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
  intro hzero
  apply h
  simp [jacobiLetterTheta, hzero]

/-- DLMF 22.8.4: an addition theorem for `cd`, at points `u`, `v` where the functions
`·d` are finite (`IsJacobiRegular .d`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E4]
theorem jacobiCd_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .d u k) (hv : IsJacobiRegular .d v k)
    (hden : (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 * jacobiSd v k ^ 2) ≠ 0) :
    jacobiCd (u + v) k =
      (jacobiCd u k * jacobiCd v k - jacobiComodulus k ^ 2 * jacobiSd u k * jacobiNd u k *
        jacobiSd v k * jacobiNd v k) / (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 *
          jacobiSd v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaThreeTau_argument_ne_zero hu
  have hv' := jacobiThetaThreeTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiCd, jacobiSd, jacobiNd, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaThreeTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₂ (x + y) τ * θ₂ 0 τ)) *
      jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ +
    (θ₃ (x + y) τ * θ₃ 0 τ) * jacobiThetaTwoTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ

/-- DLMF 22.8.5: an addition theorem for `sd`, at points `u`, `v` where the functions
`·d` are finite (`IsJacobiRegular .d`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E5]
theorem jacobiSd_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .d u k) (hv : IsJacobiRegular .d v k)
    (hden : (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 * jacobiSd v k ^ 2) ≠ 0) :
    jacobiSd (u + v) k =
      (jacobiSd u k * jacobiCd v k * jacobiNd v k + jacobiSd v k * jacobiCd u k *
        jacobiNd u k) / (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 *
          jacobiSd v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaThreeTau_argument_ne_zero hu
  have hv' := jacobiThetaThreeTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiCd, jacobiSd, jacobiNd, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaThreeTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₂ 0 τ * θ₄ 0 τ * θ₁ (x + y) τ)) *
      jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ +
    (θ₃ 0 τ ^ 2 * θ₃ (x + y) τ) * jacobiThetaOneTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ

/-- DLMF 22.8.6: an addition theorem for `nd`, at points `u`, `v` where the functions
`·d` are finite (`IsJacobiRegular .d`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E6]
theorem jacobiNd_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .d u k) (hv : IsJacobiRegular .d v k)
    (hden : (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 * jacobiSd v k ^ 2) ≠ 0) :
    jacobiNd (u + v) k =
      (jacobiNd u k * jacobiNd v k + k ^ 2 * jacobiSd u k * jacobiCd u k * jacobiSd v k *
        jacobiCd v k) / (1 + k ^ 2 * jacobiComodulus k ^ 2 * jacobiSd u k ^ 2 *
          jacobiSd v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaThreeTau_argument_ne_zero hu
  have hv' := jacobiThetaThreeTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiCd, jacobiSd, jacobiNd, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaThreeTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₄ (x + y) τ * θ₄ 0 τ)) *
      jacobiThetaThreeTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ +
    (θ₃ (x + y) τ * θ₃ 0 τ) * jacobiThetaFourTau_add_mul_jacobiThetaThreeTau_sub x y τ hτ

/-- DLMF 22.8.7: an addition theorem for `dc`, at points `u`, `v` where the functions
`·c` are finite (`IsJacobiRegular .c`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E7]
theorem jacobiDc_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .c u k) (hv : IsJacobiRegular .c v k)
    (hden : (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 * jacobiSc v k ^ 2) ≠ 0) :
    jacobiDc (u + v) k =
      (jacobiDc u k * jacobiDc v k + jacobiComodulus k ^ 2 * jacobiSc u k * jacobiNc u k *
        jacobiSc v k * jacobiNc v k) / (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 *
          jacobiSc v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaTwoTau_argument_ne_zero hu
  have hv' := jacobiThetaTwoTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiDc, jacobiNc, jacobiSc, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaTwoTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₃ (x + y) τ * θ₃ 0 τ)) *
      jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ +
    (θ₂ (x + y) τ * θ₂ 0 τ) * jacobiThetaThreeTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ

/-- DLMF 22.8.8: an addition theorem for `nc`, at points `u`, `v` where the functions
`·c` are finite (`IsJacobiRegular .c`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E8]
theorem jacobiNc_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .c u k) (hv : IsJacobiRegular .c v k)
    (hden : (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 * jacobiSc v k ^ 2) ≠ 0) :
    jacobiNc (u + v) k =
      (jacobiNc u k * jacobiNc v k + jacobiSc u k * jacobiDc u k * jacobiSc v k *
        jacobiDc v k) / (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 * jacobiSc v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaTwoTau_argument_ne_zero hu
  have hv' := jacobiThetaTwoTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiDc, jacobiNc, jacobiSc, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaTwoTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₄ (x + y) τ * θ₄ 0 τ)) *
      jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ +
    (θ₂ (x + y) τ * θ₂ 0 τ) * jacobiThetaFourTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ

/-- DLMF 22.8.9: an addition theorem for `sc`, at points `u`, `v` where the functions
`·c` are finite (`IsJacobiRegular .c`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E9]
theorem jacobiSc_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .c u k) (hv : IsJacobiRegular .c v k)
    (hden : (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 * jacobiSc v k ^ 2) ≠ 0) :
    jacobiSc (u + v) k =
      (jacobiSc u k * jacobiDc v k * jacobiNc v k + jacobiSc v k * jacobiDc u k *
        jacobiNc u k) / (1 - jacobiComodulus k ^ 2 * jacobiSc u k ^ 2 * jacobiSc v k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' := jacobiThetaTwoTau_argument_ne_zero hu
  have hv' := jacobiThetaTwoTau_argument_ne_zero hv
  rw [eq_div_iff hden]
  rw [← (jacobi_inversion_k hk).2.1] at hden ⊢
  simp only [jacobiDc, jacobiNc, jacobiSc, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    jacobiComodulusOfTau, reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD := jacobiThetaTwoTau_add_mul_sub_ne_zero hτ hu' hv' hden
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₃ 0 τ * θ₄ 0 τ * θ₁ (x + y) τ)) *
      jacobiThetaTwoTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ +
    (θ₂ 0 τ ^ 2 * θ₂ (x + y) τ) * jacobiThetaOneTau_add_mul_jacobiThetaTwoTau_sub x y τ hτ

/-- DLMF 22.8.10: an addition theorem for `ns`, at points `u`, `v` where the functions
`·s` are finite (`IsJacobiRegular .s`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E10]
theorem jacobiNs_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .s u k) (hv : IsJacobiRegular .s v k)
    (hden : (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) ≠ 0) :
    jacobiNs (u + v) k =
      (jacobiNs u k * jacobiDs v k * jacobiCs v k - jacobiNs v k * jacobiDs u k *
        jacobiCs u k) / (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' : θ₁ (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hu; simp [jacobiLetterTheta, h']
  have hv' : θ₁ (jacobiThetaArgument v k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hv; simp [jacobiLetterTheta, h']
  rw [eq_div_iff hden]
  simp only [jacobiNs, jacobiDs, jacobiCs, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD : (θ₁ (x + y) τ * θ₁ (x - y) τ) ≠ 0 := by
    intro h0; apply hden
    field_simp
    linear_combination θ₄ 0 τ ^ 2 *
        (-jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ + θ₂ 0 τ ^ 2 * h0)
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₄ (x + y) τ * θ₃ 0 τ)) *
      jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ +
    (θ₂ 0 τ * θ₁ (x + y) τ) * jacobiThetaFourTau_add_mul_jacobiThetaOneTau_sub x y τ hτ

/-- DLMF 22.8.11: an addition theorem for `ds`, at points `u`, `v` where the functions
`·s` are finite (`IsJacobiRegular .s`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E11]
theorem jacobiDs_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .s u k) (hv : IsJacobiRegular .s v k)
    (hden : (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) ≠ 0) :
    jacobiDs (u + v) k =
      (jacobiDs u k * jacobiCs v k * jacobiNs v k - jacobiDs v k * jacobiCs u k *
        jacobiNs u k) / (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' : θ₁ (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hu; simp [jacobiLetterTheta, h']
  have hv' : θ₁ (jacobiThetaArgument v k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hv; simp [jacobiLetterTheta, h']
  rw [eq_div_iff hden]
  simp only [jacobiNs, jacobiDs, jacobiCs, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD : (θ₁ (x + y) τ * θ₁ (x - y) τ) ≠ 0 := by
    intro h0; apply hden
    field_simp
    linear_combination θ₄ 0 τ ^ 2 *
        (-jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ + θ₂ 0 τ ^ 2 * h0)
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₃ (x + y) τ * θ₄ 0 τ)) *
      jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ +
    (θ₂ 0 τ * θ₁ (x + y) τ) * jacobiThetaThreeTau_add_mul_jacobiThetaOneTau_sub x y τ hτ

/-- DLMF 22.8.12: an addition theorem for `cs`, at points `u`, `v` where the functions
`·s` are finite (`IsJacobiRegular .s`) and the printed denominator is nonzero. -/
@[dlmf 22.8.E12]
theorem jacobiCs_add {k : ℂ} (hk : k ∈ jacobiModulusDomain) {u v : ℂ}
    (hu : IsJacobiRegular .s u k) (hv : IsJacobiRegular .s v k)
    (hden : (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) ≠ 0) :
    jacobiCs (u + v) k =
      (jacobiCs u k * jacobiDs v k * jacobiNs v k - jacobiCs v k * jacobiDs u k *
        jacobiNs u k) / (jacobiCs v k ^ 2 - jacobiCs u k ^ 2) := by
  have hτ := jacobiTau_im_pos hk
  have hmod := (jacobi_inversion_k hk).1
  have hu' : θ₁ (jacobiThetaArgument u k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hu; simp [jacobiLetterTheta, h']
  have hv' : θ₁ (jacobiThetaArgument v k) (jacobiTau k) ≠ 0 := by
    intro h'; apply hv; simp [jacobiLetterTheta, h']
  rw [eq_div_iff hden]
  simp only [jacobiNs, jacobiDs, jacobiCs, jacobiPQ, jacobiGlaisher, jacobiLetterTheta,
    reduceCtorEq, ↓reduceIte] at hden ⊢
  rw [jacobiThetaArgument_add]
  rw [jacobiModulusOfTau] at hmod
  generalize jacobiThetaArgument u k = x at hu' hden ⊢
  generalize jacobiThetaArgument v k = y at hv' hden ⊢
  generalize jacobiTau k = τ at hτ hu' hv' hden hmod ⊢
  subst hmod
  obtain ⟨h2, h3, h4, -⟩ := jacobiThetaTau_zero_ne_zero_and_pow_four τ hτ
  have hD : (θ₁ (x + y) τ * θ₁ (x - y) τ) ≠ 0 := by
    intro h0; apply hden
    field_simp
    linear_combination θ₄ 0 τ ^ 2 *
        (-jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ + θ₂ 0 τ ^ 2 * h0)
  have hp := left_ne_zero_of_mul hD
  field_simp
  linear_combination (-(θ₂ (x + y) τ * θ₃ 0 τ * θ₄ 0 τ)) *
      jacobiThetaOneTau_add_mul_jacobiThetaOneTau_sub_two x y τ hτ +
    (θ₂ 0 τ ^ 2 * θ₁ (x + y) τ) * jacobiThetaTwoTau_add_mul_jacobiThetaOneTau_sub x y τ hτ

end DLMF.JacobiElliptic
end
end
