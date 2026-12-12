/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Theta.Basic.Definitions
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Periodicity
import DLMF.Elliptic.Basic.ThetaPeriodicity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues

/-!
# Theta products, addition and Landen transformations

The theta products and parity reindexings give Jacobi's fourth-power identity,
the addition formulas, duplication, Watson's product identities and Landen
transformations of DLMF §20.7(i)–(vi). The series identities use the
upper-half-plane lattice parameter.
-/

public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace DLMF.Theta

open DLMF.JacobiElliptic (jacobiThetaOneTau_zero)

open DLMF.Elliptic

/-! ### Helpers: Watson's product formula -/

/-- The parity splitting `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ`, `(j, k) ↦ (j + k, j - k)` on the left and
`(j, k) ↦ (j + k + 1, j - k)` on the right. -/
@[expose]
def parityEquivProd : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨j, k⟩ | ⟨j, k⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h
    · simp only [Sum.inl.injEq, Prod.mk.injEq]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs with h
    · simp only [Sum.elim_inl, Prod.mk.injEq]; omega
    · simp only [Sum.elim_inr, Prod.mk.injEq]; omega

/-- The series with terms `(fun n : ℤ => ‖jacobiTheta₂_term n z τ‖)` is summable. -/
private lemma summable_norm_jacobiTheta₂_term_of_im_pos (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖jacobiTheta₂_term n z τ‖) :=
  summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff z τ).mpr hτ)

/-- The series with terms `(fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v
σ)` converges to `(jacobiTheta₂ u τ * jacobiTheta₂ v σ)`. -/
private lemma hasSum_jacobiTheta₂_term_mul {u v τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im) :
    HasSum (fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v σ)
      (jacobiTheta₂ u τ * jacobiTheta₂ v σ) := by
  have h1 := hasSum_jacobiTheta₂_term u hτ
  have h2 := hasSum_jacobiTheta₂_term v hσ
  have hs : Summable (fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v σ) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => jacobiTheta₂_term n u τ)
      (g := fun n : ℤ => jacobiTheta₂_term n v σ)
      (summable_norm_jacobiTheta₂_term_of_im_pos u hτ)
          (summable_norm_jacobiTheta₂_term_of_im_pos v hσ)
  exact h1.mul h2 hs

/-- Watson's product formula in Mathlib's normalization:
`ϑ(u|τ)ϑ(v|τ) = ϑ(u+v|2τ)ϑ(u-v|2τ) + e^{iπτ+2πiu} ϑ(u+v+τ|2τ)ϑ(u-v+τ|2τ)`. -/
private lemma jacobiTheta₂_mul_jacobiTheta₂ (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ u τ * jacobiTheta₂ v τ =
      jacobiTheta₂ (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ) +
        cexp (π * I * τ + 2 * π * I * u) *
          (jacobiTheta₂ (u + v + τ) (2 * τ) * jacobiTheta₂ (u - v + τ) (2 * τ)) := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hP := (parityEquivProd.hasSum_iff).mpr (hasSum_jacobiTheta₂_term_mul (u := u) (v := v) hτ hτ)
  have hA : HasSum ((fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v τ) ∘
      parityEquivProd ∘ Sum.inl)
      (jacobiTheta₂ (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ)) := by
    convert hasSum_jacobiTheta₂_term_mul (u := u + v) (v := u - v) h2τ h2τ using 1
    funext p
    simp only [Function.comp_apply, parityEquivProd, Equiv.coe_fn_mk, Sum.elim_inl,
      jacobiTheta₂_term, ← exp_add]
    congr 1; push_cast; ring
  have hB : HasSum ((fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v τ) ∘
      parityEquivProd ∘ Sum.inr)
      (cexp (π * I * τ + 2 * π * I * u) *
          (jacobiTheta₂ (u + v + τ) (2 * τ) * jacobiTheta₂ (u - v + τ) (2 * τ))) := by
    convert (hasSum_jacobiTheta₂_term_mul (u := u + v + τ) (v := u - v + τ) h2τ h2τ).mul_left
      (cexp (π * I * τ + 2 * π * I * u)) using 1
    funext p
    simp only [Function.comp_apply, parityEquivProd, Equiv.coe_fn_mk, Sum.elim_inr,
      jacobiTheta₂_term, ← exp_add]
    congr 1; push_cast; ring
  exact hP.unique (hA.sum hB)

/-- Watson's formula 20.7.14 in lattice form (helper). -/
theorem jacobiThetaThreeTau_mul_jacobiThetaThreeTau (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ * jacobiThetaThreeTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) +
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) := by
  have h := jacobiTheta₂_mul_jacobiTheta₂ (z / π) (w / π) τ hτ
  simp only [jacobiThetaThreeTau, jacobiThetaTwoTau]
  have a1 : z / π + w / π = (z + w) / π := by ring
  have a2 : z / π - w / π = (z - w) / π := by ring
  have a3 : z / π + w / π + τ = (z + w + π * (2 * τ) / 2) / π := by
    field_simp [Complex.ofReal_pi_ne_zero]
  have a4 : z / π - w / π + τ = (z - w + π * (2 * τ) / 2) / π := by
    field_simp [Complex.ofReal_pi_ne_zero]
  have a5 : cexp (π * I * τ + 2 * π * I * (z / π)) =
      cexp (π * I * (2 * τ) / 4 + I * (z + w)) * cexp (π * I * (2 * τ) / 4 + I * (z - w)) := by
    rw [← exp_add]; congr 1; field_simp [Complex.ofReal_pi_ne_zero]; ring
  rw [a3, a4, a1, a2, a5] at h
  rw [h]; ring

/-- Watson-type formula for `θ₄θ₄` (helper). -/
private lemma jacobiThetaFourTau_mul_jacobiThetaFourTau (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourTau z τ * jacobiThetaFourTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) -
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) := by
  have h := jacobiThetaThreeTau_mul_jacobiThetaThreeTau (z + π / 2) (w + π / 2) τ hτ
  rw [show z + π / 2 + (w + π / 2) = z + w + π by ring,
    show z + π / 2 - (w + π / 2) = z - w by ring, jacobiThetaThreeTau_add_pi,
    jacobiThetaTwoTau_add_pi] at h
  rw [jacobiThetaFourTau, jacobiThetaFourTau, h]; ring

/-- Watson-type formula for `θ₂θ₂` (helper). -/
private lemma jacobiThetaTwoTau_mul_jacobiThetaTwoTau (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoTau z τ * jacobiThetaTwoTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) +
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) := by
  have h := jacobiThetaThreeTau_mul_jacobiThetaThreeTau (z + π * τ / 2) (-w + π * τ / 2) τ hτ
  rw [show z + π * τ / 2 + (-w + π * τ / 2) = z - w + π * (2 * τ) / 2 by ring,
    show z + π * τ / 2 - (-w + π * τ / 2) = z + w by ring] at h
  have hz := (jacobiThetaTwoTau_half_periods z τ).2.1
  have hw := (jacobiThetaTwoTau_half_periods (-w) τ).2.1
  rw [jacobiThetaTwoTau_neg] at hw
  have hA := (jacobiThetaTwoTau_half_periods (z - w) (2 * τ)).2.1
  have hB := (jacobiThetaThreeTau_half_periods (z - w) (2 * τ)).2.1
  have hM : thetaMultiplierM z τ * thetaMultiplierM (-w) τ = thetaMultiplierM (z - w) (2 * τ) := by
    simp only [thetaMultiplierM, ← exp_add]; congr 1; ring
  rw [hz, hw, hA, hB]
  linear_combination (thetaMultiplierM z τ * thetaMultiplierM (-w) τ) * h +
    (jacobiThetaThreeTau (z - w + π * (2 * τ) / 2) τ * 0) * hM +
    (jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w + π * (2 * τ) / 2) (2 * τ) +
      jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w + π * (2 * τ) / 2) (2 * τ)) * hM

/-- Watson's formula 20.7.13 for `θ₁θ₁` (helper). -/
lemma jacobiThetaOneTau_mul_jacobiThetaOneTau (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau z τ * jacobiThetaOneTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) -
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) := by
  have h := jacobiThetaTwoTau_mul_jacobiThetaTwoTau (z + π / 2) (w - π / 2) τ hτ
  rw [show z + π / 2 + (w - π / 2) = z + w by ring,
    show z + π / 2 - (w - π / 2) = z - w + π by ring, jacobiThetaThreeTau_add_pi,
    jacobiThetaTwoTau_add_pi, (jacobiThetaTwoTau_half_periods (z + π / 2) τ).1,
    (jacobiThetaTwoTau_half_periods (w - π / 2) τ).1, show z + π / 2 + π / 2 = z + π by ring,
    show w - π / 2 + π / 2 = w by ring, jacobiThetaOneTau_add_pi] at h
  linear_combination -h

/-- `θ₁(x + π/2|τ) = θ₂(x|τ)` (helper). -/
lemma jacobiThetaOneTau_add_half_pi (x τ : ℂ) : jacobiThetaOneTau (x + π / 2) τ =
    jacobiThetaTwoTau x τ :=
  (jacobiThetaTwoTau_half_periods x τ).1.symm

/-- `θ₂(x + π/2|τ) = -θ₁(x|τ)` (helper). -/
lemma jacobiThetaTwoTau_add_half_pi (x τ : ℂ) : jacobiThetaTwoTau (x + π / 2) τ =
    -jacobiThetaOneTau x τ := by
  rw [jacobiThetaOneTau, neg_neg]

/-- `θ₃(x + π/2|τ) = θ₄(x|τ)` (helper). -/
lemma jacobiThetaThreeTau_add_half_pi (x τ : ℂ) : jacobiThetaThreeTau (x + π / 2) τ =
    jacobiThetaFourTau x τ :=
  rfl

/-- `θ₄(x + π/2|τ) = θ₃(x|τ)` (helper). -/
lemma jacobiThetaFourTau_add_half_pi (x τ : ℂ) : jacobiThetaFourTau (x + π / 2) τ =
    jacobiThetaThreeTau x τ := by
  rw [jacobiThetaFourTau, show x + π / 2 + π / 2 = x + π by ring, jacobiThetaThreeTau_add_pi]

/-- `θ₂(π/2|τ) = 0` (helper). -/
private lemma jacobiThetaTwoTau_half_pi (τ : ℂ) : jacobiThetaTwoTau (π / 2) τ = 0 := by
  rw [show (π / 2 : ℂ) = 0 + π / 2 by ring, jacobiThetaTwoTau_add_half_pi,
                                        jacobiThetaOneTau_zero, neg_zero]

/-- `θ₃(π/2|τ) = θ₄(0|τ)` (helper). -/
private lemma jacobiThetaThreeTau_half_pi (τ : ℂ) : jacobiThetaThreeTau (π / 2) τ =
    jacobiThetaFourNullTau τ := by
  rw [show (π / 2 : ℂ) = 0 + π / 2 by ring, jacobiThetaThreeTau_add_half_pi]

/-- The quartic identity `θ₃²(z)θ₃²(w) - θ₄²(z)θ₄²(w) = θ₂²(z)θ₂²(w) - θ₁²(z)θ₁²(w)` (helper). -/
private lemma jacobiThetaThreeTau_sq_mul_sq_sub (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ ^ 2 * jacobiThetaThreeTau w τ ^ 2 -
      jacobiThetaFourTau z τ ^ 2 * jacobiThetaFourTau w τ ^ 2 =
    jacobiThetaTwoTau z τ ^ 2 * jacobiThetaTwoTau w τ ^ 2 -
      jacobiThetaOneTau z τ ^ 2 * jacobiThetaOneTau w τ ^ 2 := by
  have h3 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z w τ hτ
  have h4 := jacobiThetaFourTau_mul_jacobiThetaFourTau z w τ hτ
  have h2 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau z w τ hτ
  have h1 := jacobiThetaOneTau_mul_jacobiThetaOneTau z w τ hτ
  linear_combination (jacobiThetaThreeTau z τ * jacobiThetaThreeTau w τ +
      (jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) +
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ))) * h3 -
    (jacobiThetaFourTau z τ * jacobiThetaFourTau w τ +
      (jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) -
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ))) * h4 -
    (jacobiThetaTwoTau z τ * jacobiThetaTwoTau w τ +
      (jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) +
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ))) * h2 +
    (jacobiThetaOneTau z τ * jacobiThetaOneTau w τ +
      (jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) -
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ))) * h1

/-- Algebraic step for the addition formulas 20.7.6–20.7.9 (helper). -/
private lemma addition_algebraic_step {n p₁ p₂ u v r t X Y a b c d : ℂ} (hP : p₁ * p₂ = X)
    (hN : n * n = Y)
    (h1 : u * u = a) (h2 : v * v = b) (h3 : r * r = c) (h4 : t * t = d)
    (hid : Y * X = a * b - c * d) : n ^ 2 * p₁ * p₂ = u ^ 2 * v ^ 2 - r ^ 2 * t ^ 2 := by
  calc n ^ 2 * p₁ * p₂ = (n * n) * (p₁ * p₂) := by ring
    _ = a * b - c * d := by rw [hN, hP, hid]
    _ = u ^ 2 * v ^ 2 - r ^ 2 * t ^ 2 := by rw [← h1, ← h2, ← h3, ← h4]; ring

/-- Landen-type product `θ₁(z|τ)θ₂(z|τ) = θ₁(2z|2τ)θ₄(0|2τ)` (helper). -/
theorem jacobiThetaOneTau_mul_jacobiThetaTwoTau (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau z τ * jacobiThetaTwoTau z τ =
      jacobiThetaOneTau (2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ) := by
  have h := jacobiThetaOneTau_mul_jacobiThetaOneTau z (z + π / 2) τ hτ
  rw [jacobiThetaOneTau_add_half_pi, show z + (z + π / 2) = 2 * z + π / 2 by ring,
    show z - (z + π / 2) = -(π / 2) by ring, jacobiThetaTwoTau_neg, jacobiThetaThreeTau_neg,
    jacobiThetaTwoTau_half_pi, jacobiThetaThreeTau_half_pi, jacobiThetaTwoTau_add_half_pi] at h
  linear_combination h

/-- Landen-type product `θ₃(z|τ)θ₄(z|τ) = θ₄(2z|2τ)θ₄(0|2τ)` (helper). -/
theorem jacobiThetaThreeTau_mul_jacobiThetaFourTau (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ =
      jacobiThetaFourTau (2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ) := by
  have h := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z (z + π / 2) τ hτ
  rw [jacobiThetaThreeTau_add_half_pi, show z + (z + π / 2) = 2 * z + π / 2 by ring,
    show z - (z + π / 2) = -(π / 2) by ring, jacobiThetaTwoTau_neg, jacobiThetaThreeTau_neg,
    jacobiThetaTwoTau_half_pi, jacobiThetaThreeTau_half_pi, jacobiThetaThreeTau_add_half_pi] at h
  linear_combination h

/-- Landen-type product `θ₁(π/4-z|τ)θ₁(π/4+z|τ) = θ₄(0|2τ)θ₂(2z|2τ)` (helper). -/
private lemma jacobiThetaOneTau_quarter_pi_sub_mul_add (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau (π / 4 - z) τ * jacobiThetaOneTau (π / 4 + z) τ =
      jacobiThetaFourNullTau (2 * τ) * jacobiThetaTwoTau (2 * z) (2 * τ) := by
  have h := jacobiThetaOneTau_mul_jacobiThetaOneTau (π / 4 - z) (π / 4 + z) τ hτ
  rw [show π / 4 - z + (π / 4 + z) = π / 2 by ring, show π / 4 - z - (π / 4 + z) = -(2 * z) by ring,
    jacobiThetaTwoTau_neg, jacobiThetaThreeTau_neg, jacobiThetaTwoTau_half_pi,
        jacobiThetaThreeTau_half_pi] at h
  linear_combination h

/-- Landen-type product `θ₃(π/4-z|τ)θ₃(π/4+z|τ) = θ₄(0|2τ)θ₃(2z|2τ)` (helper). -/
private lemma jacobiThetaThreeTau_quarter_pi_sub_mul_add (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau (π / 4 - z) τ * jacobiThetaThreeTau (π / 4 + z) τ =
      jacobiThetaFourNullTau (2 * τ) * jacobiThetaThreeTau (2 * z) (2 * τ) := by
  have h := jacobiThetaThreeTau_mul_jacobiThetaThreeTau (π / 4 - z) (π / 4 + z) τ hτ
  rw [show π / 4 - z + (π / 4 + z) = π / 2 by ring, show π / 4 - z - (π / 4 + z) = -(2 * z) by ring,
    jacobiThetaTwoTau_neg, jacobiThetaThreeTau_neg, jacobiThetaTwoTau_half_pi,
        jacobiThetaThreeTau_half_pi] at h
  linear_combination h

/-- `2 θ₁(x|2τ)θ₄(x|2τ) = θ₁(x|τ)θ₂(0|τ)` (helper, 20.7.12). -/
lemma two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul (x τ : ℂ) (hτ : 0 < τ.im) :
    2 * (jacobiThetaOneTau x (2 * τ) * jacobiThetaFourTau x (2 * τ)) =
      jacobiThetaOneTau x τ * jacobiThetaTwoNullTau τ := by
  have h := jacobiThetaTwoTau_mul_jacobiThetaTwoTau (x + π / 2) 0 τ hτ
  rw [add_zero, sub_zero] at h
  simp only [jacobiThetaTwoTau_add_half_pi, jacobiThetaThreeTau_add_half_pi] at h
  linear_combination h

/-- `2 θ₂(x|2τ)θ₃(x|2τ) = θ₂(x|τ)θ₂(0|τ)` (helper, 20.7.12). -/
lemma two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul (x τ : ℂ) (hτ : 0 < τ.im) :
    2 * (jacobiThetaTwoTau x (2 * τ) * jacobiThetaThreeTau x (2 * τ)) =
      jacobiThetaTwoTau x τ * jacobiThetaTwoNullTau τ := by
  have h := jacobiThetaTwoTau_mul_jacobiThetaTwoTau x 0 τ hτ
  rw [add_zero, sub_zero] at h
  linear_combination -h

/-- `θ₃(0|τ)θ₄(0|τ) = θ₄(0|2τ)²` (helper). -/
theorem jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ =
      jacobiThetaFourNullTau (2 * τ) * jacobiThetaFourNullTau (2 * τ) := by
  have h := jacobiThetaThreeTau_mul_jacobiThetaFourTau 0 τ hτ
  rwa [mul_zero] at h

/-- DLMF 20.7.4, used for 20.7.3 (helper). -/
private lemma jacobiThetaTwoNullTau_sq_mul_jacobiThetaThreeTau_sq (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 =
      jacobiThetaFourNullTau τ ^ 2 * jacobiThetaOneTau z τ ^ 2 +
        jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  have h := jacobiThetaThreeTau_sq_mul_sq_sub (z + π * τ / 2) 0 τ hτ
  rw [jacobiThetaOneTau_zero] at h
  have hA := (jacobiThetaTwoTau_half_periods z τ).2.1
  have hB := (jacobiThetaThreeTau_half_periods z τ).2.1
  have hC := (jacobiThetaOneTau_half_periods z τ).2.1
  rw [hA, hB, hC]
  linear_combination (-(thetaMultiplierM z τ) ^ 2) * h +
    (-(jacobiThetaFourNullTau τ ^ 2 * thetaMultiplierM z τ ^ 2 *
      jacobiThetaFourTau (z + π * τ / 2) τ ^ 2)) * I_sq

/-- The parity splitting `ℤ ⊕ ℤ ≃ ℤ`, `j ↦ 2j` on the left and `j ↦ 2j + 1` on the right. -/
@[expose]
def parityEquivInt : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun j => 2 * j) (fun j => 2 * j + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv := by
    rintro (j | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h
    · simp only [Sum.inl.injEq]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq]; omega
  right_inv := by
    intro n
    dsimp only
    split_ifs with h
    · simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr]; omega

/-- Even/odd splitting `ϑ(u|τ) = ϑ(2u|4τ) + e^{iπτ+2πiu} ϑ(2u+2τ|4τ)` (helper). -/
private lemma jacobiTheta₂_eq_even_add_odd (u τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ u τ = jacobiTheta₂ (2 * u) (4 * τ) +
      cexp (π * I * τ + 2 * π * I * u) * jacobiTheta₂ (2 * u + 2 * τ) (4 * τ) := by
  have h4τ : 0 < (4 * τ).im := by simp; linarith
  have hP := (parityEquivInt.hasSum_iff).mpr (hasSum_jacobiTheta₂_term u hτ)
  have hA : HasSum ((fun n : ℤ => jacobiTheta₂_term n u τ) ∘ parityEquivInt ∘ Sum.inl)
      (jacobiTheta₂ (2 * u) (4 * τ)) := by
    convert hasSum_jacobiTheta₂_term (2 * u) h4τ using 1
    funext j
    simp only [Function.comp_apply, parityEquivInt, Equiv.coe_fn_mk, Sum.elim_inl,
      jacobiTheta₂_term]
    congr 1; push_cast; ring
  have hB : HasSum ((fun n : ℤ => jacobiTheta₂_term n u τ) ∘ parityEquivInt ∘ Sum.inr)
      (cexp (π * I * τ + 2 * π * I * u) * jacobiTheta₂ (2 * u + 2 * τ) (4 * τ)) := by
    convert (hasSum_jacobiTheta₂_term (2 * u + 2 * τ) h4τ).mul_left
      (cexp (π * I * τ + 2 * π * I * u)) using 1
    funext j
    simp only [Function.comp_apply, parityEquivInt, Equiv.coe_fn_mk, Sum.elim_inr,
      jacobiTheta₂_term, ← exp_add]
    congr 1; push_cast; ring
  exact hP.unique (hA.sum hB)

/-- `θ₃(z|τ) = θ₃(2z|4τ) + θ₂(2z|4τ)`: the even and odd terms of the series for `θ₃`. -/
theorem jacobiThetaThreeTau_eq_four_mul_tau (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ = jacobiThetaThreeTau (2 * z) (4 * τ) +
      jacobiThetaTwoTau (2 * z) (4 * τ) := by
  have h := jacobiTheta₂_eq_even_add_odd (z / π) τ hτ
  simp only [jacobiThetaThreeTau, jacobiThetaTwoTau]
  rw [h, show 2 * (z / π) + 2 * τ = (2 * z + π * (4 * τ) / 2) / π by field_simp; ring,
    show 2 * (z / π) = 2 * z / π by ring]
  congr 2
  congr 1; field_simp

/-- The even and odd sublattices give `θ₄(0|τ) = θ₃(0|4τ) - θ₂(0|4τ)`. -/
theorem jacobiThetaFourTau_zero_eq_four_mul_tau {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFourTau 0 τ =
      jacobiThetaThreeTau 0 (4 * τ) - jacobiThetaTwoTau 0 (4 * τ) := by
  have H := DLMF.Theta.jacobiThetaThreeTau_eq_four_mul_tau (π / 2) τ hτ
  have he0 : jacobiThetaThreeTau (π / 2) τ = jacobiThetaFourTau 0 τ := by
    simp only [jacobiThetaFourTau, zero_add]
  rw [he0] at H
  have he : 2 * (π / 2 : ℂ) = 0 + π := by ring
  rw [he, jacobiThetaThreeTau_add_pi, jacobiThetaTwoTau_add_pi] at H
  exact H
/-- `θ₃(π/4|τ) = θ₄(0|4τ)` (helper). -/
private lemma jacobiThetaThreeTau_quarter_pi (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau (π / 4) τ = jacobiThetaFourNullTau (4 * τ) := by
  rw [jacobiThetaThreeTau_eq_four_mul_tau _ τ hτ, show 2 * (π / 4 : ℂ) = π /
      2 by ring, jacobiThetaTwoTau_half_pi,
    jacobiThetaThreeTau_half_pi, add_zero]

/-- `θ₄(π/4 - a|τ) = θ₃(π/4 + a|τ)` (helper). -/
private lemma jacobiThetaFourTau_quarter_pi_sub (a τ : ℂ) :
    jacobiThetaFourTau (π / 4 - a) τ = jacobiThetaThreeTau (π / 4 + a) τ := by
  rw [jacobiThetaFourTau, show π / 4 + a = -(π / 4 - a + π / 2) + π by ring,
    jacobiThetaThreeTau_add_pi, jacobiThetaThreeTau_neg]

/-- `θ₄(π/4 + a|τ) = θ₃(π/4 - a|τ)` (helper). -/
private lemma jacobiThetaFourTau_quarter_pi_add (a τ : ℂ) :
    jacobiThetaFourTau (π / 4 + a) τ = jacobiThetaThreeTau (π / 4 - a) τ := by
  rw [jacobiThetaFourTau, show π / 4 - a = -(π / 4 + a + π / 2) + π by ring,
    jacobiThetaThreeTau_add_pi, jacobiThetaThreeTau_neg]

/-- `θ₂(3π/8 + z|τ) = θ₁(π/8 - z|τ)` (helper). -/
private lemma jacobiThetaTwoTau_three_eighth_pi_add (z τ : ℂ) :
    jacobiThetaTwoTau (3 * π / 8 + z) τ = jacobiThetaOneTau (π / 8 - z) τ := by
  rw [← jacobiThetaOneTau_add_half_pi, show 3 * π / 8 + z + π / 2 = -(π / 8 - z) + π by ring,
    jacobiThetaOneTau_add_pi, jacobiThetaOneTau_neg, neg_neg]

/-- `θ₂(3π/8 - z|τ) = θ₁(π/8 + z|τ)` (helper). -/
private lemma jacobiThetaTwoTau_three_eighth_pi_sub (z τ : ℂ) :
    jacobiThetaTwoTau (3 * π / 8 - z) τ = jacobiThetaOneTau (π / 8 + z) τ := by
  rw [← jacobiThetaOneTau_add_half_pi, show 3 * π / 8 - z + π / 2 = -(π / 8 + z) + π by ring,
    jacobiThetaOneTau_add_pi, jacobiThetaOneTau_neg, neg_neg]

/-- `θ₃(3π/8 + z|τ) = θ₄(π/8 - z|τ)` (helper). -/
private lemma jacobiThetaThreeTau_three_eighth_pi_add (z τ : ℂ) :
    jacobiThetaThreeTau (3 * π / 8 + z) τ = jacobiThetaFourTau (π / 8 - z) τ := by
  rw [← jacobiThetaFourTau_neg, jacobiThetaFourTau]; congr 1; ring

/-- `θ₃(3π/8 - z|τ) = θ₄(π/8 + z|τ)` (helper). -/
private lemma jacobiThetaThreeTau_three_eighth_pi_sub (z τ : ℂ) :
    jacobiThetaThreeTau (3 * π / 8 - z) τ = jacobiThetaFourTau (π / 8 + z) τ := by
  rw [jacobiThetaFourTau, ← jacobiThetaThreeTau_neg (3 * π / 8 - z), ← jacobiThetaThreeTau_add_pi]
  congr 1; ring

/-- The nonvanishing of the Landen constant `B` denominators (helper). -/
private lemma landen_denominator_ne_zero (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ ≠ 0 := by
  obtain ⟨-, n3, n4⟩ := jacobiThetaNullTau_ne_zero hτ
  have n44 := (jacobiThetaNullTau_ne_zero (τ := 4 * τ) (by simp; linarith)).2.2
  rw [jacobiThetaThreeTau_quarter_pi τ hτ]
  exact mul_ne_zero (mul_ne_zero n3 n4) n44

/-! ### §20.7(i) Sums of squares -/

/-- DLMF 20.7.1: `θ₃²(0) θ₃²(z) = θ₄²(0) θ₄²(z) + θ₂²(0) θ₂²(z)`. -/
@[dlmf 20.7.E1]
theorem jacobiTheta_sq_three_three (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 =
      jacobiThetaFourNullTau τ ^ 2 * jacobiThetaFourTau z τ ^ 2 +
        jacobiThetaTwoNullTau τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  have h := jacobiThetaThreeTau_sq_mul_sq_sub z 0 τ hτ
  rw [jacobiThetaOneTau_zero] at h
  linear_combination h

/-- DLMF 20.7.2: `θ₃²(0) θ₄²(z) = θ₂²(0) θ₁²(z) + θ₄²(0) θ₃²(z)`. -/
@[dlmf 20.7.E2]
theorem jacobiTheta_sq_three_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaFourTau z τ ^ 2 =
      jacobiThetaTwoNullTau τ ^ 2 * jacobiThetaOneTau z τ ^ 2 +
        jacobiThetaFourNullTau τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 := by
  have h := jacobiThetaThreeTau_sq_mul_sq_sub (z + π / 2) 0 τ hτ
  rw [jacobiThetaThreeTau_add_half_pi, jacobiThetaFourTau_add_half_pi,
      jacobiThetaTwoTau_add_half_pi, jacobiThetaOneTau_add_half_pi,
    jacobiThetaOneTau_zero] at h
  linear_combination h

/-- DLMF 20.7.3: `θ₂²(0) θ₄²(z) = θ₃²(0) θ₁²(z) + θ₄²(0) θ₂²(z)`. -/
@[dlmf 20.7.E3]
theorem jacobiTheta_sq_two_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ ^ 2 * jacobiThetaFourTau z τ ^ 2 =
      jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaOneTau z τ ^ 2 +
        jacobiThetaFourNullTau τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  have h := jacobiThetaTwoNullTau_sq_mul_jacobiThetaThreeTau_sq (z + π / 2) τ hτ
  rw [jacobiThetaThreeTau_add_half_pi, jacobiThetaOneTau_add_half_pi,
      jacobiThetaTwoTau_add_half_pi] at h
  linear_combination h

/-- DLMF 20.7.4: `θ₂²(0) θ₃²(z) = θ₄²(0) θ₁²(z) + θ₃²(0) θ₂²(z)`. -/
@[dlmf 20.7.E4]
theorem jacobiTheta_sq_two_three (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 =
      jacobiThetaFourNullTau τ ^ 2 * jacobiThetaOneTau z τ ^ 2 +
        jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  exact jacobiThetaTwoNullTau_sq_mul_jacobiThetaThreeTau_sq z τ hτ

/-- DLMF 20.7.5 (Jacobi's identity): `θ₃⁴(0) = θ₂⁴(0) + θ₄⁴(0)`; the case `z = 0` of 20.7.1. -/
@[dlmf 20.7.E5]
theorem jacobiThetaNull_fourth_power (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeNullTau τ ^ 4 = jacobiThetaTwoNullTau τ ^ 4 + jacobiThetaFourNullTau τ ^ 4 := by
  have h := jacobiTheta_sq_three_three 0 τ hτ
  linear_combination h

/-! ### §20.7(ii) Addition formulas -/

/-- DLMF 20.7.6: `θ₄²(0) θ₁(w+z) θ₁(w-z) = θ₃²(w) θ₂²(z) - θ₂²(w) θ₃²(z)`. -/
@[dlmf 20.7.E6]
theorem jacobiThetaOneTau_add_mul_sub (w z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourNullTau τ ^ 2 * jacobiThetaOneTau (w + z) τ * jacobiThetaOneTau (w - z) τ =
      jacobiThetaThreeTau w τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 -
        jacobiThetaTwoTau w τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 := by
  have hP := jacobiThetaOneTau_mul_jacobiThetaOneTau (w + z) (w - z) τ hτ
  rw [show w + z + (w - z) = 2 * w by ring, show w + z - (w - z) = 2 * z by ring] at hP
  have hN := jacobiThetaFourTau_mul_jacobiThetaFourTau 0 0 τ hτ
  have h1 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau w w τ hτ
  have h2 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau z z τ hτ
  have h3 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau w w τ hτ
  have h4 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z z τ hτ
  rw [add_zero, sub_zero] at hN
  rw [← two_mul, sub_self] at h1 h2 h3 h4
  exact addition_algebraic_step hP hN h1 h2 h3 h4 (by ring)

/-- DLMF 20.7.7: `θ₄²(0) θ₂(w+z) θ₂(w-z) = θ₄²(w) θ₂²(z) - θ₁²(w) θ₃²(z)`. -/
@[dlmf 20.7.E7]
theorem jacobiThetaTwoTau_add_mul_sub (w z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourNullTau τ ^ 2 * jacobiThetaTwoTau (w + z) τ * jacobiThetaTwoTau (w - z) τ =
      jacobiThetaFourTau w τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 -
        jacobiThetaOneTau w τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 := by
  have hP := jacobiThetaTwoTau_mul_jacobiThetaTwoTau (w + z) (w - z) τ hτ
  rw [show w + z + (w - z) = 2 * w by ring, show w + z - (w - z) = 2 * z by ring] at hP
  have hN := jacobiThetaFourTau_mul_jacobiThetaFourTau 0 0 τ hτ
  have h1 := jacobiThetaFourTau_mul_jacobiThetaFourTau w w τ hτ
  have h2 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau z z τ hτ
  have h3 := jacobiThetaOneTau_mul_jacobiThetaOneTau w w τ hτ
  have h4 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z z τ hτ
  rw [add_zero, sub_zero] at hN
  rw [← two_mul, sub_self] at h1 h2 h3 h4
  exact addition_algebraic_step hP hN h1 h2 h3 h4 (by ring)

/-- DLMF 20.7.8: `θ₄²(0) θ₃(w+z) θ₃(w-z) = θ₄²(w) θ₃²(z) - θ₁²(w) θ₂²(z)`. -/
@[dlmf 20.7.E8]
theorem jacobiThetaThreeTau_add_mul_sub (w z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourNullTau τ ^ 2 * jacobiThetaThreeTau (w + z) τ * jacobiThetaThreeTau (w - z) τ =
      jacobiThetaFourTau w τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 -
        jacobiThetaOneTau w τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  have hP := jacobiThetaThreeTau_mul_jacobiThetaThreeTau (w + z) (w - z) τ hτ
  rw [show w + z + (w - z) = 2 * w by ring, show w + z - (w - z) = 2 * z by ring] at hP
  have hN := jacobiThetaFourTau_mul_jacobiThetaFourTau 0 0 τ hτ
  have h1 := jacobiThetaFourTau_mul_jacobiThetaFourTau w w τ hτ
  have h2 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z z τ hτ
  have h3 := jacobiThetaOneTau_mul_jacobiThetaOneTau w w τ hτ
  have h4 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau z z τ hτ
  rw [add_zero, sub_zero] at hN
  rw [← two_mul, sub_self] at h1 h2 h3 h4
  exact addition_algebraic_step hP hN h1 h2 h3 h4 (by ring)

/-- DLMF 20.7.9: `θ₄²(0) θ₄(w+z) θ₄(w-z) = θ₃²(w) θ₃²(z) - θ₂²(w) θ₂²(z)`. -/
@[dlmf 20.7.E9]
theorem jacobiThetaFourTau_add_mul_sub (w z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourNullTau τ ^ 2 * jacobiThetaFourTau (w + z) τ * jacobiThetaFourTau (w - z) τ =
      jacobiThetaThreeTau w τ ^ 2 * jacobiThetaThreeTau z τ ^ 2 -
        jacobiThetaTwoTau w τ ^ 2 * jacobiThetaTwoTau z τ ^ 2 := by
  have hP := jacobiThetaFourTau_mul_jacobiThetaFourTau (w + z) (w - z) τ hτ
  rw [show w + z + (w - z) = 2 * w by ring, show w + z - (w - z) = 2 * z by ring] at hP
  have hN := jacobiThetaFourTau_mul_jacobiThetaFourTau 0 0 τ hτ
  have h1 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau w w τ hτ
  have h2 := jacobiThetaThreeTau_mul_jacobiThetaThreeTau z z τ hτ
  have h3 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau w w τ hτ
  have h4 := jacobiThetaTwoTau_mul_jacobiThetaTwoTau z z τ hτ
  rw [add_zero, sub_zero] at hN
  rw [← two_mul, sub_self] at h1 h2 h3 h4
  exact addition_algebraic_step hP hN h1 h2 h3 h4 (by ring)

/-! ### §20.7(iii) Duplication formula -/

/-- DLMF 20.7.10: `θ₁(2z) = 2 θ₁(z) θ₂(z) θ₃(z) θ₄(z) / (θ₂(0) θ₃(0) θ₄(0))`, `Im τ > 0`. -/
@[dlmf 20.7.E10]
theorem jacobiThetaOneTau_two_mul (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau (2 * z) τ = 2 * (jacobiThetaOneTau z τ * jacobiThetaTwoTau z τ *
      jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ) /
        (jacobiThetaTwoNullTau τ * jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ) := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero hτ
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero n2 n3) n4)]
  have hL1 := jacobiThetaOneTau_mul_jacobiThetaTwoTau z τ hτ
  have hL4 := jacobiThetaThreeTau_mul_jacobiThetaFourTau z τ hτ
  have hL40 := jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
  have hD1 := two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul (2 * z) τ hτ
  linear_combination (jacobiThetaOneTau (2 * z) τ * jacobiThetaTwoNullTau τ) * hL40 -
    (jacobiThetaFourNullTau (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hD1 -
    (2 * jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ) * hL1 -
    (2 * jacobiThetaOneTau (2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hL4

/-! ### §20.7(iv) Reduction formulas for products -/

/-- DLMF 20.7.11 (`q² ↔ 2τ`): `θ₁(z|τ)θ₂(z|τ)/θ₁(2z|2τ) = θ₃(z|τ)θ₄(z|τ)/θ₄(2z|2τ) = θ₄(0|2τ)`,
where the denominators do not vanish. Corrected from the printed DLMF formula: nonvanishing
hypotheses added, since with Lean's `x / 0 = 0` the quotients are false at the zeros. -/
@[dlmf 20.7.E11]
theorem jacobiTheta_reduction_two_mul (z τ : ℂ) (hτ : 0 < τ.im) :
    (jacobiThetaOneTau (2 * z) (2 * τ) ≠ 0 →
      jacobiThetaOneTau z τ * jacobiThetaTwoTau z τ / jacobiThetaOneTau (2 * z) (2 * τ) =
        jacobiThetaFourNullTau (2 * τ)) ∧
    (jacobiThetaFourTau (2 * z) (2 * τ) ≠ 0 →
      jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ / jacobiThetaFourTau (2 * z) (2 * τ) =
        jacobiThetaFourNullTau (2 * τ)) := by
  have n4 := (jacobiThetaNullTau_ne_zero (τ := 2 * τ) (by simp; linarith)).2.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_eq_iff h, jacobiThetaOneTau_mul_jacobiThetaTwoTau z τ hτ]; ring
  · rw [div_eq_iff h, jacobiThetaThreeTau_mul_jacobiThetaFourTau z τ hτ]; ring

/-- DLMF 20.7.12 (`q² ↔ 2τ`): `θ₁(z|2τ)θ₄(z|2τ)/θ₁(z|τ) = θ₂(z|2τ)θ₃(z|2τ)/θ₂(z|τ) = θ₂(0|τ)/2`,
where the denominators do not vanish. Corrected from the printed DLMF formula: nonvanishing
hypotheses added, since with Lean's `x / 0 = 0` the quotients are false at the zeros. -/
@[dlmf 20.7.E12]
theorem jacobiTheta_reduction_two_tau (z τ : ℂ) (hτ : 0 < τ.im) :
    (jacobiThetaOneTau z τ ≠ 0 →
      jacobiThetaOneTau z (2 * τ) * jacobiThetaFourTau z (2 * τ) / jacobiThetaOneTau z τ =
        jacobiThetaTwoNullTau τ / 2) ∧
    (jacobiThetaTwoTau z τ ≠ 0 →
      jacobiThetaTwoTau z (2 * τ) * jacobiThetaThreeTau z (2 * τ) / jacobiThetaTwoTau z τ =
        jacobiThetaTwoNullTau τ / 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_eq_iff h];
        linear_combination two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul z τ hτ / 2
  · rw [div_eq_iff h];
        linear_combination two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul z τ hτ / 2

/-! ### §20.7(v) Watson's identities -/

/-- DLMF 20.7.13: `θ₁(z|τ)θ₁(w|τ) = θ₃(z+w|2τ)θ₂(z-w|2τ) - θ₂(z+w|2τ)θ₃(z-w|2τ)`. -/
@[dlmf 20.7.E13]
theorem jacobiThetaOneTau_mul_watson (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau z τ * jacobiThetaOneTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) -
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) := by
  exact jacobiThetaOneTau_mul_jacobiThetaOneTau z w τ hτ

/-- DLMF 20.7.14: `θ₃(z|τ)θ₃(w|τ) = θ₃(z+w|2τ)θ₃(z-w|2τ) + θ₂(z+w|2τ)θ₂(z-w|2τ)`. -/
@[dlmf 20.7.E14]
theorem jacobiThetaThreeTau_mul_watson (z w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau z τ * jacobiThetaThreeTau w τ =
      jacobiThetaThreeTau (z + w) (2 * τ) * jacobiThetaThreeTau (z - w) (2 * τ) +
        jacobiThetaTwoTau (z + w) (2 * τ) * jacobiThetaTwoTau (z - w) (2 * τ) := by
  exact jacobiThetaThreeTau_mul_jacobiThetaThreeTau z w τ hτ

/-! ### §20.7(vi) Landen transformations -/

/-- DLMF 20.7.15: `A(τ) = 1/θ₄(0|2τ)`. -/
@[expose,
  dlmf 20.7.E15]
def thetaLandenA (τ : ℂ) : ℂ := 1 / jacobiThetaFourNullTau (2 * τ)

/-- The defining formula of `thetaLandenA`. -/
theorem thetaLandenA_def (τ : ℂ) :
    thetaLandenA τ = 1 / jacobiThetaFourNullTau (2 * τ) := rfl

/-- DLMF 20.7.16: `θ₁(2z|2τ) = A θ₁(z|τ) θ₂(z|τ)`. -/
@[dlmf 20.7.E16]
theorem jacobiThetaOneTau_landen (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau (2 * z) (2 * τ) =
      thetaLandenA τ * jacobiThetaOneTau z τ * jacobiThetaTwoTau z τ := by
  have n4 := (jacobiThetaNullTau_ne_zero (τ := 2 * τ) (by simp; linarith)).2.2
  rw [thetaLandenA, mul_assoc, jacobiThetaOneTau_mul_jacobiThetaTwoTau z τ hτ]; field_simp

/-- DLMF 20.7.17: `θ₂(2z|2τ) = A θ₁(π/4 - z|τ) θ₁(π/4 + z|τ)`. -/
@[dlmf 20.7.E17]
theorem jacobiThetaTwoTau_landen (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoTau (2 * z) (2 * τ) =
      thetaLandenA τ * jacobiThetaOneTau (π / 4 - z) τ * jacobiThetaOneTau (π / 4 + z) τ := by
  have n4 := (jacobiThetaNullTau_ne_zero (τ := 2 * τ) (by simp; linarith)).2.2
  rw [thetaLandenA, mul_assoc, jacobiThetaOneTau_quarter_pi_sub_mul_add z τ hτ]; field_simp

/-- DLMF 20.7.18: `θ₃(2z|2τ) = A θ₃(π/4 - z|τ) θ₃(π/4 + z|τ)`. -/
@[dlmf 20.7.E18]
theorem jacobiThetaThreeTau_landen (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau (2 * z) (2 * τ) =
      thetaLandenA τ * jacobiThetaThreeTau (π / 4 - z) τ * jacobiThetaThreeTau (π / 4 + z) τ := by
  have n4 := (jacobiThetaNullTau_ne_zero (τ := 2 * τ) (by simp; linarith)).2.2
  rw [thetaLandenA, mul_assoc, jacobiThetaThreeTau_quarter_pi_sub_mul_add z τ hτ]; field_simp

/-- DLMF 20.7.19: `θ₄(2z|2τ) = A θ₃(z|τ) θ₄(z|τ)`. -/
@[dlmf 20.7.E19]
theorem jacobiThetaFourTau_landen (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourTau (2 * z) (2 * τ) =
      thetaLandenA τ * jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ := by
  have n4 := (jacobiThetaNullTau_ne_zero (τ := 2 * τ) (by simp; linarith)).2.2
  rw [thetaLandenA, mul_assoc, jacobiThetaThreeTau_mul_jacobiThetaFourTau z τ hτ]; field_simp

/-- DLMF 20.7.20: `B(τ) = 1/(θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`. -/
@[expose,
  dlmf 20.7.E20]
def thetaLandenB (τ : ℂ) : ℂ :=
  1 / (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ)

/-- The defining formula of `thetaLandenB`. -/
theorem thetaLandenB_def (τ : ℂ) :
    thetaLandenB τ =
      1 / (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ) :=
  rfl

/-- DLMF 20.7.21: `θ₁(4z|4τ) = B θ₁(z|τ) θ₁(π/4 - z|τ) θ₁(π/4 + z|τ) θ₂(z|τ)`. -/
@[dlmf 20.7.E21]
theorem jacobiThetaOneTau_landen_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaOneTau (4 * z) (4 * τ) = thetaLandenB τ * jacobiThetaOneTau z τ *
      jacobiThetaOneTau (π / 4 - z) τ * jacobiThetaOneTau (π / 4 + z) τ *
        jacobiThetaTwoTau z τ := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hK : jacobiThetaOneTau (4 * z) (4 * τ) * (jacobiThetaThreeNullTau τ *
      jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ) =
      jacobiThetaOneTau z τ * jacobiThetaOneTau (π / 4 - z) τ * jacobiThetaOneTau (π / 4 + z) τ *
        jacobiThetaTwoTau z τ := by
    have hA := jacobiThetaOneTau_mul_jacobiThetaTwoTau (2 * z) (2 * τ) h2τ
    rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at hA
    have hL1 := jacobiThetaOneTau_mul_jacobiThetaTwoTau z τ hτ
    have hL2 := jacobiThetaOneTau_quarter_pi_sub_mul_add z τ hτ
    have hL40 := jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
    rw [jacobiThetaThreeTau_quarter_pi τ hτ]
    linear_combination (-(jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ)) * hA +
      (jacobiThetaOneTau (2 * z) (2 * τ) * jacobiThetaTwoTau (2 * z) (2 * τ)) * hL40 -
      (jacobiThetaOneTau (π / 4 - z) τ * jacobiThetaOneTau (π / 4 + z) τ) * hL1 -
      (jacobiThetaOneTau (2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hL2
  have hne := one_div_mul_cancel (landen_denominator_ne_zero τ hτ)
  rw [thetaLandenB]
  linear_combination (1 /
      (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ)) * hK -
      jacobiThetaOneTau (4 * z) (4 * τ) * hne

/-- DLMF 20.7.22: `θ₂(4z|4τ) = B θ₂(π/8 - z) θ₂(π/8 + z) θ₂(3π/8 - z) θ₂(3π/8 + z)`. -/
@[dlmf 20.7.E22]
theorem jacobiThetaTwoTau_landen_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoTau (4 * z) (4 * τ) = thetaLandenB τ * jacobiThetaTwoTau (π / 8 - z) τ *
      jacobiThetaTwoTau (π / 8 + z) τ * jacobiThetaTwoTau (3 * π / 8 - z) τ *
        jacobiThetaTwoTau (3 * π / 8 + z) τ := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hK : jacobiThetaTwoTau (4 * z) (4 * τ) * (jacobiThetaThreeNullTau τ *
      jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ) =
      jacobiThetaTwoTau (π / 8 - z) τ * jacobiThetaTwoTau (π / 8 + z) τ *
        jacobiThetaTwoTau (3 * π / 8 - z) τ * jacobiThetaTwoTau (3 * π / 8 + z) τ := by
    have hA := jacobiThetaOneTau_quarter_pi_sub_mul_add (2 * z) (2 * τ) h2τ
    rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at hA
    have hx := jacobiThetaOneTau_mul_jacobiThetaTwoTau (π / 8 - z) τ hτ
    have hy := jacobiThetaOneTau_mul_jacobiThetaTwoTau (π / 8 + z) τ hτ
    rw [show 2 * (π / 8 - z) = π / 4 - 2 * z by ring] at hx
    rw [show 2 * (π / 8 + z) = π / 4 + 2 * z by ring] at hy
    have hL40 := jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
    rw [jacobiThetaThreeTau_quarter_pi τ hτ, jacobiThetaTwoTau_three_eighth_pi_add,
        jacobiThetaTwoTau_three_eighth_pi_sub]
    linear_combination (-(jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ)) * hA +
      (jacobiThetaOneTau (π / 4 - 2 * z) (2 * τ) * jacobiThetaOneTau (π / 4 + 2 * z) (2 * τ)) *
        hL40 -
      (jacobiThetaOneTau (π / 8 + z) τ * jacobiThetaTwoTau (π / 8 + z) τ) * hx -
      (jacobiThetaOneTau (π / 4 - 2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hy
  have hne := one_div_mul_cancel (landen_denominator_ne_zero τ hτ)
  rw [thetaLandenB]
  linear_combination (1 /
      (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ)) * hK -
      jacobiThetaTwoTau (4 * z) (4 * τ) * hne

/-- DLMF 20.7.23: `θ₃(4z|4τ) = B θ₃(π/8 - z) θ₃(π/8 + z) θ₃(3π/8 - z) θ₃(3π/8 + z)`. -/
@[dlmf 20.7.E23]
theorem jacobiThetaThreeTau_landen_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaThreeTau (4 * z) (4 * τ) = thetaLandenB τ * jacobiThetaThreeTau (π / 8 - z) τ *
      jacobiThetaThreeTau (π / 8 + z) τ * jacobiThetaThreeTau (3 * π / 8 - z) τ *
        jacobiThetaThreeTau (3 * π / 8 + z) τ := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hK : jacobiThetaThreeTau (4 * z) (4 * τ) * (jacobiThetaThreeNullTau τ *
      jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ) =
      jacobiThetaThreeTau (π / 8 - z) τ * jacobiThetaThreeTau (π / 8 + z) τ *
        jacobiThetaThreeTau (3 * π / 8 - z) τ * jacobiThetaThreeTau (3 * π / 8 + z) τ := by
    have hA := jacobiThetaThreeTau_quarter_pi_sub_mul_add (2 * z) (2 * τ) h2τ
    rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at hA
    have hx := jacobiThetaThreeTau_mul_jacobiThetaFourTau (π / 8 - z) τ hτ
    have hy := jacobiThetaThreeTau_mul_jacobiThetaFourTau (π / 8 + z) τ hτ
    rw [show 2 * (π / 8 - z) = π / 4 - 2 * z by ring, jacobiThetaFourTau_quarter_pi_sub] at hx
    rw [show 2 * (π / 8 + z) = π / 4 + 2 * z by ring, jacobiThetaFourTau_quarter_pi_add] at hy
    have hL40 := jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
    rw [jacobiThetaThreeTau_quarter_pi τ hτ, jacobiThetaThreeTau_three_eighth_pi_add,
        jacobiThetaThreeTau_three_eighth_pi_sub]
    linear_combination (-(jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ)) * hA +
      (jacobiThetaThreeTau (π / 4 - 2 * z) (2 * τ) * jacobiThetaThreeTau (π / 4 + 2 * z) (2 * τ)) *
        hL40 -
      (jacobiThetaThreeTau (π / 8 + z) τ * jacobiThetaFourTau (π / 8 + z) τ) * hx -
      (jacobiThetaThreeTau (π / 4 + 2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hy
  have hne := one_div_mul_cancel (landen_denominator_ne_zero τ hτ)
  rw [thetaLandenB]
  linear_combination (1 /
      (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ)) * hK -
      jacobiThetaThreeTau (4 * z) (4 * τ) * hne

/-- DLMF 20.7.24: `θ₄(4z|4τ) = B θ₄(z|τ) θ₄(π/4 - z|τ) θ₄(π/4 + z|τ) θ₃(z|τ)`. -/
@[dlmf 20.7.E24]
theorem jacobiThetaFourTau_landen_four (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourTau (4 * z) (4 * τ) = thetaLandenB τ * jacobiThetaFourTau z τ *
      jacobiThetaFourTau (π / 4 - z) τ * jacobiThetaFourTau (π / 4 + z) τ *
        jacobiThetaThreeTau z τ := by
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have hK : jacobiThetaFourTau (4 * z) (4 * τ) * (jacobiThetaThreeNullTau τ *
      jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ) =
      jacobiThetaFourTau z τ * jacobiThetaFourTau (π / 4 - z) τ *
        jacobiThetaFourTau (π / 4 + z) τ * jacobiThetaThreeTau z τ := by
    have hA := jacobiThetaThreeTau_mul_jacobiThetaFourTau (2 * z) (2 * τ) h2τ
    rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at hA
    have hL4 := jacobiThetaThreeTau_mul_jacobiThetaFourTau z τ hτ
    have hL3 := jacobiThetaThreeTau_quarter_pi_sub_mul_add z τ hτ
    have hL40 := jacobiThetaThreeNullTau_mul_jacobiThetaFourNullTau τ hτ
    rw [jacobiThetaThreeTau_quarter_pi τ hτ, jacobiThetaFourTau_quarter_pi_sub,
        jacobiThetaFourTau_quarter_pi_add]
    linear_combination (-(jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ)) * hA +
      (jacobiThetaThreeTau (2 * z) (2 * τ) * jacobiThetaFourTau (2 * z) (2 * τ)) * hL40 -
      (jacobiThetaThreeTau (π / 4 - z) τ * jacobiThetaThreeTau (π / 4 + z) τ) * hL4 -
      (jacobiThetaFourTau (2 * z) (2 * τ) * jacobiThetaFourNullTau (2 * τ)) * hL3
  have hne := one_div_mul_cancel (landen_denominator_ne_zero τ hτ)
  rw [thetaLandenB]
  linear_combination (1 /
      (jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ * jacobiThetaThreeTau (π / 4) τ)) * hK -
      jacobiThetaFourTau (4 * z) (4 * τ) * hne

end DLMF.Theta
