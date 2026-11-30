/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import DLMF.Theta.Basic.Definitions
import DLMF.Theta.Identities.AdditionAndLanden
import DLMFMathlib.Analysis.Calculus.Deriv.Parity
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Theta.Products.InfiniteProducts
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Periodicity
import DLMF.Theta.Basic.Series
import DLMF.Elliptic.Basic.ThetaPeriodicity

/-!
# Theta derivatives and transformations of the lattice parameter

The derivative of the theta quotient and the transformations under
`τ ↦ τ + 1` and `τ ↦ -1 / τ` give DLMF §20.7(vii)–(viii). The file
also gives Watson's expansion from §20.8.
-/

public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace DLMF.Theta

open DLMF.JacobiElliptic (jacobiThetaOneTau_zero)

open DLMF.Elliptic

/-! ### §20.7(viii) Transformations of lattice parameter -/

/-- `e^{iπ m(m+1)} = 1` for integer `m`: `m(m+1)` is even. -/
private lemma exp_pi_mul_I_mul_mul_succ (m : ℤ) : cexp (π * I * (m * (m + 1) : ℤ)) = 1 := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self m
  rw [hk, ← exp_int_mul_two_pi_mul_I k]
  congr 1; push_cast; ring

/-- DLMF 20.7.28: `θ₃(z|τ + 1) = θ₄(z|τ)`. -/
@[dlmf 20.7.E28]
theorem jacobiThetaThreeTau_add_one (z τ : ℂ) :
    jacobiThetaThreeTau z (τ + 1) = jacobiThetaFourTau z τ := by
  rw [jacobiThetaThreeTau_eq_tsum, jacobiThetaFourTau_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [neg_one_zpow_eq_exp, ← exp_add, exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n - 1)
  refine ⟨k, ?_⟩
  have hk2 : (n - 1) * n = k + k := by rw [← hk]; ring
  have hk' : ((n : ℂ) - 1) * n = 2 * k := by
    have := congrArg (fun x : ℤ => (x : ℂ)) hk2
    push_cast at this
    linear_combination this
  linear_combination π * I * hk'

/-- DLMF 20.7.29: `θ₄(z|τ + 1) = θ₃(z|τ)`. -/
@[dlmf 20.7.E29]
theorem jacobiThetaFourTau_add_one (z τ : ℂ) :
    jacobiThetaFourTau z (τ + 1) = jacobiThetaThreeTau z τ := by
  rw [jacobiThetaFourTau, jacobiThetaThreeTau_add_one, jacobiThetaFourTau,
    show z + π / 2 + π / 2 = z + π by ring, jacobiThetaThreeTau_add_pi]

/-- `cexp(iπ(τ+1))^{n(n+1)} = cexp(iπτ)^{n(n+1)}`. -/
private lemma nome_add_one_zpow_mul_succ (τ : ℂ) (n : ℤ) :
    cexp (π * I * (τ + 1)) ^ (n * (n + 1)) = cexp (π * I * τ) ^ (n * (n + 1)) := by
  rw [exp_zpow_eq_exp_intCast_mul, exp_zpow_eq_exp_intCast_mul, show ((n * (n + 1) : ℤ) : ℂ) *
      (π * I * (τ + 1)) =
    ((n * (n + 1) : ℤ) : ℂ) * (π * I * τ) + π * I * ((n * (n + 1) : ℤ) : ℂ) by ring, exp_add,
    exp_pi_mul_I_mul_mul_succ, mul_one]

/-- DLMF 20.7.27: `θ₂(z|τ + 1) = e^{iπ/4} θ₂(z|τ)`. -/
@[dlmf 20.7.E27]
theorem jacobiThetaTwoTau_add_one (z τ : ℂ) :
    jacobiThetaTwoTau z (τ + 1) = cexp (π * I / 4) * jacobiThetaTwoTau z τ := by
  rw [jacobiThetaTwoTau_eq_tsum, jacobiThetaTwoTau_eq_tsum]
  simp_rw [nome_add_one_zpow_mul_succ]
  rw [← mul_assoc, ← exp_add]
  congr 2; ring

/-- DLMF 20.7.26: `θ₁(z|τ + 1) = e^{iπ/4} θ₁(z|τ)`. -/
@[dlmf 20.7.E26]
theorem jacobiThetaOneTau_add_one (z τ : ℂ) :
    jacobiThetaOneTau z (τ + 1) = cexp (π * I / 4) * jacobiThetaOneTau z τ := by
  rw [jacobiThetaOneTau, jacobiThetaTwoTau_add_one, jacobiThetaOneTau]
  ring

/-- `θ₁(x - π/2|τ) = -θ₂(x|τ)` (helper). -/
private lemma jacobiThetaOneTau_sub_half_pi (x τ : ℂ) : jacobiThetaOneTau (x - π / 2) τ =
    -jacobiThetaTwoTau x τ := by
  rw [jacobiThetaOneTau, sub_add_cancel]

/-- `θ₂(x - π/2|τ) = θ₁(x|τ)` (helper). -/
private lemma jacobiThetaTwoTau_sub_half_pi (x τ : ℂ) : jacobiThetaTwoTau (x - π / 2) τ =
    jacobiThetaOneTau x τ := by
  have h := jacobiThetaOneTau_add_half_pi (x - π / 2) τ
  rw [sub_add_cancel] at h
  exact h.symm

/-- `θ₃(x - π/2|τ) = θ₄(x|τ)` (helper). -/
private lemma jacobiThetaThreeTau_sub_half_pi (x τ : ℂ) :
    jacobiThetaThreeTau (x - π / 2) τ = jacobiThetaFourTau x τ := by
  rw [jacobiThetaFourTau, show x + π / 2 = (x - π / 2) + π by ring, jacobiThetaThreeTau_add_pi]

/-- Mixed product `θ₂(0)θ₃(0) θ₁(u+v)θ₄(u-v) = θ₁θ₄(u) θ₂θ₃(v) + θ₂θ₃(u) θ₁θ₄(v)` (helper). -/
theorem jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ * jacobiThetaThreeNullTau τ *
        (jacobiThetaOneTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaOneTau u τ * jacobiThetaFourTau u τ *
          (jacobiThetaTwoTau v τ * jacobiThetaThreeTau v τ) +
        jacobiThetaTwoTau u τ * jacobiThetaThreeTau u τ *
          (jacobiThetaOneTau v τ * jacobiThetaFourTau v τ) := by
  have hσ : 0 < (τ / 2).im := by simp; linarith
  have h2 : 2 * (τ / 2) = τ := by ring
  have k1 := jacobiThetaOneTau_mul_jacobiThetaOneTau u (v - π / 2) (τ / 2) hσ
  have k2 := jacobiThetaOneTau_mul_jacobiThetaOneTau v (u - π / 2) (τ / 2) hσ
  rw [h2, jacobiThetaOneTau_sub_half_pi, show u + (v - π / 2) = (u + v) - π / 2 by ring,
    show u - (v - π / 2) = (u - v) + π / 2 by ring, jacobiThetaThreeTau_sub_half_pi,
    jacobiThetaTwoTau_add_half_pi, jacobiThetaTwoTau_sub_half_pi,
        jacobiThetaThreeTau_add_half_pi] at k1
  rw [h2, jacobiThetaOneTau_sub_half_pi, show v + (u - π / 2) = (u + v) - π / 2 by ring,
    show v - (u - π / 2) = -(u - v) + π / 2 by ring, jacobiThetaThreeTau_sub_half_pi,
    jacobiThetaTwoTau_add_half_pi, jacobiThetaTwoTau_sub_half_pi, jacobiThetaThreeTau_add_half_pi,
    jacobiThetaOneTau_neg, jacobiThetaFourTau_neg] at k2
  have d1u := two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul u (τ / 2) hσ
  have d1v := two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul v (τ / 2) hσ
  have d2u := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul u (τ / 2) hσ
  have d2v := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul v (τ / 2) hσ
  have d20 := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul 0 (τ / 2) hσ
  rw [h2] at d1u d1v d2u d2v d20
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau] at d1u d1v d2u d2v d20 ⊢
  set g := jacobiThetaTwoTau 0 (τ / 2)
  linear_combination (1 / 2 * (jacobiThetaOneTau (u + v) τ * jacobiThetaFourTau (u - v) τ)) * d20
    + g ^ 2 / 4 * k1 + g ^ 2 / 4 * k2
    - (1 / 2 * (jacobiThetaTwoTau v τ * jacobiThetaThreeTau v τ)) * d1u
    - (jacobiThetaOneTau u (τ / 2) * g / 4) * d2v
    - (1 / 2 * (jacobiThetaOneTau v τ * jacobiThetaFourTau v τ)) * d2u
    - (jacobiThetaTwoTau u (τ / 2) * g / 4) * d1v

/-- Mixed product `θ₂(0)θ₄(0) θ₂(u+v)θ₄(u-v) = θ₂θ₄(u) θ₂θ₄(v) - θ₁θ₃(u) θ₁θ₃(v)` (helper). -/
theorem jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub (u v τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau τ * jacobiThetaFourNullTau τ *
        (jacobiThetaTwoTau (u + v) τ * jacobiThetaFourTau (u - v) τ) =
      jacobiThetaTwoTau u τ * jacobiThetaFourTau u τ *
          (jacobiThetaTwoTau v τ * jacobiThetaFourTau v τ) -
        jacobiThetaOneTau u τ * jacobiThetaThreeTau u τ *
          (jacobiThetaOneTau v τ * jacobiThetaThreeTau v τ) := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  have h := jacobiThetaOneTau_add_mul_jacobiThetaFourTau_sub (u + π / 2) v (τ + 1) hτ1
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau,
    jacobiThetaOneTau_add_one, jacobiThetaTwoTau_add_one, jacobiThetaThreeTau_add_one,
    jacobiThetaFourTau_add_one] at h ⊢
  rw [show u + π / 2 + v = (u + v) + π / 2 by ring, show u + π / 2 - v = (u - v) + π / 2 by ring,
    jacobiThetaOneTau_add_half_pi, jacobiThetaTwoTau_add_half_pi, jacobiThetaThreeTau_add_half_pi,
        jacobiThetaFourTau_add_half_pi,
    jacobiThetaOneTau_add_half_pi, jacobiThetaThreeTau_add_half_pi] at h
  have hε : cexp (π * I / 4) ^ 2 ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  apply mul_left_cancel₀ hε
  linear_combination h

/-! ### §20.7(vii) Derivatives of ratios of theta functions -/

/-- DLMF 20.7.25: `d/dz (θ₂(z|τ)/θ₄(z|τ)) = -θ₃²(0|τ) θ₁(z|τ) θ₃(z|τ)/θ₄²(z|τ)` where
`θ₄(z|τ) ≠ 0`. Corrected from the printed DLMF formula: the hypothesis `θ₄(z|τ) ≠ 0` is added,
since at a zero of `θ₄` the quotient has a pole (Lean's `x / 0 = 0`). -/
@[dlmf 20.7.E25]
theorem hasDerivAt_jacobiThetaTwoTau_div_four {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiThetaFourTau z τ ≠ 0) :
    HasDerivAt (fun w => jacobiThetaTwoTau w τ / jacobiThetaFourTau w τ)
      (-(jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaOneTau z τ * jacobiThetaThreeTau z τ) /
        jacobiThetaFourTau z τ ^ 2) z := by
  have hd : ∀ j, ∀ x : ℂ, HasDerivAt (fun w => jacobiThetaTau j w τ)
      (deriv (fun w => jacobiThetaTau j w τ) x) x :=
    fun j x => ((differentiable_jacobiThetaTau j hτ) x).hasDerivAt
  have h2 := hd 2 z
  have h4 := hd 4 z
  simp only [jacobiThetaTau] at h2 h4
  set a := deriv (fun w => jacobiThetaTwoTau w τ) z
  set b := deriv (fun w => jacobiThetaFourTau w τ) z
  -- differentiate the mixed identity in `v` at `0`
  have hL : HasDerivAt (fun v => jacobiThetaTwoNullTau τ * jacobiThetaFourNullTau τ *
      (jacobiThetaTwoTau (z + v) τ * jacobiThetaFourTau (z - v) τ))
      (jacobiThetaTwoNullTau τ * jacobiThetaFourNullTau τ *
        (a * jacobiThetaFourTau z τ + jacobiThetaTwoTau z τ * -b)) 0 := by
    have h2' : HasDerivAt (fun w => jacobiThetaTwoTau w τ) a (z + 0) := by rwa [add_zero]
    have h4' : HasDerivAt (fun w => jacobiThetaFourTau w τ) b (z - 0) := by rwa [sub_zero]
    have := ((h2'.comp_const_add z 0).mul (h4'.comp_const_sub z 0)).const_mul
      (jacobiThetaTwoNullTau τ * jacobiThetaFourNullTau τ)
    simp only [add_zero, sub_zero] at this
    exact this
  have d1 := hd 1 0
  have d2 := hd 2 0
  have d3 := hd 3 0
  have d4 := hd 4 0
  simp only [jacobiThetaTau] at d1 d2 d3 d4
  have e2 := deriv_zero_of_eventually_even (f := fun w => jacobiThetaTwoTau w τ)
    (Eventually.of_forall fun w => jacobiThetaTwoTau_neg w τ)
  have e3 := deriv_zero_of_eventually_even (f := fun w => jacobiThetaThreeTau w τ)
    (Eventually.of_forall fun w => jacobiThetaThreeTau_neg w τ)
  have e4 := deriv_zero_of_eventually_even (f := fun w => jacobiThetaFourTau w τ)
    (Eventually.of_forall fun w => jacobiThetaFourTau_neg w τ)
  rw [e2] at d2; rw [e3] at d3; rw [e4] at d4
  have e1 := jacobiThetaOneDerivNullTau_eq_mul hτ
  simp only [jacobiThetaOneDerivNullTau] at e1
  rw [e1] at d1
  have hR := ((d2.mul d4).const_mul (jacobiThetaTwoTau z τ * jacobiThetaFourTau z τ)).sub
    ((d1.mul d3).const_mul (jacobiThetaOneTau z τ * jacobiThetaThreeTau z τ))
  have hLR : HasDerivAt (fun v => jacobiThetaTwoNullTau τ * jacobiThetaFourNullTau τ *
      (jacobiThetaTwoTau (z + v) τ * jacobiThetaFourTau (z - v) τ))
      (-(jacobiThetaOneTau z τ * jacobiThetaThreeTau z τ *
        (jacobiThetaTwoNullTau τ * jacobiThetaThreeNullTau τ * jacobiThetaFourNullTau τ *
          jacobiThetaThreeTau 0 τ))) 0 := by
    convert hR using 1
    swap
    · simp only [jacobiThetaOneTau_zero]; ring
    funext v
    exact jacobiThetaTwoTau_add_mul_jacobiThetaFourTau_sub z v τ hτ
  have heq := hL.unique hLR
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero hτ
  have hW : a * jacobiThetaFourTau z τ - jacobiThetaTwoTau z τ * b =
      -(jacobiThetaThreeNullTau τ ^ 2 * jacobiThetaOneTau z τ * jacobiThetaThreeTau z τ) := by
    apply mul_left_cancel₀ (mul_ne_zero n2 n4)
    simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at heq ⊢
    linear_combination heq
  have := h2.div h4 hz
  rwa [hW] at this

/-! ### §20.7(viii) Transformations of lattice parameter (continued) -/

/-- DLMF 20.7.32: `(-iτ)^{1/2} θ₃(z|τ) = exp(iτ'z²/π) θ₃(zτ'|τ')`, `τ' = -1/τ`, principal
square root, `Im τ > 0`. -/
@[dlmf 20.7.E32]
theorem jacobiThetaThreeTau_neg_inv {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaThreeTau z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaThreeTau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0))
  rw [jacobiThetaThreeTau, jacobiTheta₂_functional_equation, jacobiThetaThreeTau,
    show z * (-1 / τ) / π = -(z / π / τ) by field_simp, jacobiTheta₂_neg_left]
  field_simp

/-- DLMF 20.7.33: `(-iτ)^{1/2} θ₄(z|τ) = exp(iτ'z²/π) θ₂(zτ'|τ')`, `τ' = -1/τ`, `Im τ > 0`. -/
@[dlmf 20.7.E33]
theorem jacobiThetaFourTau_neg_inv {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaFourTau z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaTwoTau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [jacobiThetaFourTau, jacobiThetaThreeTau_neg_inv hτ,
    (jacobiThetaTwoTau_half_periods (z * (-1 / τ)) (-1 / τ)).2.1, thetaMultiplierM,
    show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring, ← mul_assoc, ← exp_add]
  congr 2
  field_simp [pi_ne_zero']
  ring

/-- DLMF 20.7.31: `(-iτ)^{1/2} θ₂(z|τ) = exp(iτ'z²/π) θ₄(zτ'|τ')`, `τ' = -1/τ`, `Im τ > 0`. -/
@[dlmf 20.7.E31]
theorem jacobiThetaTwoTau_neg_inv {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaTwoTau z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaFourTau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [jacobiThetaTwoTau, mul_left_comm, jacobiThetaThreeTau_neg_inv hτ,
    show (z + π * τ / 2) * (-1 / τ) = z * (-1 / τ) - π / 2 by field_simp; ring,
    jacobiThetaFourTau, ← jacobiThetaThreeTau_add_pi (z * (-1 / τ) - π / 2),
    show z * (-1 / τ) - π / 2 + π = z * (-1 / τ) + π / 2 by ring, ← mul_assoc, ← exp_add]
  congr 2
  field_simp [pi_ne_zero']
  ring

/-- DLMF 20.7.30: `(-iτ)^{1/2} θ₁(z|τ) = -i exp(iτ'z²/π) θ₁(zτ'|τ')`, `τ' = -1/τ`, `Im τ > 0`. -/
@[dlmf 20.7.E30]
theorem jacobiThetaOneTau_neg_inv {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaOneTau z τ =
      -I * cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaOneTau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [jacobiThetaOneTau, mul_neg, jacobiThetaTwoTau_neg_inv hτ,
    (jacobiThetaOneTau_half_periods (z * (-1 / τ)) (-1 / τ)).2.1, thetaMultiplierM,
    show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring]
  have h : cexp (I * (-1 / τ) * (z + π / 2) ^ 2 / π) =
      cexp (I * (-1 / τ) * z ^ 2 / π) * cexp (I * (z * (-1 / τ)) + π * I * (-1 / τ) / 4) := by
    rw [← exp_add]; congr 1; field_simp [pi_ne_zero']; ring
  rw [h]
  ring_nf
  rw [I_sq]
  ring

/-- Multipliability of `1 - c y^{k+1}`-type products (helper). -/
private lemma hasProd_one_sub_of_norm_le_pow {f : ℕ → ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (hf : ∀ k, ‖f k‖ ≤ ρ ^ (k + 1)) :
    HasProd (fun k => 1 - f k) (∏' k, (1 - f k)) := by
  have h0 : 0 ≤ ρ := by have := hf 0; rw [pow_one] at this; exact (norm_nonneg _).trans this
  have hs : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 hρ))
  exact (multipliable_one_sub_of_summable hs).hasProd

/-- The product identity `θ₂(0|τ+½) η(2τ) = 2 e^{iπ/8} η(τ) η(4τ)` (helper for 20.7.34). -/
private lemma jacobiThetaTwoNullTau_add_half_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau (τ + 1 / 2) * ModularForm.eta (2 * τ) =
      2 * cexp (π * I / 8) * (ModularForm.eta τ * ModularForm.eta (4 * τ)) := by
  have hτ' : 0 < (τ + 1 / 2).im := by simpa using hτ
  obtain ⟨-, h2⟩ := jacobiThetaTwoTau_hasProd 0 hτ'
  set p := cexp (2 * π * I * τ) with hp
  have hpn : ‖p‖ < 1 := by
    rw [hp, norm_exp]
    have : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp
    rw [this, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg _
  have hE2 : cexp (π * I * (τ + 1 / 2)) ^ 2 = -p := by
    rw [← exp_nat_mul, hp, show ((2 : ℕ) : ℂ) * (π * I * (τ + 1 / 2)) = 2 * π * I * τ + π * I by
      push_cast; ring, exp_add, exp_pi_mul_I]; ring
  have pw : ∀ (m k : ℕ), 1 ≤ m → ‖p ^ (m * (k + 1))‖ ≤ ‖p‖ ^ (k + 1) := fun m k hm => by
    rw [norm_pow]; exact pow_le_pow_of_le_one hp0 hpn.le (by nlinarith)
  have pw' : ∀ k : ℕ, ‖p ^ (2 * k + 1)‖ ≤ ‖p‖ ^ (k + 1) := fun k => by
    rw [norm_pow]; exact pow_le_pow_of_le_one hp0 hpn.le (by omega)
  have hA := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => p ^ (k + 1)) (fun k => by simp)
  have hB := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => p ^ (2 * (k + 1)))
      (fun k => pw 2 k (by norm_num))
  have hC := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => p ^ (4 * (k + 1)))
      (fun k => pw 4 k (by norm_num))
  have hBp := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => -p ^ (2 * (k + 1))) (fun k => by
    rw [norm_neg]; exact pw 2 k (by norm_num))
  have hO := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => p ^ (2 * k + 1)) pw'
  have hD := hasProd_one_sub_of_norm_le_pow hpn (f := fun k => -(-p) ^ (k + 1)) (fun k => by
    rw [norm_neg, norm_pow, norm_neg])
  simp only [sub_neg_eq_add] at hBp hD
  set A := ∏' k : ℕ, (1 - p ^ (k + 1))
  set B := ∏' k : ℕ, (1 - p ^ (2 * (k + 1)))
  set C := ∏' k : ℕ, (1 - p ^ (4 * (k + 1)))
  set Bp := ∏' k : ℕ, (1 + p ^ (2 * (k + 1)))
  set O := ∏' k : ℕ, (1 - p ^ (2 * k + 1))
  set D := ∏' k : ℕ, (1 + (-p) ^ (k + 1))
  have hAs : A = O * B := by
    refine hA.unique (HasProd.even_mul_odd hO ?_)
    convert hB using 3
  have hDs : D = O * Bp := by
    refine hD.unique (HasProd.even_mul_odd ?_ ?_)
    · convert hO using 2 with k; rw [neg_pow, pow_succ, pow_mul]; norm_num; ring
    · convert hBp using 2 with k
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, neg_pow, pow_mul, pow_mul]; norm_num
  have hCs : C = B * Bp := by
    refine hC.unique ?_
    convert hB.mul hBp using 2 with k
    rw [show 4 * (k + 1) = 2 * (k + 1) + 2 * (k + 1) by ring, pow_add]; ring
  have hfac : ∀ k : ℕ, (1 - cexp (π * I * (τ + 1 / 2)) ^ (2 * (k + 1))) *
      (1 + 2 * cexp (π * I * (τ + 1 / 2)) ^ (2 * (k + 1)) * cos (2 * 0) +
        cexp (π * I * (τ + 1 / 2)) ^ (4 * (k + 1))) =
      (1 - p ^ (2 * (k + 1))) * (1 + (-p) ^ (k + 1)) := fun k => by
    rw [pow_mul, show 4 * (k + 1) = 2 * (2 * (k + 1)) by ring, pow_mul, hE2, mul_zero, cos_zero]
    have hy2 : ((-p) ^ (k + 1)) ^ 2 = p ^ (2 * (k + 1)) := by
      rw [← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul]
    rw [show (-p) ^ (2 * (k + 1)) = ((-p) ^ (k + 1)) ^ 2 by rw [← pow_mul, mul_comm]]
    linear_combination (-(1 + (-p) ^ (k + 1))) * hy2
  have h2' : jacobiThetaTwoNullTau (τ + 1 / 2) = 2 * cexp (π * I * (τ + 1 / 2) / 4) * (B * D) := by
    rw [jacobiThetaTwoNullTau, h2, tprod_congr hfac, (hB.mul hD).tprod_eq, cos_zero, mul_one]
  have heta : ∀ (m : ℕ) (T : ℂ), cexp (2 * π * I * T) = p ^ m →
      ModularForm.eta T = cexp (2 * π * I * T / 24) * ∏' k : ℕ, (1 - p ^ (m * (k + 1))) := by
    intro m T hT
    rw [ModularForm.eta]
    simp only [ModularForm.eta_q_eq_pow, hT, ← pow_mul]
    rfl
  have e1 := heta 1 τ (by rw [pow_one])
  have e2 := heta 2 (2 * τ) (by rw [hp, ← exp_nat_mul]; congr 1; push_cast; ring)
  have e4 := heta 4 (4 * τ) (by rw [hp, ← exp_nat_mul]; congr 1; push_cast; ring)
  simp only [one_mul] at e1
  rw [h2', e1, e2, e4, hDs, show (∏' k : ℕ, (1 - p ^ (k + 1))) = A from rfl, hAs,
    show (∏' k : ℕ, (1 - p ^ (4 * (k + 1)))) = C from rfl, hCs]
  have hx : cexp (π * I * (τ + 1 / 2) / 4) * cexp (2 * π * I * (2 * τ) / 24) =
      cexp (π * I / 8) * (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * (4 * τ) / 24)) := by
    simp only [← exp_add]; congr 1; ring
  linear_combination (2 * (B * (O * Bp)) * B) * hx

/-- The common value `θ₂(0|τ+½)/(2e^{iπ/4})` of the two quotients in 20.7.34 (helper). -/
private lemma jacobiTheta_iq_quotients_eq (z τ : ℂ) (hτ : 0 < τ.im) :
    (jacobiThetaOneTau z (τ + 1 / 2) ≠ 0 →
      jacobiThetaOneTau z (2 * τ) * jacobiThetaThreeTau z (2 * τ) /
        jacobiThetaOneTau z (τ + 1 / 2) = jacobiThetaTwoNullTau (τ + 1 / 2) /
            (2 * cexp (π * I / 4))) ∧
    (jacobiThetaTwoTau z (τ + 1 / 2) ≠ 0 →
      jacobiThetaTwoTau z (2 * τ) * jacobiThetaFourTau z (2 * τ) /
        jacobiThetaTwoTau z (τ + 1 / 2) = jacobiThetaTwoNullTau (τ + 1 / 2) /
            (2 * cexp (π * I / 4))) := by
  have hτ' : 0 < (τ + 1 / 2).im := by simpa using hτ
  have h2 : 2 * (τ + 1 / 2) = 2 * τ + 1 := by ring
  have hD1 := two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul z (τ + 1 / 2) hτ'
  have hD2 := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul z (τ + 1 / 2) hτ'
  rw [h2, jacobiThetaOneTau_add_one, jacobiThetaFourTau_add_one] at hD1
  rw [h2, jacobiThetaTwoTau_add_one, jacobiThetaThreeTau_add_one] at hD2
  have hne : cexp (π * I / 4) ≠ 0 := exp_ne_zero _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_eq_div_iff h (mul_ne_zero two_ne_zero hne)]
    linear_combination hD1
  · rw [div_eq_div_iff h (mul_ne_zero two_ne_zero hne)]
    linear_combination hD2

/-- `θ₂(0|τ+½)/(2e^{iπ/4}) = e^{-iπ/8} η(τ)η(4τ)/η(2τ)` (helper). -/
private lemma jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwoNullTau (τ + 1 / 2) / (2 * cexp (π * I / 4)) =
      cexp (-(π * I / 8)) *
          (ModularForm.eta τ * ModularForm.eta (4 * τ) / ModularForm.eta (2 * τ)) := by
  have key := jacobiThetaTwoNullTau_add_half_mul_eta hτ
  have hη2 : ModularForm.eta (2 * τ) ≠ 0 :=
    ModularForm.eta_ne_zero (by show 0 < (2 * τ).im; simp; linarith)
  have hee : cexp (π * I / 4) = cexp (π * I / 8) * cexp (π * I / 8) := by
    rw [← exp_add]; congr 1; ring
  have hinv : cexp (-(π * I / 8)) * cexp (π * I / 8) = 1 := by rw [← exp_add]; simp
  have hne : cexp (π * I / 4) ≠ 0 := exp_ne_zero _
  rw [div_eq_iff (mul_ne_zero two_ne_zero hne), hee]
  linear_combination (ModularForm.eta (2 * τ))⁻¹ * key -
    jacobiThetaTwoNullTau (τ + 1 / 2) * mul_inv_cancel₀ hη2 -
    2 * cexp (π * I / 8) * (ModularForm.eta τ * ModularForm.eta (4 * τ)) *
      (ModularForm.eta (2 * τ))⁻¹ * hinv

/-- DLMF 20.7.34 (`q² ↔ 2τ`, `iq ↔ τ + 1/2`), **corrected**: the squared, branch-free form
`(θ₁(z|2τ)θ₃(z|2τ)/θ₁(z|τ+½))² = (θ₂(z|2τ)θ₄(z|2τ)/θ₂(z|τ+½))² = e^{-iπ/4} θ₂(0|2τ)θ₄(0|2τ)/2`
for all `τ` with `Im τ > 0` and nonvanishing denominators.
Corrected from the printed DLMF formula: with principal `√` and `i^{-1/4} = e^{-iπ/8}` the
printed identity fails by a sign for some `τ` (e.g. `τ = -2.19 + 1.29i`); squaring removes the
branch (see also `jacobiTheta_reduction_iq_eta` and `jacobiTheta_reduction_iq_rectangular`).
The nonvanishing hypotheses are added because Lean's `x / 0 = 0` makes the quotients false at
the zeros. -/
@[dlmf 20.7.E34 "corrected: squared form; printed principal-root form only up to sign"]
theorem jacobiTheta_reduction_iq_sq (z τ : ℂ) (hτ : 0 < τ.im) :
    (jacobiThetaOneTau z (τ + 1 / 2) ≠ 0 →
      (jacobiThetaOneTau z (2 * τ) * jacobiThetaThreeTau z (2 * τ) /
        jacobiThetaOneTau z (τ + 1 / 2)) ^ 2 =
        cexp (-(π * I / 4)) *
          (jacobiThetaTwoNullTau (2 * τ) * jacobiThetaFourNullTau (2 * τ) / 2)) ∧
    (jacobiThetaTwoTau z (τ + 1 / 2) ≠ 0 →
      (jacobiThetaTwoTau z (2 * τ) * jacobiThetaFourTau z (2 * τ) /
        jacobiThetaTwoTau z (τ + 1 / 2)) ^ 2 =
        cexp (-(π * I / 4)) *
          (jacobiThetaTwoNullTau (2 * τ) * jacobiThetaFourNullTau (2 * τ) / 2)) := by
  have hτ' : 0 < (τ + 1 / 2).im := by simpa using hτ
  have h2 : 2 * (τ + 1 / 2) = 2 * τ + 1 := by ring
  have hD1 := two_mul_jacobiThetaOneTau_mul_jacobiThetaFourTau_two_mul z (τ + 1 / 2) hτ'
  have hD2 := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul z (τ + 1 / 2) hτ'
  have hN := two_mul_jacobiThetaTwoTau_mul_jacobiThetaThreeTau_two_mul 0 (τ + 1 / 2) hτ'
  rw [h2, jacobiThetaOneTau_add_one, jacobiThetaFourTau_add_one] at hD1
  rw [h2, jacobiThetaTwoTau_add_one, jacobiThetaThreeTau_add_one] at hD2 hN
  set e := cexp (π * I / 4) with he
  have hne : e ≠ 0 := exp_ne_zero _
  have hinv : cexp (-(π * I / 4)) = e⁻¹ := by rw [exp_neg]
  rw [hinv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hR : jacobiThetaOneTau z (2 * τ) * jacobiThetaThreeTau z (2 * τ) /
        jacobiThetaOneTau z (τ + 1 / 2) = jacobiThetaTwoNullTau (τ + 1 / 2) / (2 * e) := by
      rw [div_eq_div_iff h (mul_ne_zero two_ne_zero hne)]
      linear_combination hD1
    rw [hR, div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne))]
    linear_combination -hN - 2 * e * jacobiThetaTwoNullTau (2 * τ) *
      jacobiThetaFourNullTau (2 * τ) * inv_mul_cancel₀ hne
  · have hR : jacobiThetaTwoTau z (2 * τ) * jacobiThetaFourTau z (2 * τ) /
        jacobiThetaTwoTau z (τ + 1 / 2) = jacobiThetaTwoNullTau (τ + 1 / 2) / (2 * e) := by
      rw [div_eq_div_iff h (mul_ne_zero two_ne_zero hne)]
      linear_combination hD2
    rw [hR, div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hne))]
    linear_combination -hN - 2 * e * jacobiThetaTwoNullTau (2 * τ) *
      jacobiThetaFourNullTau (2 * τ) * inv_mul_cancel₀ hne

/-- On the imaginary axis Dedekind's `η` is a positive real (helper for 20.7.34). -/
private lemma exists_pos_eta_I_mul_eq {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.eta (I * s) = r := by
  set x : ℝ := Real.exp (-(2 * π * s)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, ← Real.exp_zero];
                         exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hq : cexp (2 * π * I * (I * s)) = (x : ℂ) := by
    rw [hx, ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have hxn : ‖(x : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  have hP := (ModularForm.multipliable_one_sub_pow hxn).hasProd
  set P := ∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1)) with hPdef
  have hS : IsClosed {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} :=
    (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)
  have hmem : P ∈ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re} := by
    refine hS.mem_of_tendsto hP (Eventually.of_forall fun F => ?_)
    have : ∏ n ∈ F, (1 - (x : ℂ) ^ (n + 1)) = ((∏ n ∈ F, (1 - x ^ (n + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Set.mem_ofPred_eq, this, ofReal_im, ofReal_re]
    exact ⟨rfl, Finset.prod_nonneg fun n _ => by
      have : x ^ (n + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
      linarith⟩
  have hPne : P ≠ 0 := by
    have := ModularForm.eta_tprod_ne_zero (z := I * s)
        (by show 0 < (I * (s : ℂ)).im; simpa using hs)
    simpa only [ModularForm.eta_q_eq_pow, hq] using this
  have hPr : P = (P.re : ℂ) := ext (by simp) (by simp [hmem.1])
  have hPpos : 0 < P.re := lt_of_le_of_ne hmem.2 (fun h => hPne (by rw [hPr, ← h]; simp))
  refine ⟨Real.exp (-(2 * π * s) / 24) * P.re, by positivity, ?_⟩
  rw [ModularForm.eta]
  simp only [ModularForm.eta_q_eq_pow, hq]
  rw [← hPdef, Function.Periodic.qParam]
  push_cast
  rw [← hPr]; congr 1; congr 1; ring_nf; rw [I_sq]; ring

/-- The principal root in 20.7.34 is the eta quotient on the imaginary axis (helper). -/
private lemma cpow_half_jacobiThetaNull_eq_eta_quotient {t : ℝ} (ht : 0 < t) :
    (jacobiThetaTwoNullTau (2 * (I * t)) * jacobiThetaFourNullTau (2 * (I * t)) / 2) ^ (1 / 2 : ℂ) =
      ModularForm.eta (I * t) * ModularForm.eta (4 * (I * t)) / ModularForm.eta (2 * (I * t)) := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  obtain ⟨r1, hr1, e1⟩ := exists_pos_eta_I_mul_eq ht
  obtain ⟨r2, hr2, e2⟩ := exists_pos_eta_I_mul_eq (show 0 < 2 * t by linarith)
  obtain ⟨r4, hr4, e4⟩ := exists_pos_eta_I_mul_eq (show 0 < 4 * t by linarith)
  have hW : ModularForm.eta (I * t) * ModularForm.eta (4 * (I * t)) /
      ModularForm.eta (2 * (I * t)) =
      ((r1 * r4 / r2 : ℝ) : ℂ) := by
    rw [show 4 * (I * (t : ℂ)) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
      show 2 * (I * (t : ℂ)) = I * ((2 * t : ℝ) : ℂ) by push_cast; ring, e1, e2, e4]
    push_cast; ring
  -- the null value θ₂(0|τ+½) is nonzero
  have hη2 : ModularForm.eta (2 * (I * t)) ≠ 0 :=
    ModularForm.eta_ne_zero (by show 0 < (2 * (I * (t : ℂ))).im; simpa using ht)
  have hN : jacobiThetaTwoTau 0 (I * t + 1 / 2) ≠ 0 := by
    intro h0
    have key := jacobiThetaTwoNullTau_add_half_mul_eta hτ
    rw [jacobiThetaTwoNullTau, h0, zero_mul] at key
    have : ModularForm.eta (I * t) * ModularForm.eta (4 * (I * t)) ≠ 0 :=
      mul_ne_zero (ModularForm.eta_ne_zero (by show 0 < (I * (t : ℂ)).im; simpa using ht))
        (ModularForm.eta_ne_zero (by show 0 < (4 * (I * (t : ℂ))).im; simpa using ht))
    exact this (by
      have h2 : (2 : ℂ) * cexp (π * I / 8) ≠ 0 := mul_ne_zero two_ne_zero (exp_ne_zero _)
      exact (mul_eq_zero.mp key.symm).resolve_left h2)
  have hsq := (jacobiTheta_reduction_iq_sq 0 (I * t) hτ).2 hN
  have heta := ((jacobiTheta_iq_quotients_eq 0 (I * t) hτ).2 hN).trans
      (jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient hτ)
  rw [heta, hW] at hsq
  have hX : jacobiThetaTwoNullTau (2 * (I * t)) * jacobiThetaFourNullTau (2 * (I * t)) / 2 =
      ((r1 * r4 / r2 : ℝ) : ℂ) ^ 2 := by
    have he : cexp (-(π * I / 8)) ^ 2 = cexp (-(π * I / 4)) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hne : cexp (-(π * I / 4)) ≠ 0 := exp_ne_zero _
    apply mul_left_cancel₀ hne
    rw [← hsq, mul_pow, he]
  rw [hX, hW, ← ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

/-- DLMF 20.7.34 as printed (`i^{-1/4} = e^{-iπ/8}`, principal square root), in the rectangular case
`τ = it`, `t > 0`, where it holds.
Corrected from the printed DLMF formula: the principal-root form is only valid up to sign for
general `τ`, so it is restricted here to `τ = it`; the full-domain form is
`jacobiTheta_reduction_iq_eta`. -/
@[dlmf 20.7.E34 "printed form, restricted to the rectangular case τ = it"]
theorem jacobiTheta_reduction_iq_rectangular (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (jacobiThetaOneTau z (I * t + 1 / 2) ≠ 0 →
      jacobiThetaOneTau z (2 * (I * t)) * jacobiThetaThreeTau z (2 * (I * t)) /
        jacobiThetaOneTau z (I * t + 1 / 2) =
        cexp (-(π * I / 8)) * (jacobiThetaTwoNullTau (2 * (I * t)) *
          jacobiThetaFourNullTau (2 * (I * t)) / 2) ^ (1 / 2 : ℂ)) ∧
    (jacobiThetaTwoTau z (I * t + 1 / 2) ≠ 0 →
      jacobiThetaTwoTau z (2 * (I * t)) * jacobiThetaFourTau z (2 * (I * t)) /
        jacobiThetaTwoTau z (I * t + 1 / 2) =
        cexp (-(π * I / 8)) * (jacobiThetaTwoNullTau (2 * (I * t)) *
          jacobiThetaFourNullTau (2 * (I * t)) / 2) ^ (1 / 2 : ℂ)) := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  obtain ⟨h1, h2⟩ := jacobiTheta_iq_quotients_eq z (I * t) hτ
  rw [cpow_half_jacobiThetaNull_eq_eta_quotient ht]
  exact ⟨fun h => (h1 h).trans (jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient hτ), fun h =>
      (h2 h).trans (jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient hτ)⟩

/-- DLMF 20.7.34 (`q² ↔ 2τ`, `iq ↔ τ + 1/2`), **corrected full-domain form**: for all `τ` with
`Im τ > 0`, `θ₁(z|2τ)θ₃(z|2τ)/θ₁(z|τ+½) = θ₂(z|2τ)θ₄(z|2τ)/θ₂(z|τ+½) = e^{-iπ/8} η(τ)η(4τ)/η(2τ)`
with Dedekind's `η` (Mathlib's `ModularForm.eta`, `η(τ) = e^{iπτ/12} ∏ (1 - e^{2πinτ})`), at
nonvanishing denominators. Corrected from the printed DLMF formula: the printed
`e^{-iπ/8} (θ₂(0|2τ)θ₄(0|2τ)/2)^{1/2}` with the principal root is wrong by a sign for some `τ`
(e.g. `τ = -2.19 + 1.29i`); the eta quotient is the holomorphic square root
`q^{1/4} ∏ (1 - q^{8n})(1 - q^{4n-2})` of `θ₂(0|2τ)θ₄(0|2τ)/2` (product forms 20.4.2–20.4.4),
which agrees with the principal root for `τ = it`. Checked with mpmath at 200 random `(z, τ)`. -/
@[dlmf 20.7.E34 "corrected full-domain form: explicit eta-quotient square root"]
theorem jacobiTheta_reduction_iq_eta (z τ : ℂ) (hτ : 0 < τ.im) :
    (jacobiThetaOneTau z (τ + 1 / 2) ≠ 0 →
      jacobiThetaOneTau z (2 * τ) * jacobiThetaThreeTau z (2 * τ) /
        jacobiThetaOneTau z (τ + 1 / 2) =
        cexp (-(π * I / 8)) *
          (ModularForm.eta τ * ModularForm.eta (4 * τ) / ModularForm.eta (2 * τ))) ∧
    (jacobiThetaTwoTau z (τ + 1 / 2) ≠ 0 →
      jacobiThetaTwoTau z (2 * τ) * jacobiThetaFourTau z (2 * τ) /
        jacobiThetaTwoTau z (τ + 1 / 2) =
        cexp (-(π * I / 8)) *
          (ModularForm.eta τ * ModularForm.eta (4 * τ) / ModularForm.eta (2 * τ))) := by
  obtain ⟨h1, h2⟩ := jacobiTheta_iq_quotients_eq z τ hτ
  exact ⟨fun h => (h1 h).trans (jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient hτ), fun h =>
      (h2 h).trans (jacobiThetaTwoNullTau_add_half_div_eq_eta_quotient hτ)⟩

/-! ### §20.8 Watson's expansions -/

/-- DLMF 20.8.1:
`θ₂(0)θ₃(z)θ₄(z)/θ₂(z) = 2 ∑_{n∈ℤ} (-1)ⁿ q^{n²} e^{2inz}/(q^{-n} e^{-iz} + qⁿ e^{iz})`,
where `θ₂(z|τ) ≠ 0`. Corrected from the printed DLMF formula: the hypothesis `θ₂(z|τ) ≠ 0` is
added, since with Lean's `x / 0 = 0` the left side is false at the zeros of `θ₂`. -/
@[dlmf 20.8.E1]
theorem jacobiTheta_watson_expansion {z τ : ℂ} (hτ : 0 < τ.im) (hz : jacobiThetaTwoTau z τ ≠ 0) :
    HasSum (fun n : ℤ => 2 * ((-1 : ℂ) ^ n * cexp (π * I * τ) ^ (n ^ 2) * cexp (2 * I * n * z) /
        (cexp (π * I * τ) ^ (-n) * cexp (-(I * z)) + cexp (π * I * τ) ^ n * cexp (I * z))))
      (jacobiThetaTwoNullTau τ * jacobiThetaThreeTau z τ * jacobiThetaFourTau z τ /
        jacobiThetaTwoTau z τ) := by
  sorry

end DLMF.Theta

end
