/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Real.Sign
public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Swallowtail Stokes sets

DLMF 36.5(ii) describes the Stokes sets of the swallowtail phase. The coordinates
`(x, y, z)` are `(x 0, x 1, x 2)`. In the plane `z = 0`, two of the positive roots
of 36.5.4 describe the real–complex saddle connections. For `z ≠ 0`, the scaled
coordinates in 36.5.6 lead to level curves for both real–complex and complex–complex
connections.
-/

public noncomputable section

open Complex Set
open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-- The quintic `80ξ⁵ - 40ξ⁴ - 55ξ³ + 5ξ² + 20ξ - 1` whose two smallest positive roots `x_±`
determine the swallowtail Stokes set at `z = 0` (DLMF 36.5.4). -/
@[expose,
  dlmf 36.5.E4]
def swallowtailStokesQuintic (ξ : ℝ) : ℝ :=
  80 * ξ ^ 5 - 40 * ξ ^ 4 - 55 * ξ ^ 3 + 5 * ξ ^ 2 + 20 * ξ - 1

/-- Defining equation of `swallowtailStokesQuintic`. -/
theorem swallowtailStokesQuintic_def (ξ : ℝ) :
    swallowtailStokesQuintic ξ =
      80 * ξ ^ 5 - 40 * ξ ^ 4 - 55 * ξ ^ 3 + 5 * ξ ^ 2 + 20 * ξ - 1 :=
  rfl

/-- The coefficient `B = 10^{-1/3}(2ξ^{4/3} - ξ^{-2/3}/2)` of the swallowtail Stokes curves
`x = B|y|^{4/3}` at `z = 0`, evaluated at a root `ξ = x_±` of 36.5.4 (DLMF 36.5.3). -/
@[expose,
  dlmf 36.5.E3]
def swallowtailStokesB (ξ : ℝ) : ℝ :=
  (10 : ℝ) ^ (-(1 : ℝ) / 3) * (2 * ξ ^ ((4 : ℝ) / 3) - 1 / 2 * ξ ^ (-(2 : ℝ) / 3))

/-- Defining equation of `swallowtailStokesB`. -/
theorem swallowtailStokesB_def (ξ : ℝ) :
    swallowtailStokesB ξ =
      (10 : ℝ) ^ (-(1 : ℝ) / 3) * (2 * ξ ^ ((4 : ℝ) / 3) - 1 / 2 * ξ ^ (-(2 : ℝ) / 3)) :=
  rfl

/-- The auxiliary quantity `t = -u + (|Y|/(10u) - u² - (3/10) σ)^{1/2}` of the swallowtail Stokes
set for `z ≠ 0`, with `σ = sign z` (DLMF 36.5.9). -/
@[expose,
  dlmf 36.5.E9]
def swallowtailStokesT (u Y σ : ℝ) : ℝ :=
  -u + Real.sqrt (|Y| / (10 * u) - u ^ 2 - 3 / 10 * σ)

/-- Defining equation of `swallowtailStokesT`. -/
theorem swallowtailStokesT_def (u Y σ : ℝ) :
    swallowtailStokesT u Y σ =
      -u + Real.sqrt (|Y| / (10 * u) - u ^ 2 - 3 / 10 * σ) :=
  rfl

/-- The scaled coordinate `X = 9/20 + 20u⁴ - Y²/(20u²) + 6u² σ` of the swallowtail Stokes set,
with `σ = sign z` (DLMF 36.5.7). -/
@[expose,
  dlmf 36.5.E7]
def swallowtailStokesX (u Y σ : ℝ) : ℝ :=
  9 / 20 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ

/-- Defining equation of `swallowtailStokesX`. -/
theorem swallowtailStokesX_def (u Y σ : ℝ) :
    swallowtailStokesX u Y σ =
      9 / 20 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ :=
  rfl

/-- The left side of the swallowtail Stokes equation (DLMF 36.5.8), with `σ = sign z` and
`t = swallowtailStokesT u Y σ`:
`16u⁵ - Y²/(10u) + 4u³σ - (3/10)|Y|σ + 4t⁵ + 2t³σ + |Y|t²`. -/
@[expose,
  dlmf 36.5.E8]
def swallowtailStokesEq (u Y σ : ℝ) : ℝ :=
  let t := swallowtailStokesT u Y σ
  16 * u ^ 5 - Y ^ 2 / (10 * u) + 4 * u ^ 3 * σ - 3 / 10 * |Y| * σ + 4 * t ^ 5 +
    2 * t ^ 3 * σ + |Y| * t ^ 2

/-- Defining equation of `swallowtailStokesEq`. -/
theorem swallowtailStokesEq_def (u Y σ : ℝ) :
    swallowtailStokesEq u Y σ =
      let t := swallowtailStokesT u Y σ
      16 * u ^ 5 - Y ^ 2 / (10 * u) + 4 * u ^ 3 * σ - 3 / 10 * |Y| * σ + 4 * t ^ 5 +
        2 * t ^ 3 * σ + |Y| * t ^ 2 :=
  rfl

/-! ### Swallowtail (`K = 3`) -/

/-- The swallowtail phase as a polynomial of its saddle variable. -/
private lemma cuspoidPotential_three_polynomial (X Y Z : ℝ) (t : ℂ) :
    cuspoidPotential 3 t ![X, Y, Z] =
      t ^ 5 + (Z : ℂ) * t ^ 3 + (Y : ℂ) * t ^ 2 + (X : ℂ) * t := by
  simp [cuspoidPotential_def, Fin.sum_univ_three]
  ring

/-- The derivative of the swallowtail phase is the quartic saddle equation. -/
private lemma deriv_cuspoidPotential_three_polynomial (X Y Z : ℝ) (t : ℂ) :
    deriv (fun v => cuspoidPotential 3 v ![X, Y, Z]) t =
      5 * t ^ 4 + 3 * (Z : ℂ) * t ^ 2 + 2 * (Y : ℂ) * t + (X : ℂ) := by
  simp_rw [cuspoidPotential_three_polynomial]
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul_id]
  simp_rw [deriv_const_mul_field]
  norm_num [deriv_pow_field]
  ring

/-- For the stated parameter range, the linear coefficient in the equation for the squared
imaginary part of a level-curve point is positive on the positive half-line. -/
private lemma swallowtailStokes_level_coefficient_pos {s Y σ : ℝ} (hs : 0 < s) (hY : 0 ≤ Y)
    (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y) :
    0 < 10 * s ^ 3 + 3 * σ * s + Y := by
  rcases hσ with hσ | rfl
  · positivity
  · let a : ℝ := Real.sqrt (1 / 10)
    have _ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
    have hasq : a ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
    have ha2 : Real.sqrt (2 / 5) = 2 * a := by
      have hh : Real.sqrt (2 / 5) ^ 2 = (2 * a) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), mul_pow, hasq]
        norm_num
      have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
      rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)] at h
    have h := hYneg rfl
    rw [ha2] at h
    have hfact : 10 * s ^ 3 - 3 * s + 2 * a = 10 * (s - a) ^ 2 * (s + 2 * a) := by
      linear_combination (30 * s - 20 * a) * hasq
    have hnonneg : 0 ≤ 10 * s ^ 3 - 3 * s + 2 * a := by
      rw [hfact]
      positivity
    linarith

/-- The derivative of the minimum of the real part along a vertical line has the sign of
`u²-s²` on the positive half-line. -/
private lemma swallowtailStokes_vertical_minimum_deriv_factor_pos {u s Y σ : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hσ : 0 ≤ σ ∨ σ = -1)
    (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y) :
    0 < 20 * (u ^ 2 + s ^ 2) + 6 * σ + Y ^ 2 / (20 * (u ^ 2 * s ^ 2)) := by
  rcases hσ with hσ | rfl
  · positivity
  · let p : ℝ := u * s
    have _hp : 0 < p := mul_pos hu hs
    have hY := hYneg rfl
    have hYsq : 2 / 5 < Y ^ 2 := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact pow_lt_pow_left₀ hY (Real.sqrt_nonneg _) (by norm_num)
    have hass : 40 * p ^ 3 - 6 * p ^ 2 + 1 / 50 ≥ 0 := by
      calc
        _ = 40 * (p - 1 / 10) ^ 2 * (p + 1 / 20) := by ring
        _ ≥ 0 := by positivity
    have hpos : 6 - 40 * p < Y ^ 2 / (20 * p ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    rw [show u ^ 2 * s ^ 2 = p ^ 2 from by dsimp [p]; ring]
    have hmul : 40 * p ≤ 20 * (u ^ 2 + s ^ 2) := by dsimp [p]; nlinarith [sq_nonneg (u - s)]
    linarith

/-- Dilation of a real–complex saddle connection in the swallowtail. -/
private lemma mem_cuspoidStokesSet_three_scale {X Y Z ρ : ℝ} (hρ : ρ ≠ 0)
    (h : ![X, Y, Z] ∈ cuspoidStokesSet 3) :
    ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2 * Z] ∈ cuspoidStokesSet 3 := by
  obtain ⟨t, μ, hμ, htd, hμd, hneq, γ, hγ, hγ₀, hγ₁, hlevel⟩ := h
  have hc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ
  have hd (v : ℂ) :
      deriv (fun w => cuspoidPotential 3 w ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2 * Z])
          ((ρ : ℂ) * v) =
        (ρ : ℂ) ^ 4 * deriv (fun w => cuspoidPotential 3 w ![X, Y, Z]) v := by
    rw [deriv_cuspoidPotential_three_polynomial, deriv_cuspoidPotential_three_polynomial]
    push_cast
    ring
  have hphi (v : ℂ) :
      cuspoidPotential 3 ((ρ : ℂ) * v) ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2 * Z] =
        (ρ : ℂ) ^ 5 * cuspoidPotential 3 v ![X, Y, Z] := by
    rw [cuspoidPotential_three_polynomial, cuspoidPotential_three_polynomial]
    push_cast
    ring
  refine ⟨ρ * t, (ρ : ℂ) * μ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero hρ hμ
  · rw [ofReal_mul, hd, htd, mul_zero]
  · rw [hd, hμd, mul_zero]
  · intro hn
    rw [ofReal_mul] at hn
    exact hneq (mul_left_cancel₀ hc hn)
  · refine ⟨fun s => (ρ : ℂ) * γ s, continuousOn_const.mul hγ,
      by simp only [hγ₀, ofReal_mul], by simp only [hγ₁], fun s hs => ?_⟩
    dsimp only at hlevel ⊢
    simp only [ofReal_mul, hphi, ← ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, hlevel s hs]

/-- The swallowtail phase on the real axis, `P(s) = s⁵ + σs³ + Ys² + Xs`. -/
private def swallowtailRealPhase (X Y σ s : ℝ) : ℝ := s ^ 5 + σ * s ^ 3 + Y * s ^ 2 + X * s

/-- The linear coefficient `B(s) = 10s³ + 3σs + Y` of the level-curve equation. -/
private def swallowtailLevelCoefficient (Y σ s : ℝ) : ℝ := 10 * s ^ 3 + 3 * σ * s + Y

/-- The level coefficient is continuous. -/
private lemma continuous_swallowtailLevelCoefficient (Y σ : ℝ) :
    Continuous (swallowtailLevelCoefficient Y σ) := by
  unfold swallowtailLevelCoefficient
  fun_prop

/-- The minimum of the real part of the swallowtail phase along the vertical line through `s`,
`M(s) = -4s⁵ - 2σs³ + (X - 9σ²/20)s - 3σY/10 - Y²/(20s)`. -/
private def swallowtailVerticalMinimum (X Y σ s : ℝ) : ℝ :=
  -4 * s ^ 5 - (2 * σ) * s ^ 3 + (X - 9 / 20 * σ ^ 2) * s - 3 / 10 * σ * Y - (Y ^ 2 / 20) * s⁻¹

/-- The depth `W = u² + 3σ/10 + Y/(10u)` of the complex saddle pair `u ± i√W` is positive. -/
private lemma swallowtail_saddle_depth_pos {u Y σ : ℝ} (hu : 0 < u) (hY : 0 ≤ Y)
    (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y) :
    0 < u ^ 2 + 3 / 10 * σ + Y / (10 * u) := by
  have hh := swallowtailStokes_level_coefficient_pos hu hY hσ hYneg
  have hBu : 10 * u ^ 3 + 3 * σ * u + Y = 10 * u * (u ^ 2 + 3 / 10 * σ + Y / (10 * u)) := by
    field_simp
  rw [hBu] at hh
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10 * u by positivity) h]

/-- In normalized coordinates the saddle quartic factors as
`5((v - u)² + W)((v + u)² - R²)` with `R² = Y/(10u) - u² - 3σ/10`. -/
private lemma swallowtail_saddle_quartic_factor {u X Y σ R : ℝ} (hu : 0 < u)
    (hRsq : R ^ 2 = Y / (10 * u) - u ^ 2 - 3 / 10 * σ)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ) (v : ℂ) :
    5 * v ^ 4 + 3 * (σ : ℂ) * v ^ 2 + 2 * (Y : ℂ) * v + (X : ℂ) =
      5 * (((v - (u : ℂ)) ^ 2 + ((u ^ 2 + 3 / 10 * σ + Y / (10 * u) : ℝ) : ℂ)) *
        ((v + (u : ℂ)) ^ 2 - (R : ℂ) ^ 2)) := by
  have hRcast : (R : ℂ) ^ 2 = (Y : ℂ) / (10 * u) - (u : ℂ) ^ 2 - 3 / 10 * σ := by
    have h := congrArg Complex.ofReal hRsq
    push_cast at h
    exact h
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [hRcast, hX]
  push_cast
  field_simp [huc]
  ring

/-- The real swallowtail phase is differentiable. -/
private lemma differentiable_swallowtailRealPhase (X Y σ : ℝ) :
    Differentiable ℝ (swallowtailRealPhase X Y σ) := by
  unfold swallowtailRealPhase
  fun_prop

/-- The derivative of the real swallowtail phase is the saddle quartic. -/
private lemma deriv_swallowtailRealPhase (X Y σ s : ℝ) :
    deriv (swallowtailRealPhase X Y σ) s = 5 * s ^ 4 + 3 * σ * s ^ 2 + 2 * Y * s + X := by
  unfold swallowtailRealPhase
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul_id]
  simp_rw [deriv_const_mul_field]
  norm_num [deriv_pow_field]
  ring

/-- If `P' = 5((s - u)² + W)((s + u)² - R²)` with `W, R ≥ 0`, then the critical point
`t = -u + R` minimizes `P` on the interval between `t` and `u`. -/
private lemma le_of_deriv_eq_swallowtail_factor {P : ℝ → ℝ} {u W R : ℝ}
    (hPdiff : Differentiable ℝ P) (hu : 0 ≤ u) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hP : ∀ s, deriv P s = 5 * (((s - u) ^ 2 + W) * ((s + u) ^ 2 - R ^ 2))) {s : ℝ}
    (hs : s ∈ uIcc (-u + R) u) : P (-u + R) ≤ P s := by
  by_cases htu : -u + R ≤ u
  · rw [uIcc_of_le htu] at hs
    have hmono : MonotoneOn P (Icc (-u + R) u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hPdiff.continuous.continuousOn
        hPdiff.differentiableOn fun s hs => ?_
      have hst := (interior_subset hs).1
      have hsq := pow_le_pow_left₀ hR (by linarith : R ≤ s + u) 2
      rw [hP]
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hsq))
    exact hmono ⟨le_rfl, htu⟩ hs hs.1
  · have htu' : u ≤ -u + R := le_of_not_ge htu
    rw [uIcc_of_ge htu'] at hs
    have hanti : AntitoneOn P (Icc u (-u + R)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hPdiff.continuous.continuousOn
        hPdiff.differentiableOn fun s hs => ?_
      obtain ⟨hs₁, hs₂⟩ := interior_subset hs
      have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s + u) (by linarith : s + u ≤ R) 2
      rw [hP]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsq))
    exact hanti hs ⟨htu', le_rfl⟩ hs.2

/-- On the Stokes surface (DLMF 36.5.8) the vertical minimum at `u` equals the phase at the
real saddle `t`. -/
private lemma swallowtailVerticalMinimum_self {u X Y σ t : ℝ} (hu : 0 < u) (hY : 0 ≤ Y)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ)
    (ht : t = -u + Real.sqrt (Y / (10 * u) - u ^ 2 - 3 / 10 * σ))
    (hcrit : 5 * t ^ 4 + 3 * σ * t ^ 2 + 2 * Y * t + X = 0)
    (heq : swallowtailStokesEq u Y σ = 0) :
    swallowtailVerticalMinimum X Y σ u = swallowtailRealPhase X Y σ t := by
  have he : 16 * u ^ 5 - Y ^ 2 / (10 * u) + 4 * u ^ 3 * σ - 3 / 10 * Y * σ +
      4 * t ^ 5 + 2 * t ^ 3 * σ + Y * t ^ 2 = 0 := by
    rw [ht]
    simpa only [swallowtailStokesEq, swallowtailStokesT, abs_of_nonneg hY] using heq
  have htval : swallowtailRealPhase X Y σ t = -4 * t ^ 5 - 2 * σ * t ^ 3 - Y * t ^ 2 := by
    unfold swallowtailRealPhase
    linear_combination t * hcrit
  calc
    swallowtailVerticalMinimum X Y σ u =
        16 * u ^ 5 - Y ^ 2 / (10 * u) + 4 * u ^ 3 * σ - 3 / 10 * Y * σ := by
      unfold swallowtailVerticalMinimum
      rw [hX]
      field_simp
      ring
    _ = _ := by rw [htval]; linarith only [he]

/-- The vertical minimum is differentiable on the positive half-line. -/
private lemma differentiableAt_swallowtailVerticalMinimum (X Y σ : ℝ) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (swallowtailVerticalMinimum X Y σ) s := by
  unfold swallowtailVerticalMinimum
  fun_prop (disch := simpa using hs.ne')

/-- The derivative of the vertical minimum factors as
`(u² - s²)(20(u² + s²) + 6σ + Y²/(20u²s²))`. -/
private lemma deriv_swallowtailVerticalMinimum {u X Y σ s : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ) :
    deriv (swallowtailVerticalMinimum X Y σ) s = (u ^ 2 - s ^ 2) *
      (20 * (u ^ 2 + s ^ 2) + 6 * σ + Y ^ 2 / (20 * (u ^ 2 * s ^ 2))) := by
  unfold swallowtailVerticalMinimum
  rw [deriv_fun_sub (by fun_prop) (by fun_prop (disch := simpa using hs.ne')),
    deriv_sub_const, deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_mul_id]
  simp_rw [deriv_const_mul_field]
  have hi : deriv (Inv.inv : ℝ → ℝ) s = -(s ^ 2)⁻¹ := deriv_inv
  norm_num [deriv_pow_field, hi]
  rw [hX]
  field_simp [hs.ne', hu.ne']
  ring

/-- The vertical minimum attains its maximum over the positive half-line at `u`. -/
private lemma swallowtailVerticalMinimum_le {u X Y σ s : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ) :
    swallowtailVerticalMinimum X Y σ s ≤ swallowtailVerticalMinimum X Y σ u := by
  have hMdiff := fun r (hr : 0 < r) => differentiableAt_swallowtailVerticalMinimum X Y σ hr
  by_cases hsu : s ≤ u
  · have hmono : MonotoneOn (swallowtailVerticalMinimum X Y σ) (Ioc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
        (fun r hr => (hMdiff r hr.1).continuousAt.continuousWithinAt)
        (fun r hr => (hMdiff r (interior_subset hr).1).differentiableWithinAt)
        fun r hr => ?_
      have hr' := interior_subset hr
      rw [deriv_swallowtailVerticalMinimum hu hr'.1 hX]
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr'.1.le hr'.2 2))
        (swallowtailStokes_vertical_minimum_deriv_factor_pos hu hr'.1 hσ hYneg).le
    exact hmono ⟨hs, hsu⟩ ⟨hu, le_rfl⟩ hsu
  · have hus : u ≤ s := le_of_not_ge hsu
    have hanti : AntitoneOn (swallowtailVerticalMinimum X Y σ) (Ici u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun r hr => (hMdiff r (hu.trans_le hr)).continuousAt.continuousWithinAt)
        (fun r hr => (hMdiff r (hu.trans_le (interior_subset hr))).differentiableWithinAt)
        fun r hr => ?_
      have hr' := interior_subset hr
      have hr₀ := hu.trans_le hr'
      rw [deriv_swallowtailVerticalMinimum hu hr₀ hX]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hu.le hr' 2))
        (swallowtailStokes_vertical_minimum_deriv_factor_pos hu hr₀ hσ hYneg).le
    exact hanti self_mem_Ici hus hus

/-- The discriminant of the level-curve equation is `B² - 20s(P - c) = 20s(c - M)`. -/
private lemma swallowtail_level_discriminant_eq (X Y σ c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    swallowtailLevelCoefficient Y σ s ^ 2 - 20 * s * (swallowtailRealPhase X Y σ s - c) =
      20 * s * (c - swallowtailVerticalMinimum X Y σ s) := by
  unfold swallowtailLevelCoefficient swallowtailRealPhase swallowtailVerticalMinimum
  field_simp [hs]
  ring

/-- Where the level gap `P(s) - c` is nonnegative and `c` is the vertical minimum at `u`, the
discriminant of the level-curve equation is nonnegative. -/
private lemma swallowtail_level_discriminant_nonneg {u X Y σ c s : ℝ} (hu : 0 < u)
    (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ)
    (hMu : swallowtailVerticalMinimum X Y σ u = c) (hC : 0 ≤ swallowtailRealPhase X Y σ s - c) :
    0 ≤ swallowtailLevelCoefficient Y σ s ^ 2 - 20 * s * (swallowtailRealPhase X Y σ s - c) := by
  rcases le_or_gt s 0 with h | h
  · have hh := mul_nonpos_of_nonpos_of_nonneg (show 20 * s ≤ 0 by linarith) hC
    linarith [sq_nonneg (swallowtailLevelCoefficient Y σ s)]
  · rw [swallowtail_level_discriminant_eq X Y σ c h.ne']
    have hle : 0 ≤ c - swallowtailVerticalMinimum X Y σ s :=
      sub_nonneg.mpr (hMu ▸ swallowtailVerticalMinimum_le hu h hσ hYneg hX)
    positivity

/-- The level coefficient is nonnegative at the real saddle `t = -u + R`. -/
private lemma swallowtailLevelCoefficient_realSaddle_nonneg {u Y σ R : ℝ} (hu : 0 < u)
    (hY : 0 ≤ Y) (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y) (hR : 0 ≤ R)
    (hRsq : R ^ 2 = Y / (10 * u) - u ^ 2 - 3 / 10 * σ) :
    0 ≤ swallowtailLevelCoefficient Y σ (-u + R) := by
  by_cases ht : 0 < -u + R
  · exact (swallowtailStokes_level_coefficient_pos ht hY hσ hYneg).le
  · have hYeq : Y = 10 * u * (R ^ 2 + u ^ 2 + 3 / 10 * σ) := by
      rw [hRsq]
      field_simp
      ring
    have hRsqle : R ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hR (by linarith) _
    have hYaux : 0 ≤ R ^ 2 + u ^ 2 + 3 / 10 * σ := by
      by_contra! hb
      rw [hYeq] at hY
      linarith [mul_neg_of_pos_of_neg (show 0 < 10 * u by positivity) hb]
    calc
      _ = 10 * R * ((-u + R) ^ 2 + 2 * u ^ 2 + 3 / 10 * σ) := by
        unfold swallowtailLevelCoefficient
        rw [hYeq]
        ring
      _ ≥ 0 := mul_nonneg (by positivity) (by nlinarith [sq_nonneg (-u + R)])

/-- The smaller root `v = (B(s) - √(B(s)² - 20sC(s)))/(10s)` of `5sv² - B(s)v + C(s) = 0`,
continued by `C(0)/B(0)` at `s = 0`. -/
private def swallowtailLevelRoot (B C : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then C 0 / B 0 else (B s - Real.sqrt (B s ^ 2 - 20 * s * C s)) / (10 * s)

/-- The level root is nonnegative where `C ≥ 0`, the discriminant is nonnegative and `B > 0`
on the positive half-line. -/
private lemma swallowtailLevelRoot_nonneg {B C : ℝ → ℝ} {s : ℝ} (hB₀ : 0 ≤ B 0)
    (hBpos : 0 < s → 0 < B s) (hC : 0 ≤ C s) (hD : 0 ≤ B s ^ 2 - 20 * s * C s) :
    0 ≤ swallowtailLevelRoot B C s := by
  have hsq := Real.sq_sqrt hD
  rcases lt_trichotomy s 0 with h | rfl | h
  · have hsqrt : B s ≤ Real.sqrt (B s ^ 2 - 20 * s * C s) := by
      by_contra! hh
      have hbad := pow_lt_pow_left₀ hh (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rw [hsq] at hbad
      linarith [mul_nonpos_of_nonpos_of_nonneg (show 20 * s ≤ 0 by linarith) hC]
    rw [swallowtailLevelRoot, ite_eq_right h.ne, div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsqrt) (inv_nonpos.mpr (by linarith))
  · rw [swallowtailLevelRoot, ite_eq_left rfl]
    exact div_nonneg hC hB₀
  · have hsqrt : Real.sqrt (B s ^ 2 - 20 * s * C s) ≤ B s := by
      by_contra! hh
      have hbad := pow_lt_pow_left₀ hh (hBpos h).le (by norm_num : 2 ≠ 0)
      rw [hsq] at hbad
      linarith [mul_nonneg (show 0 ≤ 20 * s by positivity) hC]
    rw [swallowtailLevelRoot, ite_eq_right h.ne']
    exact div_nonneg (sub_nonneg.mpr hsqrt) (by positivity)

/-- The level root solves `5sv² - B(s)v + C(s) = 0` where the discriminant is nonnegative. -/
private lemma swallowtailLevelRoot_eq {B C : ℝ → ℝ} {s : ℝ} (hB₀ : B 0 ≠ 0)
    (hD : 0 ≤ B s ^ 2 - 20 * s * C s) :
    5 * s * swallowtailLevelRoot B C s ^ 2 - B s * swallowtailLevelRoot B C s + C s = 0 := by
  by_cases hs₀ : s = 0
  · subst s
    rw [swallowtailLevelRoot, ite_eq_left rfl]
    field_simp
    ring
  · have hA : 10 * s * swallowtailLevelRoot B C s - B s =
        -Real.sqrt (B s ^ 2 - 20 * s * C s) := by
      rw [swallowtailLevelRoot, ite_eq_right hs₀]
      field_simp [hs₀]
      ring
    have hh : 20 * s * (5 * s * swallowtailLevelRoot B C s ^ 2 -
        B s * swallowtailLevelRoot B C s + C s) = 0 := by
      calc
        _ = (10 * s * swallowtailLevelRoot B C s - B s) ^ 2 - (B s ^ 2 - 20 * s * C s) := by
          ring
        _ = _ := by rw [hA, neg_sq, Real.sq_sqrt hD, sub_self]
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hs₀)

/-- The level root vanishes where `C = 0` and `B ≥ 0`. -/
private lemma swallowtailLevelRoot_eq_zero {B C : ℝ → ℝ} {s : ℝ} (hC : C s = 0)
    (hB : 0 ≤ B s) : swallowtailLevelRoot B C s = 0 := by
  by_cases hs : s = 0
  · subst s
    simp [swallowtailLevelRoot, hC]
  · rw [swallowtailLevelRoot, ite_eq_right hs, hC, mul_zero, sub_zero, Real.sqrt_sq hB, sub_self,
      zero_div]

/-- Where the discriminant vanishes, the level root is the double root `B(s)/(10s)`. -/
private lemma swallowtailLevelRoot_of_discriminant_eq_zero {B C : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hD : B s ^ 2 - 20 * s * C s = 0) : swallowtailLevelRoot B C s = B s / (10 * s) := by
  rw [swallowtailLevelRoot, ite_eq_right hs, hD, Real.sqrt_zero, sub_zero]

/-- For continuous `B`, `C` with `B(0) > 0` the level root is continuous; near `s = 0` it equals
`2C(s)/(B(s) + √(B(s)² - 20sC(s)))`. -/
private lemma continuous_swallowtailLevelRoot {B C : ℝ → ℝ} (hB : Continuous B)
    (hC : Continuous C) (hB₀ : 0 < B 0) : Continuous (swallowtailLevelRoot B C) := by
  have hDcont : Continuous fun s => B s ^ 2 - 20 * s * C s := by fun_prop
  have hScont : Continuous fun s => Real.sqrt (B s ^ 2 - 20 * s * C s) :=
    Real.continuous_sqrt.comp hDcont
  have hDzero : B 0 ^ 2 - 20 * 0 * C 0 = B 0 ^ 2 := by ring
  have hden₀ : B 0 + Real.sqrt (B 0 ^ 2 - 20 * 0 * C 0) ≠ 0 := by
    rw [hDzero, Real.sqrt_sq hB₀.le]
    positivity
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst s
    have hV' : ContinuousAt
        (fun s : ℝ => 2 * C s / (B s + Real.sqrt (B s ^ 2 - 20 * s * C s))) 0 :=
      (continuousAt_const.mul hC.continuousAt).div ((hB.add hScont).continuousAt) hden₀
    refine hV'.congr ?_
    have hd : ∀ᶠ s : ℝ in 𝓝 0, 0 < B s ^ 2 - 20 * s * C s :=
      hDcont.continuousAt.eventually (Ioi_mem_nhds (by dsimp only; rw [hDzero]; positivity))
    have hb : ∀ᶠ s : ℝ in 𝓝 0, B s + Real.sqrt (B s ^ 2 - 20 * s * C s) ≠ 0 :=
      (hB.add hScont).continuousAt.eventually_ne hden₀
    filter_upwards [hd, hb] with s hd hb
    by_cases hs₀ : s = 0
    · subst s
      rw [swallowtailLevelRoot, ite_eq_left rfl, hDzero, Real.sqrt_sq hB₀.le]
      field_simp
      ring
    · rw [swallowtailLevelRoot, ite_eq_right hs₀]
      have hsq := Real.sq_sqrt hd.le
      generalize Real.sqrt (B s ^ 2 - 20 * s * C s) = r at hsq hb ⊢
      field_simp
      linear_combination hsq
  · have hd : ContinuousAt
        (fun s : ℝ => (B s - Real.sqrt (B s ^ 2 - 20 * s * C s)) / (10 * s)) s :=
      (hB.sub hScont).continuousAt.div (by fun_prop) (mul_ne_zero (by norm_num) hs)
    refine hd.congr ?_
    filter_upwards [continuous_id.continuousAt.eventually_ne hs] with t ht
    rw [swallowtailLevelRoot, ite_eq_right (show t ≠ 0 from ht)]

/-- At a point `s + i√v` with `5sv² - B(s)v + (P(s) - c) = 0`, the real part of the swallowtail
phase equals `c`. -/
private lemma re_cuspoidPotential_three_of_level {X Y σ s v c : ℝ} (hv : 0 ≤ v)
    (he : 5 * s * v ^ 2 - swallowtailLevelCoefficient Y σ s * v +
      (swallowtailRealPhase X Y σ s - c) = 0) :
    (cuspoidPotential 3 ((s : ℂ) + I * (Real.sqrt v : ℂ)) ![X, Y, σ]).re = c := by
  have hsq := Real.sq_sqrt hv
  rw [cuspoidPotential_three_polynomial]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, pow_succ, pow_zero,
    zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  unfold swallowtailLevelCoefficient swallowtailRealPhase at he
  linear_combination he +
    (5 * s * ((Real.sqrt v) ^ 2 + v) - (10 * s ^ 3 + 3 * σ * s + Y)) * hsq

/-- The affine parametrization `t + (u - t)s`, `s ∈ [0, 1]`, stays in the interval between `t`
and `u`. -/
private lemma add_sub_mul_mem_uIcc {t u s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    t + (u - t) * s ∈ uIcc t u := by
  rcases le_or_gt t u with h | h
  · rw [uIcc_of_le h]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h) hs.1],
      by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr h)]⟩
  · rw [uIcc_of_ge h.le]
    exact ⟨by nlinarith [mul_le_mul_of_nonpos_left hs.2 (sub_nonpos.mpr h.le)],
      by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hs.1]⟩

/-- The real–complex saddle connection in normalized swallowtail coordinates. -/
private lemma mem_cuspoidStokesSet_three_normalized {u X Y σ : ℝ} (hu : 0 < u) (hY₀ : 0 < Y)
    (hσ : 0 ≤ σ ∨ σ = -1) (hYneg : σ = -1 → Real.sqrt (2 / 5) < Y)
    (hrad : 0 ≤ Y / (10 * u) - u ^ 2 - 3 / 10 * σ)
    (hX : X = 9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ)
    (heq : swallowtailStokesEq u Y σ = 0) :
    ![X, Y, σ] ∈ cuspoidStokesSet 3 := by
  have hY := hY₀.le
  set R := Real.sqrt (Y / (10 * u) - u ^ 2 - 3 / 10 * σ) with hR_def
  set W := u ^ 2 + 3 / 10 * σ + Y / (10 * u) with hW_def
  set t := -u + R with ht_def
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = Y / (10 * u) - u ^ 2 - 3 / 10 * σ := Real.sq_sqrt hrad
  have hW : 0 < W := swallowtail_saddle_depth_pos hu hY hσ hYneg
  have hpoly := swallowtail_saddle_quartic_factor hu hRsq hX
  have hPderiv (s : ℝ) : deriv (swallowtailRealPhase X Y σ) s =
      5 * (((s - u) ^ 2 + W) * ((s + u) ^ 2 - R ^ 2)) := by
    rw [deriv_swallowtailRealPhase]
    exact_mod_cast hpoly (s : ℂ)
  have htcrit : 5 * t ^ 4 + 3 * σ * t ^ 2 + 2 * Y * t + X = 0 := by
    rw [← deriv_swallowtailRealPhase, hPderiv, ht_def]
    ring
  let B := swallowtailLevelCoefficient Y σ
  let C := fun s => swallowtailRealPhase X Y σ s - swallowtailRealPhase X Y σ t
  let V := swallowtailLevelRoot B C
  have hB₀ : B 0 = Y := by simp [B, swallowtailLevelCoefficient]
  have hC (s : ℝ) (hs : s ∈ uIcc t u) : 0 ≤ C s := sub_nonneg.mpr
    (le_of_deriv_eq_swallowtail_factor (differentiable_swallowtailRealPhase X Y σ) hu.le hW.le hR
      hPderiv hs)
  have hMu := swallowtailVerticalMinimum_self hu hY hX ht_def htcrit heq
  have hD (s : ℝ) (hs : s ∈ uIcc t u) : 0 ≤ B s ^ 2 - 20 * s * C s :=
    swallowtail_level_discriminant_nonneg hu hσ hYneg hX hMu (hC s hs)
  have hV (s : ℝ) (hs : s ∈ uIcc t u) : 0 ≤ V s :=
    swallowtailLevelRoot_nonneg (hB₀ ▸ hY)
      (fun h => swallowtailStokes_level_coefficient_pos h hY hσ hYneg) (hC s hs) (hD s hs)
  have hVt : V t = 0 := swallowtailLevelRoot_eq_zero (sub_self _)
    (swallowtailLevelCoefficient_realSaddle_nonneg hu hY hσ hYneg hR hRsq)
  have hVu : V u = W := by
    have hDu : B u ^ 2 - 20 * u * C u = 0 := by
      rw [swallowtail_level_discriminant_eq X Y σ _ hu.ne', hMu, sub_self, mul_zero]
    simp only [V, swallowtailLevelRoot_of_discriminant_eq_zero hu.ne' hDu, B,
      swallowtailLevelCoefficient, hW_def]
    field_simp
  have hVcont : Continuous V := continuous_swallowtailLevelRoot
    (continuous_swallowtailLevelCoefficient Y σ)
    ((differentiable_swallowtailRealPhase X Y σ).continuous.sub continuous_const) (hB₀ ▸ hY₀)
  let γ (s : ℝ) : ℂ := (s : ℂ) + I * (Real.sqrt (V s) : ℂ)
  have hγcont : Continuous γ :=
    continuous_ofReal.add (continuous_const.mul
      (continuous_ofReal.comp (Real.continuous_sqrt.comp hVcont)))
  have hphase (s : ℝ) (hs : s ∈ uIcc t u) :
      (cuspoidPotential 3 (γ s) ![X, Y, σ]).re = swallowtailRealPhase X Y σ t :=
    re_cuspoidPotential_three_of_level (hV s hs)
      (swallowtailLevelRoot_eq (hB₀ ▸ hY₀.ne') (hD s hs))
  have hcrit_t : deriv (fun v => cuspoidPotential 3 v ![X, Y, σ]) (t : ℂ) = 0 := by
    rw [deriv_cuspoidPotential_three_polynomial]
    exact_mod_cast htcrit
  have hcrit_u : deriv (fun v => cuspoidPotential 3 v ![X, Y, σ]) (γ u) = 0 := by
    rw [deriv_cuspoidPotential_three_polynomial, hpoly]
    have hsq : ((Real.sqrt (V u) : ℝ) : ℂ) ^ 2 = (W : ℂ) := by
      exact_mod_cast (Real.sq_sqrt (hV u right_mem_uIcc)).trans hVu
    have hh : (γ u - (u : ℂ)) ^ 2 + (W : ℂ) = 0 := by
      simp only [γ, add_sub_cancel_left, mul_pow, I_sq, hsq, neg_one_mul, neg_add_cancel]
    rw [hh, zero_mul, mul_zero]
  have him : (γ u).im ≠ 0 := by
    simp only [γ, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, zero_mul, one_mul, zero_add]
    exact (Real.sqrt_pos.2 (by rw [hVu]; exact hW)).ne'
  have hγt : γ t = t := by simp [γ, hVt]
  refine ⟨t, γ u, him, hcrit_t, hcrit_u, fun hn => him (by rw [← hn, ofReal_im]), ?_⟩
  refine ⟨fun s => γ (t + (u - t) * s), (hγcont.comp (by fun_prop)).continuousOn,
    by simp [hγt], by simp, fun s hs => ?_⟩
  rw [hphase _ (add_sub_mul_mem_uIcc hs), ← hγt, hphase _ left_mem_uIcc]

section

open Polynomial

/-- The quintic in the rescaled saddle variable arising from phase matching. -/
private def swallowtailSaddleQuintic (s : ℝ) : ℝ :=
  s ^ 5 - 5 * s ^ 3 - 15 * s ^ 2 - 20 * s - 6

/-- The change of variable `1/(1+(s+1)²)` from saddle roots to Stokes roots. -/
private def swallowtailRootCoordinate (s : ℝ) : ℝ := (1 + (s + 1) ^ 2)⁻¹

/-- The transformed root coordinate is positive for every real saddle parameter. -/
private lemma swallowtailRootCoordinate_pos (s : ℝ) : 0 < swallowtailRootCoordinate s := by
  unfold swallowtailRootCoordinate
  positivity

/-- The root coordinate sends a saddle quintic root to a Stokes quintic root. -/
private lemma swallowtailStokesQuintic_root_of_saddle {s : ℝ}
    (hs : swallowtailSaddleQuintic s = 0) :
    swallowtailStokesQuintic (swallowtailRootCoordinate s) = 0 := by
  unfold swallowtailRootCoordinate swallowtailStokesQuintic
  field_simp [show 1 + (s + 1) ^ 2 ≠ 0 by positivity]
  unfold swallowtailSaddleQuintic at hs
  linear_combination -(s ^ 5 + 10 * s ^ 4 + 35 * s ^ 3 + 65 * s ^ 2 + 60 * s + 18) * hs

/-- The real polynomial representing the swallowtail Stokes quintic. -/
private def swallowtailStokesPolynomial : ℝ[X] :=
  C 80 * X ^ 5 - C 40 * X ^ 4 - C 55 * X ^ 3 + C 5 * X ^ 2 + C 20 * X - 1

/-- Evaluating the polynomial gives the scalar Stokes quintic. -/
private lemma swallowtailStokesPolynomial_eval (x : ℝ) :
    swallowtailStokesPolynomial.eval x = swallowtailStokesQuintic x := by
  simp [swallowtailStokesPolynomial, swallowtailStokesQuintic]

/-- The coefficients of the Stokes quintic vanish outside degrees zero through five. -/
private lemma swallowtailStokesPolynomial_coeff (n : ℕ) :
    swallowtailStokesPolynomial.coeff n =
      (if n = 5 then 80 else 0) - (if n = 4 then 40 else 0) -
      (if n = 3 then 55 else 0) + (if n = 2 then 5 else 0) + (if n = 1 then 20 else 0) -
      (if n = 0 then 1 else 0) := by
  simp [swallowtailStokesPolynomial, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_one, mul_ite, eq_comm]

/-- The Stokes quintic is a nonzero polynomial. -/
private lemma swallowtailStokesPolynomial_ne_zero : swallowtailStokesPolynomial ≠ 0 := by
  intro h
  have h5 := swallowtailStokesPolynomial_coeff 5
  norm_num [h] at h5

/-- The Stokes polynomial has degree five. -/
private lemma swallowtailStokesPolynomial_degree : swallowtailStokesPolynomial.degree = 5 := by
  apply le_antisymm
  · apply (degree_le_iff_coeff_zero _ _).mpr
    intro n hn
    have hn' : 5 < n := by exact_mod_cast hn
    rw [swallowtailStokesPolynomial_coeff]
    norm_num [show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega,
      show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]
  · apply le_degree_of_ne_zero
    norm_num [swallowtailStokesPolynomial_coeff]

/-- The nonzero coefficients of the Stokes quintic have three sign changes. -/
private lemma swallowtailStokesPolynomial_signVariations :
    swallowtailStokesPolynomial.signVariations = 3 := by
  have hdeg := swallowtailStokesPolynomial_degree
  rw [degree_eq_natDegree swallowtailStokesPolynomial_ne_zero] at hdeg
  have hnat : swallowtailStokesPolynomial.natDegree = 5 := by exact_mod_cast hdeg
  rw [Polynomial.signVariations, coeffList_of_ne_zero swallowtailStokesPolynomial_ne_zero, hnat]
  -- Unfold the coefficient list so that the sign variations can be evaluated.
  change List.signVariations
    (List.map swallowtailStokesPolynomial.coeff [5, 4, 3, 2, 1, 0]) = 3
  norm_num [swallowtailStokesPolynomial_coeff, List.signVariations]
  decide

/-- Descartes's rule bounds the number of positive roots by three. -/
private lemma swallowtailStokesQuintic_positiveRoots :
    {x : ℝ | 0 < x ∧ swallowtailStokesQuintic x = 0}.Finite ∧
      {x : ℝ | 0 < x ∧ swallowtailStokesQuintic x = 0}.ncard ≤ 3 := by
  classical
  let rs := swallowtailStokesPolynomial.roots.filter (0 < ·)
  have heq : {x : ℝ | 0 < x ∧ swallowtailStokesQuintic x = 0} = (rs.toFinset : Set ℝ) := by
    ext x
    simp [rs, Polynomial.mem_roots swallowtailStokesPolynomial_ne_zero, Polynomial.IsRoot,
      swallowtailStokesPolynomial_eval, and_comm]
  rw [heq]
  refine ⟨rs.toFinset.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  refine rs.toFinset_card_le.trans ?_
  rw [← Multiset.countP_eq_card_filter, ← swallowtailStokesPolynomial_signVariations]
  exact swallowtailStokesPolynomial.roots_countP_pos_le_signVariations

/-- Three disjoint intervals isolate candidates for real roots of the saddle quintic. -/
private lemma swallowtailSaddleQuintic_roots :
    ∃ a b c : ℝ, a ∈ Ioo 3 4 ∧ b ∈ Ioo (-1 / 2) 0 ∧ c ∈ Ioo (-3 / 2) (-7 / 5) ∧
      swallowtailSaddleQuintic a = 0 ∧ swallowtailSaddleQuintic b = 0 ∧
        swallowtailSaddleQuintic c = 0 := by
  have hcont : Continuous swallowtailSaddleQuintic := by
    unfold swallowtailSaddleQuintic
    fun_prop
  have ha : (0 : ℝ) ∈ Icc (swallowtailSaddleQuintic 3) (swallowtailSaddleQuintic 4) := by
    norm_num [swallowtailSaddleQuintic]
  have hb : (0 : ℝ) ∈ Icc (swallowtailSaddleQuintic 0) (swallowtailSaddleQuintic (-1 / 2)) := by
    norm_num [swallowtailSaddleQuintic]
  have hc : (0 : ℝ) ∈ Icc (swallowtailSaddleQuintic (-3 / 2))
      (swallowtailSaddleQuintic (-7 / 5)) := by
    norm_num [swallowtailSaddleQuintic]
  obtain ⟨a, ha', har⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont.continuousOn ha
  obtain ⟨b, hb', hbr⟩ := intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    hcont.continuousOn hb
  obtain ⟨c, hc', hcr⟩ := intermediate_value_Icc (by norm_num : (-3 / 2 : ℝ) ≤ -7 / 5)
    hcont.continuousOn hc
  refine ⟨a, b, c, ⟨lt_of_le_of_ne ha'.1 ?_, lt_of_le_of_ne ha'.2 ?_⟩,
    ⟨lt_of_le_of_ne hb'.1 ?_, lt_of_le_of_ne hb'.2 ?_⟩,
    ⟨lt_of_le_of_ne hc'.1 ?_, lt_of_le_of_ne hc'.2 ?_⟩, har, hbr, hcr⟩ <;>
    intro h <;> subst_vars <;> norm_num [swallowtailSaddleQuintic] at *

/-- The two smallest positive roots arise from real saddle abscissae at least `-u`. -/
private lemma swallowtailStokesQuintic_small_root_iff {ξ : ℝ} :
    (0 < ξ ∧ swallowtailStokesQuintic ξ = 0 ∧
      {η : ℝ | 0 < η ∧ η < ξ ∧ swallowtailStokesQuintic η = 0}.ncard ≤ 1) ↔
    ∃ s : ℝ, -1 ≤ s ∧ swallowtailSaddleQuintic s = 0 ∧ ξ = swallowtailRootCoordinate s := by
  obtain ⟨a, b, c, ha, hb, hc, hpa, hpb, hpc⟩ := swallowtailSaddleQuintic_roots
  let A := swallowtailRootCoordinate a
  let B := swallowtailRootCoordinate b
  let C := swallowtailRootCoordinate c
  have hApos : 0 < A := swallowtailRootCoordinate_pos _
  have hBpos : 0 < B := swallowtailRootCoordinate_pos _
  have hCpos : 0 < C := swallowtailRootCoordinate_pos _
  have hAroot : swallowtailStokesQuintic A = 0 := swallowtailStokesQuintic_root_of_saddle hpa
  have hBroot : swallowtailStokesQuintic B = 0 := swallowtailStokesQuintic_root_of_saddle hpb
  have hCroot : swallowtailStokesQuintic C = 0 := swallowtailStokesQuintic_root_of_saddle hpc
  have hA : A < 1 / 2 := by
    dsimp [A, swallowtailRootCoordinate]
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [ha.1, sq_nonneg (a - 3)]
  have hB₀ : 1 / 2 < B := by
    dsimp [B, swallowtailRootCoordinate]
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
    have hp := pow_lt_pow_left₀ (by linarith [hb.2] : b + 1 < 1)
      (by linarith [hb.1] : 0 ≤ b + 1) (by norm_num : 2 ≠ 0)
    nlinarith
  have hB₁ : B < 4 / 5 := by
    dsimp [B, swallowtailRootCoordinate]
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    have hp := pow_lt_pow_left₀ (by linarith [hb.1] : 1 / 2 < b + 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : 2 ≠ 0)
    nlinarith
  have hC : 4 / 5 < C := by
    dsimp [C, swallowtailRootCoordinate]
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
    have hp := pow_lt_pow_left₀ (by linarith [hc.1] : -(c + 1) < 1 / 2)
      (by linarith [hc.2] : 0 ≤ -(c + 1)) (by norm_num : 2 ≠ 0)
    rw [neg_sq] at hp
    nlinarith
  have hAB : A < B := hA.trans hB₀
  have hBC : B < C := hB₁.trans hC
  let roots := {η : ℝ | 0 < η ∧ swallowtailStokesQuintic η = 0}
  have hfinite : roots.Finite := swallowtailStokesQuintic_positiveRoots.1
  have hcard : ({A, B, C} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hAB.ne, (hAB.trans hBC).ne]), Set.ncard_pair hBC.ne]
  have hall : ({A, B, C} : Set ℝ) = roots := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfinite
    · intro η hη
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
      rcases hη with rfl | rfl | rfl
      · exact ⟨hApos, hAroot⟩
      · exact ⟨hBpos, hBroot⟩
      · exact ⟨hCpos, hCroot⟩
    · rw [hcard]
      exact swallowtailStokesQuintic_positiveRoots.2
  let below (ξ : ℝ) := {η : ℝ | 0 < η ∧ η < ξ ∧ swallowtailStokesQuintic η = 0}
  have hbelow_finite (ξ : ℝ) : (below ξ).Finite :=
    hfinite.subset fun _ h => ⟨h.1, h.2.2⟩
  have hbelowAB {ξ : ℝ} (hξ : ξ ≤ B) : (below ξ).ncard ≤ 1 := by
    rw [← Set.ncard_singleton A]
    refine Set.ncard_le_ncard (fun η hη => ?_) (Set.finite_singleton _)
    have hηr : η ∈ roots := ⟨hη.1, hη.2.2⟩
    rw [← hall] at hηr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hηr
    rcases hηr with rfl | rfl | rfl
    · exact Set.mem_singleton A
    · exact False.elim (not_lt_of_ge hξ hη.2.1)
    · exact False.elim (not_lt_of_ge (hξ.trans hBC.le) hη.2.1)
  have hbelowC : 2 ≤ (below C).ncard := by
    rw [← Set.ncard_pair hAB.ne]
    refine Set.ncard_le_ncard (fun η hη => ?_) (hbelow_finite _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
    rcases hη with rfl | rfl
    · exact ⟨hApos, hAB.trans hBC, hAroot⟩
    · exact ⟨hBpos, hBC, hBroot⟩
  constructor
  · rintro ⟨hpos, hroot, hbelow⟩
    have hξ : ξ ∈ roots := ⟨hpos, hroot⟩
    rw [← hall] at hξ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
    rcases hξ with rfl | rfl | rfl
    · exact ⟨a, by linarith [ha.1], hpa, rfl⟩
    · exact ⟨b, by linarith [hb.1], hpb, rfl⟩
    · change (below C).ncard ≤ 1 at hbelow
      exact False.elim (by omega : False)
  · rintro ⟨s, hs, hps, rfl⟩
    have hrpos := swallowtailRootCoordinate_pos s
    have hrroot := swallowtailStokesQuintic_root_of_saddle hps
    refine ⟨hrpos, hrroot, ?_⟩
    apply hbelowAB
    have hξ : swallowtailRootCoordinate s ∈ roots := ⟨hrpos, hrroot⟩
    rw [← hall] at hξ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ
    rcases hξ with h | h | h
    · rw [h]; exact hAB.le
    · rw [h]
    · exfalso
      have hs' : 4 / 5 < swallowtailRootCoordinate s := h ▸ hC
      unfold swallowtailRootCoordinate at hs'
      rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at hs'
      have hsq : (s + 1) ^ 2 < (1 / 2) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ s + 1 := by linarith
      have hle : s + 1 ≤ 1 / 2 := by
        by_contra! hbad
        have hbadsq := pow_lt_pow_left₀ hbad (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : 2 ≠ 0)
        linarith only [hsq, hbadsq]
      have hfour := pow_le_pow_left₀ hnonneg hle 4
      have hshift : swallowtailSaddleQuintic s =
          3 - 10 * (s + 1) ^ 2 + 5 * (s + 1) ^ 3 - 5 * (s + 1) ^ 4 + (s + 1) ^ 5 := by
        unfold swallowtailSaddleQuintic
        ring
      nlinarith [show 0 ≤ (s + 1) ^ 3 by positivity, show 0 ≤ (s + 1) ^ 5 by positivity]

end

/-- At zero third coordinate the swallowtail phase has only quintic, quadratic and linear terms.
-/
private lemma swallowtail_zero_phase {x y : ℝ} (w : ℂ) :
    cuspoidPotential 3 w ![x, y, 0] = w ^ 5 + (y : ℂ) * w ^ 2 + (x : ℂ) * w := by
  simpa using cuspoidPotential_three_polynomial x y 0 w

/-- The real part of the reduced phase is even in the imaginary coordinate. -/
private lemma swallowtail_zero_phase_re {x y : ℝ} (w : ℂ) :
    (cuspoidPotential 3 w ![x, y, 0]).re =
      w.re ^ 5 + y * w.re ^ 2 + x * w.re -
        (10 * w.re ^ 3 + y) * w.im ^ 2 + 5 * w.re * w.im ^ 4 := by
  rw [swallowtail_zero_phase]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero]
  ring

/-- The reduced phase derivative has only quartic, linear and constant terms. -/
private lemma swallowtail_zero_phase_deriv {x y : ℝ} (w : ℂ) :
    deriv (fun v => cuspoidPotential 3 v ![x, y, 0]) w =
      5 * w ^ 4 + 2 * (y : ℂ) * w + (x : ℂ) := by
  simpa using deriv_cuspoidPotential_three_polynomial x y 0 w

/-- For positive second coordinate a saddle connection constrains the coordinates and the common
phase. -/
private lemma swallowtail_zero_connection {x y : ℝ} (hy : 0 < y)
    (h : ![x, y, 0] ∈ cuspoidStokesSet 3) :
    ∃ u t : ℝ, 0 < u ∧ -u ≤ t ∧
      x = 20 * u ^ 4 - y ^ 2 / (20 * u ^ 2) ∧
      (t + u) ^ 2 = y / (10 * u) - u ^ 2 ∧
      16 * u ^ 5 - y ^ 2 / (10 * u) + 4 * t ^ 5 + y * t ^ 2 = 0 := by
  obtain ⟨t, μ, hμ, htd, hμd, _, γ, hγ, hγ₀, hγ₁, hlevel⟩ := h
  let u := μ.re
  let v := μ.im
  have hv : v ≠ 0 := hμ
  rw [swallowtail_zero_phase_deriv] at htd hμd
  have hyuv : y = 10 * u * (v ^ 2 - u ^ 2) := by
    have hh := congrArg Complex.im hμd
    simp only [pow_succ, pow_zero, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, one_mul, sub_zero, add_zero] at hh
    apply (mul_left_injective₀ hv)
    dsimp [u, v]
    linear_combination hh / 2
  have hxuv : x = 15 * u ^ 4 + 10 * u ^ 2 * v ^ 2 - 5 * v ^ 4 := by
    have hh := congrArg Complex.re hμd
    simp only [pow_succ, pow_zero, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, one_mul, sub_zero, add_zero] at hh
    dsimp [u, v] at hyuv ⊢
    linear_combination hh - 2 * μ.re * hyuv
  let P (s : ℝ) := s ^ 5 + y * s ^ 2 + x * s
  have hpoly (s : ℝ) :
      5 * s ^ 4 + 2 * y * s + x =
        5 * ((s - u) ^ 2 + v ^ 2) * ((s + u) ^ 2 - (v ^ 2 - 2 * u ^ 2)) := by
    rw [hxuv, hyuv]
    ring
  have htcrit : 5 * t ^ 4 + 2 * y * t + x = 0 := by exact_mod_cast htd
  have htsq : (t + u) ^ 2 = v ^ 2 - 2 * u ^ 2 := by
    have hh : 5 * ((t - u) ^ 2 + v ^ 2) * ((t + u) ^ 2 - (v ^ 2 - 2 * u ^ 2)) = 0 :=
      (hpoly t).symm.trans htcrit
    have hpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos))))
  have huv : 0 < v ^ 2 - u ^ 2 := by
    have hh : 0 ≤ v ^ 2 - 2 * u ^ 2 := htsq ▸ sq_nonneg (t + u)
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu, sq_pos_of_ne_zero hv]
    · nlinarith only [hh, sq_pos_of_ne_zero hu]
  have hu : 0 < u := by
    rw [hyuv] at hy
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hy huv.le) (by norm_num)
  have hvsq : v ^ 2 = y / (10 * u) + u ^ 2 := by
    field_simp [hu.ne']
    linear_combination -hyuv
  have hx : x = 20 * u ^ 4 - y ^ 2 / (20 * u ^ 2) := by
    rw [hyuv, hxuv]
    field_simp [hu.ne']
    ring
  have hright : -u ≤ t := by
    by_contra! hleft
    have hPdiff : Differentiable ℝ P := by dsimp [P]; fun_prop
    have hPderiv (s : ℝ) :
        deriv P s = 5 * ((s - u) ^ 2 + v ^ 2) * ((s + u) ^ 2 - (t + u) ^ 2) := by
      rw [htsq, ← hpoly]
      dsimp [P]
      rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
        deriv_const_mul_id]
      simp_rw [deriv_const_mul_field]
      norm_num [deriv_pow_field]
      ring
    have hanti : StrictAntiOn P (Icc t (-u)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hPdiff.continuous.continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      have hsabs : -(s + u) < -(t + u) := by linarith [hs.1]
      have hssq := pow_lt_pow_left₀ hsabs (show 0 ≤ -(s + u) by linarith [hs.2])
        (by norm_num : 2 ≠ 0)
      rw [neg_sq, neg_sq] at hssq
      rw [hPderiv]
      exact mul_neg_of_pos_of_neg (by have := sq_pos_of_ne_zero hv; positivity)
        (sub_neg.mpr hssq)
    have hP : P (-u) < P t := hanti ⟨le_rfl, hleft.le⟩ ⟨hleft.le, le_rfl⟩ hleft
    have hγre : ContinuousOn (fun s => (γ s).re) (Icc 0 1) := continuous_re.comp_continuousOn hγ
    have hw : -u ∈ Icc (γ 0).re (γ 1).re := by
      rw [hγ₀, hγ₁, ofReal_re]
      exact ⟨hleft.le, by change -u ≤ u; linarith⟩
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc zero_le_one hγre hw
    beta_reduce at hsr
    have hph := hlevel s hs
    rw [swallowtail_zero_phase_re, swallowtail_zero_phase_re, hsr] at hph
    norm_num only [ofReal_re, ofReal_im, zero_pow, mul_zero, sub_zero, add_zero] at hph
    have hB : 0 ≤ 10 * (-u) ^ 3 + y := by
      rw [hyuv, ← sub_nonneg]
      calc
        _ = 10 * u * (t + u) ^ 2 := by rw [htsq]; ring
        _ ≥ 0 := by positivity
    have hphle : P t ≤ P (-u) := by
      dsimp [P]
      nlinarith [mul_nonneg hB (sq_nonneg (γ s).im),
        mul_nonneg hu.le (show 0 ≤ (γ s).im ^ 4 by positivity)]
    exact (not_le_of_gt hP) hphle
  refine ⟨u, t, hu, hright, hx, ?_, ?_⟩
  · linarith only [htsq, hvsq]
  · have hph := hlevel 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [hγ₁, swallowtail_zero_phase_re, swallowtail_zero_phase_re] at hph
    norm_num only [ofReal_re, ofReal_im, zero_pow, mul_zero, sub_zero, add_zero] at hph
    -- Name the real and imaginary parts of the path point.
    change u ^ 5 + y * u ^ 2 + x * u - (10 * u ^ 3 + y) * v ^ 2 + 5 * u * v ^ 4 =
      t ^ 5 + y * t ^ 2 + x * t at hph
    have hh : 16 * u ^ 5 - y ^ 2 / (10 * u) =
        u ^ 5 + y * u ^ 2 + x * u - (10 * u ^ 3 + y) * v ^ 2 + 5 * u * v ^ 4 := by
      rw [hxuv, hyuv]
      field_simp [hu.ne']
      ring
    rw [hh]
    linear_combination hph + t * htcrit

/-- The saddle expression for the first coordinate equals the Stokes coefficient times `y^(4/3)`.
-/
private lemma swallowtailStokesB_mul_rpow {u y ξ : ℝ} (hu : 0 < u) (hy : 0 < y) (hξ : 0 < ξ)
    (hcube : u ^ 3 = ξ * y / 10) :
    20 * u ^ 4 - y ^ 2 / (20 * u ^ 2) = swallowtailStokesB ξ * y ^ ((4 : ℝ) / 3) := by
  have hupow (r : ℝ) :
      u ^ r = ξ ^ (r / 3) * y ^ (r / 3) * (10 : ℝ) ^ (-(r / 3)) := by
    have he : u ^ r = (u ^ (3 : ℕ)) ^ (r / 3) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu.le]
      congr 1
      push_cast
      ring
    rw [he, hcube, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hξ.le hy.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10), div_eq_mul_inv]
  have hfour : 20 * (10 : ℝ) ^ (-(4 / 3 : ℝ)) = 2 * (10 : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [show -(4 / 3 : ℝ) = -(1 : ℝ) / 3 + -1 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_neg_one]
    ring
  have htwo : (10 : ℝ) ^ (-(-(2 : ℝ) / 3)) / 20 = (10 : ℝ) ^ (-(1 : ℝ) / 3) / 2 := by
    rw [show -(-(2 : ℝ) / 3) = -(1 : ℝ) / 3 + 1 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_one]
    ring
  have hycombine : y ^ (2 : ℕ) * y ^ (-(2 : ℝ) / 3) = y ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
    congr 1
    push_cast
    ring
  calc
    _ = (20 * u ^ (4 : ℝ)) - y ^ (2 : ℕ) * u ^ (-(2 : ℝ)) / 20 := by
      rw [Real.rpow_ofNat, Real.rpow_neg hu.le, Real.rpow_ofNat,
        div_eq_mul_inv (y ^ (2 : ℕ)), mul_inv_rev]
      ring
    _ = (20 * (10 : ℝ) ^ (-(4 / 3 : ℝ))) * ξ ^ ((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) -
      ((10 : ℝ) ^ (-(-(2 : ℝ) / 3)) / 20) * ξ ^ (-(2 : ℝ) / 3) *
        (y ^ (2 : ℕ) * y ^ (-(2 : ℝ) / 3)) := by
      rw [hupow 4, hupow (-(2 : ℝ))]
      ring
    _ = _ := by
      rw [hfour, htwo, hycombine, swallowtailStokesB]
      ring

/-- Rescaling the phase-matching equation extracts the saddle quintic. -/
private lemma swallowtailSaddleQuintic_eq_scaled_phase {u s y : ℝ} (hu : 0 < u)
    (hy : y = 10 * u ^ 3 * (1 + (s + 1) ^ 2)) :
    16 * u ^ 5 - y ^ 2 / (10 * u) + 4 * (u * s) ^ 5 + y * (u * s) ^ 2 =
      4 * u ^ 5 * swallowtailSaddleQuintic s := by
  rw [hy]
  unfold swallowtailSaddleQuintic
  field_simp [hu.ne']
  ring

/-- On the zero third-coordinate slice the Stokes condition is invariant under reflection of `y`.
-/
private lemma cuspoidStokesSet_three_z_zero_abs {x y : ℝ} :
    ![x, y, 0] ∈ cuspoidStokesSet 3 ↔ ![x, |y|, 0] ∈ cuspoidStokesSet 3 := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy]
    constructor <;> intro h
    · have h' := mem_cuspoidStokesSet_three_scale (ρ := -1) (by norm_num) h
      norm_num at h' ⊢
      exact h'
    · have h' := mem_cuspoidStokesSet_three_scale (ρ := -1) (by norm_num) h
      norm_num at h' ⊢
      exact h'

/-- For positive `y` the slice is characterized by a saddle quintic root at least minus one and
its scaled first coordinate. -/
private lemma cuspoidStokesSet_three_z_zero_of_pos {x y : ℝ} (hy : 0 < y) :
    ![x, y, 0] ∈ cuspoidStokesSet 3 ↔
      ∃ s : ℝ, -1 ≤ s ∧ swallowtailSaddleQuintic s = 0 ∧
        x = swallowtailStokesB (swallowtailRootCoordinate s) * y ^ ((4 : ℝ) / 3) := by
  constructor
  · intro h
    obtain ⟨u, t, hu, ht, hx, hrad, heq⟩ := swallowtail_zero_connection hy h
    let s := t / u
    have hs : -1 ≤ s := by
      dsimp [s]
      rw [le_div_iff₀ hu]
      simpa using ht
    have hts : t = u * s := by dsimp [s]; field_simp
    have hydiv : y / (10 * u) = u ^ 2 * (1 + (s + 1) ^ 2) := by
      rw [hts] at hrad
      linear_combination -hrad
    have hyd : y = 10 * u ^ 3 * (1 + (s + 1) ^ 2) := by
      have hh := (div_eq_iff (by positivity : 10 * u ≠ 0)).mp hydiv
      linear_combination hh
    have hcube : u ^ 3 = swallowtailRootCoordinate s * y / 10 := by
      rw [hyd, swallowtailRootCoordinate]
      field_simp [show 1 + (s + 1) ^ 2 ≠ 0 by positivity]
    have hp : swallowtailSaddleQuintic s = 0 := by
      rw [hts, swallowtailSaddleQuintic_eq_scaled_phase hu hyd] at heq
      exact (mul_eq_zero.mp heq).resolve_left (by positivity)
    exact ⟨s, hs, hp, hx.trans (swallowtailStokesB_mul_rpow hu hy
      (swallowtailRootCoordinate_pos s) hcube)⟩
  · rintro ⟨s, hs, hp, hx⟩
    let ξ := swallowtailRootCoordinate s
    have hξ : 0 < ξ := swallowtailRootCoordinate_pos _
    let u := (ξ * y / 10) ^ ((1 : ℝ) / 3)
    have hu : 0 < u := by dsimp [u]; positivity
    have hcube : u ^ 3 = ξ * y / 10 := by
      simpa only [u, one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow (n := 3) (by positivity : 0 ≤ ξ * y / 10) (by norm_num)
    have hyd : y = 10 * u ^ 3 * (1 + (s + 1) ^ 2) := by
      dsimp [ξ, swallowtailRootCoordinate] at hcube
      field_simp [show 1 + (s + 1) ^ 2 ≠ 0 by positivity] at hcube
      linear_combination -hcube
    have hrad : y / (10 * u) - u ^ 2 = (u * (s + 1)) ^ 2 := by
      rw [hyd]
      field_simp [hu.ne']
      ring
    have hrad' : 0 ≤ y / (10 * u) - u ^ 2 - 3 / 10 * (0 : ℝ) := by
      rw [mul_zero, sub_zero, hrad]
      positivity
    have ht : swallowtailStokesT u y 0 = u * s := by
      have hs' : 0 ≤ s + 1 := by linarith
      rw [swallowtailStokesT, abs_of_pos hy, mul_zero, sub_zero, hrad,
        Real.sqrt_sq (mul_nonneg hu.le hs')]
      ring
    have heq : swallowtailStokesEq u y 0 = 0 := by
      simp only [swallowtailStokesEq, ht, abs_of_pos hy, mul_zero, sub_zero, add_zero]
      rw [swallowtailSaddleQuintic_eq_scaled_phase hu hyd, hp, mul_zero]
    have hX : x = 9 / 20 * (0 : ℝ) ^ 2 + 20 * u ^ 4 - y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * 0 := by
      rw [hx, ← swallowtailStokesB_mul_rpow hu hy hξ hcube]
      ring
    exact mem_cuspoidStokesSet_three_normalized hu hy (Or.inl le_rfl) (by norm_num) hrad' hX heq

/-- The swallowtail Stokes set in the plane `z = 0` (DLMF 36.5.3, 36.5.4): for `y ≠ 0` the point
`(x, y, 0)` lies on the Stokes set exactly when `x = B_± |y|^{4/3}`, where
`B_± = swallowtailStokesB x_±` and `x_±` are the two smallest positive roots of the quintic
36.5.4 (a positive root `ξ` with at most one smaller positive root). -/
@[dlmf 36.5.E3, dlmf 36.5.E4]
theorem cuspoidStokesSet_three_z_zero {x y : ℝ} (hy : y ≠ 0) :
    ![x, y, 0] ∈ cuspoidStokesSet 3 ↔
      ∃ ξ : ℝ, 0 < ξ ∧ swallowtailStokesQuintic ξ = 0 ∧
        {ξ' : ℝ | 0 < ξ' ∧ ξ' < ξ ∧ swallowtailStokesQuintic ξ' = 0}.ncard ≤ 1 ∧
        x = swallowtailStokesB ξ * |y| ^ ((4 : ℝ) / 3) := by
  rw [cuspoidStokesSet_three_z_zero_abs, cuspoidStokesSet_three_z_zero_of_pos (abs_pos.mpr hy)]
  constructor
  · rintro ⟨s, hs, hp, hx⟩
    have hξ := (swallowtailStokesQuintic_small_root_iff).mpr ⟨s, hs, hp, rfl⟩
    exact ⟨swallowtailRootCoordinate s, hξ.1, hξ.2.1, hξ.2.2, hx⟩
  · rintro ⟨ξ, hpos, hroot, hbelow, hx⟩
    obtain ⟨s, hs, hp, rfl⟩ := (swallowtailStokesQuintic_small_root_iff).mp ⟨hpos, hroot, hbelow⟩
    exact ⟨s, hs, hp, hx⟩

/-- The swallowtail Stokes set for `z ≠ 0` (DLMF 36.5.6–36.5.9): in the scaled coordinates
`X = x/z²`, `Y = y/|z|^{3/2}` (36.5.6) the Stokes set is generated by `X = X(u)` (36.5.7) where
`u > 0` solves 36.5.8 with `t` given by 36.5.9 (its radicand nonnegative). For `z < 0` the
solutions generate the Stokes set provided `|Y| > (2/5)^{1/2}`, as DLMF states; for smaller `|Y|`
36.5.8 has spurious roots (checked numerically). For `z > 0` the solutions generate the first
sheet and, for `|Y| > Y₁`, the second sheet. -/
@[dlmf 36.5.E6, dlmf 36.5.E7, dlmf 36.5.E8, dlmf 36.5.E9]
theorem cuspoidStokesSet_three_param {y z u : ℝ} (hz : z ≠ 0) (hu : 0 < u)
    (hrad : 0 ≤ |y / |z| ^ ((3 : ℝ) / 2)| / (10 * u) - u ^ 2 - 3 / 10 * Real.sign z)
    (heq : swallowtailStokesEq u (y / |z| ^ ((3 : ℝ) / 2)) (Real.sign z) = 0)
    (hneg : z < 0 → Real.sqrt (2 / 5) < |y / |z| ^ ((3 : ℝ) / 2)|) :
    ![swallowtailStokesX u (y / |z| ^ ((3 : ℝ) / 2)) (Real.sign z) * z ^ 2, y, z] ∈
      cuspoidStokesSet 3 := by
  let σ : ℝ := Real.sign z
  let Y : ℝ := |y / |z| ^ ((3 : ℝ) / 2)|
  let X : ℝ := swallowtailStokesX u Y σ
  let ρ : ℝ := if y < 0 then -Real.sqrt |z| else Real.sqrt |z|
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases lt_or_gt_of_ne hz with h | h
    · exact Or.inr (Real.sign_of_neg h)
    · exact Or.inl (Real.sign_of_pos h)
  have hYneg : σ = -1 → Real.sqrt (2 / 5) < Y := by
    intro hs
    apply hneg
    rcases lt_or_gt_of_ne hz with h | h
    · exact h
    · rw [show σ = 1 from Real.sign_of_pos h] at hs
      norm_num at hs
  have hrad' : 0 ≤ Y / (10 * u) - u ^ 2 - 3 / 10 * σ := hrad
  have heq' : swallowtailStokesEq u Y σ = 0 := by
    simpa [Y, σ, swallowtailStokesEq, swallowtailStokesT, abs_abs] using heq
  have hZpos : 0 < |z| := abs_pos.mpr hz
  have hρ : ρ ≠ 0 := by
    dsimp [ρ]
    split <;> simp [(Real.sqrt_pos.2 hZpos).ne']
  have hρsq : ρ ^ 2 = |z| := by
    dsimp [ρ]
    split <;> simp [Real.sq_sqrt hZpos.le]
  have hρfour : ρ ^ 4 = z ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hρsq, sq_abs]
  have hρZ : ρ ^ 2 * σ = z := by
    rw [hρsq]
    rcases lt_or_gt_of_ne hz with h | h
    · rw [show σ = -1 from Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [show σ = 1 from Real.sign_of_pos h, abs_of_pos h, mul_one]
  have hzpow : |z| ^ ((3 : ℝ) / 2) = Real.sqrt |z| ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
    norm_num
  have hρY : ρ ^ 3 * Y = y := by
    dsimp [ρ, Y]
    rw [hzpow, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt |z| ^ 3)]
    split_ifs with h
    · rw [abs_of_neg h]
      field_simp [(Real.sqrt_pos.2 hZpos).ne']
    · rw [abs_of_nonneg (le_of_not_gt h)]
      field_simp [(Real.sqrt_pos.2 hZpos).ne']
  have hX : X = swallowtailStokesX u (y / |z| ^ ((3 : ℝ) / 2)) σ := by
    simp [X, Y, swallowtailStokesX, sq_abs]
  have hYpos : 0 < Y := by
    rcases hσ with hs | hs
    · by_contra! h
      rw [hs] at hrad'
      have hh := div_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 10 * u by positivity)
      nlinarith
    · exact (Real.sqrt_nonneg _).trans_lt (hYneg hs)
  have hσsq : σ ^ 2 = 1 := by rcases hσ with hσ | hσ <;> norm_num [hσ]
  have hX' : swallowtailStokesX u Y σ =
      9 / 20 * σ ^ 2 + 20 * u ^ 4 - Y ^ 2 / (20 * u ^ 2) + 6 * u ^ 2 * σ := by
    simp [swallowtailStokesX, hσsq]
  have h := mem_cuspoidStokesSet_three_scale hρ
    (mem_cuspoidStokesSet_three_normalized hu hYpos
      (hσ.imp (fun hs => by rw [hs]; norm_num) id) hYneg hrad' hX' heq')
  rw [hρfour, hρY, hρZ, show swallowtailStokesX u Y σ = _ from hX, mul_comm (z ^ 2)] at h
  exact h

/-- A path in the upper half-plane joins the saddles of the normalized second sheet. -/
private lemma mem_cuspoidComplexStokesSet_three_normalized {u Y : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 4) (hY : 0 ≤ Y) (hYsq : 160 * u ^ 6 + 40 * u ^ 4 = Y ^ 2) :
    ![swallowtailStokesX u Y 1, Y, 1] ∈ cuspoidComplexStokesSet 3 := by
  let X := swallowtailStokesX u Y 1
  let L₀ := Real.sqrt (160 * u ^ 2 + 40)
  let L (s : ℝ) := Real.sqrt (80 * s ^ 2 + (160 * u ^ 2 + 40))
  let D (s : ℝ) := L s - 80 * u ^ 2 / (L s + L₀)
  let V (s : ℝ) := 3 / 10 + s ^ 2 + s * D s / 10
  have hX : X = 9 / 20 + 12 * u ^ 4 + 4 * u ^ 2 := by
    dsimp [X, swallowtailStokesX]
    rw [← hYsq]
    field_simp
    ring
  have hL₀ : 0 < L₀ := Real.sqrt_pos.2 (by positivity)
  have hL₀sq : L₀ ^ 2 = 160 * u ^ 2 + 40 := Real.sq_sqrt (by positivity)
  have hLpos (s : ℝ) : 0 < L s := Real.sqrt_pos.2 (by positivity)
  have hLsq (s : ℝ) : L s ^ 2 = 80 * s ^ 2 + (160 * u ^ 2 + 40) := Real.sq_sqrt (by positivity)
  have hYvalue : Y = u ^ 2 * L₀ := by
    have hh : Y ^ 2 = (u ^ 2 * L₀) ^ 2 := by rw [← hYsq, mul_pow, hL₀sq]; ring
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
    rwa [abs_of_nonneg hY, abs_of_nonneg (by positivity)] at h
  have hdiff (s : ℝ) : L s - L₀ = 80 * s ^ 2 / (L s + L₀) := by
    apply (eq_div_iff (add_pos (hLpos s) hL₀).ne').mpr
    nlinarith [hLsq s, hL₀sq]
  have hD (s : ℝ) : 0 ≤ D s ∧ D s ≤ L s := by
    have hs := hLpos s
    have hden : 0 < L s + L₀ := add_pos hs hL₀
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hden).2 ?_), sub_le_self _ (by positivity)⟩
    calc
      80 * u ^ 2 ≤ L s ^ 2 := by nlinarith [hLsq s, sq_nonneg s, sq_nonneg u]
      _ ≤ L s * (L s + L₀) := by nlinarith [mul_nonneg hs.le hL₀.le]
  have hV (s : ℝ) (hs : s ∈ Icc (-u) u) : 0 < V s := by
    have habs : |s| ≤ u := abs_le.mpr hs
    have hssq : s ^ 2 ≤ u ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) habs 2
    have husq : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu.le hu'.le _
    have hLle : L s ≤ 8 := by nlinarith [hLsq s, hLpos s, hssq, husq]
    have hDle := (hD s).2.trans hLle
    have hneg : -2 ≤ s * D s := by
      calc
        -2 = (-(1 / 4) : ℝ) * 8 := by norm_num
        _ ≤ (-u) * D s := by
          exact (mul_le_mul_of_nonneg_right (by linarith) (show (0 : ℝ) ≤ 8 by norm_num)).trans
            (mul_le_mul_of_nonpos_left hDle (neg_nonpos.mpr hu.le))
        _ ≤ _ := mul_le_mul_of_nonneg_right hs.1 (hD s).1
    dsimp [V]
    nlinarith [sq_nonneg s]
  have hDend (s : ℝ) (hs : s ^ 2 = u ^ 2) : D s = L₀ := by
    dsimp [D]
    rw [← hs, ← hdiff s]
    ring
  have hVend (s : ℝ) (hs : s ^ 2 = u ^ 2) :
      V s = 3 / 10 + u ^ 2 + s * L₀ / 10 := by
    dsimp [V]
    rw [hs, hDend s hs]
  let γ (s : ℝ) : ℂ := (s : ℂ) + I * (Real.sqrt (V s) : ℂ)
  have hγre (s : ℝ) : (γ s).re = s := by simp [γ, Complex.mul_re]
  have hγim (s : ℝ) : (γ s).im = Real.sqrt (V s) := by simp [γ, Complex.mul_im]
  have hγcont : Continuous γ := by
    have hLc : Continuous L := Real.continuous_sqrt.comp (by fun_prop)
    have hDc : Continuous D :=
      hLc.sub (continuous_const.div (hLc.add continuous_const)
        (fun s => (add_pos (hLpos s) hL₀).ne'))
    have hVc : Continuous V := by dsimp [V]; fun_prop
    have hSc : Continuous (fun s => Real.sqrt (V s)) := Real.continuous_sqrt.comp hVc
    exact continuous_ofReal.add (continuous_const.mul (continuous_ofReal.comp hSc))
  have hphase (s : ℝ) (hs : s ∈ Icc (-u) u) :
      (cuspoidPotential 3 (γ s) ![X, Y, 1]).re = -(3 / 10) * Y := by
    let B := 10 * s ^ 3 + 3 * s + Y
    let C := s ^ 5 + s ^ 3 + Y * s ^ 2 + X * s + 3 / 10 * Y
    have hsq : Real.sqrt (V s) ^ 2 = V s := Real.sq_sqrt (hV s hs).le
    have hφ : (cuspoidPotential 3 (γ s) ![X, Y, 1]).re =
        5 * s * V s ^ 2 - B * V s + C - 3 / 10 * Y := by
      rw [cuspoidPotential_three_polynomial]
      simp only [γ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, pow_succ, pow_zero,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
      dsimp [B, C]
      linear_combination (5 * s * ((Real.sqrt (V s)) ^ 2 + V s) - (10 * s ^ 3 + 3 * s + Y)) * hsq
    have hn : 10 * s * V s - B = (s ^ 2 - u ^ 2) * L s := by
      have hh : s ^ 2 * (80 * u ^ 2 / (L s + L₀)) = u ^ 2 * (L s - L₀) := by
        rw [hdiff]
        ring
      dsimp [V, B, D]
      rw [hYvalue]
      linear_combination -hh
    have hdisc : B ^ 2 - 20 * s * C = (s ^ 2 - u ^ 2) ^ 2 * L s ^ 2 := by
      dsimp [B, C]
      rw [hX, hLsq]
      linear_combination -hYsq
    have hval : 5 * s * V s ^ 2 - B * V s + C = 0 := by
      by_cases hs₀ : s = 0
      · subst s
        dsimp [V, B, C]
        ring
      · have hh : 20 * s * (5 * s * V s ^ 2 - B * V s + C) = 0 := by
          calc
            _ = (10 * s * V s - B) ^ 2 - (B ^ 2 - 20 * s * C) := by ring
            _ = _ := by rw [hn, hdisc, mul_pow, sub_self]
        exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hs₀)
    rw [hφ, hval]
    ring
  have hpoly (t : ℂ) :
      deriv (fun v => cuspoidPotential 3 v ![X, Y, 1]) t =
        5 * (((t - (u : ℂ)) ^ 2 + (V u : ℂ)) * ((t + (u : ℂ)) ^ 2 + (V (-u) : ℂ))) := by
    rw [deriv_cuspoidPotential_three_polynomial, hVend u rfl, hVend (-u) (by ring), hX, hYvalue]
    push_cast
    have hc : (L₀ : ℂ) ^ 2 = 160 * (u : ℂ) ^ 2 + 40 := by exact_mod_cast hL₀sq
    linear_combination (u : ℂ) ^ 2 / 20 * hc
  have huPos : u ∈ Icc (-u) u := ⟨by linarith, le_rfl⟩
  have huNeg : -u ∈ Icc (-u) u := ⟨le_rfl, by linarith⟩
  have hcrit_left : deriv (fun v => cuspoidPotential 3 v ![X, Y, 1]) (γ (-u)) = 0 := by
    rw [hpoly]
    have hsq : ((Real.sqrt (V (-u)) : ℝ) : ℂ) ^ 2 = (V (-u) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hV (-u) huNeg).le
    have hh : (γ (-u) + (u : ℂ)) ^ 2 + (V (-u) : ℂ) = 0 := by
      have hs : γ (-u) + (u : ℂ) = I * (Real.sqrt (V (-u)) : ℂ) := by
        simp only [γ, ofReal_neg]
        ring
      rw [hs, mul_pow, I_sq, hsq, neg_one_mul, neg_add_cancel]
    rw [hh, mul_zero, mul_zero]
  have hcrit_right : deriv (fun v => cuspoidPotential 3 v ![X, Y, 1]) (γ u) = 0 := by
    rw [hpoly]
    have hsq : ((Real.sqrt (V u) : ℝ) : ℂ) ^ 2 = (V u : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hV u huPos).le
    have hh : (γ u - (u : ℂ)) ^ 2 + (V u : ℂ) = 0 := by
      simp only [γ, add_sub_cancel_left]
      rw [mul_pow, I_sq, hsq, neg_one_mul, neg_add_cancel]
    rw [hh, zero_mul, mul_zero]
  refine ⟨γ (-u), γ u, by rw [hγim]; exact (Real.sqrt_pos.2 (hV (-u) huNeg)).ne',
    by rw [hγim]; exact (Real.sqrt_pos.2 (hV u huPos)).ne', ?_, hcrit_left, hcrit_right, ?_, ?_⟩
  · intro h
    have hh := congrArg Complex.re h
    simp only [hγre, Complex.conj_re] at hh
    linarith
  · intro h
    have hh := congrArg Complex.re h
    simp only [hγre] at hh
    linarith
  · refine ⟨fun s => γ (-u + 2 * u * s),
      (hγcont.comp (by fun_prop)).continuousOn, by simp, ?_, ?_⟩
    · change γ (-u + 2 * u * 1) = γ u
      rw [show -u + 2 * u * 1 = u by ring]
    · intro s hs
      have hs' : -u + 2 * u * s ∈ Icc (-u) u := by
        constructor
        · nlinarith [mul_nonneg hu.le hs.1]
        · nlinarith [mul_le_mul_of_nonneg_left hs.2 hu.le]
      rw [hphase _ hs', hphase _ huNeg]

/-- Dilation of the saddle variable preserves a connection on the second sheet. -/
private lemma mem_cuspoidComplexStokesSet_three_scale {X Y ρ : ℝ} (hρ : ρ ≠ 0)
    (h : ![X, Y, 1] ∈ cuspoidComplexStokesSet 3) :
    ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2] ∈ cuspoidComplexStokesSet 3 := by
  obtain ⟨μ, ν, hμ, hν, hconj, hμd, hνd, hneq, γ, hγ, hγ₀, hγ₁, hlevel⟩ := h
  have hc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ
  have hd (t : ℂ) :
      deriv (fun v => cuspoidPotential 3 v ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2]) ((ρ : ℂ) * t) =
        (ρ : ℂ) ^ 4 * deriv (fun v => cuspoidPotential 3 v ![X, Y, 1]) t := by
    rw [deriv_cuspoidPotential_three_polynomial, deriv_cuspoidPotential_three_polynomial]
    push_cast
    ring
  have hphi (t : ℂ) :
      cuspoidPotential 3 ((ρ : ℂ) * t) ![ρ ^ 4 * X, ρ ^ 3 * Y, ρ ^ 2] =
        (ρ : ℂ) ^ 5 * cuspoidPotential 3 t ![X, Y, 1] := by
    rw [cuspoidPotential_three_polynomial, cuspoidPotential_three_polynomial]
    push_cast
    ring
  refine ⟨(ρ : ℂ) * μ, (ρ : ℂ) * ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero hρ hμ
  · simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero hρ hν
  · intro hn
    simp only [map_mul, conj_ofReal] at hn
    exact hconj (mul_left_cancel₀ hc hn)
  · rw [hd, hμd, mul_zero]
  · rw [hd, hνd, mul_zero]
  · exact fun hn => hneq (mul_left_cancel₀ hc hn)
  · refine ⟨fun s => (ρ : ℂ) * γ s, continuousOn_const.mul hγ,
      by simp only [hγ₀], by simp only [hγ₁], fun s hs => ?_⟩
    dsimp only at hlevel ⊢
    simp only [hphi, ← ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      hlevel s hs]

/-- The second sheet of the swallowtail Stokes set for `z > 0` and small `|Y|` (DLMF 36.5.10):
there is a threshold `Y₁ > 0` (DLMF: `|Y₁| = 6.81337`) such that for `|Y| < Y₁` the sheet is
generated by 36.5.7 with `u > 0` a root of `160u⁶ + 40u⁴ = Y²`. This part of the Stokes set
connects two complex critical points (it lies inside the bifurcation set). -/
@[dlmf 36.5.E10]
theorem cuspoidComplexStokesSet_three_param :
    ∃ Y₁ : ℝ, 0 < Y₁ ∧ ∀ y z u : ℝ, 0 < z → 0 < u → |y / z ^ ((3 : ℝ) / 2)| < Y₁ →
      160 * u ^ 6 + 40 * u ^ 4 = (y / z ^ ((3 : ℝ) / 2)) ^ 2 →
      ![swallowtailStokesX u (y / z ^ ((3 : ℝ) / 2)) 1 * z ^ 2, y, z] ∈
        cuspoidComplexStokesSet 3 := by
  refine ⟨1 / 10, by norm_num, fun y z u hz hu hsmall hroot => ?_⟩
  let Y : ℝ := |y / z ^ ((3 : ℝ) / 2)|
  let X : ℝ := swallowtailStokesX u Y 1
  let ρ : ℝ := if y < 0 then -Real.sqrt z else Real.sqrt z
  have hY : 0 ≤ Y := abs_nonneg _
  have hroot' : 160 * u ^ 6 + 40 * u ^ 4 = Y ^ 2 := by simpa only [Y, sq_abs] using hroot
  have hu' : u < 1 / 4 := by
    by_contra! hbad
    have hu4 : (1 / 4 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hbad _
    have hY2 : Y ^ 2 < (1 / 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hsmall hY (by norm_num)
    nlinarith [pow_nonneg hu.le 6]
  have hρ : ρ ≠ 0 := by
    dsimp [ρ]
    split <;> simp [(Real.sqrt_pos.2 hz).ne']
  have hρsq : ρ ^ 2 = z := by
    dsimp [ρ]
    split <;> simp [Real.sq_sqrt hz.le]
  have hρfour : ρ ^ 4 = z ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hρsq]
  have hzpow : z ^ ((3 : ℝ) / 2) = Real.sqrt z ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
  have hρY : ρ ^ 3 * Y = y := by
    dsimp [ρ, Y]
    rw [hzpow, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt z ^ 3)]
    split_ifs with h
    · rw [abs_of_neg h]
      field_simp [(Real.sqrt_pos.2 hz).ne']
    · rw [abs_of_nonneg (le_of_not_gt h)]
      field_simp [(Real.sqrt_pos.2 hz).ne']
  have hX : X = swallowtailStokesX u (y / z ^ ((3 : ℝ) / 2)) 1 := by
    simp [X, Y, swallowtailStokesX, sq_abs]
  have h := mem_cuspoidComplexStokesSet_three_scale hρ
    (mem_cuspoidComplexStokesSet_three_normalized hu hu' hY hroot')
  rw [hρfour, hρY, hρsq, show swallowtailStokesX u Y 1 = _ from hX,
    mul_comm (z ^ 2)] at h
  exact h

end DLMF.CoalescingSaddles
