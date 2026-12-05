/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Coulomb.RhoEtaProperties
public import DLMF.Core.Basic
public import DLMF.Coulomb.Basic.AuxiliaryData
import DLMF.IncompleteGamma.FractionTools
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.TricomiRotated
import DLMFMathlib.Analysis.Complex.RotateRay
import DLMF.Confluent.KummerProperties
import DLMF.Coulomb.Basic.Properties
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coulomb functions: integral representations and continued fractions

This file proves the integral representations of `F_ℓ` and `H^±_ℓ` (DLMF §33.7), the continued
fractions for their logarithmic derivatives and Barnett's formulas (DLMF §33.8).

## Main definitions

* `normalizedKummerFactor`: the normalized Kummer factor `e^{-iρ} M(m+1-iη, 2m+2, 2iρ)` of `F_m`.
* `scaledBackwardSolution`: the scaled backward solution of the Coulomb recurrence in
  continued-fraction form.

## Main results

* `coulombF_eq_integral`: DLMF 33.7.1.
* `coulombHMinus_eq_integral`, `coulombHMinus_eq_integral_tanh`: DLMF 33.7.2 and 33.7.3.
* `coulombHPlus_eq_integral`: DLMF 33.7.4.
* `coulombF_logDeriv_contFrac`: the continued fraction for `F_ℓ'/F_ℓ` (DLMF 33.8.1).
* `coulombHPlus_logDeriv_contFrac`, `coulombHMinus_logDeriv_contFrac`: the continued fractions
  for `H^±_ℓ'/H^±_ℓ` (DLMF 33.8.2–33.8.3).
* `coulomb_barnett`: Barnett's formulas recovering `F_ℓ`, `F_ℓ'`, `G_ℓ`, `G_ℓ'` from
  `u = F_ℓ'/F_ℓ` and `p + iq = H^+_ℓ'/H^+_ℓ` (DLMF 33.8.4–33.8.5).

## Implementation notes

Noninteger powers and the arctangent take their principal values (DLMF §33.7). Each integral
representation asserts the integrability of the integrand together with the formula, so the Lean
convention for nonintegrable functions never enters. The contour of 33.7.4, from `-1` to `-i∞`,
is the ray `t = -1 - is`, `s ≥ 0` (`dt = -i ds`). The continued fractions use
`HasContinuedFraction a b v`, meaning `v = a₀/(b₀ + a₁/(b₁ + ⋯))`, from `DLMF.Core.Basic`.
Barnett's formulas are proved from the Wronskian 33.2.12.
-/

public section

open Complex Filter Set MeasureTheory
open scoped Real Topology Nat ComplexConjugate

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

/-! ### §33.7 Integral representations -/

/-- **DLMF 33.7.1**: `F_ℓ(η,ρ) = ρ^{ℓ+1} 2^ℓ e^{iρ - πη/2}/|Γ(ℓ+1+iη)|
∫_0^1 e^{-2iρt} t^{ℓ+iη} (1-t)^{ℓ-iη} dt` for real `ρ`. -/
@[dlmf 33.7.E1]
theorem coulombF_eq_integral (ℓ : ℕ) (η ρ : ℝ) :
    IntervalIntegrable (fun t : ℝ => exp (-2 * I * ρ * t) * (t : ℂ) ^ ((ℓ : ℂ) + I * η) *
        ((1 - t : ℝ) : ℂ) ^ ((ℓ : ℂ) - I * η)) volume 0 1 ∧
    (coulombF ℓ η ρ : ℂ) = (ρ : ℂ) ^ (ℓ + 1) * 2 ^ ℓ * exp (I * ρ - π * η / 2) /
        ‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ *
      ∫ t in (0 : ℝ)..1, exp (-2 * I * ρ * t) * (t : ℂ) ^ ((ℓ : ℂ) + I * η) *
        ((1 - t : ℝ) : ℂ) ^ ((ℓ : ℂ) - I * η) := by
  set a : ℂ := (ℓ : ℂ) + 1 + I * η with ha
  have hare : 0 < a.re := by simp [ha]; positivity
  have hcare : 0 < (2 * (ℓ : ℂ) + 2 - a).re := by
    simp [ha]; linarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  have hfun : (fun t : ℝ => exp (-2 * I * ρ * t) * (t : ℂ) ^ ((ℓ : ℂ) + I * η) *
        ((1 - t : ℝ) : ℂ) ^ ((ℓ : ℂ) - I * η)) = fun t : ℝ =>
      (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (2 * (ℓ : ℂ) + 2 - a - 1) * exp (-(2 * I * ρ) * t) := by
    funext t
    rw [show a - 1 = (ℓ : ℂ) + I * η by rw [ha]; ring,
      show 2 * (ℓ : ℂ) + 2 - a - 1 = (ℓ : ℂ) - I * η by rw [ha]; ring, ofReal_sub, ofReal_one]
    ring_nf
  rw [hfun]
  refine ⟨(betaIntegral_convergent hare hcare).mul_continuousOn (by fun_prop), ?_⟩
  have hM := kummerM_eq_euler_integral (z := -(2 * I * ρ)) hare hcare
  rw [ofReal_coulombF, coulombWave_eq_conj_form, ← ha, hM]
  have hconj : Gamma (2 * (ℓ : ℂ) + 2 - a) = conj (Gamma a) := by
    rw [← Complex.Gamma_conj]; congr 1; rw [ha]
    simp [map_add, map_mul, Complex.conj_ofReal]; ring
  have hfac : Gamma (2 * (ℓ : ℂ) + 2) = ((2 * ℓ + 1)! : ℂ) := by
    rw [show 2 * (ℓ : ℂ) + 2 = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hg : Gamma a ≠ 0 := Gamma_nat_add_one_add_I_mul_ne_zero ℓ η
  have hn : (‖Gamma a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hg).ne'
  have hsq : Gamma a * conj (Gamma a) = (‖Gamma a‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hconj, hfac, coulombC, ← ha, sub_eq_add_neg (I * (ρ : ℂ)), exp_add]
  generalize (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (2 * (ℓ : ℂ) + 2 - a - 1) *
      exp (-(2 * I * ρ) * t)) = J
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hcg : conj (Gamma a) ≠ 0 := (map_ne_zero _).mpr hg
  push_cast
  rw [show -(π : ℂ) * η / 2 = -(π * η / 2) by ring]
  field_simp
  linear_combination (-((ρ : ℂ) ^ (ℓ + 1) * J)) * hsq

section Rotation
open scoped Interval

/-- Tricomi's kernel is differentiable at `t ≠ 0` with `re t ≥ 0`. -/
private lemma differentiableAt_tricomiKernel_of_re_nonneg (a b z : ℂ) {t : ℂ} (ht : 0 ≤ t.re)
    (ht0 : t ≠ 0) :
    DifferentiableAt ℂ (tricomiKernel a b z) t := by
  have h1 : t ∈ slitPlane := by
    rcases ht.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr fun him => ht0 (Complex.ext ?_ ?_) <;> simp [← h, him]
  have h2 : 1 + t ∈ slitPlane := Or.inl (by simp; linarith)
  unfold tricomiKernel
  exact ((by fun_prop : DifferentiableAt ℂ (fun t : ℂ => exp (-z * t)) t).mul
    (differentiableAt_id.cpow (differentiableAt_const _) h1)).mul
    ((differentiableAt_const _ |>.add differentiableAt_id).cpow (differentiableAt_const _) h2)

/-- `re (2iρ · r e^{iθ}) = -2ρ r sin θ`. -/
private lemma re_two_I_mul_mul_ofReal_mul_exp (ρ r θ : ℝ) :
    (2 * I * ρ * ((r : ℂ) * exp (θ * I))).re = -(2 * ρ * r * Real.sin θ) := by
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- `re (r e^{iθ}) = r cos θ`. -/
private lemma re_ofReal_mul_exp_ofReal_mul_I (r θ : ℝ) : ((r : ℂ) * exp (θ * I)).re = r *
    Real.cos θ := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Bounds for Tricomi's kernel at `z = 2iρ` along rays of angle `θ ∈ [-π/2, -π/4]`. -/
private lemma tricomiKernel_bound_on_rays (a b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ θ : ℝ, -(π / 2) ≤ θ → θ ≤ -(π / 4) →
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        ‖tricomiKernel a b (2 * I * ρ) (r * exp (θ * I))‖ ≤ C * r ^ (a.re - 1)) ∧
      (∀ r : ℝ, 1 ≤ r →
        ‖tricomiKernel a b (2 * I * ρ) (r * exp (θ * I))‖ ≤ C * Real.exp (-(ρ / 2) * r)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |(b - a - 1).re| ≤ N := ⟨⌈|(b - a - 1).re|⌉₊, Nat.le_ceil _⟩
  set E := Real.exp (π * |a.im|) * Real.exp (π * |(b - a - 1).im|) with hE
  have hE0 : 0 < E := by positivity
  obtain ⟨M, hM⟩ := exists_rpow_mul_exp_neg_le (a.re - 1 + N) (b := ρ / 2) (by positivity)
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 1 ^ (a.re - 1 + N) * Real.exp (-(ρ / 2) * 1)).trans
    (hM 1 le_rfl)
  refine ⟨2 ^ N * E * (M + 1), fun θ h1 h2 => ?_⟩
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨h1, by linarith [Real.pi_pos]⟩
  have hsin : Real.sin θ ≤ -(1 / 2) := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two h1 (by linarith [Real.pi_pos]) h2
    rw [Real.sin_neg, Real.sin_pi_div_four] at this
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have key : ∀ r : ℝ, 0 < r → ‖tricomiKernel a b (2 * I * ρ) (r * exp (θ * I))‖ ≤
      Real.exp (-(ρ * r)) * r ^ (a.re - 1) * (1 + r) ^ N * E := by
    intro r hr
    have hre : 0 ≤ ((r : ℂ) * exp (θ * I)).re := by
      rw [re_ofReal_mul_exp_ofReal_mul_I]; positivity
    have h := norm_tricomiKernel_le a b (2 * I * ρ) _ hre hN
    rw [norm_mul_exp_I_eq r hr.le, re_two_I_mul_mul_ofReal_mul_exp] at h
    refine h.trans ?_
    have : 0 < ρ * r := mul_pos hρ hr
    gcongr
    nlinarith
  refine ⟨fun r hr hr1 => (key r hr).trans ?_, fun r hr => (key r (by linarith)).trans ?_⟩
  · have e1 : Real.exp (-(ρ * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 : (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have hrp : 0 ≤ r ^ (a.re - 1) := Real.rpow_nonneg hr.le _
    calc Real.exp (-(ρ * r)) * r ^ (a.re - 1) * (1 + r) ^ N * E
        ≤ 1 * r ^ (a.re - 1) * 2 ^ N * E := by gcongr
      _ ≤ 2 ^ N * E * (M + 1) * r ^ (a.re - 1) := by
        have : (0 : ℝ) ≤ 2 ^ N * E * r ^ (a.re - 1) := by positivity
        nlinarith
  · have hr0 : (0 : ℝ) < r := by linarith
    have e2 : (1 + r) ^ N ≤ 2 ^ N * r ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) N
    have hpow : r ^ (a.re - 1) * r ^ N = r ^ (a.re - 1 + N) :=
      (Real.rpow_add_natCast hr0.ne' _ _).symm
    have hexp : Real.exp (-(ρ * r)) = Real.exp (-(ρ / 2) * r) * Real.exp (-(ρ / 2) * r) := by
      rw [← Real.exp_add]; ring_nf
    have hMr := hM r hr
    have hrp : 0 ≤ r ^ (a.re - 1) := Real.rpow_nonneg hr0.le _
    calc Real.exp (-(ρ * r)) * r ^ (a.re - 1) * (1 + r) ^ N * E
        ≤ Real.exp (-(ρ * r)) * r ^ (a.re - 1) * (2 ^ N * r ^ N) * E := by gcongr
      _ = 2 ^ N * E * (r ^ (a.re - 1 + N) * Real.exp (-(ρ / 2) * r)) *
            Real.exp (-(ρ / 2) * r) := by rw [← hpow, hexp]; ring
      _ ≤ 2 ^ N * E * M * Real.exp (-(ρ / 2) * r) := by gcongr
      _ ≤ 2 ^ N * E * (M + 1) * Real.exp (-(ρ / 2) * r) := by gcongr; linarith

/-- **Tricomi's integral on the imaginary axis**: for `re a > 0`, `ρ > 0`,
`Γ(a) U(a,b,2iρ) = e^{-iπ/2} ∫₀^∞ K(r e^{-iπ/2}) dr` with `K` Tricomi's kernel at `z = 2iρ`,
and the integrand is integrable. -/
private lemma Gamma_mul_kummerU_two_I_mul_eq_integral (a b : ℂ) (ha : 0 < a.re)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun r : ℝ => tricomiKernel a b (2 * I * ρ) (r * exp (-(π / 2) * I))) (Ioi 0) ∧
    Gamma a * kummerU a b (2 * I * ρ) = exp (-(π / 2) * I) *
      ∫ r in Ioi (0 : ℝ), tricomiKernel a b (2 * I * ρ) (r * exp (-(π / 2) * I)) := by
  obtain ⟨C, hC⟩ := tricomiKernel_bound_on_rays a b hρ
  have hρ2 : 0 < ρ / 2 := by positivity
  have hcont : ∀ θ : ℝ, -(π / 2) ≤ θ → θ ≤ -(π / 4) → ∀ r : ℝ, 0 < r →
      ContinuousAt (fun r : ℝ => tricomiKernel a b (2 * I * ρ) (r * exp (θ * I))) r := by
    intro θ h1 h2 r hr
    have hre : 0 ≤ ((r : ℂ) * exp (θ * I)).re := by
      rw [re_ofReal_mul_exp_ofReal_mul_I]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨h1, by linarith [Real.pi_pos]⟩)
    have hne : ((r : ℂ) * exp (θ * I)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
    exact ContinuousAt.comp (g := tricomiKernel a b (2 * I * ρ))
      (differentiableAt_tricomiKernel_of_re_nonneg a b _ hre hne).continuousAt (by fun_prop)
  have hpi := Real.pi_pos
  refine ⟨by
    have := integrableOn_ray_of_bounds ha hρ2 (hcont _ le_rfl (by linarith))
      (hC _ le_rfl (by linarith)).1 (hC _ le_rfl (by linarith)).2
    simpa only [ofReal_neg, ofReal_div, ofReal_ofNat] using this, ?_⟩
  -- the representation on the ray of angle `-π/4`
  have hz : 0 < (2 * I * (ρ : ℂ) * exp ((-(π / 4) : ℝ) * I)).re := by
    have := re_two_I_mul_mul_ofReal_mul_exp ρ 1 (-(π / 4))
    simp only [ofReal_one, one_mul, mul_one] at this
    rw [this, Real.sin_neg, Real.sin_pi_div_four]
    have : 0 < Real.sqrt 2 := by positivity
    nlinarith
  have hU := kummerU_eq_tricomiRotated (b := b) ha (α := -(π / 4))
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) hz
  rw [hU, tricomiRotated]
  set ω := exp (((-(π / 4) : ℝ) : ℂ) * I) with hω
  -- rotate further by `-π/4`
  have hshift : ∀ r y : ℝ, (r : ℂ) * exp (y * I) * ω = r * exp (((y + -(π / 4) : ℝ) : ℂ) * I) := by
    intro r y
    rw [hω, mul_assoc, ← exp_add]; push_cast; ring_nf
  have hy : ∀ y ∈ [[(0 : ℝ), -(π / 4)]], -(π / 2) ≤ y + -(π / 4) ∧ y + -(π / 4) ≤ -(π / 4) := by
    intro y hy
    rw [uIcc_of_ge (by linarith)] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrot := integral_Ioi_eq_exp_mul_integral_Ioi_rotate (f := fun w =>
      tricomiKernel a b (2 * I * ρ) (w * ω)) (α := -(π / 4)) (C := C) ha hρ2
    (fun r hr y hy' => ?_) (fun r hr hr1 y hy' => ?_) (fun r hr y hy' => ?_)
  rotate_left
  · obtain ⟨h1, h2⟩ := hy y hy'
    have hre : 0 ≤ ((r : ℂ) * exp (((y + -(π / 4) : ℝ) : ℂ) * I)).re := by
      rw [re_ofReal_mul_exp_ofReal_mul_I]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨h1, by linarith⟩)
    have hne : ((r : ℂ) * exp (((y + -(π / 4) : ℝ) : ℂ) * I)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
    have hd := differentiableAt_tricomiKernel_of_re_nonneg a b (2 * I * ρ) hre hne
    rw [← hshift] at hd
    exact hd.comp (f := fun w : ℂ => w * ω) _ (differentiableAt_id.mul_const ω)
  · obtain ⟨h1, h2⟩ := hy y hy'
    rw [hshift]; exact (hC _ h1 h2).1 r hr hr1
  · obtain ⟨h1, h2⟩ := hy y hy'
    rw [hshift]; exact (hC _ h1 h2).2 r hr
  have hω2 : ∀ r : ℝ, (r : ℂ) * exp (((-(π / 4) : ℝ) : ℂ) * I) * ω =
      r * exp (-(π / 2) * I) := by
    intro r; rw [hshift]; push_cast; ring_nf
  simp only [hω2] at hrot
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [hrot, hω]
  have he : exp (((-(π / 4) : ℝ) : ℂ) * I) * exp (((-(π / 4) : ℝ) : ℂ) * I) =
      exp (-(π / 2) * I) := by rw [← exp_add]; push_cast; ring_nf
  generalize ∫ (r : ℝ) in Ioi 0, tricomiKernel a b (2 * I * ↑ρ) (↑r * cexp (-(↑π / 2) * I)) = J
  rw [← he]
  field_simp

/-- `(x u)^w = x^w u^w` for real `x > 0` and `u ≠ 0`. -/
private lemma ofReal_mul_cpow_eq_of_pos_of_ne_zero {x : ℝ} (hx : 0 < x) {u : ℂ}
    (hu : u ≠ 0) (w : ℂ) :
    ((x : ℂ) * u) ^ w = (x : ℂ) ^ w * u ^ w := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx0 hu), cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hu,
    log_ofReal_mul hx hu, ← exp_add, ← ofReal_log hx.le]
  ring_nf

/-- The kernel of `Gamma_mul_kummerU_two_I_mul_eq_integral` at `a = ℓ+1-iη`, `b = 2ℓ+2` in terms of
the integrand of DLMF 33.7.2: `(2ρ)^{2ℓ} K(r e^{-iπ/2}) = (-1)^ℓ e^{-t} t^{ℓ-iη} (t+2iρ)^{ℓ+iη}`,
`t = 2ρr`. -/
private lemma tricomiKernel_coulomb_eq_integrand (ℓ : ℕ) (η : ℝ) {ρ r : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) :
    tricomiKernel ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ) (r * exp (-(π / 2) * I)) *
      (2 * (ρ : ℂ)) ^ (2 * ℓ) = (-1) ^ ℓ * (exp (-((2 * ρ * r : ℝ) : ℂ)) *
        ((2 * ρ * r : ℝ) : ℂ) ^ ((ℓ : ℂ) - I * η) *
        (((2 * ρ * r : ℝ) : ℂ) + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η)) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  have hθ : (-(π / 2 : ℂ)) = ((-(π / 2) : ℝ) : ℂ) := by push_cast; ring
  have hmI : exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    rw [show (((-(π / 2) : ℝ) : ℂ) * I) = -(π / 2 * I) by push_cast; ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have hri : (r : ℂ) + I ≠ 0 := fun h => by simpa using congrArg im h
  have harg0 : 0 ≤ arg ((r : ℂ) + I) := arg_nonneg_iff.mpr (by simp)
  have harg1 : arg ((r : ℂ) + I) ≤ π / 2 :=
    (abs_arg_le_pi_div_two_iff.mpr (by simp; linarith)).trans' (le_abs_self _)
  unfold tricomiKernel
  rw [hθ]
  have e1 : 1 + (r : ℂ) * exp (((-(π / 2) : ℝ) : ℂ) * I) =
      ((r : ℂ) + I) * exp (((-(π / 2) : ℝ) : ℂ) * I) := by
    rw [hmI]; linear_combination I_sq
  rw [e1, cpow_mul_exp_mul_I hr0 (by rw [arg_ofReal_of_nonneg hr.le]; linarith [Real.pi_pos])
      (by rw [arg_ofReal_of_nonneg hr.le]; linarith [Real.pi_pos]),
    cpow_mul_exp_mul_I hri (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have e2 : ((2 * ρ * r : ℝ) : ℂ) = ((2 * ρ : ℝ) : ℂ) * r := by push_cast; ring
  have e3 : ((2 * ρ * r : ℝ) : ℂ) + 2 * I * ρ = ((2 * ρ : ℝ) : ℂ) * ((r : ℂ) + I) := by
    push_cast; ring
  rw [e3, e2, ofReal_mul_cpow_eq_of_pos_of_ne_zero h2ρ hr0,
      ofReal_mul_cpow_eq_of_pos_of_ne_zero h2ρ hri]
  have hP : ((2 * ρ : ℝ) : ℂ) ^ ((ℓ : ℂ) - I * η) * ((2 * ρ : ℝ) : ℂ) ^ ((ℓ : ℂ) + I * η) =
      (2 * (ρ : ℂ)) ^ (2 * ℓ) := by
    rw [← cpow_add _ _ (by exact_mod_cast h2ρ.ne'), show (ℓ : ℂ) - I * η + (ℓ + I * η) =
      ((2 * ℓ : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
    push_cast; ring
  have hQ : exp (((-(π / 2) : ℝ) : ℂ) * I * ((ℓ : ℂ) + 1 - I * η - 1)) *
      exp (((-(π / 2) : ℝ) : ℂ) * I * (2 * ℓ + 2 - (ℓ + 1 - I * η) - 1)) = (-1) ^ ℓ := by
    rw [← exp_add, show ((-(π / 2) : ℝ) : ℂ) * I * ((ℓ : ℂ) + 1 - I * η - 1) +
      ((-(π / 2) : ℝ) : ℂ) * I * (2 * ℓ + 2 - (ℓ + 1 - I * η) - 1) = ℓ * (-(π * I)) by
      push_cast; ring, exp_nat_mul, exp_neg, exp_pi_mul_I]
    simp
  have hexp : exp (-(2 * I * (ρ : ℂ)) * ((r : ℂ) * exp (((-(π / 2) : ℝ) : ℂ) * I))) =
      exp (-(((2 * ρ : ℝ) : ℂ) * r)) := by
    rw [hmI]; congr 1; push_cast; linear_combination (2 * (ρ : ℂ) * r) * I_sq
  rw [show (ℓ : ℂ) - I * η = (ℓ : ℂ) + 1 - I * η - 1 by ring,
    show (ℓ : ℂ) + I * η = 2 * ℓ + 2 - (ℓ + 1 - I * η) - 1 by ring] at hP ⊢
  rw [hexp, ← hP, ← hQ]
  ring

/-- `conj (A⁺_ℓ) = e^{-iσ} e^{πη/2} 2^{ℓ+1} (-1)^ℓ i`. -/
private lemma conj_coulombAPlus (ℓ : ℕ) (η : ℝ) :
    conj (coulombAPlus ℓ η) = exp (-(coulombSigma ℓ η * I)) * Real.exp (π * η / 2) *
      2 ^ (ℓ + 1) * (-1) ^ ℓ * I := by
  rw [coulombAPlus, map_mul, map_mul, map_mul, map_mul, ← exp_conj]
  simp only [map_mul, map_neg, map_ofNat, conj_ofReal, conj_I, map_pow, map_one, neg_neg]
  ring_nf

/-- `Γ(ℓ+1-iη) = |Γ(ℓ+1+iη)| e^{-iσ_ℓ}`. -/
private lemma Gamma_nat_add_one_sub_I_mul_eq_polar (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 - I * η) =
      (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ : ℂ) * exp (-(coulombSigma ℓ η * I)) := by
  set g := Gamma ((ℓ : ℂ) + 1 + I * η) with hg
  have hgN : g = (‖g‖ : ℂ) * exp (arg g * I) := (norm_mul_exp_arg_mul_I g).symm
  have hc : (ℓ : ℂ) + 1 - I * η = conj ((ℓ : ℂ) + 1 + I * η) := by
    simp [map_add, conj_ofReal]; ring
  rw [hc, Gamma_conj, ← hg, show coulombSigma ℓ η = arg g from rfl]
  conv_lhs => rw [hgN]
  rw [map_mul, ← exp_conj, conj_ofReal]
  simp [map_mul, conj_ofReal, conj_I]

/-- `C_ℓ(η) (2ℓ+1)! = 2^ℓ e^{-πη/2} |Γ(ℓ+1+iη)|`. -/
private lemma factorial_mul_coulombC (ℓ : ℕ) (η : ℝ) :
    ((2 * ℓ + 1)! : ℂ) * coulombC ℓ η =
      2 ^ ℓ * ((Real.exp (π * η / 2) : ℝ) : ℂ)⁻¹ * ‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ := by
  rw [coulombC]
  have hF : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show Real.exp (-π * η / 2) = (Real.exp (π * η / 2))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  push_cast
  field_simp

/-- `conj (z^w) = (conj z)^(conj w)` for `arg z ≠ π`. -/
private lemma conj_cpow_of_arg_ne_pi {z : ℂ} (hz : z.arg ≠ π) (w : ℂ) : conj (z ^ w) =
    conj z ^ conj w := by
  rw [conj_cpow _ _ hz, conj_conj]

/-- The integrand of DLMF 33.7.4 on the ray `t = -1 - is` in terms of the conjugate of the
integrand of 33.7.2 at `t = ρs`. -/
private lemma integrand_ray_eq_conj_integrand (ℓ : ℕ) (η : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    exp (-(I * ρ * (-1 - I * s))) * (2 + I * s) ^ ((ℓ : ℂ) - I * η) *
        (-(I * s)) ^ ((ℓ : ℂ) + I * η) * (-I) * (ρ : ℂ) ^ (2 * ℓ) =
      exp (I * ρ) * (-I) * exp (π * η) * (exp (-((ρ * s : ℝ) : ℂ)) *
        ((ρ * s : ℝ) : ℂ) ^ ((ℓ : ℂ) + I * η) *
        (((ρ * s : ℝ) : ℂ) - 2 * I * ρ) ^ ((ℓ : ℂ) - I * η)) := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsi : (s : ℂ) - 2 * I ≠ 0 := fun h => by simpa using congrArg im h
  have hm : exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    rw [show (((-(π / 2) : ℝ) : ℂ) * I) = -(π / 2 * I) by push_cast; ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  have hp : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [show (((π / 2 : ℝ) : ℂ) * I) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
  have e1 : -(I * (s : ℂ)) = s * exp (((-(π / 2) : ℝ) : ℂ) * I) := by rw [hm]; ring
  have e2 : 2 + I * (s : ℂ) = ((s : ℂ) - 2 * I) * exp (((π / 2 : ℝ) : ℂ) * I) := by
    rw [hp]; linear_combination (2 : ℂ) * I_sq
  have harg0 : arg ((s : ℂ) - 2 * I) ≤ 0 := (arg_neg_iff.mpr (by simp)).le
  have harg1 : -(π / 2) ≤ arg ((s : ℂ) - 2 * I) := by
    have := (abs_arg_le_pi_div_two_iff.mpr (by simp; linarith : 0 ≤ ((s : ℂ) - 2 * I).re))
    linarith [neg_abs_le (arg ((s : ℂ) - 2 * I))]
  have hpi := Real.pi_pos
  rw [e1, e2, cpow_mul_exp_mul_I hs0 (by rw [arg_ofReal_of_nonneg hs.le]; linarith)
      (by rw [arg_ofReal_of_nonneg hs.le]; linarith),
    cpow_mul_exp_mul_I hsi (by linarith) (by linarith)]
  have e3 : ((ρ * s : ℝ) : ℂ) = (ρ : ℂ) * s := by push_cast; ring
  have e4 : ((ρ * s : ℝ) : ℂ) - 2 * I * ρ = (ρ : ℂ) * ((s : ℂ) - 2 * I) := by push_cast; ring
  rw [e4, e3, ofReal_mul_cpow_eq_of_pos_of_ne_zero hρ hs0,
      ofReal_mul_cpow_eq_of_pos_of_ne_zero hρ hsi]
  have hP : (ρ : ℂ) ^ ((ℓ : ℂ) + I * η) * (ρ : ℂ) ^ ((ℓ : ℂ) - I * η) = (ρ : ℂ) ^ (2 * ℓ) := by
    rw [← cpow_add _ _ (by exact_mod_cast hρ.ne'), show (ℓ : ℂ) + I * η + (ℓ - I * η) =
      ((2 * ℓ : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  have hQ : exp (((-(π / 2) : ℝ) : ℂ) * I * ((ℓ : ℂ) + I * η)) *
      exp (((π / 2 : ℝ) : ℂ) * I * ((ℓ : ℂ) - I * η)) = exp (π * η) := by
    rw [← exp_add]; congr 1; push_cast; linear_combination (-(π : ℂ) * η) * I_sq
  have hE : exp (-(I * ρ * (-1 - I * s))) = exp (I * ρ) * exp (-((ρ : ℂ) * s)) := by
    rw [← exp_add]; congr 1; linear_combination ((ρ : ℂ) * s) * I_sq
  rw [hE, ← hP, ← hQ]
  ring

end Rotation
/-- **DLMF 33.7.2**: `H^-_ℓ(η,ρ) = e^{-iρ} ρ^{-ℓ}/((2ℓ+1)! C_ℓ(η))
∫_0^∞ e^{-t} t^{ℓ-iη} (t+2iρ)^{ℓ+iη} dt`, `ρ > 0`. -/
@[dlmf 33.7.E2]
theorem coulombHMinus_eq_integral (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => exp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - I * η) *
        ((t : ℂ) + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η)) (Ioi 0) ∧
    coulombHMinus ℓ η ρ = exp (-(I * ρ)) * ((ρ : ℂ) ^ ℓ)⁻¹ / ((2 * ℓ + 1)! * coulombC ℓ η) *
      ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - I * η) *
        ((t : ℂ) + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η) := by
  set F : ℝ → ℂ := fun t => exp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - I * η) *
        ((t : ℂ) + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η) with hF
  set a : ℂ := (ℓ : ℂ) + 1 - I * η with ha
  have hare : 0 < a.re := by simp [ha]; positivity
  obtain ⟨hint, hU⟩ := Gamma_mul_kummerU_two_I_mul_eq_integral a (2 * ℓ + 2) hare hρ
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  have hP : (2 * (ρ : ℂ)) ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast h2ρ.ne')
  set c : ℂ := (-1) ^ ℓ / (2 * (ρ : ℂ)) ^ (2 * ℓ) with hc
  have hk : ∀ r ∈ Ioi (0 : ℝ),
      tricomiKernel a (2 * ℓ + 2) (2 * I * ρ) (r * exp (-(π / 2) * I)) = c * F (2 * ρ * r) := by
    intro r hr
    have := tricomiKernel_coulomb_eq_integrand ℓ η hρ hr
    rw [hc, div_mul_eq_mul_div, eq_div_iff hP]
    simpa only [hF] using this
  have hFint : IntegrableOn (fun r : ℝ => F (2 * ρ * r)) (Ioi 0) := by
    have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) hP
    have h1 : IntegrableOn (fun r : ℝ => c⁻¹ *
        tricomiKernel a (2 * ℓ + 2) (2 * I * ρ) (r * exp (-(π / 2) * I))) (Ioi 0) :=
      hint.const_mul c⁻¹
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only
    rw [hk r hr, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hFint' := (integrableOn_Ioi_comp_mul_left_iff F 0 h2ρ).mp hFint
  rw [mul_zero] at hFint'
  refine ⟨hFint', ?_⟩
  have hI : ∫ r in Ioi (0 : ℝ), tricomiKernel a (2 * ℓ + 2) (2 * I * ρ) (r * exp (-(π / 2) * I))
      = c * ((2 * ρ : ℝ)⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), F t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hk, integral_const_mul,
      integral_comp_mul_left_Ioi F 0 h2ρ, mul_zero, Complex.real_smul, mul_assoc, ofReal_inv]
  rw [hI] at hU
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos hare
  have hU' : kummerU a (2 * ℓ + 2) (2 * I * ρ) =
      (Gamma a)⁻¹ * (exp (-(π / 2) * I) * (c * ((2 * ρ : ℝ)⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), F t)) := by
    rw [← hU]; field_simp
  rw [coulombHMinus_eq ℓ η hρ, ← ha, hU', Gamma_nat_add_one_sub_I_mul_eq_polar, conj_coulombAPlus,
    factorial_mul_coulombC]
  have hmI : exp (-(π / 2 : ℂ) * I) = -I := by
    rw [show (-(π / 2 : ℂ) * I) = -(π / 2 * I) by ring, exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [hmI, hc]
  set g := Gamma ((ℓ : ℂ) + 1 + I * η)
  have hgne : (‖g‖ : ℂ) ≠ 0 := by
    have : g ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
    exact_mod_cast norm_ne_zero_iff.mpr this
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hr : ((Real.exp (π * η / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hsq : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hEne := exp_ne_zero (-(coulombSigma ℓ η * I))
  generalize exp (-(coulombSigma ℓ η * I)) = E at *
  generalize ((Real.exp (π * η / 2) : ℝ) : ℂ) = R at *
  generalize (‖g‖ : ℂ) = N at *
  generalize ∫ t in Ioi (0 : ℝ), F t = J
  rw [neg_mul]
  generalize exp (-(I * ρ)) = X
  push_cast
  field_simp
  rw [hsq, I_sq, mul_pow, pow_mul, pow_mul]
  norm_num
  ring_nf
  rw [show (2 : ℂ) ^ (ℓ * 2) = 4 ^ ℓ by rw [mul_comm, pow_mul]; norm_num]

section TanhRepresentation

open Asymptotics


/-- The integrand of DLMF 33.7.2 as a function of complex `t`. -/
private def tanhF (ℓ : ℕ) (η ρ : ℝ) (t : ℂ) : ℂ :=
  exp (-t) * t ^ ((ℓ : ℂ) - I * η) * (t + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η)

/-- `‖t^w‖ ≤ ‖t‖^ℓ e^{π|η|}` for `w = ℓ ± iη`. -/
private theorem norm_cpow_coulomb_le (t : ℂ) (ℓ : ℕ) (η : ℝ) (s : ℝ) (hs : |s| = |η|) :
    ‖t ^ ((ℓ : ℂ) + I * s)‖ ≤ ‖t‖ ^ ℓ * Real.exp (π * |η|) := by
  refine (norm_cpow_le _ _).trans ?_
  simp only [add_re, natCast_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_zero, add_im, natCast_im, mul_im, one_mul, zero_add, Real.rpow_natCast]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  have h1 := abs_arg_le_pi t
  have h2 : |t.arg * s| ≤ π * |η| := by rw [abs_mul, hs]; gcongr
  linarith [neg_abs_le (t.arg * s)]

/-- `‖F(t)‖ ≤ e^{-Re t} ‖t‖^ℓ ‖t + 2iρ‖^ℓ e^{2π|η|}`. -/
private theorem norm_tanhF_le (ℓ : ℕ) (η ρ : ℝ) (t : ℂ) :
    ‖tanhF ℓ η ρ t‖ ≤
      Real.exp (-t.re) * (‖t‖ ^ ℓ * ‖t + 2 * I * ρ‖ ^ ℓ) * Real.exp (2 * π * |η|) := by
  have h1 := norm_cpow_coulomb_le t ℓ η (-η) (abs_neg η)
  have h2 := norm_cpow_coulomb_le (t + 2 * I * ρ) ℓ η η rfl
  rw [show (ℓ : ℂ) + I * ((-η : ℝ) : ℂ) = (ℓ : ℂ) - I * η by push_cast; ring] at h1
  rw [tanhF, norm_mul, norm_mul, norm_exp, neg_re]
  calc Real.exp (-t.re) * ‖t ^ ((ℓ : ℂ) - I * η)‖ * ‖(t + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η)‖ ≤
      Real.exp (-t.re) * (‖t‖ ^ ℓ * Real.exp (π * |η|)) *
        (‖t + 2 * I * ρ‖ ^ ℓ * Real.exp (π * |η|)) := by gcongr
    _ = _ := by rw [show 2 * π * |η| = π * |η| + π * |η| by ring, Real.exp_add]; ring

/-- `F` is differentiable at every `t` with `Re t > 0`. -/
private theorem differentiableAt_tanhF (ℓ : ℕ) (η ρ : ℝ) {t : ℂ} (ht : 0 < t.re) :
    DifferentiableAt ℂ (tanhF ℓ η ρ) t := by
  have h1 : t ∈ slitPlane := Or.inl ht
  have h2 : t + 2 * I * ρ ∈ slitPlane := Or.inl (by simpa using ht)
  unfold tanhF
  exact ((differentiableAt_id.neg.cexp).mul (differentiableAt_id.cpow
    (differentiableAt_const _) h1)).mul
    ((differentiableAt_id.add_const _).cpow (differentiableAt_const _) h2)

/-- The rectangle identity on `[δ, X] × [-ρ, 0]`. -/
private theorem tanhF_rect (ℓ : ℕ) (η : ℝ) {ρ δ X : ℝ} (hδ : 0 < δ) (hX : δ ≤ X) :
    (∫ x : ℝ in δ..X, tanhF ℓ η ρ (x + (-ρ) * I)) - (∫ x : ℝ in δ..X, tanhF ℓ η ρ x) +
      I * (∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (X + y * I)) -
      I * (∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (δ + y * I)) = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (tanhF ℓ η ρ)
    ((δ : ℂ) + (-ρ : ℝ) * I) (X : ℂ) (fun t ht => ?_)
  · simpa using h
  · refine (differentiableAt_tanhF ℓ η ρ ?_).differentiableWithinAt
    have := (mem_reProdIm.1 ht).1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this
    rw [Set.uIcc_of_le hX] at this
    linarith [this.1]

/-- `(1 + x²)^ℓ e^{-cx}` is integrable on `(0, ∞)` for `c > 0`. -/
private theorem integrableOn_one_add_sq_pow_mul_exp (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ ℓ * Real.exp (-(c * x))) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hc) (by fun_prop) ?_
  have h1 : (fun x : ℝ => (1 + x ^ 2) ^ ℓ) =O[atTop] (fun x : ℝ => x ^ (2 * ℓ)) := by
    refine IsBigO.of_bound (2 ^ ℓ) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_mul,
      ← mul_pow]
    gcongr
    nlinarith
  have h2 := (isLittleO_pow_exp_pos_mul_atTop (2 * ℓ) (half_pos hc)).isBigO
  refine ((h1.trans h2).mul (isBigO_refl (fun x : ℝ => Real.exp (-(c * x))) atTop)).congr_right
    fun x => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- `F` is differentiable where both branch points are avoided. -/
private theorem differentiableAt_tanhF' (ℓ : ℕ) (η ρ : ℝ) {t : ℂ} (h1 : t ∈ slitPlane)
    (h2 : t + 2 * I * ρ ∈ slitPlane) : DifferentiableAt ℂ (tanhF ℓ η ρ) t := by
  unfold tanhF
  exact ((differentiableAt_id.neg.cexp).mul (differentiableAt_id.cpow
    (differentiableAt_const _) h1)).mul
    ((differentiableAt_id.add_const _).cpow (differentiableAt_const _) h2)

/-- The right edge `Re t = n + 1` of the rectangle contributes nothing in the limit. -/
private theorem tendsto_tanhF_right_edge (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (((n : ℝ) + 1 : ℝ) + y * I)) atTop
      (𝓝 0) := by
  set K := ρ * Real.exp (2 * π * |η|) * Real.exp (2 * ρ)
  have hX : Tendsto (fun n : ℕ => ((n : ℝ) + 1) + 2 * ρ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * ℓ)).comp hX).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun n => ?_) hlim
  set X : ℝ := (n : ℝ) + 1
  have hX0 : 0 < X := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-X) *
    ((X + 2 * ρ) ^ ℓ * (X + 2 * ρ) ^ ℓ) * Real.exp (2 * π * |η|)) fun y hy => ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith)] at hy
    refine (norm_tanhF_le ℓ η ρ _).trans ?_
    have e1 : ‖(X : ℂ) + y * I‖ ≤ X + 2 * ρ := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [show ((X : ℂ) + y * I).re = X by simp, show ((X : ℂ) + y * I).im = y by simp,
        abs_of_pos hX0, abs_of_nonpos hy.2]; linarith [hy.1]
    have e2 : ‖(X : ℂ) + y * I + 2 * I * ρ‖ ≤ X + 2 * ρ := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [show ((X : ℂ) + y * I + 2 * I * ρ).re = X by simp,
        show ((X : ℂ) + y * I + 2 * I * ρ).im = y + 2 * ρ by simp,
        abs_of_pos hX0, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    rw [show ((X : ℂ) + y * I).re = X by simp]
    gcongr
  · simp only [Function.comp_apply, K]
    rw [show (0 : ℝ) - -ρ = ρ by ring, abs_of_pos hρ, ← pow_add, ← two_mul,
      show -(X + 2 * ρ) = -X + -(2 * ρ) by ring, Real.exp_add]
    have : Real.exp (-(2 * ρ)) * Real.exp (2 * ρ) = 1 := by rw [← Real.exp_add]; simp
    refine le_of_eq ?_
    linear_combination (-Real.exp (-X) * ρ * Real.exp (2 * π * |η|) * (X + 2 * ρ) ^ (2 * ℓ)) * this

/-- The left edge `Re t = 1/(n+1)` converges to the segment `[-iρ, 0]` of the imaginary axis. -/
private theorem tendsto_tanhF_left_edge (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ ((1 / ((n : ℝ) + 1) : ℝ) + y * I))
      atTop (𝓝 (∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (y * I))) := by
  set C := (1 + ρ) ^ ℓ * (1 + 2 * ρ) ^ ℓ * Real.exp (2 * π * |η|)
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) (by simp) ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    refine continuous_iff_continuousAt.2 fun y => ?_
    refine (differentiableAt_tanhF ℓ η ρ ?_).continuousAt.comp (by fun_prop)
    have hre : ∀ a b : ℝ, ((a : ℂ) + b * I).re = a := fun a b => by simp
    rw [hre]
    exact (hδ n).1
  · refine Eventually.of_forall fun y hy => ?_
    rw [Set.uIoc_of_le (by linarith)] at hy
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨h0, h1⟩ := hδ n
    refine (norm_tanhF_le ℓ η ρ _).trans ?_
    have e1 : ‖(δ : ℂ) + y * I‖ ≤ 1 + ρ := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [show ((δ : ℂ) + y * I).re = δ by simp, show ((δ : ℂ) + y * I).im = y by simp,
        abs_of_pos h0, abs_of_nonpos hy.2]; linarith [hy.1]
    have e2 : ‖(δ : ℂ) + y * I + 2 * I * ρ‖ ≤ 1 + 2 * ρ := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [show ((δ : ℂ) + y * I + 2 * I * ρ).re = δ by simp,
        show ((δ : ℂ) + y * I + 2 * I * ρ).im = y + 2 * ρ by simp,
        abs_of_pos h0, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    rw [show ((δ : ℂ) + y * I).re = δ by simp]
    have he : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-δ) * (‖(δ : ℂ) + y * I‖ ^ ℓ * ‖(δ : ℂ) + y * I + 2 * I * ρ‖ ^ ℓ) *
        Real.exp (2 * π * |η|) ≤ 1 * ((1 + ρ) ^ ℓ * (1 + 2 * ρ) ^ ℓ) *
          Real.exp (2 * π * |η|) := by gcongr
      _ = C := by ring
  · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy0 hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have h1 : (y : ℂ) * I ∈ slitPlane := Or.inr (by simpa using hy0)
    have h2 : (y : ℂ) * I + 2 * I * ρ ∈ slitPlane := Or.inr (by
      simp; linarith [hy.1])
    refine ((differentiableAt_tanhF' ℓ η ρ h1 h2).continuousAt.tendsto.comp ?_)
    have := ((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).add_const
      ((y : ℂ) * I)
    simpa using this

/-- The contour shift `∫_0^∞ F = ∫_0^∞ F(x - iρ) dx - i ∫_{-ρ}^0 F(iy) dy`. -/
private theorem integral_tanhF_shift (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hbot : IntegrableOn (fun x : ℝ => tanhF ℓ η ρ (x + (-ρ) * I)) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), tanhF ℓ η ρ x =
      (∫ x in Ioi (0 : ℝ), tanhF ℓ η ρ (x + (-ρ) * I)) -
        I * ∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (y * I) := by
  have htop : IntegrableOn (fun x : ℝ => tanhF ℓ η ρ x) (Ioi 0) :=
    (coulombHMinus_eq_integral ℓ η hρ).1
  have hT := Complex.tendsto_integral_recip_nat_nat htop
  have hB := Complex.tendsto_integral_recip_nat_nat hbot
  have hR := tendsto_tanhF_right_edge ℓ η hρ
  have hL := tendsto_tanhF_left_edge ℓ η hρ
  have hlim := (hB.add (hR.const_mul I)).sub (hL.const_mul I)
  rw [mul_zero, add_zero] at hlim
  refine tendsto_nhds_unique hT (hlim.congr fun n => ?_)
  have h := tanhF_rect ℓ η (ρ := ρ) (δ := 1 / ((n : ℝ) + 1)) (X := (n : ℝ) + 1)
    (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  push_cast at h ⊢
  linear_combination h

/-- `log (x ± iρ) = ½ log (x² + ρ²) ± i arctan (ρ/x)` for `x, ρ > 0`. -/
private theorem log_add_mul_I_eq {x ρ : ℝ} (hx : 0 < x) (s : ℝ) (hs : s = ρ ∨ s = -ρ)
    (hρ : 0 < ρ) :
    log ((x : ℂ) + s * I) = (Real.log (x ^ 2 + ρ ^ 2) / 2 : ℝ) +
      (Real.arctan (s / x) : ℝ) * I := by
  have hre : ((x : ℂ) + s * I).re = x := by simp
  have him : ((x : ℂ) + s * I).im = s := by simp
  have hs2 : s ^ 2 = ρ ^ 2 := by rcases hs with h | h <;> rw [h]; ring
  have harg : arg ((x : ℂ) + s * I) = Real.arctan (s / x) := by
    have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hx)))
    rw [← Real.arctan_tan h.1 h.2, tan_arg, hre, him]
  rw [log, harg]
  congr 2
  rw [norm_def, normSq_apply, hre, him, ← sq, ← sq, hs2, Real.log_sqrt (by positivity)]

/-- The bottom edge in closed form. -/
private theorem tanhF_bottom_eq (ℓ : ℕ) (η : ℝ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    tanhF ℓ η ρ (x + (-ρ) * I) = exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ) *
      (((1 + (x / ρ) ^ 2) ^ ℓ * Real.exp (-(ρ * (x / ρ)) + 2 * η * Real.arctan (x / ρ)) : ℝ) :
        ℂ) := by
  have hu : (x : ℂ) + (-ρ : ℝ) * I ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hv : (x : ℂ) + (ρ : ℝ) * I ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hv' : (x : ℂ) + (-ρ : ℝ) * I + 2 * I * ρ = (x : ℂ) + (ρ : ℝ) * I := by push_cast; ring
  have hu' : (x : ℂ) + (-ρ) * I = (x : ℂ) + (-ρ : ℝ) * I := by push_cast; ring
  rw [tanhF, hu', hv', cpow_def_of_ne_zero hu, cpow_def_of_ne_zero hv,
    log_add_mul_I_eq hx _ (Or.inr rfl) hρ, log_add_mul_I_eq hx _ (Or.inl rfl) hρ]
  have hpos : 0 < 1 + (x / ρ) ^ 2 := by positivity
  rw [← Real.exp_log (pow_pos hpos ℓ), ← Real.exp_add, Real.log_pow]
  have hat : Real.arctan (ρ / x) = π / 2 - Real.arctan (x / ρ) := by
    rw [← Real.arctan_inv_of_pos (by positivity), inv_div]
  have hlog : Real.log (x ^ 2 + ρ ^ 2) = Real.log (1 + (x / ρ) ^ 2) + 2 * Real.log ρ := by
    rw [show x ^ 2 + ρ ^ 2 = (1 + (x / ρ) ^ 2) * ρ ^ 2 by field_simp; ring,
      Real.log_mul hpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [neg_div, Real.arctan_neg, hat, hlog, mul_div_cancel₀ x hρ.ne']
  have hρc : (ρ : ℂ) ^ (2 * ℓ) = exp (((2 * ℓ * Real.log ρ : ℝ) : ℂ)) := by
    rw [← ofReal_pow, ← Real.exp_log (pow_pos hρ (2 * ℓ)), Real.log_pow, ofReal_exp]; push_cast
    ring_nf
  rw [hρc, ofReal_exp, ofReal_exp, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- `ρ (1 ± tanh t) = ρ e^{±t} / cosh t`. -/
private theorem one_add_tanh_eq (ρ t s : ℝ) (hs : s = 1 ∨ s = -1) :
    ρ * (1 + s * Real.tanh t) = ρ * Real.exp (s * t) / Real.cosh t := by
  have hc := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases hs with h | h <;> subst h
  · rw [one_mul, one_mul, ← Real.cosh_add_sinh]; field_simp [hc]
  · rw [neg_one_mul, neg_one_mul, ← Real.cosh_sub_sinh]; field_simp [hc]; ring

/-- The imaginary-axis segment in closed form, parametrised by `y = ρ (tanh t - 1)`. -/
private theorem tanhF_segment_eq (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    tanhF ℓ η ρ ((ρ * (Real.tanh t - 1) : ℝ) * I) =
      exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ) *
        (exp (-(I * (ρ * Real.tanh t - 2 * η * t))) / (Real.cosh t : ℂ) ^ (2 * ℓ)) := by
  have hc := Real.cosh_pos t
  have h1 := one_add_tanh_eq ρ t 1 (Or.inl rfl)
  have h2 := one_add_tanh_eq ρ t (-1) (Or.inr rfl)
  rw [one_mul, one_mul] at h1
  rw [neg_one_mul, neg_one_mul] at h2
  have hp1 : 0 < ρ * Real.exp t / Real.cosh t := by positivity
  have hp2 : 0 < ρ * Real.exp (-t) / Real.cosh t := by positivity
  have hA : ((ρ * (Real.tanh t - 1) : ℝ) : ℂ) * I =
      ((ρ * Real.exp (-t) / Real.cosh t : ℝ) : ℂ) * (-I) := by
    rw [← h2]; push_cast; ring
  have hB : ((ρ * (Real.tanh t - 1) : ℝ) : ℂ) * I + 2 * I * ρ =
      ((ρ * Real.exp t / Real.cosh t : ℝ) : ℂ) * I := by
    rw [← h1]; push_cast; ring
  have hA0 : ((ρ * Real.exp (-t) / Real.cosh t : ℝ) : ℂ) * (-I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp2.ne') (neg_ne_zero.2 I_ne_zero)
  have hB0 : ((ρ * Real.exp t / Real.cosh t : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp1.ne') I_ne_zero
  have hl1 : Real.log (ρ * Real.exp t / Real.cosh t) = Real.log ρ + t - Real.log (Real.cosh t) := by
    rw [Real.log_div (by positivity) hc.ne', Real.log_mul hρ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hl2 : Real.log (ρ * Real.exp (-t) / Real.cosh t) =
      Real.log ρ - t - Real.log (Real.cosh t) := by
    rw [Real.log_div (by positivity) hc.ne', Real.log_mul hρ.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  rw [tanhF, hB, hA, cpow_def_of_ne_zero hA0, cpow_def_of_ne_zero hB0,
    log_ofReal_mul hp2 (neg_ne_zero.2 I_ne_zero), log_ofReal_mul hp1 I_ne_zero, log_I, log_neg_I,
    hl1, hl2]
  have hρc : (ρ : ℂ) ^ (2 * ℓ) = exp (((2 * ℓ * Real.log ρ : ℝ) : ℂ)) := by
    rw [← ofReal_pow, ← Real.exp_log (pow_pos hρ (2 * ℓ)), Real.log_pow, ofReal_exp]; push_cast
    ring_nf
  have hcc : (Real.cosh t : ℂ) ^ (2 * ℓ) = exp (((2 * ℓ * Real.log (Real.cosh t) : ℝ) : ℂ)) := by
    rw [← ofReal_pow, ← Real.exp_log (pow_pos hc (2 * ℓ)), Real.log_pow, ofReal_exp]; push_cast
    ring_nf
  rw [← h2, hρc, hcc, ofReal_exp, ← exp_sub, ← exp_add, ← exp_add, ← exp_add,
    ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- The derivative of `t ↦ ρ (tanh t - 1)` is `ρ / cosh² t`. -/
private theorem hasDerivAt_tanh_sub (ρ t : ℝ) :
    HasDerivAt (fun t => ρ * (Real.tanh t - 1)) (ρ / Real.cosh t ^ 2) t := by
  have hc := (Real.cosh_pos t).ne'
  have h := (((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).sub_const 1).const_mul ρ
  convert h using 1
  · ext u; rw [Real.tanh_eq_sinh_div_cosh, Pi.div_apply]
  · field_simp; rw [Real.cosh_sq]; ring

/-- `t ↦ ρ (tanh t - 1)` maps `(0, ∞)` onto `(-ρ, 0)`. -/
private theorem image_tanh_sub {ρ : ℝ} (hρ : 0 < ρ) :
    (fun t => ρ * (Real.tanh t - 1)) '' Ioi 0 = Ioo (-ρ) 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := Real.tanh_lt_one t
    have h2 : 0 < Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hw : 1 + y / ρ ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · have : -1 < y / ρ := by rw [lt_div_iff₀ hρ]; linarith
        linarith
      · have : y / ρ < 0 := div_neg_of_neg_of_pos h2 hρ
        linarith
    refine ⟨Real.artanh (1 + y / ρ), Real.artanh_pos hw, ?_⟩
    simp only
    rw [Real.tanh_artanh ⟨by linarith [hw.1], hw.2⟩]
    field_simp
    ring

/-- `t ↦ ρ (tanh t - 1)` is injective on `(0, ∞)`. -/
private theorem injOn_tanh_sub {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (fun t => ρ * (Real.tanh t - 1)) (Ioi 0) := by
  intro a _ b _ h
  refine Real.tanh_injective ?_
  have := mul_left_cancel₀ hρ.ne' h
  linarith

/-- The tanh integrand of DLMF 33.7.3. -/
private def tanhG (ℓ : ℕ) (η ρ t : ℝ) : ℂ :=
  exp (-(I * (ρ * Real.tanh t - 2 * η * t))) / (Real.cosh t : ℂ) ^ (2 * ℓ + 2)

/-- The segment integral as the tanh integral, with integrability. -/
private theorem segment_eq_tanh (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (tanhG ℓ η ρ) (Ioi 0) ∧
    ∫ y : ℝ in (-ρ)..0, tanhF ℓ η ρ (y * I) =
      exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ + 1) *
        ∫ t in Ioi (0 : ℝ), tanhG ℓ η ρ t := by
  set f : ℝ → ℝ := fun t => ρ * (Real.tanh t - 1)
  set K : ℂ := exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ + 1)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (exp_ne_zero _) (by exact_mod_cast
    (Real.exp_pos _).ne')) (pow_ne_zero _ (by exact_mod_cast hρ.ne'))
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (ρ / Real.cosh t ^ 2) (Ioi 0) t :=
    fun t _ => (hasDerivAt_tanh_sub ρ t).hasDerivWithinAt
  have hpt : ∀ t : ℝ, |ρ / Real.cosh t ^ 2| • tanhF ℓ η ρ ((f t : ℂ) * I) = K * tanhG ℓ η ρ t := by
    intro t
    have hc : (Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos t).ne'
    rw [abs_of_pos (by positivity), tanhF_segment_eq ℓ η hρ t, real_smul, tanhG]
    simp only [K]
    push_cast
    field_simp [hc]
    ring
  have hseg : IntegrableOn (fun y : ℝ => tanhF ℓ η ρ (y * I)) (Ioo (-ρ) 0) := by
    refine Measure.integrableOn_of_bounded (M := ρ ^ ℓ * (2 * ρ) ^ ℓ * Real.exp (2 * π * |η|))
      measure_Ioo_lt_top.ne (by unfold tanhF; fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y hy => (norm_tanhF_le ℓ η ρ _).trans ?_
    have e1 : ‖(y : ℂ) * I‖ ≤ ρ := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_neg hy.2]
      linarith [hy.1]
    have e2 : ‖(y : ℂ) * I + 2 * I * ρ‖ ≤ 2 * ρ := by
      rw [show (y : ℂ) * I + 2 * I * ρ = ((y + 2 * ρ : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hy.1])]
      linarith [hy.2]
    rw [show ((y : ℂ) * I).re = 0 by simp, neg_zero, Real.exp_zero, one_mul]
    gcongr
  rw [← image_tanh_sub hρ] at hseg
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (injOn_tanh_sub hρ) _).1 hseg
  replace hint := hint.congr_fun (fun t _ => hpt t) measurableSet_Ioi
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hint K⁻¹) (fun t _ => by field_simp)
    measurableSet_Ioi, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← image_tanh_sub hρ, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (injOn_tanh_sub hρ)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t), integral_const_mul]

/-- The arctan integrand of DLMF 33.7.3. -/
private def arctanG (ℓ : ℕ) (η ρ s : ℝ) : ℂ :=
  (((1 + s ^ 2) ^ ℓ * Real.exp (-(ρ * s) + 2 * η * Real.arctan s) : ℝ) : ℂ)

/-- The arctan integrand of DLMF 33.7.3 is integrable on `(0, ∞)`. -/
private theorem integrableOn_arctanG (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (arctanG ℓ η ρ) (Ioi 0) := by
  have hb := (integrableOn_one_add_sq_pow_mul_exp ℓ hρ).mul_const (Real.exp (π * |η|))
  refine hb.mono' (by unfold arctanG; fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun s _ => ?_
  rw [arctanG, norm_real, Real.norm_of_nonneg (by positivity),
    mul_assoc ((1 + s ^ 2) ^ ℓ) (Real.exp (-(ρ * s))), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : |Real.arctan s| ≤ π / 2 := (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan s).le,
    (Real.arctan_lt_pi_div_two s).le⟩)
  have h2 : |2 * η * Real.arctan s| ≤ π * |η| := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg η]
  linarith [le_abs_self (2 * η * Real.arctan s)]

/-- The bottom-edge integral as the arctan integral, with integrability. -/
private theorem bottom_eq_arctan (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x : ℝ => tanhF ℓ η ρ (x + (-ρ) * I)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), tanhF ℓ η ρ (x + (-ρ) * I) =
      exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ + 1) *
        ∫ s in Ioi (0 : ℝ), arctanG ℓ η ρ s := by
  set K : ℂ := exp (I * ρ) * Real.exp (-π * η) * (ρ : ℂ) ^ (2 * ℓ)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), tanhF ℓ η ρ (x + (-ρ) * I) = K * arctanG ℓ η ρ (ρ⁻¹ * x) :=
    fun x hx => by rw [tanhF_bottom_eq ℓ η hρ hx, arctanG, inv_mul_eq_div]
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (arctanG ℓ η ρ) 0 hρi).2
    (by rw [mul_zero]; exact integrableOn_arctanG ℓ η hρ)
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hcomp K) (fun x hx => (hpt x hx).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi (arctanG ℓ η ρ) 0 hρi, mul_zero, inv_inv, real_smul]
  simp only [K]
  push_cast
  ring

end TanhRepresentation

/-- **DLMF 33.7.3**: `H^-_ℓ(η,ρ) = -i e^{-πη} ρ^{ℓ+1}/((2ℓ+1)! C_ℓ(η))
∫_0^∞ (exp(-i(ρ tanh t - 2ηt))/(cosh t)^{2ℓ+2} + i (1+t²)^ℓ exp(-ρt + 2η arctan t)) dt`,
`ρ > 0`. -/
@[dlmf 33.7.E3]
theorem coulombHMinus_eq_integral_tanh (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => exp (-(I * (ρ * Real.tanh t - 2 * η * t))) /
        (Real.cosh t : ℂ) ^ (2 * ℓ + 2) +
        I * ((1 + t ^ 2) ^ ℓ * Real.exp (-(ρ * t) + 2 * η * Real.arctan t) : ℝ)) (Ioi 0) ∧
    coulombHMinus ℓ η ρ = -I * Real.exp (-π * η) * (ρ : ℂ) ^ (ℓ + 1) /
        ((2 * ℓ + 1)! * coulombC ℓ η) *
      ∫ t in Ioi (0 : ℝ), (exp (-(I * (ρ * Real.tanh t - 2 * η * t))) /
        (Real.cosh t : ℂ) ^ (2 * ℓ + 2) +
        I * ((1 + t ^ 2) ^ ℓ * Real.exp (-(ρ * t) + 2 * η * Real.arctan t) : ℝ)) := by
  obtain ⟨hGint, hseg⟩ := segment_eq_tanh ℓ η hρ
  obtain ⟨hbot, hbotEq⟩ := bottom_eq_arctan ℓ η hρ
  have hA := integrableOn_arctanG ℓ η hρ
  have hsum : IntegrableOn (fun t => tanhG ℓ η ρ t + I * arctanG ℓ η ρ t) (Ioi 0) :=
    hGint.add (hA.const_mul I)
  refine ⟨hsum, ?_⟩
  have hint : ∫ t in Ioi (0 : ℝ), (tanhG ℓ η ρ t + I * arctanG ℓ η ρ t) =
      (∫ t in Ioi (0 : ℝ), tanhG ℓ η ρ t) + I * ∫ t in Ioi (0 : ℝ), arctanG ℓ η ρ t := by
    rw [integral_add hGint (hA.const_mul I), integral_const_mul]
  change _ = _ * ∫ t in Ioi (0 : ℝ), (tanhG ℓ η ρ t + I * arctanG ℓ η ρ t)
  rw [hint, (coulombHMinus_eq_integral ℓ η hρ).2]
  change _ * ∫ t in Ioi (0 : ℝ), tanhF ℓ η ρ t = _
  rw [integral_tanhF_shift ℓ η hρ hbot, hbotEq, hseg]
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hE : exp (-(I * ρ)) * exp (I * ρ) = 1 := by rw [← exp_add]; simp
  field_simp [hρ0]
  ring_nf
  linear_combination ((ρ : ℂ) * (ρ : ℂ) ^ (ℓ * 2) * (∫ s in Ioi (0 : ℝ), arctanG ℓ η ρ s) -
      I * (ρ : ℂ) * (ρ : ℂ) ^ (ℓ * 2) * (∫ t in Ioi (0 : ℝ), tanhG ℓ η ρ t)) *
      ((((1 + ℓ * 2)! : ℕ) : ℂ))⁻¹ * (coulombC ℓ η : ℂ)⁻¹ * hE +
    (ρ : ℂ) * (ρ : ℂ) ^ (ℓ * 2) * (∫ s in Ioi (0 : ℝ), arctanG ℓ η ρ s) *
      ((((1 + ℓ * 2)! : ℕ) : ℂ))⁻¹ * (coulombC ℓ η : ℂ)⁻¹ * I_sq

/-- **DLMF 33.7.4**: `H^+_ℓ(η,ρ) = i e^{-πη} ρ^{ℓ+1}/((2ℓ+1)! C_ℓ(η))
∫_{-1}^{-i∞} e^{-iρt} (1-t)^{ℓ-iη} (1+t)^{ℓ+iη} dt`, `ρ > 0`, along the ray `t = -1 - is`. -/
@[dlmf 33.7.E4]
theorem coulombHPlus_eq_integral (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun s : ℝ => exp (-(I * ρ * (-1 - I * s))) *
        (2 + I * s) ^ ((ℓ : ℂ) - I * η) * (-(I * s)) ^ ((ℓ : ℂ) + I * η) * (-I)) (Ioi 0) ∧
    coulombHPlus ℓ η ρ = I * Real.exp (-π * η) * (ρ : ℂ) ^ (ℓ + 1) /
        ((2 * ℓ + 1)! * coulombC ℓ η) *
      ∫ s in Ioi (0 : ℝ), exp (-(I * ρ * (-1 - I * s))) *
        (2 + I * s) ^ ((ℓ : ℂ) - I * η) * (-(I * s)) ^ ((ℓ : ℂ) + I * η) * (-I) := by
  obtain ⟨hFint, hEq⟩ := coulombHMinus_eq_integral ℓ η hρ
  set F : ℝ → ℂ := fun t => exp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - I * η) *
        ((t : ℂ) + 2 * I * ρ) ^ ((ℓ : ℂ) + I * η) with hF
  set G : ℝ → ℂ := fun t => exp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) + I * η) *
        ((t : ℂ) - 2 * I * ρ) ^ ((ℓ : ℂ) - I * η) with hG
  have hGF : ∀ t ∈ Ioi (0 : ℝ), conj (F t) = G t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have h1 : ((t : ℂ)).arg ≠ π := by
      rw [arg_ofReal_of_nonneg ht'.le]; exact Real.pi_pos.ne
    have h2 : ((t : ℂ) + 2 * I * ρ).arg ≠ π := by
      refine slitPlane_arg_ne_pi (Or.inl ?_)
      simp; exact ht'
    simp only [hF, hG, map_mul, conj_cpow_of_arg_ne_pi h1, conj_cpow_of_arg_ne_pi h2, ← exp_conj]
    simp [map_sub, map_add, conj_ofReal, conj_I, map_natCast, map_ofNat]
    ring_nf
    simp
  have hGint : IntegrableOn G (Ioi 0) := by
    have h := (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hFint
    refine IntegrableOn.congr_fun (f := fun t => conj (F t)) h (fun t ht => hGF t ht)
      measurableSet_Ioi
  have hGI : ∫ t in Ioi (0 : ℝ), G t = conj (∫ t in Ioi (0 : ℝ), F t) := by
    rw [← integral_conj]; exact (setIntegral_congr_fun measurableSet_Ioi hGF).symm
  set c : ℂ := exp (I * ρ) * (-I) * exp (π * η) / (ρ : ℂ) ^ (2 * ℓ) with hc
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hT : ∀ s ∈ Ioi (0 : ℝ), exp (-(I * ρ * (-1 - I * s))) *
      (2 + I * s) ^ ((ℓ : ℂ) - I * η) * (-(I * s)) ^ ((ℓ : ℂ) + I * η) * (-I) =
      c * G (ρ * s) := by
    intro s hs
    have := integrand_ray_eq_conj_integrand ℓ η hρ hs
    rw [hc, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hρ0)]
    simpa only [hG] using this
  have hGs : IntegrableOn (fun s : ℝ => G (ρ * s)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff G 0 hρ).mpr (by rwa [mul_zero])
    exact this
  have hGc : IntegrableOn (fun s : ℝ => c * G (ρ * s)) (Ioi 0) := hGs.const_mul c
  refine ⟨hGc.congr_fun (fun s hs => (hT s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hT, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 hρ, mul_zero, Complex.real_smul, ofReal_inv, hGI]
  have hHP : coulombHPlus ℓ η ρ = conj (coulombHMinus ℓ η ρ) := by
    rw [coulombHMinus_eq_conj ℓ η hρ, conj_conj]
  rw [hHP, hEq]
  simp only [map_mul, map_div₀, map_inv₀, map_pow, conj_ofReal, map_natCast, ← exp_conj,
    map_neg, conj_I]
  have hF0 : ((2 * ℓ + 1)! : ℂ) * coulombC ℓ η ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast (coulombC_pos ℓ η).ne')
  have hex : ((Real.exp (-π * η) : ℝ) : ℂ) * exp (π * η) = 1 := by
    rw [ofReal_exp, ← exp_add]; push_cast; ring_nf; exact exp_zero
  rw [hc]
  generalize conj (∫ t in Ioi (0 : ℝ), F t) = J
  field_simp
  rw [show -(π * η) = -π * η by ring]
  set B := (ρ : ℂ) ^ ℓ * J * (ρ : ℂ) ^ (ℓ + 1) / (((2 * ℓ + 1)! : ℕ) * (coulombC ℓ η : ℂ))
  linear_combination (((Real.exp (-π * η) : ℝ) : ℂ) * exp (π * η) * B) * I_sq - B * hex

/-! ### §33.8 Continued fractions -/

section ContinuedFractions
open DLMF.Hypergeometric

/-- The factor `(m+1-iη+n)/(2m+2+n)` tends to `1/2`. -/
private lemma tendsto_ratio_factor_one_half (η : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℂ) + 1 - I * η + n) / (2 * (m : ℂ) + 2 + n)) atTop
      (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 2 + n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have h2 := (continuous_ofReal.tendsto 0).comp h1.inv_tendsto_atTop
  rw [ofReal_zero] at h2
  have hinv : Tendsto (fun m : ℕ => (2 * (m : ℂ) + 2 + n)⁻¹) atTop (𝓝 0) := by
    refine h2.congr fun m => ?_
    simp
  have h := (hinv.const_mul ((n : ℂ) / 2 - I * η)).const_add (1 / 2 : ℂ)
  rw [mul_zero, add_zero] at h
  refine h.congr fun m => ?_
  have hne : (2 * (m : ℂ) + 2 + n) ≠ 0 := by
    have : (0 : ℝ) < 2 * (m : ℝ) + 2 + n := by positivity
    exact_mod_cast this.ne'
  have hD : (2 * (m : ℂ) + 2 + n) * (2 * (m : ℂ) + 2 + n)⁻¹ = 1 := mul_inv_cancel₀ hne
  rw [div_eq_mul_inv]
  linear_combination (-(1 / 2 : ℂ)) * hD

/-- The factor `(m+1-iη+n)/(2m+2+n)` has modulus at most `1` when `|η| ≤ m`. -/
private lemma norm_ratio_factor_le_one (η : ℝ) (n : ℕ) {m : ℕ} (hm : |η| ≤ m) :
    ‖((m : ℂ) + 1 - I * η + n) / (2 * (m : ℂ) + 2 + n)‖ ≤ 1 := by
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 2 + n := by positivity
  rw [norm_div, show (2 * (m : ℂ) + 2 + n) = ((2 * (m : ℝ) + 2 + n : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos,
    show (m : ℂ) + 1 - I * η + n = ⟨(m : ℝ) + 1 + n, -η⟩ by
      apply Complex.ext <;> simp,
    Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hpos.le, ?_⟩
  have h1 : η ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg η) hm 2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `(m+1-iη)_n/(2m+2)_n → 2^{-n}` as `m → ∞`. -/
private lemma tendsto_pochhammer_div_pochhammer_atTop (η : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ => pochhammer ((m : ℂ) + 1 - I * η) n / pochhammer (2 * (m : ℂ) + 2) n) atTop
      (𝓝 ((1 / 2) ^ n)) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul (tendsto_ratio_factor_one_half η n)).congr fun m => ?_
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm]

/-- `|(m+1-iη)_n/(2m+2)_n| ≤ 1` when `|η| ≤ m`. -/
private lemma norm_pochhammer_div_pochhammer_le_one (η : ℝ) (n : ℕ) {m : ℕ} (hm : |η| ≤ m) :
    ‖pochhammer ((m : ℂ) + 1 - I * η) n / pochhammer (2 * (m : ℂ) + 2) n‖ ≤ 1 := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm, norm_mul]
    have := norm_ratio_factor_le_one η n hm
    nlinarith [norm_nonneg (pochhammer ((m : ℂ) + 1 - I * η) n / pochhammer (2 * (m : ℂ) + 2) n)]

/-- `M(m+1-iη, 2m+2, z) → e^{z/2}` as `m → ∞`. -/
private lemma tendsto_kummerM_atTop_exp_div_two (η : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => kummerM ((m : ℂ) + 1 - I * η) (2 * m + 2) z) atTop
      (𝓝 (exp (z / 2))) := by
  have hexp : exp (z / 2) = ∑' n : ℕ, (z / 2) ^ n / (n ! : ℂ) :=
    (by simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z / 2) :
        HasSum (fun n : ℕ => (z / 2) ^ n / n !) (exp (z / 2))).tsum_eq.symm
  rw [hexp]
  unfold kummerM
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖z‖ ^ n / n !)
    (Real.summable_pow_div_factorial ‖z‖) (fun n => ?_) ?_
  · have := ((tendsto_pochhammer_div_pochhammer_atTop η n).div_const (n ! : ℂ)).mul_const (z ^ n)
    have he : (1 / 2 : ℂ) ^ n / (n ! : ℂ) * z ^ n = (z / 2) ^ n / (n ! : ℂ) := by
      rw [div_pow, div_pow, one_pow]; ring
    rw [he] at this
    refine this.congr fun m => ?_
    field_simp
  · filter_upwards [eventually_ge_atTop (Nat.ceil |η|)] with m hm n
    have hm' : |η| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have hb := norm_pochhammer_div_pochhammer_le_one η n hm'
    rw [show pochhammer ((m : ℂ) + 1 - I * η) n / (pochhammer (2 * (m : ℂ) + 2) n * n !) * z ^ n =
      pochhammer ((m : ℂ) + 1 - I * η) n / pochhammer (2 * (m : ℂ) + 2) n * (z ^ n / n !) by ring,
      norm_mul]
    have : ‖z ^ n / (n ! : ℂ)‖ = ‖z‖ ^ n / n ! := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
    rw [this]
    exact mul_le_of_le_one_left (by positivity) hb

/-- The normalized Kummer factor `u_m = e^{-iρ} M(m+1-iη, 2m+2, 2iρ)` of `F_m`. -/
@[expose]
def normalizedKummerFactor (η ρ : ℝ) (m : ℕ) : ℂ :=
  exp (-I * ρ) * kummerM ((m : ℂ) + 1 - I * η) (2 * m + 2) (2 * I * ρ)

/-- The defining formula of `normalizedKummerFactor`. -/
theorem normalizedKummerFactor_def (η ρ : ℝ) (m : ℕ) :
    normalizedKummerFactor η ρ m =
      exp (-I * ρ) * kummerM ((m : ℂ) + 1 - I * η) (2 * m + 2) (2 * I * ρ) := rfl

/-- `|F_m(η,ρ)| = C_m ρ^{m+1} ‖u_m‖` for `ρ > 0`. -/
private lemma abs_coulombF_eq_norm_normalizedKummerFactor (m : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    |coulombF m η ρ| = coulombC m η * ρ ^ (m + 1) * ‖normalizedKummerFactor η ρ m‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_coulombF, coulombWave, normalizedKummerFactor]
  rw [show ((ρ : ℂ) ^ (m + 1) * exp (-I * ρ) *
      kummerM ((m : ℂ) + 1 - I * η) (2 * m + 2) (2 * I * ρ)) =
      (ρ : ℂ) ^ (m + 1) * (exp (-I * ρ) *
        kummerM ((m : ℂ) + 1 - I * η) (2 * m + 2) (2 * I * ρ)) by ring,
    norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (coulombC_pos m η).le, Real.norm_of_nonneg hρ.le]
  ring

/-- `u_m → 1` as `m → ∞`. -/
private lemma tendsto_normalizedKummerFactor (η ρ : ℝ) : Tendsto (normalizedKummerFactor η ρ)
    atTop (𝓝 1) := by
  have h := (tendsto_kummerM_atTop_exp_div_two η (2 * I * ρ)).const_mul (exp (-I * ρ))
  rwa [← Complex.exp_add, show -I * (ρ : ℂ) + 2 * I * ρ / 2 = 0 by ring, Complex.exp_zero] at h

/-- `R_m² ≤ 1 + η²` for every `m`. -/
private lemma recurrenceR_sq_le (m : ℕ) (η : ℝ) : recurrenceR m η ^ 2 ≤ 1 + η ^ 2 := by
  rw [recurrenceR, Real.sq_sqrt (by positivity)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; positivity
  · have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have : η ^ 2 / (m : ℝ) ^ 2 ≤ η ^ 2 := div_le_self (sq_nonneg η) this
    linarith

/-- `R_m > 0`. -/
private lemma recurrenceR_pos (m : ℕ) (η : ℝ) : 0 < recurrenceR m η := by
  rw [recurrenceR]; exact Real.sqrt_pos.mpr (by positivity)

/-- `C_{m+2} = C_m R_{m+1} R_{m+2} / ((2m+3)(2m+5))`. -/
private lemma coulombC_add_two (m : ℕ) (η : ℝ) :
    coulombC (m + 2) η = coulombC m η * recurrenceR (m + 1) η * recurrenceR (m + 2) η /
      ((2 * m + 3) * (2 * m + 5)) := by
  have h1 := recurrenceR_eq_coulombC_div m η
  have h2 := recurrenceR_eq_coulombC_div (m + 1) η
  have c0 := (coulombC_pos m η).ne'
  have c1 := (coulombC_pos (m + 1) η).ne'
  rw [h1, h2]
  push_cast
  field_simp
  ring

/-- The scaled backward solution `w_k = F_{ℓ+k} / ∏_{j<k} R_{ℓ+1+j}` of the Coulomb
recurrence in continued-fraction form. -/
@[expose]
def scaledBackwardSolution (ℓ : ℕ) (η ρ : ℝ) (k : ℕ) : ℝ :=
  coulombF (ℓ + k) η ρ / ∏ j ∈ Finset.range k, recurrenceR (ℓ + 1 + j) η

/-- The defining formula of `scaledBackwardSolution`. -/
theorem scaledBackwardSolution_def (ℓ : ℕ) (η ρ : ℝ) (k : ℕ) :
    scaledBackwardSolution ℓ η ρ k =
      coulombF (ℓ + k) η ρ / ∏ j ∈ Finset.range k, recurrenceR (ℓ + 1 + j) η := rfl

/-- The products `∏_{j<k} R_{ℓ+1+j}` are positive. -/
private lemma prod_range_recurrenceR_pos (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    0 < ∏ j ∈ Finset.range k, recurrenceR (ℓ + 1 + j) η :=
  Finset.prod_pos fun _ _ => recurrenceR_pos _ η

/-- The backward solution satisfies `w_k = T_{ℓ+1+k} w_{k+1} - R_{ℓ+2+k}² w_{k+2}`. -/
private lemma scaledBackwardSolution_recurrence (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    scaledBackwardSolution ℓ η ρ k = recurrenceT (ℓ + 1 + k) η ρ *
        scaledBackwardSolution ℓ η ρ (k + 1) +
      -(recurrenceR (ℓ + 1 + (k + 1)) η ^ 2) * scaledBackwardSolution ℓ η ρ (k + 2) := by
  have hr := coulombF_recurrence (ℓ + k) η hρ
  have p0 := (prod_range_recurrenceR_pos ℓ η k).ne'
  simp only [scaledBackwardSolution, Finset.prod_range_succ]
  generalize ∏ j ∈ Finset.range k, recurrenceR (ℓ + 1 + j) η = p at p0 ⊢
  rw [show ℓ + 1 + (k + 1) = ℓ + k + 2 by ring, show ℓ + 1 + k = ℓ + k + 1 by ring,
    show ℓ + (k + 1) = ℓ + k + 1 by ring, show ℓ + (k + 2) = ℓ + k + 2 by ring]
  have r1 := (recurrenceR_pos (ℓ + k + 1) η).ne'
  have r2 := (recurrenceR_pos (ℓ + k + 2) η).ne'
  have key : coulombF (ℓ + k) η ρ / p - (recurrenceT (ℓ + k + 1) η ρ *
      (coulombF (ℓ + k + 1) η ρ / (p * recurrenceR (ℓ + k + 1) η)) +
      -recurrenceR (ℓ + k + 2) η ^ 2 * (coulombF (ℓ + k + 2) η ρ /
        (p * recurrenceR (ℓ + k + 1) η * recurrenceR (ℓ + k + 2) η))) =
      (recurrenceR (ℓ + k + 1) η * coulombF (ℓ + k) η ρ -
        recurrenceT (ℓ + k + 1) η ρ * coulombF (ℓ + k + 1) η ρ +
        recurrenceR (ℓ + k + 2) η * coulombF (ℓ + k + 2) η ρ) /
        (p * recurrenceR (ℓ + k + 1) η) := by
    field_simp
    ring
  rw [hr, zero_div, sub_eq_zero] at key
  exact key

/-- **DLMF 33.8.1** via the ratio criterion, as a real convergence statement. -/
private lemma tendsto_convs_deriv_coulombF_div_coulombF (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : coulombF ℓ η ρ ≠ 0) :
    Tendsto (GenContFract.ofFun 0 (fun k => -(recurrenceR (ℓ + 1 + k) η ^ 2))
      (fun k => recurrenceT (ℓ + 1 + k) η ρ)).convs atTop
      (𝓝 (deriv (coulombF ℓ η) ρ / coulombF ℓ η ρ - recurrenceS (ℓ + 1) η ρ)) := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    ((tendsto_normalizedKummerFactor η ρ).eventually
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0:ℝ) < 1 / 2)))
  have hu_lo : ∀ m ≥ M0, 1 / 2 ≤ ‖normalizedKummerFactor η ρ m‖ := by
    intro m hm
    have h := hM0 m hm
    rw [dist_eq_norm] at h
    have := norm_sub_norm_le (1 : ℂ) (normalizedKummerFactor η ρ m)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hu_hi : ∀ m ≥ M0, ‖normalizedKummerFactor η ρ m‖ ≤ 2 := by
    intro m hm
    have h := hM0 m hm
    rw [dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub' (normalizedKummerFactor η ρ m) 1
    rw [norm_one] at this
    linarith
  have habs := fun m => abs_coulombF_eq_norm_normalizedKummerFactor m η hρ
  set N := max M0 (Nat.ceil (12 * (1 + η ^ 2) * ρ ^ 2)) with hN
  have hw0 : scaledBackwardSolution ℓ η ρ 0 ≠ 0 := by simpa [scaledBackwardSolution] using hF
  have ha : ∀ k, -(recurrenceR (ℓ + 1 + k) η ^ 2) ≠ 0 := fun k =>
    neg_ne_zero.mpr (pow_ne_zero _ (recurrenceR_pos _ η).ne')
  have hwN : ∀ k ≥ N, scaledBackwardSolution ℓ η ρ k ≠ 0 := by
    intro k hk
    have hm : ℓ + k ≥ M0 := le_trans (le_max_left _ _) (hk.trans (Nat.le_add_left _ _))
    simp only [scaledBackwardSolution]
    refine div_ne_zero ?_ (prod_range_recurrenceR_pos ℓ η k).ne'
    rw [← abs_pos, habs]
    have := hu_lo _ hm
    have := coulombC_pos (ℓ + k) η
    positivity
  have hrat : ∀ k ≥ N, 3 * ‖-(recurrenceR (ℓ + 1 + (k + 1)) η ^ 2) *
      scaledBackwardSolution ℓ η ρ (k + 2)‖ ≤
      ‖scaledBackwardSolution ℓ η ρ k‖ := by
    intro k hk
    have hmM : ℓ + k ≥ M0 := le_trans (le_max_left _ _) (hk.trans (Nat.le_add_left _ _))
    have hmC : 12 * (1 + η ^ 2) * ρ ^ 2 ≤ ((ℓ + k : ℕ) : ℝ) := by
      have := Nat.le_ceil (12 * (1 + η ^ 2) * ρ ^ 2)
      have h2 : Nat.ceil (12 * (1 + η ^ 2) * ρ ^ 2) ≤ ℓ + k :=
        le_trans (le_max_right _ _) (hk.trans (Nat.le_add_left _ _))
      exact this.trans (by exact_mod_cast h2)
    have p0 := prod_range_recurrenceR_pos ℓ η k
    simp only [scaledBackwardSolution, Finset.prod_range_succ]
    generalize ∏ j ∈ Finset.range k, recurrenceR (ℓ + 1 + j) η = p at p0 ⊢
    rw [show ℓ + 1 + (k + 1) = ℓ + k + 2 by ring, show ℓ + 1 + k = ℓ + k + 1 by ring,
      show ℓ + (k + 2) = ℓ + k + 2 by ring]
    generalize ℓ + k = m at hmM hmC ⊢
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg]
    rw [habs, habs, coulombC_add_two]
    have r1 := recurrenceR_pos (m + 1) η
    have r2 := recurrenceR_pos (m + 2) η
    have c0 := coulombC_pos m η
    rw [abs_of_pos p0, abs_of_pos r1, abs_of_pos r2, abs_of_pos (by positivity : (0:ℝ) <
      recurrenceR (m + 2) η ^ 2)]
    have hlo := hu_lo m hmM
    have hhi := hu_hi (m + 2) (by omega)
    have hR := recurrenceR_sq_le (m + 2) η
    generalize ‖normalizedKummerFactor η ρ m‖ = U0 at hlo ⊢
    have hU2 := norm_nonneg (normalizedKummerFactor η ρ (m + 2))
    generalize ‖normalizedKummerFactor η ρ (m + 2)‖ = U2 at hhi hU2 ⊢
    have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hD : (0 : ℝ) < (2 * m + 3) * (2 * m + 5) := by positivity
    have key : 3 * recurrenceR (m + 2) η ^ 2 * ρ ^ 2 * U2 / ((2 * m + 3) * (2 * m + 5)) ≤ U0 := by
      rw [div_le_iff₀ hD]
      have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      calc 3 * recurrenceR (m + 2) η ^ 2 * ρ ^ 2 * U2
          ≤ 3 * (1 + η ^ 2) * ρ ^ 2 * 2 := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((2 * (m : ℝ) + 3) * (2 * m + 5)) := by nlinarith
        _ ≤ U0 * ((2 * (m : ℝ) + 3) * (2 * m + 5)) := by gcongr
    have hcp : 0 ≤ coulombC m η * ρ ^ (m + 1) / p := by positivity
    calc 3 * (recurrenceR (m + 2) η ^ 2 * (coulombC m η * recurrenceR (m + 1) η *
            recurrenceR (m + 2) η / ((2 * m + 3) * (2 * m + 5)) * ρ ^ (m + 2 + 1) * U2 /
            (p * recurrenceR (m + 1) η * recurrenceR (m + 2) η)))
        = 3 * recurrenceR (m + 2) η ^ 2 * ρ ^ 2 * U2 / ((2 * m + 3) * (2 * m + 5)) *
            (coulombC m η * ρ ^ (m + 1) / p) := by
          field_simp
          ring
      _ ≤ U0 * (coulombC m η * ρ ^ (m + 1) / p) := mul_le_mul_of_nonneg_right key hcp
      _ = coulombC m η * ρ ^ (m + 1) * U0 / p := by ring
  have := GenContFract.tendsto_ofFun_convs_of_ratio (h := (0 : ℝ))
      (scaledBackwardSolution_recurrence ℓ η hρ) hw0 ha hwN
    (by norm_num : (2:ℝ) < 3) hrat
  convert this using 2
  simp only [scaledBackwardSolution, Finset.range_zero, Finset.prod_empty, div_one, zero_add,
    Finset.prod_range_one, add_zero]
  rw [deriv_coulombF_upper ℓ η hρ]
  have r1 := (recurrenceR_pos (ℓ + 1) η).ne'
  field_simp
  ring

end ContinuedFractions
/-- **DLMF 33.8.1**: `F_ℓ'/F_ℓ = S_{ℓ+1} - R_{ℓ+1}²/(T_{ℓ+1} - R_{ℓ+2}²/(T_{ℓ+2} - ⋯))`,
for `ρ > 0` with `F_ℓ(η,ρ) ≠ 0`; the continued fraction converges for all finite `ρ`
(DLMF §33.8). -/
@[dlmf 33.8.E1]
theorem coulombF_logDeriv_contFrac (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : coulombF ℓ η ρ ≠ 0) :
    DLMF.Core.HasContinuedFraction (fun k => (-(recurrenceR (ℓ + 1 + k) η ^ 2) : ℝ))
      (fun k => (recurrenceT (ℓ + 1 + k) η ρ : ℝ))
      ((deriv (coulombF ℓ η) ρ / coulombF ℓ η ρ - recurrenceS (ℓ + 1) η ρ : ℝ)) := by
  have ha : ∀ k, 1 ≤ k → -(recurrenceR (ℓ + 1 + k) η ^ 2) ≠ 0 := fun k _ =>
    neg_ne_zero.mpr (pow_ne_zero _ (recurrenceR_pos _ η).ne')
  unfold DLMF.Core.HasContinuedFraction
  rw [funext (IncompleteGammaFractions.continuedFractionTail_ofReal (fun _ => rfl)
      (fun _ => rfl) ha)]
  exact (continuous_ofReal.tendsto _).comp (tendsto_convs_deriv_coulombF_div_coulombF ℓ η hρ hF)

/-- **DLMF 33.8.2–33.8.3**, upper sign: `H^+_ℓ'/H^+_ℓ = c + (i/ρ) ab/(2(ρ-η+i) +
(a+1)(b+1)/(2(ρ-η+2i) + ⋯))` with `a = 1+ℓ+iη`, `b = -ℓ+iη`, `c = i(1-η/ρ)`, `ρ > 0`. -/
@[dlmf 33.8.E2, dlmf 33.8.E3]
theorem coulombHPlus_logDeriv_contFrac (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    DLMF.Core.HasContinuedFraction
      (fun k : ℕ => ((1 : ℂ) + ℓ + I * η + k) * (-(ℓ : ℂ) + I * η + k))
      (fun k : ℕ => 2 * ((ρ : ℂ) - η + I * (k + 1)))
      ((deriv (fun x : ℝ => coulombHPlus ℓ η x) ρ / coulombHPlus ℓ η ρ -
        I * (1 - η / ρ)) / (I / ρ)) := by
  sorry

/-- **DLMF 33.8.2–33.8.3**, lower sign: `H^-_ℓ'/H^-_ℓ = c - (i/ρ) ab/(2(ρ-η-i) +
(a+1)(b+1)/(2(ρ-η-2i) + ⋯))` with `a = 1+ℓ-iη`, `b = -ℓ-iη`, `c = -i(1-η/ρ)`, `ρ > 0`. -/
@[dlmf 33.8.E2, dlmf 33.8.E3]
theorem coulombHMinus_logDeriv_contFrac (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    DLMF.Core.HasContinuedFraction
      (fun k : ℕ => ((1 : ℂ) + ℓ - I * η + k) * (-(ℓ : ℂ) - I * η + k))
      (fun k : ℕ => 2 * ((ρ : ℂ) - η - I * (k + 1)))
      ((deriv (fun x : ℝ => coulombHMinus ℓ η x) ρ / coulombHMinus ℓ η ρ +
        I * (1 - η / ρ)) / (-I / ρ)) := by
  sorry

/-- **Barnett's formulas** (DLMF 33.8.4–33.8.5): with `u = F_ℓ'/F_ℓ` and
`p + iq = H^+_ℓ'/H^+_ℓ` (`ρ > 0`, `F_ℓ(η,ρ) ≠ 0`),
`F_ℓ = ±(q⁻¹(u-p)² + q)^{-1/2}` (stated as `F_ℓ² (q⁻¹(u-p)² + q) = 1`), `F_ℓ' = u F_ℓ`,
`G_ℓ = q⁻¹(u-p) F_ℓ`, `G_ℓ' = q⁻¹(up - p² - q²) F_ℓ`. -/
@[dlmf 33.8.E4, dlmf 33.8.E5]
theorem coulomb_barnett (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hF : coulombF ℓ η ρ ≠ 0)
    {u p q : ℝ} (hu : u = deriv (coulombF ℓ η) ρ / coulombF ℓ η ρ)
    (hpq : deriv (fun x : ℝ => coulombHPlus ℓ η x) ρ / coulombHPlus ℓ η ρ = p + q * I) :
    coulombF ℓ η ρ ^ 2 * (q⁻¹ * (u - p) ^ 2 + q) = 1 ∧
      deriv (coulombF ℓ η) ρ = u * coulombF ℓ η ρ ∧
      coulombG ℓ η ρ = q⁻¹ * (u - p) * coulombF ℓ η ρ ∧
      deriv (coulombG ℓ η) ρ = q⁻¹ * (u * p - p ^ 2 - q ^ 2) * coulombF ℓ η ρ := by
  set F := coulombF ℓ η ρ
  set G := coulombG ℓ η ρ
  set F' := deriv (coulombF ℓ η) ρ
  set G' := deriv (coulombG ℓ η) ρ
  have hW : G * F' - G' * F = 1 := coulomb_wronskian ℓ η hρ
  have hH : coulombHPlus ℓ η ρ = G + I * F := (coulombH_eq_G_add_I_mul_F ℓ η hρ).1
  have hH' : deriv (fun x : ℝ => coulombHPlus ℓ η x) ρ = G' + I * F' :=
    (hasDerivAt_coulombHPlus ℓ η hρ).deriv
  have hN : 0 < F ^ 2 + G ^ 2 := by positivity
  have hHne : (G : ℂ) + I * F ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    simp at h1
    exact hF h1
  rw [hH, hH'] at hpq
  have hmul : (G' : ℂ) + I * F' = (p + q * I) * (G + I * F) := by
    rw [← hpq, div_mul_cancel₀ _ hHne]
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp at hre him
  have hF' : F' = p * F + q * G := by linarith
  have hG' : G' = p * G - q * F := by linarith
  have hq : q * (F ^ 2 + G ^ 2) = 1 := by rw [hF', hG'] at hW; linear_combination hW
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hu2 : u = p + q * G / F := by rw [hu, hF']; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : F ^ 2 * (q⁻¹ * (u - p) ^ 2 + q) = q * (F ^ 2 + G ^ 2) := by
      rw [hu2]; field_simp; ring
    rw [this, hq]
  · rw [hu2, hF']; field_simp
  · rw [hu2]; field_simp; ring
  · rw [hG', hu2]; field_simp; ring

end DLMF.Coulomb
