/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Contiguous
import DLMF.Hypergeometric.EulerIntegral
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Elliott's generalization of Legendre's relation

The product identity in Andrews, Askey and Roy, *Special Functions*, Theorem 3.2.8.
The parameter shifts follow the printed theorem on p. 138.

## Main results

* `elliott_relation`: Elliott's relation on the real interval between the two regular singularities
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- The complementary lower parameter `γ+1-α-β` in Elliott’s identity. -/
private def oppositeLower (α β γ : ℂ) : ℂ := γ + 1 - α - β

/-- Elliott’s bilinear combination of contiguous Gauss functions and their reflections. -/
private def elliottExpression (α β γ z : ℂ) : ℂ :=
  let δ := oppositeLower α β γ
  let f : ℂ := ordinaryHypergeometric α β γ z
  let g : ℂ := ordinaryHypergeometric α (β - 1) γ z
  let h : ℂ := ordinaryHypergeometric (1 - β) (1 - α) δ (1 - z)
  let k : ℂ := ordinaryHypergeometric (1 - β) (-α) δ (1 - z)
  g * h + f * k - f * h

/-- A pair of contiguous Gauss functions satisfies the coupled first-order equations. -/
private theorem gauss_neighbor_pair (α β γ : ℂ) {z : ℂ}
    (hγ : ∀ j : ℕ, γ ≠ -(j : ℂ)) (hz : ‖z‖ < 1) :
    let f : ℂ → ℂ := ordinaryHypergeometric α β γ
    let g : ℂ → ℂ := ordinaryHypergeometric α (β - 1) γ
    z * (1 - z) * deriv f z = α * z * f z + (β - γ) * (f z - g z) ∧
      z * (1 - z) * deriv g z = (β - 1) * (1 - z) * (f z - g z) := by
  dsimp only
  constructor
  · have h := ordinaryHypergeometric_mul_one_sub_mul_deriv_eq (a := β) (b := α) hγ hz
    rw [ordinaryHypergeometric_symm β α γ, ordinaryHypergeometric_symm (β - 1) α γ] at h
    linear_combination h
  · have h := ordinaryHypergeometric_mul_deriv_eq_shift_a (a := β - 1) (b := α) hγ hz
    rw [sub_add_cancel, ordinaryHypergeometric_symm β α γ,
      ordinaryHypergeometric_symm (β - 1) α γ] at h
    linear_combination (1 - z) * h

/-- Reflection in `1-z` negates the derivative of the Gauss function. -/
private theorem hasDerivAt_gauss_reflect (a b c : ℂ) {z : ℂ} (hz : ‖1 - z‖ < 1) :
    HasDerivAt (fun w : ℂ => ordinaryHypergeometric a b c (1 - w))
      (-deriv (ordinaryHypergeometric a b c) (1 - z)) z := by
  have h := (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := c) hz).differentiableAt
  have hlin : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa only [id_eq] using (hasDerivAt_id z).const_sub 1
  have hh : HasDerivAt (ordinaryHypergeometric a b c)
      (deriv (ordinaryHypergeometric a b c) (1 - z)) (1 - z) := h.hasDerivAt
  have ht := hh.comp (h := fun w : ℂ => 1 - w) z hlin
  simpa only [Function.comp_def, mul_neg_one] using ht

/-- The derivative of Elliott’s expression vanishes on the interior domain. -/
private theorem hasDerivAt_elliottExpression (α β γ : ℂ) {z : ℂ}
    (hγ : ∀ j : ℕ, γ ≠ -(j : ℂ)) (hδ : ∀ j : ℕ, oppositeLower α β γ ≠ -(j : ℂ))
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) (hz₀ : z ≠ 0) (hw₀ : 1 - z ≠ 0) :
    HasDerivAt (elliottExpression α β γ) 0 z := by
  let δ := oppositeLower α β γ
  let f : ℂ → ℂ := ordinaryHypergeometric α β γ
  let g : ℂ → ℂ := ordinaryHypergeometric α (β - 1) γ
  let h : ℂ → ℂ := ordinaryHypergeometric (1 - β) (1 - α) δ
  let k : ℂ → ℂ := ordinaryHypergeometric (1 - β) (-α) δ
  let df := deriv f z
  let dg := deriv g z
  let dh := -deriv h (1 - z)
  let dk := -deriv k (1 - z)
  let w := 1 - z
  let L := z * (1 - z)
  have hf : HasDerivAt f df z := (analyticAt_ordinaryHypergeometric hz).differentiableAt.hasDerivAt
  have hg : HasDerivAt g dg z := (analyticAt_ordinaryHypergeometric hz).differentiableAt.hasDerivAt
  have hh : HasDerivAt (fun u => h (1 - u)) dh z := hasDerivAt_gauss_reflect _ _ _ hw
  have hk : HasDerivAt (fun u => k (1 - u)) dk z := hasDerivAt_gauss_reflect _ _ _ hw
  have hdf : L * df = α * z * f z + (β - γ) * (f z - g z) :=
    (gauss_neighbor_pair α β γ hγ hz).1
  have hdg : L * dg = (β - 1) * (1 - z) * (f z - g z) :=
    (gauss_neighbor_pair α β γ hγ hz).2
  have hTwin := gauss_neighbor_pair (1 - β) (1 - α) δ hδ hw
  rw [show 1 - α - 1 = -α by ring, sub_sub_cancel] at hTwin
  have he₁ : (1 - z) * z * deriv h (1 - z) =
      (1 - β) * (1 - z) * h w + (1 - α - δ) * (h w - k w) := hTwin.1
  have he₂ : (1 - z) * z * deriv k (1 - z) = -α * z * (h w - k w) := hTwin.2
  have hdh : L * dh = (β - 1) * (1 - z) * h w + (γ - β) * (h w - k w) := by
    dsimp only [L, dh]
    have hδeq : 1 - α - δ = β - γ := by dsimp only [δ, oppositeLower]; ring
    rw [hδeq] at he₁
    linear_combination -he₁
  have hdk : L * dk = α * z * (h w - k w) := by
    dsimp only [L, dk]
    linear_combination -he₂
  have htotal : HasDerivAt (elliottExpression α β γ)
      ((dg * h w + g z * dh) + (df * k w + f z * dk) - (df * h w + f z * dh)) z :=
    ((hg.fun_mul hh).add (hf.fun_mul hk)).sub (hf.fun_mul hh)
  refine htotal.congr_deriv ?_
  apply mul_left_cancel₀ (mul_ne_zero hz₀ hw₀ : L ≠ 0)
  rw [mul_zero]
  calc
    _ = (L * dg) * h w + (g z - f z) * (L * dh) +
        (k w - h w) * (L * df) + f z * (L * dk) := by ring
    _ = _ := by rw [hdf, hdg, hdh, hdk]; ring

/-- Gauss summation gives the endpoint limit at one under positive parametric excess. -/
private theorem gauss_tendsto_at_one {a b c : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (h : 0 < (c - a - b).re) :
    Tendsto (fun u : ℝ => ordinaryHypergeometric a b c (u : ℂ)) (𝓝[<] (1 : ℝ))
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
  have hs : Summable (gaussHypergeometricCoeff a b c) := by
    simpa only [one_pow, mul_one] using
      summable_gaussHypergeometricCoeff_mul_pow_of_norm_eq_one (z := (1 : ℂ)) (by simp) h
  have ht := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  rw [tendsto_map'_iff, ← ordinaryHypergeometric_one_eq_tsum, gauss_summation hc h] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have hu₁ : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
  exact ((hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hu₁)).tsum_eq

/-- The Gauss series tends to its constant term at zero. -/
private theorem gauss_tendsto_at_zero (a b c : ℂ) :
    Tendsto (fun u : ℝ => ordinaryHypergeometric a b c (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := c)
    (show ‖(0 : ℂ)‖ < 1 by simp)).continuousAt.tendsto
  rw [ordinaryHypergeometric_zero] at h
  have hu : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [ofReal_zero] using
      (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact h.comp hu

/-- Evaluate the constant Elliott expression in the initial half-plane. -/
private theorem elliott_of_re_gt_one (α β γ : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hγ : 1 < γ.re) (hδ : 0 < (oppositeLower α β γ).re) :
    elliottExpression α β γ (x : ℂ) =
      Gamma γ * Gamma (oppositeLower α β γ) / (Gamma (γ + 1 - β) * Gamma (γ - α)) := by
  let δ := oppositeLower α β γ
  let E (u : ℝ) := elliottExpression α β γ (u : ℂ)
  have hγr := Complex.ne_neg_natCast_of_re_pos (zero_lt_one.trans hγ)
  have hδr := Complex.ne_neg_natCast_of_re_pos hδ
  have hD (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt E 0 u := by
    have hu' : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
    have hU : 0 < 1 - u := sub_pos.mpr hu.2
    have he : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    have hw : ‖1 - (u : ℂ)‖ < 1 := by
      rw [he, norm_real, Real.norm_eq_abs, abs_of_pos hU]
      linarith only [hu.1]
    exact (hasDerivAt_elliottExpression α β γ hγr hδr hu' hw
      (ofReal_ne_zero.mpr hu.1.ne') (he ▸ ofReal_ne_zero.mpr hU.ne')).comp_ofReal
  have hE (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : E u = E x :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun v hv => (hD v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hD v hv).deriv) hu hx
  have hConst : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (E x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    exact (hE u hu).symm
  have hmap : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hAt : ContinuousAt (fun u : ℝ => 1 - u) 0 := by fun_prop
      simpa only [sub_zero] using hAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_lt_self 1 hu
  have hE₁ : 0 < (δ - (1 - β) - (1 - α)).re := by
    rw [show δ - (1 - β) - (1 - α) = γ - 1 by dsimp only [δ, oppositeLower]; ring, sub_re, one_re]
    linarith only [hγ]
  have hE₂ : 0 < (δ - (1 - β) - (-α)).re := by
    rw [show δ - (1 - β) - (-α) = γ by dsimp only [δ, oppositeLower]; ring]
    exact zero_lt_one.trans hγ
  have hf := gauss_tendsto_at_zero α β γ
  have hg := gauss_tendsto_at_zero α (β - 1) γ
  have hh := (gauss_tendsto_at_one hδr hE₁).comp hmap
  have hk := (gauss_tendsto_at_one hδr hE₂).comp hmap
  have h := ((hg.mul hh).add (hf.mul hk)).sub (hf.mul hh)
  simp only [one_mul, add_sub_cancel_left] at h
  have hK : Tendsto E (𝓝[>] (0 : ℝ))
      (𝓝 (Gamma γ * Gamma δ / (Gamma (γ + 1 - β) * Gamma (γ - α)))) := by
    have ht (u : ℝ) : ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) := by push_cast; ring
    simp only [Function.comp_apply, ht] at h
    rw [show δ - (1 - β) - (-α) = γ by dsimp only [δ, oppositeLower]; ring,
      show δ - (1 - β) = γ - α by dsimp only [δ, oppositeLower]; ring,
      show δ - (-α) = γ + 1 - β by dsimp only [δ, oppositeLower]; ring] at h
    have he : Gamma (oppositeLower α β γ) * Gamma γ / (Gamma (γ - α) * Gamma (γ + 1 - β)) =
        Gamma γ * Gamma δ / (Gamma (γ + 1 - β) * Gamma (γ - α)) := by dsimp only [δ]; ring
    rw [he] at h
    exact h
  exact tendsto_nhds_unique hConst hK

/-- The bilinear expression formed from regularized Gauss functions. -/
private def elliottRegularized (α β γ z : ℂ) : ℂ :=
  let δ := oppositeLower α β γ
  let f := regularizedGaussHGFun α β γ z
  let g := regularizedGaussHGFun α (β - 1) γ z
  let h := regularizedGaussHGFun (1 - β) (1 - α) δ (1 - z)
  let k := regularizedGaussHGFun (1 - β) (-α) δ (1 - z)
  g * h + f * k - f * h

/-- Regularization divides Elliott’s expression by the two lower Gamma factors. -/
private theorem elliottRegularized_eq_div (α β γ z : ℂ)
    (hγ : ∀ j : ℕ, γ ≠ -(j : ℂ))
    (hδ : ∀ j : ℕ, oppositeLower α β γ ≠ -(j : ℂ)) :
    elliottRegularized α β γ z =
      elliottExpression α β γ z / (Gamma γ * Gamma (oppositeLower α β γ)) := by
  simp only [elliottRegularized, elliottExpression,
    regularizedGaussHypergeometricFun_eq_div_Gamma hγ,
    regularizedGaussHypergeometricFun_eq_div_Gamma hδ, div_eq_mul_inv, mul_inv]
  ring

/-- The regularized expression is analytic in the lower parameter. -/
private theorem analyticOnNhd_elliottRegularized (α β : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖1 - z‖ < 1) :
    AnalyticOnNhd ℂ (fun γ => elliottRegularized α β γ z) univ := by
  intro γ _
  have h₁ := analyticOnNhd_regularizedGaussHypergeometricFun_c α β hz γ (mem_univ γ)
  have h₂ := analyticOnNhd_regularizedGaussHypergeometricFun_c α (β - 1) hz γ (mem_univ γ)
  have hδ : Differentiable ℂ (oppositeLower α β) := by unfold oppositeLower; fun_prop
  have h₃ := analyticAt_regularizedGaussHypergeometricFun_comp
    (A := fun _ => 1 - β) (B := fun _ => 1 - α) (C := oppositeLower α β)
    (by fun_prop) (by fun_prop) hδ hw γ
  have h₄ := analyticAt_regularizedGaussHypergeometricFun_comp
    (A := fun _ => 1 - β) (B := fun _ => -α) (C := oppositeLower α β)
    (by fun_prop) (by fun_prop) hδ hw γ
  exact ((h₂.mul h₃).add (h₁.mul h₄)).sub (h₁.mul h₃)

/-- Continue Elliott’s identity from the initial half-plane to regular lower parameters. -/
private theorem elliott_unrestricted (α β γ : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ j : ℕ, γ ≠ -(j : ℂ))
    (hδ : ∀ j : ℕ, oppositeLower α β γ ≠ -(j : ℂ)) :
    elliottExpression α β γ (x : ℂ) =
      Gamma γ * Gamma (oppositeLower α β γ) /
        (Gamma (γ + 1 - β) * Gamma (γ - α)) := by
  let F (u : ℂ) := elliottRegularized α β u (x : ℂ)
  let G (u : ℂ) := (Gamma (u + 1 - β))⁻¹ * (Gamma (u - α))⁻¹
  have hz : ‖(x : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have h₀ : 0 < 1 - x := sub_pos.mpr hx.2
  have hw : ‖1 - (x : ℂ)‖ < 1 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_eq_abs, abs_of_pos h₀]
    linarith only [hx.1]
  have hF : AnalyticOnNhd ℂ F univ := analyticOnNhd_elliottRegularized α β hz hw
  have hG : AnalyticOnNhd ℂ G univ := by
    have h₁ : Differentiable ℂ (fun w : ℂ => w + 1 - β) := by fun_prop
    have h₂ : Differentiable ℂ (fun w : ℂ => w - α) := by fun_prop
    intro u _
    exact ((Complex.differentiable_one_div_Gamma.comp h₁).mul
      (Complex.differentiable_one_div_Gamma.comp h₂)).analyticAt u
  let U : Set ℂ := {u | 1 < u.re ∧ 0 < (oppositeLower α β u).re}
  have hU : IsOpen U := by
    have hd : Continuous (fun u => (oppositeLower α β u).re) := by unfold oppositeLower; fun_prop
    exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const hd)
  let u₀ : ℂ := ((max 2 (α.re + β.re + 1) : ℝ) : ℂ)
  have hu₀ : u₀ ∈ U := by
    change 1 < u₀.re ∧ 0 < (oppositeLower α β u₀).re
    have hA := le_max_left (2 : ℝ) (α.re + β.re + 1)
    have hB := le_max_right (2 : ℝ) (α.re + β.re + 1)
    simp only [u₀, oppositeLower, ofReal_re, sub_re, add_re, one_re]
    constructor <;> linarith only [hA, hB]
  have hNear : F =ᶠ[𝓝 u₀] G := by
    filter_upwards [hU.mem_nhds hu₀] with u hu
    have huγ : 1 < u.re := hu.1
    have huδ : 0 < (oppositeLower α β u).re := hu.2
    have hp := Complex.ne_neg_natCast_of_re_pos (zero_lt_one.trans huγ)
    have hq := Complex.ne_neg_natCast_of_re_pos huδ
    have hneq := mul_ne_zero (Gamma_ne_zero hp) (Gamma_ne_zero hq)
    dsimp only [F, G]
    rw [elliottRegularized_eq_div α β u _ hp hq, elliott_of_re_gt_one α β u hx huγ huδ]
    field_simp [hneq, Gamma_ne_zero hp, Gamma_ne_zero hq]
  have hEq := hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ
    (mem_univ u₀) hNear (mem_univ γ)
  dsimp only [F, G] at hEq
  rw [elliottRegularized_eq_div α β γ _ hγ hδ] at hEq
  exact ((div_eq_iff (mul_ne_zero (Gamma_ne_zero hγ) (Gamma_ne_zero hδ))).mp hEq).trans (by ring)

/-- Elliott's relation on the real interval between the two regular singularities.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.2.8, p. 138. The two lower parameters are regular;
the inverse
Gamma factors on the right include their zeros. -/
theorem elliott_relation (a b c : ℂ) {x : ℝ} (hx : 0 < x) (hx₁ : x < 1)
    (hu : ∀ k : ℕ, a + b + 1 ≠ -(k : ℂ))
    (hv : ∀ k : ℕ, b + c + 1 ≠ -(k : ℂ)) :
    ordinaryHypergeometric (a + 1 / 2) (-1 / 2 - c) (a + b + 1) (x : ℂ) *
        ordinaryHypergeometric (1 / 2 - a) (c + 1 / 2) (b + c + 1) (1 - (x : ℂ)) +
      ordinaryHypergeometric (a + 1 / 2) (1 / 2 - c) (a + b + 1) (x : ℂ) *
        ordinaryHypergeometric (-(a + 1 / 2)) (c + 1 / 2) (b + c + 1) (1 - (x : ℂ)) -
      ordinaryHypergeometric (a + 1 / 2) (1 / 2 - c) (a + b + 1) (x : ℂ) *
        ordinaryHypergeometric (1 / 2 - a) (c + 1 / 2) (b + c + 1) (1 - (x : ℂ)) =
      Complex.Gamma (a + b + 1) * Complex.Gamma (b + c + 1) /
        (Complex.Gamma (a + b + c + 3 / 2) * Complex.Gamma (b + 1 / 2)) := by
  have hδ : oppositeLower (a + 1 / 2) (1 / 2 - c) (a + b + 1) = b + c + 1 := by
    unfold oppositeLower
    ring
  have h := elliott_unrestricted (a + 1 / 2) (1 / 2 - c) (a + b + 1) ⟨hx, hx₁⟩ hu
    (by simpa only [hδ] using hv)
  simp only [elliottExpression, hδ,
    show (1 / 2 - c - 1 : ℂ) = -1 / 2 - c by ring,
    show (1 - (1 / 2 - c) : ℂ) = c + 1 / 2 by ring,
    show (1 - (a + 1 / 2) : ℂ) = 1 / 2 - a by ring,
    show (a + b + 1 + 1 - (1 / 2 - c) : ℂ) = a + b + c + 3 / 2 by ring,
    show (a + b + 1 - (a + 1 / 2) : ℂ) = b + 1 / 2 by ring] at h
  rw [ordinaryHypergeometric_symm (c + 1 / 2) (1 / 2 - a),
    ordinaryHypergeometric_symm (c + 1 / 2) (-(a + 1 / 2))] at h
  exact h

end DLMF.Hypergeometric
