/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.Bessel.SphericalProductTools
import DLMF.Bessel.SphericalSeriesTools
import DLMFMathlib.Analysis.Fourier.DirichletKernel
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spherical Bessel delta kernel

Recurrences for the scaled waves `x jₙ(x)` express the difference of adjacent
truncated kernels as a boundary term. Its trigonometric leading term tends to zero
in the integral pairing by the Riemann–Lebesgue lemma.
-/

public noncomputable section

set_option maxHeartbeats 650000

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Bessel

/-- Spherical Bessel J multiplied by its argument. -/
private def sphericalWave (n : ℕ) (x : ℝ) : ℂ := (x : ℂ) * sphericalJ n x

/-- Phase-shifted sine giving the leading spherical wave. -/
private def leadingWave (n : ℕ) (x : ℝ) : ℂ := Real.sin (x - n * π / 2)

/-- Continuity of each spherical wave. -/
private lemma continuous_sphericalWave (n : ℕ) : Continuous (sphericalWave n) :=
  Complex.continuous_ofReal.mul
    ((show Differentiable ℂ (sphericalJ n) from
      fun z => (SphericalProduct.hasDerivAt_sphericalJ n z).differentiableAt).continuous.comp
        Complex.continuous_ofReal)

/-- The scaled wave vanishes at zero. -/
private lemma sphericalWave_zero (n : ℕ) : sphericalWave n 0 = 0 := by simp [sphericalWave]

/-- A leading wave has norm at most one. -/
private lemma bound_leadingWave (n : ℕ) (x : ℝ) : ‖leadingWave n x‖ ≤ 1 := by
  simpa only [leadingWave, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one _

/-- Three-term recurrence for scaled spherical Bessel functions. -/
private lemma sphericalWave_recurrence (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sphericalWave (n + 2) x =
      ((2 * n + 3 : ℂ) / (x : ℂ)) * sphericalWave (n + 1) x - sphericalWave n x := by
  have hh := SphericalSeries.sphericalJ_recurrence n (x : ℂ)
  have hc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  unfold sphericalWave
  field_simp [hc]
  linear_combination hh

/-- Increasing the order by two negates the leading wave. -/
private lemma leadingWave_add_two (n : ℕ) (x : ℝ) :
    leadingWave (n + 2) x = -leadingWave n x := by
  have he : x - ((n + 2 : ℕ) : ℝ) * π / 2 = (x - n * π / 2) - π := by push_cast; ring
  simp only [leadingWave, he, Real.sin_sub_pi, Complex.ofReal_neg]

/-- Simultaneous leading-wave asymptotics for consecutive orders. -/
private lemma tendsto_sphericalWave_sub_leadingWave_pair (n : ℕ) :
    Tendsto (fun x : ℝ => sphericalWave n x - leadingWave n x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => sphericalWave (n + 1) x - leadingWave (n + 1) x) atTop (𝓝 0) := by
  induction n with
  | zero =>
    have h₀ (x : ℝ) : sphericalWave 0 x - leadingWave 0 x = 0 := by
      simp only [sphericalWave, SphericalSeries.mul_sphericalJ_zero, leadingWave,
        Nat.cast_zero, zero_mul, zero_div, sub_zero, Complex.ofReal_sin, sub_self]
    have h₁ (x : ℝ) : sphericalWave 1 x - leadingWave 1 x = sphericalJ 0 x := by
      have hh := SphericalSeries.sphericalJ_zero_sub (x : ℂ)
      simp only [sphericalWave, leadingWave, Nat.cast_one, one_mul, Real.sin_sub_pi_div_two,
        Complex.ofReal_neg, Complex.ofReal_cos]
      linear_combination -hh
    refine ⟨by simp_rw [h₀]; exact tendsto_const_nhds, ?_⟩
    simp_rw [h₁]
    have hInv : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hB : IsBoundedUnder (· ≤ ·) atTop (norm ∘ leadingWave 0) :=
      isBoundedUnder_of ⟨1, bound_leadingWave 0⟩
    refine (hInv.zero_mul_isBoundedUnder_le hB).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have h0 := SphericalSeries.mul_sphericalJ_zero (x : ℂ)
    simp only [leadingWave, Nat.cast_zero, zero_mul, zero_div, sub_zero, Complex.ofReal_sin]
    rw [← h0, ← mul_assoc, inv_mul_cancel₀ hxc, one_mul]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hB : IsBoundedUnder (· ≤ ·) atTop (norm ∘ sphericalWave (n + 1)) := by
      have hev := ih.2.norm.eventually_le_const (by norm_num : ‖(0 : ℂ)‖ < 1)
      apply isBoundedUnder_of_eventually_le (a := 2)
      refine hev.mono fun x hx => ?_
      have h := norm_add_le (sphericalWave (n + 1) x - leadingWave (n + 1) x)
        (leadingWave (n + 1) x)
      rw [sub_add_cancel] at h
      exact h.trans (by linarith [bound_leadingWave (n + 1) x])
    have hInv : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hc : Tendsto (fun x : ℝ => (2 * n + 3 : ℂ) * (x : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul (2 * n + 3 : ℂ)
    have hd := (hc.zero_mul_isBoundedUnder_le hB).sub ih.1
    rw [sub_zero] at hd
    refine hd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [sphericalWave_recurrence n hx.ne', leadingWave_add_two, div_eq_mul_inv]
    ring

/-- The error of the leading sine approximation tends to zero. -/
private lemma tendsto_sphericalWave_sub_leadingWave (n : ℕ) :
    Tendsto (fun x : ℝ => sphericalWave n x - leadingWave n x) atTop (𝓝 0) :=
  (tendsto_sphericalWave_sub_leadingWave_pair n).1

/-- Uniform bound for a spherical wave of fixed order. -/
private lemma exists_bound_sphericalWave (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ‖sphericalWave n x‖ ≤ C := by
  have h := (tendsto_sphericalWave_sub_leadingWave n).norm.eventually_le_const
    (by norm_num : ‖(0 : ℂ)‖ < 1)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Q)).bddAbove_image
    (continuous_sphericalWave n).norm.continuousOn
  refine ⟨max M 2, by positivity, fun x hx => ?_⟩
  rcases le_total x Q with hle | hge
  · exact (hM ⟨x, ⟨hx, hle⟩, rfl⟩).trans (le_max_left _ _)
  have hh := norm_add_le (sphericalWave n x - leadingWave n x) (leadingWave n x)
  rw [sub_add_cancel] at hh
  exact hh.trans (le_trans (by linarith [hQ x hge, bound_leadingWave n x]) (le_max_right _ _))

/-- Derivative of the scaled wave under dilation. -/
private lemma hasDerivAt_sphericalWave_scale (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalWave n (x * t))
      ((x : ℂ) * ((n + 1 : ℂ) * sphericalJ n (x * t : ℝ) - sphericalWave (n + 1) (x * t))) t := by
  have hc : HasDerivAt (fun t : ℝ => x * t) x t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul x
  have hd := (SphericalProduct.hasDerivAt_sphericalJ n (x * t : ℝ)).comp_ofReal.scomp t hc
  have h := hc.ofReal_comp.mul hd
  convert h using 1
  · rfl
  · simp only [sphericalWave]
    have hm := SphericalProduct.mul_deriv_sphericalJ n ((x * t : ℝ) : ℂ)
    simp only [Function.comp_apply, Complex.real_smul]
    linear_combination -(x : ℂ) * hm

/-- Derivative formula for the next order under dilation. -/
private lemma hasDerivAt_sphericalWave_scale_succ (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalWave (n + 1) (x * t))
      ((x : ℂ) * (sphericalWave n (x * t) - (n + 1 : ℂ) * sphericalJ (n + 1) (x * t : ℝ))) t := by
  refine (hasDerivAt_sphericalWave_scale (n + 1) x t).congr_deriv ?_
  have h := SphericalSeries.sphericalJ_recurrence n ((x * t : ℝ) : ℂ)
  simp only [sphericalWave]
  push_cast at h ⊢
  linear_combination -(x : ℂ) * h

/-- Boundary formula for a difference of spherical wave integrals. -/
private lemma integral_sphericalWave_sub (n : ℕ) {x a R : ℝ} (hR : 0 ≤ R) :
    (↑(x + a : ℝ) : ℂ) *
      ((∫ t in (0:ℝ)..R, sphericalWave n (x * t) * sphericalWave n (a * t)) -
        ∫ t in (0:ℝ)..R, sphericalWave (n + 1) (x * t) * sphericalWave (n + 1) (a * t)) =
      sphericalWave (n + 1) (x * R) * sphericalWave n (a * R) +
        sphericalWave n (x * R) * sphericalWave (n + 1) (a * R) := by
  let F : ℝ → ℂ := fun t => sphericalWave (n + 1) (x * t) * sphericalWave n (a * t) +
    sphericalWave n (x * t) * sphericalWave (n + 1) (a * t)
  let G (j : ℕ) : ℝ → ℂ := fun t => sphericalWave j (x * t) * sphericalWave j (a * t)
  have hG (j : ℕ) : Continuous (G j) :=
    ((continuous_sphericalWave j).comp (continuous_const.mul continuous_id)).mul
      ((continuous_sphericalWave j).comp (continuous_const.mul continuous_id))
  have hF : Continuous F := by
    have h := continuous_sphericalWave
    unfold F
    fun_prop
  have hd (t : ℝ) (_ : t ∈ Ioo (0:ℝ) R) :
      HasDerivAt F ((↑(x + a : ℝ) : ℂ) * (G n t - G (n + 1) t)) t := by
    have h₁ := (hasDerivAt_sphericalWave_scale_succ n x t).mul
      (hasDerivAt_sphericalWave_scale n a t)
    have h₂ := (hasDerivAt_sphericalWave_scale n x t).mul
      (hasDerivAt_sphericalWave_scale_succ n a t)
    convert h₁.add h₂ using 1
    simp only [G, sphericalWave]
    push_cast
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hF.continuousOn hd
    ((((hG n).sub (hG (n + 1))).const_mul (↑(x + a : ℝ) : ℂ)).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hG n).intervalIntegrable 0 R)
      ((hG (n + 1)).intervalIntegrable 0 R)] at hI
  simpa only [F, G, mul_zero, sphericalWave_zero, zero_add, sub_zero] using hI

/-- Symmetrized product of waves of adjacent orders. -/
private def crossWave (f : ℕ → ℝ → ℂ) (n : ℕ) (u v : ℝ) : ℂ :=
  f (n + 1) u * f n v + f n u * f (n + 1) v

/-- Trigonometric evaluation of the symmetrized leading product. -/
private lemma crossWave_leadingWave (n : ℕ) (u v : ℝ) :
    crossWave leadingWave n u v = (-1 : ℂ) ^ (n + 1) * (Real.sin (u + v) : ℂ) := by
  let c : ℝ := n * π / 2
  have he (x : ℝ) : x - ((n + 1 : ℕ) : ℝ) * π / 2 = x - c - π / 2 := by
    push_cast
    dsimp only [c]
    ring
  have happ : u - c + (v - c) = (u + v) - n * π := by dsimp only [c]; ring
  have hh : Real.sin (u - c) * Real.cos (v - c) + Real.cos (u - c) * Real.sin (v - c) =
      (-1 : ℝ) ^ n * Real.sin (u + v) := by
    rw [← Real.sin_add, happ, Real.sin_sub_nat_mul_pi]
  unfold crossWave leadingWave
  rw [he, he, Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two, pow_succ]
  have hC := congrArg Complex.ofReal hh
  dsimp only [c] at hC ⊢
  push_cast at hC ⊢
  linear_combination -hC

/-- Asymptotic replacement of wave products by their leading terms. -/
private lemma tendsto_sphericalWave_product_sub (i j : ℕ) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Tendsto (fun R : ℝ => sphericalWave i (x * R) * sphericalWave j (a * R) -
      leadingWave i (x * R) * leadingWave j (a * R)) atTop (𝓝 0) := by
  have hxt : Tendsto (fun R : ℝ => x * R) atTop atTop := tendsto_id.const_mul_atTop hx
  have hat : Tendsto (fun R : ℝ => a * R) atTop atTop := tendsto_id.const_mul_atTop ha
  have h₁ := (tendsto_sphericalWave_sub_leadingWave i).comp hxt
  have h₂ := (tendsto_sphericalWave_sub_leadingWave j).comp hat
  obtain ⟨C, -, hC⟩ := exists_bound_sphericalWave j
  have hB : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun R : ℝ => sphericalWave j (a * R)) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono
      fun R hR => hC _ (mul_nonneg ha.le hR))
  have hB' : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun R : ℝ => leadingWave i (x * R)) :=
    isBoundedUnder_of ⟨1, fun R => bound_leadingWave i (x * R)⟩
  have ht := (h₁.zero_mul_isBoundedUnder_le hB).add (isBoundedUnder_le_mul_tendsto_zero hB' h₂)
  rw [zero_add] at ht
  exact ht.congr fun R => by dsimp only [Function.comp_apply]; ring

/-- Bound a symmetrized product using individual wave bounds. -/
private lemma crossWave_norm_le {f : ℕ → ℝ → ℂ} {n : ℕ} {u v C : ℝ} (hC : 0 ≤ C)
    (hu : ‖f n u‖ ≤ C) (hu' : ‖f (n + 1) u‖ ≤ C)
    (hv : ‖f n v‖ ≤ C) (hv' : ‖f (n + 1) v‖ ≤ C) :
    ‖crossWave f n u v‖ ≤ 2 * C ^ 2 := by
  unfold crossWave
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  have h₁ := mul_le_mul hu' hv (norm_nonneg _) hC
  have h₂ := mul_le_mul hu hv' (norm_nonneg _) hC
  nlinarith

/-- Continuity of a symmetrized product of continuous waves. -/
private lemma continuous_crossWave {f : ℕ → ℝ → ℂ} (hf : ∀ n : ℕ, Continuous (f n))
    (n : ℕ) (R v : ℝ) : Continuous (fun x : ℝ => crossWave f n (x * R) v) := by
  have h : Continuous (fun x : ℝ => x * R) := continuous_id.mul continuous_const
  exact (((hf (n + 1)).comp h).mul continuous_const).add
    (((hf n).comp h).mul continuous_const)

/-- Continuity of each leading sine wave. -/
private lemma continuous_leadingWave (n : ℕ) : Continuous (leadingWave n) :=
  Complex.continuous_ofReal.comp (Real.continuous_sin.comp
    (continuous_id.sub continuous_const))

/-- Integrated error in replacing adjacent waves by their leading terms. -/
private lemma tendsto_integral_crossWave_sub (n : ℕ) {a : ℝ} (ha : 0 < a)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ),
      (crossWave sphericalWave n (x * R) (a * R) -
        crossWave leadingWave n (x * R) (a * R)) * g x) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_sphericalWave n
  obtain ⟨C₂, _, h₂⟩ := exists_bound_sphericalWave (n + 1)
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun R : ℝ =>
      (crossWave sphericalWave n (x * R) (a * R) - crossWave leadingWave n (x * R) (a * R)) * g x)
      atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have H := ((tendsto_sphericalWave_product_sub (n + 1) n hx ha).add
      (tendsto_sphericalWave_product_sub n (n + 1) hx ha)).mul_const (g x)
    rw [zero_add, zero_mul] at H
    exact H.congr fun R => by unfold crossWave; ring
  have hm (R : ℝ) : AEStronglyMeasurable (fun x : ℝ =>
      (crossWave sphericalWave n (x * R) (a * R) - crossWave leadingWave n (x * R) (a * R)) * g x)
      μ := by
    exact ((continuous_crossWave continuous_sphericalWave n R (a * R)).sub
      (continuous_crossWave continuous_leadingWave n R (a * R))).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂μ,
      ‖(crossWave sphericalWave n (x * R) (a * R) -
        crossWave leadingWave n (x * R) (a * R)) * g x‖ ≤ (2 * C ^ 2 + 2) * ‖g x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hxR := mul_nonneg (le_of_lt (show 0 < x from hx)) hR
    have haR := mul_nonneg ha.le hR
    have hU := crossWave_norm_le hC ((h₁ _ hxR).trans (le_max_left _ _))
      ((h₂ _ hxR).trans (le_max_right _ _)) ((h₁ _ haR).trans (le_max_left _ _))
      ((h₂ _ haR).trans (le_max_right _ _))
    have hV : ‖crossWave leadingWave n (x * R) (a * R)‖ ≤ 2 := by
      simpa only [one_pow, mul_one] using crossWave_norm_le zero_le_one
        (bound_leadingWave n (x * R)) (bound_leadingWave (n + 1) (x * R))
        (bound_leadingWave n (a * R)) (bound_leadingWave (n + 1) (a * R))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hU hV)) (norm_nonneg _)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x => (2 * C ^ 2 + 2) * ‖g x‖) (Eventually.of_forall hm) hbound
    (hg.norm.const_mul _) ht

/-- Oscillatory limit for the symmetrized leading waves. -/
private lemma tendsto_integral_crossWave_leading (n : ℕ) (a : ℝ)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ),
      crossWave leadingWave n (x * R) (a * R) * g x) atTop (𝓝 0) := by
  let k := (Ioi (0 : ℝ)).indicator g
  have hk : Integrable k := hg.integrable_indicator measurableSet_Ioi
  have hT := (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable hk
  have h := (Real.tendsto_integral_mul_sin_atTop hT).const_mul ((-1 : ℂ) ^ (n + 1))
  rw [mul_zero] at h
  refine h.congr fun R => ?_
  let F : ℝ → ℂ := fun x => k (x - a) * (Real.sin (R * x) : ℂ)
  have he := integral_add_right_eq_self (μ := (volume : Measure ℝ)) F a
  change ((-1 : ℂ) ^ (n + 1)) * (∫ x, F x) = _
  rw [← he, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [F]
  rw [add_sub_cancel_right]
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [show k x = g x from indicator_of_mem hx _, indicator_of_mem hx,
      crossWave_leadingWave, show x * R + a * R = R * (x + a) by ring]
    ring
  · rw [show k x = 0 from indicator_of_notMem hx _, indicator_of_notMem hx, zero_mul, mul_zero]

/-- Integrability of the weighted symmetrized wave product. -/
private lemma integrable_crossWave {f : ℕ → ℝ → ℂ} (hf : ∀ n : ℕ, Continuous (f n))
    (n : ℕ) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ j ∈ ({n,n + 1} : Finset ℕ), ∀ x : ℝ, 0 ≤ x → ‖f j x‖ ≤ C) :
    IntegrableOn (fun x => crossWave f n (x * R) (a * R) * g x) (Ioi 0) := by
  refine (hg.norm.const_mul (2 * C ^ 2)).mono' ?_ ?_
  · exact (continuous_crossWave hf n R (a * R)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hxR := mul_nonneg (le_of_lt (show 0 < x from hx)) hR
    have haR := mul_nonneg ha hR
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (crossWave_norm_le hC (h n (by simp) _ hxR) (h (n + 1) (by simp) _ hxR)
        (h n (by simp) _ haR) (h (n + 1) (by simp) _ haR)) (norm_nonneg _)

/-- Oscillatory limit for the symmetrized spherical waves. -/
private lemma tendsto_integral_crossWave_spherical (n : ℕ) {a : ℝ} (ha : 0 < a)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ),
      crossWave sphericalWave n (x * R) (a * R) * g x) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_sphericalWave n
  obtain ⟨C₂, _, h₂⟩ := exists_bound_sphericalWave (n + 1)
  have h₁' : ∀ j ∈ ({n,n + 1} : Finset ℕ), ∀ x : ℝ, 0 ≤ x → ‖sphericalWave j x‖ ≤ max C₁ C₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro j (rfl | rfl) x hx
    · exact (h₁ _ hx).trans (le_max_left _ _)
    · exact (h₂ _ hx).trans (le_max_right _ _)
  have ht := (tendsto_integral_crossWave_sub n ha hg).add
    (tendsto_integral_crossWave_leading n a hg)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hU := integrable_crossWave continuous_sphericalWave n ha.le hR hg
    (hC₁.trans (le_max_left _ _)) h₁'
  have hV' := integrable_crossWave continuous_leadingWave n ha.le hR hg zero_le_one
    (fun j _ x _ => bound_leadingWave j x)
  simp_rw [sub_mul]
  rw [integral_sub hU hV', sub_add_cancel]

/-- Finite integral of two dilated spherical waves of the same order. -/
private def truncatedWaveKernel (n : ℕ) (R x a : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..R, sphericalWave n (x * t) * sphericalWave n (a * t)

/-- Integrability of the weighted truncated wave kernel. -/
private lemma integrable_truncatedWaveKernel (n : ℕ) {a R : ℝ} (ha : 0 ≤ a)
    (hR : 0 ≤ R) {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0)) :
    IntegrableOn (fun x => truncatedWaveKernel n R x a * φ x) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := exists_bound_sphericalWave n
  have hc : StronglyMeasurable (truncatedWaveKernel n R · a) := by
    let F : ℝ × ℝ → ℂ := fun z => sphericalWave n (z.1 * z.2) * sphericalWave n (a * z.2)
    have hF : Continuous F := by
      have h := continuous_sphericalWave n
      unfold F
      fun_prop
    have H := hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 R))
    simpa only [truncatedWaveKernel, intervalIntegral.integral_of_le hR, F] using H
  refine (hφ.norm.const_mul (R * C ^ 2)).mono'
    (hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb (t : ℝ) (ht : t ∈ uIcc (0:ℝ) R) :
      ‖sphericalWave n (x * t) * sphericalWave n (a * t)‖ ≤ C ^ 2 := by
    rw [uIcc_of_le hR] at ht
    rw [norm_mul, sq]
    exact mul_le_mul (h _ (mul_nonneg (le_of_lt (show 0 < x from hx)) ht.1))
      (h _ (mul_nonneg ha ht.1)) (norm_nonneg _) hC
  simpa only [truncatedWaveKernel, sub_zero, abs_of_nonneg hR, mul_comm (C ^ 2) R] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hb t (uIoc_subset_uIcc ht))

/-- Integrability after dividing by a shifted argument. -/
private lemma integrable_div_add (a : ℝ) (ha : 0 < a) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ (Ioi 0)) :
    IntegrableOn (fun x => φ x / (↑(x + a : ℝ) : ℂ)) (Ioi 0) := by
  have hc : Continuous (fun x : ℝ => (↑(x + a : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.add continuous_const)
  have hm : AEStronglyMeasurable (fun x => φ x / (↑(x + a : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
    simp only [div_eq_mul_inv]
    exact hφ.aestronglyMeasurable.mul hc.aestronglyMeasurable.inv₀
  refine (hφ.norm.const_mul a⁻¹).mono' hm ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (by linarith)) (norm_nonneg _)

/-- Limit of the difference of adjacent truncated kernel pairings. -/
private lemma tendsto_integral_truncatedWaveKernel_sub (n : ℕ) {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0)) :
    Tendsto (fun R : ℝ =>
      (∫ x in Ioi (0 : ℝ), truncatedWaveKernel n R x a * φ x) -
        ∫ x in Ioi (0 : ℝ), truncatedWaveKernel (n + 1) R x a * φ x) atTop (𝓝 0) := by
  have ht := tendsto_integral_crossWave_spherical n ha (integrable_div_add a ha hφ)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [← integral_sub (integrable_truncatedWaveKernel n ha.le hR hφ)
    (integrable_truncatedWaveKernel (n + 1) ha.le hR hφ)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have he := integral_sphericalWave_sub n (x := x) (a := a) hR
  have hxa : (↑(x + a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (add_pos (show 0 < x from hx) ha).ne'
  change (↑(x + a : ℝ) : ℂ) * (truncatedWaveKernel n R x a - truncatedWaveKernel (n + 1) R x a) =
    _ at he
  change crossWave sphericalWave n (x * R) (a * R) * (φ x / (↑(x + a : ℝ) : ℂ)) =
    truncatedWaveKernel n R x a * φ x - truncatedWaveKernel (n + 1) R x a * φ x
  unfold crossWave
  rw [← he]
  field_simp [hxa]

/-- The order-zero kernel is a truncated sine product integral. -/
private lemma truncatedWaveKernel_zero (R x a : ℝ) :
    truncatedWaveKernel 0 R x a = ((∫ t in (0:ℝ)..R,
      Real.sin (x * t) * Real.sin (a * t)) : ℝ) := by
  rw [← intervalIntegral.integral_ofReal]
  simp only [truncatedWaveKernel, sphericalWave, SphericalSeries.mul_sphericalJ_zero,
    Complex.ofReal_mul, Complex.ofReal_sin]

/-- Convergence of the sine kernel implies convergence of the spherical Bessel
kernel of every nonnegative integer order, with the normalization of DLMF 1.17.14. -/
theorem tendsto_sphericalBessel_kernel_of_sin {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0))
    {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hbase : Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, Real.sin (x * t) * Real.sin (a * t) : ℝ) * φ x) atTop (𝓝 (φ a))) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 * x * a / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, (t : ℂ) ^ 2 * sphericalJ n (x * t) * sphericalJ n (a * t)) *
        φ x) atTop (𝓝 (φ a)) := by
  suffices H : Tendsto (fun R : ℝ =>
      (2 / π : ℂ) * ∫ x in Ioi (0 : ℝ), truncatedWaveKernel n R x a * φ x)
      atTop (𝓝 (φ a)) by
    refine H.congr fun R => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    have he : truncatedWaveKernel n R x a =
        ((x : ℂ) * (a : ℂ)) * ∫ t in (0:ℝ)..R, (t : ℂ) ^ 2 *
          sphericalJ n (x * t) * sphericalJ n (a * t) := by
      rw [truncatedWaveKernel, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [sphericalWave]
      push_cast
      ring
    rw [he]
    push_cast
    ring
  induction n with
  | zero =>
    refine hbase.congr fun R => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [truncatedWaveKernel_zero]
    push_cast
    ring
  | succ n ih =>
    have h := (tendsto_integral_truncatedWaveKernel_sub n ha hφ).const_mul (2 / π : ℂ)
    rw [mul_zero] at h
    have H := ih.sub h
    rw [sub_zero] at H
    exact H.congr fun R => by ring

end DLMF.Bessel
