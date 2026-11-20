/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elliptic.Basic.Integrals
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Pendulum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The pendulum energy integral

Temme, *Special Functions* (1996), Chapter 12, §12.1.1, pp. 316–318,
synopsis TEM-12-02. The endpoint at the turning angle is integrable for every
strictly subcritical nonzero amplitude. The sine half-angle change of variables
gives TauCeti's complete first-kind integral using Mathlib's monotone substitution.
At modulus one the endpoint is nonintegrable on either side by comparison with
the reciprocal distance to the singular endpoint.
-/

public noncomputable section

open Set MeasureTheory
open scoped Real

namespace DLMF.Elliptic.Real

/-- The sine half-angle substitution removes the ordinary turning-point singularity. -/
private theorem pendulum_energy_kernel_substitution {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < _root_.Real.pi) :
    let f := fun θ : ℝ => (_root_.Real.cos θ - _root_.Real.cos α) ^ (-(1 / 2) : ℝ)
    IntervalIntegrable f volume 0 α ∧
      (∫ θ in (0 : ℝ)..α, f θ) =
        _root_.Real.sqrt 2 * TauCeti.Real.legendreK (_root_.Real.sin (α / 2)) := by
  intro f
  let b := _root_.Real.pi / 2
  have hb : 0 < b := by dsimp only [b]; positivity
  let k := _root_.Real.sin (α / 2)
  have hk0 : 0 < k := _root_.Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hk1 : k < 1 := by
    dsimp only [k]
    rw [← _root_.Real.sin_pi_div_two]
    exact _root_.Real.strictMonoOn_sin
      ⟨by linarith [hb], by linarith⟩ ⟨by linarith [hb], le_rfl⟩ (by linarith)
  let g := fun t => 2 * _root_.Real.arcsin (k * _root_.Real.sin t)
  let D := fun t => 1 - k ^ 2 * _root_.Real.sin t ^ 2
  let g' := fun t => 2 * (k * _root_.Real.cos t) / _root_.Real.sqrt (D t)
  have harg (t : ℝ) : |k * _root_.Real.sin t| < 1 := by
    rw [abs_mul, abs_of_pos hk0]
    exact (mul_le_of_le_one_right hk0.le (_root_.Real.abs_sin_le_one _)).trans_lt hk1
  have hD (t : ℝ) : 0 < D t := by
    have h := abs_lt.mp (harg t)
    dsimp only [D]
    nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] :
      0 < 1 + k * _root_.Real.sin t)]
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have ht := abs_lt.mp (harg t)
    have h := ((_root_.Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne).comp t
      ((_root_.Real.hasDerivAt_sin t).const_mul k)).const_mul 2
    dsimp only [g, g', D]
    convert h using 1
    · funext x
      rfl
    · rw [mul_pow]
      ring
  have hg0 : g 0 = 0 := by
    simp only [g, _root_.Real.sin_zero, mul_zero, _root_.Real.arcsin_zero]
  have hgb : g b = α := by
    dsimp only [g, b, k]
    rw [_root_.Real.sin_pi_div_two, mul_one, _root_.Real.arcsin_sin
      (by linarith [hb]) (by linarith)]
    ring
  have hnonneg (t : ℝ) (ht : t ∈ Ioo (min (0 : ℝ) b) (max (0 : ℝ) b)) : 0 ≤ g' t := by
    rw [min_eq_left hb.le, max_eq_right hb.le] at ht
    have hc : 0 < _root_.Real.cos t := _root_.Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos hb).trans ht.1, ht.2⟩
    dsimp only [g']
    exact div_nonneg (by positivity) (_root_.Real.sqrt_nonneg _)
  have hg : ContinuousOn g (uIcc 0 b) := fun t _ => (hd t).continuousAt.continuousWithinAt
  let w := fun t => _root_.Real.sqrt 2 * (D t) ^ (-(1 / 2) : ℝ)
  have hw : Continuous w := by
    apply continuous_const.mul
    apply Continuous.rpow_const
    · dsimp only [D]
      fun_prop
    · exact fun t => Or.inl (hD t).ne'
  have hprod : ∀ᵐ t ∂volume, t ∈ uIoc 0 b → (f ∘ g) t * g' t = w t := by
    filter_upwards [volume.ae_ne b] with t htb ht
    rw [uIoc_of_le hb.le] at ht
    have hc : 0 < _root_.Real.cos t := _root_.Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos hb).trans ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hsin := _root_.Real.sin_arcsin (abs_lt.mp (harg t)).1.le
      (abs_lt.mp (harg t)).2.le
    have hcos : _root_.Real.cos (g t) - _root_.Real.cos α =
        2 * (k * _root_.Real.cos t) ^ 2 := by
      dsimp only [g]
      have H := _root_.Real.sin_sq_add_cos_sq
        (_root_.Real.arcsin (k * _root_.Real.sin t))
      rw [hsin] at H
      have Hα := _root_.Real.sin_sq_add_cos_sq (α / 2)
      have Hcos : _root_.Real.cos α = 2 * _root_.Real.cos (α / 2) ^ 2 - 1 := by
        rw [← _root_.Real.cos_two_mul, show 2 * (α / 2) = α by ring]
      rw [_root_.Real.cos_two_mul, Hcos]
      dsimp only [k] at H ⊢
      nlinarith only [H, Hα, congrArg (fun x : ℝ => _root_.Real.sin (α / 2) ^ 2 * x)
        (_root_.Real.sin_sq_add_cos_sq t)]
    dsimp only [Function.comp_def, f, g', w]
    rw [hcos, _root_.Real.rpow_neg (by positivity), ← _root_.Real.sqrt_eq_rpow,
      _root_.Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      _root_.Real.sqrt_sq (mul_nonneg hk0.le hc.le),
      _root_.Real.rpow_neg (hD t).le, ← _root_.Real.sqrt_eq_rpow]
    have h2 := _root_.Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hD0 := (_root_.Real.sqrt_pos.mpr (hD t)).ne'
    field_simp
    nlinarith only [h2]
  refine ⟨?_, ?_⟩
  · rw [← hg0, ← hgb]
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hg
      (fun t _ => hd t) hnonneg).mp
    exact (hw.intervalIntegrable 0 b).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hprod.mono fun _ h ht => (h ht).symm))
  · rw [← hg0, ← hgb,
      ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hg (fun t _ => hd t) hnonneg,
      intervalIntegral.integral_congr_ae hprod, TauCeti.Real.legendreK_def,
      TauCeti.Real.legendreF_def, ← intervalIntegral.integral_const_mul, hgb]
    dsimp only [b, w, D, k]
    rw [show (-(1 / 2) : ℝ) = -1 / 2 by ring]

/-- The inverse-square-root energy kernel is integrable through the ordinary turning
point. Temme §12.1.1, synopsis TEM-12-02. -/
theorem intervalIntegrable_pendulum_energy_kernel {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < _root_.Real.pi) :
    IntervalIntegrable (fun θ : ℝ =>
      (_root_.Real.cos θ - _root_.Real.cos α) ^ (-(1 / 2) : ℝ)) volume 0 α := by
  exact (pendulum_energy_kernel_substitution hα0 hαπ).1

/-- The substitution `sin(θ/2)=sin(α/2)sin φ` evaluates the complete quarter-period
energy integral. Temme §12.1.1, synopsis TEM-12-02. -/
theorem integral_pendulum_energy_eq_completeEllipticK {α : ℝ}
    (hα0 : 0 < α) (hαπ : α < _root_.Real.pi) :
    (∫ θ : ℝ in (0 : ℝ)..α,
      (_root_.Real.cos θ - _root_.Real.cos α) ^ (-(1 / 2) : ℝ)) =
        _root_.Real.sqrt 2 * TauCeti.Real.legendreK (_root_.Real.sin (α / 2)) := by
  exact (pendulum_energy_kernel_substitution hα0 hαπ).2

/-- The modulus-one first-kind integral is not a finite interval integral when its
path reaches either first singular endpoint. Its totalized integral value is not used
as an infinite period. Temme (12.15)–(12.20), synopsis TEM-12-06. -/
theorem not_intervalIntegrable_ellipticF_one {φ : ℝ}
    (hφ : _root_.Real.pi / 2 ≤ |φ|) :
    ¬ IntervalIntegrable (fun θ : ℝ =>
      (1 - _root_.Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ)) volume 0 φ := by
  let f := fun θ : ℝ => (1 - _root_.Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ)
  let b := _root_.Real.pi / 2
  have hb : 0 < b := by dsimp only [b]; positivity
  have hnot : ¬ IntervalIntegrable f volume 0 b := by
    intro hi
    have hI : IntegrableOn f (Ioo 0 b) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at hi
      exact hi.mono_set Ioo_subset_Ioc_self
    have hmeas : Measurable (fun θ : ℝ => (b - θ)⁻¹) :=
      (measurable_const.sub measurable_id).inv
    have hsmall : IntegrableOn (fun θ : ℝ => (b - θ)⁻¹) (Ioo 0 b) := by
      apply hI.mono' hmeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hc : 0 < _root_.Real.cos θ := _root_.Real.cos_pos_of_mem_Ioo
        ⟨(neg_neg_of_pos hb).trans hθ.1, hθ.2⟩
      have hcl : _root_.Real.cos θ ≤ b - θ := by
        have H := _root_.Real.abs_cos_sub_cos_le θ b
        rw [show _root_.Real.cos b = 0 from _root_.Real.cos_pi_div_two, sub_zero,
          abs_of_pos hc, abs_of_neg (sub_neg.mpr hθ.2)] at H
        linarith only [H]
      have he : 1 - _root_.Real.sin θ ^ 2 = _root_.Real.cos θ ^ 2 := by
        linarith only [_root_.Real.sin_sq_add_cos_sq θ]
      dsimp only [f]
      rw [he, _root_.Real.rpow_neg (sq_nonneg _), ← _root_.Real.sqrt_eq_rpow,
        _root_.Real.sqrt_sq hc.le, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le))]
      exact (inv_le_inv₀ (sub_pos.mpr hθ.2) hc).mpr hcl
    have hcomp : IntervalIntegrable (fun θ : ℝ => (b - θ)⁻¹) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hsmall
    have hcomp' : IntervalIntegrable (fun θ : ℝ => (b - θ)⁻¹) volume b 0 := hcomp.symm
    have htrans := hcomp'.comp_sub_left b
    have htrans' : IntervalIntegrable (fun θ : ℝ => θ⁻¹) volume 0 b := by
      simpa only [sub_sub_cancel, sub_self, sub_zero] using htrans
    rcases intervalIntegrable_inv_iff.mp htrans' with heq | hnm
    · exact hb.ne' heq.symm
    · exact hnm left_mem_uIcc
  intro h
  have hf_even (θ : ℝ) : f (-θ) = f θ := by
    simp only [f, _root_.Real.sin_neg, neg_sq]
  suffices hz : IntervalIntegrable f volume 0 |φ| by
    exact hnot (hz.mono_set (by
      rw [uIcc_of_le hb.le, uIcc_of_le (abs_nonneg φ)]
      exact Icc_subset_Icc_right hφ))
  rcases le_or_gt 0 φ with hφ0 | hφ0
  · rwa [abs_of_nonneg hφ0]
  · have h' : IntervalIntegrable f volume 0 φ := h
    rw [abs_of_neg hφ0]
    simpa only [zero_sub, neg_zero, hf_even] using h'.comp_sub_left 0

end DLMF.Elliptic.Real
