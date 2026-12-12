/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Integrals.FerrersGreen
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.Singularities
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Complex.Liouville
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Legendre.Integrals.ParameterBounds

/-!
# Diagonal Ferrers integrals

This file evaluates the integrals over `(-1, 1)` of products of Ferrers functions of order zero
(DLMF 14.17.11–14.17.15) and the integral of `𝖯^m_l 𝖰^m_n` for integer parameters
(DLMF 14.17.16). The diagonal integrals 14.17.11, 13, 15 follow from the off-diagonal ones by
dominated convergence, using the parameter-uniform bounds `𝖯_λ, 𝖰_λ = O((1-x²)^{-1/4})` and the
integral 14.17.10 of `DLMF.Legendre.Integrals.ParameterBounds`. Helper names live in the
namespace `FerrersGreen`.

## Main results

* `integral_ferrersP_sq`: DLMF 14.17.11.

* `integral_ferrersQ_mul_ferrersQ`, `integral_ferrersQ_sq`: DLMF 14.17.12, 14.17.13.
* `integral_ferrersP_mul_ferrersQ_of_ne`, `integral_ferrersP_mul_ferrersQ_self`: DLMF 14.17.14,
  14.17.15.
* `FerrersGreen.green_mu`, `FerrersGreen.integral_green_of_boundaryForm`: Green's identity for two
  solutions of
  the same order.
* `ferrersPQ_nat_integral`: DLMF 14.17.16.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.17.11: for `ν ≠ -1/2`, `ν ∉ {-1,-2,…}`, `∫_{-1}^{1} (𝖯_ν(x))² dx = (π² - 2 sin²(νπ)
ψ'(ν+1))/(π² (ν+1/2))`. -/
@[dlmf 14.17.E11]
theorem integral_ferrersP_sq (ν : ℂ) (hν : ν ≠ -1/2) (hr : LegendreQRegular ν 0) :
    (∫ x : ℝ in -1..1, (ferrersP ν 0 x)^2)=(π^2-2*(sin (ν*π))^2*deriv digamma
        (ν+1))/(π^2*(ν+1/2)) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2ν : 2*ν+1 ≠ 0 := fun h => hν (by linear_combination h/2)
  have hν1 := DegreeDerivative.add_one_ne_neg_nat hr
  -- the off-diagonal formula near `ν`
  set N : ℂ → ℂ := fun lam =>
      2*sin (ν*π)*sin (lam*π)*(digamma (ν+1)-digamma (lam+1))+π*sin ((lam-ν)*π)
  have hψ := (DLMF.Gamma.differentiableAt_digamma hν1).hasDerivAt
  have hψ' : HasDerivAt (fun lam : ℂ => digamma (lam+1)) (deriv digamma (ν+1)) ν := by
    have := hψ.comp ν ((hasDerivAt_id' ν).add_const 1)
    rw [mul_one] at this; exact this
  have hN : HasDerivAt N (2*sin (ν*π)*(cos (ν*π)*(1*π)*(digamma (ν+1)-digamma (ν+1)) +
      sin (ν*π)*(-deriv digamma (ν+1))) + π*(cos ((ν-ν)*π)*(1*π))) ν := by
    have hs := ((hasDerivAt_id' ν).mul_const (π:ℂ)).csin
    have hs2 := (((hasDerivAt_id' ν).sub_const ν).mul_const (π:ℂ)).csin
    have := ((hs.mul ((hasDerivAt_const ν (digamma (ν+1))).sub hψ')).const_mul (2*sin (ν*π))).add
      (hs2.const_mul (π:ℂ))
    simp only [Pi.mul_apply, Pi.sub_apply] at this
    convert this using 1
    · funext lam; simp only [N, Pi.add_apply]; ring
    · ring
  have hN0 : N ν = 0 := by simp [N]
  have hsl := hasDerivAt_iff_tendsto_slope.mp hN
  have hden : Tendsto (fun lam : ℂ => 2/(π^2*(lam+ν+1))) (𝓝[≠] ν) (𝓝 (2/(π^2*(ν+ν+1)))) := by
    refine ((continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).add
      continuousAt_const)) ?_).tendsto).mono_left nhdsWithin_le_nhds
    exact mul_ne_zero (pow_ne_zero 2 hπ)
        (by show ν + ν + 1 ≠ 0; rw [show ν+ν+1 = 2*ν+1 by ring]; exact h2ν)
  have hR := hsl.mul hden
  -- eventually the off-diagonal identity holds
  have hreg : ∀ᶠ lam in 𝓝 ν, LegendreQRegular lam 0 := by
    have o : IsOpen {lam : ℂ | (Gamma (lam+0+1))⁻¹ ≠ 0} :=
      isOpen_ne_fun (continuous_recip_Gamma.comp (by fun_prop)) continuous_const
    filter_upwards [o.mem_nhds (by simpa using inv_ne_zero (Gamma_ne_zero hν1))] with lam h
    exact DegreeDerivative.regular_of_recip h
  have hne : ∀ᶠ lam in 𝓝 ν, lam ≠ -ν-1 :=
    continuousAt_id.eventually_ne (show ν ≠ -ν-1 from fun h => h2ν (by linear_combination h))
  have heq : (fun lam : ℂ => ∫ x : ℝ in -1..1, ferrersP ν 0 x * ferrersP lam 0 x) =ᶠ[𝓝[≠] ν]
      fun lam => slope N ν lam * (2/(π^2*(lam+ν+1))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hreg, nhdsWithin_le_nhds hne]
      with lam (h0 : lam ≠ ν) hl h1
    rw [integral_ferrersP_mul_ferrersP ν lam h0 h1 hr hl, slope_def_field, hN0, sub_zero]
    have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr h0
    have hd2 : lam + ν + 1 ≠ 0 := fun h => h1 (by linear_combination h)
    simp only [N]
    field_simp
  have hu := tendsto_nhds_unique
      (((UniformBound.tendsto_PP ν).mono_left nhdsWithin_le_nhds).congr' heq) hR
  simp only [pow_two]
  rw [hu]
  have h3 : ν + 1/2 ≠ 0 := fun h => h2ν (by linear_combination 2*h)
  rw [show ν+ν+1 = 2*(ν+1/2) by ring, sub_self, sub_self, zero_mul, Complex.cos_zero]
  generalize ν + 1/2 = u at h3 ⊢
  field_simp
  ring

/-- DLMF 14.17.12: for `λ ≠ ν`, `λ ≠ -ν-1` and `ν, λ ∉ {-1,-2,…}`, `∫_{-1}^{1} 𝖰_ν(x) 𝖰_λ(x) dx =
((ψ(ν+1) - ψ(λ+1))(1 + cos(νπ) cos(λπ)) + (π/2) sin((λ-ν)π))/((λ-ν)(λ+ν+1))`. -/
@[dlmf 14.17.E12]
theorem integral_ferrersQ_mul_ferrersQ (ν : ℂ) (lam : ℂ) (h0 : lam ≠ ν) (h1 : lam ≠ -ν-1)
    (hν : LegendreQRegular ν 0) (hlam : LegendreQRegular lam 0) :
    (∫ x : ℝ in -1..1, ferrersQ ν 0 x*ferrersQ lam 0
        x)=((digamma (ν+1)-digamma (lam+1))*(1+cos (ν*π)*cos (lam*π))+π/2*sin
        ((lam-ν)*π))/((lam-ν)*(lam+ν+1)) := by
  have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr h0
  have hd2 : lam + ν + 1 ≠ 0 := fun h => h1 (by linear_combination h)
  have hc : ν*(ν+1) - lam*(lam+1) ≠ 0 := by
    rw [show ν*(ν+1) - lam*(lam+1) = -((lam-ν)*(lam+ν+1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hd1 hd2)
  rw [FerrersGreen.integral_QQ hν hlam hc, show ν*(ν+1) - lam*(lam+1) =
      -((lam-ν)*(lam+ν+1)) by ring,
    show (lam-ν)*π = lam*π - ν*π by ring, sin_sub]
  unfold FerrersGreen.constNeg FerrersGreen.constPos
  field_simp
  ring

/-- DLMF 14.17.13: for `ν ≠ -1/2`, `ν ∉ {-1,-2,…}`, `∫_{-1}^{1} (𝖰_ν(x))² dx = (π²/2 - (1 +
cos²(νπ)) ψ'(ν+1))/(2ν+1)`. -/
@[dlmf 14.17.E13]
theorem integral_ferrersQ_sq (ν : ℂ) (hν : ν ≠ -1/2) (hr : LegendreQRegular ν 0) :
    (∫ x : ℝ in -1..1, (ferrersQ ν 0 x)^2)=(π^2-2*(1+(cos (ν*π))^2)*deriv digamma
        (ν+1))/(2*(2*ν+1)) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2ν : 2*ν+1 ≠ 0 := fun h => hν (by linear_combination h/2)
  have hν1 := DegreeDerivative.add_one_ne_neg_nat hr
  obtain ⟨r, hr0, M, hM⟩ := UniformBound.exists_bound_ferrersQ hr
  have hnear : ∀ᶠ lam in 𝓝 ν, ‖lam - ν‖ ≤ r := by
    filter_upwards [Metric.closedBall_mem_nhds ν hr0] with lam hl
    rwa [Metric.mem_closedBall, dist_eq_norm] at hl
  have hlimI := UniformBound.tendsto_integral (F := fun lam x => ferrersQ lam 0 x)
      (f := ferrersQ ν 0)
    (FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution ν 0))
    ((hM ν (by simp; linarith)).2)
    (fun lam => FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution lam 0))
    (by filter_upwards [hnear] with lam hl using (hM lam hl).2)
    (fun x hx => continuousAt_ferrersQ_degree hr hx)
  set N : ℂ → ℂ := fun lam =>
      (digamma (ν+1)-digamma (lam+1))*(1+cos (ν*π)*cos (lam*π))+π/2*sin ((lam-ν)*π)
  have hψ := (DLMF.Gamma.differentiableAt_digamma hν1).hasDerivAt
  have hψ' : HasDerivAt (fun lam : ℂ => digamma (lam+1)) (deriv digamma (ν+1)) ν := by
    have := hψ.comp ν ((hasDerivAt_id' ν).add_const 1)
    rw [mul_one] at this; exact this
  have hN : HasDerivAt N ((0 - deriv digamma (ν+1)) * (1+cos (ν*π)*cos (ν*π)) +
      (digamma (ν+1)-digamma (ν+1)) * (cos (ν*π) * (-sin (ν*π) * (1*π))) +
      π/2*(cos ((ν-ν)*π)*(1*π))) ν := by
    have hc := ((hasDerivAt_id' ν).mul_const (π:ℂ)).ccos
    have hs2 := (((hasDerivAt_id' ν).sub_const ν).mul_const (π:ℂ)).csin
    have := (((hasDerivAt_const ν (digamma (ν+1))).sub hψ').mul
      ((hasDerivAt_const ν (1:ℂ)).add (hc.const_mul (cos (ν*π))))).add (hs2.const_mul ((π:ℂ)/2))
    simp only [Pi.sub_apply, zero_add] at this
    convert this using 1
  have hN0 : N ν = 0 := by simp [N]
  have hsl := hasDerivAt_iff_tendsto_slope.mp hN
  have hden : Tendsto (fun lam : ℂ => 1/(lam+ν+1)) (𝓝[≠] ν) (𝓝 (1/(ν+ν+1))) := by
    refine ((continuousAt_const.div ((continuousAt_id.add continuousAt_const).add
      continuousAt_const) ?_).tendsto).mono_left nhdsWithin_le_nhds
    show ν + ν + 1 ≠ 0; rw [show ν+ν+1 = 2*ν+1 by ring]; exact h2ν
  have hR := hsl.mul hden
  have hne : ∀ᶠ lam in 𝓝 ν, lam ≠ -ν-1 :=
    continuousAt_id.eventually_ne (show ν ≠ -ν-1 from fun h => h2ν (by linear_combination h))
  have heq : (fun lam : ℂ => ∫ x : ℝ in -1..1, ferrersQ ν 0 x * ferrersQ lam 0 x) =ᶠ[𝓝[≠] ν]
      fun lam => slope N ν lam * (1/(lam+ν+1)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear, nhdsWithin_le_nhds hne]
      with lam (h0 : lam ≠ ν) hl h1
    rw [integral_ferrersQ_mul_ferrersQ ν lam h0 h1 hr (hM lam hl).1, slope_def_field, hN0, sub_zero]
    have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr h0
    have hd2 : lam + ν + 1 ≠ 0 := fun h => h1 (by linear_combination h)
    simp only [N]
    field_simp
  have hu := tendsto_nhds_unique (((hlimI).mono_left nhdsWithin_le_nhds).congr' heq) hR
  simp only [pow_two]
  rw [hu]
  have h3 : ν + 1/2 ≠ 0 := fun h => h2ν (by linear_combination 2*h)
  rw [show ν+ν+1 = 2*(ν+1/2) by ring, show 2*ν+1 = 2*(ν+1/2) by ring]
  simp only [sub_self, zero_mul, Complex.cos_zero, add_zero, one_mul]
  generalize ν + 1/2 = u at h3 ⊢
  field_simp
  ring

/-- DLMF 14.17.14: for `Re ν > 0`, `Re λ > 0` and `λ ≠ ν`, `∫_{-1}^{1} 𝖯_ν(x) 𝖰_λ(x) dx = (2 sin(νπ)
cos(λπ)(ψ(ν+1) - ψ(λ+1)) + π cos((λ-ν)π) - π)/(π (λ-ν)(λ+ν+1))`. -/
@[dlmf 14.17.E14]
theorem integral_ferrersP_mul_ferrersQ_of_ne (ν : ℂ) (lam : ℂ) (hν : 0 < ν.re) (hlam : 0 < lam.re)
    (hne : lam ≠ ν) :
    (∫ x : ℝ in -1..1, ferrersP ν 0 x*ferrersQ lam 0 x)=(2*sin (ν*π)*cos
        (lam*π)*(digamma (ν+1)-digamma (lam+1))+π*cos ((lam-ν)*π)-π)/(π*(lam-ν)*(lam+ν+1)) := by
  have hrν := FerrersGreen.regular_of_re_pos hν
  have hrl := FerrersGreen.regular_of_re_pos hlam
  have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr hne
  have hd2 : lam + ν + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hc : ν*(ν+1) - lam*(lam+1) ≠ 0 := by
    rw [show ν*(ν+1) - lam*(lam+1) = -((lam-ν)*(lam+ν+1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hd1 hd2)
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hK : BoundaryAsymptotics.zeroBalancedConst (ν+1) (-ν) = -sin (ν*π)/π := by
    rw [eq_div_iff hpi, mul_comm, FerrersGreen.logCoeff_eq ν, mul_comm]
  rw [FerrersGreen.integral_ferrersP_mul_ferrersQ hrl hc, show ν*(ν+1) - lam*(lam+1) =
    -((lam-ν)*(lam+ν+1)) by ring,
    show (lam-ν)*π = lam*π - ν*π by ring, cos_sub]
  unfold FerrersGreen.constNeg FerrersGreen.constPos FerrersGreen.constTerm FerrersGreen.logCoeff
  rw [FerrersGreen.logCoeffDeriv_eq (DegreeDerivative.add_one_ne_neg_nat hrν), hK,
      show (π:ℂ)*ν = ν*π by ring]
  field_simp
  ring

/-- DLMF 14.17.15: for `Re ν > 0`, `∫_{-1}^{1} 𝖯_ν(x) 𝖰_ν(x) dx = -sin(2νπ) ψ'(ν+1)/(π (2ν+1))`. -/
@[dlmf 14.17.E15]
theorem integral_ferrersP_mul_ferrersQ_self (ν : ℂ) (hν : 0 < ν.re) :
    (∫ x : ℝ in -1..1, ferrersP ν 0 x*ferrersQ ν 0 x)=-sin (2*ν*π)*deriv digamma
        (ν+1)/(π*(2*ν+1)) := by
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr := FerrersGreen.regular_of_re_pos hν
  have h2ν : 2*ν+1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hν1 := DegreeDerivative.add_one_ne_neg_nat hr
  obtain ⟨r, hr0, M, hM⟩ := UniformBound.exists_bound_ferrersQ hr
  obtain ⟨MP, hMP⟩ := UniformBound.exists_bound_ferrersP ‖ν‖
  have hnear : ∀ᶠ lam in 𝓝 ν, ‖lam - ν‖ ≤ r := by
    filter_upwards [Metric.closedBall_mem_nhds ν hr0] with lam hl
    rwa [Metric.mem_closedBall, dist_eq_norm] at hl
  have hlimI := UniformBound.tendsto_integral (F := fun lam x => ferrersQ lam 0 x)
      (f := ferrersP ν 0)
    (FerrersGreen.continuousOn_ferrersP ν) (hMP ν le_rfl)
    (fun lam => FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution lam 0))
    (by filter_upwards [hnear] with lam hl using (hM lam hl).2)
    (fun x hx => continuousAt_ferrersQ_degree hr hx)
  set N : ℂ → ℂ := fun lam =>
      2*sin (ν*π)*cos (lam*π)*(digamma (ν+1)-digamma (lam+1))+π*cos ((lam-ν)*π)-π
  have hψ := (DLMF.Gamma.differentiableAt_digamma hν1).hasDerivAt
  have hψ' : HasDerivAt (fun lam : ℂ => digamma (lam+1)) (deriv digamma (ν+1)) ν := by
    have := hψ.comp ν ((hasDerivAt_id' ν).add_const 1)
    rw [mul_one] at this; exact this
  have hN : HasDerivAt N (2*sin (ν*π)*(-sin (ν*π)*(1*π)*(digamma (ν+1)-digamma (ν+1)) +
      cos (ν*π)*(0-deriv digamma (ν+1))) + π*(-sin ((ν-ν)*π)*(1*π))) ν := by
    have hc := ((hasDerivAt_id' ν).mul_const (π:ℂ)).ccos
    have hc2 := (((hasDerivAt_id' ν).sub_const ν).mul_const (π:ℂ)).ccos
    have := (((hc.mul ((hasDerivAt_const ν (digamma (ν+1))).sub hψ')).const_mul (2*sin (ν*π))).add
      (hc2.const_mul (π:ℂ))).sub_const (π:ℂ)
    simp only [Pi.mul_apply, Pi.sub_apply] at this
    convert this using 1
    funext lam; simp only [N, Pi.add_apply]; ring
  have hN0 : N ν = 0 := by simp [N]
  have hsl := hasDerivAt_iff_tendsto_slope.mp hN
  have hden : Tendsto (fun lam : ℂ => 1/(π*(lam+ν+1))) (𝓝[≠] ν) (𝓝 (1/(π*(ν+ν+1)))) := by
    refine ((continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).add
      continuousAt_const)) ?_).tendsto).mono_left nhdsWithin_le_nhds
    exact mul_ne_zero hπ (by show ν + ν + 1 ≠ 0; rw [show ν+ν+1 = 2*ν+1 by ring]; exact h2ν)
  have hR := hsl.mul hden
  have hre : ∀ᶠ lam in 𝓝 ν, 0 < lam.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hν)
  have heq : (fun lam : ℂ => ∫ x : ℝ in -1..1, ferrersP ν 0 x * ferrersQ lam 0 x) =ᶠ[𝓝[≠] ν]
      fun lam => slope N ν lam * (1/(π*(lam+ν+1))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hre] with lam (h0 : lam ≠ ν) hl
    rw [integral_ferrersP_mul_ferrersQ_of_ne ν lam hν hl h0, slope_def_field, hN0, sub_zero]
    have hd1 : lam - ν ≠ 0 := sub_ne_zero.mpr h0
    have hd2 : lam + ν + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    simp only [N]
    field_simp
  have hu := tendsto_nhds_unique (((hlimI).mono_left nhdsWithin_le_nhds).congr' heq) hR
  rw [hu, show 2*ν*π = 2*(ν*π) by ring, Complex.sin_two_mul, sub_self, sub_self, zero_mul,
    Complex.sin_zero, neg_zero, zero_mul, mul_zero, zero_add, mul_zero, add_zero,
    show ν+ν+1 = 2*ν+1 by ring]
  field_simp
  ring

/-- Green's identity for two Legendre solutions of the same order `μ`. -/
theorem FerrersGreen.green_mu {ν lam μ : ℂ} {f g : ℝ → ℂ} (hf : IsFerrersSolution ν μ f)
    (hg : IsFerrersSolution lam μ g) {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1-(y:ℂ)^2)*(f y*deriv g y-g y*deriv f y))
      ((ν*(ν+1) - lam*(lam+1)) * (f y * g y)) y := by
  obtain ⟨hf1, f2, hf2, ef⟩ := hf y hy
  obtain ⟨hg1, g2, hg2, eg⟩ := hg y hy
  have hsq : HasDerivAt (fun y : ℝ => 1-(y:ℂ)^2) (-(2*(y:ℂ))) y := by
    have := ((hasDerivAt_id y).ofReal_comp.pow 2).const_sub 1
    simpa using this
  refine (hsq.mul ((hf1.hasDerivAt.mul hg2).sub (hg1.hasDerivAt.mul hf2))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination (f y)*eg-(g y)*ef

/-- Green's identity on `[-1,1]` for two solutions of the same order, in terms of the limits of a
function `B` equal to the boundary form `(1-x²)(f g' - g f')` on `(-1,1)`. -/
theorem FerrersGreen.integral_green_of_boundaryForm {f g B : ℝ → ℂ} {ν lam μ Bm Bp : ℂ}
    (hf : IsFerrersSolution ν μ f) (hg : IsFerrersSolution lam μ g)
    (hB : ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*(f x*deriv g x - g x*deriv f x) = B x)
    (hint : IntervalIntegrable (fun x => f x * g x) volume (-1) 1)
    (hm : Tendsto B (𝓝[>] (-1)) (𝓝 Bm)) (hp : Tendsto B (𝓝[<] 1) (𝓝 Bp))
    (hc : ν*(ν+1) - lam*(lam+1) ≠ 0) :
    (∫ x : ℝ in -1..1, f x * g x) = (Bp - Bm) / (ν*(ν+1) - lam*(lam+1)) := by
  set F : ℝ → ℂ := fun y => (1-(y:ℂ)^2)*(f y*deriv g y - g y*deriv f y) with hF
  have hd : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt F ((ν*(ν+1) - lam*(lam+1)) * (f y * g y)) y :=
    fun y hy => FerrersGreen.green_mu hf hg hy
  have hint' := hint.const_mul (ν*(ν+1) - lam*(lam+1))
  have ha := hm.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with y hy using (hB y hy).symm)
  have hb := hp.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with y hy using (hB y hy).symm)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hd hint' ha hb
  rw [intervalIntegral.integral_const_mul] at hI
  rw [eq_div_iff hc, ← hI]; ring

/-- A solution of the associated Legendre equation is continuous on `(-1,1)`. -/
theorem FerrersGreen.continuousOn_of_solution' {α μ : ℂ} {f : ℝ → ℂ}
    (hf : IsFerrersSolution α μ f) :
    ContinuousOn f (Ioo (-1) 1) :=
  fun y hy => (hf y hy).1.continuousAt.continuousWithinAt

/-- `(k+1)_j · k! = (k+j)!`. -/
theorem FerrersGreen.pochhammer_nat (k j : ℕ) : pochhammer ((k:ℂ)+1) j * (k.factorial : ℂ) =
    ((k+j).factorial : ℂ) := by
  induction j with
  | zero => simp [pochhammer_zero]
  | succ j ih =>
    rw [pochhammer_succ, mul_right_comm, ih, show k + (j+1) = (k+j)+1 by ring, Nat.factorial_succ]
    push_cast; ring

/-- `𝖯^m_k 𝖰^m_j → (k+m)!/((k-m)! 2m)` as `x → 1⁻`, for `1 ≤ m ≤ k`. -/
theorem FerrersGreen.tendsto_ferrersP_mul_ferrersQ_one {k j m : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    Tendsto (fun x : ℝ => ferrersP k m x * ferrersQ j m x) (𝓝[<] (1:ℝ))
      (𝓝 (((k+m).factorial : ℂ) / ((k-m).factorial * (2*m)))) := by
  have hp : pochhammer ((k:ℂ)-m+1) (2*m) ≠ 0 := by
    have := FerrersGreen.pochhammer_nat (k-m) (2*m)
    rw [show ((k-m:ℕ):ℂ) = (k:ℂ) - m by push_cast [hk]; ring] at this
    intro h; rw [h, zero_mul] at this
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) this.symm
  have h1 := ferrersP_nat_order_isEquivalent_nhdsLT_one (k:ℂ) m hp
  have hreg : LegendreQRegular (j:ℂ) (m:ℂ) := fun n hn => by
    have := congrArg Complex.re hn; simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hμ : 0 < ((m:ℂ)).re := by simp; exact_mod_cast hm
  have hh : ∀ n : ℕ, (m:ℂ) ≠ n+1/2 := fun n hn => by
    have := congrArg Complex.re hn; simp at this
    have h2 : (2:ℝ)*m = 2*n+1 := by linarith
    have h3 : (2*m : ℕ) = 2*n+1 := by exact_mod_cast h2
    omega
  have h2 := ferrersQ_isEquivalent_nhdsLT_one (j:ℂ) (m:ℂ) hreg hμ hh
  have h3 := h1.mul h2
  set c : ℂ := (-1)^m*pochhammer ((k:ℂ)-m+1) (2*m)/(m.factorial:ℂ) * (1/2*cos ((m:ℂ)*π)*Gamma m)
    with hc
  have h4 : (fun x : ℝ =>
      (-1)^m*pochhammer ((k:ℂ)-m+1) (2*m)/(m.factorial:ℂ)*((1-x)/2:ℂ)^((m:ℂ)/2) *
      (1/2*cos ((m:ℂ)*π)*Gamma m*(2/(1-x):ℂ)^((m:ℂ)/2))) =ᶠ[𝓝[<] (1:ℝ)] (fun _ => c) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    have h1x : (0:ℝ) < 1 - x := by linarith
    have e : ((1-x)/2:ℂ)^((m:ℂ)/2) * (2/(1-x):ℂ)^((m:ℂ)/2) = 1 := by
      rw [show ((1-x)/2:ℂ) = (((1-x)/2:ℝ):ℂ) by push_cast; ring,
        show (2/(1-x):ℂ) = ((2/(1-x):ℝ):ℂ) by push_cast; ring,
        ← mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← ofReal_mul,
        show (1-x)/2*(2/(1-x)) = 1 by field_simp]
      simp
    rw [hc]
    linear_combination ((-1)^m*pochhammer ((k:ℂ)-m+1) (2*m)/(m.factorial:ℂ) *
      (1/2*cos ((m:ℂ)*π)*Gamma m)) * e
  have h5 := (h3.congr_right h4).symm.tendsto_nhds (tendsto_const_nhds (x := c))
  convert h5 using 2
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  have hpn := FerrersGreen.pochhammer_nat (k-(m'+1)) (2*(m'+1))
  rw [show ((k-(m'+1):ℕ):ℂ) = (k:ℂ) - ((m'+1:ℕ):ℂ) by push_cast [hk]; ring,
    show k-(m'+1)+2*(m'+1) = k+(m'+1) by omega] at hpn
  have hcos : cos (((m'+1:ℕ):ℂ)*π) = (-1)^(m'+1) := by
    rw [show (((m'+1:ℕ):ℂ)*π) = ((((m'+1:ℕ):ℝ)*π : ℝ):ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast; ring
  have hG : Gamma ((m'+1:ℕ):ℂ) = (m'.factorial : ℂ) := by
    rw [show ((m'+1:ℕ):ℂ) = (m':ℂ)+1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]
  have hsq : ((-1:ℂ)^(m'+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hf0 : ((k-(m'+1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : ((m':ℂ)+1) ≠ 0 := by norm_cast
  have hmf : (m'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hc, hcos, hG, ← hpn, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (-pochhammer ((k:ℂ)-((m':ℂ)+1)+1) (2*(m'+1))) * hsq

/-- `𝖯^m_k 𝖰^m_j → (-1)^{k+j+1} (k+m)!/((k-m)! 2m)` as `x → -1⁺`, for `1 ≤ m ≤ k`. -/
theorem FerrersGreen.tendsto_PQ_neg_one {k j m : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    Tendsto (fun x : ℝ => ferrersP k m x * ferrersQ j m x) (𝓝[>] (-1:ℝ))
      (𝓝 ((-1)^(k+j+1) * (((k+m).factorial : ℂ) / ((k-m).factorial * (2*m))))) := by
  have h := ((FerrersGreen.tendsto_ferrersP_mul_ferrersQ_one (j := j) hm hk).comp
      FerrersGreen.tendsto_neg_left).const_mul
    ((-1:ℂ)^(k+j+1))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have hx' : -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hP := ferrersP_neg_of_add_eq_nat (ν := (k:ℂ)) (μ := (m:ℂ)) (N := k+m)
      (by push_cast; ring) hx'
  have hQ := ferrersQ_neg_of_add_eq_nat (ν := (j:ℂ)) (μ := (m:ℂ)) (N := j+m)
      (by push_cast; ring) (-x)
  rw [neg_neg] at hP hQ
  simp only [Function.comp_apply]
  rw [hP, hQ]
  have : ((-1:ℂ)^(k+m) * (-1)^(j+m+1)) = (-1)^(k+j+1) := by
    rw [← pow_add, show k+m+(j+m+1) = (k+j+1) + 2*m by ring, pow_add, pow_mul]; norm_num
  linear_combination -(ferrersP (k:ℂ) (m:ℂ) (-x) * ferrersQ (j:ℂ) (m:ℂ) (-x)) * this

/-- A function continuous on `(-1,1)` with finite limits at both ends is integrable on `[-1,1]`. -/
theorem FerrersGreen.intervalIntegrable_of_tendsto {h : ℝ → ℂ}
    (hc : ContinuousOn h (Ioo (-1) 1)) {a b : ℂ}
    (ha : Tendsto h (𝓝[>] (-1:ℝ)) (𝓝 a)) (hb : Tendsto h (𝓝[<] (1:ℝ)) (𝓝 b)) :
    IntervalIntegrable h volume (-1) 1 := by
  obtain ⟨M, hM⟩ := FerrersGreen.bound hc ((ha.isBigO_one ℝ).trans FerrersGreen.one_isBigO_left)
    ((hb.isBigO_one ℝ).trans FerrersGreen.one_isBigO_right)
  have h1 : ∀ x ∈ Ioo (-1:ℝ) 1, ‖(fun _ : ℝ => (1:ℂ)) x‖ ≤ 1 *
      FerrersGreen.weight x := fun x hx => by
    simp only [norm_one, one_mul]; exact FerrersGreen.weight_one_le hx
  have := FerrersGreen.intervalIntegrable_mul hc continuousOn_const hM h1
  simpa using this

/-- DLMF 14.17.16 for positive order. -/
theorem FerrersGreen.integral_ferrersP_mul_ferrersQ_natCast (l m n : ℕ) (hm : 0 < m) (h : l ≠ n)
    (hl : m ≤ l) :
    (∫ x : ℝ in -1..1, ferrersP l m x*ferrersQ n m x) =
      (1-(-1)^(l+n))*((l+m).factorial:ℂ)/(((l:ℂ)-n)*(l+n+1:ℂ)*(l-m).factorial) := by
  have hreg : ∀ j : ℕ, LegendreQRegular (j:ℂ) (m:ℂ) := fun j n hn => by
    have := congrArg Complex.re hn; simp at this
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  set c : ℕ → ℂ := fun k => ((k+m).factorial : ℂ) / ((k-m).factorial * (2*m)) with hcdef
  set B : ℝ → ℂ := fun x => (m-n-1:ℂ)*(ferrersP l m x * ferrersQ (n+1:ℕ) m x) +
    (n+1:ℂ)*x*(ferrersP l m x * ferrersQ n m x) -
    (m-l-1:ℂ)*(ferrersP (l+1:ℕ) m x * ferrersQ n m x) -
    (l+1:ℂ)*x*(ferrersP l m x * ferrersQ n m x) with hB
  have hBeq : ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*(ferrersP l m x*deriv (ferrersQ n m) x -
      ferrersQ n m x*deriv (ferrersP l m) x) = B x := by
    intro x hx
    have r1 := deriv_ferrersP_recurrence_degree_add_one (l:ℂ) (m:ℂ) hx
    have r2 := deriv_ferrersQ_recurrence_degree_add_one (n:ℂ) (m:ℂ) (hreg n) hx
    simp only [hB]
    push_cast
    linear_combination ferrersP (l:ℂ) (m:ℂ) x * r2 - ferrersQ (n:ℂ) (m:ℂ) x * r1
  have hx1 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    have := (continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    simpa using this
  have hxm : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (-1:ℝ)) (𝓝 (-1)) := by
    have := (continuous_ofReal.tendsto (-1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1:ℝ)))
    simpa using this
  have hl1 : m ≤ l+1 := by omega
  have p1 := FerrersGreen.tendsto_ferrersP_mul_ferrersQ_one (j := n+1) hm hl
  have p2 := FerrersGreen.tendsto_ferrersP_mul_ferrersQ_one (j := n) hm hl
  have p3 := FerrersGreen.tendsto_ferrersP_mul_ferrersQ_one (j := n) hm hl1
  have q1 := FerrersGreen.tendsto_PQ_neg_one (j := n+1) hm hl
  have q2 := FerrersGreen.tendsto_PQ_neg_one (j := n) hm hl
  have q3 := FerrersGreen.tendsto_PQ_neg_one (j := n) hm hl1
  have hp := ((((tendsto_const_nhds (x := (m-n-1:ℂ))).mul p1).add
    (((tendsto_const_nhds (x := (n+1:ℂ))).mul hx1).mul p2)).sub
    ((tendsto_const_nhds (x := (m-l-1:ℂ))).mul p3)).sub
    (((tendsto_const_nhds (x := (l+1:ℂ))).mul hx1).mul p2)
  have hq := ((((tendsto_const_nhds (x := (m-n-1:ℂ))).mul q1).add
    (((tendsto_const_nhds (x := (n+1:ℂ))).mul hxm).mul q2)).sub
    ((tendsto_const_nhds (x := (m-l-1:ℂ))).mul q3)).sub
    (((tendsto_const_nhds (x := (l+1:ℂ))).mul hxm).mul q2)
  have hcont : ContinuousOn (fun x => ferrersP l m x * ferrersQ n m x) (Ioo (-1) 1) :=
    (FerrersGreen.continuousOn_of_solution' (DLMF.Legendre.ferrersP_isFerrersSolution _ _)).mul
      (FerrersGreen.continuousOn_of_solution' (DLMF.Legendre.ferrersQ_isFerrersSolution _ _))
  have hint := FerrersGreen.intervalIntegrable_of_tendsto hcont q2 p2
  have hc : (l:ℂ)*(l+1) - n*(n+1) ≠ 0 := by
    rw [show (l:ℂ)*(l+1) - n*(n+1) = ((l:ℂ)-n)*(l+n+1) by ring]
    refine mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) ?_
    exact_mod_cast (Nat.succ_ne_zero (l+n))
  rw [FerrersGreen.integral_green_of_boundaryForm (DLMF.Legendre.ferrersP_isFerrersSolution _ _)
    (DLMF.Legendre.ferrersQ_isFerrersSolution _ _) hBeq hint hq hp hc]
  have e1 : ((-1:ℂ))^(l+(n+1)+1) = (-1)^(l+n) := by
    rw [show l+(n+1)+1 = (l+n)+2 by ring, pow_add]; norm_num
  have e2 : (-1:ℂ)^(l+n+1) = -(-1)^(l+n) := by rw [pow_succ]; ring
  have e3 : (-1:ℂ)^(l+1+n+1) = (-1)^(l+n) := by
    rw [show l+1+n+1 = (l+n)+2 by ring, pow_add]; norm_num
  have f1 : (l+1+m).factorial = (l+m+1) * (l+m).factorial := by
    rw [show l+1+m = (l+m)+1 by ring, Nat.factorial_succ]
  have f2 : (l+1-m).factorial = (l-m+1) * (l-m).factorial := by
    rw [show l+1-m = (l-m)+1 by omega, Nat.factorial_succ]
  have hlm : ((l-m:ℕ):ℂ) = (l:ℂ) - m := by push_cast [hl]; ring
  have hlm1 : ((l-m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd1 : ((l:ℂ) - m + 1) ≠ 0 := by
    rw [← hlm]; exact_mod_cast Nat.succ_ne_zero (l-m)
  have hd2 : (l:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd3 : (l:ℂ) + n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l+n)
  rw [e1, e2, e3, f1, f2]
  push_cast
  rw [hlm]
  field_simp
  ring

/-- DLMF 14.17.16: for natural numbers `l ≠ n` and `m ≤ l`, `∫_{-1}^{1} 𝖯^m_l(x) 𝖰^m_n(x) dx = (1 -
(-1)^{l+n}) (l+m)!/((l-n)(l+n+1)(l-m)!)`. -/
@[dlmf 14.17.E16]
theorem ferrersPQ_nat_integral (l m n : ℕ) (h : l ≠ n) (hl : m ≤ l) :
    (∫ x : ℝ in -1..1, ferrersP l m x*ferrersQ n m
        x)=(1-(-1)^(l+n))*((l+m).factorial:ℂ)/(((l:ℂ)-n)*(l+n+1:ℂ)*(l-m).factorial) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hreg : LegendreQRegular (n:ℂ) 0 := fun j hj => by
      have := congrArg Complex.re hj; simp at this
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hd2 : (l:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hd3 : (l:ℂ) + n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l+n)
    have hc : (l:ℂ)*(l+1) - n*(n+1) ≠ 0 := by
      rw [show (l:ℂ)*(l+1) - n*(n+1) = (l-n)*(l+n+1) by ring]; exact mul_ne_zero hd2 hd3
    have hG : (Gamma (-(l:ℂ)))⁻¹ = 0 := by
      rw [inv_eq_zero]; exact Complex.Gamma_neg_nat_eq_zero l
    have hK : FerrersGreen.logCoeff (l:ℂ) = 0 := by
        unfold FerrersGreen.logCoeff BoundaryAsymptotics.zeroBalancedConst; rw [hG, mul_zero]
    have hC : FerrersGreen.constTerm (l:ℂ) = (-1)^l := by
      unfold FerrersGreen.constTerm; rw [FerrersGreen.logCoeffDeriv_eq_all, hG];
          unfold BoundaryAsymptotics.zeroBalancedConst; rw [hG]
      simp only [mul_zero, add_zero, sub_zero]
      rw [mul_comm, show ((l:ℂ)*π) = ((l*π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
        Real.cos_nat_mul_pi]; push_cast; ring
    have hcos : cos ((n:ℂ)*π) = (-1)^n := by
      rw [show ((n:ℂ)*π) = ((n*π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
        Real.cos_nat_mul_pi]; push_cast; ring
    have e := FerrersGreen.integral_ferrersP_mul_ferrersQ (ν := (l:ℂ)) hreg hc
    simp only [Nat.cast_zero] at e ⊢
    rw [e, hK, hC, hcos]
    simp only [add_zero, Nat.sub_zero]
    have hlf : ((l.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_add]
    field_simp
    ring
  · exact FerrersGreen.integral_ferrersP_mul_ferrersQ_natCast l m n hm h hl

end DLMF.Legendre
end
