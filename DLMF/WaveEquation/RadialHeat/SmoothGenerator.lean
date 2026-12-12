/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.BesselEigenbasis
import all DLMF.WaveEquation.RadialHeat.BesselEigenmodes
import all DLMF.WaveEquation.RadialHeat.GreenOperator
import all DLMF.WaveEquation.RadialHeat.Measure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The radial generator on smooth interior data

The radial Green operator recovers a function from its flux derivative and the two boundary
conditions. Applying this identity to smooth interior data and to a Bessel mode, symmetry
of the Green operator gives the action of the radial Laplacian on the Fourier–Bessel
coefficients.
-/

noncomputable section

open Complex Set Filter MeasureTheory DLMF.Bessel
open scoped Real Topology ContDiff InnerProductSpace ComplexConjugate

namespace DLMF.WaveEquation

/-- Agreement at a base point and equality of derivatives determine the radial profile. -/
private theorem eqOn_radialInterval_of_same_deriv {f g d : ℝ → ℂ}
    (hf : ContinuousOn f RadialInterval) (hg : ContinuousOn g RadialInterval)
    (hD : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (d r) r ∧ HasDerivAt g (d r) r)
    {r₀ : ℝ} (hr₀ : r₀ ∈ RadialInterval) (he : f r₀ = g r₀) :
    EqOn f g RadialInterval := by
  let h (r : ℝ) := f r - g r
  have hd (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt h 0 r := by
    simpa only [h, Pi.sub_def, sub_self] using (hD r hr).1.sub (hD r hr).2
  have hc : EqOn h (fun _ => h (1 / 2)) (Ioo 0 1) := fun r hr =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) hr (by norm_num)
  have hc' := eqOn_radialInterval_of_eqOn_interior (hf.sub hg) continuousOn_const hc
  intro r hr
  apply sub_eq_zero.mp
  exact (hc' hr).trans ((hc' hr₀).symm.trans (sub_eq_zero.mpr he))

/-- A prescribed flux identifies the Green image. -/
private theorem radialGreenOperator_eq_of_flux {u p f : ℝ → ℂ} {g v : RadialL2}
    (hu : ContinuousOn u RadialInterval) (hp : ContinuousOn p RadialInterval)
    (hf : ContinuousOn f RadialInterval) (hp₀ : p 0 = 0) (hu₁ : u 1 = 0)
    (hU : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u ((r : ℂ)⁻¹ * p r) r)
    (hP : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt p (-((r : ℂ) * f r)) r)
    (hg : g =ᵐ[radialVolume] f) (hv : v =ᵐ[radialVolume] u) :
    radialGreenOperator g = v := by
  have hpC : ContinuousOn (fun r => -radialPrimitive g r) RadialInterval := by
    simpa only [RadialInterval, uIcc_of_le zero_le_one, Pi.neg_def] using
      (radialPrimitive_absoluteContinuous g).continuousOn.neg
  have hgC : ContinuousOn (radialGreenFun g) RadialInterval := by
    simpa only [RadialInterval, uIcc_of_le zero_le_one] using
      (radialGreenFun_absoluteContinuous g).continuousOn
  have hprim : EqOn p (fun r => -radialPrimitive g r) RadialInterval :=
    eqOn_radialInterval_of_same_deriv hp hpC
      (fun r hr => ⟨hP r hr, (radialPrimitive_hasDerivAt_of_ae hf hg hr).neg⟩)
      (r₀ := 0) ⟨le_rfl, zero_le_one⟩ (by simp [hp₀, radialPrimitive])
  have hG : EqOn (radialGreenFun g) u RadialInterval := by
    refine eqOn_radialInterval_of_same_deriv hgC
      hu (d := fun r => -radialFlux g r) (fun r hr => ⟨hasDerivAt_radialGreenFun g hr, ?_⟩)
      (r₀ := 1) ⟨zero_le_one, le_rfl⟩ (by simp [hu₁, radialGreenFun])
    have hd := hU r hr
    rw [hprim (Ioo_subset_Icc_self hr), mul_neg, ← ofReal_inv, ← Complex.real_smul] at hd
    exact hd
  apply Lp.ext
  filter_upwards [radialGreenOperator_ae g, hv, ae_radialVolume_mem_Icc] with r hr hvr hmem
  exact hr.trans ((hG hmem).trans hvr.symm)

/-- The radial Green operator acts diagonally on a Bessel mode. -/
private theorem radialGreenOperator_smul_besselMode {a : ℝ} (hz : besselJ 0 a = 0) :
    radialGreenOperator (((a ^ 2 : ℝ) : ℂ) • radialBesselMode a) = radialBesselMode a := by
  have hh := radialBesselFun_isRegular a
  refine radialGreenOperator_eq_of_flux
    (f := fun r => ((a ^ 2 : ℝ) : ℂ) * radialBesselFun a r) hh.continuousOn_value
    hh.continuousOn_flux (continuousOn_const.mul hh.continuousOn_value)
    hh.flux_zero ?_ hh.deriv_value ?_ ?_
    (radialBesselMode_ae a)
  · simpa only [radialBesselFun, mul_one] using hz
  · intro r hr
    exact (hh.deriv_flux r hr).congr_deriv (by ring)
  · filter_upwards [Lp.coeFn_smul ((a ^ 2 : ℝ) : ℂ) (radialBesselMode a),
      radialBesselMode_ae a] with r h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- Negative Laplacian in radial coordinates. -/
private def negativeRadialLaplacian (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv φ) r - (r : ℂ)⁻¹ * deriv φ r

/-- The derivative of a profile supported in a closed interval vanishes outside that interval. -/
private theorem deriv_eqOn_radialComplement {a b : ℝ} {φ : ℝ → ℂ}
    (hs : EqOn φ 0 (Icc a b)ᶜ) : EqOn (deriv φ) 0 (Icc a b)ᶜ := by
  intro r hr
  have he : φ =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with x hx using hs hx
  rw [he.deriv_eq]
  exact deriv_const _ _

/-- The negative radial Laplacian vanishes off the supporting interval. -/
private theorem negativeRadialLaplacian_eqOn_radialComplement {a b : ℝ} {φ : ℝ → ℂ}
    (hs : EqOn φ 0 (Icc a b)ᶜ) : EqOn (negativeRadialLaplacian φ) 0 (Icc a b)ᶜ := by
  intro r hr
  rw [negativeRadialLaplacian, deriv_eqOn_radialComplement (deriv_eqOn_radialComplement hs) hr,
    deriv_eqOn_radialComplement hs hr]
  simp

/-- The negative radial Laplacian preserves smoothness away from the support endpoints. -/
private theorem contDiff_negativeRadialLaplacian {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ) :
    ContDiff ℝ ∞ (negativeRadialLaplacian φ) := by
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have hz : (0 : ℝ) ∈ (Icc a b)ᶜ := fun h => ha.not_ge h.1
    have he : negativeRadialLaplacian φ =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℂ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with x hx
      exact negativeRadialLaplacian_eqOn_radialComplement hs hx
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hi : ContDiffAt ℝ ∞ (fun x : ℝ => (x : ℂ)⁻¹) r :=
      Complex.ofRealCLM.contDiff.contDiffAt.inv (ofReal_ne_zero.mpr hr)
    exact hdd.contDiffAt.neg.sub (hi.mul hd.contDiffAt)

/-- Applying the Green operator inverts the negative radial Laplacian on smooth test profiles. -/
private theorem radialGreenOperator_toLp_of_smooth {a b : ℝ} (hb : b < 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ)
    (hφL : MemLp φ 2 radialVolume) (hfL : MemLp (negativeRadialLaplacian φ) 2 radialVolume)
    (hfC : Continuous (negativeRadialLaplacian φ)) :
    radialGreenOperator (hfL.toLp _) = hφL.toLp _ := by
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have he : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hed : Differentiable ℝ (deriv φ) := hd.differentiable (by simp)
  refine radialGreenOperator_eq_of_flux hφ.continuous.continuousOn
    ((continuous_ofReal.mul hd.continuous).continuousOn) hfC.continuousOn
    (by simp) (hs (fun h => hb.not_ge h.2)) ?_ ?_ hfL.coeFn_toLp hφL.coeFn_toLp
  · intro r hr
    have hn : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    change HasDerivAt φ ((r : ℂ)⁻¹ * ((r : ℂ) * deriv φ r)) r
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    exact (he r).hasDerivAt
  · intro r hr
    refine (((hasDerivAt_id r).ofReal_comp).mul (hed r).hasDerivAt).congr_deriv ?_
    simp only [negativeRadialLaplacian, id, ofReal_one, one_mul]
    field_simp [ofReal_ne_zero.mpr hr.1.ne']
    ring

/-- The negative radial Laplacian multiplies a Bessel coefficient by the squared frequency. -/
private theorem fourierBesselCoefficient_negativeRadialLaplacian (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : EqOn φ 0 (Icc a b)ᶜ)
    (hφL : MemLp φ 2 radialVolume) (hfL : MemLp (negativeRadialLaplacian φ) 2 radialVolume)
    (n : ℕ) :
    fourierBesselCoefficient 0 j (negativeRadialLaplacian φ) n =
      ((j n ^ 2 : ℝ) : ℂ) * fourierBesselCoefficient 0 j φ n := by
  let V := radialBesselMode (j n)
  let A := ((j n ^ 2 : ℝ) : ℂ)
  have hm : radialGreenOperator (A • V) = V :=
    radialGreenOperator_smul_besselMode (hj.eq_zero n)
  have hφG := radialGreenOperator_toLp_of_smooth hb hφ hs hφL hfL
    (contDiff_negativeRadialLaplacian ha hφ hs).continuous
  have he : ⟪V, hfL.toLp (negativeRadialLaplacian φ)⟫_ℂ = A *
      ⟪V, hφL.toLp φ⟫_ℂ := by
    calc
      _ = ⟪radialGreenOperator (A • V), hfL.toLp (negativeRadialLaplacian φ)⟫_ℂ := by rw [hm]
      _ = ⟪A • V, radialGreenOperator (hfL.toLp (negativeRadialLaplacian φ))⟫_ℂ :=
        radialGreenOperator_symmetric _ _
      _ = _ := by rw [hφG, inner_smul_left]; simp only [A, conj_ofReal]
  simp only [V, inner_radialBesselMode_toLp (hj.pos n)] at he
  simp only [fourierBesselCoefficient, ofReal_zero, zero_add, ← ofReal_mul, he]
  ring

end DLMF.WaveEquation
