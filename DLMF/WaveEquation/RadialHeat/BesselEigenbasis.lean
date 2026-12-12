/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.WaveEquation.RadialHeat.GreenOperator
import all DLMF.WaveEquation.RadialHeat.Measure
import all DLMF.WaveEquation.RadialHeat.BesselEigenmodes
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.FourierBessel
import DLMF.Bessel.Lommel
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# The order-zero Fourier–Bessel Hilbert basis

All nonzero eigenvectors of the compact symmetric radial inverse are multiples of the Bessel
modes. Lommel's identity gives their norms and orthogonality. Since the inverse is injective,
its spectral theorem makes these modes complete in radial `L²`.
-/

noncomputable section

open Complex MeasureTheory Set Filter DLMF.Bessel Module.End
open scoped Real Topology InnerProductSpace ComplexConjugate

namespace DLMF.WaveEquation

/-- A radial Bessel mode represents a nonzero vector. -/
private theorem radialBesselMode_ne_zero (a : ℝ) : radialBesselMode a ≠ 0 := by
  intro h
  have he := (radialBesselMode_ae a).symm.trans
    (show (radialBesselMode a : ℝ → ℂ) =ᵐ[radialVolume] 0 by
      rw [h]
      exact Lp.coeFn_zero ℂ 2 radialVolume)
  have he' := ae_radialVolume_iff.mp he
  rw [restrict_Ioc_eq_restrict_Icc] at he'
  have hOn := Measure.eqOn_Icc_of_ae_eq volume (by norm_num) he'
    (radialBesselFun_contDiff a).continuous.continuousOn continuousOn_const
  have h₀ := hOn (show (0 : ℝ) ∈ RadialInterval from ⟨le_rfl, zero_le_one⟩)
  simp only [radialBesselFun_zero, Pi.zero_apply] at h₀
  exact one_ne_zero h₀

/-- The order-zero radial Bessel profile is real-valued. -/
private theorem conj_radialBesselFun {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    conj (radialBesselFun a r) = radialBesselFun a r := by
  have h : radialBesselFun a r = ((radialBesselFun a r).re : ℂ) :=
    besselJ_ofReal_eq_re 0 (a * r) (mul_pos ha hr)
  calc
    _ = conj (↑(radialBesselFun a r).re : ℂ) := congrArg (starRingEnd ℂ) h
    _ = _ := by rw [conj_ofReal, ← h]

/-- Integral formula for the inner product with a Bessel mode. -/
private theorem inner_radialBesselMode_integral {a : ℝ} (ha : 0 < a) (f : RadialL2) :
    ⟪radialBesselMode a, f⟫_ℂ = ∫ r, f r * radialBesselFun a r ∂radialVolume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialBesselMode_ae a,
    ae_radialVolume_iff.mpr (ae_restrict_mem measurableSet_Ioc)] with r hJ hr
  rw [RCLike.inner_apply, hJ, conj_radialBesselFun ha hr.1]

/-- Inner products of two modes are weighted products of Bessel functions integrated in radius. -/
private theorem inner_radialBesselMode_mode {a b : ℝ} (ha : 0 < a) :
    ⟪radialBesselMode a, radialBesselMode b⟫_ℂ = ∫ r in (0 : ℝ)..1,
      (r : ℂ) * besselJ 0 (a * r) * besselJ 0 (b * r) := by
  rw [inner_radialBesselMode_integral ha]
  have he : (∫ r, radialBesselMode b r * radialBesselFun a r ∂radialVolume) =
      ∫ r, radialBesselFun a r * radialBesselFun b r ∂radialVolume := by
    apply integral_congr_ae
    filter_upwards [radialBesselMode_ae b] with r hr
    rw [hr, mul_comm]
  rw [he, integral_radialVolume_eq_interval]
  simp only [radialBesselFun, ofReal_mul, mul_assoc]

/-- The squared norm of a radial mode is determined by the order-one Bessel value. -/
private theorem radialBesselMode_norm_sq {a : ℝ} (ha : 0 < a) (hz : besselJ 0 a = 0) :
    (‖radialBesselMode a‖ : ℂ) ^ 2 = besselJ 1 a ^ 2 / 2 := by
  calc
    _ = ⟪radialBesselMode a, radialBesselMode a⟫_ℂ := (inner_self_eq_norm_sq_to_K _).symm
    _ = _ := by
      rw [inner_radialBesselMode_mode ha]
      simpa only [pow_two, mul_assoc, zero_add] using
        integral_mul_besselJ_sq (ν := 0) (by norm_num) ha hz

/-- Radial Bessel mode divided by its norm. -/
private def normalizedRadialBesselMode (a : ℝ) : RadialL2 :=
  ((‖radialBesselMode a‖ : ℂ)⁻¹) • radialBesselMode a

/-- Normalized modes at distinct prescribed zeros form an orthonormal family. -/
private theorem normalizedRadialBesselMode_orthonormal (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) :
    Orthonormal ℂ (fun n => normalizedRadialBesselMode (j n)) := by
  rw [orthonormal_iff_ite]
  intro m n
  simp only [normalizedRadialBesselMode, inner_smul_left, inner_smul_right, map_inv₀, conj_ofReal]
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
    have hp : (‖radialBesselMode (j m)‖ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (radialBesselMode_ne_zero _))
    field_simp
    rfl
  · have he : ⟪radialBesselMode (j m), radialBesselMode (j n)⟫_ℂ = 0 := by
      rw [inner_radialBesselMode_mode (hj.pos m)]
      exact integral_besselJ_orthogonal (ν := 0) (by norm_num) (hj.pos m) (hj.pos n)
        (fun hh => h (hj.1.injective hh)) (hj.eq_zero m) (hj.eq_zero n)
    rw [he, mul_zero, mul_zero, ite_eq_right h]

/-- Existence of a Hilbert basis formed by the normalized modes. -/
private theorem exists_radialBesselHilbertBasis (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) :
    ∃ B : HilbertBasis ℕ ℂ RadialL2, ⇑B = fun n => normalizedRadialBesselMode (j n) := by
  have hker : LinearMap.ker (radialGreenOperator : RadialL2 →ₗ[ℂ] RadialL2) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun _ h => radialGreenOperator_eq_zero h
  obtain ⟨s, B, l, hb, hl, he⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      radialGreenOperator_isCompact radialGreenOperator_symmetric hker
  let w (n : ℕ) := normalizedRadialBesselMode (j n)
  have hsp : Submodule.span ℂ (range B) ≤ Submodule.span ℂ (range w) := by
    apply Submodule.span_le.mpr
    rintro a ⟨i, rfl⟩
    rw [congrFun hb i]
    obtain ⟨n, c, hc⟩ := radialGreenOperator_eigen_eq_smul_mode j hj (he i).2 (hl i)
      (mem_eigenspace_iff.mp (he i).1)
    rw [hc]
    refine Submodule.smul_mem _ _ ?_
    have hn : (‖radialBesselMode (j n)‖ : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (radialBesselMode_ne_zero _))
    rw [show radialBesselMode (j n) = (‖radialBesselMode (j n)‖ : ℂ) • w n by
      simp only [w, normalizedRadialBesselMode, smul_smul, mul_inv_cancel₀ hn, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have htop : ⊤ ≤ (Submodule.span ℂ (range w)).topologicalClosure :=
    B.dense_span ▸ Submodule.topologicalClosure_mono hsp
  exact ⟨HilbertBasis.mk (normalizedRadialBesselMode_orthonormal j hj) htop,
    HilbertBasis.coe_mk _ _⟩

/-- The inner product with a function class gives the weighted Bessel integral. -/
private theorem inner_radialBesselMode_toLp {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume) :
    ⟪radialBesselMode a, hf.toLp f⟫_ℂ = ∫ r in (0 : ℝ)..1,
      (r : ℂ) * f r * besselJ 0 (a * r : ℝ) := by
  rw [inner_radialBesselMode_integral ha]
  have he : (∫ r, hf.toLp f r * radialBesselFun a r ∂radialVolume) =
      ∫ r, f r * radialBesselFun a r ∂radialVolume := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with r h
    rw [h]
  rw [he, integral_radialVolume_eq_interval]
  simp only [radialBesselFun, mul_assoc]

/-- A basis coordinate times its unit mode gives the Fourier–Bessel projection. -/
private theorem radialBesselHilbertBasis_repr_smul (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) {B : HilbertBasis ℕ ℂ RadialL2}
    (hB : ⇑B = fun n => normalizedRadialBesselMode (j n))
    {f : ℝ → ℂ} (hf : MemLp f 2 radialVolume) (n : ℕ) :
    B.repr (hf.toLp f) n • B n = fourierBesselCoefficient 0 j f n • radialBesselMode (j n) := by
  let a := j n
  let v := radialBesselMode a
  let M := (‖v‖ : ℂ)
  let A := ∫ r in (0 : ℝ)..1, (r : ℂ) * f r * besselJ 0 ((a : ℂ) * r)
  have hM : M ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (radialBesselMode_ne_zero _))
  have hs : M ^ 2 = besselJ 1 a ^ 2 / 2 := radialBesselMode_norm_sq (hj.pos n) (hj.eq_zero n)
  rw [B.repr_apply_apply, congrFun hB n]
  simp only [normalizedRadialBesselMode, inner_smul_left, map_inv₀, conj_ofReal,
    inner_radialBesselMode_toLp (hj.pos n), smul_smul, fourierBesselCoefficient_def,
    ofReal_zero, zero_add, ofReal_mul]
  change (M⁻¹ * A * M⁻¹) • v = (2 * A / besselJ 1 a ^ 2) • v
  congr 1
  calc
    M⁻¹ * A * M⁻¹ = A / M ^ 2 := by field_simp
    _ = _ := by rw [hs, div_div_eq_mul_div, mul_comm A]

end DLMF.WaveEquation
