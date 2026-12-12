/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.ModeCompleteness
import all DLMF.Mathieu.Hill.SobolevModes
import all DLMF.Mathieu.Hill.SobolevOperator
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Uniform expansion in the Hill eigenfunctions

An absolutely continuous first derivative with a square-integrable derivative gives membership
in `H²`, by Fourier integration by parts. The shifted inverse upgrades the `H⁰` expansion
of the shifted image to convergence in the supremum norm. Symmetry of the inverse identifies
the coefficients with the inner products against the original function.
-/

noncomputable section

open Complex MeasureTheory Set Filter TauCeti CircleSobolev
open scoped Real InnerProductSpace ComplexConjugate Topology

namespace DLMF.Mathieu

local instance : Fact (0 < hillPeriod) := ⟨by unfold hillPeriod; positivity⟩

/-- The Hill period is positive. -/
private theorem hillPeriod_pos : 0 < hillPeriod := Fact.out

/-- An integral primitive is absolutely continuous with the prescribed derivative almost
everywhere. -/
private theorem hillAbsoluteContinuous_of_primitive {v g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 hillPeriod)
    (hv : ∀ x ∈ Icc 0 hillPeriod, v x = v 0 + ∫ t in (0 : ℝ)..x, g t) :
    AbsolutelyContinuousOnInterval v 0 hillPeriod ∧
      ∀ᵐ x, x ∈ uIoc 0 hillPeriod → HasDerivAt v (g x) x := by
  have hbase : (0 : ℝ) ∈ uIcc 0 hillPeriod := left_mem_uIcc
  have h₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => v 0) 0 hillPeriod :=
    (LipschitzWith.const (v 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hI := h₀.add (hg.absolutelyContinuousOnInterval_intervalIntegral' hbase)
  refine ⟨hI.congr (fun x hx => (hv x (uIcc_of_le hillPeriod_pos.le ▸ hx)).symm), ?_⟩
  have he : ∀ᵐ x : ℝ, x ≠ hillPeriod := by simp [ae_iff, measure_singleton]
  filter_upwards [hg.ae_hasDerivAt_integral, he] with x hx hxe hmem
  have hxc : x ∈ uIcc 0 hillPeriod := uIoc_subset_uIcc hmem
  have hxo : x ∈ Ioo 0 hillPeriod := by
    rw [uIoc_of_le hillPeriod_pos.le] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hxe⟩
  apply ((hx hxc 0 hbase).const_add (v 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hxo.1 hxo.2] with y hy
  exact hv y (Ioo_subset_Icc_self hy)

/-- Relate Fourier coefficients of a periodic function and its almost everywhere derivative. -/
private theorem hillFourierCoeffOn_of_ae_deriv {u v : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 hillPeriod)
    (hv : ∀ᵐ x, x ∈ uIoc 0 hillPeriod → HasDerivAt u (v x) x)
    (he : u 0 = u hillPeriod) (n : ℤ) :
    fourierCoeffOn hillPeriod_pos (fun x => (v x : ℂ)) n =
      (I * n) • fourierCoeffOn hillPeriod_pos (fun x => (u x : ℂ)) n := by
  have huC : AbsolutelyContinuousOnInterval (fun x => (u x : ℂ)) 0 hillPeriod :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have hvC : ∀ᵐ x, x ∈ uIoc 0 hillPeriod →
      HasDerivAt (fun y => (u y : ℂ)) (v x : ℂ) x :=
    hv.mono fun _ hx hmem => (hx hmem).ofReal_comp
  simpa only [Complex.ofReal_zero, sub_zero, hillFrequency_eq] using
    fourierCoeffOn_ae_derivative_of_eq_endpoints hillPeriod_pos huC hvC
      (congrArg Complex.ofReal he) n

/-- A periodic primitive with square integrable derivative has a Sobolev representative. -/
private theorem exists_hillSobolev_of_periodic_primitive {f v g : ℝ → ℝ}
    (hp : Function.Periodic f hillPeriod) (hf : ∀ x, HasDerivAt f (v x) x)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 hillPeriod)))
    (hv : ∀ x ∈ Icc 0 hillPeriod, v x = v 0 + ∫ t in (0 : ℝ)..x, g t) :
    ∃ a : HillSobolev 2,
      hillSobolevToLoop a = hillRealLoop
        (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2
          fun x => (hf x).continuousAt)) hp := by
  have hfC : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hgI : IntervalIntegrable g volume 0 hillPeriod :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hillPeriod_pos.le).2
      (hg.integrable (by norm_num))
  obtain ⟨hvA, hvD⟩ := hillAbsoluteContinuous_of_primitive hgI hv
  have hfA : AbsolutelyContinuousOnInterval f 0 hillPeriod :=
    hfC.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun x _ => hf x) hvA.continuousOn.intervalIntegrable
  have hvP : Function.Periodic v hillPeriod := by
    rw [← show deriv f = v from funext fun x => (hf x).deriv]
    exact periodic_deriv_real hp
  let F := hillRealLoop (Complex.continuous_ofReal.comp hfC) hp
  have hgC : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc 0 (0 + hillPeriod))) := by
    rw [zero_add]
    exact hg.ofReal
  let G := hgC.memLp_liftIoc.haarAddCircle
  let a := (toLpₗᵢ hillPeriod).symm G.toLp
  have hG (n : ℤ) : a.coeff n = fourierCoeffOn hillPeriod_pos (fun x => (g x : ℂ)) n := by
    change ((toLpₗᵢ hillPeriod).symm G.toLp).coeff n = _
    rw [coeff_toLpₗᵢ_symm, fourierCoeff_congr_ae G.coeFn_toLp, fourierCoeff_liftIoc_eq]
    simp only [zero_add]
  have hF (n : ℤ) : fourierCoeff F n = fourierCoeffOn hillPeriod_pos (fun x => (f x : ℂ)) n := by
    simpa only [zero_add, F, hillRealLoop_coe] using fourierCoeff_eq_fourierCoeffOn 0 F n
  have hA (n : ℤ) : a.coeff n = -(n : ℝ) ^ 2 • fourierCoeff F n := by
    rw [hG, hillFourierCoeffOn_of_ae_deriv hvA hvD (by simpa only [zero_add] using (hvP 0).symm),
      hillFourierCoeffOn_of_ae_deriv hfA (Filter.Eventually.of_forall fun x _ => hf x)
        (by simpa only [zero_add] using (hp 0).symm), hF]
    simp only [← Complex.coe_smul, smul_eq_mul]
    push_cast
    linear_combination (n : ℂ) ^ 2 * fourierCoeffOn hillPeriod_pos (fun x => (f x : ℂ)) n * I_mul_I
  obtain ⟨v₂, hv₂, _⟩ := exists_hillSobolev_of_fourier F a hA
  exact ⟨v₂, hv₂⟩

/-- The shifted inverse followed by the continuous realization of `H²`. -/
private def hillRecovery (P : C(AddCircle hillPeriod, ℂ)) :
    HillSobolev 0 →L[ℂ] C(AddCircle hillPeriod, ℂ) :=
  hillSobolevToLoop.comp (hillResolvent P)

/-- The compact inverse acts by scalar multiplication on a Hill eigenfunction. -/
private theorem hillRecovery_eigenLoop {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w) (m : ℕ) :
    let P := hillPotentialLoop hQ
    ∃ c : ℝ, hillRecovery P (hillEigenL2 hw m) = (c : ℂ) • hillEigenLoop hw m ∧
      hillCompactInverse P (hillEigenL2 hw m) = (c : ℂ) • hillEigenL2 hw m := by
  let P := hillPotentialLoop hQ
  let E := hillEigenL2 hw m
  let mu := hillShift P + hillEigenvalueHat Q m
  obtain ⟨a, hF, ha⟩ := exists_hillSobolev_of_isHillSolution hQ (hw.1 m).1
    (fun x => congrArg Complex.ofReal ((hw.1 m).2 x))
  change hillSobolevToLoop a = hillEigenLoop hw m at hF
  have hE : E = hillSobolevL2Inclusion a := by
    change ofContinuousMap hillPeriod (hillEigenLoop hw m) = _
    rw [← hF, ofContinuousMap_toContinuousMap]
  have ha' : hillShiftedOperator P a = (mu : ℂ) • E := by
    rw [hE, show (mu : ℂ) = (hillShift P : ℂ) + hillEigenvalueHat Q m by
      simp only [mu, Complex.ofReal_add]]
    exact ha
  have he : hillResolvent P ((mu : ℂ) • E) = a := by
    rw [← ha', hillResolvent_shiftedOperator]
  have hmu : mu ≠ 0 := by
    intro h
    rw [h, Complex.ofReal_zero, zero_smul, map_zero] at he
    have hnorm := (hillEigenL2_orthonormal hw).1 m
    change ‖E‖ = 1 at hnorm
    rw [hE, ← he, map_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hr : hillResolvent P E = (mu : ℂ)⁻¹ • a := by
    have hh := congrArg (fun x : HillSobolev 2 => ((mu : ℂ)⁻¹) • x) he
    rw [← map_smul, smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hmu), one_smul] at hh
    exact hh
  refine ⟨mu⁻¹, ?_, ?_⟩
  · change hillSobolevToLoop (hillResolvent P E) = _
    rw [hr, map_smul, hF, ← Complex.ofReal_inv]
  · change hillSobolevL2Inclusion (hillResolvent P E) = _
    rw [hr, map_smul, ← hE, ← Complex.ofReal_inv]

/-- Sum the Hill eigenfunction expansion of a continuous periodic loop. -/
private theorem hasSum_hillEigenLoop_expansion {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    {F : C(AddCircle hillPeriod, ℂ)} {a : HillSobolev 2} (ha : hillSobolevToLoop a = F) :
    HasSum (fun m =>
      ⟪hillEigenL2 hw m, ofContinuousMap hillPeriod F⟫_ℂ • hillEigenLoop hw m) F := by
  let P := hillPotentialLoop hQ
  let S := hillShiftedOperator P a
  let R := hillRecovery P
  let K := hillCompactInverse P
  have hR : R S = F := by
    change hillSobolevToLoop (hillResolvent P (hillShiftedOperator P a)) = F
    rw [hillResolvent_shiftedOperator, ha]
  have hK : K S = ofContinuousMap hillPeriod F := by
    change hillSobolevL2Inclusion (hillResolvent P (hillShiftedOperator P a)) = _
    rw [hillResolvent_shiftedOperator, ← ha, ofContinuousMap_toContinuousMap]
  obtain ⟨B, hB⟩ := exists_hillEigenbasis hQ hw
  have hterm (m : ℕ) : R (B.repr S m • B m) =
      ⟪hillEigenL2 hw m, ofContinuousMap hillPeriod F⟫_ℂ • hillEigenLoop hw m := by
    have hb : B m = hillEigenL2 hw m := congrFun hB m
    obtain ⟨c, hcR, hcK⟩ := hillRecovery_eigenLoop hQ hw m
    have hs := hillCompactInverse_symmetric (hillPotentialLoop_real hQ)
    have he : ⟪hillEigenL2 hw m, ofContinuousMap hillPeriod F⟫_ℂ =
        (c : ℂ) * B.repr S m := by
      rw [B.repr_apply_apply, hb, ← hK, ← hs.apply_clm, hcK, inner_smul_left, conj_ofReal]
    rw [map_smul, hb, hcR, he, smul_smul, mul_comm]
  simpa only [hterm, hR] using R.hasSum (B.hasSum_repr S)

/-- Uniform convergence of the Hill eigenfunction expansion. -/
private theorem hillUniformExpansion {Q : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (hw : IsHillEigenfunctionFamily Q w)
    {f f' g : ℝ → ℝ} (hper : Function.Periodic f hillPeriod)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : MemLp g 2 (volume.restrict (Ioc 0 hillPeriod)))
    (hf' : ∀ x ∈ Icc 0 hillPeriod, f' x = f' 0 + ∫ t in (0 : ℝ)..x, g t) :
    let fm : ℕ → ℝ := fun m => hillIntervalPairing f (w m)
    (∀ x, Summable (fun m => |fm m * w m x|) ∧ HasSum (fun m => fm m * w m x) (f x)) ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, fm m * w m x) f atTop := by
  intro fm
  let F := hillRealLoop (Complex.continuous_ofReal.comp
    (continuous_iff_continuousAt.2 fun x => (hf x).continuousAt)) hper
  obtain ⟨a, ha⟩ := exists_hillSobolev_of_periodic_primitive hper hf hg hf'
  have hc (m : ℕ) : ⟪hillEigenL2 hw m, ofContinuousMap hillPeriod F⟫_ℂ = (fm m : ℂ) := by
    rw [hillEigenL2, hillEigenLoop]
    change ⟪ofContinuousMap hillPeriod (hillRealLoop _ _),
      ofContinuousMap hillPeriod (hillRealLoop _ _)⟫_ℂ = _
    rw [inner_of_realHillLoops, hillIntervalPairing_comm]
  have hsum : HasSum (fun m => (fm m : ℂ) • hillEigenLoop hw m) F := by
    simpa only [hc] using
      hasSum_hillEigenLoop_expansion hQ hw (show hillSobolevToLoop a = F from ha)
  have hF (x : ℝ) : F (x : AddCircle hillPeriod) = f x := hillRealLoop_coe _ _ x
  have hW (m : ℕ) (x : ℝ) : hillEigenLoop hw m (x : AddCircle hillPeriod) = w m x :=
    hillRealLoop_coe _ _ x
  constructor
  · intro x
    have h := (ContinuousMap.evalCLM ℂ (x : AddCircle hillPeriod)).hasSum hsum
    have hx : HasSum (fun m => fm m * w m x) (f x) := Complex.hasSum_ofReal.mp (by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, hF, hW,
        Complex.ofReal_mul] using h)
    exact ⟨by simpa only [Real.norm_eq_abs] using summable_norm_iff.mpr hx.summable, hx⟩
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hsum.tendsto_sum_nat ε hε] with N hN x
    have hS : (∑ m ∈ Finset.range N, (fm m : ℂ) • hillEigenLoop hw m)
        (x : AddCircle hillPeriod) = (↑(∑ m ∈ Finset.range N, fm m * w m x) : ℂ) := by
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, hW,
        Complex.ofReal_sum, Complex.ofReal_mul]
    have he := ContinuousMap.dist_apply_le_dist (f := F)
      (g := ∑ m ∈ Finset.range N, (fm m : ℂ) • hillEigenLoop hw m) (x : AddCircle hillPeriod)
    rw [hF, hS, Complex.isometry_ofReal.dist_eq] at he
    exact he.trans_lt (by rwa [dist_comm])

end DLMF.Mathieu
