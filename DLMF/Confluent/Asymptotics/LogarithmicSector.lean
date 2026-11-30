/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.TricomiLogarithmic
public import DLMF.Confluent.Asymptotics.LargeArgument

import DLMF.Confluent.Asymptotics.RightHalfPlane
import DLMF.Confluent.JointRegularizedParameters
public import DLMF.Confluent.BasicProperties.Continuity
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complete Kummer expansions in sectors

Temme, *Special Functions* (1996), Chapter 7, equations (7.9) and (7.13), pages 174–177.
The logarithmic variable retains every sheet in `|arg z|<3π/2`, and integer second
parameters are continued through the whole connection formula. The regularized
numerator is jointly entire by TauCeti's complex analyticity criterion. At an integral
lower parameter its vanishing and the simple sine zero give a quotient of analytic
divided differences, so the prescribed connection limits exist on every sheet.
The dominant Kummer expansion extends from the Euler integral to all parameters by the
regularized contiguous relations.
-/

public noncomputable section

open Asymptotics Complex Filter DLMF.Core
open scoped Real Topology

namespace DLMF.Confluent

/-- The exponentially dominant regularized Kummer expansion on the full closed
right-half-plane sectors, without extra real-part restrictions on the fixed parameters.
At nonpositive integral first parameters the exponential coefficient family may vanish;
this still states an asymptotic expansion, not equivalence to a zero leading function.
Temme (7.9). -/
theorem hasAsymptoticExpansion_regularizedConfluent_sector (a b : ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun (n : ℕ) (z : ℂ) => exp z * z ^ (a - b - n))
      (kummerCoeff a b) (fun z : ℂ => regularizedHGFun {a} {b} z) := by
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (sectorAtTop δ) atTop :=
    tendsto_comap.mono_left inf_le_left
  exact hasAsymptoticExpansion_regularizedConfluent_of_eventually_one_le_norm
    (hnorm.eventually_ge_atTop 1)
    (fun _ _ ha hba => hasAsymptoticExpansion_regularizedConfluent_sector_of_re_pos ha hba hδ) a b

/-- The regularized Tricomi numerator on the logarithmic plane, with coordinates
`((a,w),b)` for taking a divided difference in the lower parameter. -/
private def tricomiLogarithmicNumerator (p : (ℂ × ℂ) × ℂ) : ℂ :=
  Real.pi * (regularizedHGFun {p.1.1} {p.2} (exp p.1.2) *
      (Gamma (p.1.1 - p.2 + 1))⁻¹ -
    exp ((1 - p.2) * p.1.2) * regularizedHGFun {p.1.1 - p.2 + 1} {2 - p.2} (exp p.1.2) *
      (Gamma p.1.1)⁻¹)

/-- The regularized logarithmic numerator is holomorphic jointly in its three variables. -/
private lemma analyticOnNhd_tricomiLogarithmicNumerator :
    AnalyticOnNhd ℂ tricomiLogarithmicNumerator Set.univ := by
  have hD := differentiable_regularizedKummer_parameters_argument
  let A := fun p : (ℂ × ℂ) × ℂ => (p.1.1, p.2, exp p.1.2)
  let B := fun p : (ℂ × ℂ) × ℂ => (p.1.1 - p.2 + 1, 2 - p.2, exp p.1.2)
  have hAd : Differentiable ℂ A := by unfold A; fun_prop
  have hBd : Differentiable ℂ B := by unfold B; fun_prop
  have hA : Differentiable ℂ (fun p : (ℂ × ℂ) × ℂ =>
      regularizedHGFun {p.1.1} {p.2} (exp p.1.2)) := by
    simpa only [Function.comp_def, A] using hD.comp hAd
  have hB : Differentiable ℂ (fun p : (ℂ × ℂ) × ℂ =>
      regularizedHGFun {p.1.1 - p.2 + 1} {2 - p.2} (exp p.1.2)) := by
    simpa only [Function.comp_def, B] using hD.comp hBd
  have hG : Differentiable ℂ (fun p : (ℂ × ℂ) × ℂ => (Gamma (p.1.1 - p.2 + 1))⁻¹) :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  have hH : Differentiable ℂ (fun p : (ℂ × ℂ) × ℂ => (Gamma p.1.1)⁻¹) :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  have hh : Differentiable ℂ tricomiLogarithmicNumerator :=
    ((hA.fun_mul hG).fun_sub
      (((show Differentiable ℂ (fun p : (ℂ × ℂ) × ℂ => exp ((1 - p.2) * p.1.2)) by
        fun_prop).fun_mul hB).fun_mul hH)).const_mul _
  exact hh.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ

/-- The principal connection numerator vanishes at integer parameters on every sheet. -/
private lemma tricomiLogarithmicNumerator_intCast (a w : ℂ) (n : ℤ) :
    tricomiLogarithmicNumerator ((a, w), n) = 0 := by
  have hpow : exp ((1 - (n : ℂ)) * w) = (exp w) ^ (1 - (n : ℂ)) := by
    rw [show (1 - (n : ℂ)) = ((1 - n : ℤ) : ℂ) by push_cast; ring, exp_int_mul, cpow_intCast]
  simp only [tricomiLogarithmicNumerator, hpow]
  have hzero := tricomiD_intCast a (exp w) (exp_ne_zero w) n
  rw [tricomiD] at hzero
  rw [hzero, mul_zero]

/-- Away from the integer lower parameters, the logarithmic numerator
divided by the sine gives the entire connection expression in the argument. -/
private lemma kummerUConnectionOnLog_eq_numerator_div_sin (a w : ℂ) {b : ℂ}
    (hb : b ∈ integerComplement) :
    kummerUConnectionOnLog a b w = tricomiLogarithmicNumerator ((a, w), b) / sin (π * b) := by
  have h₂ : ∀ k : ℕ, 2 - b ≠ -(k : ℂ) := fun k h =>
    forall_of_mem_integerComplement hb (2 + k) (by push_cast; linear_combination -h)
  have hg := Gamma_mul_Gamma_one_sub b
  have hg₂ := Gamma_mul_Gamma_one_sub (b - 1)
  rw [show 1 - (b - 1) = 2 - b by ring, show (π : ℂ) * (b - 1) = π * b - π by ring,
    sin_sub_pi] at hg₂
  simp only [kummerUConnectionOnLog_def, tricomiLogarithmicNumerator,
    kummerM_eq_mul_regularizedHGFun (not_neg_nat_of_mem_integerComplement hb),
    kummerM_eq_mul_regularizedHGFun h₂]
  calc
    _ = (Gamma b * Gamma (1 - b)) *
          ((Gamma (a - b + 1))⁻¹ * regularizedHGFun {a} {b} (exp w)) +
        (Gamma (b - 1) * Gamma (2 - b)) *
          ((Gamma a)⁻¹ * exp ((1 - b) * w) *
            regularizedHGFun {a - b + 1} {2 - b} (exp w)) := by ring
    _ = _ := by rw [hg, hg₂, div_neg]; ring

/-- The local expression for Tricomi's extension as a quotient of divided differences. -/
private lemma kummerUContinuedOnLog_eq_divided_difference (a w : ℂ) (n : ℤ)
    {b : ℂ} (hb : ‖b - n‖ < 1) :
    kummerUContinuedOnLog a b w =
      dslope (fun c => tricomiLogarithmicNumerator ((a, w), c)) n b /
        dslope (fun c : ℂ => sin (π * c)) n b ∧
      dslope (fun c : ℂ => sin (π * c)) n b ≠ 0 := by
  have hden : dslope (fun c : ℂ => sin (π * c)) n b ≠ 0 := by
    by_cases h : b = n
    · subst b
      have hd : HasDerivAt (fun c : ℂ => sin (π * c)) (cos (π * n) * π) n := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id (n : ℂ)).const_mul (π : ℂ)).csin
      rw [dslope_same, hd.deriv]
      have hcos : cos (π * (n : ℂ)) ≠ 0 := by
        intro hc
        have h := sin_sq_add_cos_sq (π * (n : ℂ))
        rw [hc, mul_comm (π : ℂ) (n : ℂ), sin_int_mul_pi] at h
        norm_num at h
      exact mul_ne_zero hcos (ofReal_ne_zero.mpr Real.pi_ne_zero)
    · have hnonint := mem_integerComplement_of_norm_sub_lt_one hb h
      rw [dslope_of_ne _ h, slope_def_field, mul_comm (π : ℂ) (n : ℂ), sin_int_mul_pi, sub_zero]
      exact div_ne_zero (sin_pi_mul_ne_zero hnonint) (sub_ne_zero.mpr h)
  refine ⟨?_, hden⟩
  let F := fun c => tricomiLogarithmicNumerator ((a, w), c)
  let S := fun c : ℂ => sin (π * c)
  have hFn : F n = 0 := tricomiLogarithmicNumerator_intCast a w n
  have hSn : S n = 0 := by
    dsimp only [S]
    rw [mul_comm, sin_int_mul_pi]
  have heq {c : ℂ} (hc : c ∈ integerComplement) :
      kummerUConnectionOnLog a c w = dslope F n c / dslope S n c := by
    have hcn : c ≠ n := forall_of_mem_integerComplement hc n
    rw [kummerUConnectionOnLog_eq_numerator_div_sin a w hc,
      dslope_of_ne _ hcn, dslope_of_ne _ hcn, slope_def_field, slope_def_field,
      hFn, hSn, sub_zero, sub_zero]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hcn)]
  by_cases hbn : b = n
  · subst b
    have hdF : Differentiable ℂ F := fun c =>
      ((analyticOnNhd_tricomiLogarithmicNumerator ((a, w), c) (Set.mem_univ _)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hdS : Differentiable ℂ S := by unfold S; fun_prop
    have ht := (continuousAt_dslope_same.mpr (hdF n)).div
      (continuousAt_dslope_same.mpr (hdS n))
      hden
    have hlim := (ht.tendsto.mono_left
      (nhdsWithin_le_nhds (s := integerComplement))).congr'
      (eventually_nhdsWithin_of_forall fun c hc => (heq hc).symm)
    have := integerComplement_nhdsWithin_neBot (n : ℂ)
    simpa only [Pi.div_apply] using
      (kummerUContinuedOnLog_int a w n).trans hlim.limUnder_eq
  · have hc := mem_integerComplement_of_norm_sub_lt_one hb hbn
    rw [kummerUContinuedOnLog_of_not_int _ _ _ (forall_of_mem_integerComplement hc), heq hc]

/-- The logarithmic continuation restricts to the principal Tricomi function.
Temme (7.12)–(7.15). -/
theorem kummerUContinuedOnLog_eq_principal (a b : ℂ) {w : ℂ}
    (hw : |w.im| < π) :
    kummerUContinuedOnLog a b w = kummerU a b (exp w) := by
  have hleft : -Real.pi < w.im := (abs_lt.mp hw).1
  have hright : w.im ≤ Real.pi := (abs_lt.mp hw).2.le
  by_cases hb : ∀ k : ℤ, b ≠ k
  · rw [kummerUContinuedOnLog_of_not_int _ _ _ hb,
      kummerUConnectionOnLog_eq_connection _ _ hleft hright,
      kummerU_eq_connection a b _ hb]
  · rw [kummerUContinuedOnLog_def, ite_eq_right hb]
    have := integerComplement_nhdsWithin_neBot b
    have ht := tendsto_kummerUConnection a b (exp_ne_zero w)
    exact (ht.congr' (Filter.Eventually.of_forall fun c =>
      (kummerUConnectionOnLog_eq_connection a c hleft hright).symm)).limUnder_eq

/-- The continued function is analytic in the logarithmic argument and both parameters.
Temme (7.12)–(7.15). -/
theorem analyticAt_kummerUContinuedOnLog (a b w : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => kummerUContinuedOnLog p.1 p.2.1 p.2.2)
      (a, b, w) := by
  let F := tricomiLogarithmicNumerator
  let S := fun c : ℂ => sin (π * c)
  let P := fun p : ℂ × ℂ × ℂ => ((p.1, p.2.2), p.2.1)
  have hP : AnalyticAt ℂ P (a, b, w) :=
    (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)).prod
      (analyticAt_fst.comp analyticAt_snd)
  by_cases hb : b ∈ integerComplement
  · have hF : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => F (P p)) (a, b, w) :=
      (analyticOnNhd_tricomiLogarithmicNumerator ((a, w), b) (Set.mem_univ _)).comp_of_eq
        hP rfl
    have hS : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => S p.2.1) (a, b, w) := by
      exact analyticAt_sin.comp_of_eq
        (analyticAt_const.fun_mul (analyticAt_fst.comp analyticAt_snd)) rfl
    apply (hF.fun_div hS (sin_pi_mul_ne_zero hb)).congr
    have hopen : IsOpen ((fun p : ℂ × ℂ × ℂ => p.2.1) ⁻¹' integerComplement) :=
      (Complex.isOpen_compl_range_intCast).preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hb] with p hp
    rw [kummerUContinuedOnLog_of_not_int _ _ _ (forall_of_mem_integerComplement hp),
      kummerUConnectionOnLog_eq_numerator_div_sin _ _ hp]
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℂ) = b := by
      by_contra h
      exact hb fun ⟨k, hk⟩ => h ⟨k, hk⟩
    subst b
    have hdsn : Differentiable ℂ (dslope S n) := by
      rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
      unfold S
      exact (show Differentiable ℂ (fun c : ℂ => sin (π * c)) by fun_prop).differentiableOn
    have hD := analyticOnNhd_dslope_snd (V := ℂ × ℂ) (F := tricomiLogarithmicNumerator)
      analyticOnNhd_tricomiLogarithmicNumerator (n : ℂ)
    have hnum := (hD ((a, w), (n : ℂ)) (Set.mem_univ _)).comp_of_eq hP rfl
    have hden : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => dslope S n p.2.1) (a, n, w) :=
      (hdsn.analyticAt n).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl
    have hdn := (kummerUContinuedOnLog_eq_divided_difference a w n
      (b := n) (by simp)).2
    apply (hnum.fun_div hden hdn).congr
    have hopen : IsOpen {p : ℂ × ℂ × ℂ | ‖p.2.1 - (n : ℂ)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (by simp :
      ((a, n, w) : ℂ × ℂ × ℂ) ∈ {p : ℂ × ℂ × ℂ | ‖p.2.1 - (n : ℂ)‖ < 1})] with p hp
    simpa only [Function.comp_def, P, S] using
      (kummerUContinuedOnLog_eq_divided_difference p.1 p.2.2 n hp).1.symm

/-- The whole noninteger-parameter connection formula converges at every second parameter.
Temme (7.14)–(7.15). -/
theorem tendsto_kummerUContinuedOnLog (a b w : ℂ) :
    Tendsto (fun c : ℂ => kummerUConnectionOnLog a c w) (𝓝[integerComplement] b)
      (𝓝 (kummerUContinuedOnLog a b w)) := by
  have hA : AnalyticAt ℂ (fun c : ℂ => kummerUContinuedOnLog a c w) b :=
    (analyticAt_kummerUContinuedOnLog a b w).comp_of_eq
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  refine (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  exact eventually_nhdsWithin_of_forall fun c hc =>
    kummerUContinuedOnLog_of_not_int _ _ _ (forall_of_mem_integerComplement hc)

/-- Tricomi's complete expansion on every closed subsector of the full lifted sector.
All fixed complex first and second parameters, including integer second parameters, are
included. Temme (7.13), pages 175–177. -/
theorem hasAsymptoticExpansion_kummerUContinuedOnLog (a b : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 3 * π / 2) :
    HasAsymptoticExpansion (logSector (3 * π / 2 - δ))
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + a) * w))
      (tricomiCoeff a b) (kummerUContinuedOnLog a b) := by
  sorry

end DLMF.Confluent
