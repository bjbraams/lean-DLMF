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
import DLMF.Confluent.TricomiRotated
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Asymptotics.LargeArgumentU
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMFMathlib.Analysis.Integral.RayLaplace
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.Core.LogarithmicLaplace
import Mathlib.Analysis.Real.Pi.Bounds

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

open Asymptotics Complex Filter DLMF.Core MeasureTheory Set DLMF.Hypergeometric
open scoped Real Topology Interval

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

/-- The nonexponential factor of Tricomi's Laplace kernel. -/
private def tricomiLogKernel (a b t : ℂ) : ℂ :=
  t ^ (a - 1) * (1 + t) ^ (b - a - 1)

/-- The two principal powers in the kernel are holomorphic along every open slit-plane ray. -/
private theorem differentiableAt_tricomiLogKernel (a b : ℂ) {θ r : ℝ} (hθ : |θ| < π)
    (hr : 0 < r) : DifferentiableAt ℂ (tricomiLogKernel a b) ((r : ℂ) * exp (θ * I)) := by
  have harg : arg ((r : ℂ) * exp (θ * I)) = θ := by
    rw [exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2.le⟩
  have hne : arg ((r : ℂ) * exp (θ * I)) ≠ π := by rw [harg]; exact (abs_lt.mp hθ).2.ne
  have ht : (r : ℂ) * exp (θ * I) ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨hne, mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)⟩
  have hd : DifferentiableAt ℂ (fun t : ℂ => 1 + t) ((r : ℂ) * exp (θ * I)) := by fun_prop
  exact (differentiableAt_id.cpow_const ht).mul
    (hd.cpow_const (one_add_ofReal_mul_exp_mem_slitPlane hr.le hθ))

/-- The kernel has a fixed power at zero and a polynomial bound at infinity on
every closed angular interval inside the slit plane. -/
private theorem hasRayLaplaceBounds_tricomiLogKernel (a b : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    HasRayLaplaceBounds (tricomiLogKernel a b) σ a.re (Ioo (-π) π) := by
  intro θ hθ θ' hθ'
  let Φ := max |θ| |θ'|
  have hΦ0 : 0 ≤ Φ := (abs_nonneg θ).trans (le_max_left _ _)
  have hΦ : Φ < π := max_lt (abs_lt.mpr hθ) (abs_lt.mpr hθ')
  have hy (y : ℝ) (hy' : y ∈ uIcc θ θ') : |y| ≤ Φ := by
    have hl := (neg_abs_le θ).trans' (neg_le_neg (le_max_left _ _ : |θ| ≤ Φ))
    have hr := (le_abs_self θ).trans (le_max_left _ _ : |θ| ≤ Φ)
    have hl' := (neg_abs_le θ').trans' (neg_le_neg (le_max_right _ _ : |θ'| ≤ Φ))
    have hr' := (le_abs_self θ').trans (le_max_right _ _ : |θ'| ≤ Φ)
    exact abs_le.mpr ⟨(le_min hl hl').trans hy'.1, hy'.2.trans (max_le hr hr')⟩
  let β := b - a - 1
  let k := |β.re|
  obtain ⟨C, hC, hpoly⟩ := exists_norm_one_add_cpow_neg_le (-β) (θ := Φ)
    (by simpa only [abs_of_nonneg hΦ0] using hΦ)
  let E := Real.exp (π * |a.im|) * C
  have hE : 0 ≤ E := mul_nonneg (Real.exp_pos _).le hC
  have hbound (r : ℝ) (hr : 0 < r) (y : ℝ) (hyi : y ∈ uIcc θ θ') :
      ‖tricomiLogKernel a b ((r : ℂ) * exp (y * I))‖ ≤
        E * r ^ (a.re - 1) * (1 + r) ^ k := by
    have h1 := norm_cpow_le_exp (((r : ℂ) * exp (y * I))) (a - 1)
    rw [norm_mul_exp_I_eq r hr.le] at h1
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
    have h2 := hpoly r hr.le y (by simpa only [abs_of_nonneg hΦ0] using hy y hyi)
    simp only [neg_neg, neg_re, abs_neg] at h2
    rw [tricomiLogKernel, norm_mul]
    calc
      _ ≤ (r ^ (a.re - 1) * Real.exp (π * |a.im|)) * (C * (1 + r) ^ k) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [E]; ring
  obtain ⟨M, hM⟩ := exists_rpow_mul_exp_neg_le (a.re - 1 + k) hσ
  have hM0 : 0 ≤ M := (by positivity :
    0 ≤ (1 : ℝ) ^ (a.re - 1 + k) * Real.exp (-σ * 1)).trans (hM 1 le_rfl)
  let A := E * 2 ^ k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max A (A * M), hA.trans (le_max_left _ _), fun y hyi => ⟨?_, ?_⟩⟩
  · intro r hr hr1
    have hk : (1 + r) ^ k ≤ (2 : ℝ) ^ k :=
      Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
    calc
      _ ≤ E * r ^ (a.re - 1) * (1 + r) ^ k := hbound r hr y hyi
      _ ≤ E * r ^ (a.re - 1) * 2 ^ k := by gcongr
      _ = A * r ^ (a.re - 1) := by dsimp [A]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hk : (1 + r) ^ k ≤ (2 : ℝ) ^ k * r ^ k := by
      rw [← Real.mul_rpow (by norm_num) hr0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
    have hMR : r ^ (a.re - 1 + k) ≤ M * Real.exp (σ * r) := by
      have h := hM r hr
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at h
      exact (div_le_iff₀ (Real.exp_pos _)).1 h
    calc
      _ ≤ E * r ^ (a.re - 1) * (1 + r) ^ k := hbound r hr0 y hyi
      _ ≤ E * r ^ (a.re - 1) * (2 ^ k * r ^ k) := by gcongr
      _ = A * r ^ (a.re - 1 + k) := by rw [Real.rpow_add hr0]; dsimp [A]; ring
      _ ≤ A * (M * Real.exp (σ * r)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- The continued Tricomi function is its Laplace integral normalized by Gamma along
every convergent ray in the logarithmic plane. -/
private theorem kummerUContinuedOnLog_eq_rayLaplace {a b : ℂ} (ha : 0 < a.re) {θ : ℝ}
    (hθ : |θ| < π) {w : ℂ} (hw : |w.im + θ| < π / 2) :
    kummerUContinuedOnLog a b w = 1 / Gamma a * rayLaplace (tricomiLogKernel a b) θ w := by
  let S : Set ℂ := {v | |v.im + θ| < π / 2}
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSc : Convex ℝ S := by
    convert (convex_halfSpace_im_gt (r := -π / 2 - θ)).inter
      (convex_halfSpace_im_lt (r := π / 2 - θ)) using 1
    ext v
    change |v.im + θ| < π / 2 ↔ -π / 2 - θ < v.im ∧ v.im < π / 2 - θ
    rw [abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hRe (v : ℂ) (y : ℝ) (hv : |v.im + y| < π / 2) : 0 < (exp (v + y * I)).re := by
    rw [exp_add, re_cexp_mul_exp]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hv))
  have hU : AnalyticOnNhd ℂ (kummerUContinuedOnLog a b) S := fun v _ =>
    (analyticAt_kummerUContinuedOnLog a b v).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
  have hL : AnalyticOnNhd ℂ (fun v => 1 / Gamma a * rayLaplace (tricomiLogKernel a b) θ v) S := by
    apply DifferentiableOn.analyticOnNhd _ hSo
    intro v hv
    let σ := (exp (v + θ * I)).re / 2
    have hσ : 0 < σ := half_pos (hRe v θ hv)
    have hmem : v ∈ rayLaplaceDomain σ θ := ⟨hv, by dsimp [σ]; linarith [hRe v θ hv]⟩
    have hc : ContinuousOn (fun r : ℝ => tricomiLogKernel a b ((r : ℂ) * exp (θ * I)))
        (Ioi 0) := fun r hr => ((differentiableAt_tricomiLogKernel a b hθ hr).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) * exp (θ * I)) (by fun_prop)).continuousWithinAt
    have h := (differentiableOn_rayLaplace hσ.le ha (abs_lt.mp hθ) hc
      (hasRayLaplaceBounds_tricomiLogKernel a b hσ)).differentiableAt
        ((isOpen_rayLaplaceDomain σ θ).mem_nhds hmem)
    exact (h.const_mul (1 / Gamma a)).differentiableWithinAt
  have hagree (v : ℂ) (hv0 : |v.im| < π / 2) (hv : v ∈ S) :
      kummerUContinuedOnLog a b v = 1 / Gamma a * rayLaplace (tricomiLogKernel a b) θ v := by
    have h0 : 0 < (exp (v + (0 : ℝ) * I)).re := hRe v 0 (by simpa only [add_zero] using hv0)
    have ht : 0 < (exp (v + θ * I)).re := hRe v θ hv
    let σ := min (exp (v + (0 : ℝ) * I)).re (exp (v + θ * I)).re / 2
    have hσ : 0 < σ := half_pos (lt_min h0 ht)
    have h₀ : v ∈ rayLaplaceDomain σ 0 := ⟨by simpa only [add_zero] using hv0,
      (half_lt_self (lt_min h0 ht)).trans_le (min_le_left _ _)⟩
    have hθ' : v ∈ rayLaplaceDomain σ θ := ⟨hv,
      (half_lt_self (lt_min h0 ht)).trans_le (min_le_right _ _)⟩
    obtain ⟨C, hC, hB⟩ := hasRayLaplaceBounds_tricomiLogKernel a b hσ
      0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ θ (abs_lt.mp hθ)
    have hd (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : y ∈ uIcc 0 θ) :=
      differentiableAt_tricomiLogKernel a b
        ((abs_le_abs_of_mem_uIcc_zero hy).trans_lt hθ) hr
    have hEq := rayLaplace_eq_of_bounds hσ.le ha hC h₀ hθ' hd
      (fun r hr hr1 y hy => (hB y hy).1 r hr hr1) (fun r hr y hy => (hB y hy).2 r hr)
    rw [← hEq, rayLaplace_zero, kummerUContinuedOnLog_eq_principal _ _ (by linarith [Real.pi_pos]),
      kummerU_laplace ha (by simpa using h0)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun r _ => by
      dsimp [tricomiLogKernel]
      rw [neg_mul, mul_assoc])
  let v₀ : ℂ := (↑(-θ / 2 : ℝ) : ℂ) * I
  have hv₀im : v₀.im = -θ / 2 := by simp [v₀]
  have hv₀ : v₀ ∈ S := by
    change |v₀.im + θ| < π / 2
    rw [hv₀im, show -θ / 2 + θ = θ / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hv₀0 : |v₀.im| < π / 2 := by
    rw [hv₀im, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hOpen0 : IsOpen {v : ℂ | |v.im| < π / 2} := isOpen_lt (by fun_prop) continuous_const
  have hev : ∀ᶠ v in 𝓝 v₀,
      kummerUContinuedOnLog a b v = 1 / Gamma a * rayLaplace (tricomiLogKernel a b) θ v := by
    filter_upwards [hOpen0.mem_nhds hv₀0, hSo.mem_nhds hv₀] with v hv0 hv
    exact hagree v hv0 hv
  exact hU.eqOn_of_preconnected_of_eventuallyEq hL hSc.isPreconnected hv₀ hev hw

/-- Watson's expansion of the normalized ray Laplace representation on each
closed interior strip of convergence. -/
private theorem hasAsymptoticExpansion_kummerUContinuedOnLog_strip {a b : ℂ} (ha : 0 < a.re)
    {θ δ : ℝ} (hθ : |θ| < π) (hδ : 0 < δ) :
    HasAsymptoticExpansion (logStripAtTop θ δ)
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + a) * w))
      (tricomiCoeff a b) (kummerUContinuedOnLog a b) := by
  let q := tricomiLogKernel a b
  let ω := exp (θ * I)
  let β := b - a - 1
  have hθ1 : -π < θ := (abs_lt.mp hθ).1
  have hθ2 : θ < π := (abs_lt.mp hθ).2
  obtain ⟨C, hC, hB⟩ := hasRayLaplaceBounds_tricomiLogKernel a b
    (by norm_num : (0 : ℝ) < 1 / 2) θ ⟨hθ1, hθ2⟩ θ ⟨hθ1, hθ2⟩
  have hc : ContinuousOn (fun r : ℝ => q ((r : ℂ) * ω)) (Ioi 0) := fun r hr =>
    ((differentiableAt_tricomiLogKernel a b hθ hr).continuousAt.comp
      (f := fun u : ℝ => (u : ℂ) * ω) (by fun_prop)).continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-1 * r) • q ((r : ℂ) * ω)) (Ioi 0) := by
    convert integrableOn_rayLaplace_kernel (by norm_num : (0 : ℝ) ≤ 1 / 2) ha
      (z := 1) (by norm_num) hc (hB θ (by simp)).1 (hB θ (by simp)).2 using 1
    funext r
    simp only [real_smul, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_one, neg_mul, ω]
  have hF (N : ℕ) : (fun r : ℝ => q ((r : ℂ) * ω) -
      ∑ n ∈ Finset.range N, (((r : ℂ) * ω) ^ ((n : ℂ) + a - 1)) • Ring.choose β n)
      =O[𝓝[>] 0] fun r => r ^ ((N : ℝ) + a.re - 1) := by
    have hpow : (fun r : ℝ => ((r : ℂ) * ω) ^ (a - 1)) =O[𝓝[>] 0]
        fun r : ℝ => r ^ (a.re - 1) := by
      refine IsBigO.of_bound (Real.exp (π * |a.im|)) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      have h := norm_cpow_le_exp (((r : ℂ) * ω)) (a - 1)
      rw [norm_mul_exp_I_eq r hr.le θ] at h
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      simpa only [sub_re, one_re, sub_im, one_im, sub_zero,
        mul_comm (Real.exp (π * |a.im|))] using h
    refine (hpow.mul (one_add_mul_cpow_sub_sum_isBigO ω β N)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      have ht : (r : ℂ) * ω ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
      simp only [q, tricomiLogKernel, β, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show (n : ℂ) + a - 1 = a - 1 + n by ring, cpow_add _ _ ht, cpow_natCast]
      ring
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      rw [show (N : ℝ) + a.re - 1 = a.re - 1 + N by ring, Real.rpow_add hr, Real.rpow_natCast]
  have hsin : 0 < Real.sin (min δ (π / 2)) := Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ (by positivity)) (by linarith [min_le_right δ (π / 2), Real.pi_pos])
  have hW₀ := hasAsymptoticExpansion_integral_cexp_smul_rotate hθ1 hθ2.le ha hsin hint hF
  have hW := (hW₀.const_smul (1 / Gamma a)).comp_tendsto (tendsto_cexp_mul_logStripAtTop θ hδ)
  refine ((hW.smul_scale (κ := fun n => exp (θ * I * (-((n : ℂ) + a))))
    (ψ := fun n w => exp (-((n : ℂ) + a) * w)) fun n => ?_).congr' ?_).congr_coeff (congrFun ?_)
  · refine (eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_))
    have hw' : |w.im + θ| < π / 2 := lt_of_le_of_lt hw (by linarith)
    dsimp only
    have him : (w + θ * I).im = w.im + θ := by simp [mul_im]
    rw [← exp_add, cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by rw [him]; linarith [(abs_lt.mp hw').1, Real.pi_pos])
        (by rw [him]; linarith [(abs_lt.mp hw').2, Real.pi_pos]),
      ← exp_add]
    congr 1
    ring
  · refine (eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_))
    have hw' : |w.im + θ| < π / 2 := lt_of_le_of_lt hw (by linarith)
    rw [kummerUContinuedOnLog_eq_rayLaplace ha hθ hw', rayLaplace_def]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, exp_add, q]
  · funext n
    have hG := Gamma_add_nat_eq_pochhammer_mul_Gamma ha n
    have hG0 := Gamma_ne_zero_of_re_pos ha
    simp only [Pi.smul_apply, smul_eq_mul, tricomiCoeff, β]
    rw [show b - a - 1 = -(a - b + 1) by ring, ring_choose_neg_eq_pochhammer,
      show (n : ℂ) + a = a + n by ring, hG]
    have he : exp (θ * I * (-(a + n))) * exp (θ * I * (a + n)) = 1 := by
      rw [← exp_add, show θ * I * (-(a + n)) + θ * I * (a + n) = 0 by ring, exp_zero]
    calc
      _ = ((Gamma a)⁻¹ * Gamma a) *
          (exp (θ * I * (-(a + n))) * exp (θ * I * (a + n))) *
          ((-1 : ℂ) ^ n * pochhammer a n * pochhammer (a - b + 1) n / n.factorial) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hG0, he, mul_one, one_mul]

/-- The order-lowering contiguous relation continues to every logarithmic sheet. -/
private theorem kummerUContinuedOnLog_sub_one (a b w : ℂ) :
    kummerUContinuedOnLog (a - 1) b w = exp w * kummerUContinuedOnLog a (b + 1) w -
      (b - a) * kummerUContinuedOnLog a b w := by
  let F : ℂ → ℂ := kummerUContinuedOnLog (a - 1) b
  let G : ℂ → ℂ := fun v => exp v * kummerUContinuedOnLog a (b + 1) v -
    (b - a) * kummerUContinuedOnLog a b v
  have hd (c d : ℂ) : Differentiable ℂ (kummerUContinuedOnLog c d) := fun v =>
    ((analyticAt_kummerUContinuedOnLog c d v).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
  have hF : AnalyticOnNhd ℂ F univ := (hd _ _).differentiableOn.analyticOnNhd isOpen_univ
  have hG : AnalyticOnNhd ℂ G univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    exact (differentiable_exp.fun_mul (hd _ _)).fun_sub
      ((hd _ _).const_mul _) |>.differentiableOn
  have hOpen : IsOpen {v : ℂ | |v.im| < π} := isOpen_lt (by fun_prop) continuous_const
  have he : F =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [hOpen.mem_nhds (by simpa using Real.pi_pos)] with v hv
    have hv' : |v.im| < π := hv
    dsimp only [F, G]
    rw [kummerUContinuedOnLog_eq_principal _ _ hv', kummerUContinuedOnLog_eq_principal _ _ hv',
      kummerUContinuedOnLog_eq_principal _ _ hv']
    have h := kummerU_contiguous_shift_a a b (exp v) (exp_ne_zero _)
    linear_combination h
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ (mem_univ _) he (mem_univ w)

/-- Lowering the first parameter preserves the logarithmic-sector expansion. -/
private theorem hasAsymptoticExpansion_kummerUContinuedOnLog_sub_one {a b : ℂ} {α : ℝ}
    (h1 : HasAsymptoticExpansion (logSector α) (fun n w => exp (-((n : ℂ) + a) * w))
      (tricomiCoeff a (b + 1)) (kummerUContinuedOnLog a (b + 1)))
    (h2 : HasAsymptoticExpansion (logSector α) (fun n w => exp (-((n : ℂ) + a) * w))
      (tricomiCoeff a b) (kummerUContinuedOnLog a b)) :
    HasAsymptoticExpansion (logSector α) (fun n w => exp (-((n : ℂ) + (a - 1)) * w))
      (tricomiCoeff (a - 1) b) (kummerUContinuedOnLog (a - 1) b) := by
  let ψ (p : ℂ) (n : ℕ) (w : ℂ) := exp (-((n : ℂ) + p) * w)
  have he (n : ℕ) (w : ℂ) : exp w * ψ a n w = ψ (a - 1) n w := by
    dsimp only [ψ]
    rw [← exp_add]
    congr 1
    ring
  have hs (n : ℕ) (w : ℂ) : ψ a n w = ψ (a - 1) (n + 1) w := by
    dsimp only [ψ]
    congr 1
    push_cast
    ring
  have hdom (N : ℕ) : ψ a (N - 1) =O[logSector α] ψ (a - 1) N := by
    cases N with
    | zero =>
        refine IsBigO.of_bound 1 ?_
        have htop : Tendsto (fun w : ℂ => Real.exp w.re) (logSector α) atTop :=
          tendsto_comap.mono_left inf_le_left
        filter_upwards [htop.eventually_ge_atTop 1] with w hw
        rw [Nat.zero_sub, ← he, norm_mul, Complex.norm_exp w, one_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hw
    | succ M =>
        have hscale : ψ (a - 1) (M + 1) = ψ a M := funext fun w => (hs M w).symm
        simpa only [Nat.succ_sub_one, hscale] using isBigO_refl (ψ a M) (logSector α)
  intro N
  have hA := ((isBigO_refl exp (logSector α)).mul (h1 N)).congr'
    EventuallyEq.rfl (Eventually.of_forall (he N))
  have hB := ((h2 (N - 1)).trans (hdom N)).const_mul_left (b - a)
  refine (hA.sub hB).congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  have hsum : (∑ n ∈ Finset.range N, ψ (a - 1) n w * tricomiCoeff (a - 1) b n) =
      exp w * (∑ n ∈ Finset.range N, ψ a n w * tricomiCoeff a (b + 1) n) -
      (b - a) * (∑ n ∈ Finset.range (N - 1), ψ a n w * tricomiCoeff a b n) := by
    cases N with
    | zero => simp
    | succ M =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum, mul_add, Finset.mul_sum]
        have hterms : ∀ i ∈ Finset.range M,
            ψ (a - 1) (i + 1) w * tricomiCoeff (a - 1) b (i + 1) =
              exp w * (ψ a (i + 1) w * tricomiCoeff a (b + 1) (i + 1)) -
              (b - a) * (ψ a i w * tricomiCoeff a b i) := by
          intro i _
          rw [tricomiCoeff_sub_one_succ, hs i, ← he (i + 1)]
          ring
        rw [Finset.sum_congr rfl hterms, Finset.sum_sub_distrib, ← he 0]
        simp only [tricomiCoeff_zero, Nat.succ_sub_one, mul_one]
        ring
  simp only [smul_eq_mul]
  dsimp only [ψ] at hsum
  rw [hsum, kummerUContinuedOnLog_sub_one]
  ring

/-- Tricomi's complete expansion on every closed subsector of the full lifted sector.
All fixed complex first and second parameters, including integer second parameters, are
included. Temme (7.13), pages 175–177. The upper bound on `δ` retains the source's
nonempty sector. -/
theorem hasAsymptoticExpansion_kummerUContinuedOnLog (a b : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 3 * π / 2) :
    HasAsymptoticExpansion (logSector (3 * π / 2 - δ))
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + a) * w))
      (tricomiCoeff a b) (kummerUContinuedOnLog a b) := by
  have hpos {a b : ℂ} (ha : 0 < a.re) :
      HasAsymptoticExpansion (logSector (3 * π / 2 - δ))
        (fun n w => exp (-((n : ℂ) + a) * w)) (tricomiCoeff a b)
        (kummerUContinuedOnLog a b) := by
    have hd := lt_min hδ one_pos
    have hd₀ : 0 < min δ 1 / 4 := by positivity
    have hd₁ : min δ 1 ≤ 1 := min_le_right _ _
    have hθ : |π - min δ 1 / 2| < π := by
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three]
    have h₁ := hasAsymptoticExpansion_kummerUContinuedOnLog_strip ha (b := b) hθ hd₀
    have h₂ := hasAsymptoticExpansion_kummerUContinuedOnLog_strip ha (b := b) (θ := 0)
      (by simpa using Real.pi_pos) hd₀
    have h₃ := hasAsymptoticExpansion_kummerUContinuedOnLog_strip ha (b := b)
      (θ := -(π - min δ 1 / 2)) (by rwa [abs_neg]) hd₀
    exact ((h₁.sup h₂).sup h₃).mono (logSector_le_sup_logStripAtTop hδ)
  suffices h : ∀ m : ℕ, ∀ a b : ℂ, 0 < (a + m).re →
      HasAsymptoticExpansion (logSector (3 * π / 2 - δ))
        (fun n w => exp (-((n : ℂ) + a) * w)) (tricomiCoeff a b)
        (kummerUContinuedOnLog a b) by
    obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
    exact h m a b (by simp; linarith)
  intro m
  induction m with
  | zero => intro a b ha; exact hpos (by simpa using ha)
  | succ m ih =>
      intro a b ha
      have ha' : 0 < (a + 1 + m).re := by
        simp only [Nat.cast_succ, add_re, one_re, natCast_re] at ha ⊢
        linarith
      have h := hasAsymptoticExpansion_kummerUContinuedOnLog_sub_one
        (ih (a + 1) (b + 1) ha') (ih (a + 1) b ha')
      simpa only [add_sub_cancel_right] using h

end DLMF.Confluent
