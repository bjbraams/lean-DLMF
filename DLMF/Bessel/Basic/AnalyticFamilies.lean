/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Joint analytic Bessel families

The regularized kernel is entire jointly in its parameter and argument. The lifted first-kind
Bessel functions are entire in the order and logarithmic argument; principal `J` is jointly
analytic on the slit plane. The second kind is entire in its order at every nonzero
principal argument, including the cut, where its consecutive-order cross product also holds.
Principal logarithms identify the lifted families with the principal functions on the slit plane.
Joint analyticity uses TauCeti's Osgood theorem through
`DLMFMathlib.Analysis.Complex.BivariateCalculus`.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- The regularized kernel `₀F̃₁(c; z)` is jointly entire in `c` and `z`. -/
theorem analyticOnNhd_regularized0F1 :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedHGFun (∅ : Multiset ℂ) {p.1} p.2)
      Set.univ := by
  exact analyticOnNhd_prod_of_continuous_of_differentiable continuous_regularized0F1
    differentiable_regularized0F1_param
    (fun c z => (analyticAt_regularized0F1 c z).differentiableAt)

/-- The first-kind Bessel function is jointly entire in its order and logarithmic argument. -/
theorem analyticOnNhd_besselJOnLog :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselJOnLog p.1 p.2) Set.univ := by
  intro p _
  have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 + 1, -((exp q.2 / 2) ^ 2))) p := by
    exact (analyticAt_fst.fun_add analyticAt_const).prod
      (((analyticAt_snd.cexp.div_const).fun_pow 2).fun_neg)
  have hpre : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 * (q.2 - Real.log 2))) p :=
    (analyticAt_fst.fun_mul (analyticAt_snd.fun_sub analyticAt_const)).cexp
  have hH := (analyticOnNhd_regularized0F1 (p.1 + 1, -((exp p.2 / 2) ^ 2))
    (mem_univ _)).comp_of_eq hmap rfl
  simpa only [besselJOnLog, Function.comp_def] using hpre.fun_mul hH

/-- The modified first-kind Bessel function is jointly entire in order and logarithmic argument. -/
theorem analyticOnNhd_besselIOnLog :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselIOnLog p.1 p.2) Set.univ := by
  intro p _
  have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 + 1, (exp q.2) ^ 2 / 4)) p := by
    exact (analyticAt_fst.fun_add analyticAt_const).prod
      ((analyticAt_snd.cexp.fun_pow 2).div_const)
  have hpre : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 * (q.2 - Real.log 2))) p :=
    (analyticAt_fst.fun_mul (analyticAt_snd.fun_sub analyticAt_const)).cexp
  have hH := (analyticOnNhd_regularized0F1 (p.1 + 1, (exp p.2) ^ 2 / 4)
    (mem_univ _)).comp_of_eq hmap rfl
  simpa only [besselIOnLog, Function.comp_def] using hpre.fun_mul hH

/-! ### `J_ν` in the order -/

/-- The first-kind Bessel function is jointly analytic in its complex order
and its argument on the principal slit plane. -/
theorem analyticOnNhd_besselJ :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselJ p.1 p.2) (univ ×ˢ slitPlane) := by
  intro p hp
  have hpow : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2 / 2) ^ q.1) p :=
    (analyticAt_snd.div_const).cpow analyticAt_fst (div_two_mem_slitPlane hp.2)
  have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 + 1, -(q.2 ^ 2 / 4))) p :=
    (analyticAt_fst.fun_add analyticAt_const).prod
      (((analyticAt_snd.fun_pow 2).div_const).fun_neg)
  have hH := (analyticOnNhd_regularized0F1
    (p.1 + 1, -(p.2 ^ 2 / 4)) (mem_univ _)).comp_of_eq hmap rfl
  simpa only [besselJ_eq_regularized, Function.comp_def] using hpow.fun_mul hH

/-- For every nonzero principal argument, `Y` is entire in its order, including integer orders
and arguments on the negative real cut. -/
theorem differentiable_besselY_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ => besselY ν z) := by
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => besselD p.1 z) univ := by
    intro p _
    exact ((differentiable_besselD hz).analyticAt p.1).comp_of_eq analyticAt_fst rfl
  have hA := analyticOnNhd_div_sin_mul_pi_extension hF (fun n _ => besselD_int n z)
  intro ν
  have h := (hA (ν, 0) (mem_univ _)).comp_of_eq
    (analyticAt_id.prod (analyticAt_const (v := (0 : ℂ)))) rfl
  simpa only [besselY, besselD, Function.comp_def, id_eq] using h.differentiableAt

/-- The consecutive-order cylinder cross product holds at every nonzero principal argument,
including the negative real cut. -/
theorem besselJ_succ_mul_besselY_sub_of_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z =
      2 / (π * z) := by
  have hJ := (differentiable_besselJ_order hz).continuous
  have hY := (differentiable_besselY_order hz).continuous
  apply Complex.eq_of_continuous_of_eq_off_int
    (((hJ.comp (continuous_id.add_const 1)).mul hY).sub
      (hJ.mul (hY.comp (continuous_id.add_const 1)))) continuous_const
  intro μ hμ
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hW : besselJ μ z * besselJ (-μ - 1) z + besselJ (μ + 1) z * besselJ (-μ) z =
      -2 * sin (μ * π) / (π * z) := by
    have hS := besselWronskianSeries_eq μ (-(z ^ 2 / 4))
    unfold besselWronskianSeries at hS
    simp only [besselJ_eq_regularized]
    rw [show -μ - 1 + 1 = -μ by ring, show -μ + 1 = 1 - μ by ring,
      show μ + 1 + 1 = μ + 2 by ring]
    have hp1 : (z / 2) ^ μ * (z / 2) ^ (-μ - 1) = 2 / z := by
      rw [← cpow_add _ _ hz2, show μ + (-μ - 1) = -1 by ring, cpow_neg_one, inv_div]
    have hp2 : (z / 2) ^ (μ + 1) * (z / 2) ^ (-μ) = z / 2 := by
      rw [← cpow_add _ _ hz2, show μ + 1 + -μ = 1 by ring, cpow_one]
    have hz' : (2 / z) * (z ^ 2 / 4) = z / 2 := by field_simp; ring
    rw [show sin (μ * π) = sin (π * μ) by ring_nf]
    linear_combination (2 / z) * hS +
      (regularizedHGFun (∅ : Multiset ℂ) {μ + 1} (-(z ^ 2 / 4)) *
        regularizedHGFun ∅ {-μ} (-(z ^ 2 / 4))) * hp1 +
      (regularizedHGFun (∅ : Multiset ℂ) {μ + 2} (-(z ^ 2 / 4)) *
        regularizedHGFun ∅ {1 - μ} (-(z ^ 2 / 4))) * hp2 -
      (regularizedHGFun (∅ : Multiset ℂ) {μ + 2} (-(z ^ 2 / 4)) *
        regularizedHGFun ∅ {1 - μ} (-(z ^ 2 / 4))) * hz'
  have hs := sin_mul_pi_ne_zero hμ
  dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_def, id_eq]
  rw [besselY_eq_of_not_int hμ, besselY_eq_of_not_int (not_int_add_one hμ),
    sin_add_one_mul_pi]
  simp only [besselD, cos_add_one_mul_pi, show -(μ + 1) = -μ - 1 by ring]
  field_simp at hW ⊢
  linear_combination -hW

/-- Principal-branch agreement for the lifted first kind,
Temme §§9.2–9.3, synopses TEM-09-01/09. -/
theorem besselJOnLog_log (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJOnLog ν (log z) = besselJ ν z := by
  have hp : exp (ν * (log z - Real.log 2)) = (z / 2) ^ ν := by
    have hz0 := slitPlane_ne_zero hz
    have hl := log_mul_ofReal 2 (by norm_num) (z / 2) (div_ne_zero hz0 (by norm_num))
    norm_num only [ofReal_ofNat] at hl
    rw [div_mul_cancel₀ _ (by norm_num)] at hl
    rw [cpow_def_of_ne_zero (div_ne_zero hz0 (by norm_num))]
    congr 1
    linear_combination ν * hl
  simp only [besselJOnLog, Complex.besselJ, exp_log (slitPlane_ne_zero hz),
    hp, Multiset.empty_eq_zero]

/-- Principal-branch agreement for the lifted second kind,
Temme §§9.3 and 9.7, synopses TEM-09-02/09. -/
theorem besselYOnLog_log (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselYOnLog ν (log z) = besselY ν z := by
  simp only [besselYOnLog, besselY, besselJOnLog_log _ hz]

/-- Principal-branch agreement for the lifted modified first kind,
Temme §§9.5 and 9.7, synopses TEM-09-06/09. -/
theorem besselIOnLog_log (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselIOnLog ν (log z) = besselI ν z := by
  have hp : exp (ν * (log z - Real.log 2)) = (z / 2) ^ ν := by
    have hz0 := slitPlane_ne_zero hz
    have hl := log_mul_ofReal 2 (by norm_num) (z / 2) (div_ne_zero hz0 (by norm_num))
    norm_num only [ofReal_ofNat] at hl
    rw [div_mul_cancel₀ _ (by norm_num)] at hl
    rw [cpow_def_of_ne_zero (div_ne_zero hz0 (by norm_num))]
    congr 1
    linear_combination ν * hl
  simp only [besselIOnLog, besselI, exp_log (slitPlane_ne_zero hz), hp]

/-- Principal-branch agreement for the lifted modified second kind,
Temme §§9.5 and 9.7, synopses TEM-09-06/09. -/
theorem besselKOnLog_log (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselKOnLog ν (log z) = besselK ν z := by
  simp only [besselKOnLog, besselK, besselIOnLog_log _ hz]

/-- The derivative of the second-kind Bessel function in terms of its adjacent lower order,
including integer orders, on the principal slit plane. -/
theorem hasDerivAt_besselY' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (besselY (ν - 1) z - ν / z * besselY ν z) z := by
  convert hasDerivAt_besselY ν hz using 1
  linear_combination -(besselY_add_sub ν hz)

end DLMF.Bessel
