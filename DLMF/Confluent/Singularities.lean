/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Basic.RegularizedSeries
public import DLMFMathlib.Analysis.ODE.Singularities
public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import DLMFMathlib.Analysis.ODE.FuchsianClassification
import DLMFMathlib.Analysis.ODE.FuchsianSingularities
import DLMF.Confluent.FrobeniusPair
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Singularities and the second solution of the confluent limit equation

Kristensson, *Second Order Differential Equations*, Chapter 7, §7.1,
pp. 123–125 and §7.3, pp. 132–133. The Kummer and `0F1` equations have regular
origins (with a removable Kummer exception) and irregular infinity. The analytic
factor of the second `0F1` solution is the existing regularized series at parameter
`2-c`; its powers and Wronskian use the principal slit plane.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Confluent

/-- Kummer's origin is at most regular for every parameter pair.
Kristensson, Chapter 7, §7.1, pp. 123–125. -/
theorem kummer_linearODEAtMostRegularAt_zero (a c : ℂ) :
    LinearODEAtMostRegularAt ![fun z => -a / z, fun z => c / z - 1] 0 := by
  rw [LinearODEAtMostRegularAt, Fin.forall_fin_two]
  constructor
  · refine ⟨fun w => -a * w, by fun_prop, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Fin.val_zero, Nat.sub_zero, sub_zero, Matrix.cons_val_zero]
    have hw' : w ≠ 0 := hw
    field_simp [hw']
    ring
  · refine ⟨fun w => c - w, by fun_prop, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Fin.val_one, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num only [Nat.reduceSub, pow_one]
    have hw' : w ≠ 0 := hw
    field_simp [hw']

/-- The origin of Kummer's normalized equation is ordinary precisely in its
removable case `a=c=0`. Kristensson, Chapter 7, §7.1, pp. 123–125. -/
theorem kummer_linearODEOrdinaryAt_zero_iff (a c : ℂ) :
    LinearODEOrdinaryAt ![fun z => -a / z, fun z => c / z - 1] 0 ↔ a = 0 ∧ c = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg, heg⟩ := h 0
    obtain ⟨f, hf, hef⟩ := h 1
    have hneg : -a = 0 := ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
      hg.continuousAt (m := 1) Nat.one_pos (by simpa using heg)
    have hc : c = 0 := ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
      (g := fun w => f w + 1) (hf.continuousAt.add continuousAt_const)
      (m := 1) Nat.one_pos (by
        filter_upwards [hef] with w hw
        simpa using congrArg (fun v : ℂ => v + 1) hw)
    exact ⟨neg_eq_zero.mp hneg, hc⟩
  · rintro ⟨rfl, rfl⟩ j
    fin_cases j
    · exact ⟨fun _ => 0, analyticAt_const, by simp⟩
    · exact ⟨fun _ => -1, analyticAt_const, by simp⟩

/-- Outside its removable case the Kummer origin is strictly regular singular.
Kristensson, Chapter 7, §7.1, pp. 123–125. -/
theorem kummer_linearODERegularSingularAt_zero {a c : ℂ} (h : a ≠ 0 ∨ c ≠ 0) :
    LinearODERegularSingularAt ![fun z => -a / z, fun z => c / z - 1] 0 := by
  refine ⟨fun ho => ?_, kummer_linearODEAtMostRegularAt_zero a c⟩
  obtain ⟨ha, hc⟩ := (kummer_linearODEOrdinaryAt_zero_iff a c).mp ho
  exact h.elim (fun hne => hne ha) (fun hne => hne hc)

/-- Infinity is irregular for Kummer's equation, even when a particular solution
happens to be elementary. Kristensson, Chapter 7, §7.1, pp. 123–125. -/
theorem kummer_linearODEIrregularAtInfinity (a c : ℂ) :
    LinearODEIrregularAtInfinity ![fun z => -a / z, fun z => c / z - 1] := by
  suffices hn : ¬LinearODEAtMostRegularAtInfinity ![fun z => -a / z, fun z => c / z - 1] by
    exact ⟨fun h => hn h.atMostRegular, hn⟩
  intro h
  have hzero := h.tendsto_coefficients_zero.1
  have hneg : Tendsto (fun z : ℂ => c / z - 1) (Bornology.cobounded ℂ) (𝓝 (-1)) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_sub] using
      (tendsto_inv₀_cobounded.const_mul c).sub_const (1 : ℂ)
  exact one_ne_zero (neg_eq_zero.mp (tendsto_nhds_unique hneg hzero))

/-- The `0F1` limit equation has a strictly regular singular origin for every lower
parameter: its zeroth-order coefficient is `-1/z`. Kristensson, Chapter 7,
§7.3, pp. 132–133. -/
theorem limitFunction_linearODERegularSingularAt_zero (c : ℂ) :
    LinearODERegularSingularAt ![fun z => -(1 : ℂ) / z, fun z => c / z] 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨g, hg, heg⟩ := h 0
    have hneg : -(1 : ℂ) = 0 := ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
      hg.continuousAt (m := 1) Nat.one_pos (by simpa using heg)
    exact one_ne_zero (neg_eq_zero.mp hneg)
  · rw [LinearODEAtMostRegularAt, Fin.forall_fin_two]
    constructor
    · refine ⟨fun w => -w, by fun_prop, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Fin.val_zero, Nat.sub_zero, sub_zero, Matrix.cons_val_zero]
      have hw' : w ≠ 0 := hw
      field_simp [hw']
    · refine ⟨fun _ => c, analyticAt_const, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Fin.val_one, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num only [Nat.reduceSub, pow_one]
      have hw' : w ≠ 0 := hw
      field_simp [hw']

/-- The `0F1` limit equation has irregular infinity. Kristensson, Chapter 7,
§7.3, pp. 132–133. -/
theorem limitFunction_linearODEIrregularAtInfinity (c : ℂ) :
    LinearODEIrregularAtInfinity ![fun z => -(1 : ℂ) / z, fun z => c / z] := by
  suffices hn : ¬LinearODEAtMostRegularAtInfinity ![fun z => -(1 : ℂ) / z, fun z => c / z] by
    exact ⟨fun h => hn h.atMostRegular, hn⟩
  intro h
  have hzero := h.tendsto_coefficients_zero.2.2
  have hneg : Tendsto (fun z : ℂ => z * (-(1 : ℂ) / z)) (Bornology.cobounded ℂ)
      (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ∉ ({0} : Set ℂ) :=
      Bornology.isBounded_def.mp Bornology.isBounded_singleton
    filter_upwards [hne] with w hw
    field_simp [mem_singleton_iff.not.mp hw]
  exact one_ne_zero (neg_eq_zero.mp (tendsto_nhds_unique hneg hzero))

/-- Gauging the regularized series at `2-c` by `z^(1-c)` gives the second limit
solution. Its analytic factor satisfies the existing `regularized0F1_ode` with
parameter `2-c`. Kristensson, Chapter 7, (7.10)–(7.11), pp. 132–133. -/
theorem limitFunction_second_solution (c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    let u := fun w : ℂ => w ^ (1 - c) * regularizedHGFun ∅ {2 - c} w
    z * deriv (deriv u) z + c * deriv u z - u z = 0 := by
  have hf : AnalyticAt ℂ (regularizedHGFun (∅ : Multiset ℂ) {2 - c}) z :=
    analyticAt_regularizedHGFun_zero z
  have h := confluent_operator_cpow_mul 1 c 0 hz hf
  dsimp only at h ⊢
  simp only [zero_mul, sub_zero, one_mul, add_zero] at h
  rw [h, DLMF.Bessel.regularized0F1_ode, mul_zero]

/-- The two regularized limit solutions have Wronskian `sin(pi*c)/pi*z^(-c)`.
It is nonzero for noninteger `c`, giving the source's independent local pair.
Kristensson, Chapter 7, §7.3, pp. 132–133. -/
theorem wronskian_limitFunction_pair (c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ODE.wronskian (regularizedHGFun (∅ : Multiset ℂ) {c})
      (fun w : ℂ => w ^ (1 - c) * regularizedHGFun ∅ {2 - c} w) z =
        sin (Real.pi * c) / Real.pi * z ^ (-c) := by
  let f := regularizedHGFun (∅ : Multiset ℂ) {c}
  let g := regularizedHGFun (∅ : Multiset ℂ) {2 - c}
  have hf (w : ℂ) : AnalyticAt ℂ f w := analyticAt_regularizedHGFun_zero w
  have hg (w : ℂ) : AnalyticAt ℂ g w := analyticAt_regularizedHGFun_zero w
  let A := fun w => (1 - c) * f w * g w + w * ODE.wronskian f g w
  have hA (w : ℂ) : HasDerivAt A 0 w := by
    have hfd := (hf w).differentiableAt.hasDerivAt
    have hgd := (hg w).differentiableAt.hasDerivAt
    have hW := ODE.hasDerivAt_wronskian hfd hgd
      (hf w).deriv.differentiableAt.hasDerivAt (hg w).deriv.differentiableAt.hasDerivAt
    have hD := ((hfd.const_mul (1 - c)).mul hgd).add ((hasDerivAt_id' w).mul hW)
    refine hD.congr_deriv ?_
    have he₁ : w * deriv (deriv f) w + c * deriv f w - f w = 0 :=
      DLMF.Bessel.regularized0F1_ode c w
    have he₂ : w * deriv (deriv g) w + (2 - c) * deriv g w - g w = 0 :=
      DLMF.Bessel.regularized0F1_ode (2 - c) w
    dsimp only [ODE.wronskian, Pi.mul_apply]
    linear_combination f w * he₂ - g w * he₁
  have hconst : A z = A 0 := is_const_of_deriv_eq_zero
    (fun w => (hA w).differentiableAt) (fun w => (hA w).deriv) z 0
  have h0 (r : ℂ) : regularizedHGFun (∅ : Multiset ℂ) {r} 0 = (Gamma r)⁻¹ := by
    simp [regularizedHGFun_zero, regularizedHGFunCoeff]
  have hnorm : A 0 = sin (Real.pi * c) / Real.pi := by
    simp only [A, f, g, zero_mul, add_zero, h0]
    calc
      _ = (Gamma c)⁻¹ * ((1 - c) / Gamma ((1 - c) + 1)) := by
        rw [show 1 - c + 1 = 2 - c by ring, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [div_Gamma_add_one, ← pi_mul_inv_Gamma_mul_inv_Gamma_one_sub]
        have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hπ]
  have hpow : z ^ (1 - c) = z * z ^ (-c) := by
    rw [sub_eq_add_neg, cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]
  have harg : 1 - c - 1 = -c := by ring
  rw [← hnorm, ← hconst]
  have hD : deriv (fun w : ℂ => w ^ (1 - c) * g w) z =
      (1 - c) * z ^ (-c) * g z + z ^ (1 - c) * deriv g z := by
    rw [deriv_fun_mul (hasStrictDerivAt_cpow_const (c := 1 - c) hz).hasDerivAt.differentiableAt
      (hg z).differentiableAt, deriv_cpow_const hz, harg]
  calc
    _ = f z * deriv (fun w : ℂ => w ^ (1 - c) * g w) z -
        (z ^ (1 - c) * g z) * deriv f z := rfl
    _ = _ := by
      rw [hD, hpow]
      dsimp only [A, ODE.wronskian, Pi.mul_apply]
      ring

end DLMF.Confluent
