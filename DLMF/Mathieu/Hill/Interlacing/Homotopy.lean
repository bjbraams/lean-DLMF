/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.Interlacing.Comparison
import all DLMF.Mathieu.Hill.Interlacing.FreeIndex
import all DLMF.Mathieu.Hill.Interlacing.Rayleigh
import all DLMF.Mathieu.Hill.SobolevModes
import all DLMF.Mathieu.Hill.SobolevOperator
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Hill interlacing along the segment of real potentials

Variational comparison makes every counting index continuous under real scaling of the
potential. The two signs cannot have a common eigenvalue, since they correspond to distinct
values of the discriminant. The strict inequalities at zero coupling therefore persist
throughout the segment.
-/

noncomputable section

open Complex Set Filter MeasureTheory TauCeti CircleSobolev Metric
open scoped Real InnerProductSpace ComplexConjugate Topology NNReal

namespace DLMF.Mathieu

/-- Linear deformation from the zero potential to Q. -/
private def hillScaled (Q : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ := t * Q x

/-- Real scaling preserves the Hill potential hypotheses. -/
private theorem isHillPotential_scaled {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t : ℝ) :
    IsHillPotential (fun x => (hillScaled Q t x : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hillScaled, ofReal_mul] using hQ.continuous.const_mul (t : ℂ)
  · intro x
    simp only [hillScaled, ofReal_mul]
    exact congrArg (fun z : ℂ => (t : ℂ) * z) (hQ.periodic x)
  · simp only [hillScaled, ofReal_mul, intervalIntegral.integral_const_mul, hQ.integral_eq_zero,
      mul_zero]

/-- The potential operator scales linearly with the potential. -/
private theorem hillPotentialOperator_scaled {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t : ℝ) :
    hillPotentialOperator (hillPotentialLoop (isHillPotential_scaled hQ t)) =
      (t : ℂ) • hillPotentialOperator (hillPotentialLoop hQ) := by
  have he : hillPotentialLoop (isHillPotential_scaled hQ t) =
      (t : ℂ) • hillPotentialLoop hQ := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hillPotentialLoop_coe, ContinuousMap.smul_apply, hillPotentialLoop_coe,
      hillScaled, ofReal_mul, smul_eq_mul]
  simp only [hillPotentialOperator, he, map_smul, CircleSobolev.multiplicationOperator_smul]

/-- Estimate the quadratic form difference for two scaling parameters. -/
private theorem hillScaled_operator_diff_le {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t s : ℝ) (a : HillSobolev 2) :
    (⟪hillSobolevL2Inclusion a, hillUnshiftedOperator (isHillPotential_scaled hQ t) a -
        hillUnshiftedOperator (isHillPotential_scaled hQ s) a⟫_ℂ).re ≤
      (|t - s| * ‖hillPotentialOperator (hillPotentialLoop hQ)‖) *
        ‖hillSobolevL2Inclusion a‖ ^ 2 := by
  let V := hillPotentialOperator (hillPotentialLoop hQ)
  let x := hillSobolevL2Inclusion a
  let A (t : ℝ) := hillUnshiftedOperator (isHillPotential_scaled hQ t)
  have he : A t a - A s a = ((s - t : ℝ) : ℂ) • V x := by
    change (hillFreeOperator 0 a -
      hillPotentialOperator (hillPotentialLoop (isHillPotential_scaled hQ t)) x) -
        (hillFreeOperator 0 a -
          hillPotentialOperator (hillPotentialLoop (isHillPotential_scaled hQ s)) x) = _
    rw [hillPotentialOperator_scaled hQ t, hillPotentialOperator_scaled hQ s]
    simp only [smul_apply, ofReal_sub, sub_smul, V]
    abel
  change (⟪x, A t a - A s a⟫_ℂ).re ≤ (|t - s| * ‖V‖) * ‖x‖ ^ 2
  rw [he]
  calc
    _ ≤ ‖⟪x, ((s - t : ℝ) : ℂ) • V x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖((s - t : ℝ) : ℂ) • V x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * (|t - s| * ‖V x‖) := by
      rw [norm_smul, norm_real, Real.norm_eq_abs, abs_sub_comm s t]
    _ ≤ ‖x‖ * (|t - s| * (‖V‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (V.le_opNorm x) (abs_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- Continuity of each ordered eigenvalue along the scaling deformation. -/
private theorem continuous_hillValue_scaled {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (p : Bool × ℕ) :
    Continuous (fun t => hillValue (hillScaled Q t) p) := by
  have hL : LipschitzWith ‖hillPotentialOperator (hillPotentialLoop hQ)‖₊
      (fun t => hillValue (hillScaled Q t) p) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm]
    apply abs_le.mpr
    have hts := hillValue_le_of_operator_diff (isHillPotential_scaled hQ s)
      (isHillPotential_scaled hQ t) _ (hillScaled_operator_diff_le hQ t s) p.1 p.2
    have hst := hillValue_le_of_operator_diff (isHillPotential_scaled hQ t)
      (isHillPotential_scaled hQ s) _ (hillScaled_operator_diff_le hQ s t) p.1 p.2
    rw [abs_sub_comm s t] at hst
    rcases p with ⟨b, k⟩
    constructor <;> linarith
  exact hL.continuous

/-- Strict ordering between multiplier classes persists from the free problem. -/
private theorem hillValue_lt_of_free_lt {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p r : Bool × ℕ}
    (hs : p.1 ≠ r.1) (hzero : hillValue (fun _ : ℝ => 0) p < hillValue (fun _ : ℝ => 0) r) :
    hillValue Q p < hillValue Q r := by
  by_contra! hlast
  let f (t : ℝ) := hillValue (hillScaled Q t) p - hillValue (hillScaled Q t) r
  have hc : Continuous f := (continuous_hillValue_scaled hQ p).sub
    (continuous_hillValue_scaled hQ r)
  have hscale₀ : hillScaled Q 0 = fun _ => 0 := funext fun _ => zero_mul _
  have hscale₁ : hillScaled Q 1 = Q := funext fun _ => one_mul _
  have h₀ : f 0 ≤ 0 := by
    simpa only [f, hscale₀] using sub_nonpos.mpr hzero.le
  have h₁ : 0 ≤ f 1 := by
    simpa only [f, hscale₁] using sub_nonneg.mpr hlast
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h₀, h₁⟩
  exact hs (hillSign_eq_of_value_eq (isHillPotential_scaled hQ t) (sub_eq_zero.mp ht))

/-- Identify the periodic entries of the combined enumeration. -/
private theorem hillValue_eq_periodic (Q : ℝ → ℝ) (k : ℕ) :
    hillValue Q (false, k) = hillPeriodicEigenvalue Q k := rfl

/-- Identify the antiperiodic entries of the combined enumeration. -/
private theorem hillValue_eq_antiperiodic (Q : ℝ → ℝ) (k : ℕ) :
    hillValue Q (true, k) = hillAntiperiodicEigenvalue Q (k + 1) := by
  simp [hillValue, hillAntiperiodicEigenvalue, hillSign]

/-- Deduce Hill interlacing by comparison along the deformation. -/
private theorem hill_interlacing_of_comparison {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (k : ℕ) :
    hillPeriodicEigenvalue Q (2 * k) < hillAntiperiodicEigenvalue Q (2 * k + 1) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 1) ≤ hillAntiperiodicEigenvalue Q (2 * k + 2) ∧
      hillAntiperiodicEigenvalue Q (2 * k + 2) < hillPeriodicEigenvalue Q (2 * k + 1) ∧
      hillPeriodicEigenvalue Q (2 * k + 1) ≤ hillPeriodicEigenvalue Q (2 * k + 2) := by
  have hfree := hillFreeValue_interlace k
  have h₁ := hillValue_lt_of_free_lt hQ (by decide : false ≠ true) hfree.1
  have h₂ := monotone_hillValue hQ true (show 2 * k ≤ 2 * k + 1 by omega)
  have h₃ := hillValue_lt_of_free_lt hQ (by decide : true ≠ false) hfree.2
  have h₄ := monotone_hillValue hQ false (show 2 * k + 1 ≤ 2 * k + 2 by omega)
  exact ⟨by simpa only [hillValue_eq_periodic, hillValue_eq_antiperiodic] using h₁,
    by simpa only [hillValue_eq_antiperiodic] using h₂,
    by simpa only [hillValue_eq_periodic, hillValue_eq_antiperiodic] using h₃,
    by simpa only [hillValue_eq_periodic] using h₄⟩

end DLMF.Mathieu
