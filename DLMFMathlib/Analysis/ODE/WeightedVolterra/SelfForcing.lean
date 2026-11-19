/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Iteration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Ring

import DLMFMathlib.Analysis.Integral.CumulativeMoments
import DLMFMathlib.Analysis.Integral.VolterraKernel
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

import DLMFMathlib.Topology.Order.ExtendedIntervalBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp

/-!
# Sharp derivative-free self-forcing Volterra bounds

A shifted factorial Neumann estimate gives the exact exponential-minus-one majorant,
including its removable zero-coefficient value. The result is valid for general weighted
kernels, without a Green-function representation.

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 10.2, p. 220,
synopsis O-6.16.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ODE.WeightedVolterra

/-- The removable self-forcing majorant, including its zero coefficient value.
Olver, Chapter 6, Theorem 10.2, p. 220, synopsis O-6.16. -/
def selfForcingBound (κ κ₀ Φ : ℝ) : ℝ :=
  if κ₀ = 0 then κ * Φ else κ / κ₀ * (Real.exp (κ₀ * Φ) - 1)

/-- The two cases defining the self-forcing estimate. -/
theorem selfForcingBound_def (κ κ₀ Φ : ℝ) : selfForcingBound κ κ₀ Φ =
    if κ₀ = 0 then κ * Φ else κ / κ₀ * (Real.exp (κ₀ * Φ) - 1) := rfl

/-- The explicitly retained continuous value when the zero-weight coefficient vanishes. -/
@[simp] theorem selfForcingBound_zero (κ Φ : ℝ) : selfForcingBound κ 0 Φ = κ * Φ := by
  simp only [selfForcingBound, ↓reduceIte]

/-- The zero-coefficient interpretation is the limit of the full quotient.
Olver, Chapter 6, Theorem 10.2, synopsis O-6.16. -/
theorem tendsto_selfForcingBound_zero (κ Φ : ℝ) :
    Tendsto (fun κ₀ => selfForcingBound κ κ₀ Φ) (𝓝 0) (𝓝 (κ * Φ)) := by
  let f := fun t : ℝ => Real.exp (t * Φ)
  have hd : HasDerivAt f Φ 0 := by
    simpa only [f, id_eq, zero_mul, Real.exp_zero, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const Φ).exp
  have heq : (fun κ₀ => selfForcingBound κ κ₀ Φ) =
      fun κ₀ => κ * dslope f 0 κ₀ := by
    funext κ₀
    by_cases h : κ₀ = 0
    · subst κ₀
      rw [selfForcingBound_zero, dslope_same, hd.deriv]
    · rw [selfForcingBound_def, ite_eq_right h, dslope_of_ne _ h]
      simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, f, zero_mul, Real.exp_zero]
      ring
  rw [heq]
  simpa only [Pi.mul_def, dslope_same, hd.deriv] using
    ((continuousAt_const (y := κ)).mul (continuousAt_dslope_same.mpr hd.differentiableAt)).tendsto

namespace Data

/-- The feedback variation for derivative-free self-forcing is a single cumulative density. -/
theorem couplingVariation_eq_of_self_forcing {a b : EReal} (D : Data a b)
    (hself : D.forcingCoefficient = D.valueCoefficient)
    (hderiv : D.derivativeCoefficient = fun _ => 0) (t : ℝ) :
    D.couplingVariation t = D.zeroWeightBound * D.variation D.forcingCoefficient t := by
  rw [couplingVariation_def, ← hself, hderiv]
  simp only [variation_def, norm_zero, zero_mul, integral_zero, mul_zero, add_zero]

/-- Self-forcing shifts the factorial Neumann bound by one, retaining the exact exponential
primitive rather than its coarser endpoint majorant. -/
theorem norm_iterate_succ_sub_div_le_of_self_forcing {a b : EReal} (D : Data a b)
    (hself : D.forcingCoefficient = D.valueCoefficient)
    (hderiv : D.derivativeCoefficient = fun _ => 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ interval a b) :
    ‖(D.iterate (n + 1) t).1 - (D.iterate n t).1‖ / D.weight 0 t ≤
        D.forcingBound / D.zeroWeightBound * D.couplingVariation t ^ (n + 1) /
          ((n + 1).factorial : ℝ) ∧
      ‖(D.iterate (n + 1) t).2 - (D.iterate n t).2‖ / D.weight 1 t ≤
        D.forcingBound / D.zeroWeightBound * D.couplingVariation t ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by
  have hκ : 0 < D.zeroWeightBound :=
    (mul_pos (D.weight_pos 0 t ht) (D.inputWeight_pos t ht)).trans_le
      (D.zeroWeight_bound t ht)
  induction n generalizing t with
  | zero =>
    have H := (D.continuousOn_iterate_and_norm_le 0).2.2 t ht
    have heq : D.forcingBound * D.variation D.forcingCoefficient t *
        D.couplingVariation t ^ 0 / (Nat.factorial 0 : ℝ) =
        D.forcingBound / D.zeroWeightBound * D.couplingVariation t ^ (0 + 1) /
          ((0 + 1).factorial : ℝ) := by
      rw [D.couplingVariation_eq_of_self_forcing hself hderiv]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
        pow_one, Nat.factorial_one]
      field_simp [hκ.ne']
    rwa [heq] at H
  | succ n ih =>
    let E := fun u => D.forcingBound / D.zeroWeightBound *
      D.couplingVariation u ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hEi : IntegrableOn (fun u => D.couplingDensity u * E u) (initialSegment a t) := by
      refine IntegrableOn.congr_fun
        ((D.integrableOn_couplingDensity_mul_pow_couplingVariation (n + 1) ht).const_mul
          ((D.forcingBound / D.zeroWeightBound) / ((n + 1).factorial : ℝ))) ?_
        (measurableSet_initialSegment a t)
      intro u _
      dsimp only [E]
      ring
    have hE (u : ℝ) (hu : u ∈ initialSegment a t) :
        ‖(D.iterate (n + 1) u).1 - (D.iterate n u).1‖ ≤ D.weight 0 u * E u ∧
          ‖(D.iterate (n + 1) u).2 - (D.iterate n u).2‖ ≤ D.weight 1 u * E u := by
      have huD := initialSegment_subset_interval ht hu
      constructor
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 0 u huD)).mp (ih huD).1
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 1 u huD)).mp (ih huD).2
    have J := D.norm_transform_sub_div_le_integral
      ((D.continuousOn_iterate_and_norm_le (n + 1)).1.aestronglyMeasurable
        (isOpen_interval a b).measurableSet)
      ((D.continuousOn_iterate_and_norm_le n).1.aestronglyMeasurable
        (isOpen_interval a b).measurableSet) ht
      (D.integrableOn_weighted_forcing_iterate (n + 1) ht)
      (D.integrableOn_weighted_forcing_iterate n ht) hEi hE
    have hint : (∫ u in initialSegment a t, D.couplingDensity u * E u) =
        D.forcingBound / D.zeroWeightBound * D.couplingVariation t ^ (n + 1 + 1) /
          ((n + 1 + 1).factorial : ℝ) := by
      calc
        _ = (D.forcingBound / D.zeroWeightBound) / ((n + 1).factorial : ℝ) *
            ∫ u in initialSegment a t, D.couplingDensity u *
              D.couplingVariation u ^ (n + 1) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with u
          dsimp only [E]
          ring
        _ = _ := by
          rw [D.integral_couplingDensity_mul_pow_couplingVariation (n + 1) ht,
            Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
          ring
    rw [hint] at J
    simpa only [iterate_succ] using J

/-- Partial exponential bounds for the derivative-free self-forcing iterates. -/
theorem norm_iterate_div_le_of_self_forcing {a b : EReal} (D : Data a b)
    (hself : D.forcingCoefficient = D.valueCoefficient)
    (hderiv : D.derivativeCoefficient = fun _ => 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ interval a b) :
    ‖(D.iterate n t).1‖ / D.weight 0 t ≤
        D.forcingBound / D.zeroWeightBound *
          ∑ k ∈ Finset.range n, D.couplingVariation t ^ (k + 1) / ((k + 1).factorial : ℝ) ∧
      ‖(D.iterate n t).2‖ / D.weight 1 t ≤
        D.forcingBound / D.zeroWeightBound *
          ∑ k ∈ Finset.range n, D.couplingVariation t ^ (k + 1) /
            ((k + 1).factorial : ℝ) := by
  induction n with
  | zero => simp only [iterate_zero, Prod.fst_zero, Prod.snd_zero, norm_zero,
      zero_div, Finset.sum_range_zero, mul_zero, le_refl, and_self]
  | succ n ih =>
    have hδ := D.norm_iterate_succ_sub_div_le_of_self_forcing hself hderiv n ht
    have hstep (x y : ℂ) (w A B : ℝ) (hw : 0 ≤ w)
        (hx : ‖x - y‖ / w ≤ A) (hy : ‖y‖ / w ≤ B) : ‖x‖ / w ≤ A + B := by
      have hxy : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      exact (div_le_div_of_nonneg_right hxy hw).trans
        (by rw [add_div]; exact add_le_add hx hy)
    constructor
    · have J := hstep _ _ _ _ _ (D.weight_pos 0 t ht).le hδ.1 ih.1
      simpa only [Finset.sum_range_succ, mul_add, mul_div_assoc, add_comm] using J
    · have J := hstep _ _ _ _ _ (D.weight_pos 1 t ht).le hδ.2 ih.2
      simpa only [Finset.sum_range_succ, mul_add, mul_div_assoc, add_comm] using J

end Data

/-- The sharper bound for arbitrary derivative-free self-forcing kernels, not only
Green kernels arising from a fundamental solution pair.
Olver, Chapter 6, Theorem 10.2, p. 220, synopsis O-6.16. -/
theorem Data.norm_isSolution_le_selfForcingBound {a b : EReal} (D : Data a b)
    (hself : D.forcingCoefficient = D.valueCoefficient)
    (hderiv : D.derivativeCoefficient = fun _ => 0) {H : ℝ → ℂ × ℂ}
    (hH : D.IsSolution H) {t : ℝ} (ht : t ∈ interval a b) :
    ‖(H t).1‖ / D.weight 0 t ≤
        selfForcingBound D.forcingBound D.zeroWeightBound (D.variation D.forcingCoefficient t) ∧
      ‖(H t).2‖ / D.weight 1 t ≤
        selfForcingBound D.forcingBound D.zeroWeightBound
          (D.variation D.forcingCoefficient t) := by
  have hκ : 0 < D.zeroWeightBound :=
    (mul_pos (D.weight_pos 0 t ht) (D.inputWeight_pos t ht)).trans_le
      (D.zeroWeight_bound t ht)
  have he : HasSum (fun n => D.couplingVariation t ^ n / (n.factorial : ℝ))
      (Real.exp (D.couplingVariation t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he' : HasSum (fun n => D.couplingVariation t ^ (n + 1) /
      ((n + 1).factorial : ℝ)) (Real.exp (D.couplingVariation t) - 1) := by
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] using (hasSum_nat_add_iff' 1).mpr he
  have hs := he'.tendsto_sum_nat.const_mul (D.forcingBound / D.zeroWeightBound)
  have hbound (n : ℕ) := D.norm_iterate_div_le_of_self_forcing hself hderiv n ht
  have hlim := hH.tendsto_iterate ht
  have h1 : ‖(H t).1‖ / D.weight 0 t ≤
      D.forcingBound / D.zeroWeightBound * (Real.exp (D.couplingVariation t) - 1) := by
    exact le_of_tendsto_of_tendsto (hlim.fst_nhds.norm.div_const (D.weight 0 t)) hs
      (Eventually.of_forall fun n => (hbound n).1)
  have h2 : ‖(H t).2‖ / D.weight 1 t ≤
      D.forcingBound / D.zeroWeightBound * (Real.exp (D.couplingVariation t) - 1) := by
    exact le_of_tendsto_of_tendsto (hlim.snd_nhds.norm.div_const (D.weight 1 t)) hs
      (Eventually.of_forall fun n => (hbound n).2)
  simpa only [selfForcingBound_def, ite_eq_right hκ.ne',
    D.couplingVariation_eq_of_self_forcing hself hderiv] using And.intro h1 h2

end ODE.WeightedVolterra
