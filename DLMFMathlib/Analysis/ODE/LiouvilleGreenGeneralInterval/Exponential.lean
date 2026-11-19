/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LiouvilleGreenGeneralInterval.Data
public import Mathlib.Data.Fin.VecNotation

import DLMFMathlib.Analysis.ODE.GeneralWeightedVolterra
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Liouville–Green solutions with explicit error bounds

The phase-parametrized Volterra equation constructs solutions on arbitrary finite or
improper real intervals. Both error components obey the source's sharp exponential
variation bound and vanish at the selected endpoint. Real perturbations give real
solutions. Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 2.1 and §5,
pp. 193–206, synopsis O-6.03 and O-6.07.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff


namespace LiouvilleGreen.RealInterval.ExponentialApproximation
/-- The phase-normalized exponential comparison kernel and its first two coordinate jets. -/
def kernel {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) (x s : ℝ) : ℂ :=
  ((![ (1 - Real.exp (2 * u * (D.phase s - D.phase x))) / (2 * u),
      Real.exp (2 * u * (D.phase s - D.phase x)),
      -2 * u * Real.exp (2 * u * (D.phase s - D.phase x)) ] j : ℝ) : ℂ)

/-- The defining three exponential comparison jets. -/
theorem kernel_def {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) (x s : ℝ) :
    kernel D u j x s =
      ((![ (1 - Real.exp (2 * u * (D.phase s - D.phase x))) / (2 * u),
          Real.exp (2 * u * (D.phase s - D.phase x)),
          -2 * u * Real.exp (2 * u * (D.phase s - D.phase x)) ] j : ℝ) : ℂ) := rfl

/-- Constant weights for the phase-normalized exponential comparison jets. -/
def weight (u : ℝ) (j : Fin 3) : ℝ := ![1 / (2 * u), 1, 2 * u] j

/-- The three constant exponential comparison weights. -/
theorem weight_def (u : ℝ) (j : Fin 3) : weight u j = ![1 / (2 * u), 1, 2 * u] j := rfl

/-- The comparison weights are strictly positive at positive frequency. -/
theorem weight_pos {u : ℝ} (hu : 0 < u) (j : Fin 3) : 0 < weight u j := by
  fin_cases j <;> dsimp only [weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> positivity

/-- The actual exponential jets satisfy their constant weights on increasing phase segments. -/
theorem norm_kernel_le {a b : EReal} (D : Data a b) {u : ℝ} (hu : 0 < u) (j : Fin 3)
    {x s : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b)
    (hs : s ∈ ODE.WeightedVolterra.interval a b) (hsx : s ≤ x) :
    ‖kernel D u j x s‖ ≤ weight u j := by
  let E := Real.exp (2 * u * (D.phase s - D.phase x))
  have he0 : 0 < E := Real.exp_pos _
  have he1 : E ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (D.strictMonoOn_phase.monotoneOn hs hx hsx)))
  fin_cases j
  · dsimp only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he1) (by positivity))]
    exact div_le_div_of_nonneg_right (by linarith [he0] : 1 - E ≤ 1) (by positivity)
  · dsimp only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos he0]
    exact he1
  · dsimp only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by dsimp only [E] at he0; nlinarith [he0])]
    nlinarith [he1]

/-- Differentiating the exponential comparison kernel with respect to the parameter gives
the next coordinate jet times the positive phase derivative. -/
theorem hasDerivAt_kernel {a b : EReal} (D : Data a b) {u : ℝ} (hu : 0 < u)
    (j : Fin 2) {x : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b) (s : ℝ) :
    HasDerivAt (fun t => kernel D u j.castSucc t s)
      ((Real.sqrt (D.coefficient x) : ℂ) * kernel D u j.succ x s) x := by
  let E := fun t => Real.exp (2 * u * (D.phase s - D.phase t))
  have hdE : HasDerivAt E (-2 * u * Real.sqrt (D.coefficient x) * E x) x := by
    have H := (((D.hasDerivAt_phase x hx).const_sub (D.phase s)).const_mul (2 * u)).exp
    simpa only [E, Pi.sub_def, Pi.mul_def] using H.congr_deriv (by ring)
  fin_cases j
  · have H := ((hasDerivAt_const x (1 : ℝ)).sub hdE).div_const (2 * u)
    have hd : HasDerivAt (fun t => (1 - E t) / (2 * u))
        (Real.sqrt (D.coefficient x) * E x) x := by
      apply H.congr_deriv
      field_simp
      ring
    have Hc := hd.ofReal_comp
    simpa only [kernel, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Nat.reduceAdd,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, E,
      Complex.ofReal_mul] using Hc
  · have Hc := hdE.ofReal_comp
    simpa only [kernel, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Nat.reduceAdd,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, E,
      Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc, mul_left_comm, mul_comm] using Hc
end LiouvilleGreen.RealInterval.ExponentialApproximation

namespace LiouvilleGreen.RealInterval.ExponentialApproximation
/-- Each exponential comparison jet is jointly continuous on the triangular parameter domain. -/
theorem continuousOn_kernel {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) :
    ContinuousOn (Function.uncurry (kernel D u j))
      {p : ℝ × ℝ | p.1 ∈ ODE.WeightedVolterra.interval a b ∧
        p.2 ∈ ODE.WeightedVolterra.interval a b ∧ p.2 ≤ p.1} := by
  let S := {p : ℝ × ℝ | p.1 ∈ ODE.WeightedVolterra.interval a b ∧
    p.2 ∈ ODE.WeightedVolterra.interval a b ∧ p.2 ≤ p.1}
  have hx : ContinuousOn (fun p : ℝ × ℝ => D.phase p.1) S :=
    D.contDiffOn_phase.continuousOn.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hs : ContinuousOn (fun p : ℝ × ℝ => D.phase p.2) S :=
    D.contDiffOn_phase.continuousOn.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
  have he : ContinuousOn (fun p : ℝ × ℝ =>
      Real.exp (2 * u * (D.phase p.2 - D.phase p.1))) S :=
    Real.continuous_exp.comp_continuousOn ((hs.sub hx).const_mul (2 * u))
  fin_cases j
  · dsimp only [kernel, Function.uncurry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
    exact Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub he).div_const _)
  · dsimp only [kernel, Function.uncurry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
    exact Complex.continuous_ofReal.comp_continuousOn he
  · dsimp only [kernel, Function.uncurry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
    exact Complex.continuous_ofReal.comp_continuousOn (he.const_mul (-2 * u))
end LiouvilleGreen.RealInterval.ExponentialApproximation

namespace LiouvilleGreen.RealInterval.Data
/-- The exponential phase kernel satisfies the weighted Volterra hypotheses with constant
jet weights and actual source error density. -/
def exponentialVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) : ODE.WeightedVolterra.Data a b := by
  let p := fun x => (D.phase x : ℂ)
  let c := fun x => -D.density x / (Real.sqrt (D.coefficient x) : ℂ)
  have hs : ContinuousOn (fun x => Real.sqrt (D.coefficient x))
      (ODE.WeightedVolterra.interval a b) :=
    Real.continuous_sqrt.comp_continuousOn D.contDiffOn_coefficient.continuousOn
  have hcc : ContinuousOn c (ODE.WeightedVolterra.interval a b) :=
    D.continuousOn_density.neg.div (Complex.continuous_ofReal.comp_continuousOn hs)
      (fun x hx => Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (D.coefficient_pos x hx)).ne')
  have hpd (x : ℝ) (hx : x ∈ ODE.WeightedVolterra.interval a b) :
      deriv p x = (Real.sqrt (D.coefficient x) : ℂ) :=
    (D.hasDerivAt_ofReal_phase hx).deriv
  have hcn (x : ℝ) (hx : x ∈ ODE.WeightedVolterra.interval a b) :
      ‖c x‖ * ‖deriv p x‖ = ‖D.density x‖ := by
    have hp : 0 < Real.sqrt (D.coefficient x) := Real.sqrt_pos.mpr (D.coefficient_pos x hx)
    rw [hpd x hx]
    dsimp only [c]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      div_mul_cancel₀ _ hp.ne']
  have hci (x : ℝ) (hx : x ∈ ODE.WeightedVolterra.interval a b) :
      IntegrableOn (fun s => ‖c s‖ * ‖deriv p s‖) (ODE.WeightedVolterra.initialSegment a x) := by
    have H := (hF x hx).norm
    rw [D.referenceSegment_left hx] at H
    exact IntegrableOn.congr_fun H (fun s hs => (hcn s
      (ODE.WeightedVolterra.initialSegment_subset_interval hx hs)).symm)
        (ODE.WeightedVolterra.measurableSet_initialSegment a x)
  have hpc : ContDiffOn ℝ 2 p (ODE.WeightedVolterra.interval a b) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn D.contDiffOn_phase
  exact {
    lower_lt_upper := D.lower_lt_upper
    path := p
    exceptionalPoints := ∅
    continuousOn_path := hpc.continuousOn
    contDiffOn_path := by simpa only [Finset.coe_empty, sdiff_empty] using hpc
    deriv_path_ne_zero := fun x hx => by
      rw [hpd x hx.1]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (D.coefficient_pos x hx.1)).ne'
    kernel := ExponentialApproximation.kernel D u
    weight := fun j _ => ExponentialApproximation.weight u j
    inputWeight := fun _ => 1
    forcingCoefficient := c
    valueCoefficient := c
    derivativeCoefficient := fun _ => 0
    forcingFunction := fun _ => 1
    forcingBound := 1
    zeroWeightBound := 1 / (2 * u)
    firstWeightBound := 1
    continuousOn_weight := fun _ => continuousOn_const
    weight_pos := fun j _ _ => ExponentialApproximation.weight_pos hu j
    continuousOn_inputWeight := continuousOn_const
    inputWeight_pos := fun _ _ => one_pos
    continuousOn_kernel := ExponentialApproximation.continuousOn_kernel D u
    hasDerivWithinAt_kernel := fun j x s hx _ _ => by
      rw [hpd x hx.1]
      exact (ExponentialApproximation.hasDerivAt_kernel D hu j hx.1 s).hasDerivWithinAt
    kernel_diagonal := fun x _ => by simp [ExponentialApproximation.kernel]
    kernel_bound := fun j x s hx hs hsx => by
      rw [mul_one]
      exact ExponentialApproximation.norm_kernel_le D hu j hx hs hsx
    forcingBound_nonneg := zero_le_one
    zeroWeightBound_nonneg := by positivity
    firstWeightBound_nonneg := zero_le_one
    forcing_bound := fun _ _ => by simp only [norm_one, one_mul, le_refl]
    zeroWeight_bound := fun _ _ => by
      dsimp only [ExponentialApproximation.weight, Matrix.cons_val]
      exact (mul_one _).le
    firstWeight_bound := fun _ _ => by
      dsimp only [ExponentialApproximation.weight, Matrix.cons_val]
      exact (mul_one _).le
    continuousOn_coefficients := fun f hf => by
      simp only [Finset.coe_empty, sdiff_empty]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hcc
      · exact hcc
      · exact continuousOn_const
      · exact continuousOn_const
    integrableOn_coefficients := fun f hf x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact hci x hx
      · exact hci x hx
      · simp only [norm_zero, zero_mul, integrableOn_zero]
  }

/-- The phase, feedback coefficients and constant weights of the exponential Volterra data. -/
theorem exponentialVolterraData_def {a b : EReal} (D : Data a b) (u : ℝ) (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) :
    let V := D.exponentialVolterraData u hu hF
    V.path = (fun x => (D.phase x : ℂ)) ∧ V.exceptionalPoints = ∅ ∧
      V.kernel = ExponentialApproximation.kernel D u ∧
      V.weight = (fun j _ => ExponentialApproximation.weight u j) ∧
      V.inputWeight = (fun _ => 1) ∧
      V.forcingCoefficient = (fun x => -D.density x / (Real.sqrt (D.coefficient x) : ℂ)) ∧
      V.valueCoefficient = V.forcingCoefficient ∧ V.derivativeCoefficient = (fun _ => 0) ∧
      V.forcingFunction = (fun _ => 1) ∧ V.forcingBound = 1 ∧
      V.zeroWeightBound = 1 / (2 * u) ∧ V.firstWeightBound = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The feedback variation of the phase-parametrized exponential equation is exactly the
original absolute error-control integral, with no extra phase-speed factor. -/
theorem variation_exponentialVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    (D.exponentialVolterraData u hu hF).variation
      (D.exponentialVolterraData u hu hF).forcingCoefficient x = D.variation a x := by
  obtain ⟨hpath, _, _, _, _, hfc, _, _, _, _, _, _⟩ := D.exponentialVolterraData_def u hu hF
  rw [ODE.WeightedVolterra.Data.variation_def, D.variation_def, D.referenceSegment_left hx,
    hpath, hfc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (ODE.WeightedVolterra.measurableSet_initialSegment a x)] with s hs
  have hsD := ODE.WeightedVolterra.initialSegment_subset_interval hx hs
  have hp : 0 < Real.sqrt (D.coefficient s) := Real.sqrt_pos.mpr (D.coefficient_pos s hsD)
  rw [(D.hasDerivAt_ofReal_phase hsD).deriv, norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The exponential error and its phase-normalized derivative satisfy the exact
first-order system determined by the original error-control density. -/
theorem hasDerivAt_exponentialVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.exponentialVolterraData u hu hF).IsSolution H) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun t => (H t).1) ((Real.sqrt (D.coefficient x) : ℂ) * (H x).2) x ∧
      HasDerivAt (fun t => (H t).2)
        (-D.density x * (1 + (H x).1) -
          2 * u * (Real.sqrt (D.coefficient x) : ℂ) * (H x).2) x := by
  let V := D.exponentialVolterraData u hu hF
  obtain ⟨hpath, hexc, hker, _, _, hfc, hvc, hdc, hff, _, _, _⟩ :=
    D.exponentialVolterraData_def u hu hF
  have hxV : x ∈ ODE.WeightedVolterra.interval a b \ V.exceptionalPoints := by
    rw [hexc, Finset.coe_empty, sdiff_empty]
    exact hx
  have hpd : deriv V.path x = (Real.sqrt (D.coefficient x) : ℂ) := by
    rw [hpath]
    exact (D.hasDerivAt_ofReal_phase hx).deriv
  let F := fun s => V.forcingCoefficient s * V.forcingFunction s +
    V.valueCoefficient s * (H s).1 + V.derivativeCoefficient s * (H s).2
  have hFc (s : ℝ) : F s =
      -D.density s / (Real.sqrt (D.coefficient s) : ℂ) * (1 + (H s).1) := by
    dsimp only [F]
    rw [hvc, hfc, hdc, hff]
    dsimp only
    ring
  have hk1 : V.kernel 1 x x = 1 := by
    rw [hker]
    simp [ExponentialApproximation.kernel]
  have hk2 (s : ℝ) : V.kernel 2 x s = (-2 * u : ℂ) * V.kernel 1 x s := by
    rw [hker]
    dsimp only [ExponentialApproximation.kernel, Matrix.cons_val]
    push_cast
    ring
  have h2 : (H x).2 = ∫ s in ODE.WeightedVolterra.initialSegment a x,
      V.kernel 1 x s * F s * deriv V.path s := by
    simpa only [ODE.WeightedVolterra.Data.transform_def, F] using
      congrArg Prod.snd (hH.2.1 x hx)
  have hI : (∫ s in ODE.WeightedVolterra.initialSegment a x,
      V.kernel 2 x s * F s * deriv V.path s) = (-2 * u : ℂ) * (H x).2 := by
    calc
      _ = ∫ s in ODE.WeightedVolterra.initialSegment a x,
          (-2 * u : ℂ) * (V.kernel 1 x s * F s * deriv V.path s) := by
        apply integral_congr_ae
        filter_upwards with s
        rw [hk2 s]
        ring
      _ = (-2 * u : ℂ) * ∫ s in ODE.WeightedVolterra.initialSegment a x,
          V.kernel 1 x s * F s * deriv V.path s := integral_const_mul _ _
      _ = _ := congrArg (fun z : ℂ => (-2 * u : ℂ) * z) h2.symm
  constructor
  · have h0 : HasDerivAt (fun t => (H t).1) (deriv V.path x * (H x).2) x :=
      hH.2.2.1 x hxV
    rwa [hpd] at h0
  · have hd : HasDerivAt (fun t => (H t).2)
        (V.kernel 1 x x * F x * deriv V.path x + deriv V.path x *
          ∫ s in ODE.WeightedVolterra.initialSegment a x,
            V.kernel 2 x s * F s * deriv V.path s) x := hH.hasDerivAt_snd hxV
    rw [hk1, hpd, hI, hFc, one_mul] at hd
    apply hd.congr_deriv
    have hs : (Real.sqrt (D.coefficient x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (D.coefficient_pos x hx)).ne'
    field_simp
    ring
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The sharp self-forcing estimate gives the source constants for the exponential error
and its phase-normalized derivative. -/
theorem norm_exponentialVolterraData_solution_le {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : 0 < u) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.exponentialVolterraData u hu hF).IsSolution H) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    ‖(H x).1‖ ≤ Real.exp (D.variation a x / (2 * u)) - 1 ∧
      ‖(H x).2‖ / (2 * u) ≤ Real.exp (D.variation a x / (2 * u)) - 1 := by
  let V := D.exponentialVolterraData u hu hF
  obtain ⟨_, _, _, hw, _, _, hvc, hdc, _, hκ, hκ0, _⟩ :=
    D.exponentialVolterraData_def u hu hF
  have hself : V.forcingCoefficient = V.valueCoefficient := hvc.symm
  have hs := V.norm_isSolution_le_selfForcingBound hself hdc hH hx
  have hvar := D.variation_exponentialVolterraData u hu hF hx
  rw [hw, hκ, hκ0, hvar] at hs
  dsimp only [ExponentialApproximation.weight, Matrix.cons_val] at hs
  have hpos : 0 < 1 / (2 * u) := by positivity
  rw [ODE.WeightedVolterra.selfForcingBound_def, ite_eq_right hpos.ne'] at hs
  simp only [one_div_one_div, div_one] at hs
  have heq : 1 / (2 * u) * D.variation a x = D.variation a x / (2 * u) := by ring
  rw [heq] at hs
  constructor
  · refine ((div_le_iff₀ hpos).mp hs.1).trans_eq ?_
    field_simp
  · exact (div_le_iff₀ (by positivity : 0 < 2 * u)).mpr
      (by simpa only [mul_comm] using hs.2)

/-- Both unweighted exponential error components tend to zero at the original left endpoint. -/
theorem tendsto_exponentialVolterraData_solution_zero {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : 0 < u) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.exponentialVolterraData u hu hF).IsSolution H) :
    Tendsto (fun x => (H x).1) (D.approach a) (𝓝 0) ∧
      Tendsto (fun x => (H x).2) (D.approach a) (𝓝 0) := by
  obtain ⟨_, _, _, hw, _, _, _, _, _, _, _, _⟩ :=
    D.exponentialVolterraData_def u hu hF
  have h0 := hH.2.2.2.2.1
  have h1 := hH.2.2.2.2.2
  rw [hw] at h0 h1
  dsimp only [ExponentialApproximation.weight, Matrix.cons_val] at h0 h1
  have hc : ((1 / (2 * u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have H0 := h0.mul_const ((1 / (2 * u) : ℝ) : ℂ)
  constructor
  · rw [D.approach_def]
    simpa only [zero_mul, div_mul_cancel₀ _ hc] using H0
  · rw [D.approach_def]
    simpa only [Complex.ofReal_one, div_one] using h1
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
open scoped ComplexConjugate
/-- A real perturbation gives real canonical exponential error components. -/
theorem conj_tsum_exponentialVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x))
    (hreal : ∀ x ∈ ODE.WeightedVolterra.interval a b, (D.perturbation x).im = 0)
    {x : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    let V := D.exponentialVolterraData u hu hF
    let H := fun t => ∑' n, (V.iterate (n + 1) t - V.iterate n t)
    conj (H x).1 = (H x).1 ∧ conj (H x).2 = (H x).2 := by
  intro V H
  obtain ⟨hpath, _, hker, _, _, hfc, hvc, hdc, hff, _, _, _⟩ :=
    D.exponentialVolterraData_def u hu hF
  have hρ (s : ℝ) (hs : s ∈ ODE.WeightedVolterra.interval a b) :
      conj (D.density s) = D.density s := by
    rw [D.density_def]
    simp only [map_sub, map_div₀, Complex.conj_ofReal,
      Complex.conj_eq_iff_im.mpr (hreal s hs)]
  have hk : ∀ j t, t ∈ ODE.WeightedVolterra.interval a b →
      ∀ s ∈ ODE.WeightedVolterra.interval a b, s ≤ t →
        conj (V.kernel j t s) = V.kernel j t s := by
    intro j t _ s _ _
    rw [hker, ExponentialApproximation.kernel_def]
    exact Complex.conj_ofReal _
  have hc : ∀ f ∈ ({V.forcingCoefficient, V.valueCoefficient, V.derivativeCoefficient,
        V.forcingFunction} : Set (ℝ → ℂ)),
      ∀ s ∈ ODE.WeightedVolterra.interval a b, conj (f s) = f s := by
    intro f hf s hs
    rw [hvc, hdc, hff, hfc] at hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · simp only [map_div₀, map_neg, hρ s hs, Complex.conj_ofReal]
    · simp only [map_div₀, map_neg, hρ s hs, Complex.conj_ofReal]
    · exact map_zero _
    · exact map_one _
  have hp : ∀ s ∈ ODE.WeightedVolterra.interval a b, conj (deriv V.path s) = deriv V.path s := by
    intro s hs
    rw [hpath, (D.hasDerivAt_ofReal_phase hs).deriv]
    exact Complex.conj_ofReal _
  exact V.conj_tsum_iterate_succ_sub hk hc hp hx
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Exponential error solutions have a twice continuously differentiable value component
and a continuously differentiable phase-derivative component. -/
theorem contDiffOn_exponentialVolterraData_solution {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : 0 < u) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.exponentialVolterraData u hu hF).IsSolution H) :
    ContDiffOn ℝ 2 (fun x => (H x).1) (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 1 (fun x => (H x).2) (ODE.WeightedVolterra.interval a b) := by
  let S := ODE.WeightedVolterra.interval a b
  let r := fun x => (Real.sqrt (D.coefficient x) : ℂ)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hroot : ContDiffOn ℝ 2 r S := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (D.contDiffOn_coefficient.sqrt fun x hx => (D.coefficient_pos x hx).ne')
  have hjet {x : ℝ} (hx : x ∈ S) := D.hasDerivAt_exponentialVolterraData u hu hF hH hx
  have hεd : DifferentiableOn ℝ (fun x => (H x).1) S := fun x hx =>
    (hjet hx).1.differentiableAt.differentiableWithinAt
  have hηd : DifferentiableOn ℝ (fun x => (H x).2) S := fun x hx =>
    (hjet hx).2.differentiableAt.differentiableWithinAt
  have hεeq : EqOn (deriv (fun x => (H x).1)) (fun x => r x * (H x).2) S :=
    fun x hx => (hjet hx).1.deriv
  have hηeq : EqOn (deriv (fun x => (H x).2))
      (fun x => -D.density x * (1 + (H x).1) - 2 * u * r x * (H x).2) S :=
    fun x hx => (hjet hx).2.deriv
  have hηc : ContinuousOn
      (fun x => -D.density x * (1 + (H x).1) - 2 * u * r x * (H x).2) S :=
    (D.continuousOn_density.neg.mul (continuousOn_const.add hH.1.fst)).sub
      ((continuousOn_const.mul hroot.continuousOn).mul hH.1.snd)
  have hη : ContDiffOn ℝ 1 (fun x => (H x).2) S := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
    exact ⟨hηd, by simp, contDiffOn_zero.mpr ((continuousOn_congr hηeq).mpr hηc)⟩
  refine ⟨?_, hη⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  exact ⟨hεd, by simp, (contDiffOn_congr hεeq).mpr ((hroot.of_le (by norm_num)).mul hη)⟩

end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The exponential Liouville–Green solution normalized at the left extended endpoint,
with the original amplitude, phase and sharp variation constants. -/
theorem exists_exponential_left {a b : EReal} (D : Data a b) {u : ℝ} (hu : 0 < u)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((u ^ 2 * D.coefficient x : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) * exp (u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation a x / (2 * u)) - 1 ∧
        ‖deriv ε x‖ / (2 * u * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation a x / (2 * u)) - 1) ∧
      Tendsto ε (D.approach a) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x)) (D.approach a) (𝓝 0) ∧
      ((∀ x ∈ ODE.WeightedVolterra.interval a b, (D.perturbation x).im = 0) →
        ∀ x ∈ ODE.WeightedVolterra.interval a b, (w x).im = 0) := by
  let S := ODE.WeightedVolterra.interval a b
  let V := D.exponentialVolterraData u hu hF
  let H := fun x => ∑' n, (V.iterate (n + 1) x - V.iterate n x)
  let ε := fun x => (H x).1
  let η := fun x => (H x).2
  let A := fun x => (D.amplitude x : ℂ)
  let A' := fun x => ((deriv D.amplitude x : ℝ) : ℂ)
  let A'' := fun x => ((deriv (deriv D.amplitude) x : ℝ) : ℂ)
  let E := fun x => exp ((u : ℂ) * (D.phase x : ℂ))
  let w := fun x => A x * E x * (1 + ε x)
  let w' := fun x => E x * ((A' x + (u : ℂ) * (A x)⁻¹) * (1 + ε x) + (A x)⁻¹ * η x)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hH : V.IsSolution H := V.isSolution_tsum_iterate_succ_sub
  have hjet {x : ℝ} (hx : x ∈ S) := D.hasDerivAt_exponentialVolterraData u hu hF hH hx
  have hεc : ContDiffOn ℝ 2 ε S := (D.contDiffOn_exponentialVolterraData_solution u hu hF hH).1
  have hAc : ContDiffOn ℝ 2 A S := Complex.ofRealCLM.contDiff.comp_contDiffOn D.contDiffOn_amplitude
  have hEc : ContDiffOn ℝ 2 E S :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn D.contDiffOn_phase)).cexp
  have hwc : ContDiffOn ℝ 2 w S := (hAc.mul hEc).mul (contDiffOn_const.add hεc)
  have hA₁ : ContDiffOn ℝ 1 (deriv D.amplitude) S := by
    have ha := D.contDiffOn_amplitude
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen] at ha
    exact ha.2.2
  have hAd (x : ℝ) (hx : x ∈ S) : HasDerivAt A (A' x) x :=
    ((D.contDiffOn_amplitude.contDiffAt (hopen.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp
  have hAdd (x : ℝ) (hx : x ∈ S) : HasDerivAt A' (A'' x) x :=
    ((hA₁.contDiffAt (hopen.mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp
  have hAn (x : ℝ) (hx : x ∈ S) : A x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.amplitude_pos hx).ne'
  have hEd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt E ((u : ℂ) * (A x ^ 2)⁻¹ * E x) x := by
    have hd := ((D.hasDerivAt_ofReal_phase hx).const_mul (u : ℂ)).cexp
    apply hd.congr_deriv
    rw [← D.inv_amplitude_sq hx]
    dsimp only [E, A]
    ring
  have hεd (x : ℝ) (hx : x ∈ S) : HasDerivAt ε ((A x ^ 2)⁻¹ * η x) x := by
    have hd := (hjet hx).1
    rw [← D.inv_amplitude_sq hx] at hd
    exact hd
  have hηd (x : ℝ) (hx : x ∈ S) : HasDerivAt η
      (-(A x * A'' x - D.perturbation x * A x ^ 2) * (1 + ε x) -
        2 * u * (A x ^ 2)⁻¹ * η x) x := by
    have hd := (hjet hx).2
    rw [← D.inv_amplitude_sq hx, D.density_eq_amplitude hx] at hd
    exact hd
  have hwd (x : ℝ) (hx : x ∈ S) : HasDerivAt w (w' x) x := by
    apply (((hAd x hx).mul (hEd x hx)).mul ((hεd x hx).const_add 1)).congr_deriv
    have ha := hAn x hx
    dsimp only [w']
    simp only [Pi.mul_apply]
    field_simp [ha]
  have hwdd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt w' (((u : ℂ) ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x) x := by
    have ha := hAn x hx
    apply ((hEd x hx).mul
      ((((hAdd x hx).add (((hAd x hx).inv ha).const_mul (u : ℂ))).mul
        ((hεd x hx).const_add 1)).add (((hAd x hx).inv ha).mul (hηd x hx)))).congr_deriv
    dsimp only [w]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    field_simp [ha]
    ring
  have hnorm {x : ℝ} (hx : x ∈ S) :=
    D.norm_exponentialVolterraData_solution_le u hu hF hH hx
  have hlim := D.tendsto_exponentialVolterraData_solution_zero u hu hF hH
  refine ⟨w, ε, hwc, hεc, fun x hx => ?_, hlim.1, ?_, ?_⟩
  · refine ⟨?_, rfl, (hnorm hx).1, ?_⟩
    · have heq : deriv w =ᶠ[𝓝 x] w' := by
        filter_upwards [hopen.mem_nhds hx] with t ht
        exact (hwd t ht).deriv
      have hd : deriv (deriv w) x =
          ((u : ℂ) ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x :=
        heq.deriv_eq.trans (hwdd x hx).deriv
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hd, D.inv_amplitude_pow_four hx]
      push_cast
      rfl
    · have hs : 0 < Real.sqrt (D.coefficient x) := Real.sqrt_pos.mpr (D.coefficient_pos x hx)
      rw [(hjet hx).1.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have heq : Real.sqrt (D.coefficient x) * ‖η x‖ /
          (2 * u * Real.sqrt (D.coefficient x)) = ‖η x‖ / (2 * u) := by field_simp
      rw [heq]
      exact (hnorm hx).2
  · apply hlim.2.congr'
    rw [D.approach_def]
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun x hx => by
      dsimp only [ε]
      rw [(hjet hx).1.deriv]
      exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (D.coefficient_pos x hx)).ne')).symm
  · intro hreal x hx
    have hc : conj (ε x) = ε x :=
      (D.conj_tsum_exponentialVolterraData u hu hF hreal hx).1
    apply Complex.conj_eq_iff_im.mp
    dsimp only [w, A, E]
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, map_add, map_one, hc]
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
variable {a b : EReal}
/-- The exponential solution normalized at the endpoint from which its phase increases.
Both error components have their source constants and tend to zero at that endpoint.
Olver, Theorem 2.1 and §5, synopsis O-6.03 and O-6.07. -/
theorem exists_exponential (D : Data a b) {u : ℝ} (hu : 0 < u) (left : Bool)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment (if left then a else b) x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((u ^ 2 * D.coefficient x : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) *
          exp ((if left then (1 : ℂ) else -1) * u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation (if left then a else b) x / (2 * u)) - 1 ∧
        ‖deriv ε x‖ / (2 * u * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation (if left then a else b) x / (2 * u)) - 1) ∧
      Tendsto ε (D.approach (if left then a else b)) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x))
        (D.approach (if left then a else b)) (𝓝 0) ∧
      ((∀ x ∈ ODE.WeightedVolterra.interval a b, (D.perturbation x).im = 0) →
        ∀ x ∈ ODE.WeightedVolterra.interval a b, (w x).im = 0) := by
  cases left with
  | true =>
    simp only [↓reduceIte] at hF ⊢
    obtain ⟨w, ε, hw, hε, hsol, hlim, hdlim, hreal⟩ := D.exists_exponential_left hu hF
    refine ⟨w, ε, hw, hε, ?_, hlim, hdlim, hreal⟩
    intro x hx
    simpa only [one_mul] using hsol x hx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hF ⊢
    let R := D.reflection
    have hmap : MapsTo (fun x : ℝ => -x) (ODE.WeightedVolterra.interval a b)
        (ODE.WeightedVolterra.interval (-b) (-a)) := fun x hx =>
      ODE.WeightedVolterra.mem_interval_neg_iff.mpr (by simpa only [neg_neg] using hx)
    have hFR : ∀ y ∈ ODE.WeightedVolterra.interval (-b) (-a),
        IntegrableOn R.density (R.referenceSegment (-b) y) := by
      intro y hy
      have h := (D.integrableOn_density_reflection_iff b (-y)).mpr
        (hF (-y) (ODE.WeightedVolterra.mem_interval_neg_iff.mp hy))
      simpa only [neg_neg] using h
    obtain ⟨w, ε, hw, hε, hsol, hlim, hdlim, hreal⟩ := R.exists_exponential_left hu hFR
    obtain ⟨hRcoef, hRpert, hRphase⟩ := D.reflection_def
    have hc (x : ℝ) : R.coefficient (-x) = D.coefficient x := by
      rw [hRcoef]
      simp only [neg_neg]
    have hg (x : ℝ) : R.perturbation (-x) = D.perturbation x := by
      rw [hRpert]
      simp only [neg_neg]
    have hp (x : ℝ) : R.phase (-x) = -D.phase x := by
      rw [hRphase]
      simp only [neg_neg]
    have hA (x : ℝ) : R.amplitude (-x) = D.amplitude x := by
      rw [D.amplitude_reflection]
      simp only [neg_neg]
    have hV (x : ℝ) : R.variation (-b) (-x) = D.variation b x :=
      D.variation_reflection b x
    refine ⟨fun x => w (-x), fun x => ε (-x), hw.comp contDiff_neg.contDiffOn hmap,
      hε.comp contDiff_neg.contDiffOn hmap, fun x hx => ?_, ?_, ?_, ?_⟩
    · obtain ⟨hode, hrepr, he0, he1⟩ := hsol (-x) (hmap hx)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [iteratedDeriv_comp_neg]
        norm_num only [neg_one_sq, one_smul]
        simpa only [hc, hg] using hode
      · simpa only [hA, hp, Complex.ofReal_neg, mul_neg, neg_mul, one_mul] using hrepr
      · simpa only [hV] using he0
      · rw [deriv_comp_neg, norm_neg]
        simpa only [hc, hV] using he1
    · simpa only [Function.comp_def] using hlim.comp (D.tendsto_neg_approach b)
    · have hl := (hdlim.comp (D.tendsto_neg_approach b)).neg
      simpa only [Function.comp_def, hc, neg_zero, deriv_comp_neg, neg_div] using hl
    · intro hpert x hx
      have hr : ∀ y ∈ ODE.WeightedVolterra.interval (-b) (-a), (R.perturbation y).im = 0 := by
        intro y hy
        rw [hRpert]
        exact hpert (-y) (ODE.WeightedVolterra.mem_interval_neg_iff.mp hy)
      exact hreal hr (-x) (hmap hx)

end LiouvilleGreen.RealInterval.Data
