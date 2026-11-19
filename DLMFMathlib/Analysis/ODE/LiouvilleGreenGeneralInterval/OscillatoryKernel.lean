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
# Oscillatory Liouville–Green kernels and endpoint error jets

At every nonzero real frequency the phase comparison kernel has constant jet weights.
The actual Volterra solution satisfies the exact error system, the sharp exponential
variation bound and the prescribed finite or improper endpoint normalization. The
coefficient is positive and twice continuously differentiable; the perturbation is complex
and continuous. Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 2.2,
pp. 196–198, synopsis O-6.04.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval.OscillatoryApproximation
/-- The oscillatory phase comparison kernel and its first two coordinate jets. -/
def kernel {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) (x s : ℝ) : ℂ :=
  ![(1 - exp (2 * I * u * (D.phase s - D.phase x))) / (2 * I * u),
    exp (2 * I * u * (D.phase s - D.phase x)),
    -(2 * I * u) * exp (2 * I * u * (D.phase s - D.phase x))] j

/-- The defining oscillatory comparison jets. -/
theorem kernel_def {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) (x s : ℝ) :
    kernel D u j x s =
      ![(1 - exp (2 * I * u * (D.phase s - D.phase x))) / (2 * I * u),
        exp (2 * I * u * (D.phase s - D.phase x)),
        -(2 * I * u) * exp (2 * I * u * (D.phase s - D.phase x))] j := rfl

/-- Constant weights for the oscillatory comparison jets. -/
def weight (u : ℝ) (j : Fin 3) : ℝ := ![1 / |u|, 1, 2 * |u|] j

/-- The three oscillatory comparison weights. -/
theorem weight_def (u : ℝ) (j : Fin 3) : weight u j = ![1 / |u|, 1, 2 * |u|] j := rfl

/-- The oscillatory comparison weights are strictly positive at nonzero frequency. -/
theorem weight_pos {u : ℝ} (hu : u ≠ 0) (j : Fin 3) : 0 < weight u j := by
  have habs : 0 < |u| := abs_pos.mpr hu
  fin_cases j <;> dsimp only [weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> positivity

/-- Oscillatory comparison jets obey their constant weights in either parameter direction. -/
theorem norm_kernel_le {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    (j : Fin 3) (x s : ℝ) : ‖kernel D u j x s‖ ≤ weight u j := by
  have habs : 0 < |u| := abs_pos.mpr hu
  have he : ‖exp (2 * I * u * (D.phase s - D.phase x))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hk : ‖(2 * I * u : ℂ)‖ = 2 * |u| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  fin_cases j
  · dsimp only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [norm_div, hk]
    calc
      _ ≤ (‖(1 : ℂ)‖ + ‖exp (2 * I * u * (D.phase s - D.phase x))‖) / (2 * |u|) :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ = 1 / |u| := by rw [norm_one, he]; field_simp; norm_num
  · simpa only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] using he.le
  · dsimp only [kernel, weight, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [norm_mul, norm_neg, hk, he, mul_one]

/-- Differentiating a phase comparison jet gives the next jet times the phase derivative. -/
theorem hasDerivAt_kernel {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    (j : Fin 2) {x : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b) (s : ℝ) :
    HasDerivAt (fun t => kernel D u j.castSucc t s)
      ((Real.sqrt (D.coefficient x) : ℂ) * kernel D u j.succ x s) x := by
  let E := fun t => exp (2 * I * u * (D.phase s - D.phase t))
  have hdE : HasDerivAt E
      (-(2 * I * u) * Real.sqrt (D.coefficient x) * E x) x := by
    have hd := (((D.hasDerivAt_ofReal_phase hx).const_sub (D.phase s : ℂ)).const_mul
      (2 * I * u)).cexp
    exact hd.congr_deriv (by ring)
  have hk : (2 * I * u : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr hu)
  fin_cases j
  · change HasDerivAt (fun t => (1 - E t) / (2 * I * u))
      ((Real.sqrt (D.coefficient x) : ℂ) * E x) x
    apply (((hasDerivAt_const x (1 : ℂ)).sub hdE).div_const (2 * I * u)).congr_deriv
    field_simp [hk, ofReal_ne_zero.mpr hu]; ring
  · change HasDerivAt E ((Real.sqrt (D.coefficient x) : ℂ) *
      (-(2 * I * u) * E x)) x
    exact hdE.congr_deriv (by ring)

/-- The oscillatory kernel jets are jointly continuous on the phase-parameter square. -/
theorem continuousOn_kernel {a b : EReal} (D : Data a b) (u : ℝ) (j : Fin 3) :
    ContinuousOn (fun p : ℝ × ℝ => kernel D u j p.1 p.2)
      (ODE.WeightedVolterra.interval a b ×ˢ ODE.WeightedVolterra.interval a b) := by
  let S := ODE.WeightedVolterra.interval a b ×ˢ ODE.WeightedVolterra.interval a b
  have hx : ContinuousOn (fun p : ℝ × ℝ => (D.phase p.1 : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (D.contDiffOn_phase.continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1))
  have hs : ContinuousOn (fun p : ℝ × ℝ => (D.phase p.2 : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (D.contDiffOn_phase.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  have hE : ContinuousOn
      (fun p : ℝ × ℝ => exp (2 * I * u * (D.phase p.2 - D.phase p.1))) S :=
    ((hs.sub hx).const_mul (2 * I * u)).cexp
  fin_cases j
  · exact (continuousOn_const.sub hE).div_const _
  · exact hE
  · exact hE.const_mul _
end LiouvilleGreen.RealInterval.OscillatoryApproximation

namespace LiouvilleGreen.RealInterval.Data
/-- The oscillatory phase kernel satisfies the weighted Volterra hypotheses with constant
jet weights and actual source error density. -/
def oscillatoryVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) : ODE.WeightedVolterra.Data a b := by
  have habs : 0 < |u| := abs_pos.mpr hu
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
    kernel := OscillatoryApproximation.kernel D u
    weight := fun j _ => OscillatoryApproximation.weight u j
    inputWeight := fun _ => 1
    forcingCoefficient := c
    valueCoefficient := c
    derivativeCoefficient := fun _ => 0
    forcingFunction := fun _ => 1
    forcingBound := 1
    zeroWeightBound := 1 / |u|
    firstWeightBound := 1
    continuousOn_weight := fun _ => continuousOn_const
    weight_pos := fun j _ _ => OscillatoryApproximation.weight_pos hu j
    continuousOn_inputWeight := continuousOn_const
    inputWeight_pos := fun _ _ => one_pos
    continuousOn_kernel := fun j =>
      (OscillatoryApproximation.continuousOn_kernel D u j).mono fun _ hp => ⟨hp.1, hp.2.1⟩
    hasDerivWithinAt_kernel := fun j x s hx _ _ => by
      rw [hpd x hx.1]
      exact (OscillatoryApproximation.hasDerivAt_kernel D hu j hx.1 s).hasDerivWithinAt
    kernel_diagonal := fun x _ => by simp [OscillatoryApproximation.kernel]
    kernel_bound := fun j x s _ _ _ => by
      rw [mul_one]
      exact OscillatoryApproximation.norm_kernel_le D hu j x s
    forcingBound_nonneg := zero_le_one
    zeroWeightBound_nonneg := by positivity
    firstWeightBound_nonneg := zero_le_one
    forcing_bound := fun _ _ => by simp only [norm_one, one_mul, le_refl]
    zeroWeight_bound := fun _ _ => by
      dsimp only [OscillatoryApproximation.weight, Matrix.cons_val]
      exact (mul_one _).le
    firstWeight_bound := fun _ _ => by
      dsimp only [OscillatoryApproximation.weight, Matrix.cons_val]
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

/-- The phase, feedback coefficients and constant weights of the oscillatory Volterra data. -/
theorem oscillatoryVolterraData_def {a b : EReal} (D : Data a b) (u : ℝ) (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) :
    let V := D.oscillatoryVolterraData u hu hF
    V.path = (fun x => (D.phase x : ℂ)) ∧ V.exceptionalPoints = ∅ ∧
      V.kernel = OscillatoryApproximation.kernel D u ∧
      V.weight = (fun j _ => OscillatoryApproximation.weight u j) ∧
      V.inputWeight = (fun _ => 1) ∧
      V.forcingCoefficient = (fun x => -D.density x / (Real.sqrt (D.coefficient x) : ℂ)) ∧
      V.valueCoefficient = V.forcingCoefficient ∧ V.derivativeCoefficient = (fun _ => 0) ∧
      V.forcingFunction = (fun _ => 1) ∧ V.forcingBound = 1 ∧
      V.zeroWeightBound = 1 / |u| ∧ V.firstWeightBound = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The feedback variation of the phase-parametrized oscillatory equation is exactly the
original absolute error-control integral, with no extra phase-speed factor. -/
theorem variation_oscillatoryVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    (D.oscillatoryVolterraData u hu hF).variation
      (D.oscillatoryVolterraData u hu hF).forcingCoefficient x = D.variation a x := by
  obtain ⟨hpath, _, _, _, _, hfc, _, _, _, _, _, _⟩ := D.oscillatoryVolterraData_def u hu hF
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
/-- The oscillatory error and its phase-normalized derivative satisfy the exact
first-order system determined by the original error-control density. -/
theorem hasDerivAt_oscillatoryVolterraData {a b : EReal} (D : Data a b) (u : ℝ) (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.oscillatoryVolterraData u hu hF).IsSolution H) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun t => (H t).1) ((Real.sqrt (D.coefficient x) : ℂ) * (H x).2) x ∧
      HasDerivAt (fun t => (H t).2)
        (-D.density x * (1 + (H x).1) -
          2 * I * u * (Real.sqrt (D.coefficient x) : ℂ) * (H x).2) x := by
  let V := D.oscillatoryVolterraData u hu hF
  obtain ⟨hpath, hexc, hker, _, _, hfc, hvc, hdc, hff, _, _, _⟩ :=
    D.oscillatoryVolterraData_def u hu hF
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
    simp [OscillatoryApproximation.kernel]
  have hk2 (s : ℝ) : V.kernel 2 x s = (-(2 * I * u) : ℂ) * V.kernel 1 x s := by
    rw [hker]
    dsimp only [OscillatoryApproximation.kernel, Matrix.cons_val]
  have h2 : (H x).2 = ∫ s in ODE.WeightedVolterra.initialSegment a x,
      V.kernel 1 x s * F s * deriv V.path s := by
    simpa only [ODE.WeightedVolterra.Data.transform_def, F] using
      congrArg Prod.snd (hH.2.1 x hx)
  have hI : (∫ s in ODE.WeightedVolterra.initialSegment a x,
      V.kernel 2 x s * F s * deriv V.path s) = (-(2 * I * u) : ℂ) * (H x).2 := by
    calc
      _ = ∫ s in ODE.WeightedVolterra.initialSegment a x,
          (-(2 * I * u) : ℂ) * (V.kernel 1 x s * F s * deriv V.path s) := by
        apply integral_congr_ae
        filter_upwards with s
        rw [hk2 s]
        ring
      _ = (-(2 * I * u) : ℂ) * ∫ s in ODE.WeightedVolterra.initialSegment a x,
          V.kernel 1 x s * F s * deriv V.path s := integral_const_mul _ _
      _ = _ := congrArg (fun z : ℂ => (-(2 * I * u) : ℂ) * z) h2.symm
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
/-- The sharp self-forcing estimate gives the source constants for the oscillatory error
and its phase-normalized derivative. -/
theorem norm_oscillatoryVolterraData_solution_le {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : u ≠ 0) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.oscillatoryVolterraData u hu hF).IsSolution H) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    ‖(H x).1‖ ≤ Real.exp (D.variation a x / |u|) - 1 ∧
      ‖(H x).2‖ / |u| ≤ Real.exp (D.variation a x / |u|) - 1 := by
  have habs : 0 < |u| := abs_pos.mpr hu
  let V := D.oscillatoryVolterraData u hu hF
  obtain ⟨_, _, _, hw, _, _, hvc, hdc, _, hκ, hκ0, _⟩ :=
    D.oscillatoryVolterraData_def u hu hF
  have hself : V.forcingCoefficient = V.valueCoefficient := hvc.symm
  have hs := V.norm_isSolution_le_selfForcingBound hself hdc hH hx
  have hvar := D.variation_oscillatoryVolterraData u hu hF hx
  rw [hw, hκ, hκ0, hvar] at hs
  dsimp only [OscillatoryApproximation.weight, Matrix.cons_val] at hs
  have hpos : 0 < 1 / |u| := by positivity
  rw [ODE.WeightedVolterra.selfForcingBound_def, ite_eq_right hpos.ne'] at hs
  simp only [one_div_one_div, div_one] at hs
  have heq : 1 / |u| * D.variation a x = D.variation a x / |u| := by ring
  rw [heq] at hs
  constructor
  · refine ((div_le_iff₀ hpos).mp hs.1).trans_eq ?_
    field_simp
  · exact (div_le_iff₀ (by positivity : 0 < |u|)).mpr
      (by simpa only [mul_comm] using hs.2)

/-- Both unweighted oscillatory error components tend to zero at the original left endpoint. -/
theorem tendsto_oscillatoryVolterraData_solution_zero {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : u ≠ 0) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.oscillatoryVolterraData u hu hF).IsSolution H) :
    Tendsto (fun x => (H x).1) (D.approach a) (𝓝 0) ∧
      Tendsto (fun x => (H x).2) (D.approach a) (𝓝 0) := by
  have habs : 0 < |u| := abs_pos.mpr hu
  obtain ⟨_, _, _, hw, _, _, _, _, _, _, _, _⟩ :=
    D.oscillatoryVolterraData_def u hu hF
  have h0 := hH.2.2.2.2.1
  have h1 := hH.2.2.2.2.2
  rw [hw] at h0 h1
  dsimp only [OscillatoryApproximation.weight, Matrix.cons_val] at h0 h1
  have hc : ((1 / |u| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have H0 := h0.mul_const ((1 / |u| : ℝ) : ℂ)
  constructor
  · rw [D.approach_def]
    simpa only [zero_mul, div_mul_cancel₀ _ hc] using H0
  · rw [D.approach_def]
    simpa only [Complex.ofReal_one, div_one] using h1
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Oscillatory error solutions have a twice continuously differentiable value component
and a continuously differentiable phase-derivative component. -/
theorem contDiffOn_oscillatoryVolterraData_solution {a b : EReal} (D : Data a b) (u : ℝ)
    (hu : u ≠ 0) (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) {H : ℝ → ℂ × ℂ}
    (hH : (D.oscillatoryVolterraData u hu hF).IsSolution H) :
    ContDiffOn ℝ 2 (fun x => (H x).1) (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 1 (fun x => (H x).2) (ODE.WeightedVolterra.interval a b) := by
  let S := ODE.WeightedVolterra.interval a b
  let r := fun x => (Real.sqrt (D.coefficient x) : ℂ)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hroot : ContDiffOn ℝ 2 r S := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (D.contDiffOn_coefficient.sqrt fun x hx => (D.coefficient_pos x hx).ne')
  have hjet {x : ℝ} (hx : x ∈ S) := D.hasDerivAt_oscillatoryVolterraData u hu hF hH hx
  have hεd : DifferentiableOn ℝ (fun x => (H x).1) S := fun x hx =>
    (hjet hx).1.differentiableAt.differentiableWithinAt
  have hηd : DifferentiableOn ℝ (fun x => (H x).2) S := fun x hx =>
    (hjet hx).2.differentiableAt.differentiableWithinAt
  have hεeq : EqOn (deriv (fun x => (H x).1)) (fun x => r x * (H x).2) S :=
    fun x hx => (hjet hx).1.deriv
  have hηeq : EqOn (deriv (fun x => (H x).2))
      (fun x => -D.density x * (1 + (H x).1) - 2 * I * u * r x * (H x).2) S :=
    fun x hx => (hjet hx).2.deriv
  have hηc : ContinuousOn
      (fun x => -D.density x * (1 + (H x).1) - 2 * I * u * r x * (H x).2) S :=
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
/-- The oscillatory Liouville–Green solution normalized at the left extended endpoint,
with the original amplitude, phase and sharp variation constants. -/
theorem exists_oscillatory_left {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) :
    ∃ w ε : ℝ → ℂ,
      ContDiffOn ℝ 2 w (ODE.WeightedVolterra.interval a b) ∧
      ContDiffOn ℝ 2 ε (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        iteratedDeriv 2 w x = ((-(u ^ 2 * D.coefficient x) : ℝ) + D.perturbation x) * w x ∧
        w x = (D.amplitude x : ℂ) * exp (I * u * D.phase x) * (1 + ε x) ∧
        ‖ε x‖ ≤ Real.exp (D.variation a x / |u|) - 1 ∧
        ‖deriv ε x‖ / (|u| * Real.sqrt (D.coefficient x)) ≤
          Real.exp (D.variation a x / |u|) - 1) ∧
      Tendsto ε (D.approach a) (𝓝 0) ∧
      Tendsto (fun x => deriv ε x / Real.sqrt (D.coefficient x)) (D.approach a) (𝓝 0) := by
  let κ : ℂ := I * u
  let S := ODE.WeightedVolterra.interval a b
  let V := D.oscillatoryVolterraData u hu hF
  let H := fun x => ∑' n, (V.iterate (n + 1) x - V.iterate n x)
  let ε := fun x => (H x).1
  let η := fun x => (H x).2
  let A := fun x => (D.amplitude x : ℂ)
  let A' := fun x => ((deriv D.amplitude x : ℝ) : ℂ)
  let A'' := fun x => ((deriv (deriv D.amplitude) x : ℝ) : ℂ)
  let E := fun x => exp (κ * (D.phase x : ℂ))
  let w := fun x => A x * E x * (1 + ε x)
  let w' := fun x => E x * ((A' x + κ * (A x)⁻¹) * (1 + ε x) + (A x)⁻¹ * η x)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hH : V.IsSolution H := V.isSolution_tsum_iterate_succ_sub
  have hjet {x : ℝ} (hx : x ∈ S) := D.hasDerivAt_oscillatoryVolterraData u hu hF hH hx
  have hεc : ContDiffOn ℝ 2 ε S := (D.contDiffOn_oscillatoryVolterraData_solution u hu hF hH).1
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
      HasDerivAt E (κ * (A x ^ 2)⁻¹ * E x) x := by
    have hd := ((D.hasDerivAt_ofReal_phase hx).const_mul κ).cexp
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
        2 * I * u * (A x ^ 2)⁻¹ * η x) x := by
    have hd := (hjet hx).2
    rw [← D.inv_amplitude_sq hx, D.density_eq_amplitude hx] at hd
    exact hd
  have hwd (x : ℝ) (hx : x ∈ S) : HasDerivAt w (w' x) x := by
    apply (((hAd x hx).mul (hEd x hx)).mul ((hεd x hx).const_add 1)).congr_deriv
    have ha := hAn x hx
    dsimp only [w']
    simp only [Pi.mul_apply]
    dsimp only [κ]
    field_simp [ha]
  have hwdd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt w' ((κ ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x) x := by
    have ha := hAn x hx
    apply ((hEd x hx).mul
      ((((hAdd x hx).add (((hAd x hx).inv ha).const_mul κ)).mul
        ((hεd x hx).const_add 1)).add (((hAd x hx).inv ha).mul (hηd x hx)))).congr_deriv
    dsimp only [w]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    dsimp only [κ]
    field_simp [ha]
    ring
  have hnorm {x : ℝ} (hx : x ∈ S) :=
    D.norm_oscillatoryVolterraData_solution_le u hu hF hH hx
  have hlim := D.tendsto_oscillatoryVolterraData_solution_zero u hu hF hH
  refine ⟨w, ε, hwc, hεc, fun x hx => ?_, hlim.1, ?_⟩
  · refine ⟨?_, rfl, (hnorm hx).1, ?_⟩
    · have heq : deriv w =ᶠ[𝓝 x] w' := by
        filter_upwards [hopen.mem_nhds hx] with t ht
        exact (hwd t ht).deriv
      have hd : deriv (deriv w) x =
          (κ ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x :=
        heq.deriv_eq.trans (hwdd x hx).deriv
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hd, D.inv_amplitude_pow_four hx]
      dsimp only [κ]
      push_cast
      rw [mul_pow, I_sq]
      ring
    · have hs : 0 < Real.sqrt (D.coefficient x) := Real.sqrt_pos.mpr (D.coefficient_pos x hx)
      rw [(hjet hx).1.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have heq : Real.sqrt (D.coefficient x) * ‖η x‖ /
          (|u| * Real.sqrt (D.coefficient x)) = ‖η x‖ / |u| := by field_simp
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
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The canonical oscillatory error jet is normalized at the left extended endpoint and
satisfies the phase-coordinate first-order system and its sharp variation bounds. -/
theorem exists_oscillatory_error_left {a b : EReal} (D : Data a b) {u : ℝ} (hu : u ≠ 0)
    (hF : ∀ x ∈ ODE.WeightedVolterra.interval a b,
      IntegrableOn D.density (D.referenceSegment a x)) :
    ∃ ε η : ℝ → ℂ,
      ContinuousOn ε (ODE.WeightedVolterra.interval a b) ∧
      ContinuousOn η (ODE.WeightedVolterra.interval a b) ∧
      (∀ x ∈ ODE.WeightedVolterra.interval a b,
        HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        HasDerivAt η (-D.density x * (1 + ε x) -
          2 * I * u * (Real.sqrt (D.coefficient x) : ℂ) * η x) x ∧
        ‖ε x‖ ≤ Real.exp (D.variation a x / |u|) - 1 ∧
        ‖η x‖ / |u| ≤ Real.exp (D.variation a x / |u|) - 1) ∧
      Tendsto ε (D.approach a) (𝓝 0) ∧ Tendsto η (D.approach a) (𝓝 0) := by
  let V := D.oscillatoryVolterraData u hu hF
  let H := fun x => ∑' n, (V.iterate (n + 1) x - V.iterate n x)
  have hH : V.IsSolution H := V.isSolution_tsum_iterate_succ_sub
  have hlim := D.tendsto_oscillatoryVolterraData_solution_zero u hu hF hH
  refine ⟨fun x => (H x).1, fun x => (H x).2,
    hH.1.fst, hH.1.snd, fun x hx => ?_, hlim⟩
  exact ⟨(D.hasDerivAt_oscillatoryVolterraData u hu hF hH hx).1,
    (D.hasDerivAt_oscillatoryVolterraData u hu hF hH hx).2,
    D.norm_oscillatoryVolterraData_solution_le u hu hF hH hx⟩
end LiouvilleGreen.RealInterval.Data
