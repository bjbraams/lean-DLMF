/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.UniformSpace.UniformConvergence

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


/-!
# Weighted Volterra kernels and integrable input jets

Extended-real endpoints allow finite and improper oriented paths. The kernel jet is
normalized by the path derivative; exceptional path points are finite. This module gives
the coupled integral transform, weighted input integrability, moving-cutoff continuity,
feedback-density moments, and the operator difference bound.

The mathematical setup follows Olver, *Asymptotics and Special Functions*, Chapter 6,
§10.2 and Theorems 10.1–10.2, pp. 218–220, synopsis O-6.14–O-6.16.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ODE.WeightedVolterra

/-- The real parameter interval between finite or infinite endpoints. -/
def interval (a b : EReal) : Set ℝ := {t | a < (t : EReal) ∧ (t : EReal) < b}

/-- The initial part of an oriented path parameter interval, excluding its initial end. -/
def initialSegment (a : EReal) (t : ℝ) : Set ℝ := {s | a < (s : EReal) ∧ s ≤ t}

/-- Membership in the extended-endpoint interval. -/
theorem mem_interval_iff (a b : EReal) (t : ℝ) :
    t ∈ interval a b ↔ a < (t : EReal) ∧ (t : EReal) < b := Iff.rfl

/-- Membership in the initial integration segment. -/
theorem mem_initialSegment_iff (a : EReal) (t s : ℝ) :
    s ∈ initialSegment a t ↔ a < (s : EReal) ∧ s ≤ t := Iff.rfl

/-- The real parameter interval with extended-real endpoints is open. -/
theorem isOpen_interval (a b : EReal) : IsOpen (interval a b) := by
  exact (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

/-- Every initial integration segment is measurable. -/
theorem measurableSet_initialSegment (a : EReal) (t : ℝ) :
    MeasurableSet (initialSegment a t) := by
  exact (isOpen_lt continuous_const continuous_coe_real_ereal).measurableSet.inter
    measurableSet_Iic

/-- An initial segment ending in the open parameter interval lies inside that interval. -/
theorem initialSegment_subset_interval {a b : EReal} {t : ℝ} (ht : t ∈ interval a b) :
    initialSegment a t ⊆ interval a b := by
  intro s hs
  exact ⟨hs.1, (show (s : EReal) ≤ t by exact_mod_cast hs.2).trans_lt ht.2⟩

/-- Initial integration segments are the cutoffs of the parameter interval. -/
theorem initialSegment_eq_interval_inter_Iic {a b : EReal} {t : ℝ}
    (ht : t ∈ interval a b) : initialSegment a t = interval a b ∩ Iic t := by
  ext s
  exact ⟨fun hs => ⟨initialSegment_subset_interval ht hs, hs.2⟩,
    fun hs => ⟨hs.1.1, hs.2⟩⟩

/-- The actual source kernel, derivative weights and integrable forcing data.
Olver, Chapter 6, §10.2, p. 218, synopsis O-6.14. -/
structure Data (a b : EReal) where
  lower_lt_upper : a < b
  path : ℝ → ℂ
  exceptionalPoints : Finset ℝ
  continuousOn_path : ContinuousOn path (interval a b)
  contDiffOn_path : ContDiffOn ℝ 2 path (interval a b \ exceptionalPoints)
  deriv_path_ne_zero : ∀ t ∈ interval a b \ exceptionalPoints, deriv path t ≠ 0
  kernel : Fin 3 → ℝ → ℝ → ℂ
  weight : Fin 3 → ℝ → ℝ
  inputWeight : ℝ → ℝ
  forcingCoefficient : ℝ → ℂ
  valueCoefficient : ℝ → ℂ
  derivativeCoefficient : ℝ → ℂ
  forcingFunction : ℝ → ℂ
  forcingBound : ℝ
  zeroWeightBound : ℝ
  firstWeightBound : ℝ
  continuousOn_weight : ∀ j, ContinuousOn (weight j) (interval a b)
  weight_pos : ∀ j t, t ∈ interval a b → 0 < weight j t
  continuousOn_inputWeight : ContinuousOn inputWeight (interval a b)
  inputWeight_pos : ∀ t ∈ interval a b, 0 < inputWeight t
  continuousOn_kernel : ∀ j, ContinuousOn (Function.uncurry (kernel j))
    {p | p.1 ∈ interval a b ∧ p.2 ∈ interval a b ∧ p.2 ≤ p.1}
  hasDerivWithinAt_kernel : ∀ (j : Fin 2) t s,
    t ∈ interval a b \ exceptionalPoints → s ∈ interval a b → s ≤ t →
    HasDerivWithinAt (fun u => kernel j.castSucc u s)
      (deriv path t * kernel j.succ t s) (Ici s ∩ interval a b) t
  kernel_diagonal : ∀ t ∈ interval a b, kernel 0 t t = 0
  kernel_bound : ∀ j t s, t ∈ interval a b → s ∈ interval a b → s ≤ t →
    ‖kernel j t s‖ ≤ weight j t * inputWeight s
  forcingBound_nonneg : 0 ≤ forcingBound
  zeroWeightBound_nonneg : 0 ≤ zeroWeightBound
  firstWeightBound_nonneg : 0 ≤ firstWeightBound
  forcing_bound : ∀ t ∈ interval a b, inputWeight t * ‖forcingFunction t‖ ≤ forcingBound
  zeroWeight_bound : ∀ t ∈ interval a b, weight 0 t * inputWeight t ≤ zeroWeightBound
  firstWeight_bound : ∀ t ∈ interval a b, weight 1 t * inputWeight t ≤ firstWeightBound
  continuousOn_coefficients : ∀ f ∈
    ({forcingCoefficient, valueCoefficient, derivativeCoefficient, forcingFunction} :
      Set (ℝ → ℂ)), ContinuousOn f (interval a b \ exceptionalPoints)
  integrableOn_coefficients : ∀ f ∈
    ({forcingCoefficient, valueCoefficient, derivativeCoefficient} : Set (ℝ → ℂ)),
    ∀ t ∈ interval a b,
      IntegrableOn (fun s => ‖f s‖ * ‖deriv path s‖) (initialSegment a t)

namespace Data

variable {a b : EReal}

/-- The absolute arc-length primitive of one coefficient. -/
def variation (D : Data a b) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ s : ℝ in initialSegment a t, ‖f s‖ * ‖deriv D.path s‖

/-- The defining arc-length primitive. -/
theorem variation_def (D : Data a b) (f : ℝ → ℂ) (t : ℝ) :
    D.variation f t = ∫ s : ℝ in initialSegment a t, ‖f s‖ * ‖deriv D.path s‖ := rfl

/-- The two integral components of the Volterra value and path-derivative jet. -/
def transform (D : Data a b) (H : ℝ → ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (∫ s : ℝ in initialSegment a t, D.kernel 0 t s *
      (D.forcingCoefficient s * D.forcingFunction s +
        D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2) * deriv D.path s,
    ∫ s : ℝ in initialSegment a t, D.kernel 1 t s *
      (D.forcingCoefficient s * D.forcingFunction s +
        D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2) * deriv D.path s)

/-- The actual two integral equations defining the transform. -/
theorem transform_def (D : Data a b) (H : ℝ → ℂ × ℂ) (t : ℝ) :
    D.transform H t =
      (∫ s : ℝ in initialSegment a t, D.kernel 0 t s *
        (D.forcingCoefficient s * D.forcingFunction s +
          D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2) * deriv D.path s,
      ∫ s : ℝ in initialSegment a t, D.kernel 1 t s *
        (D.forcingCoefficient s * D.forcingFunction s +
          D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2) *
            deriv D.path s) := rfl

/-- Successive Volterra approximations, starting with zero errors.
Olver, Chapter 6, Theorem 10.1, synopsis O-6.15. -/
def iterate (D : Data a b) : ℕ → ℝ → ℂ × ℂ
  | 0 => fun _ => 0
  | n + 1 => D.transform (D.iterate n)

/-- Initial zero approximation. -/
@[simp] theorem iterate_zero (D : Data a b) : D.iterate 0 = fun _ => 0 := rfl

/-- The Volterra iteration recurrence. -/
theorem iterate_succ (D : Data a b) (n : ℕ) :
    D.iterate (n + 1) = D.transform (D.iterate n) := rfl

/-- The exact normalized solution-jet conditions, including both endpoint limits.
Olver, Chapter 6, Theorem 10.1, synopsis O-6.15. -/
def IsSolution (D : Data a b) (H : ℝ → ℂ × ℂ) : Prop :=
  ContinuousOn H (interval a b) ∧
  (∀ t ∈ interval a b, H t = D.transform H t) ∧
  (∀ t ∈ interval a b \ D.exceptionalPoints,
    HasDerivAt (fun s => (H s).1) (deriv D.path t * (H t).2) t) ∧
  DifferentiableOn ℝ (fun t => (H t).2) (interval a b \ D.exceptionalPoints) ∧
  Tendsto (fun t => (H t).1 / D.weight 0 t)
    (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0) ∧
  Tendsto (fun t => (H t).2 / D.weight 1 t)
    (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0)

/-- The defining fixed-point, path-derivative and endpoint conditions. -/
theorem isSolution_iff (D : Data a b) (H : ℝ → ℂ × ℂ) : D.IsSolution H ↔
    ContinuousOn H (interval a b) ∧
    (∀ t ∈ interval a b, H t = D.transform H t) ∧
    (∀ t ∈ interval a b \ D.exceptionalPoints,
      HasDerivAt (fun s => (H s).1) (deriv D.path t * (H t).2) t) ∧
    DifferentiableOn ℝ (fun t => (H t).2) (interval a b \ D.exceptionalPoints) ∧
    Tendsto (fun t => (H t).1 / D.weight 0 t)
      (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0) ∧
    Tendsto (fun t => (H t).2 / D.weight 1 t)
      (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0) := Iff.rfl

/-- Coefficients continuous outside finitely many exceptional parameter points are almost
strongly measurable on the full parameter interval. -/
theorem aestronglyMeasurable_coefficient {a b : EReal} (D : Data a b) {f : ℝ → ℂ}
    (hf : f ∈ ({D.forcingCoefficient, D.valueCoefficient, D.derivativeCoefficient,
      D.forcingFunction} : Set (ℝ → ℂ))) :
    AEStronglyMeasurable f (volume.restrict (interval a b)) := by
  have H := (D.continuousOn_coefficients f hf).aestronglyMeasurable (μ := volume)
    ((isOpen_interval a b).measurableSet.diff D.exceptionalPoints.finite_toSet.measurableSet)
  rwa [Measure.restrict_congr_set
    (sdiff_null_ae_eq_self (D.exceptionalPoints.finite_toSet.measure_zero volume))] at H

/-- A Volterra kernel with integrable weighted input has a continuous accumulated integral
throughout the open parameter interval, including exceptional path points. -/
theorem continuousOn_integral_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 3)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : ∀ t ∈ interval a b,
      IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
        (initialSegment a t)) :
    ContinuousOn (fun t => ∫ s in initialSegment a t,
      D.kernel j t s * F s * deriv D.path s) (interval a b) := by
  have hD := isOpen_interval a b
  let ρ := fun s => |D.inputWeight s| * ‖F s‖ * ‖deriv D.path s‖
  have H : ContinuousOn (fun t => ∫ s in interval a b ∩ Iic t,
      D.kernel j t s * F s * deriv D.path s) (interval a b) := by
    apply MeasureTheory.continuousOn_integral_inter_Iic_of_dominated
      hD.measurableSet (w := D.weight j) (ρ := ρ)
    · intro t _
      exact measure_singleton t
    · exact D.continuousOn_weight j
    · intro t ht
      obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds ht)
      let d := (t + r) / 2
      have htd : t < d := by dsimp only [d]; linarith [hlr.2]
      have hd : d ∈ interval a b := hsub ⟨by dsimp only [d]; linarith [hlr.1, hlr.2],
        by dsimp only [d]; linarith [hlr.2]⟩
      refine ⟨d, htd, ?_⟩
      rw [← initialSegment_eq_interval_inter_Iic hd]
      refine (hFi d hd).congr_fun ?_ (measurableSet_initialSegment a d)
      intro s hs
      dsimp only [ρ]
      rw [abs_of_pos (D.inputWeight_pos s (initialSegment_subset_interval hd hs))]
    · filter_upwards with s
      dsimp only [ρ]
      positivity
    · intro t ht
      have hkc : ContinuousOn (fun s => D.kernel j t s) (interval a b ∩ Iic t) :=
        (D.continuousOn_kernel j).comp (continuousOn_const.prodMk continuousOn_id)
          (fun s hs => ⟨ht, hs.1, hs.2⟩)
      exact (hkc.aestronglyMeasurable (hD.measurableSet.inter measurableSet_Iic)).mul
        (hF.mono_set inter_subset_left) |>.mul
          (measurable_deriv D.path).aestronglyMeasurable.restrict
    · intro t ht s hs hst
      dsimp only [ρ]
      rw [norm_mul, norm_mul, abs_of_pos (D.inputWeight_pos s hs)]
      calc
        ‖D.kernel j t s‖ * ‖F s‖ * ‖deriv D.path s‖ ≤
            (D.weight j t * D.inputWeight s) * ‖F s‖ * ‖deriv D.path s‖ := by
          gcongr
          exact D.kernel_bound j t s ht hs hst
        _ = _ := by ring
    · intro t ht s hs hst
      have hkc : ContinuousOn (fun u => D.kernel j u s) (interval a b ∩ Ici s) :=
        (D.continuousOn_kernel j).comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨hu.1, hs, hu.2⟩)
      have hkn := hkc.continuousAt (inter_mem (hD.mem_nhds ht) (Ici_mem_nhds hst))
      exact ((hkn.mul_const (F s)).mul_const (deriv D.path s)).continuousWithinAt
  refine H.congr ?_
  intro t ht
  dsimp only
  rw [initialSegment_eq_interval_inter_Iic ht]

/-- The weighted integrability of an input implies integrability of each kernel component
on its actual initial segment. -/
theorem integrableOn_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 3)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    {t : ℝ} (ht : t ∈ interval a b)
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a t)) :
    IntegrableOn (fun s => D.kernel j t s * F s * deriv D.path s) (initialSegment a t) := by
  have hkc : ContinuousOn (fun s => D.kernel j t s) (initialSegment a t) :=
    (D.continuousOn_kernel j).comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨ht, initialSegment_subset_interval ht hs, hs.2⟩)
  have hm := (hkc.aestronglyMeasurable (measurableSet_initialSegment a t)).mul
    (hF.mono_set (initialSegment_subset_interval ht)) |>.mul
      (measurable_deriv D.path).aestronglyMeasurable.restrict
  refine (hFi.const_mul (D.weight j t)).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
  rw [norm_mul, norm_mul]
  calc
    ‖D.kernel j t s‖ * ‖F s‖ * ‖deriv D.path s‖ ≤
        (D.weight j t * D.inputWeight s) * ‖F s‖ * ‖deriv D.path s‖ := by
      gcongr
      exact D.kernel_bound j t s ht (initialSegment_subset_interval ht hs) hs.2
    _ = _ := by ring

/-- Every normalized kernel integral is bounded by the integral of its weighted input.
Measurability of the complex input is unnecessary for this norm upper bound. -/
theorem norm_integral_kernel_mul_div_le {a b : EReal} (D : Data a b) (j : Fin 3)
    {F : ℝ → ℂ} {t : ℝ} (ht : t ∈ interval a b)
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a t)) :
    ‖∫ s in initialSegment a t, D.kernel j t s * F s * deriv D.path s‖ / D.weight j t ≤
      ∫ s in initialSegment a t, D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖ := by
  apply (div_le_iff₀ (D.weight_pos j t ht)).mpr
  calc
    _ ≤ ∫ s in initialSegment a t, D.weight j t *
        (D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖) := by
      apply MeasureTheory.norm_integral_le_of_norm_le (hFi.const_mul _)
      filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
      rw [norm_mul, norm_mul]
      calc
        ‖D.kernel j t s‖ * ‖F s‖ * ‖deriv D.path s‖ ≤
            (D.weight j t * D.inputWeight s) * ‖F s‖ * ‖deriv D.path s‖ := by
          gcongr
          exact D.kernel_bound j t s ht (initialSegment_subset_interval ht hs) hs.2
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

/-- A bounded normalized input jet gives an integrable weighted forcing density on every
initial segment. Both the forcing and the derivative coupling retain their actual coefficients. -/
theorem integrableOn_weighted_forcing_of_initial_bound {a b : EReal} (D : Data a b)
    {H : ℝ → ℂ × ℂ} (hH : AEStronglyMeasurable H (volume.restrict (interval a b)))
    {t C : ℝ} (ht : t ∈ interval a b) (hC : 0 ≤ C)
    (hbound : ∀ s ∈ initialSegment a t,
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s) :
    IntegrableOn (fun s => D.inputWeight s *
      ‖D.forcingCoefficient s * D.forcingFunction s +
        D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2‖ *
      ‖deriv D.path s‖) (initialSegment a t) := by
  let T := initialSegment a t
  let G := fun s => D.forcingCoefficient s * D.forcingFunction s +
    D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
  let B := fun s =>
    D.forcingBound * (‖D.forcingCoefficient s‖ * ‖deriv D.path s‖) +
    (C * D.zeroWeightBound) * (‖D.valueCoefficient s‖ * ‖deriv D.path s‖) +
    (C * D.firstWeightBound) * (‖D.derivativeCoefficient s‖ * ‖deriv D.path s‖)
  have hmG : AEStronglyMeasurable G (volume.restrict (interval a b)) := by
    simpa only [G, Pi.add_def, Pi.mul_def] using
      (((D.aestronglyMeasurable_coefficient (by simp : D.forcingCoefficient ∈
        ({D.forcingCoefficient, D.valueCoefficient, D.derivativeCoefficient,
          D.forcingFunction} : Set (ℝ → ℂ)))).mul
            (D.aestronglyMeasurable_coefficient (by simp))).add
        ((D.aestronglyMeasurable_coefficient (by simp)).mul hH.fst)).add
          ((D.aestronglyMeasurable_coefficient (by simp)).mul hH.snd)
  have hmρ : AEStronglyMeasurable
      (fun s => D.inputWeight s * ‖G s‖ * ‖deriv D.path s‖) (volume.restrict T) := by
    exact (((D.continuousOn_inputWeight.aestronglyMeasurable
      (isOpen_interval a b).measurableSet).mul hmG.norm).mono_set
        (initialSegment_subset_interval ht)).mul
          (measurable_deriv D.path).aestronglyMeasurable.norm.restrict
  have hiB : IntegrableOn B T := by
    simpa only [B, T, IntegrableOn, Pi.add_def, Pi.mul_def] using
      (((D.integrableOn_coefficients D.forcingCoefficient (by simp) t ht).const_mul
        D.forcingBound).add
          ((D.integrableOn_coefficients D.valueCoefficient (by simp) t ht).const_mul
            (C * D.zeroWeightBound))).add
              ((D.integrableOn_coefficients D.derivativeCoefficient (by simp) t ht).const_mul
                (C * D.firstWeightBound))
  refine hiB.mono' hmρ ?_
  filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
  have hsD := initialSegment_subset_interval ht hs
  have hw := D.inputWeight_pos s hsD
  have h0 : D.inputWeight s * ‖D.forcingCoefficient s‖ * ‖D.forcingFunction s‖ ≤
      D.forcingBound * ‖D.forcingCoefficient s‖ := by
    calc
      _ = (D.inputWeight s * ‖D.forcingFunction s‖) * ‖D.forcingCoefficient s‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (D.forcing_bound s hsD) (norm_nonneg _)
  have h1 : D.inputWeight s * ‖(H s).1‖ ≤ C * D.zeroWeightBound := by
    calc
      _ ≤ D.inputWeight s * (C * D.weight 0 s) :=
        mul_le_mul_of_nonneg_left (hbound s hs).1 hw.le
      _ = C * (D.weight 0 s * D.inputWeight s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (D.zeroWeight_bound s hsD) hC
  have h2 : D.inputWeight s * ‖(H s).2‖ ≤ C * D.firstWeightBound := by
    calc
      _ ≤ D.inputWeight s * (C * D.weight 1 s) :=
        mul_le_mul_of_nonneg_left (hbound s hs).2 hw.le
      _ = C * (D.weight 1 s * D.inputWeight s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (D.firstWeight_bound s hsD) hC
  have hG : ‖G s‖ ≤ ‖D.forcingCoefficient s‖ * ‖D.forcingFunction s‖ +
      ‖D.valueCoefficient s‖ * ‖(H s).1‖ + ‖D.derivativeCoefficient s‖ * ‖(H s).2‖ := by
    calc
      _ ≤ ‖D.forcingCoefficient s * D.forcingFunction s + D.valueCoefficient s * (H s).1‖ +
          ‖D.derivativeCoefficient s * (H s).2‖ := norm_add_le _ _
      _ ≤ (‖D.forcingCoefficient s * D.forcingFunction s‖ +
          ‖D.valueCoefficient s * (H s).1‖) + ‖D.derivativeCoefficient s * (H s).2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_mul, norm_mul, norm_mul]
  have hsrc : D.inputWeight s * ‖G s‖ ≤ D.forcingBound * ‖D.forcingCoefficient s‖ +
      (C * D.zeroWeightBound) * ‖D.valueCoefficient s‖ +
      (C * D.firstWeightBound) * ‖D.derivativeCoefficient s‖ := by
    calc
      _ ≤ D.inputWeight s * (‖D.forcingCoefficient s‖ * ‖D.forcingFunction s‖ +
          ‖D.valueCoefficient s‖ * ‖(H s).1‖ + ‖D.derivativeCoefficient s‖ * ‖(H s).2‖) :=
        mul_le_mul_of_nonneg_left hG hw.le
      _ = D.inputWeight s * ‖D.forcingCoefficient s‖ * ‖D.forcingFunction s‖ +
          (D.inputWeight s * ‖(H s).1‖) * ‖D.valueCoefficient s‖ +
          (D.inputWeight s * ‖(H s).2‖) * ‖D.derivativeCoefficient s‖ := by ring
      _ ≤ _ := add_le_add (add_le_add h0
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw.le (norm_nonneg _)) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right hsrc (norm_nonneg _)).trans_eq (by dsimp only [B]; ring)

/-- The nonnegative arc-length density controlling the two feedback coefficients. -/
noncomputable def couplingDensity {a b : EReal} (D : Data a b) (s : ℝ) : ℝ :=
  D.zeroWeightBound * (‖D.valueCoefficient s‖ * ‖deriv D.path s‖) +
    D.firstWeightBound * (‖D.derivativeCoefficient s‖ * ‖deriv D.path s‖)

/-- The two actual weighted feedback densities. -/
theorem couplingDensity_def {a b : EReal} (D : Data a b) (s : ℝ) :
    D.couplingDensity s = D.zeroWeightBound * (‖D.valueCoefficient s‖ * ‖deriv D.path s‖) +
      D.firstWeightBound * (‖D.derivativeCoefficient s‖ * ‖deriv D.path s‖) := rfl

/-- The accumulated weighted feedback variation. -/
noncomputable def couplingVariation {a b : EReal} (D : Data a b) (t : ℝ) : ℝ :=
  D.zeroWeightBound * D.variation D.valueCoefficient t +
    D.firstWeightBound * D.variation D.derivativeCoefficient t

/-- The feedback variation is the weighted sum of the two source variations. -/
theorem couplingVariation_def {a b : EReal} (D : Data a b) (t : ℝ) :
    D.couplingVariation t = D.zeroWeightBound * D.variation D.valueCoefficient t +
      D.firstWeightBound * D.variation D.derivativeCoefficient t := rfl

/-- Every source variation is nonnegative, including its totalized values outside the
parameter interval. -/
theorem variation_nonneg {a b : EReal} (D : Data a b) (f : ℝ → ℂ) (t : ℝ) :
    0 ≤ D.variation f t := by
  rw [variation_def]
  exact integral_nonneg fun s => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Locally integrable source variations increase along the parameter interval. -/
theorem monotoneOn_variation {a b : EReal} (D : Data a b) {f : ℝ → ℂ}
    (hf : ∀ t ∈ interval a b,
      IntegrableOn (fun s => ‖f s‖ * ‖deriv D.path s‖) (initialSegment a t)) :
    MonotoneOn (D.variation f) (interval a b) := by
  intro s hs t ht hst
  rw [variation_def, variation_def]
  exact setIntegral_mono_set (hf t ht)
    (Eventually.of_forall fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans hst⟩)

/-- The feedback density is nonnegative at every parameter. -/
theorem couplingDensity_nonneg {a b : EReal} (D : Data a b) (s : ℝ) :
    0 ≤ D.couplingDensity s := by
  rw [couplingDensity_def]
  exact add_nonneg
    (mul_nonneg D.zeroWeightBound_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg D.firstWeightBound_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- The weighted feedback density is integrable on every initial segment. -/
theorem integrableOn_couplingDensity {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) : IntegrableOn D.couplingDensity (initialSegment a t) := by
  have heq : D.couplingDensity = fun s =>
      D.zeroWeightBound * (‖D.valueCoefficient s‖ * ‖deriv D.path s‖) +
      D.firstWeightBound * (‖D.derivativeCoefficient s‖ * ‖deriv D.path s‖) :=
    funext fun s => D.couplingDensity_def s
  rw [heq]
  exact ((D.integrableOn_coefficients D.valueCoefficient (by simp) t ht).const_mul
    D.zeroWeightBound).add
      ((D.integrableOn_coefficients D.derivativeCoefficient (by simp) t ht).const_mul
        D.firstWeightBound)

/-- Feedback variation is the actual integral of the weighted density. -/
theorem couplingVariation_eq_integral {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) :
    D.couplingVariation t = ∫ s in initialSegment a t, D.couplingDensity s := by
  have heq : D.couplingDensity = fun s =>
      D.zeroWeightBound * (‖D.valueCoefficient s‖ * ‖deriv D.path s‖) +
      D.firstWeightBound * (‖D.derivativeCoefficient s‖ * ‖deriv D.path s‖) :=
    funext fun s => D.couplingDensity_def s
  rw [heq, integral_add
    ((D.integrableOn_coefficients D.valueCoefficient (by simp) t ht).const_mul _)
    ((D.integrableOn_coefficients D.derivativeCoefficient (by simp) t ht).const_mul _),
    integral_const_mul, integral_const_mul, couplingVariation_def, variation_def, variation_def]

/-- The accumulated feedback variation is nonnegative. -/
theorem couplingVariation_nonneg {a b : EReal} (D : Data a b) (t : ℝ) :
    0 ≤ D.couplingVariation t := by
  rw [couplingVariation_def]
  exact add_nonneg (mul_nonneg D.zeroWeightBound_nonneg (D.variation_nonneg _ _))
    (mul_nonneg D.firstWeightBound_nonneg (D.variation_nonneg _ _))

/-- Feedback variation increases along the open parameter interval. -/
theorem monotoneOn_couplingVariation {a b : EReal} (D : Data a b) :
    MonotoneOn D.couplingVariation (interval a b) := by
  intro s hs t ht hst
  rw [couplingVariation_def, couplingVariation_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (D.monotoneOn_variation (D.integrableOn_coefficients D.valueCoefficient (by simp)) hs ht hst)
      D.zeroWeightBound_nonneg)
    (mul_le_mul_of_nonneg_left
      (D.monotoneOn_variation (D.integrableOn_coefficients D.derivativeCoefficient (by simp))
        hs ht hst) D.firstWeightBound_nonneg)

/-- Almost measurable jets give almost measurable affine forcing terms, including all
finitely many exceptional coefficient values. -/
theorem aestronglyMeasurable_forcing {a b : EReal} (D : Data a b)
    {H : ℝ → ℂ × ℂ} (hH : AEStronglyMeasurable H (volume.restrict (interval a b))) :
    AEStronglyMeasurable (fun s => D.forcingCoefficient s * D.forcingFunction s +
      D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2)
        (volume.restrict (interval a b)) := by
  simpa only [Pi.add_def, Pi.mul_def] using
    (((D.aestronglyMeasurable_coefficient (f := D.forcingCoefficient) (by simp)).mul
      (D.aestronglyMeasurable_coefficient (f := D.forcingFunction) (by simp))).add
        ((D.aestronglyMeasurable_coefficient (f := D.valueCoefficient) (by simp)).mul hH.fst)).add
          ((D.aestronglyMeasurable_coefficient (f := D.derivativeCoefficient) (by simp)).mul hH.snd)

/-- The Volterra transform of an almost measurable jet is continuous when that jet is
uniformly bounded relative to its weights on each initial segment. -/
theorem continuousOn_transform_of_initial_bound {a b : EReal} (D : Data a b)
    {H : ℝ → ℂ × ℂ} (hH : AEStronglyMeasurable H (volume.restrict (interval a b)))
    (hbound : ∀ t ∈ interval a b, ∃ C, 0 ≤ C ∧ ∀ s ∈ initialSegment a t,
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s) :
    ContinuousOn (D.transform H) (interval a b) := by
  let F := fun s => D.forcingCoefficient s * D.forcingFunction s +
    D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
  have hF : AEStronglyMeasurable F (volume.restrict (interval a b)) :=
    D.aestronglyMeasurable_forcing hH
  have hFi (t : ℝ) (ht : t ∈ interval a b) :
      IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
        (initialSegment a t) := by
    obtain ⟨C, hC, hCb⟩ := hbound t ht
    exact D.integrableOn_weighted_forcing_of_initial_bound hH ht hC hCb
  have heq : D.transform H = fun t =>
      (∫ s in initialSegment a t, D.kernel 0 t s * F s * deriv D.path s,
        ∫ s in initialSegment a t, D.kernel 1 t s * F s * deriv D.path s) :=
    funext fun t => D.transform_def H t
  rw [heq]
  exact (D.continuousOn_integral_kernel_mul 0 hF hFi).prodMk
    (D.continuousOn_integral_kernel_mul 1 hF hFi)

/-- Powers of accumulated feedback preserve integrability of the feedback density. -/
theorem integrableOn_couplingDensity_mul_pow_couplingVariation {a b : EReal}
    (D : Data a b) (n : ℕ) {t : ℝ} (ht : t ∈ interval a b) :
    IntegrableOn (fun s => D.couplingDensity s * D.couplingVariation s ^ n)
      (initialSegment a t) := by
  let S := {s : ℝ | a < (s : EReal)}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).measurableSet
  have hset (s : ℝ) : S ∩ Iic s = initialSegment a s := rfl
  have hf : IntegrableOn D.couplingDensity (S ∩ Iic t) := by
    rw [hset]
    exact D.integrableOn_couplingDensity ht
  have H := hf.mul_pow_integral_inter_Iic hS n
  simp_rw [hset] at H
  refine H.congr_fun ?_ (measurableSet_initialSegment a t)
  intro s hs
  dsimp only
  rw [← D.couplingVariation_eq_integral (initialSegment_subset_interval ht hs)]

/-- The feedback density has the exact cumulative power moment underlying the Neumann
factorial estimate, even when its path speed and coefficients are merely integrable. -/
theorem integral_couplingDensity_mul_pow_couplingVariation {a b : EReal}
    (D : Data a b) (n : ℕ) {t : ℝ} (ht : t ∈ interval a b) :
    (∫ s in initialSegment a t, D.couplingDensity s * D.couplingVariation s ^ n) =
      D.couplingVariation t ^ (n + 1) / (n + 1) := by
  let S := {s : ℝ | a < (s : EReal)}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).measurableSet
  have hset (s : ℝ) : S ∩ Iic s = initialSegment a s := rfl
  have hf : IntegrableOn D.couplingDensity (S ∩ Iic t) := by
    rw [hset]
    exact D.integrableOn_couplingDensity ht
  have H := hf.integral_mul_pow_integral_inter_Iic hS n
  simp_rw [hset] at H
  rw [← D.couplingVariation_eq_integral ht] at H
  refine Eq.trans (integral_congr_ae ?_) H
  filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
  rw [← D.couplingVariation_eq_integral (initialSegment_subset_interval ht hs)]

/-- A common pointwise bound for two normalized input-jet differences controls both
normalized output differences by the integral of the actual feedback density. -/
theorem norm_transform_sub_div_le_integral {a b : EReal} (D : Data a b)
    {H G : ℝ → ℂ × ℂ} (hH : AEStronglyMeasurable H (volume.restrict (interval a b)))
    (hG : AEStronglyMeasurable G (volume.restrict (interval a b)))
    {t : ℝ} (ht : t ∈ interval a b) {E : ℝ → ℝ}
    (hHi : IntegrableOn (fun s => D.inputWeight s *
      ‖D.forcingCoefficient s * D.forcingFunction s + D.valueCoefficient s * (H s).1 +
        D.derivativeCoefficient s * (H s).2‖ * ‖deriv D.path s‖) (initialSegment a t))
    (hGi : IntegrableOn (fun s => D.inputWeight s *
      ‖D.forcingCoefficient s * D.forcingFunction s + D.valueCoefficient s * (G s).1 +
        D.derivativeCoefficient s * (G s).2‖ * ‖deriv D.path s‖) (initialSegment a t))
    (hEi : IntegrableOn (fun s => D.couplingDensity s * E s) (initialSegment a t))
    (hE : ∀ s ∈ initialSegment a t,
      ‖(H s).1 - (G s).1‖ ≤ D.weight 0 s * E s ∧
        ‖(H s).2 - (G s).2‖ ≤ D.weight 1 s * E s) :
    ‖(D.transform H t).1 - (D.transform G t).1‖ / D.weight 0 t ≤
        ∫ s in initialSegment a t, D.couplingDensity s * E s ∧
      ‖(D.transform H t).2 - (D.transform G t).2‖ / D.weight 1 t ≤
        ∫ s in initialSegment a t, D.couplingDensity s * E s := by
  let FH := fun s => D.forcingCoefficient s * D.forcingFunction s +
    D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
  let FG := fun s => D.forcingCoefficient s * D.forcingFunction s +
    D.valueCoefficient s * (G s).1 + D.derivativeCoefficient s * (G s).2
  have hp (s : ℝ) (hs : s ∈ initialSegment a t) :
      D.inputWeight s * ‖FH s - FG s‖ * ‖deriv D.path s‖ ≤ D.couplingDensity s * E s := by
    have hsD := initialSegment_subset_interval ht hs
    have hε : 0 ≤ E s := by
      have h := (norm_nonneg ((H s).1 - (G s).1)).trans (hE s hs).1
      exact (mul_nonneg_iff_of_pos_left (D.weight_pos 0 s hsD)).mp h
    have h0 : D.inputWeight s * ‖(H s).1 - (G s).1‖ ≤ D.zeroWeightBound * E s := by
      calc
        _ ≤ D.inputWeight s * (D.weight 0 s * E s) :=
          mul_le_mul_of_nonneg_left (hE s hs).1 (D.inputWeight_pos s hsD).le
        _ = (D.weight 0 s * D.inputWeight s) * E s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (D.zeroWeight_bound s hsD) hε
    have h1 : D.inputWeight s * ‖(H s).2 - (G s).2‖ ≤ D.firstWeightBound * E s := by
      calc
        _ ≤ D.inputWeight s * (D.weight 1 s * E s) :=
          mul_le_mul_of_nonneg_left (hE s hs).2 (D.inputWeight_pos s hsD).le
        _ = (D.weight 1 s * D.inputWeight s) * E s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (D.firstWeight_bound s hsD) hε
    have hdiff : FH s - FG s = D.valueCoefficient s * ((H s).1 - (G s).1) +
        D.derivativeCoefficient s * ((H s).2 - (G s).2) := by
      dsimp only [FH, FG]
      ring
    have hn : ‖FH s - FG s‖ ≤
        ‖D.valueCoefficient s‖ * ‖(H s).1 - (G s).1‖ +
        ‖D.derivativeCoefficient s‖ * ‖(H s).2 - (G s).2‖ := by
      rw [hdiff]
      simpa only [norm_mul] using norm_add_le
        (D.valueCoefficient s * ((H s).1 - (G s).1))
        (D.derivativeCoefficient s * ((H s).2 - (G s).2))
    calc
      _ ≤ D.inputWeight s *
          (‖D.valueCoefficient s‖ * ‖(H s).1 - (G s).1‖ +
            ‖D.derivativeCoefficient s‖ * ‖(H s).2 - (G s).2‖) * ‖deriv D.path s‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (D.inputWeight_pos s hsD).le) (norm_nonneg _)
      _ = (‖D.valueCoefficient s‖ * (D.inputWeight s * ‖(H s).1 - (G s).1‖) +
          ‖D.derivativeCoefficient s‖ * (D.inputWeight s * ‖(H s).2 - (G s).2‖)) *
            ‖deriv D.path s‖ := by ring
      _ ≤ (‖D.valueCoefficient s‖ * (D.zeroWeightBound * E s) +
          ‖D.derivativeCoefficient s‖ * (D.firstWeightBound * E s)) * ‖deriv D.path s‖ := by
        gcongr
      _ = _ := by rw [couplingDensity_def]; ring
  have hstep (j : Fin 3) :
      ‖(∫ s in initialSegment a t, D.kernel j t s * FH s * deriv D.path s) -
        ∫ s in initialSegment a t, D.kernel j t s * FG s * deriv D.path s‖ / D.weight j t ≤
          ∫ s in initialSegment a t, D.couplingDensity s * E s := by
    rw [← integral_sub (D.integrableOn_kernel_mul j (D.aestronglyMeasurable_forcing hH) ht hHi)
      (D.integrableOn_kernel_mul j (D.aestronglyMeasurable_forcing hG) ht hGi)]
    apply (div_le_iff₀ (D.weight_pos j t ht)).mpr
    calc
      _ ≤ ∫ s in initialSegment a t, D.weight j t * (D.couplingDensity s * E s) := by
        apply MeasureTheory.norm_integral_le_of_norm_le (hEi.const_mul _)
        filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
        have heq : D.kernel j t s * FH s * deriv D.path s -
            D.kernel j t s * FG s * deriv D.path s =
              D.kernel j t s * (FH s - FG s) * deriv D.path s := by ring
        rw [heq, norm_mul, norm_mul]
        calc
          _ ≤ (D.weight j t * D.inputWeight s) * ‖FH s - FG s‖ * ‖deriv D.path s‖ := by
            gcongr
            exact D.kernel_bound j t s ht (initialSegment_subset_interval ht hs) hs.2
          _ = D.weight j t * (D.inputWeight s * ‖FH s - FG s‖ * ‖deriv D.path s‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hp s hs) (D.weight_pos j t ht).le
      _ = _ := by rw [integral_const_mul]; ring
  constructor
  · simpa only [transform_def, FH, FG] using hstep 0
  · simpa only [transform_def, FH, FG] using hstep 1

/-- An arc-length variation tends to zero at the initial extended endpoint whenever its
density is integrable on each initial segment. -/
theorem tendsto_variation_zero {a b : EReal} (D : Data a b) {f : ℝ → ℂ}
    (hf : ∀ t ∈ interval a b,
      IntegrableOn (fun s => ‖f s‖ * ‖deriv D.path s‖) (initialSegment a t)) :
    Tendsto (D.variation f) (comap (fun t : ℝ => (t : EReal)) (𝓝 a)) (𝓝 0) := by
  obtain ⟨T, hTa, hTb⟩ := EReal.exists_between_coe_real D.lower_lt_upper
  have heq : D.variation f = fun t =>
      ∫ s in initialSegment a t, ‖f s‖ * ‖deriv D.path s‖ :=
    funext fun t => D.variation_def f t
  rw [heq]
  exact (hf T ⟨hTa, hTb⟩).tendsto_integral_ereal_initialSegment_zero hTa

/-- The total feedback variation vanishes at the initial finite or infinite endpoint. -/
theorem tendsto_couplingVariation_zero {a b : EReal} (D : Data a b) :
    Tendsto D.couplingVariation (comap (fun t : ℝ => (t : EReal)) (𝓝 a)) (𝓝 0) := by
  have h0 := (D.tendsto_variation_zero
    (D.integrableOn_coefficients D.valueCoefficient (by simp))).const_mul D.zeroWeightBound
  have h1 := (D.tendsto_variation_zero
    (D.integrableOn_coefficients D.derivativeCoefficient (by simp))).const_mul D.firstWeightBound
  have heq : D.couplingVariation = fun t =>
      D.zeroWeightBound * D.variation D.valueCoefficient t +
        D.firstWeightBound * D.variation D.derivativeCoefficient t :=
    funext fun t => D.couplingVariation_def t
  rw [heq]
  simpa only [mul_zero, add_zero] using h0.add h1


end Data

end ODE.WeightedVolterra

namespace ODE.WeightedVolterra
/-- Reflection reverses both extended endpoints of the open parameter interval. -/
@[simp] theorem mem_interval_neg_iff {a b : EReal} {x : ℝ} :
    x ∈ interval (-b) (-a) ↔ -x ∈ interval a b := by
  rw [mem_interval_iff, mem_interval_iff, EReal.coe_neg]
  constructor
  · intro h
    exact ⟨by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr h.2,
      by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr h.1⟩
  · intro h
    exact ⟨by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr h.2,
      by simpa only [neg_neg] using EReal.neg_lt_neg_iff.mpr h.1⟩
end ODE.WeightedVolterra
