/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import DLMFMathlib.Topology.Order.ExtendedIntervalBounds
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Neumann iteration for weighted coupled Volterra equations

The actual zero-start iterates satisfy factorial estimates and converge uniformly on
compact parameter sets. After normalization by the kernel weights, convergence is uniform
on every initial segment, including improper segments. Their sum is a continuous fixed
point, obeys the exponential majorant, and has normalized endpoint value zero. Existing
normalized solutions agree with this limit and hence are unique.

The estimates follow Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 10.1,
pp. 219–220. Absolute and uniform convergence use Mathlib's function-series
majorant theorem and the moment identity
`ODE.WeightedVolterra.Data.integral_couplingDensity_mul_pow_couplingVariation`.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ODE.WeightedVolterra.Data

variable {a b : EReal}

/-- The forcing majorant `t ↦ forcingBound · variation forcingCoefficient t` is monotone. -/
private lemma monotoneOn_forcingVariation (D : Data a b) :
    MonotoneOn (fun t => D.forcingBound * D.variation D.forcingCoefficient t) (interval a b) := by
  intro s hs t ht hst
  exact mul_le_mul_of_nonneg_left
    (D.monotoneOn_variation (D.integrableOn_coefficients D.forcingCoefficient (by simp))
      hs ht hst) D.forcingBound_nonneg

/-- The partial exponential sums of the coupling variation are nonnegative. -/
private lemma expPartialSum_nonneg (D : Data a b) (N : ℕ) (t : ℝ) : 0 ≤
    ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ) :=
  Finset.sum_nonneg fun _ _ =>
    div_nonneg (pow_nonneg (D.couplingVariation_nonneg t) _) (Nat.cast_nonneg _)

/-- The partial exponential sums of the coupling variation are monotone. -/
private lemma monotoneOn_expPartialSum (D : Data a b) (N : ℕ) :
    MonotoneOn (fun t =>
        ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ)) (interval a b) := by
  intro s hs t ht hst
  apply Finset.sum_le_sum
  intro k _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (D.couplingVariation_nonneg s)
    (D.monotoneOn_couplingVariation hs ht hst) k) (Nat.cast_nonneg _)

/-- A normalized partial exponential bound gives a weighted bound on every initial segment. -/
private lemma exists_initial_bound_of_partial_bound (D : Data a b) (H : ℝ → ℂ × ℂ) (N : ℕ)
    (hHb : ∀ t ∈ interval a b,
        ‖(H t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
            ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(H t).2‖ / D.weight 1 t ≤
              D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ)) :
    ∀ t ∈ interval a b, ∃ C, 0 ≤ C ∧ ∀ s ∈ initialSegment a t,
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s := by
  intro t ht
  have hA₀ (t : ℝ) : 0 ≤
      D.forcingBound * D.variation D.forcingCoefficient t :=
      mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)
  refine ⟨_, mul_nonneg (hA₀ t) (D.expPartialSum_nonneg N t), fun s hs => ?_⟩
  have hsD := initialSegment_subset_interval ht hs
  have hle := mul_le_mul (D.monotoneOn_forcingVariation hsD ht hs.2)
    (D.monotoneOn_expPartialSum N hsD ht hs.2) (D.expPartialSum_nonneg N s) (hA₀ t)
  exact ⟨(div_le_iff₀ (D.weight_pos 0 s hsD)).mp ((hHb s hsD).1.trans hle),
    (div_le_iff₀ (D.weight_pos 1 s hsD)).mp ((hHb s hsD).2.trans hle)⟩

/-- A continuous input with a normalized partial exponential bound has an integrable weighted
forcing on every initial segment. -/
private lemma integrableOn_input_of_partial_bound (D : Data a b) (H : ℝ → ℂ × ℂ) (N : ℕ)
    (hHc : ContinuousOn H (interval a b))
    (hHb : ∀ t ∈ interval a b,
        ‖(H t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
            ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(H t).2‖ / D.weight 1 t ≤
              D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ)) :
    ∀ t ∈ interval a b, IntegrableOn
      (fun s => D.inputWeight s * ‖D.forcingCoefficient s * D.forcingFunction s +
        D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2‖ *
          ‖deriv D.path s‖) (initialSegment a t) := by
  intro t ht
  obtain ⟨C, hC, hCb⟩ := D.exists_initial_bound_of_partial_bound H N hHb t ht
  exact D.integrableOn_weighted_forcing_of_initial_bound
    (hHc.aestronglyMeasurable (isOpen_interval a b).measurableSet) ht hC hCb

/-- The first Neumann difference is bounded by the forcing majorant. -/
private lemma norm_iterate_one_sub_zero_div_le (D : Data a b) {t : ℝ} (ht : t ∈ interval a b) :
    ‖(D.iterate 1 t).1 - (D.iterate 0 t).1‖ / D.weight 0 t ≤
        D.forcingBound * D.variation D.forcingCoefficient t ∧
      ‖(D.iterate 1 t).2 - (D.iterate 0 t).2‖ / D.weight 1 t ≤
          D.forcingBound * D.variation D.forcingCoefficient t := by
  let A := fun t => D.forcingBound * D.variation D.forcingCoefficient t
  let F := fun (H : ℝ → ℂ × ℂ) (s : ℝ) =>
    D.forcingCoefficient s * D.forcingFunction s +
      D.valueCoefficient s * (H s).1 + D.derivativeCoefficient s * (H s).2
  have hinput₀ := D.integrableOn_input_of_partial_bound (D.iterate 0) 0
    (by rw [iterate_zero]; exact continuousOn_const) (fun t _ => by simp [iterate_zero])
  have hF₀ (s : ℝ) : D.forcingCoefficient s * D.forcingFunction s +
      D.valueCoefficient s * (D.iterate 0 s).1 + D.derivativeCoefficient s * (D.iterate 0 s).2 =
      D.forcingCoefficient s * D.forcingFunction s := by
    rw [iterate_zero]
    simp
  have hL : (∫ s in initialSegment a t,
      D.inputWeight s * ‖F (D.iterate 0) s‖ * ‖deriv D.path s‖) ≤ A t := by
    have heq : A t = ∫ s in initialSegment a t,
        D.forcingBound * (‖D.forcingCoefficient s‖ * ‖deriv D.path s‖) := by
      dsimp only [A]
      rw [variation_def, integral_const_mul]
    rw [heq]
    apply setIntegral_mono_on (hinput₀ t ht)
      ((D.integrableOn_coefficients D.forcingCoefficient (by simp) t ht).const_mul _)
      (measurableSet_initialSegment a t)
    intro s hs
    rw [hF₀ s, norm_mul]
    calc
      _ = (‖D.forcingCoefficient s‖ * ‖deriv D.path s‖) *
          (D.inputWeight s * ‖D.forcingFunction s‖) := by ring
      _ ≤ (‖D.forcingCoefficient s‖ * ‖deriv D.path s‖) * D.forcingBound :=
        mul_le_mul_of_nonneg_left
          (D.forcing_bound s (initialSegment_subset_interval ht hs))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hnorm (j : Fin 3) :=
    (D.norm_integral_kernel_mul_div_le j ht (hinput₀ t ht)).trans hL
  constructor
  · simpa only [iterate_succ, transform_def, iterate_zero, F, sub_zero,
      Prod.fst_zero, Prod.snd_zero] using hnorm 0
  · simpa only [iterate_succ, transform_def, iterate_zero, F, sub_zero,
      Prod.fst_zero, Prod.snd_zero] using hnorm 1

/-- The inductive step of the Neumann factorial estimate: the `N`-th difference bound and the
partial bounds at `N` and `N + 1` give the `(N + 1)`-st difference bound. -/
private lemma norm_iterate_succ_succ_sub_div_le (D : Data a b) (N : ℕ)
    (hNc : ContinuousOn (D.iterate N) (interval a b)) (hNb : ∀ t ∈ interval a b,
        ‖(D.iterate N t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
            ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(D.iterate N t).2‖ / D.weight 1 t ≤
              D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ))
    (hNδ : ∀ t ∈ interval a b,
      ‖(D.iterate (N + 1) t).1 - (D.iterate N t).1‖ / D.weight 0 t ≤

              D.forcingBound * D.variation D.forcingCoefficient t *
              D.couplingVariation t ^ N / (N.factorial : ℝ) ∧
        ‖(D.iterate (N + 1) t).2 - (D.iterate N t).2‖ / D.weight 1 t ≤

              D.forcingBound * D.variation D.forcingCoefficient t *
              D.couplingVariation t ^ N / (N.factorial : ℝ))
    (hNextc : ContinuousOn (D.iterate (N + 1)) (interval a b))
    (hNextb : ∀ t ∈ interval a b,
        ‖(D.iterate (N + 1) t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
            ∑ k ∈ Finset.range (N + 1), D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(D.iterate (N + 1) t).2‖ / D.weight 1 t ≤
              D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range (N + 1), D.couplingVariation t ^ k / (k.factorial : ℝ))
    {t : ℝ} (ht : t ∈ interval a b) :
    ‖(D.iterate (N + 1 + 1) t).1 - (D.iterate (N + 1) t).1‖ / D.weight 0 t ≤

            D.forcingBound * D.variation D.forcingCoefficient t *
            D.couplingVariation t ^ (N + 1) / ((N + 1).factorial : ℝ) ∧
      ‖(D.iterate (N + 1 + 1) t).2 - (D.iterate (N + 1) t).2‖ / D.weight 1 t ≤

            D.forcingBound * D.variation D.forcingCoefficient t *
            D.couplingVariation t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  let A := fun t => D.forcingBound * D.variation D.forcingCoefficient t
  let B := D.couplingVariation
  have hNa := hNc.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet
  let E := fun s => A t * B s ^ N / (N.factorial : ℝ)
  have hEi : IntegrableOn (fun s => D.couplingDensity s * E s) (initialSegment a t) := by
    refine IntegrableOn.congr_fun
      ((D.integrableOn_couplingDensity_mul_pow_couplingVariation N ht).const_mul
        (A t / (N.factorial : ℝ))) ?_ (measurableSet_initialSegment a t)
    intro s _
    dsimp only [E, B]
    ring
  have hE (s : ℝ) (hs : s ∈ initialSegment a t) :
      ‖(D.iterate (N + 1) s).1 - (D.iterate N s).1‖ ≤ D.weight 0 s * E s ∧
        ‖(D.iterate (N + 1) s).2 - (D.iterate N s).2‖ ≤ D.weight 1 s * E s := by
    have hsD := initialSegment_subset_interval ht hs
    have hAt : A s * B s ^ N / (N.factorial : ℝ) ≤ E s := by
      dsimp only [E]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (D.monotoneOn_forcingVariation hsD ht hs.2)
          (pow_nonneg (D.couplingVariation_nonneg s) _))
        (Nat.cast_nonneg _)
    constructor
    · rw [mul_comm]
      exact (div_le_iff₀ (D.weight_pos 0 s hsD)).mp ((hNδ s hsD).1.trans hAt)
    · rw [mul_comm]
      exact (div_le_iff₀ (D.weight_pos 1 s hsD)).mp ((hNδ s hsD).2.trans hAt)
  have H := D.norm_transform_sub_div_le_integral
    (hNextc.aestronglyMeasurable (isOpen_interval a b).measurableSet) hNa ht
    (D.integrableOn_input_of_partial_bound _ (N + 1) hNextc hNextb t ht)
    (D.integrableOn_input_of_partial_bound _ N hNc hNb t ht) hEi hE
  have hint : (∫ s in initialSegment a t, D.couplingDensity s * E s) =
      A t * B t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    calc
      _ = A t / (N.factorial : ℝ) *
          ∫ s in initialSegment a t, D.couplingDensity s * B s ^ N := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with s
        dsimp only [E]
        ring
      _ = _ := by
        rw [D.integral_couplingDensity_mul_pow_couplingVariation N ht,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [B, div_eq_mul_inv, mul_inv_rev]
        ring
  rw [hint] at H
  simpa only [iterate_succ] using H

/-- The actual Volterra iterates are continuous and satisfy both the partial exponential
bound and the factorial bound for their successive differences. -/
theorem continuousOn_iterate_and_norm_le {a b : EReal} (D : Data a b) (n : ℕ) :
    ContinuousOn (D.iterate n) (interval a b) ∧
      (∀ t ∈ interval a b,
        ‖(D.iterate n t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range n, D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(D.iterate n t).2‖ / D.weight 1 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
              ∑ k ∈ Finset.range n, D.couplingVariation t ^ k / (k.factorial : ℝ)) ∧
      ∀ t ∈ interval a b,
        ‖(D.iterate (n + 1) t).1 - (D.iterate n t).1‖ / D.weight 0 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
              D.couplingVariation t ^ n / (n.factorial : ℝ) ∧
          ‖(D.iterate (n + 1) t).2 - (D.iterate n t).2‖ / D.weight 1 t ≤
            D.forcingBound * D.variation D.forcingCoefficient t *
              D.couplingVariation t ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    refine ⟨by rw [iterate_zero]; exact continuousOn_const, fun t _ => by simp [iterate_zero],
      fun t ht => ?_⟩
    simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using
      D.norm_iterate_one_sub_zero_div_le ht
  | succ N ih =>
    obtain ⟨hNc, hNb, hNδ⟩ := ih
    have hNextc : ContinuousOn (D.iterate (N + 1)) (interval a b) := by
      rw [iterate_succ]
      exact D.continuousOn_transform_of_initial_bound
        (hNc.aestronglyMeasurable (isOpen_interval a b).measurableSet)
        (D.exists_initial_bound_of_partial_bound _ N hNb)
    have hcalc (t : ℝ) (x y : ℂ) (w : ℝ) (hw : 0 < w)
        (hx : ‖x‖ / w ≤ D.forcingBound * D.variation D.forcingCoefficient t *
          ∑ k ∈ Finset.range N, D.couplingVariation t ^ k / (k.factorial : ℝ))
        (hy : ‖y - x‖ / w ≤ D.forcingBound * D.variation D.forcingCoefficient t *
          D.couplingVariation t ^ N / (N.factorial : ℝ)) :
        ‖y‖ / w ≤ D.forcingBound * D.variation D.forcingCoefficient t *
          ∑ k ∈ Finset.range (N + 1), D.couplingVariation t ^ k / (k.factorial : ℝ) := by
      have hn : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        simpa only [add_sub_cancel] using norm_add_le x (y - x)
      calc
        _ ≤ (‖x‖ + ‖y - x‖) / w := div_le_div_of_nonneg_right hn hw.le
        _ = ‖x‖ / w + ‖y - x‖ / w := add_div _ _ _
        _ ≤ _ := add_le_add hx hy
        _ = _ := by rw [Finset.sum_range_succ]; ring
    have hNextb : ∀ t ∈ interval a b,
        ‖(D.iterate (N + 1) t).1‖ / D.weight 0 t ≤ D.forcingBound *
            D.variation D.forcingCoefficient t * ∑ k ∈ Finset.range (N + 1),
              D.couplingVariation t ^ k / (k.factorial : ℝ) ∧
          ‖(D.iterate (N + 1) t).2‖ / D.weight 1 t ≤ D.forcingBound *
            D.variation D.forcingCoefficient t * ∑ k ∈ Finset.range (N + 1),
              D.couplingVariation t ^ k / (k.factorial : ℝ) := fun t ht =>
      ⟨hcalc t _ _ _ (D.weight_pos 0 t ht) (hNb t ht).1 (hNδ t ht).1,
        hcalc t _ _ _ (D.weight_pos 1 t ht) (hNb t ht).2 (hNδ t ht).2⟩
    exact ⟨hNextc, hNextb, fun t ht =>
      D.norm_iterate_succ_succ_sub_div_le N hNc hNb hNδ hNextc hNextb ht⟩

/-- The exact Neumann factorial estimate for both value and path-derivative iterates.
Olver, Chapter 6, Theorem 10.1, (10.06), pp. 219–220. -/
theorem norm_iterate_succ_sub_le (D : Data a b) (n : ℕ) {t : ℝ}
    (ht : t ∈ interval a b) :
    let B := D.zeroWeightBound * D.variation D.valueCoefficient t +
      D.firstWeightBound * D.variation D.derivativeCoefficient t
    ‖(D.iterate (n + 1) t).1 - (D.iterate n t).1‖ / D.weight 0 t ≤
      D.forcingBound * D.variation D.forcingCoefficient t * B ^ n / n.factorial ∧
    ‖(D.iterate (n + 1) t).2 - (D.iterate n t).2‖ / D.weight 1 t ≤
      D.forcingBound * D.variation D.forcingCoefficient t * B ^ n / n.factorial := by
  intro B
  simpa only [couplingVariation_def] using
    (D.continuousOn_iterate_and_norm_le n).2.2 t ht

/-- A normalized solution has bounded normalized value and derivative on each initial
segment, including a finite or infinite reference endpoint. -/
theorem IsSolution.exists_initial_norm_bound {a b : EReal} {D : Data a b}
    {H : ℝ → ℂ × ℂ} (hH : D.IsSolution H) {t : ℝ} (ht : t ∈ interval a b) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ initialSegment a t,
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s := by
  let F := fun s => ((H s).1 / (D.weight 0 s : ℂ), (H s).2 / (D.weight 1 s : ℂ))
  have hw (j : Fin 3) : ContinuousOn (fun s => (D.weight j s : ℂ)) (interval a b) :=
    Complex.continuous_ofReal.comp_continuousOn (D.continuousOn_weight j)
  have hwn (j : Fin 3) (s : ℝ) (hs : s ∈ interval a b) : (D.weight j s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.weight_pos j s hs).ne'
  have hFc : ContinuousOn F (interval a b) :=
    ((hH.1.fst).div (hw 0) (hwn 0)).prodMk ((hH.1.snd).div (hw 1) (hwn 1))
  have hFl : Tendsto F (comap (fun s : ℝ => (s : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b))
      (𝓝 (0 : ℂ × ℂ)) := (hH.2.2.2.2.1).prodMk_nhds (hH.2.2.2.2.2)
  have hbounded := hFc.isBounded_image_ereal_initialSegment_of_tendsto hFl ht
  obtain ⟨C, hC, hCb⟩ := hbounded.exists_pos_norm_le
  refine ⟨C, hC.le, fun s hs => ?_⟩
  have hsD := initialSegment_subset_interval ht hs
  have hbs := hCb (F s) ⟨s, hs, rfl⟩
  simp only [F, Prod.norm_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (D.weight_pos 0 s hsD), abs_of_pos (D.weight_pos 1 s hsD)] at hbs
  exact ⟨(div_le_iff₀ (D.weight_pos 0 s hsD)).mp (max_le_iff.mp hbs).1,
    (div_le_iff₀ (D.weight_pos 1 s hsD)).mp (max_le_iff.mp hbs).2⟩

/-- Every finite Picard iterate gives a genuinely integrable weighted affine forcing
term on each initial segment. -/
theorem integrableOn_weighted_forcing_iterate {a b : EReal} (D : Data a b) (n : ℕ)
    {t : ℝ} (ht : t ∈ interval a b) :
    IntegrableOn (fun s => D.inputWeight s *
      ‖D.forcingCoefficient s * D.forcingFunction s +
        D.valueCoefficient s * (D.iterate n s).1 +
          D.derivativeCoefficient s * (D.iterate n s).2‖ * ‖deriv D.path s‖)
      (initialSegment a t) := by
  let C := D.forcingBound * D.variation D.forcingCoefficient t *
    ∑ k ∈ Finset.range n, D.couplingVariation t ^ k / (k.factorial : ℝ)
  have hsum₀ (s : ℝ) :
      0 ≤ ∑ k ∈ Finset.range n, D.couplingVariation s ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg
      (pow_nonneg (D.couplingVariation_nonneg s) _) (Nat.cast_nonneg _)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)) (hsum₀ t)
  have hHa := (D.continuousOn_iterate_and_norm_le n).1.aestronglyMeasurable
    (μ := volume) (isOpen_interval a b).measurableSet
  apply D.integrableOn_weighted_forcing_of_initial_bound hHa ht hC
  intro s hs
  have hsD := initialSegment_subset_interval ht hs
  have hA := D.monotoneOn_variation
    (D.integrableOn_coefficients D.forcingCoefficient (by simp)) hsD ht hs.2
  have hB := D.monotoneOn_couplingVariation hsD ht hs.2
  have hsum : (∑ k ∈ Finset.range n, D.couplingVariation s ^ k / (k.factorial : ℝ)) ≤
      ∑ k ∈ Finset.range n, D.couplingVariation t ^ k / (k.factorial : ℝ) :=
    Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (D.couplingVariation_nonneg s) hB k) (Nat.cast_nonneg _)
  have hbound : D.forcingBound * D.variation D.forcingCoefficient s *
      (∑ k ∈ Finset.range n, D.couplingVariation s ^ k / (k.factorial : ℝ)) ≤ C :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA D.forcingBound_nonneg) hsum (hsum₀ s)
      (mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _))
  have H := (D.continuousOn_iterate_and_norm_le n).2.1 s hsD
  exact ⟨(div_le_iff₀ (D.weight_pos 0 s hsD)).mp (H.1.trans hbound),
    (div_le_iff₀ (D.weight_pos 1 s hsD)).mp (H.2.trans hbound)⟩

/-- A fixed point with bounded normalized jet approaches the zero-start Picard iterates
with the factorial rate of the accumulated feedback variation. -/
theorem norm_sub_iterate_div_le_of_eqOn_transform {a b : EReal} (D : Data a b)
    {H : ℝ → ℂ × ℂ} (hH : AEStronglyMeasurable H (volume.restrict (interval a b)))
    (hfixed : EqOn H (D.transform H) (interval a b)) {t C : ℝ} (ht : t ∈ interval a b)
    (hbound : ∀ s ∈ initialSegment a t,
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s) (n : ℕ) :
    ∀ s ∈ initialSegment a t,
      ‖(H s).1 - (D.iterate n s).1‖ / D.weight 0 s ≤
          C * D.couplingVariation s ^ n / (n.factorial : ℝ) ∧
        ‖(H s).2 - (D.iterate n s).2‖ / D.weight 1 s ≤
          C * D.couplingVariation s ^ n / (n.factorial : ℝ) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg ((H t).1)).trans (hbound t ⟨ht.1, le_rfl⟩).1
    exact (mul_nonneg_iff_of_pos_right (D.weight_pos 0 t ht)).mp h
  have hinput (s : ℝ) (hs : s ∈ initialSegment a t) :
      IntegrableOn (fun u => D.inputWeight u *
        ‖D.forcingCoefficient u * D.forcingFunction u +
          D.valueCoefficient u * (H u).1 + D.derivativeCoefficient u * (H u).2‖ *
        ‖deriv D.path u‖) (initialSegment a s) :=
    D.integrableOn_weighted_forcing_of_initial_bound hH (initialSegment_subset_interval ht hs)
      hC (fun u hu => hbound u ⟨hu.1, hu.2.trans hs.2⟩)
  induction n with
  | zero =>
    intro s hs
    have hsD := initialSegment_subset_interval ht hs
    have hb : ‖(H s).1‖ / D.weight 0 s ≤ C ∧ ‖(H s).2‖ / D.weight 1 s ≤ C :=
      ⟨(div_le_iff₀ (D.weight_pos 0 s hsD)).mpr (hbound s hs).1,
        (div_le_iff₀ (D.weight_pos 1 s hsD)).mpr (hbound s hs).2⟩
    simpa only [iterate_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one] using hb
  | succ n ih =>
    intro s hs
    have hsD := initialSegment_subset_interval ht hs
    let E := fun u => C * D.couplingVariation u ^ n / (n.factorial : ℝ)
    have hEi : IntegrableOn (fun u => D.couplingDensity u * E u) (initialSegment a s) := by
      refine IntegrableOn.congr_fun
        ((D.integrableOn_couplingDensity_mul_pow_couplingVariation n hsD).const_mul
          (C / (n.factorial : ℝ))) ?_ (measurableSet_initialSegment a s)
      intro u _
      dsimp only [E]
      ring
    have hE (u : ℝ) (hu : u ∈ initialSegment a s) :
        ‖(H u).1 - (D.iterate n u).1‖ ≤ D.weight 0 u * E u ∧
          ‖(H u).2 - (D.iterate n u).2‖ ≤ D.weight 1 u * E u := by
      have hu' : u ∈ initialSegment a t := ⟨hu.1, hu.2.trans hs.2⟩
      have huD := initialSegment_subset_interval ht hu'
      constructor
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 0 u huD)).mp (ih u hu').1
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 1 u huD)).mp (ih u hu').2
    have J := D.norm_transform_sub_div_le_integral hH
      ((D.continuousOn_iterate_and_norm_le n).1.aestronglyMeasurable
        (isOpen_interval a b).measurableSet) hsD (hinput s hs)
      (D.integrableOn_weighted_forcing_iterate n hsD) hEi hE
    have hint : (∫ u in initialSegment a s, D.couplingDensity u * E u) =
        C * D.couplingVariation s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      calc
        _ = C / (n.factorial : ℝ) *
            ∫ u in initialSegment a s, D.couplingDensity u * D.couplingVariation u ^ n := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with u
          dsimp only [E]
          ring
        _ = _ := by
          rw [D.integral_couplingDensity_mul_pow_couplingVariation n hsD,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    rw [hint] at J
    simpa only [hfixed hsD, iterate_succ] using J

/-- An existing normalized solution is the pointwise limit of the zero-start Volterra
iterates, including when the initial endpoint is improper. -/
theorem IsSolution.tendsto_iterate {a b : EReal} {D : Data a b} {H : ℝ → ℂ × ℂ}
    (hH : D.IsSolution H) {t : ℝ} (ht : t ∈ interval a b) :
    Tendsto (fun n => D.iterate n t) atTop (𝓝 (H t)) := by
  obtain ⟨C, _, hbound⟩ := hH.exists_initial_norm_bound ht
  have hb := D.norm_sub_iterate_div_le_of_eqOn_transform
    (hH.1.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet)
    hH.2.1 ht hbound
  have hz : Tendsto (fun n => C * D.couplingVariation t ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (D.couplingVariation t)).const_mul C
  have h1 : Tendsto (fun n => (D.iterate n t).1) atTop (𝓝 (H t).1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hj : Tendsto (fun n => ‖(H t).1 - (D.iterate n t).1‖ / D.weight 0 t)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ => div_nonneg (norm_nonneg _) (D.weight_pos 0 t ht).le)
        (fun n => (hb n t ⟨ht.1, le_rfl⟩).1) hz
    have J := hj.mul_const (D.weight 0 t)
    simpa only [zero_mul, div_mul_cancel₀ _ (D.weight_pos 0 t ht).ne', norm_sub_rev] using J
  have h2 : Tendsto (fun n => (D.iterate n t).2) atTop (𝓝 (H t).2) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hj : Tendsto (fun n => ‖(H t).2 - (D.iterate n t).2‖ / D.weight 1 t)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ => div_nonneg (norm_nonneg _) (D.weight_pos 1 t ht).le)
        (fun n => (hb n t ⟨ht.1, le_rfl⟩).2) hz
    have J := hj.mul_const (D.weight 1 t)
    simpa only [zero_mul, div_mul_cancel₀ _ (D.weight_pos 1 t ht).ne', norm_sub_rev] using J
  exact h1.prodMk_nhds h2

/-- Two normalized solutions agree throughout the parameter interval. -/
theorem IsSolution.eqOn {a b : EReal} {D : Data a b} {H G : ℝ → ℂ × ℂ}
    (hH : D.IsSolution H) (hG : D.IsSolution G) : EqOn H G (interval a b) := by
  intro t ht
  exact tendsto_nhds_unique (hH.tendsto_iterate ht) (hG.tendsto_iterate ht)


/-- The two-component increments of the actual Volterra iteration form an absolutely
summable series at every interior parameter. -/
theorem summable_norm_iterate_succ_sub {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) :
    Summable (fun n => ‖D.iterate (n + 1) t - D.iterate n t‖) := by
  let A := D.forcingBound * D.variation D.forcingCoefficient t
  let B := D.couplingVariation t
  let W := max (D.weight 0 t) (D.weight 1 t)
  have hA : 0 ≤ A := mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)
  have hu : Summable (fun n => W * A * B ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using
      ((NormedSpace.expSeries_div_hasSum_exp B).mul_left (W * A)).summable
  apply hu.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hδ := (D.continuousOn_iterate_and_norm_le n).2.2 t ht
  have hU : 0 ≤ A * B ^ n / (n.factorial : ℝ) :=
    div_nonneg (mul_nonneg hA (pow_nonneg (D.couplingVariation_nonneg t) _))
      (Nat.cast_nonneg _)
  have h0 := (div_le_iff₀ (D.weight_pos 0 t ht)).mp hδ.1
  have h1 := (div_le_iff₀ (D.weight_pos 1 t ht)).mp hδ.2
  rw [Prod.norm_def]
  apply max_le
  · exact h0.trans (by
      calc
        _ = D.weight 0 t * (A * B ^ n / (n.factorial : ℝ)) := by ring
        _ ≤ W * (A * B ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hU
        _ = _ := by ring)
  · exact h1.trans (by
      calc
        _ = D.weight 1 t * (A * B ^ n / (n.factorial : ℝ)) := by ring
        _ ≤ W * (A * B ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hU
        _ = _ := by ring)

/-- The actual Volterra iterates converge uniformly on compact subsets to the sum of
successive increments. -/
theorem tendstoUniformlyOn_iterate_tsum {a b : EReal} (D : Data a b) {K : Set ℝ}
    (hK : IsCompact K) (hKD : K ⊆ interval a b) :
    TendstoUniformlyOn D.iterate
      (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)) atTop K := by
  by_cases hKn : K.Nonempty
  · obtain ⟨T, hTK, hmax⟩ := hK.exists_isGreatest hKn
    have hTD := hKD hTK
    obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn
      ((D.continuousOn_weight 0).mono hKD)
    obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
      ((D.continuousOn_weight 1).mono hKD)
    let W := max C₀ C₁
    let A := D.forcingBound * D.variation D.forcingCoefficient T
    let B := D.couplingVariation T
    have hA : 0 ≤ A := mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)
    have hB : 0 ≤ B := D.couplingVariation_nonneg T
    have hR (n : ℕ) : 0 ≤ A * B ^ n / (n.factorial : ℝ) :=
      div_nonneg (mul_nonneg hA (pow_nonneg hB _)) (Nat.cast_nonneg _)
    have hu : Summable (fun n => W * A * B ^ n / (n.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using
        ((NormedSpace.expSeries_div_hasSum_exp B).mul_left (W * A)).summable
    have hfu (n : ℕ) (s : ℝ) (hs : s ∈ K) :
        ‖D.iterate (n + 1) s - D.iterate n s‖ ≤ W * A * B ^ n / (n.factorial : ℝ) := by
      have hsD := hKD hs
      have hAs : D.forcingBound * D.variation D.forcingCoefficient s ≤ A :=
        mul_le_mul_of_nonneg_left
          (D.monotoneOn_variation
            (D.integrableOn_coefficients D.forcingCoefficient (by simp)) hsD hTD (hmax hs))
          D.forcingBound_nonneg
      have hBs : D.couplingVariation s ≤ B :=
        D.monotoneOn_couplingVariation hsD hTD (hmax hs)
      have hRle : D.forcingBound * D.variation D.forcingCoefficient s *
          D.couplingVariation s ^ n / (n.factorial : ℝ) ≤
            A * B ^ n / (n.factorial : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul hAs (pow_le_pow_left₀ (D.couplingVariation_nonneg s) hBs n)
            (pow_nonneg (D.couplingVariation_nonneg s) _) hA) (Nat.cast_nonneg _)
      have hδ := (D.continuousOn_iterate_and_norm_le n).2.2 s hsD
      have hw₀ : D.weight 0 s ≤ W :=
        ((le_abs_self _).trans (hC₀ s hs)).trans (le_max_left _ _)
      have hw₁ : D.weight 1 s ≤ W :=
        ((le_abs_self _).trans (hC₁ s hs)).trans (le_max_right _ _)
      have h0 := (div_le_iff₀ (D.weight_pos 0 s hsD)).mp (hδ.1.trans hRle)
      have h1 := (div_le_iff₀ (D.weight_pos 1 s hsD)).mp (hδ.2.trans hRle)
      rw [Prod.norm_def]
      apply max_le
      · exact h0.trans (by
          calc
            _ = D.weight 0 s * (A * B ^ n / (n.factorial : ℝ)) := by ring
            _ ≤ W * (A * B ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hw₀ (hR n)
            _ = _ := by ring)
      · exact h1.trans (by
          calc
            _ = D.weight 1 s * (A * B ^ n / (n.factorial : ℝ)) := by ring
            _ ≤ W * (A * B ^ n / (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hw₁ (hR n)
            _ = _ := by ring)
    apply (tendstoUniformlyOn_tsum_nat hu hfu).congr
    exact Eventually.of_forall fun n s _ => by
      dsimp only
      rw [Finset.sum_range_sub (fun k => D.iterate k s) n]
      simp only [iterate_zero, sub_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hKn]
    exact tendstoUniformlyOn_empty

/-- The sum of the Volterra increments is continuous throughout the parameter interval. -/
theorem continuousOn_tsum_iterate_succ_sub {a b : EReal} (D : Data a b) :
    ContinuousOn (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)) (interval a b) := by
  have hloc : TendstoLocallyUniformlyOn D.iterate
      (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)) atTop (interval a b) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_interval a b)).mpr
      (fun K hKD hK => D.tendstoUniformlyOn_iterate_tsum hK hKD)
  exact hloc.continuousOn
    (Frequently.of_forall fun n => (D.continuousOn_iterate_and_norm_le n).1)

/-- The actual Picard iterates converge pointwise to the sum of their increments. -/
theorem tendsto_iterate_tsum {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) :
    Tendsto (fun n => D.iterate n t) atTop
      (𝓝 (∑' n, (D.iterate (n + 1) t - D.iterate n t))) := by
  exact (D.tendstoUniformlyOn_iterate_tsum isCompact_singleton
    (singleton_subset_iff.mpr ht)).tendsto_at (mem_singleton t)

/-- The sum of the Picard increments satisfies the full exponential majorant. -/
theorem norm_tsum_iterate_succ_sub_div_le {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) :
    ‖(∑' n, (D.iterate (n + 1) t - D.iterate n t)).1‖ / D.weight 0 t ≤
        D.forcingBound * D.variation D.forcingCoefficient t * Real.exp (D.couplingVariation t) ∧
      ‖(∑' n, (D.iterate (n + 1) t - D.iterate n t)).2‖ / D.weight 1 t ≤
        D.forcingBound * D.variation D.forcingCoefficient t *
          Real.exp (D.couplingVariation t) := by
  have hlim := D.tendsto_iterate_tsum ht
  have he : HasSum (fun n => D.couplingVariation t ^ n / (n.factorial : ℝ))
      (Real.exp (D.couplingVariation t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs := he.tendsto_sum_nat.const_mul
    (D.forcingBound * D.variation D.forcingCoefficient t)
  constructor
  · exact le_of_tendsto_of_tendsto (hlim.fst_nhds.norm.div_const (D.weight 0 t)) hs
      (Eventually.of_forall fun n => ((D.continuousOn_iterate_and_norm_le n).2.1 t ht).1)
  · exact le_of_tendsto_of_tendsto (hlim.snd_nhds.norm.div_const (D.weight 1 t)) hs
      (Eventually.of_forall fun n => ((D.continuousOn_iterate_and_norm_le n).2.1 t ht).2)

/-- Normalizing by the kernel weights gives uniform convergence on a full initial segment,
including when that segment has an improper endpoint. -/
theorem tendstoUniformlyOn_normalized_iterate_tsum {a b : EReal} (D : Data a b) {t : ℝ}
    (ht : t ∈ interval a b) :
    TendstoUniformlyOn
      (fun n s => ((D.iterate n s).1 / (D.weight 0 s : ℂ),
        (D.iterate n s).2 / (D.weight 1 s : ℂ)))
      (fun s => ((∑' n, (D.iterate (n + 1) s - D.iterate n s)).1 /
          (D.weight 0 s : ℂ),
        (∑' n, (D.iterate (n + 1) s - D.iterate n s)).2 / (D.weight 1 s : ℂ)))
      atTop (initialSegment a t) := by
  let F := fun n s => ((D.iterate n s).1 / (D.weight 0 s : ℂ),
    (D.iterate n s).2 / (D.weight 1 s : ℂ))
  let A := D.forcingBound * D.variation D.forcingCoefficient t
  let B := D.couplingVariation t
  have hA : 0 ≤ A := mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)
  have hu : Summable (fun n => A * B ^ n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using
      ((NormedSpace.expSeries_div_hasSum_exp B).mul_left A).summable
  have hfu (n : ℕ) (s : ℝ) (hs : s ∈ initialSegment a t) :
      ‖F (n + 1) s - F n s‖ ≤ A * B ^ n / (n.factorial : ℝ) := by
    have hsD := initialSegment_subset_interval ht hs
    have hAs : D.forcingBound * D.variation D.forcingCoefficient s ≤ A :=
      mul_le_mul_of_nonneg_left
        (D.monotoneOn_variation
          (D.integrableOn_coefficients D.forcingCoefficient (by simp)) hsD ht hs.2)
        D.forcingBound_nonneg
    have hBs : D.couplingVariation s ≤ B :=
      D.monotoneOn_couplingVariation hsD ht hs.2
    have hRle : D.forcingBound * D.variation D.forcingCoefficient s *
        D.couplingVariation s ^ n / (n.factorial : ℝ) ≤
          A * B ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul hAs (pow_le_pow_left₀ (D.couplingVariation_nonneg s) hBs n)
          (pow_nonneg (D.couplingVariation_nonneg s) _) hA) (Nat.cast_nonneg _)
    have hδ := (D.continuousOn_iterate_and_norm_le n).2.2 s hsD
    simp only [F, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D.weight_pos 0 s hsD),
      abs_of_pos (D.weight_pos 1 s hsD)]
    exact max_le (hδ.1.trans hRle) (hδ.2.trans hRle)
  have hU : TendstoUniformlyOn F (fun s => ∑' n, (F (n + 1) s - F n s))
      atTop (initialSegment a t) := by
    apply (tendstoUniformlyOn_tsum_nat hu hfu).congr
    exact Eventually.of_forall fun n s _ => by
      dsimp only
      rw [Finset.sum_range_sub (fun k => F k s) n]
      simp only [F, iterate_zero, Prod.fst_zero, Prod.snd_zero, zero_div, Prod.mk_zero_zero,
        sub_zero]
  have hEq : EqOn (fun s => ∑' n, (F (n + 1) s - F n s))
      (fun s => ((∑' n, (D.iterate (n + 1) s - D.iterate n s)).1 /
          (D.weight 0 s : ℂ),
        (∑' n, (D.iterate (n + 1) s - D.iterate n s)).2 / (D.weight 1 s : ℂ)))
      (initialSegment a t) := by
    intro s hs
    have hsD := initialSegment_subset_interval ht hs
    have hlim := D.tendsto_iterate_tsum hsD
    exact tendsto_nhds_unique (hU.tendsto_at hs)
      ((hlim.fst_nhds.div_const (D.weight 0 s : ℂ)).prodMk_nhds
        (hlim.snd_nhds.div_const (D.weight 1 s : ℂ)))
  exact hU.congr_right hEq

/-- Every actual Volterra iterate satisfies the full exponential majorant. -/
theorem norm_iterate_div_le_exp {a b : EReal} (D : Data a b) (n : ℕ) {t : ℝ}
    (ht : t ∈ interval a b) :
    ‖(D.iterate n t).1‖ / D.weight 0 t ≤
        D.forcingBound * D.variation D.forcingCoefficient t * Real.exp (D.couplingVariation t) ∧
      ‖(D.iterate n t).2‖ / D.weight 1 t ≤
        D.forcingBound * D.variation D.forcingCoefficient t *
          Real.exp (D.couplingVariation t) := by
  have he : HasSum (fun k => D.couplingVariation t ^ k / (k.factorial : ℝ))
      (Real.exp (D.couplingVariation t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs : (∑ k ∈ Finset.range n, D.couplingVariation t ^ k / (k.factorial : ℝ)) ≤
      Real.exp (D.couplingVariation t) := by
    rw [← he.tsum_eq]
    exact he.summable.sum_le_tsum _ (fun k _ =>
      div_nonneg (pow_nonneg (D.couplingVariation_nonneg t) _) (Nat.cast_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hs
    (mul_nonneg D.forcingBound_nonneg (D.variation_nonneg D.forcingCoefficient t))
  have hN := (D.continuousOn_iterate_and_norm_le n).2.1 t ht
  exact ⟨hN.1.trans hm, hN.2.trans hm⟩

/-- The continuous Picard sum has a genuinely integrable weighted affine forcing on every
initial segment. -/
theorem integrableOn_weighted_forcing_tsum_iterate_succ_sub {a b : EReal} (D : Data a b)
    {t : ℝ} (ht : t ∈ interval a b) :
    let H := fun u => ∑' n, (D.iterate (n + 1) u - D.iterate n u)
    IntegrableOn (fun s => D.inputWeight s *
      ‖D.forcingCoefficient s * D.forcingFunction s + D.valueCoefficient s * (H s).1 +
        D.derivativeCoefficient s * (H s).2‖ * ‖deriv D.path s‖) (initialSegment a t) := by
  intro H
  have hHc : ContinuousOn H (interval a b) := D.continuousOn_tsum_iterate_succ_sub
  have hHm := hHc.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet
  let C := D.forcingBound * D.variation D.forcingCoefficient t *
    Real.exp (D.couplingVariation t)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _)) (Real.exp_pos _).le
  have hHbound (s : ℝ) (hs : s ∈ initialSegment a t) :
      ‖(H s).1‖ ≤ C * D.weight 0 s ∧ ‖(H s).2‖ ≤ C * D.weight 1 s := by
    have hsD := initialSegment_subset_interval ht hs
    have hE : D.forcingBound * D.variation D.forcingCoefficient s *
        Real.exp (D.couplingVariation s) ≤ C :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left
          (D.monotoneOn_variation
            (D.integrableOn_coefficients D.forcingCoefficient (by simp)) hsD ht hs.2)
          D.forcingBound_nonneg)
        (Real.exp_le_exp.mpr (D.monotoneOn_couplingVariation hsD ht hs.2))
        (Real.exp_pos _).le
        (mul_nonneg D.forcingBound_nonneg (D.variation_nonneg _ _))
    have hb := D.norm_tsum_iterate_succ_sub_div_le hsD
    exact ⟨(div_le_iff₀ (D.weight_pos 0 s hsD)).mp (hb.1.trans hE),
      (div_le_iff₀ (D.weight_pos 1 s hsD)).mp (hb.2.trans hE)⟩
  exact D.integrableOn_weighted_forcing_of_initial_bound hHm ht hC hHbound

/-- The sum of the Picard increments is a fixed point of the actual coupled Volterra
transform. -/
theorem eqOn_transform_tsum_iterate_succ_sub {a b : EReal} (D : Data a b) :
    EqOn (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t))
      (D.transform (fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)))
      (interval a b) := by
  let H := fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)
  have hHc : ContinuousOn H (interval a b) := D.continuousOn_tsum_iterate_succ_sub
  have hHm := hHc.aestronglyMeasurable (μ := volume) (isOpen_interval a b).measurableSet
  intro t ht
  have hinput := D.integrableOn_weighted_forcing_tsum_iterate_succ_sub ht
  have hU := D.tendstoUniformlyOn_normalized_iterate_tsum ht
  have htrans : Tendsto (fun n => D.transform (D.iterate n) t) atTop (𝓝 (D.transform H t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let W := max (D.weight 0 t) (D.weight 1 t)
    let B := D.couplingVariation t
    have hW : 0 ≤ W := (D.weight_pos 0 t ht).le.trans (le_max_left _ _)
    have hB : 0 ≤ B := D.couplingVariation_nonneg t
    have hden : 0 < W * B + 1 := by positivity
    let δ := ε / (W * B + 1)
    have hδ : 0 < δ := div_pos hε hden
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) δ hδ] with n hn
    have hEi : IntegrableOn (fun s => D.couplingDensity s * δ) (initialSegment a t) :=
      (D.integrableOn_couplingDensity ht).mul_const δ
    have hE (s : ℝ) (hs : s ∈ initialSegment a t) :
        ‖(H s).1 - (D.iterate n s).1‖ ≤ D.weight 0 s * δ ∧
          ‖(H s).2 - (D.iterate n s).2‖ ≤ D.weight 1 s * δ := by
      have hsD := initialSegment_subset_interval ht hs
      have hdist := hn s hs
      rw [dist_eq_norm] at hdist
      have h0 := (norm_fst_le _).trans hdist.le
      have h1 := (norm_snd_le _).trans hdist.le
      simp only [Prod.fst_sub, Prod.snd_sub, ← sub_div, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (D.weight_pos 0 s hsD),
        abs_of_pos (D.weight_pos 1 s hsD)] at h0 h1
      constructor
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 0 s hsD)).mp h0
      · rw [mul_comm]
        exact (div_le_iff₀ (D.weight_pos 1 s hsD)).mp h1
    have J := D.norm_transform_sub_div_le_integral hHm
      ((D.continuousOn_iterate_and_norm_le n).1.aestronglyMeasurable
        (isOpen_interval a b).measurableSet) ht hinput
      (D.integrableOn_weighted_forcing_iterate n ht) hEi hE
    have hint : (∫ s in initialSegment a t, D.couplingDensity s * δ) = δ * B := by
      rw [integral_mul_const, ← D.couplingVariation_eq_integral ht]
      dsimp only [B]
      ring
    rw [hint] at J
    have h0 := (div_le_iff₀ (D.weight_pos 0 t ht)).mp J.1
    have h1 := (div_le_iff₀ (D.weight_pos 1 t ht)).mp J.2
    have hnorm : ‖D.transform H t - D.transform (D.iterate n) t‖ ≤ W * (δ * B) := by
      rw [Prod.norm_def]
      apply max_le
      · exact h0.trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hδ.le hB))
      · exact h1.trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ.le hB))
    rw [dist_eq_norm, norm_sub_rev]
    refine hnorm.trans_lt ?_
    have heq : W * (δ * B) = ε * (W * B) / (W * B + 1) := by dsimp only [δ]; ring
    rw [heq]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [hε])
  have hlim : Tendsto (fun n => D.transform (D.iterate n) t) atTop (𝓝 (H t)) := by
    have J : Tendsto (fun n => D.iterate (n + 1) t) atTop (𝓝 (H t)) :=
      (D.tendsto_iterate_tsum ht).comp (tendsto_add_atTop_nat 1)
    simpa only [iterate_succ] using J
  exact tendsto_nhds_unique hlim htrans

/-- Both normalized components of the Picard sum vanish at the initial extended endpoint. -/
theorem tendsto_normalized_tsum_iterate_succ_sub_zero {a b : EReal} (D : Data a b) :
    Tendsto (fun t => (∑' n, (D.iterate (n + 1) t - D.iterate n t)).1 /
        (D.weight 0 t : ℂ))
      (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0) ∧
      Tendsto (fun t => (∑' n, (D.iterate (n + 1) t - D.iterate n t)).2 /
          (D.weight 1 t : ℂ))
        (comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)) (𝓝 0) := by
  let H := fun t => ∑' n, (D.iterate (n + 1) t - D.iterate n t)
  let l := comap (fun t : ℝ => (t : EReal)) (𝓝 a) ⊓ 𝓟 (interval a b)
  let R := fun t => D.forcingBound * D.variation D.forcingCoefficient t *
    Real.exp (D.couplingVariation t)
  have hR : Tendsto R l (𝓝 0) := by
    have hΦ := D.tendsto_variation_zero
      (D.integrableOn_coefficients D.forcingCoefficient (by simp))
    have he := (Real.continuous_exp.tendsto 0).comp D.tendsto_couplingVariation_zero
    have J := (hΦ.const_mul D.forcingBound).mul he
    have J0 : Tendsto R (comap (fun t : ℝ => (t : EReal)) (𝓝 a)) (𝓝 0) := by
      simpa only [R, Function.comp_def, mul_zero, zero_mul] using J
    exact J0.mono_left inf_le_left
  have h1 : Tendsto (fun t => ‖(H t).1 / (D.weight 0 t : ℂ)‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun t ht => by
      simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (D.weight_pos 0 t ht)] using (D.norm_tsum_iterate_succ_sub_div_le ht).1
  have h2 : Tendsto (fun t => ‖(H t).2 / (D.weight 1 t : ℂ)‖) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun t ht => by
      simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (D.weight_pos 1 t ht)] using (D.norm_tsum_iterate_succ_sub_div_le ht).2
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using h1
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using h2

end ODE.WeightedVolterra.Data

namespace ODE.WeightedVolterra.Data
open scoped ComplexConjugate
/-- Real kernel jets, coefficients and path derivatives give real Picard iterates. -/
theorem conj_iterate {a b : EReal} (D : Data a b)
    (hkernel : ∀ j t, t ∈ interval a b → ∀ s ∈ interval a b, s ≤ t →
      conj (D.kernel j t s) = D.kernel j t s)
    (hcoeff : ∀ f ∈ ({D.forcingCoefficient, D.valueCoefficient, D.derivativeCoefficient,
        D.forcingFunction} : Set (ℝ → ℂ)), ∀ s ∈ interval a b, conj (f s) = f s)
    (hpath : ∀ s ∈ interval a b, conj (deriv D.path s) = deriv D.path s)
    (n : ℕ) {t : ℝ} (ht : t ∈ interval a b) :
    conj (D.iterate n t).1 = (D.iterate n t).1 ∧
      conj (D.iterate n t).2 = (D.iterate n t).2 := by
  induction n generalizing t with
  | zero => simp only [iterate_zero, Prod.fst_zero, Prod.snd_zero, map_zero, and_self]
  | succ n ih =>
    have hstep (j : Fin 3) :
        conj (∫ s in initialSegment a t, D.kernel j t s *
          (D.forcingCoefficient s * D.forcingFunction s +
            D.valueCoefficient s * (D.iterate n s).1 +
              D.derivativeCoefficient s * (D.iterate n s).2) * deriv D.path s) =
        ∫ s in initialSegment a t, D.kernel j t s *
          (D.forcingCoefficient s * D.forcingFunction s +
            D.valueCoefficient s * (D.iterate n s).1 +
              D.derivativeCoefficient s * (D.iterate n s).2) * deriv D.path s := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_initialSegment a t)] with s hs
      have hsD := initialSegment_subset_interval ht hs
      simp only [map_mul, map_add, hkernel j t ht s hsD hs.2,
        hcoeff D.forcingCoefficient (by simp) s hsD,
        hcoeff D.forcingFunction (by simp) s hsD,
        hcoeff D.valueCoefficient (by simp) s hsD,
        hcoeff D.derivativeCoefficient (by simp) s hsD,
        (ih hsD).1, (ih hsD).2, hpath s hsD]
    simpa only [iterate_succ, transform_def] using And.intro (hstep 0) (hstep 1)

/-- Real kernel data give a real canonical normalized Volterra solution. -/
theorem conj_tsum_iterate_succ_sub {a b : EReal} (D : Data a b)
    (hkernel : ∀ j t, t ∈ interval a b → ∀ s ∈ interval a b, s ≤ t →
      conj (D.kernel j t s) = D.kernel j t s)
    (hcoeff : ∀ f ∈ ({D.forcingCoefficient, D.valueCoefficient, D.derivativeCoefficient,
        D.forcingFunction} : Set (ℝ → ℂ)), ∀ s ∈ interval a b, conj (f s) = f s)
    (hpath : ∀ s ∈ interval a b, conj (deriv D.path s) = deriv D.path s)
    {t : ℝ} (ht : t ∈ interval a b) :
    conj (∑' n, (D.iterate (n + 1) t - D.iterate n t)).1 =
        (∑' n, (D.iterate (n + 1) t - D.iterate n t)).1 ∧
      conj (∑' n, (D.iterate (n + 1) t - D.iterate n t)).2 =
        (∑' n, (D.iterate (n + 1) t - D.iterate n t)).2 := by
  have hlim := D.tendsto_iterate_tsum ht
  constructor
  · have hc := (Complex.continuous_conj.tendsto _).comp hlim.fst_nhds
    exact tendsto_nhds_unique
      (hc.congr fun n => (D.conj_iterate hkernel hcoeff hpath n ht).1) hlim.fst_nhds
  · have hc := (Complex.continuous_conj.tendsto _).comp hlim.snd_nhds
    exact tendsto_nhds_unique
      (hc.congr fun n => (D.conj_iterate hkernel hcoeff hpath n ht).2) hlim.snd_nhds
end ODE.WeightedVolterra.Data
