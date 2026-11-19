/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differentiation of weighted triangular Volterra integrals

The moving-prefix Leibniz formula retains the diagonal boundary term and the next
path-normalized kernel jet. The weighted input density may be merely measurable and
integrable; continuity of the input is required only at the evaluation point. Finite
exceptional path points remain excluded only from differentiation.

The proof applies Mathlib's dominated parametric-integral differentiation theorem to a
diagonal clamping, then subtracts the diagonal tail using the fundamental theorem of
calculus. The clamped Lipschitz bound comes from Mathlib's mean value theorem.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ODE.WeightedVolterra.Data

/-- Clamping the first kernel variable to the diagonal preserves a locally uniform
Lipschitz bound obtained from the next kernel jet. -/
theorem lipschitzOnWith_clamped_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 2)
    {c U M s : ℝ} (hcU : c ≤ U)
    (hbox : Icc c U ⊆ interval a b \ D.exceptionalPoints)
    (hM : ∀ x ∈ Icc c U, ‖deriv D.path x‖ * D.weight j.succ x ≤ M)
    (hs : s ∈ initialSegment a U) (z : ℂ) :
    LipschitzOnWith (Real.nnabs (M * (D.inputWeight s * ‖z‖ * ‖deriv D.path s‖)))
      (fun x => D.kernel j.castSucc (max x s) s * z * deriv D.path s) (Icc c U) := by
  have hUD : U ∈ interval a b := (hbox ⟨hcU, le_rfl⟩).1
  have hsD := initialSegment_subset_interval hUD hs
  let J := Icc (max c s) U
  let f := fun x => D.kernel j.castSucc x s * z * deriv D.path s
  let g := fun x => deriv D.path x * D.kernel j.succ x s * z * deriv D.path s
  have hJ (x : ℝ) (hx : x ∈ J) : x ∈ Icc c U ∧ s ≤ x :=
    ⟨⟨(le_max_left _ _).trans hx.1, hx.2⟩, (le_max_right _ _).trans hx.1⟩
  have hd (x : ℝ) (hx : x ∈ J) : HasDerivWithinAt f (g x) J x := by
    exact (((D.hasDerivWithinAt_kernel j x s (hbox (hJ x hx).1) hsD (hJ x hx).2).mono
      (fun y hy => ⟨(hJ y hy).2, (hbox (hJ y hy).1).1⟩)).mul_const z).mul_const
        (deriv D.path s)
  have hbound (x : ℝ) (hx : x ∈ J) :
      ‖g x‖ ≤ M * (D.inputWeight s * ‖z‖ * ‖deriv D.path s‖) := by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ ‖deriv D.path x‖ * (D.weight j.succ x * D.inputWeight s) * ‖z‖ *
          ‖deriv D.path s‖ := by
        gcongr
        exact D.kernel_bound j.succ x s (hbox (hJ x hx).1).1 hsD (hJ x hx).2
      _ = (‖deriv D.path x‖ * D.weight j.succ x) *
          (D.inputWeight s * ‖z‖ * ‖deriv D.path s‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM x (hJ x hx).1)
        (mul_nonneg (mul_nonneg (D.inputWeight_pos s hsD).le (norm_nonneg _))
          (norm_nonneg _))
  -- Mathlib's mean value theorem gives the clamped Lipschitz majorant.
  have hLip : LipschitzOnWith
      (Real.nnabs (M * (D.inputWeight s * ‖z‖ * ‖deriv D.path s‖))) f J := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
    exact (hbound x hx).trans (le_abs_self _)
  have hmap : MapsTo (fun x => max x s) (Icc c U) J := by
    intro x hx
    exact ⟨max_le_max_right s hx.1, max_le hx.2 hs.2⟩
  simpa only [mul_one, Function.comp_def, id_eq, f] using
    hLip.comp ((LipschitzWith.id.max_const s).lipschitzOnWith) hmap

/-- A clamped weighted kernel integral on a fixed initial segment is genuinely integrable
for every first variable in a compact interior interval. -/
theorem integrableOn_clamped_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 3)
    {c U x : ℝ} (hcU : c ≤ U) (hbox : Icc c U ⊆ interval a b)
    (hx : x ∈ Icc c U) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a U)) :
    IntegrableOn (fun s => D.kernel j (max x s) s * F s * deriv D.path s)
      (initialSegment a U) := by
  have hUD := hbox ⟨hcU, le_rfl⟩
  have hmax (s : ℝ) (hs : s ∈ initialSegment a U) : max x s ∈ Icc c U :=
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hs.2⟩
  have hkc : ContinuousOn (fun s => D.kernel j (max x s) s) (initialSegment a U) := by
    exact (D.continuousOn_kernel j).comp
      (((continuous_const.max continuous_id).prodMk continuous_id).continuousOn)
      (fun s hs => ⟨hbox (hmax s hs), initialSegment_subset_interval hUD hs,
        le_max_right _ _⟩)
  have hm := ((hkc.aestronglyMeasurable (measurableSet_initialSegment a U)).mul
    (hF.mono_set (initialSegment_subset_interval hUD))).mul
      (measurable_deriv D.path).aestronglyMeasurable.restrict
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((D.continuousOn_weight j).mono hbox)
  refine (hFi.const_mul W).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_initialSegment a U)] with s hs
  have hsD := initialSegment_subset_interval hUD hs
  have hmaxD := hbox (hmax s hs)
  have hw : D.weight j (max x s) ≤ W :=
    (le_abs_self _).trans (hW _ (hmax s hs))
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (D.weight j (max x s) * D.inputWeight s) * ‖F s‖ * ‖deriv D.path s‖ := by
      gcongr
      exact D.kernel_bound j (max x s) s hmaxD hsD (le_max_right _ _)
    _ = D.weight j (max x s) * (D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw
      (mul_nonneg (mul_nonneg (D.inputWeight_pos s hsD).le (norm_nonneg _)) (norm_nonneg _))

/-- Differentiating a kernel clamped to its diagonal on a fixed initial integration
segment gives the next kernel jet below the evaluation point. The weighted input may
be merely measurable and integrable. -/
theorem hasDerivAt_integral_clamped_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 2)
    {c U t : ℝ} (ht : t ∈ Ioo c U)
    (hbox : Icc c U ⊆ interval a b \ D.exceptionalPoints) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a U)) :
    HasDerivAt (fun x => ∫ s in initialSegment a U,
      D.kernel j.castSucc (max x s) s * F s * deriv D.path s)
      (deriv D.path t * ∫ s in initialSegment a t,
        D.kernel j.succ t s * F s * deriv D.path s) t := by
  have hcU := ht.1.le.trans ht.2.le
  have hboxD : Icc c U ⊆ interval a b := fun x hx => (hbox hx).1
  have htD := hbox ⟨ht.1.le, ht.2.le⟩
  have hUD := hboxD ⟨hcU, le_rfl⟩
  have hreg : IsOpen (interval a b \ D.exceptionalPoints) :=
    (isOpen_interval a b).sdiff D.exceptionalPoints.finite_toSet.isClosed
  have hpc := D.contDiffOn_path.continuousOn_deriv_of_isOpen hreg (by norm_num)
  have hmc : ContinuousOn (fun x => ‖deriv D.path x‖ * D.weight j.succ x) (Icc c U) :=
    (hpc.norm.mono hbox).mul ((D.continuousOn_weight j.succ).mono hboxD)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  have hMb (x : ℝ) (hx : x ∈ Icc c U) : ‖deriv D.path x‖ * D.weight j.succ x ≤ M :=
    (le_abs_self _).trans (hM x hx)
  have hseg : initialSegment a t ⊆ initialSegment a U := fun s hs =>
    ⟨hs.1, hs.2.trans ht.2.le⟩
  let g := fun s => deriv D.path t * (initialSegment a t).indicator
    (fun s => D.kernel j.succ t s * F s * deriv D.path s) s
  have hgi : Integrable g volume := by
    exact ((D.integrableOn_kernel_mul j.succ hF htD.1 (hFi.mono_set hseg)).integrable_indicator
        (measurableSet_initialSegment a t)).const_mul (deriv D.path t)
  have hdiff : ∀ᵐ s ∂volume.restrict (initialSegment a U),
      HasDerivAt (fun x => D.kernel j.castSucc (max x s) s * F s * deriv D.path s) (g s) t := by
    filter_upwards [ae_restrict_mem (measurableSet_initialSegment a U),
      (volume.restrict (initialSegment a U)).ae_ne t] with s hs hne
    have hsD := initialSegment_subset_interval hUD hs
    rcases lt_or_gt_of_ne hne with hst | hts
    · have hd := (((D.hasDerivWithinAt_kernel j t s htD hsD hst.le).hasDerivAt
        (inter_mem (Ici_mem_nhds hst) ((isOpen_interval a b).mem_nhds htD.1))).mul_const
          (F s)).mul_const (deriv D.path s)
      have heq : (fun x => D.kernel j.castSucc (max x s) s * F s * deriv D.path s) =ᶠ[𝓝 t]
          (fun x => D.kernel j.castSucc x s * F s * deriv D.path s) := by
        filter_upwards [Ioi_mem_nhds hst] with x hx
        simp only [max_eq_left (mem_Ioi.mp hx).le]
      simpa only [g, indicator_of_mem (show s ∈ initialSegment a t from ⟨hs.1, hst.le⟩),
        mul_assoc] using hd.congr_of_eventuallyEq heq
    · have heq : (fun x => D.kernel j.castSucc (max x s) s * F s * deriv D.path s) =ᶠ[𝓝 t]
          (fun _ => D.kernel j.castSucc s s * F s * deriv D.path s) := by
        filter_upwards [Iio_mem_nhds hts] with x hx
        simp only [max_eq_right (mem_Iio.mp hx).le]
      simpa only [g, indicator_of_notMem
        (show s ∉ initialSegment a t from fun h => hts.not_ge h.2), mul_zero] using
          (hasDerivAt_const t
            (D.kernel j.castSucc s s * F s * deriv D.path s)).congr_of_eventuallyEq heq
  have hLip : ∀ᵐ s ∂volume.restrict (initialSegment a U),
      LipschitzOnWith (Real.nnabs (M * (D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)))
        (fun x => D.kernel j.castSucc (max x s) s * F s * deriv D.path s) (Icc c U) := by
    filter_upwards [ae_restrict_mem (measurableSet_initialSegment a U)] with s hs
    exact D.lipschitzOnWith_clamped_kernel_mul j hcU hbox hMb hs (F s)
  have hm : ∀ᶠ x in 𝓝 t,
      AEStronglyMeasurable (fun s => D.kernel j.castSucc (max x s) s * F s * deriv D.path s)
        (volume.restrict (initialSegment a U)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact (D.integrableOn_clamped_kernel_mul j.castSucc hcU hboxD hx hF hFi).aestronglyMeasurable
  have hi := D.integrableOn_clamped_kernel_mul j.castSucc hcU hboxD ⟨ht.1.le, ht.2.le⟩ hF hFi
  -- Apply Mathlib's dominated parameter-differentiation theorem to the clamped kernel.
  have H := (hasDerivAt_integral_of_dominated_loc_of_lip (Icc_mem_nhds ht.1 ht.2)
    hm hi hgi.aestronglyMeasurable.restrict hLip (hFi.const_mul M) hdiff).2
  have hint : (∫ s in initialSegment a U, g s) = deriv D.path t *
      ∫ s in initialSegment a t, D.kernel j.succ t s * F s * deriv D.path s := by
    dsimp only [g]
    rw [integral_const_mul, integral_indicator (measurableSet_initialSegment a t),
      Measure.restrict_restrict (measurableSet_initialSegment a t), inter_eq_left.mpr hseg]
  rwa [hint] at H

/-- The diagonal kernel multiplied by a weighted integrable input is integrable on every
compact interior interval. -/
theorem integrableOn_diagonal_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 3)
    {c U : ℝ} (hbox : Icc c U ⊆ interval a b) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a U)) :
    IntegrableOn (fun s => D.kernel j s s * F s * deriv D.path s) (Icc c U) := by
  have hboxseg : Icc c U ⊆ initialSegment a U := fun s hs => ⟨(hbox hs).1, hs.2⟩
  have hkc : ContinuousOn (fun s => D.kernel j s s) (Icc c U) :=
    (D.continuousOn_kernel j).comp (continuousOn_id.prodMk continuousOn_id)
      (fun s hs => ⟨hbox hs, hbox hs, le_rfl⟩)
  have hm := ((hkc.aestronglyMeasurable measurableSet_Icc).mul
    (hF.mono_set hbox)).mul (measurable_deriv D.path).aestronglyMeasurable.restrict
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((D.continuousOn_weight j).mono hbox)
  refine ((hFi.mono_set hboxseg).const_mul W).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsD := hbox hs
  have hw : D.weight j s ≤ W := (le_abs_self _).trans (hW s hs)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (D.weight j s * D.inputWeight s) * ‖F s‖ * ‖deriv D.path s‖ := by
      gcongr
      exact D.kernel_bound j s s hsD hsD le_rfl
    _ = D.weight j s * (D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw
      (mul_nonneg (mul_nonneg (D.inputWeight_pos s hsD).le (norm_nonneg _)) (norm_nonneg _))

/-- Leibniz differentiation for a weighted Volterra kernel on a compact regular
parameter neighborhood. Only the weighted input density is required to be integrable. -/
theorem hasDerivAt_integral_kernel_mul_of_Icc {a b : EReal} (D : Data a b) (j : Fin 2)
    {c U t : ℝ} (ht : t ∈ Ioo c U)
    (hbox : Icc c U ⊆ interval a b \ D.exceptionalPoints) {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
      (initialSegment a U)) (hFc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ s in initialSegment a x,
      D.kernel j.castSucc x s * F s * deriv D.path s)
      (D.kernel j.castSucc t t * F t * deriv D.path t + deriv D.path t *
        ∫ s in initialSegment a t, D.kernel j.succ t s * F s * deriv D.path s) t := by
  have hcU := ht.1.le.trans ht.2.le
  have hboxD : Icc c U ⊆ interval a b := fun x hx => (hbox hx).1
  have htD := hbox ⟨ht.1.le, ht.2.le⟩
  have hUD := hboxD ⟨hcU, le_rfl⟩
  let I := fun x => ∫ s in initialSegment a x,
    D.kernel j.castSucc x s * F s * deriv D.path s
  let E := fun x => ∫ s in initialSegment a U,
    D.kernel j.castSucc (max x s) s * F s * deriv D.path s
  let d := fun s => D.kernel j.castSucc s s * F s * deriv D.path s
  have hdc := D.integrableOn_diagonal_kernel_mul j.castSucc hboxD hF hFi
  have hdi : IntervalIntegrable d volume t U :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2.le).mpr
      (hdc.mono_set (Icc_subset_Icc ht.1.le le_rfl))
  have hkd : ContinuousOn (fun s => D.kernel j.castSucc s s) (interval a b) :=
    (D.continuousOn_kernel j.castSucc).comp (continuousOn_id.prodMk continuousOn_id)
      (fun s hs => ⟨hs, hs, le_rfl⟩)
  have hreg : IsOpen (interval a b \ D.exceptionalPoints) :=
    (isOpen_interval a b).sdiff D.exceptionalPoints.finite_toSet.isClosed
  have hpc := D.contDiffOn_path.continuousOn_deriv_of_isOpen hreg (by norm_num)
  have hdat : ContinuousAt d t :=
    (((hkd.continuousAt ((isOpen_interval a b).mem_nhds htD.1)).mul hFc).mul
      (hpc.continuousAt (hreg.mem_nhds htD)))
  have hdm : AEStronglyMeasurable d (volume.restrict (interval a b)) :=
    ((hkd.aestronglyMeasurable (isOpen_interval a b).measurableSet).mul hF).mul
      (measurable_deriv D.path).aestronglyMeasurable.restrict
  have hJ := intervalIntegral.integral_hasDerivAt_left hdi
    ⟨interval a b, (isOpen_interval a b).mem_nhds htD.1, hdm⟩ hdat
  have hE := D.hasDerivAt_integral_clamped_kernel_mul j ht hbox hF hFi
  have heq : I =ᶠ[𝓝 t] (fun x => E x - ∫ s in x..U, d s) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    have hxD := hboxD hx
    have hseg : initialSegment a x ⊆ initialSegment a U := fun s hs =>
      ⟨hs.1, hs.2.trans hx.2⟩
    have htail : Ioc x U ⊆ initialSegment a U := fun s hs =>
      ⟨hxD.1.trans_le (EReal.coe_le_coe_iff.mpr hs.1.le), hs.2⟩
    have hset : initialSegment a U = initialSegment a x ∪ Ioc x U := by
      ext s
      constructor
      · intro hs
        by_cases hsx : s ≤ x
        · exact Or.inl ⟨hs.1, hsx⟩
        · exact Or.inr ⟨not_le.mp hsx, hs.2⟩
      · rintro (hs | hs)
        · exact hseg hs
        · exact htail hs
    have hdisj : Disjoint (initialSegment a x) (Ioc x U) := by
      apply disjoint_left.mpr
      intro s hs ht
      exact ht.1.not_ge hs.2
    have hix := D.integrableOn_clamped_kernel_mul j.castSucc hcU hboxD hx hF hFi
    have hsplit : E x = I x + ∫ s in x..U, d s := by
      dsimp only [E, I]
      rw [hset, setIntegral_union hdisj measurableSet_Ioc
        (hix.mono_set hseg) (hix.mono_set htail), intervalIntegral.integral_of_le hx.2]
      congr 1
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_initialSegment a x)] with s hs
        simp only [max_eq_left hs.2]
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simp only [max_eq_right hs.1.le, d]
    exact (eq_sub_iff_add_eq.mpr hsplit.symm)
  have H : HasDerivAt I
      ((deriv D.path t * ∫ s in initialSegment a t,
        D.kernel j.succ t s * F s * deriv D.path s) - -d t) t :=
    (hE.sub hJ).congr_of_eventuallyEq heq
  simpa only [I, d, sub_neg_eq_add, add_comm] using H

/-- Leibniz differentiation of the actual weighted Volterra kernel integral at a regular
path point, retaining both the diagonal boundary term and the next kernel jet. -/
theorem hasDerivAt_integral_kernel_mul {a b : EReal} (D : Data a b) (j : Fin 2)
    {F : ℝ → ℂ} (hF : AEStronglyMeasurable F (volume.restrict (interval a b)))
    (hFi : ∀ u ∈ interval a b,
      IntegrableOn (fun s => D.inputWeight s * ‖F s‖ * ‖deriv D.path s‖)
        (initialSegment a u)) {t : ℝ} (ht : t ∈ interval a b \ D.exceptionalPoints)
    (hFc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ s in initialSegment a x,
      D.kernel j.castSucc x s * F s * deriv D.path s)
      (D.kernel j.castSucc t t * F t * deriv D.path t + deriv D.path t *
        ∫ s in initialSegment a t, D.kernel j.succ t s * F s * deriv D.path s) t := by
  have hreg : IsOpen (interval a b \ D.exceptionalPoints) :=
    (isOpen_interval a b).sdiff D.exceptionalPoints.finite_toSet.isClosed
  obtain ⟨c, U, hctU, hnh, hbox⟩ := exists_Icc_mem_subset_of_mem_nhds (hreg.mem_nhds ht)
  have htIoo := Icc_mem_nhds_iff.mp hnh
  exact D.hasDerivAt_integral_kernel_mul_of_Icc j htIoo hbox hF
    (hFi U (hbox ⟨hctU.1.trans hctU.2, le_rfl⟩).1) hFc

end ODE.WeightedVolterra.Data
