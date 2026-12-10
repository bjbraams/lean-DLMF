/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Integrability from majorants on both tails
-/

public noncomputable section

open Filter Set

namespace MeasureTheory

/-- A locally integrable function with integrable majorants on both tails is integrable. -/
theorem integrable_of_integrableOn_Icc_of_eventually_norm_le
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : AEStronglyMeasurable f)
    (hLocal : ∀ R : ℝ, 0 ≤ R → IntegrableOn f (Icc (-R) R))
    {gp gm : ℝ → ℝ} (hgp : Integrable gp) (hgm : Integrable gm)
    (hp : ∀ᶠ t in atTop, ‖f t‖ ≤ gp t) (hm : ∀ᶠ t in atBot, ‖f t‖ ≤ gm t) : Integrable f := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hp
  obtain ⟨B, hB⟩ := eventually_atBot.mp hm
  let R := max (|A|) (|B|)
  have hR : 0 ≤ R := (abs_nonneg A).trans (le_max_left _ _)
  let K := Icc (-R) R
  have hi : Integrable (K.indicator fun t => ‖f t‖) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (hLocal R hR).norm
  refine ((hgp.abs.add hgm.abs).add hi).mono' hf (Eventually.of_forall fun t => ?_)
  change ‖f t‖ ≤ |gp t| + |gm t| + K.indicator (fun t => ‖f t‖) t
  have hI : 0 ≤ K.indicator (fun t => ‖f t‖) t := by
    by_cases ht : t ∈ K <;> simp [ht]
  by_cases ht : t ∈ K
  · rw [indicator_of_mem ht]
    linarith [abs_nonneg (gp t), abs_nonneg (gm t)]
  · have hh : t < -R ∨ R < t := by
      by_cases h : t < -R
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun h' => ht ⟨le_of_not_gt h, h'⟩)
    rcases hh with hh | hh
    · have hB' : t ≤ B := hh.le.trans
        (neg_le.mpr ((neg_le_abs B).trans (le_max_right _ _)))
      linarith [hB t hB', le_abs_self (gm t), abs_nonneg (gp t)]
    · have hA' : A ≤ t := (le_abs_self A).trans ((le_max_left _ _).trans hh.le)
      linarith [hA t hA', le_abs_self (gp t), abs_nonneg (gm t)]

end MeasureTheory
