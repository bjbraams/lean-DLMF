/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.ODE.SturmComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Strict comparison of consecutive Sturm zero gaps

For a real normal-form solution `u'' + q u = 0`, a strictly increasing coefficient
makes consecutive zero gaps strictly decrease, while a strictly decreasing
coefficient makes them strictly increase. Translating the solution by one gap
reduces both claims to strict Sturm comparison. Only the closed interval spanning
the two gaps and the derivatives there are required.
-/

public noncomputable section
open Set

namespace ODE
/-- An increasing Sturm coefficient makes successive zero gaps strictly decrease. -/
theorem sub_lt_sub_of_strictMonoOn_sturm_coefficient
    {u u' q : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hu : ∀ t ∈ Icc a c, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc a c, HasDerivAt u' (-(q t * u t)) t)
    (hq : StrictMonoOn q (Icc a c)) (ha : u a = 0) (hb : u b = 0)
    (hgap : ∀ t ∈ Ioo a b, u t ≠ 0) (hgap' : ∀ t ∈ Ioo b c, u t ≠ 0) :
    c - b < b - a := by
  by_contra hnot
  have hle : b - a ≤ c - b := le_of_not_gt hnot
  let d : ℝ := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc a c :=
    ⟨ht.1, ht.2.trans hbc.le⟩
  have hshift (t : ℝ) (ht : t ∈ Icc a b) : t + d ∈ Icc a c := by
    constructor <;> dsimp only [d] <;> linarith [ht.1, ht.2, hle]
  have hdu (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => 1 * u' s) (-(q t * u t)) t := by
    simpa only [one_mul] using hu' t (hmem t ht)
  have hdv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => u (s + d)) (u' (t + d)) t := by
    convert (hu (t + d) (hshift t ht)).comp t
      ((hasDerivAt_id t).add_const d) using 1
    · rfl
    · simp only [mul_one]
  have hdv' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => 1 * u' (s + d)) (-(q (t + d) * u (t + d))) t := by
    convert (hu' (t + d) (hshift t ht)).comp t
      ((hasDerivAt_id t).add_const d) using 1
    · ext s
      exact one_mul _
    · simp only [mul_one]
  obtain ⟨t, ht, hzero⟩ := sturm_comparison_strict (p := fun _ => 1)
    (q₁ := q) (q₂ := fun t => q (t + d)) hab
    (fun t ht => hu t (hmem t ht)) hdu hdv hdv' zero_le_one zero_le_one
    (fun t ht => hq (hmem t (Ioo_subset_Icc_self ht))
      (hshift t (Ioo_subset_Icc_self ht)) (lt_add_of_pos_right t hd)) ha hb hgap
  exact hgap' (t + d) ⟨by dsimp only [d]; linarith [ht.1],
    by dsimp only [d]; linarith [ht.2]⟩ hzero
/-- A decreasing Sturm coefficient makes successive zero gaps strictly increase. -/
theorem sub_lt_sub_of_strictAntiOn_sturm_coefficient
    {u u' q : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hu : ∀ t ∈ Icc a c, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc a c, HasDerivAt u' (-(q t * u t)) t)
    (hq : StrictAntiOn q (Icc a c)) (hb : u b = 0) (hc : u c = 0)
    (hgap : ∀ t ∈ Ioo a b, u t ≠ 0) (hgap' : ∀ t ∈ Ioo b c, u t ≠ 0) :
    b - a < c - b := by
  by_contra hnot
  have hle : c - b ≤ b - a := le_of_not_gt hnot
  let d : ℝ := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have he : a < c - d := by dsimp only [d]; linarith
  have hmem (t : ℝ) (ht : t ∈ Icc a (c - d)) : t ∈ Icc a c :=
    ⟨ht.1, by linarith [ht.2]⟩
  have hshift (t : ℝ) (ht : t ∈ Icc a (c - d)) : t + d ∈ Icc a c := by
    constructor <;> dsimp only [d] <;> linarith [ht.1, ht.2]
  have hdu (t : ℝ) (ht : t ∈ Icc a (c - d)) :
      HasDerivAt (fun s => u (s + d)) (u' (t + d)) t := by
    convert (hu (t + d) (hshift t ht)).comp t
      ((hasDerivAt_id t).add_const d) using 1
    · rfl
    · simp only [mul_one]
  have hdu' (t : ℝ) (ht : t ∈ Icc a (c - d)) :
      HasDerivAt (fun s => 1 * u' (s + d)) (-(q (t + d) * u (t + d))) t := by
    convert (hu' (t + d) (hshift t ht)).comp t
      ((hasDerivAt_id t).add_const d) using 1
    · ext s
      exact one_mul _
    · simp only [mul_one]
  have hdv (t : ℝ) (ht : t ∈ Icc a (c - d)) :
      HasDerivAt (fun s => 1 * u' s) (-(q t * u t)) t := by
    simpa only [one_mul] using hu' t (hmem t ht)
  have hleft : u (a + d) = 0 := by simpa only [d, add_sub_cancel] using hb
  have hright : u (c - d + d) = 0 := by simpa only [sub_add_cancel] using hc
  obtain ⟨t, ht, hzero⟩ := sturm_comparison_strict (p := fun _ => 1)
    (q₁ := fun t => q (t + d)) (q₂ := q) he hdu hdu'
    (fun t ht => hu t (hmem t ht)) hdv zero_le_one zero_le_one
    (fun t ht => hq (hmem t (Ioo_subset_Icc_self ht))
      (hshift t (Ioo_subset_Icc_self ht)) (lt_add_of_pos_right t hd)) hleft hright
    (fun t ht => hgap' (t + d) ⟨by dsimp only [d]; linarith [ht.1], by linarith [ht.2]⟩)
  exact hgap t ⟨ht.1, by dsimp only [d] at ht; linarith [ht.2, hle]⟩ hzero
end ODE
