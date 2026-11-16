/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantitative error in an asymptotic real inverse

Olver, *Asymptotics and Special Functions*, Chapter 1, Theorem 5.1, p. 13,
synopsis O-1.07. An eventual error constant `k` transfers to any strictly
larger inverse error constant, with a common sufficiently large threshold. Mathlib's
intermediate-value theorem gives the inverse on a ray; continuity of real powers and
`t / f(t) → 1` transfer the quantitative bound without differentiability assumptions.
-/

@[expose] public section

open Filter Asymptotics Set
open scoped Topology

namespace Real

/-- A continuous strictly increasing map asymptotic to the identity has a unique large
inverse, with the quantitative transferred error bound. Olver, Chapter 1,
Theorem 5.1, p. 13, synopsis O-1.07. The error power may be any fixed real number. -/
theorem existsUnique_root_and_error_le_of_isEquivalent {a k l p : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hkl : k < l) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hmono : StrictMonoOn f (Set.Ici a))
    (hequiv : f ~[atTop] (fun t : ℝ => t))
    (herror : ∀ᶠ t : ℝ in atTop, |f t - t| ≤ k * t ^ (-p)) :
    ∃ U > 0, ∀ u : ℝ, U ≤ u →
      (∃! t : Set.Ici a, f t = u) ∧
        ∀ t : ℝ, a ≤ t → f t = u → |t - u| ≤ l * u ^ (-p) := by
  have hinfty : Tendsto f atTop atTop := hequiv.symm.tendsto_atTop tendsto_id
  have hfpos : ∀ᶠ t in atTop, 0 < f t := hinfty.eventually (eventually_gt_atTop 0)
  have hratio : Tendsto (fun t : ℝ => t / f t) atTop (𝓝 1) := by
    exact (isEquivalent_iff_tendsto_one (hfpos.mono fun _ ht => ht.ne')).mp hequiv.symm
  have hratioPow : Tendsto (fun t : ℝ => k * (t / f t) ^ (-p)) atTop (𝓝 k) := by
    simpa only [one_rpow, mul_one] using
      (hratio.rpow_const (Or.inl one_ne_zero)).const_mul k
  have htail : ∀ᶠ t in atTop, |f t - t| ≤ l * (f t) ^ (-p) := by
    filter_upwards [herror, hratioPow.eventually (gt_mem_nhds hkl),
      hfpos, eventually_ge_atTop a] with t herr hrat hft hta
    have ht : 0 < t := ha.trans_le hta
    calc
      |f t - t| ≤ k * t ^ (-p) := herr
      _ = (k * (t / f t) ^ (-p)) * (f t) ^ (-p) := by
        rw [div_rpow ht.le hft.le, mul_assoc,
          div_mul_cancel₀ _ (rpow_pos_of_pos hft (-p)).ne']
      _ ≤ l * (f t) ^ (-p) := mul_le_mul hrat.le le_rfl (rpow_nonneg hft.le _) (hk.trans hkl.le)
  obtain ⟨T, hT⟩ := eventually_atTop.mp htail
  let A := max a T
  let U := max 1 (max (f a) (f A))
  have hU1 : 1 ≤ U := le_max_left _ _
  have hUa : f a ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hUA : f A ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hsurj : f '' Ici a = Ici (f a) := hf.image_Ici_of_monotoneOn hmono.monotoneOn hinfty
  refine ⟨U, lt_of_lt_of_le zero_lt_one hU1, fun u hu => ?_⟩
  have huf : u ∈ f '' Ici a := by
    rw [hsurj]
    exact hUa.trans hu
  obtain ⟨t, ht, hft⟩ := huf
  constructor
  · refine ⟨⟨t, ht⟩, hft, ?_⟩
    intro y hy
    apply Subtype.ext
    exact hmono.injOn y.property ht (hy.trans hft.symm)
  · intro t ht hft
    have hAt : A ≤ t := by
      by_contra h
      have hlt := hmono ht (le_max_left a T) (lt_of_not_ge h)
      rw [hft] at hlt
      exact (not_lt_of_ge (hUA.trans hu)) hlt
    have he := hT t ((le_max_right a T).trans hAt)
    rw [hft, abs_sub_comm] at he
    exact he

end Real
