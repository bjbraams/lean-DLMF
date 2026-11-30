/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.ODE.SturmCount
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A strict maximum principle on a half-line

A twice differentiable real function on `(a,∞)` lies strictly below `L` when both endpoint
limits are at most `L` and the second derivative is positive at every critical point where
the function is at least `L`. No value or differentiability is required at `a`.

The proof applies the compact-interval maximum principle between points chosen from the
two endpoint limits, then excludes equality by the local derivative test.
-/

public noncomputable section

open Set Filter
open scoped Topology

namespace ODE

/-- A function with endpoint limits at most `L` stays strictly below `L` on a half-line
if its second derivative is positive at every critical point at or above that bound. -/
theorem lt_on_Ioi_of_maxPrinciple {f f' f'' : ℝ → ℝ} {a L leftLimit rightLimit : ℝ}
    (hf : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioi a, HasDerivAt f' (f'' x) x)
    (hleft : Tendsto f (𝓝[>] a) (𝓝 leftLimit)) (hright : Tendsto f atTop (𝓝 rightLimit))
    (hleftLimit : leftLimit ≤ L) (hrightLimit : rightLimit ≤ L)
    (hcurv : ∀ x ∈ Ioi a, L ≤ f x → f' x = 0 → 0 < f'' x) :
    ∀ x ∈ Ioi a, f x < L := by
  have hle (x : ℝ) (hx : x ∈ Ioi a) : f x ≤ L := by
    by_contra hnot
    have hxf : L < f x := lt_of_not_ge hnot
    let c := (L + f x) / 2
    have hLc : L < c := by dsimp only [c]; linarith [hxf]
    have hcf : c < f x := by dsimp only [c]; linarith [hxf]
    have hnear : ∀ᶠ y in 𝓝[>] a, y < x :=
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    have hl : ∀ᶠ y in 𝓝[>] a, y < x ∧ f y < c :=
      hnear.and
        (hleft.eventually (gt_mem_nhds (hleftLimit.trans_lt hLc)))
    have hmem : ∀ᶠ y in 𝓝[>] a, y ∈ Ioi a := self_mem_nhdsWithin
    obtain ⟨u, hu, hux, hfu⟩ := (hmem.and hl).exists
    obtain ⟨v, hxv, hfv⟩ := ((eventually_gt_atTop x).and
      (hright.eventually (gt_mem_nhds (hrightLimit.trans_lt hLc)))).exists
    have hI (y : ℝ) (hy : y ∈ Icc u v) : y ∈ Ioi a := lt_of_lt_of_le hu hy.1
    have hg (y : ℝ) (hy : y ∈ Ioo u v) : HasDerivAt (fun y => f y - c) (f' y) y :=
      (hf y (hI y ⟨hy.1.le,hy.2.le⟩)).sub_const c
    have hg' (y : ℝ) (hy : y ∈ Ioo u v) : HasDerivAt f' (f'' y) y :=
      hf' y (hI y ⟨hy.1.le,hy.2.le⟩)
    have hc : ContinuousOn (fun y => f y - c) (Icc u v) := fun y hy =>
      ((hf y (hI y hy)).sub_const c).continuousAt.continuousWithinAt
    have hbound := sturmCount_neg_of_maxPrinciple hc hg hg'
      (sub_neg.mpr hfu) (sub_neg.mpr hfv) (fun y hy hpos hzero =>
        hcurv y (hI y ⟨hy.1.le,hy.2.le⟩) (by linarith) hzero) x ⟨hux.le,hxv.le⟩
    linarith
  intro x hx
  have hbound := hle x hx
  apply lt_of_le_of_ne hbound
  intro heq
  have hloc : IsLocalMax f x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hle y hy).trans_eq heq.symm
  have hzero := hloc.hasDerivAt_eq_zero (hf x hx)
  exact sturmCount_not_isLocalMax
    (by filter_upwards [Ioi_mem_nhds hx] with y hy using hf y hy)
    (hf' x hx) hzero (hcurv x hx heq.ge hzero) hloc

end ODE
