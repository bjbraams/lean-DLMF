/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.ODE.SturmDeformationContinuity
public import DLMFMathlib.Order.Set.NthLeast
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import DLMFMathlib.Analysis.ODE.SturmDeformation

/-!
# Continuous enumeration of finitely many simple zeros

For a real function family with a jointly continuous value and argument derivative,
simple zeros in a fixed interval vary continuously when their number is constant
and no zero enters through the left endpoint. Finite-rank order statistics fix
the enumeration. The proof uses the local zero-continuation and exclusion estimates
of `ODE.SturmDeformation`; the endpoint lemmas verify the zero-free condition.

## Main results

* `Real.exists_continuous_zero_enumeration`: continuous ordered zero branches.
* `Real.exists_Ioc_eventually_ne_zero_of_ne`: exclusion from a nonzero endpoint.
* `Real.exists_Ioc_eventually_ne_zero_of_eq_zero`: exclusion from a simple endpoint zero.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Real

/-- **Continuity of the zeros in `(0, L)`.** For a family `y(t, ·)` with jointly continuous `y`,
`∂ₓ y`, simple zeros, a constant number `n` of zeros in `(0, L)` and no zeros entering at `0`,
the zeros in `(0, L)` are `n` continuous functions of `t`. -/
theorem exists_continuous_zero_enumeration {Y Y' : ℝ → ℝ → ℝ} {L : ℝ}
    (hcY : Continuous (Function.uncurry Y)) (hcY' : Continuous (Function.uncurry Y'))
    (hd : ∀ t x, HasDerivAt (Y t) (Y' t x) x) (hs : ∀ t x, Y t x = 0 → Y' t x ≠ 0)
    (hA : ∀ t₀, ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Ioc 0 η, Y t x ≠ 0) {n : ℕ}
    (hn : ∀ t, {x | x ∈ Ioo 0 L ∧ Y t x = 0}.encard = n) :
    ∃ Z : Fin n → ℝ → ℝ, (∀ k, Continuous (Z k)) ∧
      ∀ t, {x | x ∈ Ioo 0 L ∧ Y t x = 0} = range fun k => Z k t := by
  set E := fun t => {x | x ∈ Ioo 0 L ∧ Y t x = 0} with hE
  refine ⟨fun k t => Set.nthLeast (E t) k, fun k => ?_, fun t => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hz, hzk⟩ := Set.nthLeast_spec (Set.exists_encard_inter_Iio_eq (hn t₀) k.2)
    set z := Set.nthLeast (E t₀) k with hzdef
    have hT : ∀ t x, x ≤ L → {y | 0 < y ∧ Y t y = 0} ∩ Iio x = E t ∩ Iio x := by
      intro t x hx
      ext y
      simp only [hE, mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Iio]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by linarith⟩, h2⟩, h3⟩
      · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨η, hη, hAη⟩ := hA t₀
    have hεL : 0 < min ε (L - z) := lt_min hε (by linarith [hz.1.2])
    have hev := ODE.SturmDeformation.eventually_exists_zero_encard_inter_Iio_eq (Y := Y)
      (Y' := Y') (Λ := univ) isOpen_univ hcY.continuousOn hcY'.continuousOn
      (fun t _ x _ => hd t x) (fun t _ x _ => hs t x) (mem_univ t₀) (A := 0) hη
      (by simpa using hAη) hz.1.1 hz.2 (by rw [hT t₀ z hz.1.2.le]; exact hzk) hεL
    filter_upwards [hev] with t hx
    obtain ⟨x, hxz, hx0, hxY, hxk⟩ := hx
    have hxε : |x - z| < ε := hxz.trans_le (min_le_left _ _)
    have hxL : x < L := by
      have := hxz.trans_le (min_le_right _ _)
      rw [abs_lt] at this; linarith
    rw [hT t x hxL.le] at hxk
    have hxE : x ∈ E t := ⟨⟨hx0, hxL⟩, hxY⟩
    rw [Real.dist_eq, Set.nthLeast_eq_of hxE hxk]
    exact hxε
  · ext x
    constructor
    · intro hx
      have hfin : (E t ∩ Iio x).Finite :=
        (Set.finite_of_encard_eq_coe (hn t)).subset inter_subset_left
      have hlt : (E t ∩ Iio x).encard < n := by
        rw [← hn t]
        refine (Set.finite_of_encard_eq_coe (hn t)).subset inter_subset_left |>.encard_lt_encard
          ⟨inter_subset_left, fun h => lt_irrefl x (h hx).2⟩
      set j := (E t ∩ Iio x).encard.toNat with hj
      have hjE : (E t ∩ Iio x).encard = j := by
        rw [hj, ENat.natCast_toNat hfin.encard_lt_top.ne]
      have hjn : j < n := by
        have := hlt; rw [hjE] at this; exact_mod_cast this
      exact ⟨⟨j, hjn⟩, Set.nthLeast_eq_of hx hjE⟩
    · rintro ⟨k, rfl⟩
      exact (Set.nthLeast_spec (Set.exists_encard_inter_Iio_eq (hn t) k.2)).1

/-- No zeros enter at `0` when `y(t₀, 0) ≠ 0`. -/
theorem exists_Ioc_eventually_ne_zero_of_ne {Y : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry Y))
    {t₀ : ℝ} (h : Y t₀ 0 ≠ 0) : ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Ioc 0 η, Y t x ≠ 0 := by
  have hev : ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), Function.uncurry Y p ≠ 0 :=
    hc.continuousAt.eventually_ne h
  rw [nhds_prod_eq] at hev
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [hu] with t ht x hx
  refine huv (show (t, x) ∈ u ×ˢ v from ⟨ht, hball ?_⟩)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
  linarith [hx.2]

/-- No zeros enter at `0` when `y(t, 0) = 0` for all `t` and the zero at `0` is simple. -/
theorem exists_Ioc_eventually_ne_zero_of_eq_zero {Y Y' : ℝ → ℝ → ℝ}
    (hcY : Continuous (Function.uncurry Y)) (hcY' : Continuous (Function.uncurry Y'))
    (hd : ∀ t x, HasDerivAt (Y t) (Y' t x) x) (h0 : ∀ t, Y t 0 = 0) {t₀ : ℝ}
    (h1 : Y' t₀ 0 ≠ 0) : ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Ioc 0 η, Y t x ≠ 0 := by
  obtain ⟨δ₀, hδ₀, hloc⟩ := ODE.SturmDeformation.local (Λ := univ) (U := univ) isOpen_univ
    isOpen_univ hcY.continuousOn hcY'.continuousOn (fun t _ x _ => hd t x) (mem_univ t₀)
    (mem_univ 0) (h0 t₀) h1
  refine ⟨δ₀ / 2, by positivity, ?_⟩
  filter_upwards [hloc δ₀ hδ₀ le_rfl] with t ht x hx hx0
  obtain ⟨y, -, hy⟩ := ht
  have e1 := hy x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx0⟩
  have e2 := hy 0 ⟨⟨by linarith, by linarith⟩, h0 t⟩
  linarith [hx.1, e1.trans e2.symm]


/-- A fixed finite-rank zero varies continuously when zeros are simple and a uniform
zero-free interval excludes entry through the left endpoint. -/
theorem continuousOn_nthLeast_zero {T : Type*} [TopologicalSpace T]
    {Y Y' : T → ℝ → ℝ} {Λ : Set T} {A : ℝ} (hΛ : IsOpen Λ)
    (hcY : ContinuousOn (Function.uncurry Y) (Λ ×ˢ univ))
    (hcY' : ContinuousOn (Function.uncurry Y') (Λ ×ˢ univ))
    (hd : ∀ t ∈ Λ, ∀ x : ℝ, HasDerivAt (Y t) (Y' t x) x)
    (hs : ∀ t ∈ Λ, ∀ x : ℝ, Y t x = 0 → Y' t x ≠ 0)
    (hA : ∀ t₀ ∈ Λ, ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Ioc A (A + η), Y t x ≠ 0)
    {n : ℕ} (hrank : ∀ t ∈ Λ, ∃ x ∈ {x : ℝ | A < x ∧ Y t x = 0},
      ({y : ℝ | A < y ∧ Y t y = 0} ∩ Iio x).encard = n) :
    ContinuousOn (fun t => Set.nthLeast {x : ℝ | A < x ∧ Y t x = 0} n) Λ := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hz, hzk⟩ := Set.nthLeast_spec (hrank t₀ ht₀)
  obtain ⟨η, hη, hAη⟩ := hA t₀ ht₀
  have hev := ODE.SturmDeformation.eventually_exists_zero_encard_inter_Iio_eq
    hΛ hcY hcY' (fun t ht x _ => hd t ht x) (fun t ht x _ => hs t ht x)
    ht₀ (A := A) hη hAη hz.1 hz.2 hzk hε
  filter_upwards [hev] with t ht
  obtain ⟨x, hxε, hx0, hxzero, hxrank⟩ := ht
  have hxS : x ∈ {y : ℝ | A < y ∧ Y t y = 0} := ⟨hx0, hxzero⟩
  rw [Real.dist_eq, Set.nthLeast_eq_of hxS hxrank]
  exact hxε

/-- A fixed finite-rank zero of a `Cᵐ` family is `Cᵐ` when every zero is simple and a
uniform zero-free interval excludes entry through the left endpoint. The parameter space
may be any real Banach space. -/
theorem contDiffOn_nthLeast_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Y : E → ℝ → ℝ} {Λ : Set E} {A : ℝ} (hΛ : IsOpen Λ)
    {m : ℕ∞ω} (hm : 1 ≤ m)
    (hF : ContDiffOn ℝ m (Function.uncurry Y) (Λ ×ˢ univ))
    (hs : ∀ t ∈ Λ, ∀ x : ℝ, Y t x = 0 → deriv (Y t) x ≠ 0)
    (hA : ∀ t₀ ∈ Λ, ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Ioc A (A + η), Y t x ≠ 0)
    {n : ℕ} (hrank : ∀ t ∈ Λ, ∃ x ∈ {x : ℝ | A < x ∧ Y t x = 0},
      ({y : ℝ | A < y ∧ Y t y = 0} ∩ Iio x).encard = n) :
    ContDiffOn ℝ m (fun t => Set.nthLeast {x : ℝ | A < x ∧ Y t x = 0} n) Λ := by
  let F : E × ℝ → ℝ := Function.uncurry Y
  let Z : E → ℝ := fun t => Set.nthLeast {x : ℝ | A < x ∧ Y t x = 0} n
  let Y' : E → ℝ → ℝ := fun t x => fderiv ℝ F (t, x) (0, 1)
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hm0 : m ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hm)
  have hd (t : E) (ht : t ∈ Λ) (x : ℝ) : HasDerivAt (Y t) (Y' t x) x := by
    have hdiff : DifferentiableAt ℝ F (t, x) :=
      (hF.contDiffAt (hU.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt hm0
    simpa only [F, Y', Function.comp_def, Function.uncurry_apply_pair] using
      hdiff.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have hcY' : ContinuousOn (Function.uncurry Y') (Λ ×ˢ univ) := by
    exact (hF.continuousOn_fderiv_of_isOpen hU hm).clm_apply continuousOn_const
  have hs' (t : E) (ht : t ∈ Λ) (x : ℝ) (hx : Y t x = 0) : Y' t x ≠ 0 := by
    rw [← (hd t ht x).deriv]
    exact hs t ht x hx
  have hcZ : ContinuousOn Z Λ := continuousOn_nthLeast_zero hΛ hF.continuousOn hcY' hd hs' hA hrank
  intro t₀ ht₀
  have hZ := Set.nthLeast_spec (hrank t₀ ht₀)
  have hcdf : ContDiffAt ℝ m F (t₀, Z t₀) :=
    hF.contDiffAt (hU.mem_nhds ⟨ht₀, mem_univ _⟩)
  have hpartial : deriv (Y t₀) (Z t₀) ≠ 0 := hs t₀ ht₀ _ hZ.1.2
  have heq : fderiv ℝ F (t₀, Z t₀) ∘L .inr ℝ E ℝ =
      ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hpartial) := by
    have hscalar : deriv (Y t₀) (Z t₀) = fderiv ℝ F (t₀, Z t₀) (0, 1) :=
      (hd t₀ ht₀ (Z t₀)).deriv
    ext
    simp [hscalar]
  have hinvert : (fderiv ℝ F (t₀, Z t₀) ∘L .inr ℝ E ℝ).IsInvertible := ⟨_, heq.symm⟩
  have hg := hcdf.contDiffAt_implicitFunction hm0 hinvert
  have hnear := hcdf.eventually_apply_eq_iff_implicitFunction hm0 hinvert
  have hbase : F (t₀, Z t₀) = 0 := hZ.1.2
  rw [hbase] at hnear
  have hcurve : ContinuousAt (fun t => (t, Z t)) t₀ :=
    continuousAt_id.prodMk (hcZ.continuousAt (hΛ.mem_nhds ht₀))
  have hbranch : hcdf.implicitFunction hm0 hinvert =ᶠ[𝓝 t₀] Z := by
    filter_upwards [hcurve.tendsto hnear, hΛ.mem_nhds ht₀] with t ht hmem
    exact ht.mp (Set.nthLeast_spec (hrank t hmem)).1.2
  exact (hg.congr_of_eventuallyEq hbranch.symm).contDiffWithinAt


end Real
