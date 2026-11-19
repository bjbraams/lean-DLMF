/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stability of positive real zeros under locally uniform convergence

For even entire functions with real simple zeros and a nonzero origin, the number of
positive zeros in a fixed bounded interval is stable under locally uniform convergence,
provided that the limit is nonzero at the right endpoint. Real zeros in a centered disc
come in opposite pairs, so TauCeti's Hurwitz theorem with multiplicities gives the result.
A separate ordered-count lemma shows that zeros with a fixed increasing index converge
whenever all these finite-window counts stabilize and the limiting zero is isolated.

The multiplicity-to-cardinality support argument adapts the private `count_eq_ncard`
lemma of `TauCeti.Analysis.Complex.Conformal.LocalDegree`. Compact finiteness of analytic
zero sets and Hurwitz's counting theorem are imported from TauCeti.
-/

public noncomputable section

open Complex Metric Set Filter
open scoped Topology

namespace Complex
/-- For an even function whose zeros are real and avoid zero, the zeros in a centered disc
come in positive and negative pairs. -/
theorem ncard_ball_zero_eq_two_mul_ncard_Ioo {f : ℂ → ℂ} {r : ℝ}
    (hf : Function.Even f) (hf0 : f 0 ≠ 0)
    (hreal : ∀ z, f z = 0 → z.im = 0)
    (hfin : {x : ℝ | x ∈ Ioo 0 r ∧ f x = 0}.Finite) :
    {z ∈ ball (0 : ℂ) r | f z = 0}.ncard =
      2 * {x : ℝ | x ∈ Ioo 0 r ∧ f x = 0}.ncard := by
  let S := {x : ℝ | x ∈ Ioo 0 r ∧ f x = 0}
  have hset : {z ∈ ball (0 : ℂ) r | f z = 0} =
      Complex.ofReal '' S ∪ (fun x : ℝ => -(x : ℂ)) '' S := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      have hzim := hreal z hz0
      have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hzim]
      have hr : |z.re| < r := by
        calc
          |z.re| = ‖(z.re : ℂ)‖ := by rw [norm_real, Real.norm_eq_abs]
          _ = ‖z‖ := congrArg norm he
          _ < r := mem_ball_zero_iff.mp hz
      have hne : z.re ≠ 0 := by
        intro h
        have : z = 0 := by rw [← he, h, ofReal_zero]
        exact hf0 (this ▸ hz0)
      rcases lt_or_gt_of_ne hne with hn | hp
      · right
        refine ⟨-z.re, ⟨⟨by linarith, ?_⟩, ?_⟩, ?_⟩
        · simpa only [abs_of_neg hn] using hr
        · rw [ofReal_neg, hf, he, hz0]
        · dsimp only
          rw [ofReal_neg, neg_neg, he]
      · left
        refine ⟨z.re, ⟨⟨hp, ?_⟩, ?_⟩, he⟩
        · simpa only [abs_of_pos hp] using hr
        · rwa [he]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨by simpa only [mem_ball_zero_iff, norm_real, Real.norm_eq_abs,
          abs_of_pos hx.1.1] using hx.1.2, hx.2⟩
      · exact ⟨by simpa only [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_eq_abs,
          abs_of_pos hx.1.1] using hx.1.2, by rw [hf]; exact hx.2⟩
  have hdis : Disjoint (Complex.ofReal '' S) ((fun x : ℝ => -(x : ℂ)) '' S) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hr := congrArg Complex.re he
    simp only [neg_re, ofReal_re] at hr
    linarith [hx.1.1, hy.1.1]
  have hinj : Function.Injective (fun x : ℝ => -(x : ℂ)) :=
    fun _ _ h => Complex.ofReal_injective (neg_injective h)
  rw [hset, Set.ncard_union_eq hdis (hfin.image _) (hfin.image _),
    Set.ncard_image_of_injective _ Complex.ofReal_injective,
    Set.ncard_image_of_injective _ hinj]
  dsimp only [S]
  omega

/-- When all zeros in a disc are simple, their total analytic order equals their cardinality.
The support argument adapts the private count lemma of TauCeti's `Conformal.LocalDegree`. -/
theorem finsum_analyticOrderNatAt_ball_eq_ncard {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hsimple : ∀ z ∈ ball c r, f z = 0 → deriv f z ≠ 0) :
    (∑ᶠ z ∈ ball c r, analyticOrderNatAt f z) = {z ∈ ball c r | f z = 0}.ncard := by
  have hAb : AnalyticOnNhd ℂ f (ball c r) := hf.mono ball_subset_closedBall
  have hs (z : ℂ) (hz : z ∈ ball c r) (hz0 : f z = 0) : analyticOrderNatAt f z = 1 := by
    simp [analyticOrderNatAt,
      (hAb z hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz0 (hsimple z hz hz0)]
  have hsupp : ball c r ∩ Function.support (fun z => analyticOrderNatAt f z) =
      {z ∈ ball c r | f z = 0} := by
    ext z
    constructor
    · rintro ⟨hzb, hzs⟩
      refine ⟨hzb, ?_⟩
      by_contra h
      exact hzs (by simp [analyticOrderNatAt, (hAb z hzb).analyticOrderAt_eq_zero.2 h])
    · rintro ⟨hzb, hz0⟩
      exact ⟨hzb, by simp [Function.mem_support, hs z hzb hz0]⟩
  rw [← finsum_mem_inter_support, hsupp,
    finsum_mem_congr rfl (fun z (hz : z ∈ {z ∈ ball c r | f z = 0}) => hs z hz.1 hz.2)]
  exact finsum_one
/-- An entire function nonzero at the origin has only finitely many positive real zeros
in a bounded interval. -/
theorem finite_setOf_Ioo_and_eq_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hf0 : f 0 ≠ 0) (r : ℝ) :
    {x : ℝ | x ∈ Ioo 0 r ∧ f x = 0}.Finite := by
  have hz : {z ∈ closedBall (0 : ℂ) r | f z = 0}.Finite :=
    hf.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
      (mem_univ 0) hf0 (isCompact_closedBall _ _) (subset_univ _)
  apply Set.Finite.of_finite_image (f := Complex.ofReal) (hz.subset ?_)
    Complex.ofReal_injective.injOn
  rintro z ⟨x, hx, rfl⟩
  exact ⟨by simpa only [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs,
    abs_of_pos hx.1.1] using hx.1.2.le, hx.2⟩

/-- Positive simple zeros in a fixed finite window are stable under locally uniform
convergence of even entire functions with real zeros and a nonzero origin.
The boundary value of the limit is required to be nonzero. -/
theorem eventually_ncard_Ioo_eq_of_tendstoLocallyUniformly
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hg : AnalyticOnNhd ℂ g univ) (hg0 : g 0 ≠ 0)
    (hgeven : Function.Even g) (hgreal : ∀ z, g z = 0 → z.im = 0)
    (hgsimple : ∀ z, g z = 0 → deriv g z ≠ 0) (hgr : g r ≠ 0)
    (hF : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) univ)
    (hF0 : ∀ᶠ i in l, F i 0 ≠ 0) (hFeven : ∀ᶠ i in l, Function.Even (F i))
    (hFreal : ∀ᶠ i in l, ∀ z, F i z = 0 → z.im = 0)
    (hFsimple : ∀ᶠ i in l, ∀ z, F i z = 0 → deriv (F i) z ≠ 0)
    (hconv : TendstoLocallyUniformly F g l) :
    ∀ᶠ i in l, {x : ℝ | x ∈ Ioo 0 r ∧ F i x = 0}.ncard =
      {x : ℝ | x ∈ Ioo 0 r ∧ g x = 0}.ncard := by
  have hboundary (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : g z ≠ 0 := by
    intro hz0
    have him := hgreal z hz0
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    have hnorm : |z.re| = r := by
      calc
        |z.re| = ‖(z.re : ℂ)‖ := by rw [norm_real, Real.norm_eq_abs]
        _ = ‖z‖ := congrArg norm he
        _ = r := mem_sphere_zero_iff_norm.mp hz
    rcases abs_eq_abs.mp (hnorm.trans (abs_of_pos hr).symm) with hp | hn
    · have hzR : z = (r : ℂ) := by rw [← he, hp]
      exact hgr (hzR ▸ hz0)
    · have hzR : z = -(r : ℂ) := by rw [← he, hn, ofReal_neg]
      rw [hzR, hgeven (r : ℂ)] at hz0
      exact hgr hz0
  have hc := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hg.mono (subset_univ _)) (hF.mono fun i hi => hi.mono (subset_univ _))
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere (0 : ℂ) r)).mp hconv.tendstoLocallyUniformlyOn) hboundary
  filter_upwards [hc, hF, hF0, hFeven, hFreal, hFsimple] with i hi hFi hFi0 hFie hFir hFis
  rw [finsum_analyticOrderNatAt_ball_eq_ncard (hFi.mono (subset_univ _))
      (fun z _ hz => hFis z hz),
    finsum_analyticOrderNatAt_ball_eq_ncard (hg.mono (subset_univ _))
      (fun z _ hz => hgsimple z hz),
    ncard_ball_zero_eq_two_mul_ncard_Ioo hFie hFi0 hFir
      (finite_setOf_Ioo_and_eq_zero hFi hFi0 r),
    ncard_ball_zero_eq_two_mul_ncard_Ioo hgeven hg0 hgreal
      (finite_setOf_Ioo_and_eq_zero hg hg0 r)] at hi
  omega
end Complex

namespace Filter
/-- Stability of all finite-window zero counts and isolation of the limiting zero imply
convergence of zeros having a fixed increasing index. The zero before-index sets are finite. -/
theorem tendsto_of_eventually_ncard_Ioo_eq {ι E : Type*} [Zero E] {l : Filter ι}
    {F : ι → ℝ → E} {g : ℝ → E} {u : ι → ℝ} {z : ℝ} {k : ℕ}
    (hz : 0 < z) (hgz : g z = 0)
    (hfin : {x : ℝ | x ∈ Ioo 0 z ∧ g x = 0}.Finite)
    (hk : {x : ℝ | x ∈ Ioo 0 z ∧ g x = 0}.ncard = k)
    (hisol : ∃ δ > 0, ∀ x : ℝ, |x - z| < δ → g x = 0 → x = z)
    (hFfin : ∀ᶠ i in l, ∀ r : ℝ, {x : ℝ | x ∈ Ioo 0 r ∧ F i x = 0}.Finite)
    (hcount : ∀ r : ℝ, 0 < r → g r ≠ 0 →
      ∀ᶠ i in l, {x : ℝ | x ∈ Ioo 0 r ∧ F i x = 0}.ncard =
        {x : ℝ | x ∈ Ioo 0 r ∧ g x = 0}.ncard)
    (hu : ∀ᶠ i in l, 0 < u i ∧ F i (u i) = 0 ∧
      {x : ℝ | x ∈ Ioo 0 (u i) ∧ F i x = 0}.ncard = k) :
    Tendsto u l (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδiso⟩ := hisol
  let η := min (ε / 2) (min (z / 2) (δ / 2))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηε : η < ε := by
    have := min_le_left (ε / 2) (min (z / 2) (δ / 2))
    dsimp only [η]
    linarith
  have hηz : η < z := by
    have := (min_le_right (ε / 2) (min (z / 2) (δ / 2))).trans
      (min_le_left (z / 2) (δ / 2))
    dsimp only [η]
    linarith
  have hηδ : η < δ := by
    have := (min_le_right (ε / 2) (min (z / 2) (δ / 2))).trans
      (min_le_right (z / 2) (δ / 2))
    dsimp only [η]
    linarith
  have hlo : 0 < z - η := by linarith
  have hhi : 0 < z + η := by linarith
  have hglo : g (z - η) ≠ 0 := by
    intro hg
    have he := hδiso (z - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hηδ) hg
    linarith
  have hghi : g (z + η) ≠ 0 := by
    intro hg
    have he := hδiso (z + η) (by rw [add_sub_cancel_left, abs_of_pos hη]; exact hηδ) hg
    linarith
  have hsetlo : {x : ℝ | x ∈ Ioo 0 (z - η) ∧ g x = 0} =
      {x : ℝ | x ∈ Ioo 0 z ∧ g x = 0} := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxz⟩, hxg⟩
      exact ⟨⟨hx0, by linarith⟩, hxg⟩
    · rintro ⟨⟨hx0, hxz⟩, hxg⟩
      refine ⟨⟨hx0, ?_⟩, hxg⟩
      by_contra h
      push Not at h
      have he := hδiso x (by rw [abs_of_neg (by linarith : x - z < 0)]; linarith) hxg
      linarith
  have hsethi : {x : ℝ | x ∈ Ioo 0 (z + η) ∧ g x = 0} =
      insert z {x : ℝ | x ∈ Ioo 0 z ∧ g x = 0} := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxz⟩, hxg⟩
      by_cases hx : x < z
      · exact Or.inr ⟨⟨hx0, hx⟩, hxg⟩
      · left
        push Not at hx
        exact hδiso x (by rw [abs_of_nonneg (by linarith : 0 ≤ x - z)]; linarith) hxg
    · rintro (rfl | ⟨⟨hx0, hxz⟩, hxg⟩)
      · exact ⟨⟨hz, by linarith⟩, hgz⟩
      · exact ⟨⟨hx0, by linarith⟩, hxg⟩
  have hnz : z ∉ {x : ℝ | x ∈ Ioo 0 z ∧ g x = 0} := by simp
  filter_upwards [hcount (z - η) hlo hglo, hcount (z + η) hhi hghi, hu, hFfin]
    with i hil hih hi hifin
  rw [hsetlo, hk] at hil
  rw [hsethi, Set.ncard_insert_of_notMem hnz hfin, hk] at hih
  have hul : z - η ≤ u i := by
    by_contra h
    push Not at h
    have hsub : insert (u i) {x : ℝ | x ∈ Ioo 0 (u i) ∧ F i x = 0} ⊆
        {x : ℝ | x ∈ Ioo 0 (z - η) ∧ F i x = 0} := by
      rintro x (rfl | ⟨⟨hx0, hxu⟩, hxF⟩)
      · exact ⟨⟨hi.1, h⟩, hi.2.1⟩
      · exact ⟨⟨hx0, hxu.trans h⟩, hxF⟩
    have hn : u i ∉ {x : ℝ | x ∈ Ioo 0 (u i) ∧ F i x = 0} := by simp
    have hcard := Set.ncard_le_ncard hsub (hifin (z - η))
    rw [Set.ncard_insert_of_notMem hn (hifin (u i)), hi.2.2, hil] at hcard
    omega
  have huh : u i < z + η := by
    by_contra h
    push Not at h
    have hsub : {x : ℝ | x ∈ Ioo 0 (z + η) ∧ F i x = 0} ⊆
        {x : ℝ | x ∈ Ioo 0 (u i) ∧ F i x = 0} := by
      rintro x ⟨⟨hx0, hxz⟩, hxF⟩
      exact ⟨⟨hx0, hxz.trans_le h⟩, hxF⟩
    have hcard := Set.ncard_le_ncard hsub (hifin (u i))
    rw [hih, hi.2.2] at hcard
    omega
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end Filter
