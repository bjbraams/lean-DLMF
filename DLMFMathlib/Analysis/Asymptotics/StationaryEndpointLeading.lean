/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import DLMFMathlib.Analysis.Asymptotics.EndpointLaplaceSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Instances.EReal.Lemmas
import DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leading stationary-endpoint asymptotic with finite variation tails

Olver, *Asymptotics and Special Functions*, Chapter 3, Theorem 13.1,
pp. 100–102. Only two differentiated phase equivalents and
one differentiated amplitude equivalent are required. The right endpoint may be infinite.
-/

public noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Real Topology Interval ENNReal ContDiff

namespace Asymptotics

private def stationaryDomain (a : ℝ) (b : EReal) : Set ℝ :=
  {t | a < t ∧ (t : EReal) < b}

private theorem isOpen_stationaryDomain (a : ℝ) (b : EReal) : IsOpen (stationaryDomain a b) :=
  isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)

private theorem stationaryDomain_downward {a t T : ℝ} {b : EReal}
    (hT : T ∈ stationaryDomain a b) (ht : a < t) (htT : t ≤ T) : t ∈ stationaryDomain a b :=
  ⟨ht, (EReal.coe_le_coe_iff.mpr htT).trans_lt hT.2⟩

private theorem convex_stationaryDomain (a : ℝ) (b : EReal) : Convex ℝ (stationaryDomain a b) := by
  apply convex_iff_ordConnected.mpr
  refine ⟨fun x hx y hy t ht => ?_⟩
  exact stationaryDomain_downward hy (hx.1.trans_le ht.1) ht.2

private theorem eventually_mem_stationaryDomain {a : ℝ} {b : EReal} (hab : (a : EReal) < b) :
    ∀ᶠ t : ℝ in 𝓝[>] a, t ∈ stationaryDomain a b := by
  have ha := (isOpen_Iio.preimage continuous_coe_real_ereal).mem_nhds hab
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha] with t ht ht'
  exact ⟨ht, ht'⟩

private theorem exists_gt_mem_stationaryDomain {a t : ℝ} {b : EReal}
    (ht : t ∈ stationaryDomain a b) : ∃ T ∈ stationaryDomain a b, t < T := by
  have h := (isOpen_stationaryDomain a b).mem_nhds ht
  have nhi : stationaryDomain a b ∈ 𝓝[>] t := nhdsWithin_le_nhds h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp nhi
  obtain ⟨v, htv, hvu⟩ := exists_between (show t < u from hu)
  exact ⟨v, hsub ⟨htv, hvu⟩, htv⟩

private theorem stationaryPhase_image_Ioo {a T : ℝ} {b : EReal} {p : ℝ → ℝ}
    (hT : T ∈ stationaryDomain a b)
    (hp : ContDiffOn ℝ 1 p (stationaryDomain a b))
    (hpositive : ∀ t ∈ stationaryDomain a b, 0 < deriv p t)
    (hpa : Tendsto p (𝓝[>] a) (𝓝 (p a))) :
    ContinuousOn p (Icc a T) ∧ StrictMonoOn p (Icc a T) ∧
      (fun t => p t - p a) '' Ioo a T = Ioo 0 (p T - p a) := by
  have hpc : ContinuousOn p (Icc a T) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst u
      exact (continuousWithinAt_Ioi_iff_Ici.mp hpa).mono Icc_subset_Ici_self
    · have hDu := stationaryDomain_downward hT h hu.2
      exact ((hp.continuousOn u hDu).continuousAt
        ((isOpen_stationaryDomain a b).mem_nhds hDu)).continuousWithinAt
  have hmono : StrictMonoOn p (Icc a T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a T) hpc ?_
    intro u hu
    rw [interior_Icc] at hu
    exact hpositive _ (stationaryDomain_downward hT hu.1 hu.2.le)
  refine ⟨hpc, hmono, ?_⟩
  let g (t : ℝ) := p t - p a
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨sub_pos.mpr (hmono (left_mem_Icc.mpr hT.1.le) (Ioo_subset_Icc_self ht) ht.1),
      sub_lt_sub_right (hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT.1.le) ht.2) _⟩
  · have H := intermediate_value_Ioo hT.1.le (f := g) (hpc.sub continuousOn_const)
    simpa [g] using H

private theorem stationaryPhase_image_open {a : ℝ} {b : EReal} {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p (stationaryDomain a b))
    (hpositive : ∀ t ∈ stationaryDomain a b, 0 < deriv p t)
    (hpa : Tendsto p (𝓝[>] a) (𝓝 (p a))) :
    let g (t : ℝ) := p t - p a
    let U := g '' stationaryDomain a b
    IsOpen U ∧ U ⊆ Ioi 0 ∧
      ∀ v w : ℝ, 0 < v → v < w → w ∈ U → v ∈ U := by
  intro g U
  have hEq : U = ⋃ T : stationaryDomain a b, Ioo 0 (g T) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨T, HT, htT⟩ := exists_gt_mem_stationaryDomain ht
      refine mem_iUnion.mpr ⟨⟨T, HT⟩, ?_⟩
      rw [← (stationaryPhase_image_Ioo HT hp hpositive hpa).2.2]
      exact mem_image_of_mem g ⟨ht.1, htT⟩
    · intro hv
      rcases mem_iUnion.mp hv with ⟨T, hT⟩
      rw [← (stationaryPhase_image_Ioo T.2 hp hpositive hpa).2.2] at hT
      exact image_mono (fun t (ht : t ∈ Ioo a T) =>
        stationaryDomain_downward T.2 ht.1 ht.2.le) hT
  rw [hEq]
  exact ⟨isOpen_iUnion (fun _ => isOpen_Ioo), fun t ht => (mem_iUnion.mp ht).choose_spec.1,
    fun v w hv hVW hW => by
      obtain ⟨T, hT⟩ := mem_iUnion.mp hW
      exact mem_iUnion.mpr ⟨T, ⟨hv, hVW.trans hT.2⟩⟩⟩

private theorem stationaryPhase_right_neBot {a : ℝ} {b : EReal} (hab : (a : EReal) < b) :
    (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)).NeBot := by
  induction b using EReal.rec with
  | bot => simp at hab
  | coe r =>
    have H : Tendsto (fun t : ℝ => (t : EReal)) (𝓝[<] r) (𝓝[<] (r : EReal)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_coe_real_ereal.tendsto r).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < r)
      exact EReal.coe_lt_coe_iff.mpr ht
    exact neBot_of_le H.le_comap
  | top =>
    have H : Tendsto (fun t : ℝ => (t : EReal)) atTop (𝓝[<] (⊤ : EReal)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨EReal.tendsto_coe_atTop, ?_⟩
      exact Eventually.of_forall EReal.coe_lt_top
    exact neBot_of_le H.le_comap

private theorem eventually_gt_at_stationaryRight {w : ℝ} {b : EReal} (hw : (w : EReal) < b) :
    ∀ᶠ t : ℝ in comap (fun t : ℝ => (t : EReal)) (𝓝[<] b), w < t ∧ (t : EReal) < b := by
  exact mem_comap.mpr ⟨Ioo (w : EReal) b, Ioo_mem_nhdsLT hw, fun t ht =>
    ⟨EReal.coe_lt_coe_iff.mp ht.1, ht.2⟩⟩

private theorem stationaryPhase_image_right {a : ℝ} {b : EReal} {p : ℝ → ℝ}
    (hab : (a : EReal) < b)
    (hp : ContDiffOn ℝ 1 p (stationaryDomain a b))
    (hpositive : ∀ t ∈ stationaryDomain a b, 0 < deriv p t)
    (hpa : Tendsto p (𝓝[>] a) (𝓝 (p a))) :
    let g (t : ℝ) := p t - p a
    let U := g '' stationaryDomain a b
    (∀ pb : ℝ, Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 pb) →
      0 < pb - p a ∧ U = Ioo 0 (pb - p a)) ∧
    (Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) atTop → U = Ioi 0) := by
  intro g U
  let D := stationaryDomain a b
  have hU := stationaryPhase_image_open hp hpositive hpa
  have := stationaryPhase_right_neBot hab
  have hmono : StrictMonoOn p D := by
    refine strictMonoOn_of_deriv_pos (convex_stationaryDomain a b) hp.continuousOn ?_
    simpa [(isOpen_stationaryDomain a b).interior_eq] using hpositive
  constructor
  · intro pb hpb
    have hlt : ∀ t ∈ D, p t < pb := by
      intro t ht
      obtain ⟨T, HT, htT⟩ := exists_gt_mem_stationaryDomain ht
      apply (hmono ht HT htT).trans_le
      apply ge_of_tendsto hpb
      filter_upwards [eventually_gt_at_stationaryRight HT.2] with s hs
      exact hmono.monotoneOn HT ⟨HT.1.trans hs.1, hs.2⟩ hs.1.le
    obtain ⟨T, HT⟩ := (eventually_gt_at_stationaryRight hab).exists
    have hT : T ∈ D := HT
    have hG := hU.2.1 (mem_image_of_mem g hT)
    refine ⟨(show 0 < g T from hG).trans (sub_lt_sub_right (hlt T hT) _), ?_⟩
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hU.2.1 (mem_image_of_mem g ht), sub_lt_sub_right (hlt t ht) _⟩
    · intro hv
      have hvp : p a + v < pb := by linarith [hv.2]
      obtain ⟨t, ht, hvt⟩ :=
        ((eventually_gt_at_stationaryRight hab).and (hpb.eventually (Ioi_mem_nhds hvp))).exists
      exact hU.2.2 _ _ hv.1 (by dsimp [g]; linarith) (mem_image_of_mem g ht)
  · intro hpTop
    refine Subset.antisymm hU.2.1 ?_
    intro v hv
    obtain ⟨t, ht, hvt⟩ :=
      ((eventually_gt_at_stationaryRight hab).and (hpTop.eventually_gt_atTop (p a + v))).exists
    exact hU.2.2 _ _ hv (by dsimp [g]; linarith) (mem_image_of_mem g ht)

private theorem stationaryPhase_inverse {a : ℝ} {b : EReal} {p : ℝ → ℝ}
    (hab : (a : EReal) < b)
    (hp : ContDiffOn ℝ 1 p (stationaryDomain a b))
    (hpositive : ∀ t ∈ stationaryDomain a b, 0 < deriv p t)
    (hpa : Tendsto p (𝓝[>] a) (𝓝 (p a))) :
    let D := stationaryDomain a b
    let g (t : ℝ) := p t - p a
    let U := g '' D
    let J := Function.invFunOn g D
    IsOpen U ∧ U ⊆ Ioi 0 ∧ StrictMonoOn J U ∧ MapsTo J U D ∧
      LeftInvOn J g D ∧ RightInvOn J g U ∧
      (∀ v ∈ U, HasDerivAt J (deriv p (J v))⁻¹ v) ∧ ContDiffOn ℝ 1 J U ∧
      Tendsto J (𝓝[>] 0) (𝓝[>] a) ∧ U ∈ 𝓝[>] 0 := by
  let D := stationaryDomain a b
  let g (t : ℝ) := p t - p a
  let U := g '' D
  let J := Function.invFunOn g D
  have hD := isOpen_stationaryDomain a b
  have hU := stationaryPhase_image_open hp hpositive hpa
  have hmono : StrictMonoOn g D := by
    have hpMono : StrictMonoOn p D := by
      refine strictMonoOn_of_deriv_pos (convex_stationaryDomain a b) hp.continuousOn ?_
      simpa [hD.interior_eq] using hpositive
    exact fun x hx y hy hxy => sub_lt_sub_right (hpMono hx hy hxy) _
  have hJ : MapsTo J U D := fun _ hv => Function.invFunOn_mem hv
  have hJL : LeftInvOn J g D := hmono.injOn.leftInvOn_invFunOn
  have hJR : RightInvOn J g U := fun _ hv => Function.invFunOn_eq hv
  have hJMono : StrictMonoOn J U := by
    intro x hx y hy hxy
    by_contra! h
    have hle := hmono.monotoneOn (hJ hy) (hJ hx) h
    rw [hJR hy, hJR hx] at hle
    exact hxy.not_ge hle
  have hJDeriv : ∀ v ∈ U, HasDerivAt J (deriv p (J v))⁻¹ v := by
    intro v hv
    have ht := hJ hv
    have hpc : ContDiffAt ℝ 1 p (J v) := (hp _ ht).contDiffAt (hD.mem_nhds ht)
    have hdp := hpc.hasStrictDerivAt_deriv (by simp)
    have hdg : HasStrictDerivAt g (deriv p (J v)) (J v) := hdp.sub_const _
    have hlocal : ∀ᶠ t in 𝓝 (J v), J (g t) = t :=
      Filter.Eventually.mono (hD.mem_nhds ht) hJL
    have hd := hdg.to_local_left_inverse (hpositive _ ht).ne' hlocal
    rw [hJR hv] at hd
    exact hd.hasDerivAt
  have hJCont : ContinuousOn J U :=
    fun v hv => (hJDeriv v hv).continuousAt.continuousWithinAt
  have hJC : ContDiffOn ℝ 1 J U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU.1]
    refine ⟨fun v hv => (hJDeriv v hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply contDiffOn_zero.mpr
    exact (((hp.continuousOn_deriv_of_isOpen hD (by simp)).comp hJCont hJ).inv₀
      (fun v hv => (hpositive _ (hJ hv)).ne')).congr fun v hv => (hJDeriv v hv).deriv
  obtain ⟨T, hT⟩ := (eventually_mem_stationaryDomain hab).exists
  obtain ⟨_, hTMono, hTImage⟩ := stationaryPhase_image_Ioo hT hp hpositive hpa
  have hG : 0 < g T := hU.2.1 (mem_image_of_mem g hT)
  have hevent : ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ Ioo 0 (g T) := Ioo_mem_nhdsGT hG
  have hSU : MapsTo id (Ioo 0 (g T)) U := by
    intro v hv
    rw [← hTImage] at hv
    exact image_mono (fun _ (ht : _ ∈ Ioo a T) => stationaryDomain_downward hT ht.1 ht.2.le) hv
  have hJZero : Tendsto J (𝓝[>] 0) (𝓝[>] a) := by
    refine (EndpointLaplace.tendsto_invFunOn_sub_nhdsGT hT.1 hTMono hTImage).congr' ?_
    filter_upwards [hevent] with v hv
    have hv' : v ∈ g '' Ioo a T := hTImage.symm ▸ hv
    refine hmono.injOn ?_ (hJ (hSU hv)) ((Function.invFunOn_eq hv').trans (hJR (hSU hv)).symm)
    have ht := Function.invFunOn_mem hv'
    exact stationaryDomain_downward hT ht.1 ht.2.le
  exact ⟨hU.1, hU.2.1, hJMono, hJ, hJL, hJR, hJDeriv, hJC, hJZero, hevent.mono hSU⟩

private theorem boundedVariationOn_sub_complex {f g : ℝ → ℂ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t - g t) s := by
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,
    lt_top_iff_ne_top.mpr hg⟩)
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  refine le_trans ?_
    (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu hus)
      (eVariationOn.sum_le (f := g) (n := n) hu hus))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  apply ENNReal.ofReal_le_ofReal
  simp only [dist_eq_norm]
  calc
    ‖f (u (i + 1)) - g (u (i + 1)) - (f (u i) - g (u i))‖ =
        ‖(f (u (i + 1)) - f (u i)) - (g (u (i + 1)) - g (u i))‖ := by
      congr 1
      ring
    _ ≤ _ := norm_sub_le _ _

private theorem boundedVariationOn_const_mul_endpointPower {α K : ℝ} (C : ℂ)
    (hα : α < 1) (hK : 0 < K) :
    BoundedVariationOn (fun v : ℝ => C * (v ^ (α - 1) : ℝ)) (Ici K) := by
  have hmono : MonotoneOn (fun v : ℝ => -(v ^ (α - 1))) (Ici K) := by
    intro x hx y _ hxy
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos (hK.trans_le hx) hxy (sub_nonpos.mpr hα.le))
  have hvar : BoundedVariationOn (fun v : ℝ => -(v ^ (α - 1))) (Ici K) := by
    apply hmono.boundedVariationOn (C := K ^ (α - 1))
    intro v hv
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (hK.trans_le hv).le _)]
    exact Real.rpow_le_rpow_of_nonpos hK hv (sub_nonpos.mpr hα.le)
  have hc : LipschitzWith ‖C‖₊ (fun r : ℝ => -C * (r : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_real,
      coe_nnNorm]
    exact le_rfl
  have h := hc.comp_boundedVariationOn hvar
  unfold Function.comp at h
  simpa only [Complex.ofReal_neg, neg_mul_neg] using h

private theorem boundedVariationOn_indicator_Ioo_right {f : ℝ → ℂ} {K B : ℝ}
    (hK : 0 < K) (hKB : K < B)
    (hf : BoundedVariationOn f (Ico K B)) :
    BoundedVariationOn ((Ioo 0 B).indicator f) (Ici K) := by
  let F := (Ioo 0 B).indicator f
  have hvar : BoundedVariationOn F (Ico K B) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr (f := F) (g := f) (s := Ico K B)
      (fun v hv => indicator_of_mem (show v ∈ Ioo 0 B from ⟨hK.trans_le hv.1, hv.2⟩) _)]
    exact hf
  have hN : 𝓝[Ici K ∩ Iio B] B = 𝓝[<] B := by
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ici_mem_nhds hKB))
  have hco : Ici K ∩ Iio B = Ico K B := rfl
  have hcc : Ici K ∩ Iic B = Icc K B := rfl
  obtain ⟨l, hl⟩ := hvar.exists_tendsto_left B
  have hl' : Tendsto F (𝓝[Ici K ∩ Iio B] B) (𝓝 l) := by
    rw [hco]
    simpa only [inter_eq_left.mpr Ico_subset_Iio_self] using hl
  have hvarC : BoundedVariationOn F (Icc K B) := by
    unfold BoundedVariationOn
    rw [← hcc, eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist (hN ▸ inferInstance)
      (mem_Ici.mpr hKB.le) hl', hco]
    exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hvar, edist_lt_top _ _⟩).ne
  have hzero : eVariationOn F (Ici B) = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [show F v = 0 from indicator_of_notMem (fun hv' : v ∈ Ioo 0 B => hv'.2.not_ge hv) _,
      show F w = 0 from indicator_of_notMem (fun hw' : w ∈ Ioo 0 B => hw'.2.not_ge hw) _]
  -- Unfold `BoundedVariationOn` and fold the indicator into `F` for the rewrites below.
  change eVariationOn F (Ici K) ≠ ⊤
  rw [← Icc_union_Ici_eq_Ici hKB.le, eVariationOn.union F (isGreatest_Icc hKB.le)
    isLeast_Ici, hzero, add_zero]
  exact hvarC

/-- For `a < t`, a real number is `(t - a) ^ r` times its ratio to `(t - a) ^ r`. -/
private theorem eq_rpow_mul_div_rpow {a t : ℝ} (ht : a < t) (r x : ℝ) :
    x = (t - a) ^ r * (x / (t - a) ^ r) :=
  (mul_div_cancel₀ x (Real.rpow_pos_of_pos (sub_pos.mpr ht) r).ne').symm

/-- For `a < t`, a complex number is `(t - a) ^ r` times its ratio to `(t - a) ^ r`. -/
private theorem eq_ofReal_rpow_mul_div_rpow {a t : ℝ} (ht : a < t) (r : ℝ) (z : ℂ) :
    z = (((t - a) ^ r : ℝ) : ℂ) * (z / (((t - a) ^ r : ℝ) : ℂ)) :=
  (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (sub_pos.mpr ht) r).ne')).symm

/-- If `x / (t - a) ^ μ` is positive for `a < t`, then
`x ^ r = (t - a) ^ (μ r) (x / (t - a) ^ μ) ^ r`. -/
private theorem rpow_eq_rpow_mul_ratio_rpow {a t μ x : ℝ} (ht : a < t)
    (hx : 0 < x / (t - a) ^ μ) (r : ℝ) :
    x ^ r = (t - a) ^ (μ * r) * (x / (t - a) ^ μ) ^ r := by
  have hu := sub_pos.mpr ht
  conv_lhs => rw [eq_rpow_mul_div_rpow ht μ x]
  rw [Real.mul_rpow (Real.rpow_nonneg hu.le _) hx.le, ← Real.rpow_mul hu.le]

/-- First amplitude ratio of the stationary-endpoint substitution: under the phase
equivalents `p t - p a ∼ P (t - a) ^ μ`, `p' t ∼ μ P (t - a) ^ (μ - 1)` and the amplitude
equivalent `q t ∼ Q (t - a) ^ (λ - 1)`, the ratio `(q / p') / (p - p a) ^ (λ / μ - 1)` tends to
`Q / (μ P ^ (λ / μ))` as `t → a⁺`. -/
private theorem tendsto_stationaryAmplitude_first_ratio {a μ lam P : ℝ} {Q : ℂ}
    {p : ℝ → ℝ} {q : ℝ → ℂ} (hμ : 0 < μ) (hP : 0 < P)
    (hp₀ : Tendsto (fun t => (p t - p a) / (t - a) ^ μ) (𝓝[>] a) (𝓝 P))
    (hp₁ : Tendsto (fun t => deriv p t / (t - a) ^ (μ - 1))
      (𝓝[>] a) (𝓝 (μ * P)))
    (hq₀ : Tendsto (fun t => q t / ((t - a) ^ (lam - 1) : ℝ)) (𝓝[>] a) (𝓝 Q)) :
    Tendsto (fun t => (q t / ((deriv p t : ℝ) : ℂ)) /
      (((p t - p a) ^ (lam / μ - 1) : ℝ) : ℂ)) (𝓝[>] a)
      (𝓝 (Q / ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  let α := lam / μ
  let A (t : ℝ) := (p t - p a) / (t - a) ^ μ
  let B (t : ℝ) := deriv p t / (t - a) ^ (μ - 1)
  let E (t : ℝ) := q t / ((t - a) ^ (lam - 1) : ℝ)
  have hmul₁ : μ * P * P ^ (α - 1) = μ * P ^ α := by
    rw [mul_assoc, mul_comm P, Real.rpow_sub_one hP.ne', div_mul_cancel₀ _ hP.ne']
  have H₁ : Tendsto (fun t => E t / (((B t * A t ^ (α - 1) : ℝ) : ℂ))) (𝓝[>] a)
      (𝓝 (Q / ((μ * P ^ α : ℝ) : ℂ))) := by
    have ht := hp₁.mul ((Real.continuousAt_rpow_const P (α - 1) (Or.inl hP.ne')).tendsto.comp hp₀)
    have htC := continuous_ofReal.continuousAt.tendsto.comp ht
    rw [hmul₁] at htC
    exact hq₀.div htC (Complex.ofReal_ne_zero.mpr (mul_pos hμ (Real.rpow_pos_of_pos hP α)).ne')
  refine H₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp₀.eventually (eventually_gt_nhds hP)]
    with t (ht : a < t) hAt
  have hu := sub_pos.mpr ht
  have hg : (t - a) ^ (μ - 1) * (t - a) ^ (μ * (α - 1)) = (t - a) ^ (lam - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    unfold α
    field_simp [hμ.ne']
    ring
  have hden : (deriv p t) * (p t - p a) ^ (α - 1) =
      (t - a) ^ (lam - 1) * (B t * A t ^ (α - 1)) := by
    rw [eq_rpow_mul_div_rpow ht (μ - 1) (deriv p t), rpow_eq_rpow_mul_ratio_rpow ht hAt, ← hg]
    ring
  symm
  calc
    _ = q t / ((((t - a) ^ (lam - 1) : ℝ) : ℂ) *
        ((B t * A t ^ (α - 1) : ℝ) : ℂ)) := by
      rw [div_div, ← Complex.ofReal_mul, hden, Complex.ofReal_mul]
    _ = _ := by
      rw [eq_ofReal_rpow_mul_div_rpow ht (lam - 1) (q t), mul_div_mul_left _ _
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne')]

/-- Second amplitude ratio of the stationary-endpoint substitution: under the phase
equivalents for `p - p a`, `p'`, `p''` and the amplitude equivalents for `q`, `q'` at `a`,
the derivative `(q' p' - q p'') / p'^3` of `q / p'` with respect to `p`, divided by
`(p - p a) ^ (λ / μ - 2)`, tends to `(λ / μ - 1) Q / (μ P ^ (λ / μ))` as `t → a⁺`. -/
private theorem tendsto_stationaryAmplitude_second_ratio {a μ lam P : ℝ} {Q : ℂ}
    {p : ℝ → ℝ} {q : ℝ → ℂ} (hμ : 0 < μ) (hP : 0 < P)
    (hp₀ : Tendsto (fun t => (p t - p a) / (t - a) ^ μ) (𝓝[>] a) (𝓝 P))
    (hp₁ : Tendsto (fun t => deriv p t / (t - a) ^ (μ - 1))
      (𝓝[>] a) (𝓝 (μ * P)))
    (hp₂ : Tendsto (fun t => iteratedDeriv 2 p t / (t - a) ^ (μ - 2))
      (𝓝[>] a) (𝓝 (μ * (μ - 1) * P)))
    (hq₀ : Tendsto (fun t => q t / ((t - a) ^ (lam - 1) : ℝ)) (𝓝[>] a) (𝓝 Q))
    (hq₁ : Tendsto (fun t => deriv q t / ((t - a) ^ (lam - 2) : ℝ))
      (𝓝[>] a) (𝓝 ((lam - 1 : ℝ) * Q))) :
    Tendsto (fun t => (((deriv q t) * ((deriv p t : ℝ) : ℂ) -
        q t * ((iteratedDeriv 2 p t : ℝ) : ℂ)) / (((deriv p t : ℝ) : ℂ) ^ 3)) /
      (((p t - p a) ^ (lam / μ - 2) : ℝ) : ℂ)) (𝓝[>] a)
      (𝓝 (((lam / μ - 1 : ℝ) : ℂ) * (Q / ((μ * P ^ (lam / μ) : ℝ) : ℂ)))) := by
  let α := lam / μ
  let A (t : ℝ) := (p t - p a) / (t - a) ^ μ
  let B (t : ℝ) := deriv p t / (t - a) ^ (μ - 1)
  let D (t : ℝ) := iteratedDeriv 2 p t / (t - a) ^ (μ - 2)
  let E (t : ℝ) := q t / ((t - a) ^ (lam - 1) : ℝ)
  let H (t : ℝ) := deriv q t / ((t - a) ^ (lam - 2) : ℝ)
  have hnum : Tendsto (fun t => H t * (B t : ℂ) - E t * (D t : ℂ)) (𝓝[>] a)
      (𝓝 (((lam - 1 : ℝ) : ℂ) * Q * (μ * P : ℝ) - Q * (μ * (μ - 1) * P : ℝ))) :=
    (hq₁.mul (continuous_ofReal.continuousAt.tendsto.comp hp₁)).sub
      (hq₀.mul (continuous_ofReal.continuousAt.tendsto.comp hp₂))
  have hden := (hp₁.pow 3).mul
    ((Real.continuousAt_rpow_const P (α - 2) (Or.inl hP.ne')).tendsto.comp hp₀)
  have hnonzero : ((((μ * P) ^ 3 * P ^ (α - 2) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos (mul_pos hμ hP) 3)
      (Real.rpow_pos_of_pos hP _)).ne'
  have hlim := hnum.div (continuous_ofReal.continuousAt.tendsto.comp hden) hnonzero
  have he :
      (((lam - 1 : ℝ) : ℂ) * Q * (μ * P : ℝ) - Q * (μ * (μ - 1) * P : ℝ)) /
        (((μ * P) ^ 3 * P ^ (α - 2) : ℝ) : ℂ) =
        ((α - 1 : ℝ) : ℂ) * (Q / ((μ * P ^ α : ℝ) : ℂ)) := by
    have hmul₂ : (μ * P) ^ 3 * P ^ (α - 2) = μ ^ 3 * (P ^ α * P) := by
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast P 3, ← Real.rpow_add hP,
        ← Real.rpow_add_one hP.ne']
      congr 2
      ring
    rw [hmul₂]
    unfold α
    push_cast
    have hμC := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hPC := Complex.ofReal_ne_zero.mpr hP.ne'
    have hPowC := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hP (lam / μ)).ne'
    field_simp [hμC, hPC, hPowC]
    ring
  rw [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp₀.eventually (eventually_gt_nhds hP)]
    with t (ht : a < t) hAt
  have hu := sub_pos.mpr ht
  have hm (r s : ℝ) (hrs : r + s = lam + μ - 3) :
      (t - a) ^ r * (t - a) ^ s = (t - a) ^ (lam + μ - 3) := by
    rw [← Real.rpow_add hu, hrs]
  have hm₃ : ((t - a) ^ (μ - 1)) ^ 3 * (t - a) ^ (μ * (α - 2)) =
      (t - a) ^ (lam + μ - 3) := by
    rw [← Real.rpow_mul_natCast hu.le, hm]
    dsimp [α]
    field_simp [hμ.ne']
    ring
  have hNum :
      deriv q t * ((deriv p t : ℝ) : ℂ) - q t * ((iteratedDeriv 2 p t : ℝ) : ℂ) =
      (((t - a) ^ (lam + μ - 3) : ℝ) : ℂ) * (H t * (B t : ℂ) - E t * (D t : ℂ)) := by
    have hH : deriv q t = (((t - a) ^ (lam - 2) : ℝ) : ℂ) * H t :=
      eq_ofReal_rpow_mul_div_rpow ht _ _
    have hB : deriv p t = (t - a) ^ (μ - 1) * B t := eq_rpow_mul_div_rpow ht _ _
    have hE : q t = (((t - a) ^ (lam - 1) : ℝ) : ℂ) * E t := eq_ofReal_rpow_mul_div_rpow ht _ _
    have hD : iteratedDeriv 2 p t = (t - a) ^ (μ - 2) * D t := eq_rpow_mul_div_rpow ht _ _
    rw [hH, hB, hE, hD, ← hm (lam - 2) (μ - 1) (by ring)]
    have hpowC : (((t - a) ^ (lam - 1) : ℝ) : ℂ) * (((t - a) ^ (μ - 2) : ℝ) : ℂ) =
        (((t - a) ^ (lam - 2) : ℝ) : ℂ) * (((t - a) ^ (μ - 1) : ℝ) : ℂ) := by
      exact_mod_cast (hm _ _ (by ring)).trans (hm (lam - 2) (μ - 1) (by ring)).symm
    push_cast
    linear_combination -(E t * (D t : ℂ)) * hpowC
  have hDen : (deriv p t) ^ 3 * (p t - p a) ^ (α - 2) =
      (t - a) ^ (lam + μ - 3) * ((B t) ^ 3 * (A t) ^ (α - 2)) := by
    rw [eq_rpow_mul_div_rpow ht (μ - 1) (deriv p t), rpow_eq_rpow_mul_ratio_rpow ht hAt,
      mul_pow, ← hm₃]
    ring
  rw [div_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hNum, hDen, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne')]
  rfl

/-- Both amplitude ratios of the stationary-endpoint substitution `v = p(t) - p(a)`: the
transformed amplitude `q / p'` and its `v`-derivative behave like `C v ^ (α - 1)` and
`(α - 1) C v ^ (α - 2)`, with `α = λ / μ` and `C = Q / (μ P ^ α)`. -/
private theorem tendsto_stationaryAmplitude_ratios {a μ lam P : ℝ} {Q : ℂ}
    {p : ℝ → ℝ} {q : ℝ → ℂ} (hμ : 0 < μ) (hP : 0 < P)
    (hp₀ : Tendsto (fun t => (p t - p a) / (t - a) ^ μ) (𝓝[>] a) (𝓝 P))
    (hp₁ : Tendsto (fun t => deriv p t / (t - a) ^ (μ - 1))
      (𝓝[>] a) (𝓝 (μ * P)))
    (hp₂ : Tendsto (fun t => iteratedDeriv 2 p t / (t - a) ^ (μ - 2))
      (𝓝[>] a) (𝓝 (μ * (μ - 1) * P)))
    (hq₀ : Tendsto (fun t => q t / ((t - a) ^ (lam - 1) : ℝ)) (𝓝[>] a) (𝓝 Q))
    (hq₁ : Tendsto (fun t => deriv q t / ((t - a) ^ (lam - 2) : ℝ))
      (𝓝[>] a) (𝓝 ((lam - 1 : ℝ) * Q))) :
    let α := lam / μ
    let C := Q / ((μ * P ^ α : ℝ) : ℂ)
    Tendsto (fun t => (q t / ((deriv p t : ℝ) : ℂ)) /
      (((p t - p a) ^ (α - 1) : ℝ) : ℂ)) (𝓝[>] a) (𝓝 C) ∧
    Tendsto (fun t => (((deriv q t) * ((deriv p t : ℝ) : ℂ) -
        q t * ((iteratedDeriv 2 p t : ℝ) : ℂ)) / (((deriv p t : ℝ) : ℂ) ^ 3)) /
      (((p t - p a) ^ (α - 2) : ℝ) : ℂ)) (𝓝[>] a) (𝓝 (((α - 1 : ℝ) : ℂ) * C)) :=
  ⟨tendsto_stationaryAmplitude_first_ratio hμ hP hp₀ hp₁ hq₀,
    tendsto_stationaryAmplitude_second_ratio hμ hP hp₀ hp₁ hp₂ hq₀ hq₁⟩

private theorem stationaryPhase_amplitude_local {D U : Set ℝ} {p : ℝ → ℝ} {q : ℝ → ℂ}
    {J : ℝ → ℝ} {v : ℝ} (hD : IsOpen D) (hU : IsOpen U) (hv : v ∈ U) (ht : J v ∈ D)
    (hpp : ContDiffOn ℝ 2 p D) (hqp : ContDiffOn ℝ 1 q D)
    (hJ : ContDiffAt ℝ 1 J v) (hdJ : HasDerivAt J (deriv p (J v))⁻¹ v)
    (hnz : deriv p (J v) ≠ 0) :
    let f := U.indicator (fun v => q (J v) / (deriv p (J v) : ℝ))
    ContDiffAt ℝ 1 f v ∧ HasDerivAt f
      ((deriv q (J v) * (deriv p (J v) : ℝ) - q (J v) * (iteratedDeriv 2 p (J v) : ℝ)) /
        ((deriv p (J v) : ℝ) : ℂ) ^ 3) v := by
  let G (t : ℝ) := q t / (deriv p t : ℝ)
  let f := U.indicator (G ∘ J)
  have heq : G ∘ J =ᶠ[𝓝 v] f :=
    Filter.Eventually.mono (hU.mem_nhds hv) fun s hs => (indicator_of_mem hs _).symm
  have hd : ContDiffAt ℝ 1 (deriv p) (J v) :=
    ((hpp.deriv_of_isOpen hD (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) _ ht).contDiffAt
      (hD.mem_nhds ht)
  have hqc := (hqp _ ht).contDiffAt (hD.mem_nhds ht)
  have hG : ContDiffAt ℝ 1 G (J v) := by
    have H := (hd.inv hnz).smul hqc
    -- Beta-reduce the scalar product so that `congr_of_eventuallyEq` sees the function.
    change ContDiffAt ℝ 1 (fun t => (deriv p t)⁻¹ • q t) (J v) at H
    exact H.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [G, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv, mul_comm])
  refine ⟨(hG.comp v hJ).congr_of_eventuallyEq heq.symm, ?_⟩
  have hd₁ := (hqc.differentiableAt (by simp)).hasDerivAt
  have hd₂ := ((hd.differentiableAt (by simp)).hasDerivAt).ofReal_comp
  have hGd := hd₁.div hd₂ (Complex.ofReal_ne_zero.mpr hnz)
  have hcomp := (hGd.scomp v hdJ).congr_of_eventuallyEq heq.symm
  simp only [Algebra.smul_def] at hcomp
  have h2 : iteratedDeriv 2 p = deriv (deriv p) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  convert hcomp using 1
  norm_cast
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hnz]
  exact mul_comm _ _

private theorem eventually_notMem_finset_nhdsGT {a : ℝ} (S : Finset ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] a, t ∉ S := by
  have H : ∀ᶠ t : ℝ in 𝓝[>] a, ∀ s ∈ S, t ≠ s :=
    (S.eventually_all).mpr fun s _ => by
      by_cases h : a = s
      · subst s
        filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
        exact ht.ne'
      · exact eventually_ne_nhdsWithin h
  filter_upwards [H] with t ht htS
  exact ht _ htS rfl

private theorem stationaryPhase_remainder_isLittleO {α : ℝ} {C : ℂ} {f : ℝ → ℂ}
    (hzero : Tendsto (fun v : ℝ => f v / (v ^ (α - 1) : ℝ)) (𝓝[>] 0) (𝓝 C))
    (hderiv : Tendsto (fun v : ℝ => deriv f v / (v ^ (α - 2) : ℝ)) (𝓝[>] 0)
      (𝓝 (((α - 1 : ℝ) : ℂ) * C)))
    (hd : ∀ᶠ v : ℝ in 𝓝[>] 0, DifferentiableAt ℝ f v) :
    let r (v : ℝ) := f v - C * (v ^ (α - 1) : ℝ)
    (r =o[𝓝[>] 0] fun v : ℝ => v ^ (α - 1)) ∧
      (deriv r =o[𝓝[>] 0] fun v : ℝ => v ^ (α - 2)) := by
  let r (v : ℝ) := f v - C * (v ^ (α - 1) : ℝ)
  have hne (u : ℝ) : ∀ᶠ v : ℝ in 𝓝[>] 0, ((v ^ u : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hv _).ne'
  constructor
  · apply Complex.isLittleO_ofReal_right.mp
    refine isLittleO_of_tendsto' ((hne _).mono fun v hv h => (hv h).elim) ?_
    have H := hzero.sub (tendsto_const_nhds (x := C))
    rw [sub_self] at H
    refine H.congr' ?_
    filter_upwards [hne (α - 1)] with v hv
    rw [sub_div, mul_div_cancel_right₀ _ hv]
  · apply Complex.isLittleO_ofReal_right.mp
    refine isLittleO_of_tendsto' ((hne _).mono fun v hv h => (hv h).elim) ?_
    let c : ℂ := ((α - 1 : ℝ) : ℂ) * C
    have H := hderiv.sub (tendsto_const_nhds (x := c))
    rw [sub_self] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne (α - 2), hd] with v (hv : 0 < v) hv' hdv
    have hc := (Real.hasDerivAt_rpow_const (x := v) (p := α - 1) (Or.inl hv.ne')).ofReal_comp
    have he := (hdv.hasDerivAt.sub (hc.const_mul C)).deriv
    rw [show deriv r v = _ from he, sub_div]
    have hp : α - 1 - 1 = α - 2 := by ring
    rw [hp, Complex.ofReal_mul, ← mul_assoc, mul_div_cancel_right₀ _ hv']
    dsimp [c]
    ring

/-- Adding the leading singular power to a differentiated Fourier remainder gives the
leading oscillatory Gamma term. -/
private theorem exists_fourier_leading_of_singular_remainder {φ : ℝ → ℂ} {α : ℝ} (C : ℂ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (singular : Finset ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Ioi 0 \ (singular : Set ℝ)))
    (hzero : φ =o[𝓝[>] 0] fun t : ℝ => t ^ (α - 1))
    (hderiv : deriv φ =o[𝓝[>] 0] fun t : ℝ => t ^ (α - 2))
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K))
    (hinfty : Tendsto φ atTop (𝓝 0)) :
    (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => φ t + C * (t ^ (α - 1) : ℝ)) volume 0 T) ∧
    ∃ F : ℝ → ℂ, (∀ x : ℝ, 0 < x →
      Tendsto (fun T => ∫ t in (0 : ℝ)..T, exp (I * x * t) * (φ t + C * (t ^ (α - 1) : ℝ)))
        atTop (𝓝 (F x))) ∧
    Tendsto (fun x : ℝ => (x ^ α : ℝ) * F x) atTop
      (𝓝 (C * exp (I * π * α / 2) * Real.Gamma α)) := by
  obtain ⟨R, hR, hRo⟩ :=
    exists_fourier_remainder_isLittleO hα₀ hα₁ singular hφ hzero hderiv hvar hinfty
  let G (x : ℝ) := exp (I * π * α / 2) * Real.Gamma α * ((x ^ (-α) : ℝ) : ℂ)
  let F (x : ℝ) := R x + C * G x
  have hd := SingularFourier.hasDerivAt_of_contDiffOn hφ
  obtain ⟨M, _, ε, hε, _, hgood⟩ :=
    SingularFourier.exists_Ioc_bound_of_isBigO (S := singular) hzero.isBigO hderiv.isBigO
  have hφInt : ∀ T : ℝ, 0 < T → IntervalIntegrable φ volume 0 T := by
    intro T hT
    have H := SingularFourier.intervalIntegrable_of_Ioc_bound hα₀ hε (le_max_right T ε) hd hvar
      (fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.1⟩)
    apply H.mono_set'
    rw [uIoc_of_le hT.le, uIoc_of_le (hT.le.trans (le_max_left _ _))]
    exact Ioc_subset_Ioc_right (le_max_left T ε)
  have hpowInt (T : ℝ) : IntervalIntegrable (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ)) volume 0 T := by
    have hp : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ⟨hp.1.ofReal, hp.2.ofReal⟩
  refine ⟨fun T hT => (hφInt T hT).add ((hpowInt T).const_mul C), F, ?_, ?_⟩
  · intro x hx
    have hr := (hR x hx).tendsto_at (show x ∈ Ici x from mem_Ici.mpr le_rfl)
    have hg := tendsto_integral_rpow_mul_exp_I hα₀ hα₁ hx
    refine (hr.add (hg.const_mul C)).congr' ?_
    filter_upwards [eventually_ge_atTop ε] with T hT
    have hφT := hφInt T (hε.trans_le hT)
    have hce : Continuous (fun t : ℝ => exp (I * x * t)) := by fun_prop
    have hφe : IntervalIntegrable (fun t : ℝ => exp (I * x * t) * φ t) volume 0 T :=
      hφT.continuousOn_mul hce.continuousOn
    have hpe : IntervalIntegrable (fun t : ℝ => exp (I * x * t) * (t ^ (α - 1) : ℝ)) volume 0 T :=
      (hpowInt T).continuousOn_mul hce.continuousOn
    have hsplit (t : ℝ) : exp (I * x * t) * (φ t + C * (t ^ (α - 1) : ℝ)) =
        exp (I * x * t) * φ t + C * (exp (I * x * t) * (t ^ (α - 1) : ℝ)) := by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hφe (hpe.const_mul C), intervalIntegral.integral_const_mul]
  · have hRoC : R =o[atTop] (fun x : ℝ => ((x ^ (-α) : ℝ) : ℂ)) :=
      Complex.isLittleO_ofReal_right.mpr hRo
    have hSmall : (fun x : ℝ => ((x ^ α : ℝ) : ℂ) * R x) =o[atTop] (fun _ => (1 : ℂ)) := by
      refine ((isBigO_refl (fun x : ℝ => ((x ^ α : ℝ) : ℂ)) atTop).mul_isLittleO hRoC).congr'
        EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Complex.ofReal_mul, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    have hSmallLim := (isLittleO_one_iff ℂ).mp hSmall
    have hConst : Tendsto (fun _ : ℝ => C * exp (I * π * α / 2) * Real.Gamma α) atTop
        (𝓝 (C * exp (I * π * α / 2) * Real.Gamma α)) := tendsto_const_nhds
    have hL := hSmallLim.add hConst
    simp only [zero_add] at hL
    refine hL.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [F, G, mul_add]
    have he : (((x ^ α : ℝ) : ℂ) * ((x ^ (-α) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    linear_combination -(C * exp (I * π * α / 2) * Real.Gamma α) * he

private theorem integral_stationaryPhase_change {a T x : ℝ} {D : Set ℝ}
    {p : ℝ → ℝ} {q : ℝ → ℂ} (haT : a < T) (hp : ContDiffOn ℝ 1 p D) (hD : IsOpen D)
    (hsub : Ioo a T ⊆ D) (hpos : ∀ t ∈ D, 0 < deriv p t)
    (hmono : StrictMonoOn p (Icc a T)) :
    let g (t : ℝ) := p t - p a
    let U := g '' D
    let J := Function.invFunOn g D
    let f := U.indicator (fun v => q (J v) / (deriv p (J v) : ℝ))
    (g '' Ioo a T = Ioo 0 (g T)) → LeftInvOn J g D →
    (∫ t in a..T, exp (I * x * p t) * q t) =
      exp (I * x * p a) * (∫ v in (0 : ℝ)..g T, exp (I * x * v) * f v) := by
  intro g U J f himg hJL
  have hGT : 0 < g T := sub_pos.mpr
    (hmono (left_mem_Icc.mpr haT.le) (right_mem_Icc.mpr haT.le) haT)
  have hd : ∀ t ∈ Ioo a T, HasDerivWithinAt g (deriv p t) (Ioo a T) t := by
    intro t ht
    have hpt : DifferentiableAt ℝ p t :=
      ((hp _ (hsub ht)).contDiffAt (hD.mem_nhds (hsub ht))).differentiableAt (by simp)
    exact (hpt.hasDerivAt.sub_const _).hasDerivWithinAt
  have hmono' : StrictMonoOn g (Ioo a T) :=
    fun s hs t ht hst => sub_lt_sub_right (hmono (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self ht) hst) _
  have hinj : InjOn g (Ioo a T) := hmono'.injOn
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun v => exp (I * x * v) * f v)
  rw [himg] at h
  rw [intervalIntegral.integral_of_le haT.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hGT.le, integral_Ioc_eq_integral_Ioo, h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have htD := hsub ht
  have htU : g t ∈ U := mem_image_of_mem g htD
  have hfg : f (g t) = q t / (deriv p t : ℝ) := by
    dsimp only [f]
    rw [indicator_of_mem htU, hJL htD]
  have he : exp (I * x * p a) * exp (I * x * (g t)) = exp (I * x * p t) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [g, Complex.ofReal_sub]
    ring
  dsimp only
  rw [hfg, abs_of_pos (hpos _ htD), Complex.real_smul, ← he]
  have hn : ((deriv p t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos _ htD).ne'
  field_simp [hn]

set_option maxHeartbeats 600000 in
private theorem tendsto_intervalIntegral_of_const_after {f : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hzero : ∀ t ≥ B, f t = 0) (hint : IntervalIntegrable f volume 0 B)
    {G : ℂ} (hG : Tendsto (fun T => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 G))
    {l : Filter ℝ} {w : ℝ → ℝ} (hw : Tendsto w l (𝓝 B))
    (hwI : ∀ᶠ t in l, w t ∈ Icc 0 B) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..w T, f t) l (𝓝 G) := by
  have he : (fun T => ∫ t in (0 : ℝ)..T, f t) =ᶠ[atTop]
      (fun _ => ∫ t in (0 : ℝ)..B, f t) := by
    filter_upwards [eventually_ge_atTop B] with T hT
    have hEq : EqOn f (fun _ => (0 : ℂ)) (uIoc B T) := by
      rw [uIoc_of_le hT]
      exact fun _ ht => hzero _ ht.1.le
    have hInt : IntervalIntegrable f volume B T :=
      (intervalIntegrable_congr hEq).mpr (intervalIntegrable_const (c := (0 : ℂ)))
    have hI₀ : (∫ t in B..T, f t) = 0 := by
      calc
        (∫ t in B..T, f t) = ∫ _ in B..T, (0 : ℂ) :=
          intervalIntegral.integral_congr_ae (E := ℂ) (μ := volume)
            (Eventually.of_forall fun _ ht => hEq ht)
        _ = 0 := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hint hInt, hI₀, add_zero]
  have hg := tendsto_nhds_unique (hG.congr' he) tendsto_const_nhds
  rw [hg]
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 B)
    B (right_mem_uIcc : B ∈ uIcc 0 B)
  have hwithin : Tendsto w l (𝓝[uIcc 0 B] B) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hw, ?_⟩
    rwa [uIcc_of_le hB.le]
  exact hcont.tendsto.comp hwithin

/-- If `(p t - p a) / (t - a) ^ μ` has a limit as `t → a⁺` and `μ > 0`, then `p` is
right-continuous at `a`. -/
private theorem tendsto_nhdsGT_of_tendsto_div_rpow {a μ P : ℝ} {p : ℝ → ℝ} (hμ : 0 < μ)
    (hp₀ : Tendsto (fun t => (p t - p a) / (t - a) ^ μ) (𝓝[>] a) (𝓝 P)) :
    Tendsto p (𝓝[>] a) (𝓝 (p a)) := by
  have Hz : Tendsto (fun t : ℝ => t - a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 a)).sub_const a
  have H := (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto.comp Hz
  rw [Real.zero_rpow hμ.ne'] at H
  have HP := (hp₀.mul (H.mono_left nhdsWithin_le_nhds)).add_const (p a)
  simp only [mul_zero, zero_add] at HP
  refine HP.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
  dsimp
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.mpr ht) μ).ne', sub_add_cancel]

/-- Let `U` be `(0, B)` or `(0, ∞)`. If `U.indicator h` is `C¹` at every point of `U` outside a
finite set, then it is `C¹` at every positive point outside a (possibly larger) finite set. -/
private theorem exists_finset_contDiffAt_indicator {U : Set ℝ} {h : ℝ → ℂ}
    (hU : (∃ B, U = Ioo 0 B) ∨ U = Ioi 0) (singular : Finset ℝ)
    (hh : ∀ v ∈ U, v ∉ singular → ContDiffAt ℝ 1 (U.indicator h) v) :
    ∃ S : Finset ℝ, ∀ v ∈ (Ioi 0 \ (S : Set ℝ)), ContDiffAt ℝ 1 (U.indicator h) v := by
  rcases hU with ⟨B, hUb⟩ | hUb
  · refine ⟨insert B singular, fun v hv => ?_⟩
    have hvS' : v ∉ insert B singular := hv.2
    simp only [Finset.mem_insert, not_or] at hvS'
    obtain ⟨hvB, hvS⟩ := hvS'
    rcases lt_or_gt_of_ne hvB with h | h
    · exact hh v (hUb.symm ▸ ⟨hv.1, h⟩) hvS
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with w hw
      exact indicator_of_notMem (fun hwU : w ∈ U =>
        (show w ∈ Ioo 0 B from hUb ▸ hwU).2.not_ge hw.le) _
  · exact ⟨singular, fun v hv => hh v (hUb.symm ▸ hv.1) hv.2⟩

/-- Let `U` be `(0, B)` or `(0, ∞)`. If `h` has bounded variation on every subset of `U`
bounded below by a point of `U`, then `U.indicator h` has bounded variation on every
`[K, ∞)` with `K > 0`; at a finite right end `B` the extension by zero adds one jump. -/
private theorem boundedVariationOn_indicator_Ici {U : Set ℝ} {h : ℝ → ℂ}
    (hU : (∃ B, U = Ioo 0 B) ∨ U = Ioi 0)
    (hvar : ∀ K ∈ U, ∀ V ⊆ U, V ⊆ Ici K → BoundedVariationOn h V) :
    ∀ K : ℝ, 0 < K → BoundedVariationOn (U.indicator h) (Ici K) := by
  intro K hK
  rcases hU with ⟨B, hUb⟩ | hUb
  · subst hUb
    by_cases hKB : K < B
    · exact boundedVariationOn_indicator_Ioo_right hK hKB
        (hvar K ⟨hK, hKB⟩ _ (fun v hv => ⟨hK.trans_le hv.1, hv.2⟩) Ico_subset_Ici_self)
    · unfold BoundedVariationOn
      suffices eVariationOn ((Ioo 0 B).indicator h) (Ici K) = 0 by
        rw [this]
        exact ENNReal.zero_ne_top
      apply eVariationOn.constant_on
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      have hBv : B ≤ v := (le_of_not_gt hKB).trans hv
      have hBw : B ≤ w := (le_of_not_gt hKB).trans hw
      simp only [indicator_of_notMem (fun H : v ∈ Ioo 0 B => H.2.not_ge hBv),
        indicator_of_notMem (fun H : w ∈ Ioo 0 B => H.2.not_ge hBw)]
  · have hKU : Ici K ⊆ U := hUb.symm ▸ (fun _ hw => hK.trans_le hw)
    have hh := hvar K (hKU (self_mem_Ici : K ∈ Ici K)) _ hKU Subset.rfl
    unfold BoundedVariationOn at hh ⊢
    rw [eVariationOn.congr (f := U.indicator h) (g := h)
      (fun _ hv => indicator_of_mem (hKU hv) _)]
    exact hh

/-- A strictly increasing inverse `J : U → D` of the phase increment `g`, with `U = (0, ∞)`,
tends to the right end `b` of the stationary domain `D = (a, b)` along `atTop`. -/
private theorem tendsto_inverse_atTop_stationaryRight {a : ℝ} {b : EReal} {U : Set ℝ}
    {g J : ℝ → ℝ} (hab : (a : EReal) < b) (hUb : U = Ioi 0)
    (hDRight : ∀ᶠ t : ℝ in comap (fun t : ℝ => (t : EReal)) (𝓝[<] b),
      t ∈ stationaryDomain a b)
    (hJMono : StrictMonoOn J U) (hJ : MapsTo J U (stationaryDomain a b))
    (hJL : LeftInvOn J g (stationaryDomain a b)) (hgU : MapsTo g (stationaryDomain a b) U) :
    Tendsto J atTop (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) := by
  have := stationaryPhase_right_neBot hab
  have hev : ∀ᶠ v : ℝ in atTop, v ∈ U := hUb.symm ▸ eventually_gt_atTop 0
  apply tendsto_comap_iff.mpr
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    have hw' : ∀ᶠ t : ℝ in comap (fun t : ℝ => (t : EReal)) (𝓝[<] b), w < (t : EReal) :=
      mem_comap.mpr ⟨Ioi w, nhdsWithin_le_nhds (Ioi_mem_nhds hw), Subset.rfl⟩
    obtain ⟨T, HT, hWT⟩ := (hDRight.and hw').exists
    filter_upwards [hev, eventually_gt_atTop (g T)] with v hv hTv
    have HH := hJMono (hgU HT) hv hTv
    rw [hJL HT] at HH
    exact hWT.trans (EReal.coe_lt_coe_iff.mpr HH)
  · intro w hw
    filter_upwards [hev] with v hv
    exact (hJ hv).2.trans hw
  · filter_upwards [hev] with v hv
    exact (hJ hv).2

/-- Let `U` be `(0, B)` or `(0, ∞)`, let `f` vanish off `U`, and let the truncated Fourier
integrals of `f` over `(0, T)` converge as `T → ∞`. If `g` tends to the right end of `U` along
`l` and eventually takes values in `U`, then the Fourier integrals over `(0, g T)` converge
along `l` to the same limit. -/
private theorem tendsto_intervalIntegral_exp_mul_of_right_end {U : Set ℝ} {f : ℝ → ℂ}
    {g : ℝ → ℝ} {l : Filter ℝ} {x : ℝ} {F : ℂ}
    (hcases : (∃ B, 0 < B ∧ U = Ioo 0 B ∧ Tendsto g l (𝓝 B)) ∨ Tendsto g l atTop)
    (hfU : ∀ v ∉ U, f v = 0) (hgU : ∀ᶠ T in l, g T ∈ U)
    (hInt : ∀ T : ℝ, 0 < T → IntervalIntegrable f volume 0 T)
    (hF : Tendsto (fun T => ∫ t in (0 : ℝ)..T, exp (I * x * t) * f t) atTop (𝓝 F)) :
    Tendsto (fun T => ∫ v in (0 : ℝ)..g T, exp (I * x * v) * f v) l (𝓝 F) := by
  rcases hcases with ⟨B, hB, hUb, hgB⟩ | hTop
  · have hce : Continuous (fun t : ℝ => exp (I * x * t)) := by fun_prop
    refine tendsto_intervalIntegral_of_const_after hB ?_
      ((hInt B hB).continuousOn_mul hce.continuousOn) hF hgB ?_
    · intro v hv
      rw [hfU v (fun H => (hUb ▸ H).2.not_ge hv), mul_zero]
    · filter_upwards [hgU] with T hT
      exact Ioo_subset_Icc_self (hUb ▸ hT)
  · exact hF.comp hTop

/-- Removing the phase factor `exp (I x p(a))` from the leading oscillatory Gamma term
`x ^ α F(x) → (Q / d) e^{iπα/2} Γ(α)` with `α = λ / μ`. -/
private theorem tendsto_leading_mul_exp_neg_phase {μ lam pa d : ℝ} {Q : ℂ} {F : ℝ → ℂ}
    (hμ : 0 < μ)
    (hL : Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) * F x) atTop
      (𝓝 (Q / (d : ℂ) * exp (I * π * ((lam / μ : ℝ) : ℂ) / 2) * Real.Gamma (lam / μ)))) :
    Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) * exp (-I * x * pa) *
      (exp (I * x * pa) * F x))
        atTop (𝓝 (Q * Real.Gamma (lam / μ) * exp (I * Real.pi * lam / (2 * μ)) / (d : ℂ))) := by
  have hphase (x : ℝ) : exp (-I * x * pa) * exp (I * x * pa) = 1 := by
    have hz : -I * (x : ℂ) * (pa : ℂ) + I * (x : ℂ) * (pa : ℂ) = 0 := by ring
    rw [← Complex.exp_add, hz, Complex.exp_zero]
  have he (x : ℝ) : ((x ^ (lam / μ) : ℝ) : ℂ) * exp (-I * x * pa) *
      (exp (I * x * pa) * F x) = ((x ^ (lam / μ) : ℝ) : ℂ) * F x := by
    rw [mul_assoc, ← mul_assoc (exp (-I * x * pa)), hphase, one_mul]
  simp_rw [he]
  convert hL using 2
  have hexp : I * π * ((lam / μ : ℝ) : ℂ) / 2 = I * π * lam / (2 * μ) := by
    simp only [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hμ.ne']
  rw [hexp]
  ring
/-- At the right end `b`, the transformed interval `g '' (a, b)`, with `g t = p t - p a`, is
either `(0, B)` with `g → B`, or `(0, ∞)` with `g → ∞` and `q / p' → 0`, according to the two
endpoint alternatives. -/
private theorem stationaryPhase_right_cases {a : ℝ} {b : EReal} {p : ℝ → ℝ} {q : ℝ → ℂ}
    (hab : (a : EReal) < b) (hp : ContDiffOn ℝ 1 p (stationaryDomain a b))
    (hpositive : ∀ t ∈ stationaryDomain a b, 0 < deriv p t)
    (hpa : Tendsto p (𝓝[>] a) (𝓝 (p a)))
    (hend : (∃ pb : ℝ, Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 pb)) ∨
      (Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) atTop ∧
        Tendsto (fun t => q t / (deriv p t : ℝ))
          (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 0))) :
    let g (t : ℝ) := p t - p a
    let l := comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)
    (∃ B, 0 < B ∧ g '' stationaryDomain a b = Ioo 0 B ∧ Tendsto g l (𝓝 B)) ∨
      (g '' stationaryDomain a b = Ioi 0 ∧ Tendsto g l atTop ∧
        Tendsto (fun t => q t / (deriv p t : ℝ)) l (𝓝 0)) := by
  have hImage := stationaryPhase_image_right hab hp hpositive hpa
  rcases hend with ⟨pb, hpb⟩ | ⟨hTop, hqTop⟩
  · exact Or.inl ⟨pb - p a, (hImage.1 pb hpb).1, (hImage.1 pb hpb).2, hpb.sub_const _⟩
  · refine Or.inr ⟨hImage.2 hTop, ?_, hqTop⟩
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-p a) hTop

/-- The transformed amplitude `U.indicator (G ∘ J)` tends to `0` at `∞`: it vanishes beyond a
finite right end of `U`, and for `U = (0, ∞)` it follows from `G → 0` at `b` and `J → b`. -/
private theorem tendsto_indicator_comp_inverse_atTop {a : ℝ} {b : EReal} {U : Set ℝ}
    {g J : ℝ → ℝ} {G : ℝ → ℂ} (hab : (a : EReal) < b)
    (hcases : (∃ B, U = Ioo 0 B) ∨
      (U = Ioi 0 ∧ Tendsto G (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 0)))
    (hDRight : ∀ᶠ t : ℝ in comap (fun t : ℝ => (t : EReal)) (𝓝[<] b),
      t ∈ stationaryDomain a b)
    (hJMono : StrictMonoOn J U) (hJ : MapsTo J U (stationaryDomain a b))
    (hJL : LeftInvOn J g (stationaryDomain a b)) (hgU : MapsTo g (stationaryDomain a b) U) :
    Tendsto (U.indicator (G ∘ J)) atTop (𝓝 0) := by
  rcases hcases with ⟨B, hUb⟩ | ⟨hUb, hqTop⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop B] with v hv
    exact (indicator_of_notMem (fun h => (hUb ▸ h).2.not_ge hv) _).symm
  · refine (hqTop.comp (tendsto_inverse_atTop_stationaryRight hab hUb hDRight hJMono hJ hJL
      hgU)).congr' ?_
    exact (hUb.symm ▸ eventually_gt_atTop 0 : ∀ᶠ v : ℝ in atTop, v ∈ U).mono
      fun _ hv => (indicator_of_mem hv _).symm

/-- Subtracting a multiple of the singular power `v ^ (α - 1)`, `α < 1`, preserves `C¹`
regularity off a finite subset of `(0, ∞)`, bounded variation on each `[K, ∞)` with `K > 0`,
and decay at `∞`. -/
private theorem sub_endpointPower_properties {f : ℝ → ℂ} {α : ℝ} (C : ℂ) (hα₁ : α < 1)
    {S : Finset ℝ} (hS : ∀ v ∈ (Ioi 0 \ (S : Set ℝ)), ContDiffAt ℝ 1 f v)
    (hfvar : ∀ K : ℝ, 0 < K → BoundedVariationOn f (Ici K))
    (hfInfty : Tendsto f atTop (𝓝 0)) :
    let r (v : ℝ) := f v - C * (v ^ (α - 1) : ℝ)
    ContDiffOn ℝ 1 r (Ioi 0 \ (S : Set ℝ)) ∧
      (∀ K : ℝ, 0 < K → BoundedVariationOn r (Ici K)) ∧ Tendsto r atTop (𝓝 0) := by
  refine ⟨fun v hv => ?_, fun K hK => boundedVariationOn_sub_complex (hfvar K hK)
    (boundedVariationOn_const_mul_endpointPower C hα₁ hK), ?_⟩
  · have hpow : ContDiffAt ℝ 1 (fun t : ℝ => (t ^ (α - 1) : ℝ)) v :=
      Real.contDiffAt_rpow_const_of_ne (show 0 < v from hv.1).ne'
    have hcomp := Complex.ofRealCLM.contDiff.contDiffAt.comp v hpow
    exact ((hS v hv).sub (contDiffAt_const.mul hcomp)).contDiffWithinAt
  · have hpower := tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
    rw [show -(1 - α) = α - 1 by ring] at hpower
    simpa only [Function.comp_apply, Complex.ofReal_zero, mul_zero, sub_zero] using
      hfInfty.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hpower).const_mul C)

/-- Near `0`, the transformed amplitude `f(v) = q(J v) / p'(J v)` of the substitution
`v = p(t) - p(a)` satisfies `f v - C v ^ (α - 1) = o(v ^ (α - 1))`, together with the
differentiated estimate, given the two amplitude ratio limits in the original variable. -/
private theorem stationaryPhase_transformed_remainder {a α : ℝ} {C : ℂ} {p J : ℝ → ℝ}
    {q f : ℝ → ℂ}
    (hv₀ : Tendsto (fun t => (q t / ((deriv p t : ℝ) : ℂ)) /
      (((p t - p a) ^ (α - 1) : ℝ) : ℂ)) (𝓝[>] a) (𝓝 C))
    (hv₁ : Tendsto (fun t => (((deriv q t) * ((deriv p t : ℝ) : ℂ) -
        q t * ((iteratedDeriv 2 p t : ℝ) : ℂ)) / (((deriv p t : ℝ) : ℂ) ^ 3)) /
      (((p t - p a) ^ (α - 2) : ℝ) : ℂ)) (𝓝[>] a) (𝓝 (((α - 1 : ℝ) : ℂ) * C)))
    (hJZero : Tendsto J (𝓝[>] 0) (𝓝[>] a))
    (hgood : ∀ᶠ v : ℝ in 𝓝[>] 0, p (J v) - p a = v ∧
      f v = q (J v) / (deriv p (J v) : ℝ) ∧ HasDerivAt f
      ((deriv q (J v) * (deriv p (J v) : ℝ) - q (J v) * (iteratedDeriv 2 p (J v) : ℝ)) /
        ((deriv p (J v) : ℝ) : ℂ) ^ 3) v) :
    let r (v : ℝ) := f v - C * (v ^ (α - 1) : ℝ)
    (r =o[𝓝[>] 0] fun v : ℝ => v ^ (α - 1)) ∧
      (deriv r =o[𝓝[>] 0] fun v : ℝ => v ^ (α - 2)) := by
  refine stationaryPhase_remainder_isLittleO
    ((hv₀.comp hJZero).congr' (hgood.mono fun v hv => ?_))
    ((hv₁.comp hJZero).congr' (hgood.mono fun v hv => ?_))
    (hgood.mono fun v hv => hv.2.2.differentiableAt)
  · simp only [Function.comp_apply, hv.1, hv.2.1]
  · simp only [Function.comp_apply, hv.1, hv.2.2.deriv]
/-- The leading oscillatory endpoint term under the source's weak regularity and variation
hypotheses. Zero differentiated leading coefficients are expressed as limits to zero, so
exponents equal to one cause no false nonzero equivalent. Olver, Chapter 3,
Theorem 13.1. -/
theorem exists_stationaryEndpoint_leading_limit {a μ lam P : ℝ} {b : EReal} {Q : ℂ}
    (hab : (a : EReal) < b) (hμ : 0 < μ) (hlam : 0 < lam) (hlamμ : lam < μ)
    (hP : 0 < P) (_hQ : Q ≠ 0) {p : ℝ → ℝ} {q : ℝ → ℂ}
    (hp : ContDiffOn ℝ 1 p {t | a < t ∧ (t : EReal) < b})
    (_hq : ContinuousOn q {t | a < t ∧ (t : EReal) < b})
    (hpositive : ∀ t, a < t → (t : EReal) < b → 0 < deriv p t)
    (singular : Finset ℝ)
    (hpp : ContDiffOn ℝ 2 p ({t | a < t ∧ (t : EReal) < b} \ (singular : Set ℝ)))
    (hqp : ContDiffOn ℝ 1 q ({t | a < t ∧ (t : EReal) < b} \ (singular : Set ℝ)))
    (hp₀ : Tendsto (fun t => (p t - p a) / (t - a) ^ μ) (𝓝[>] a) (𝓝 P))
    (hp₁ : Tendsto (fun t => deriv p t / (t - a) ^ (μ - 1))
      (𝓝[>] a) (𝓝 (μ * P)))
    (hp₂ : Tendsto (fun t => iteratedDeriv 2 p t / (t - a) ^ (μ - 2))
      (𝓝[>] a) (𝓝 (μ * (μ - 1) * P)))
    (hq₀ : Tendsto (fun t => q t / ((t - a) ^ (lam - 1) : ℝ)) (𝓝[>] a) (𝓝 Q))
    (hq₁ : Tendsto (fun t => deriv q t / ((t - a) ^ (lam - 2) : ℝ))
      (𝓝[>] a) (𝓝 ((lam - 1 : ℝ) * Q)))
    (hvar : ∀ k : ℝ, a < k → (k : EReal) < b →
      BoundedVariationOn (fun t => q t / (deriv p t : ℝ)) {t | k ≤ t ∧ (t : EReal) < b})
    (hend : (∃ pb : ℝ, Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 pb)) ∨
      (Tendsto p (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) atTop ∧
        Tendsto (fun t => q t / (deriv p t : ℝ))
          (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 0))) :
    ∃ F : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → Tendsto (fun T : ℝ =>
        ∫ t in a..T, exp (I * x * p t) * q t)
          (comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)) (𝓝 (F x))) ∧
      Tendsto (fun x : ℝ => ((x ^ (lam / μ) : ℝ) : ℂ) * exp (-I * x * p a) * F x)
        atTop (𝓝 (Q * Real.Gamma (lam / μ) * exp (I * Real.pi * lam / (2 * μ)) /
          ((μ * P ^ (lam / μ) : ℝ) : ℂ))) := by
  clear _hq _hQ
  -- Use the phase increment as the integration variable.
  let D := stationaryDomain a b
  let g (t : ℝ) := p t - p a
  let U := g '' D
  let J := Function.invFunOn g D
  let G (t : ℝ) := q t / (deriv p t : ℝ)
  let f := U.indicator (G ∘ J)
  let α := lam / μ
  let C := Q / ((μ * P ^ α : ℝ) : ℂ)
  let l := comap (fun t : ℝ => (t : EReal)) (𝓝[<] b)
  have hD : IsOpen D := isOpen_stationaryDomain a b
  have hα₀ : 0 < α := div_pos hlam hμ
  have hα₁ : α < 1 := (div_lt_iff₀ hμ).mpr (by simpa using hlamμ)
  have hpos : ∀ t ∈ D, 0 < deriv p t := fun t ht => hpositive t ht.1 ht.2
  have hpa := tendsto_nhdsGT_of_tendsto_div_rpow hμ hp₀
  obtain ⟨hU, -, hJMono, hJ, hJL, hJR, hdJ, hJc, hJZero, hUZero⟩ :=
    stationaryPhase_inverse hab hp hpos hpa
  have hDRight : ∀ᶠ t : ℝ in l, t ∈ D := eventually_gt_at_stationaryRight hab
  -- The transformed interval `U` is `(0, B)` or `(0, ∞)`.
  have hcases : (∃ B, 0 < B ∧ U = Ioo 0 B ∧ Tendsto g l (𝓝 B)) ∨
      (U = Ioi 0 ∧ Tendsto g l atTop ∧ Tendsto G l (𝓝 0)) :=
    stationaryPhase_right_cases hab hp hpos hpa hend
  have hUcases : (∃ B, U = Ioo 0 B) ∨ U = Ioi 0 :=
    hcases.imp (fun ⟨B, _, hB, _⟩ => ⟨B, hB⟩) (·.1)
  have hplocal : ∀ v ∈ U, J v ∉ singular → ContDiffAt ℝ 1 f v ∧ HasDerivAt f
      ((deriv q (J v) * (deriv p (J v) : ℝ) - q (J v) * (iteratedDeriv 2 p (J v) : ℝ)) /
        ((deriv p (J v) : ℝ) : ℂ) ^ 3) v := fun v hv hvs =>
    stationaryPhase_amplitude_local (hD.sdiff singular.finite_toSet.isClosed) hU hv
      ⟨hJ hv, hvs⟩ hpp hqp ((hJc v hv).contDiffAt (hU.mem_nhds hv)) (hdJ v hv)
      (hpos _ (hJ hv)).ne'
  obtain ⟨S, hS⟩ := exists_finset_contDiffAt_indicator hUcases (singular.image g)
    fun v hv hvS => (hplocal v hv fun hJs =>
      hvS (Finset.mem_image.mpr ⟨J v, hJs, hJR hv⟩)).1
  have hfvar : ∀ K : ℝ, 0 < K → BoundedVariationOn f (Ici K) := by
    refine boundedVariationOn_indicator_Ici hUcases fun K hK V hVU hVK => ?_
    have hmap : MapsTo J V {t : ℝ | J K ≤ t ∧ (t : EReal) < b} :=
      fun v hv => ⟨hJMono.monotoneOn hK (hVU hv) (hVK hv), (hJ (hVU hv)).2⟩
    exact ne_of_lt ((eVariationOn.comp_le_of_monotoneOn G J (hJMono.monotoneOn.mono hVU)
      hmap).trans_lt (lt_top_iff_ne_top.mpr (hvar _ (hJ hK).1 (hJ hK).2)))
  have hfInfty : Tendsto f atTop (𝓝 0) :=
    tendsto_indicator_comp_inverse_atTop hab
      (hcases.imp (fun ⟨B, _, hB, _⟩ => ⟨B, hB⟩) fun h => ⟨h.1, h.2.2⟩) hDRight hJMono hJ hJL
      fun _ ht => mem_image_of_mem g ht
  obtain ⟨hc, hvarR, hrTop⟩ := sub_endpointPower_properties C hα₁ hS hfvar hfInfty
  -- Subtract the leading power and bound the Fourier transform of the remainder.
  obtain ⟨hv₀, hv₁⟩ := tendsto_stationaryAmplitude_ratios hμ hP hp₀ hp₁ hp₂ hq₀ hq₁
  have hgood : ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ U ∧ J v ∉ singular :=
    (show ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ U from hUZero).and
      (hJZero.eventually (eventually_notMem_finset_nhdsGT singular))
  obtain ⟨hr₀, hr₁⟩ := stationaryPhase_transformed_remainder (f := f) hv₀ hv₁ hJZero
    (hgood.mono fun v hv => ⟨hJR hv.1, indicator_of_mem hv.1 _, (hplocal v hv.1 hv.2).2⟩)
  obtain ⟨hint, F, hF, hL⟩ :=
    exists_fourier_leading_of_singular_remainder C hα₀ hα₁ S hc hr₀ hr₁ hvarR hrTop
  refine ⟨fun x => exp (I * x * p a) * F x, fun x hx => ?_,
    tendsto_leading_mul_exp_neg_phase hμ hL⟩
  have hcut : Tendsto (fun T => ∫ v in (0 : ℝ)..g T, exp (I * x * v) * f v) l (𝓝 (F x)) :=
    tendsto_intervalIntegral_exp_mul_of_right_end (hcases.imp_right fun h => h.2.1)
      (fun v hv => indicator_of_notMem hv _)
      (hDRight.mono fun _ hT => mem_image_of_mem g hT)
      (by simpa only [sub_add_cancel] using hint)
      (by simpa only [sub_add_cancel] using hF x hx)
  refine (hcut.const_mul (exp (I * x * p a))).congr' ?_
  filter_upwards [hDRight] with T hT
  obtain ⟨_, hmono, himg⟩ := stationaryPhase_image_Ioo hT hp hpos hpa
  exact (integral_stationaryPhase_change hT.1 hp hD
    (fun _ ht => stationaryDomain_downward hT ht.1 ht.2.le) hpos hmono himg hJL).symm

end Asymptotics
