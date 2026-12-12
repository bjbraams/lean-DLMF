/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Complex.Basic
public import DLMFMathlib.Analysis.Complex.LogarithmicLift
import DLMF.AlgebraicAnalytic.Complex.NumbersAndMappings
import Mathlib.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Analysis.Contour.Winding.Number.Translate

/-!
# Geometry of Schläfli contours

The square map sends a circular contour in the right half-plane to the slit-plane
loop used for the Schläfli representation of the first-kind function. A winding
homotopy counts the square roots inside the circle, and the exponential covering
provides logarithmic lifts with the prescribed initial values. For the second-kind
loop, two ellipses with a common real base point have opposite winding numbers
and fit inside rectangles that avoid the relevant branch cuts.
-/

public noncomputable section

open Complex Set TauCeti TauCeti.Contour
open DLMF.AlgebraicAnalytic
open scoped Real Topology

namespace DLMF.Legendre

namespace SchlafliGeometry

/-- Circle about a real center traversed over the unit interval. -/
private def circularLoop (c r : ℝ) (t : ℝ) : ℂ :=
  circleMap (c : ℂ) r ((2 * π) * t)

/-- Smoothness of the parametrized circle. -/
private lemma contDiff_circularLoop (c r : ℝ) : ContDiff ℝ 1 (circularLoop c r) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => (2 * π) * t) := by fun_prop
  exact (contDiff_circleMap _ _).comp h

/-- Initial point of the circle. -/
private lemma circularLoop_zero (c r : ℝ) : circularLoop c r 0 = (c + r : ℝ) := by
  simp [circularLoop, circleMap]

/-- The circle returns to its initial point. -/
private lemma circularLoop_closed (c r : ℝ) : circularLoop c r 0 = circularLoop c r 1 := by
  simp [circularLoop, circleMap, exp_two_pi_mul_I]

/-- Lower bound for the real coordinate of a point on the circle. -/
private lemma circularLoop_re_lower {c r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    c - r ≤ (circularLoop c r t).re := by
  have he : ‖circularLoop c r t - (c : ℂ)‖ = r := by
    simp [circularLoop, abs_of_nonneg hr]
  have hh := (neg_le_abs (circularLoop c r t - (c : ℂ)).re).trans
    (Complex.abs_re_le_norm (circularLoop c r t - (c : ℂ)))
  rw [he, sub_re, ofReal_re] at hh
  linarith

/-- Injectivity of the circle before returning to the initial point. -/
private lemma circularLoop_injOn {c r : ℝ} (hr : r ≠ 0) : InjOn (circularLoop c r) (Ico 0 1) := by
  intro s hs t ht he
  have hπ : 0 < 2 * π := by positivity
  have hs' : 2 * π * s ∈ Ico 0 (2 * π) :=
    ⟨mul_nonneg hπ.le hs.1, by nlinarith [hs.2]⟩
  have ht' : 2 * π * t ∈ Ico 0 (2 * π) :=
    ⟨mul_nonneg hπ.le ht.1, by nlinarith [ht.2]⟩
  apply mul_left_cancel₀ hπ.ne'
  exact (injOn_circleMap_of_abs_sub_le' (c := (c : ℂ)) hr (by simp)) hs' ht' he

/-- Image of the circle under squaring followed by subtraction of one. -/
private def squaredLoop (c r : ℝ) (t : ℝ) : ℂ := circularLoop c r t ^ 2 - 1

/-- The transformed circle is closed. -/
private lemma squaredLoop_closed (c r : ℝ) : squaredLoop c r 0 = squaredLoop c r 1 := by
  simp only [squaredLoop, circularLoop_closed c r]

/-- Simplicity of the transformed circle in the right half-plane. -/
private lemma squaredLoop_simple {c r : ℝ} (hr : 0 < r) (hc : r < c) :
    IsSimpleClosedContour (squaredLoop c r) 0 1 := by
  have hC := contDiff_circularLoop c r
  have hS : ContDiff ℝ 1 (squaredLoop c r) := (hC.pow 2).sub contDiff_const
  refine ⟨zero_lt_one, .of_contDiffOn hS.contDiffOn, squaredLoop_closed c r, ?_⟩
  intro s hs t ht he
  apply circularLoop_injOn hr.ne' hs ht
  have hsub : circularLoop c r s ^ 2 = circularLoop c r t ^ 2 := by
    change circularLoop c r s ^ 2 - 1 = circularLoop c r t ^ 2 - 1 at he
    linear_combination he
  have hf : (circularLoop c r s - circularLoop c r t) *
      (circularLoop c r s + circularLoop c r t) = 0 := by linear_combination hsub
  rcases mul_eq_zero.mp hf with h | h
  · exact sub_eq_zero.mp h
  · have hs' := circularLoop_re_lower (c := c) hr.le s
    have ht' := circularLoop_re_lower (c := c) hr.le t
    have h' := congrArg Complex.re h
    simp only [add_re, zero_re] at h'
    linarith

/-- The square of a right half-plane point avoids the principal cut. -/
private lemma sq_mem_slitPlane_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, pow_two]
  by_cases h : w.im = 0
  · left
    simpa [mul_re, h] using mul_pos hw hw
  · right
    rw [mul_im, mul_comm w.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' h)

/-- Winding number of the circular parametrization. -/
private lemma windingNumber_circularLoop {c r : ℝ} (hr : 0 ≤ r) {q : ℂ}
    (hq : dist q (c : ℂ) ≠ r) :
    windingNumber (circularLoop c r) 0 1 q =
      windingNumber (circleMap (c : ℂ) r) 0 (2 * π) q := by
  have hm : ContDiff ℝ 1 (circleMap (c : ℂ) r) := contDiff_circleMap _ _
  have hD := hm.differentiable (by norm_num)
  have h := windingNumber_comp_mul_add (γ := circleMap (c : ℂ) r) (a := 0) (b := 1)
    (r := 2 * π) (s := 0) (z₀ := q) (fun u _ => hD u)
    (hm.continuous_deriv le_rfl).continuousOn
    (fun u _ h => hq (h ▸ Metric.mem_sphere.mp (circleMap_mem_sphere (c : ℂ) hr u)))
  change windingNumber (fun t => circleMap (c : ℂ) r (2 * π * t)) 0 1 q = _
  simpa only [Function.comp_def, add_zero, mul_zero, mul_one] using h

/-- Winding number after translation by the center. -/
private lemma windingNumber_sub_center (γ : ℝ → ℂ) (z : ℂ) :
    windingNumber (fun t => γ t - z) 0 1 0 = windingNumber γ 0 1 z := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    (windingNumber_translate (γ := γ) (a := 0) (b := 1) (z₀ := z) (-z))

/-- Winding number of the transformed circle from its two square roots. -/
private lemma windingNumber_squaredLoop {c r : ℝ} (hr : 0 ≤ r) (hc : r < c)
    {q : ℂ} (hq : 0 ≤ q.re) (havoid : ∀ t, circularLoop c r t ≠ q) :
    windingNumber (squaredLoop c r) 0 1 (q ^ 2 - 1) =
      windingNumber (circularLoop c r) 0 1 q := by
  let L := circularLoop c r
  let H (u t : ℝ) := (L t - q) * ((c : ℂ) + q + (u : ℂ) * (L t - (c : ℂ)))
  have hL : ContDiff ℝ 1 L := contDiff_circularLoop c r
  have hc' : 0 < c := hr.trans_lt hc
  have hH : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ uIcc (0 : ℝ) 1) := by
    have hL' := hL.continuous
    unfold Function.uncurry H
    fun_prop
  have hS (u : ℝ) : IsPiecewiseC1On (H u) 0 1 := by
    apply IsPiecewiseC1On.of_contDiffOn
    have hD : ContDiff ℝ 1 (H u) := by
      unfold H
      fun_prop
    exact hD.contDiffOn
  have hcl (u : ℝ) : H u 0 = H u 1 := by simp only [H, L, circularLoop_closed c r]
  have hA (u : ℝ) (hu : u ∈ Icc 0 1) (t : ℝ) : H u t ≠ 0 := by
    apply mul_ne_zero (sub_ne_zero.mpr (havoid t))
    have h := circularLoop_re_lower (c := c) hr t
    change c - r ≤ (L t).re at h
    have hre : 0 < ((c : ℂ) + q + (u : ℂ) * (L t - (c : ℂ))).re := by
      simp only [add_re, ofReal_re, mul_re, ofReal_im, sub_re, zero_mul, sub_zero]
      have h₁ := mul_le_mul_of_nonneg_left h hu.1
      have h₂ := mul_le_mul_of_nonneg_right hu.2 hr
      nlinarith
    intro he
    rw [he, zero_re] at hre
    exact lt_irrefl _ hre
  have hh := windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc hH
    (fun u _ => hS u) (fun u _ => hcl u) (fun u hu t _ => hA u hu t)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have h1 : H 1 = fun t => squaredLoop c r t - (q ^ 2 - 1) := by
    funext t
    simp only [H, squaredLoop, L, ofReal_one, one_mul]
    ring
  have h0 : H 0 = fun t => ((c : ℂ) + q) * (L t - q) := by
    funext t
    simp [H, mul_comm]
  rw [h1, h0, windingNumber_sub_center] at hh
  have hC : (c : ℂ) + q ≠ 0 := by
    have h : 0 < ((c : ℂ) + q).re := by simp only [add_re, ofReal_re]; linarith
    intro he
    rw [he, zero_re] at h
    exact lt_irrefl _ h
  have hscale :=
    windingNumber_const_mul (γ := fun t => L t - q) (a := 0) (b := 1) (z₀ := 0) hC
  exact hh.trans (by simpa only [mul_zero, windingNumber_sub_center] using hscale)

/-- Exclude points from the image of the transformed circle. -/
private lemma squaredLoop_ne {c r : ℝ} (hr : 0 ≤ r) (hc : r < c)
    {q : ℂ} (hq : 0 ≤ q.re) (havoid : ∀ t, circularLoop c r t ≠ q) (t : ℝ) :
    squaredLoop c r t ≠ q ^ 2 - 1 := by
  intro he
  have hf : (circularLoop c r t - q) * (circularLoop c r t + q) = 0 := by
    change circularLoop c r t ^ 2 - 1 = _ at he
    linear_combination he
  rcases mul_eq_zero.mp hf with h | h
  · exact havoid t (sub_eq_zero.mp h)
  · have h' := congrArg Complex.re h
    simp only [add_re, zero_re] at h'
    linarith [circularLoop_re_lower (c := c) hr t]

/-- Interior criterion for the transformed circle. -/
private lemma mem_interior_squaredLoop {c r : ℝ} (hr : 0 < r) (hc : r < c)
    {q : ℂ} (hq : 0 ≤ q.re) (hd : dist q (c : ℂ) < r) :
    q ^ 2 - 1 ∈ contourInterior (squaredLoop c r) 0 1 := by
  have hcircle (t : ℝ) : circularLoop c r t ≠ q := circleMap_ne_mem_ball hd _
  have hwn := windingNumber_squaredLoop hr.le hc hq hcircle
  rw [windingNumber_circularLoop hr.le hd.ne, windingNumber_circleMap_eq_one_of_dist_lt hd] at hwn
  have hs := squaredLoop_simple hr hc
  have hnt : q ^ 2 - 1 ∉ squaredLoop c r '' Icc 0 1 := by
    rintro ⟨t, -, ht⟩
    exact squaredLoop_ne hr.le hc hq hcircle t ht
  by_contra hn
  have he : q ^ 2 - 1 ∈ contourExterior (squaredLoop c r) 0 1 := fun ht => hn ⟨ht, hnt⟩
  have hz := windingNumber_eq_zero_of_mem_contourExterior zero_le_one hs.2.1 hs.2.2.1 he
  rw [hwn] at hz
  exact one_ne_zero hz

/-- Infer a disk distance bound from a squared norm bound. -/
private lemma dist_lt_center_of_norm_sq_lt {w : ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ‖w‖ ^ 2 < 2 * c * w.re) : dist w (c : ℂ) < c := by
  rw [dist_eq_norm]
  have h : ‖w - (c : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * c * w.re + c ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im,
      sub_zero]
    ring
  by_contra!
  nlinarith [mul_nonneg (sub_nonneg.mpr this) (add_nonneg (norm_nonneg (w - (c : ℂ))) hc.le)]

/-- The imaginary axis lies outside a disk contained in the right half-plane. -/
private lemma dist_center_gt_of_re_zero {w : ℂ} {c r : ℝ} (hc : r < c)
    (hw : w.re = 0) : r < dist w (c : ℂ) := by
  rw [dist_eq_norm]
  have h := (neg_le_abs (w - (c : ℂ)).re).trans (Complex.abs_re_le_norm (w - (c : ℂ)))
  simp only [sub_re, hw, ofReal_re, zero_sub, neg_neg] at h
  exact hc.trans_le h

/-- The transformed circle has zero winding on the translated cut. -/
private lemma squaredLoop_winding_zero_off_slit {c r : ℝ} (hr : 0 < r) (hc : r < c)
    {w : ℂ} (hw : w + 1 ∉ slitPlane) : windingNumber (squaredLoop c r) 0 1 w = 0 := by
  let q := Complex.sqrt (w + 1)
  have hq : q ^ 2 = w + 1 := Complex.sq_sqrt _
  have hq' : q.re = 0 := by
    have h := Complex.sqrt_re_nonneg (w + 1)
    have h' : ¬0 < q.re := fun hh => hw ((Complex.sqrt_re_pos_iff _).mp hh)
    exact le_antisymm (le_of_not_gt h') h
  have hd := dist_center_gt_of_re_zero hc hq'
  have havoid (t : ℝ) : circularLoop c r t ≠ q := by
    intro he
    have h := circularLoop_re_lower (c := c) hr.le t
    rw [he, hq'] at h
    linarith
  have he := windingNumber_squaredLoop hr.le hc hq'.ge havoid
  rw [hq, add_sub_cancel_right, windingNumber_circularLoop hr.le hd.ne',
    windingNumber_circleMap_eq_zero_of_lt_dist hr.le hd] at he
  exact he

/-- Existence of a logarithmic lift with prescribed normalization. -/
private lemma exists_normalized_logarithmicLift {f : ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) :
    ∃ L, IsLogarithmicLiftOn f (Icc 0 1) L ∧ L 0 = Complex.log (f 0) := by
  obtain ⟨L, hL, hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.continuousOn
    (by rintro ⟨t, -, ht⟩; exact hn t ht)
  let a := Complex.log (f 0) - L 0
  have ha : cexp a = 1 := by
    have h := hExp (mem_univ (0 : ℝ))
    change cexp (L 0) = f 0 at h
    change cexp (Complex.log (f 0) - L 0) = 1
    rw [Complex.exp_sub, Complex.exp_log (hn 0), h, div_self (hn 0)]
  refine ⟨fun t => L t + a, ⟨(hL.mono (subset_univ _)).add continuousOn_const, ?_⟩, ?_⟩
  · intro t _
    rw [Complex.exp_add, ha, mul_one]
    exact hExp (mem_univ t)
  · change L 0 + (Complex.log (f 0) - L 0) = _
    ring

end SchlafliGeometry

open SchlafliGeometry

/-- A finite middle part of the positive-infinity based Schläfli loop, with both
continued logarithms normalized at its positive base point.
Olver, Chapter 5, Theorem 13.1. -/
structure SchlafliPBasedLoop (z : ℂ) where
  /-- The parametrized complex contour. -/
  curve : ℝ → ℂ
  /-- The real base point at which the contour and its logarithms are normalized. -/
  base : ℝ
  /-- The contour is simple and closed on the full parameter interval. -/
  simple : IsSimpleClosedContour curve 0 1
  /-- The full contour has positive orientation. -/
  positive : IsPositivelyOriented curve 0 1
  /-- The point one lies inside the corresponding contour lobe. -/
  one_inside : (1 : ℂ) ∈ contourInterior curve 0 1
  /-- The function argument lies inside the contour. -/
  argument_inside : z ∈ contourInterior curve 0 1
  /-- The contour and its interior keep the factor `t+1` in the principal slit plane. -/
  branch : curve '' Icc 0 1 ∪ contourInterior curve 0 1 ⊆
    {t : ℂ | t + 1 ∈ slitPlane}
  /-- The contour starts at the specified real base point. -/
  curve_zero : curve 0 = (base : ℂ)
  /-- The real base point lies beyond the argument and the branch points. -/
  base_large : ‖z‖ + 2 < base
  /-- The lifted logarithm of `curve(t)-1` along the P-contour. -/
  logarithmOne : ℝ → ℂ
  /-- The lifted logarithm of `curve(t)-z` along the contour. -/
  logarithmArgument : ℝ → ℂ
  /-- The selected logarithm lifts the nonvanishing factor `curve(t)-1`. -/
  liftOne : IsLogarithmicLiftOn (fun t => curve t - 1) (Icc 0 1) logarithmOne
  /-- The argument logarithm lifts the nonvanishing factor `curve(t)-z`. -/
  liftArgument : IsLogarithmicLiftOn (fun t => curve t - z) (Icc 0 1) logarithmArgument
  /-- The initial logarithm agrees with the principal value at the base point. -/
  logarithmOne_zero : logarithmOne 0 = log (curve 0 - 1)
  /-- The initial argument-factor logarithm is its principal value. -/
  logarithmArgument_zero : logarithmArgument 0 = log (curve 0 - z)

/-- The geometric and logarithmic data of the source P-loop exist throughout its cut.
Olver, Chapter 5, Theorem 13.1, pp. 174–175. -/
theorem nonempty_schlafliPBasedLoop {z : ℂ} (hz : z + 1 ∈ slitPlane) :
    Nonempty (SchlafliPBasedLoop z) := by
  let a := Complex.sqrt (2 : ℂ)
  let b := Complex.sqrt (z + 1)
  have ha : a ^ 2 = 2 := Complex.sq_sqrt _
  have hb : b ^ 2 = z + 1 := Complex.sq_sqrt _
  have hap : 0 < a.re := (Complex.sqrt_re_pos_iff _).mpr (Or.inl (by norm_num))
  have hbp : 0 < b.re := (Complex.sqrt_re_pos_iff _).mpr hz
  let A := ‖a‖ ^ 2 / (2 * a.re)
  let B := ‖b‖ ^ 2 / (2 * b.re)
  let c := ‖z‖ + 3 + A + B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : ‖z‖ + 2 < c := by dsimp [c]; linarith
  have hc' : 0 < c := by linarith [norm_nonneg z]
  have hd (w : ℂ) (hw : 0 < w.re) (h : ‖w‖ ^ 2 / (2 * w.re) < c) : dist w (c : ℂ) < c := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * w.re)).mp h
    apply dist_lt_center_of_norm_sq_lt hc'
    linarith
  have hda : dist a (c : ℂ) < c := hd a hap (by change A < c; dsimp [c]; linarith [norm_nonneg z])
  have hdb : dist b (c : ℂ) < c := hd b hbp (by change B < c; dsimp [c]; linarith [norm_nonneg z])
  let D := max (dist a (c : ℂ)) (dist b (c : ℂ))
  have hD : D < c := max_lt hda hdb
  let r := (D + c) / 2
  have hr : 0 < r := by dsimp [r, D]; positivity
  have hrc : r < c := by dsimp [r]; linarith
  have hdr₁ : dist a (c : ℂ) < r := by
    dsimp [r]
    linarith [le_max_left (dist a (c : ℂ)) (dist b (c : ℂ))]
  have hdrz : dist b (c : ℂ) < r := by
    dsimp [r]
    linarith [le_max_right (dist a (c : ℂ)) (dist b (c : ℂ))]
  let γ := squaredLoop c r
  have hγ : ContDiff ℝ 1 γ := ((contDiff_circularLoop c r).pow 2).sub contDiff_const
  have hs : IsSimpleClosedContour γ 0 1 := squaredLoop_simple hr hrc
  have h1 : (1 : ℂ) ∈ contourInterior γ 0 1 := by
    have h := mem_interior_squaredLoop hr hrc hap.le hdr₁
    rwa [ha, show (2 : ℂ) - 1 = 1 by norm_num] at h
  have hz' : z ∈ contourInterior γ 0 1 := by
    simpa [γ, hb] using mem_interior_squaredLoop hr hrc hbp.le hdrz
  have hw₁ : windingNumber γ 0 1 1 = 1 := by
    have havoid (t : ℝ) : circularLoop c r t ≠ a := circleMap_ne_mem_ball hdr₁ _
    have h := windingNumber_squaredLoop hr.le hrc hap.le havoid
    rw [ha, show (2 : ℂ) - 1 = 1 by norm_num, windingNumber_circularLoop hr.le hdr₁.ne,
      windingNumber_circleMap_eq_one_of_dist_lt hdr₁] at h
    exact h
  have hp : IsPositivelyOriented γ 0 1 := by
    rcases hs.windingNumber_eq_one_or_neg_one with h | h
    · exact h
    · have h' := h 1 h1
      rw [hw₁] at h'
      norm_num at h'
  have hbranch : γ '' Icc 0 1 ∪ contourInterior γ 0 1 ⊆ {t : ℂ | t + 1 ∈ slitPlane} := by
    rintro w (⟨t, -, rfl⟩ | hw)
    · have h := (sub_pos.mpr hrc).trans_le (circularLoop_re_lower hr.le t)
      simpa [γ, squaredLoop] using sq_mem_slitPlane_of_re_pos h
    · by_contra he
      have hw₀ := squaredLoop_winding_zero_off_slit hr hrc he
      exact one_ne_zero ((hp w hw).symm.trans hw₀)
  have hne₁ (t : ℝ) : γ t - 1 ≠ 0 := by
    have hn := squaredLoop_ne hr.le hrc hap.le (fun u => circleMap_ne_mem_ball hdr₁ _) t
    rw [ha, show (2 : ℂ) - 1 = 1 by norm_num] at hn
    exact sub_ne_zero.mpr hn
  have hne₂ (t : ℝ) : γ t - z ≠ 0 := by
    have hn := squaredLoop_ne hr.le hrc hbp.le (fun u => circleMap_ne_mem_ball hdrz _) t
    simpa [γ, hb, sub_ne_zero] using hn
  obtain ⟨L₁, hL₁, hL₁₀⟩ := exists_normalized_logarithmicLift
    (hγ.continuous.sub continuous_const) hne₁
  obtain ⟨Lz, hLz, hLz₀⟩ := exists_normalized_logarithmicLift
    (hγ.continuous.sub continuous_const) hne₂
  let base := (c + r) ^ 2 - 1
  have hbase : γ 0 = (base : ℂ) := by
    simp only [γ, squaredLoop, circularLoop_zero, base, ofReal_sub, ofReal_pow, ofReal_one]
  have hlarge : ‖z‖ + 2 < base := by
    have hc₁ : 1 < c := by linarith [norm_nonneg z]
    have hsq := mul_pos (show 0 < c + r - 1 by linarith) (show 0 < c + r by positivity)
    dsimp [base]
    nlinarith
  exact ⟨⟨γ, base, hs, hp, h1, hz', hbranch, hbase, hlarge, L₁, Lz, hL₁, hLz, hL₁₀, hLz₀⟩⟩

namespace SchlafliGeometry

/-- Ellipse with real center and signed horizontal and vertical semiaxes. -/
private def axisLoop (c a b : ℝ) (t : ℝ) : ℂ :=
  (c : ℂ) + ((a * (circularLoop 0 1 t).re : ℝ) : ℂ) +
    ((b * (circularLoop 0 1 t).im : ℝ) : ℂ) * I

/-- Horizontal coordinate of the elliptical loop. -/
private lemma axisLoop_re (c a b t : ℝ) :
    (axisLoop c a b t).re = c + a * (circularLoop 0 1 t).re := by
  simp [axisLoop, Complex.mul_re]

/-- Vertical coordinate of the elliptical loop. -/
private lemma axisLoop_im (c a b t : ℝ) :
    (axisLoop c a b t).im = b * (circularLoop 0 1 t).im := by
  simp [axisLoop, Complex.mul_im]

/-- Smoothness of the elliptical parametrization. -/
private lemma contDiff_axisLoop (c a b : ℝ) : ContDiff ℝ 1 (axisLoop c a b) := by
  have hc := contDiff_circularLoop 0 1
  have hre : ContDiff ℝ 1 (fun t => (circularLoop 0 1 t).re) :=
    Complex.reCLM.contDiff.comp hc
  have him : ContDiff ℝ 1 (fun t => (circularLoop 0 1 t).im) :=
    Complex.imCLM.contDiff.comp hc
  have hg (d : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 (fun t => ((d * f t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hf)
  exact (contDiff_const.add (hg a _ hre)).add ((hg b _ him).mul contDiff_const)

/-- Initial point of the elliptical loop. -/
private lemma axisLoop_zero (c a b : ℝ) : axisLoop c a b 0 = (c + a : ℝ) := by
  simp [axisLoop, circularLoop_zero]

/-- The elliptical loop is closed. -/
private lemma axisLoop_closed (c a b : ℝ) : axisLoop c a b 0 = axisLoop c a b 1 := by
  simp only [axisLoop, circularLoop_closed 0 1]

/-- The circle centered at zero with radius one has unit norm. -/
private lemma norm_unitCircularLoop (t : ℝ) : ‖circularLoop 0 1 t‖ = 1 := by
  simp only [circularLoop, ofReal_zero, norm_circleMap_zero, abs_one]

/-- Horizontal extent of the elliptical loop. -/
private lemma axisLoop_re_bound (c a b t : ℝ) : |(axisLoop c a b t).re - c| ≤ |a| := by
  rw [axisLoop_re, add_sub_cancel_left, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_unitCircularLoop t).le) (abs_nonneg a)

/-- Vertical extent of the elliptical loop. -/
private lemma axisLoop_im_bound (c a b t : ℝ) : |(axisLoop c a b t).im| ≤ |b| := by
  rw [axisLoop_im, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm _).trans (norm_unitCircularLoop t).le) (abs_nonneg b)

/-- An ellipse with nonzero semiaxes avoids its center. -/
private lemma axisLoop_ne_center {c a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    axisLoop c a b t ≠ (c : ℂ) := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [axisLoop_re, ofReal_re, add_eq_left] at hr
  rw [axisLoop_im, ofReal_im] at hi
  have hn : circularLoop 0 1 t = 0 := by
    apply Complex.ext
    · simpa only [zero_re] using (mul_eq_zero.mp hr).resolve_left ha
    · simpa only [zero_im] using (mul_eq_zero.mp hi).resolve_left hb
  have hh := norm_unitCircularLoop t
  rw [hn, norm_zero] at hh
  exact zero_ne_one hh

/-- Injectivity of the ellipse before its return to the initial point. -/
private lemma axisLoop_injOn {c a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    InjOn (axisLoop c a b) (Ico 0 1) := by
  intro s hs t ht he
  apply circularLoop_injOn (c := 0) (r := 1) one_ne_zero hs ht
  apply Complex.ext
  · have hh := congrArg Complex.re he
    simp only [axisLoop_re, add_right_inj] at hh
    exact mul_left_cancel₀ ha hh
  · have hh := congrArg Complex.im he
    simp only [axisLoop_im] at hh
    exact mul_left_cancel₀ hb hh

/-- Changing the axis lengths while preserving signs preserves winding. -/
private lemma axisLoop_winding_congr {c a b a₀ b₀ : ℝ} (ha : 0 < a₀ * a)
    (hb : 0 < b₀ * b) :
    windingNumber (axisLoop c a b) 0 1 c = windingNumber (axisLoop c a₀ b₀) 0 1 c := by
  let h (x x₀ u : ℝ) := (1 - u) * x₀ + u * x
  let H (u : ℝ) := axisLoop c (h a a₀ u) (h b b₀ u)
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ uIcc (0 : ℝ) 1) := by
    have hu := (contDiff_circularLoop 0 1).continuous
    unfold Function.uncurry H h axisLoop
    fun_prop
  have hp (u : ℝ) : IsPiecewiseC1On (H u) 0 1 :=
    .of_contDiffOn (contDiff_axisLoop _ _ _).contDiffOn
  have hs (u : ℝ) : H u 0 = H u 1 := axisLoop_closed _ _ _
  have hn (u : ℝ) (hu : u ∈ Icc 0 1) (t : ℝ) :
      H u t ≠ (c : ℂ) := by
    have hne {x x₀ : ℝ} (hx : 0 < x₀ * x) : h x x₀ u ≠ 0 := by
      have hx₀ : x₀ ≠ 0 := left_ne_zero_of_mul hx.ne'
      have hpos : 0 < x₀ * h x x₀ u := by
        have hsq := sq_pos_of_ne_zero hx₀
        rcases eq_or_lt_of_le hu.1 with h0 | h0
        · rw [← h0]
          simpa [h, pow_two] using hsq
        · have ha' := mul_pos h0 hx
          have hb' := mul_nonneg (sub_nonneg.mpr hu.2) hsq.le
          dsimp [h]
          nlinarith
      exact right_ne_zero_of_mul hpos.ne'
    exact axisLoop_ne_center (hne ha) (hne hb) t
  have hh := windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc hc
    (fun u _ => hp u) (fun u _ => hs u) (fun u hu t _ => hn u hu t)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa only [H, h, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero] using hh

/-- Winding about the center when both semiaxes are negative. -/
private lemma axisLoop_winding_negative_axes (c : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    windingNumber (axisLoop c a b) 0 1 c = 1 := by
  have h := axisLoop_winding_congr (c := c) (a₀ := -1) (b₀ := -1)
    (by simpa using neg_pos.mpr ha) (by simpa using neg_pos.mpr hb)
  have he : axisLoop c (-1) (-1) = fun t => (-1 : ℂ) * circularLoop 0 1 t + c := by
    funext t
    apply Complex.ext <;> simp [axisLoop_re, axisLoop_im, add_comm]
  rw [h, he]
  have ht := windingNumber_translate (γ := fun t => (-1 : ℂ) * circularLoop 0 1 t)
    (a := 0) (b := 1) (z₀ := 0) (c : ℂ)
  have hm := windingNumber_const_mul (γ := circularLoop 0 1) (a := 0) (b := 1) (z₀ := 0)
    (by norm_num : (-1 : ℂ) ≠ 0)
  rw [zero_add] at ht
  rw [mul_zero] at hm
  rw [ht, hm, windingNumber_circularLoop (r := 1) (c := 0) zero_le_one (by norm_num)]
  exact windingNumber_circleMap_center_eq_one one_ne_zero

/-- Winding about the center for positive horizontal and negative vertical semiaxes. -/
private lemma axisLoop_winding_positive_negative (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    windingNumber (axisLoop c a b) 0 1 c = -1 := by
  have h := axisLoop_winding_congr (c := c) (a₀ := 1) (b₀ := -1)
    (by simpa using ha) (by simpa using neg_pos.mpr hb)
  have he : axisLoop c 1 (-1) = circleMap (c : ℂ) 1 ∘ fun t => -(2 * π) * t + 0 := by
    funext t
    have heq : -(2 * π) * t + 0 = -(2 * π * t) := by ring
    simp only [Function.comp_def, heq]
    apply Complex.ext
    · rw [axisLoop_re]
      simp only [one_mul, circularLoop, circleMap, ofReal_zero, zero_add, ofReal_one,
        neg_re, add_re, ofReal_re, ofReal_neg, neg_mul, Complex.exp_re,
        Complex.mul_re, Complex.mul_im, I_re, I_im, mul_zero, mul_one]
      simp [Real.cos_neg]
    · rw [axisLoop_im]
      simp [circularLoop, circleMap, Complex.exp_im, Complex.mul_im, Complex.mul_re,
        Real.sin_neg]
  rw [h, he]
  have hC : ContDiff ℝ 1 (circleMap (c : ℂ) 1) := contDiff_circleMap _ _
  rw [windingNumber_comp_mul_add
      (fun u _ => hC.differentiable (by norm_num) u)
      (hC.continuous_deriv le_rfl).continuousOn (fun u _ h => by
        have hh := Metric.mem_sphere.mp (circleMap_mem_sphere (c : ℂ)
          (show (0 : ℝ) ≤ 1 by norm_num) u)
        rw [h, dist_self] at hh
        norm_num at hh)]
  rw [windingNumber_circleMap_center one_ne_zero]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- Affine reparametrization of an ellipse on a general interval. -/
private def rescaledAxisLoop (l u c a b : ℝ) (t : ℝ) : ℂ :=
  axisLoop c a b ((t - l) / (u - l))

/-- Smoothness after affine reparametrization. -/
private lemma contDiff_rescaledAxisLoop (l u c a b : ℝ) :
    ContDiff ℝ 1 (rescaledAxisLoop l u c a b) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => (t - l) / (u - l)) := by fun_prop
  exact (contDiff_axisLoop _ _ _).comp h

/-- Value of the rescaled ellipse at the left endpoint. -/
private lemma rescaledAxisLoop_left (l u c a b : ℝ) :
    rescaledAxisLoop l u c a b l = (c + a : ℝ) := by
  simpa only [rescaledAxisLoop, sub_self, zero_div] using axisLoop_zero c a b

/-- Value of the rescaled ellipse at the right endpoint. -/
private lemma rescaledAxisLoop_right {l u : ℝ} (h : l < u) (c a b : ℝ) :
    rescaledAxisLoop l u c a b u = (c + a : ℝ) := by
  rw [rescaledAxisLoop, div_self (sub_ne_zero.mpr h.ne'), ← axisLoop_closed, axisLoop_zero]

/-- Rescaling time preserves the winding about the center. -/
private lemma rescaledAxisLoop_winding {l u c a b : ℝ} (h : l < u)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    windingNumber (rescaledAxisLoop l u c a b) l u c = windingNumber (axisLoop c a b) 0 1 c := by
  let k := (u - l)⁻¹
  have hne : u - l ≠ 0 := sub_ne_zero.mpr h.ne'
  have he : rescaledAxisLoop l u c a b = axisLoop c a b ∘ fun t => k * t + -(k * l) := by
    funext t
    change axisLoop c a b ((t - l) / (u - l)) = axisLoop c a b (k * t + -(k * l))
    congr 1
    dsimp [k]
    rw [div_eq_mul_inv]
    ring
  have h₀ : k * l + -(k * l) = 0 := add_neg_cancel _
  have h₁ : k * u + -(k * l) = 1 := by dsimp [k]; field_simp; ring
  rw [he, windingNumber_comp_mul_add
      (fun t _ => (contDiff_axisLoop c a b).differentiable (by norm_num) t)
      ((contDiff_axisLoop c a b).continuous_deriv le_rfl).continuousOn
      (fun t _ => axisLoop_ne_center ha hb t), h₀, h₁]

/-- Simplicity of a loop agreeing with a rescaled ellipse. -/
private lemma simple_of_eq_rescaledAxisLoop {γ : ℝ → ℂ} {l u c a b : ℝ} (h : l < u)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : EqOn γ (rescaledAxisLoop l u c a b) (Icc l u)) :
    IsSimpleClosedContour γ l u := by
  have hC : ContDiffOn ℝ 1 γ (uIcc l u) :=
    ((contDiffOn_congr (fun w hw => he (by simpa only [uIcc_of_le h.le] using hw))).mpr
      (contDiff_rescaledAxisLoop l u c a b).contDiffOn)
  refine ⟨h, .of_contDiffOn hC, ?_, ?_⟩
  · rw [he (left_mem_Icc.mpr h.le), he (right_mem_Icc.mpr h.le),
      rescaledAxisLoop_left, rescaledAxisLoop_right h]
  · intro s hs t ht hh
    have hpos : 0 < u - l := sub_pos.mpr h
    have hmap (v : ℝ) (hv : v ∈ Ico l u) : (v - l) / (u - l) ∈ Ico 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hv.1) hpos.le, (div_lt_one hpos).mpr (by linarith [hv.2])⟩
    rw [he (Ico_subset_Icc_self hs), he (Ico_subset_Icc_self ht)] at hh
    have hst := axisLoop_injOn ha hb (hmap s hs) (hmap t ht) hh
    have heq := (div_left_inj₀ hpos.ne').mp hst
    linarith

/-- Coordinate bounds for points of an elliptical lobe. -/
private lemma axisLoop_bounds_of_mem_lobe {γ : ℝ → ℂ} {l u c a b : ℝ} (h : l ≤ u)
    (he : EqOn γ (rescaledAxisLoop l u c a b) (Icc l u)) {w : ℂ}
    (hw : w ∈ γ '' Icc l u ∪ contourInterior γ l u) :
    w.re ∈ Icc (c - |a|) (c + |a|) ∧ |w.im| ≤ |b| := by
  let K := Complex.re ⁻¹' Icc (c - |a|) (c + |a|) ∩ Complex.im ⁻¹' Icc (-|b|) |b|
  have hcl : IsClosed K := (isClosed_Icc.preimage continuous_re).inter
    (isClosed_Icc.preimage continuous_im)
  have hc : Convex ℝ K := ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hK : γ '' Icc l u ⊆ K := by
    rintro w ⟨t, ht, rfl⟩
    rw [he ht]
    change axisLoop c a b ((t - l) / (u - l)) ∈ K
    have hr := abs_le.mp (axisLoop_re_bound c a b ((t - l) / (u - l)))
    refine ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    exact abs_le.mp (axisLoop_im_bound c a b ((t - l) / (u - l)))
  have ht : w ∈ K := by
    rcases hw with ht | ht
    · exact hK ht
    · have hne : (γ '' Icc l u).Nonempty := ⟨γ l, mem_image_of_mem _ (left_mem_Icc.mpr h)⟩
      exact closedConvexHull_min hK hc hcl (filledHull_subset_closedConvexHull hne ht.1)
  exact ⟨ht.1, abs_le.mpr ht.2⟩

/-- The center is interior to a lobe parametrized by a rescaled ellipse. -/
private lemma center_mem_interior_of_eq_rescaledAxisLoop {γ : ℝ → ℂ} {l u c a b : ℝ}
    (h : l < u) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : EqOn γ (rescaledAxisLoop l u c a b) (Icc l u))
    (hw : windingNumber (axisLoop c a b) 0 1 c ≠ 0) :
    (c : ℂ) ∈ contourInterior γ l u ∧
      windingNumber γ l u c = windingNumber (axisLoop c a b) 0 1 c := by
  have hs := simple_of_eq_rescaledAxisLoop h ha hb he
  have heq : windingNumber γ l u c = windingNumber (axisLoop c a b) 0 1 c := by
    rw [← rescaledAxisLoop_winding (c := c) h ha hb]
    apply windingNumber_congr_curve
    intro t ht
    exact he (Ioo_subset_Icc_self (by simpa only [uIoo_of_lt h] using ht))
  refine ⟨?_, heq⟩
  have hn : (c : ℂ) ∉ γ '' Icc l u := by
    rintro ⟨t, ht, ht'⟩
    rw [he ht] at ht'
    exact axisLoop_ne_center ha hb _ ht'
  by_contra ht
  have hext : (c : ℂ) ∈ contourExterior γ l u := fun hmem => ht ⟨hmem, hn⟩
  exact hw (heq.symm.trans (windingNumber_eq_zero_of_mem_contourExterior h.le
    hs.2.1 hs.2.2.1 hext))

/-- Choose lobe widths satisfying the second-kind contour constraints. -/
private lemma exists_q_lobe_widths {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    ∃ r d : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < d ∧
      ∀ w : ℂ, w.re ≤ 1 + r → |w.im| ≤ d → z - w ∈ slitPlane := by
  by_cases hi : z.im = 0
  · have hre : 1 < z.re := by
      have := (mem_slitPlane_iff.mp hz).resolve_right (by simp [hi])
      simpa only [sub_re, one_re, sub_pos] using this
    let r := min 1 ((z.re - 1) / 2)
    have hpos : 0 < r := lt_min (by norm_num) (by linarith)
    refine ⟨r, 1, hpos, min_le_left _ _, zero_lt_one, fun w hw _ => Or.inl ?_⟩
    have hr : r ≤ (z.re - 1) / 2 := min_le_right _ _
    simp only [sub_re]
    linarith
  · refine ⟨1, |z.im| / 2, zero_lt_one, le_rfl, by positivity, fun w _ hw => Or.inr ?_⟩
    intro he
    have heq : z.im = w.im := sub_eq_zero.mp (by simpa only [sub_im] using he)
    have hp := abs_pos.mpr hi
    rw [← heq] at hw
    linarith

end SchlafliGeometry

open SchlafliGeometry

/-- The Olver Q-loop traverses a positive right lobe and then a negative left lobe.
The logarithms of `1-t`, `1+t`, and `z-t` start with their principal values at
an interior real base point. Olver, Theorem 13.2. -/
structure SchlafliQOppositeLobes (z : ℂ) where
  /-- The parametrized complex contour. -/
  curve : ℝ → ℂ
  /-- The real base point at which the contour and its logarithms are normalized. -/
  base : ℝ
  /-- The right lobe is simple and closed on the first half of the parameter interval. -/
  right_simple : IsSimpleClosedContour curve 0 (1 / 2)
  /-- The left lobe is simple and closed on the second half of the parameter interval. -/
  left_simple : IsSimpleClosedContour curve (1 / 2) 1
  /-- The point one lies inside the corresponding contour lobe. -/
  one_inside : (1 : ℂ) ∈ contourInterior curve 0 (1 / 2)
  /-- The point minus one lies inside the left lobe. -/
  minus_one_inside : (-1 : ℂ) ∈ contourInterior curve (1 / 2) 1
  /-- The right lobe has positive orientation. -/
  right_positive : IsPositivelyOriented curve 0 (1 / 2)
  /-- The winding number of the left lobe is minus one throughout its interior. -/
  left_negative : ∀ t ∈ contourInterior curve (1 / 2) 1,
    TauCeti.Contour.windingNumber curve (1 / 2) 1 t = -1
  /-- The right lobe and its interior keep `t+1` and `z-t` in the principal slit plane. -/
  right_branch : curve '' Icc 0 (1 / 2) ∪ contourInterior curve 0 (1 / 2) ⊆
    {t : ℂ | t + 1 ∈ slitPlane ∧ z - t ∈ slitPlane}
  /-- The left lobe and its interior keep `1-t` and `z-t` in the principal slit plane. -/
  left_branch : curve '' Icc (1 / 2) 1 ∪ contourInterior curve (1 / 2) 1 ⊆
    {t : ℂ | 1 - t ∈ slitPlane ∧ z - t ∈ slitPlane}
  /-- The contour starts at the specified real base point. -/
  curve_zero : curve 0 = (base : ℂ)
  /-- The real base point lies strictly between the two branch points. -/
  base_mem : base ∈ Ioo (-1) 1
  /-- The lifted logarithm of `1-curve(t)` along the Q-contour. -/
  logarithmRight : ℝ → ℂ
  /-- The lifted logarithm of `curve(t)+1` along the Q-contour. -/
  logarithmLeft : ℝ → ℂ
  /-- The lifted logarithm of `z-curve(t)` along the contour. -/
  logarithmArgument : ℝ → ℂ
  /-- The right logarithm lifts the nonvanishing factor `1-curve(t)`. -/
  liftRight : IsLogarithmicLiftOn (fun t => 1 - curve t) (Icc 0 1) logarithmRight
  /-- The left logarithm lifts the nonvanishing factor `curve(t)+1`. -/
  liftLeft : IsLogarithmicLiftOn (fun t => curve t + 1) (Icc 0 1) logarithmLeft
  /-- The argument logarithm lifts the nonvanishing factor `z-curve(t)`. -/
  liftArgument : IsLogarithmicLiftOn (fun t => z - curve t) (Icc 0 1) logarithmArgument
  /-- The right logarithm starts with its principal value. -/
  logarithmRight_zero : logarithmRight 0 = log (1 - curve 0)
  /-- The left logarithm starts with its principal value. -/
  logarithmLeft_zero : logarithmLeft 0 = log (curve 0 + 1)
  /-- The initial argument-factor logarithm is its principal value. -/
  logarithmArgument_zero : logarithmArgument 0 = log (z - curve 0)

/-- The source Q-loop geometry and lifted branches exist throughout the principal cut.
Olver, Chapter 5, Theorem 13.2, pp. 177–178. -/
theorem nonempty_schlafliQOppositeLobes {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    Nonempty (SchlafliQOppositeLobes z) := by
  obtain ⟨r, d, hr, hr₁, hd, hcut⟩ := exists_q_lobe_widths hz
  let ℓ := 2 - r
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  let R := rescaledAxisLoop 0 (1 / 2) 1 (-r) (-d)
  let L := rescaledAxisLoop (1 / 2) 1 (-1) ℓ (-d)
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hc' : (1 / 2 : ℝ) < 1 := by norm_num
  have hmid : R (1 / 2) = L (1 / 2) := by
    change rescaledAxisLoop 0 (1 / 2) 1 (-r) (-d) (1 / 2) = _
    rw [rescaledAxisLoop_right hc, show L (1 / 2) = ((-1 + ℓ : ℝ) : ℂ) from
      rescaledAxisLoop_left _ _ _ _ _]
    congr 1
    dsimp [ℓ]
    ring
  let γ := (Iic (1 / 2 : ℝ)).piecewise R L
  have hRc : Continuous R := (contDiff_rescaledAxisLoop _ _ _ _ _).continuous
  have hLc : Continuous L := (contDiff_rescaledAxisLoop _ _ _ _ _).continuous
  have hγ : Continuous γ := hRc.piecewise (fun t ht => by
    have ht' : t = (1 / 2 : ℝ) := by simpa only [frontier_Iic, mem_singleton_iff] using ht
    simpa only [ht'] using hmid) hLc
  have heR : EqOn γ R (Icc 0 (1 / 2)) := fun _ h =>
    piecewise_eq_of_mem (Iic (1 / 2 : ℝ)) R L h.2
  have heL : EqOn γ L (Icc (1 / 2) 1) := by
    intro t ht
    by_cases h : t ≤ 1 / 2
    · have he := le_antisymm h ht.1
      rw [he]
      exact (piecewise_eq_of_mem (Iic (1 / 2 : ℝ)) R L (by simp)).trans hmid
    · exact piecewise_eq_of_notMem (Iic (1 / 2 : ℝ)) R L h
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr.ne'
  have hnd : -d ≠ 0 := neg_ne_zero.mpr hd.ne'
  have hsR := simple_of_eq_rescaledAxisLoop hc hnr hnd heR
  have hsL := simple_of_eq_rescaledAxisLoop hc' hℓ.ne' hnd heL
  have hwR := axisLoop_winding_negative_axes 1 (neg_lt_zero.mpr hr) (neg_lt_zero.mpr hd)
  have hwL := axisLoop_winding_positive_negative (-1) hℓ (neg_lt_zero.mpr hd)
  obtain ⟨hOne, hwr⟩ := center_mem_interior_of_eq_rescaledAxisLoop hc hnr hnd heR
    (by rw [hwR]; norm_num)
  obtain ⟨hMinus, hwl⟩ := center_mem_interior_of_eq_rescaledAxisLoop hc' hℓ.ne' hnd heL
    (by rw [hwL]; norm_num)
  simp only [Complex.ofReal_one, Complex.ofReal_neg] at hOne hMinus
  rw [hwR, Complex.ofReal_one] at hwr
  rw [hwL, Complex.ofReal_neg, Complex.ofReal_one] at hwl
  have hpos : IsPositivelyOriented γ 0 (1 / 2) := by
    rcases hsR.windingNumber_eq_one_or_neg_one with h | h
    · exact h
    · have e := h 1 hOne
      rw [hwr] at e
      norm_num at e
  have hneg : ∀ w ∈ contourInterior γ (1 / 2) 1, windingNumber γ (1 / 2) 1 w = -1 := by
    rcases hsL.windingNumber_eq_one_or_neg_one with h | h
    · have e := h (-1) hMinus
      rw [hwl] at e
      norm_num at e
    · exact h
  have hRbounds (t : ℝ) : (R t).re ∈ Icc (1 - r) (1 + r) ∧ |(R t).im| ≤ d := by
    change (axisLoop 1 (-r) (-d) ((t - 0) / (1 / 2 - 0))).re ∈ Icc (1 - r) (1 + r) ∧ _
    have h := abs_le.mp (axisLoop_re_bound 1 (-r) (-d) ((t - 0) / (1 / 2 - 0)))
    rw [abs_neg, abs_of_pos hr] at h
    have h' := axisLoop_im_bound 1 (-r) (-d) ((t - 0) / (1 / 2 - 0))
    rw [abs_neg, abs_of_pos hd] at h'
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h'⟩
  have hLbounds (t : ℝ) : (L t).re ≤ 1 - r ∧ |(L t).im| ≤ d := by
    have h := (abs_le.mp (axisLoop_re_bound (-1) ℓ (-d) ((t - 1 / 2) / (1 - 1 / 2)))).2
    rw [abs_of_pos hℓ] at h
    have h' := axisLoop_im_bound (-1) ℓ (-d) ((t - 1 / 2) / (1 - 1 / 2))
    rw [abs_neg, abs_of_pos hd] at h'
    change (axisLoop (-1) ℓ (-d) ((t - 1 / 2) / (1 - 1 / 2))).re ≤ 1 - r ∧ _
    exact ⟨by dsimp [ℓ] at h; linarith, h'⟩
  have hRbranch : γ '' Icc 0 (1 / 2) ∪ contourInterior γ 0 (1 / 2) ⊆
      {t : ℂ | t + 1 ∈ slitPlane ∧ z - t ∈ slitPlane} := by
    intro w hw
    obtain ⟨hre, him⟩ := axisLoop_bounds_of_mem_lobe hc.le heR hw
    simp only [abs_neg, abs_of_pos hr, abs_of_pos hd] at hre him
    refine ⟨Or.inl ?_, hcut _ hre.2 him⟩
    simp only [add_re, one_re]
    linarith [hre.1]
  have hLbranch : γ '' Icc (1 / 2) 1 ∪ contourInterior γ (1 / 2) 1 ⊆
      {t : ℂ | 1 - t ∈ slitPlane ∧ z - t ∈ slitPlane} := by
    intro w hw
    obtain ⟨hre, him⟩ := axisLoop_bounds_of_mem_lobe hc'.le heL hw
    simp only [abs_neg, abs_of_pos hℓ, abs_of_pos hd] at hre him
    have h : w.re ≤ 1 - r := by dsimp [ℓ] at hre; linarith [hre.2]
    refine ⟨Or.inl ?_, hcut _ (by linarith) him⟩
    simp only [sub_re, one_re]
    linarith
  have hγR (t : ℝ) (ht : t ∈ Iic (1 / 2 : ℝ)) : γ t = R t :=
    piecewise_eq_of_mem (Iic (1 / 2 : ℝ)) R L ht
  have hγL (t : ℝ) (ht : t ∉ Iic (1 / 2 : ℝ)) : γ t = L t :=
    piecewise_eq_of_notMem (Iic (1 / 2 : ℝ)) R L ht
  have hneR (t : ℝ) : 1 - γ t ≠ 0 := by
    by_cases ht : t ∈ Iic (1 / 2 : ℝ)
    · rw [hγR t ht]
      exact sub_ne_zero.mpr (axisLoop_ne_center hnr hnd _).symm
    · rw [hγL t ht]
      intro he
      have h := congrArg Complex.re (sub_eq_zero.mp he)
      simp only [one_re] at h
      linarith [(hLbounds t).1]
  have hneL (t : ℝ) : γ t + 1 ≠ 0 := by
    by_cases ht : t ∈ Iic (1 / 2 : ℝ)
    · rw [hγR t ht]
      intro he
      have h := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at h
      linarith [(hRbounds t).1.1]
    · rw [hγL t ht]
      intro he
      have h := axisLoop_ne_center hℓ.ne' hnd ((t - 1 / 2) / (1 - 1 / 2)) (c := -1)
      apply h
      change L t = ((-1 : ℝ) : ℂ)
      push_cast
      linear_combination he
  have hneZ (t : ℝ) : z - γ t ≠ 0 := by
    by_cases ht : t ∈ Iic (1 / 2 : ℝ)
    · rw [hγR t ht]
      exact slitPlane_ne_zero (hcut _ (hRbounds t).1.2 (hRbounds t).2)
    · rw [hγL t ht]
      exact slitPlane_ne_zero (hcut _ (by linarith [(hLbounds t).1]) (hLbounds t).2)
  obtain ⟨F, hF, hF₀⟩ := exists_normalized_logarithmicLift (continuous_const.sub hγ) hneR
  obtain ⟨G, hG, hG₀⟩ := exists_normalized_logarithmicLift (hγ.add continuous_const) hneL
  obtain ⟨H, hH, hH₀⟩ := exists_normalized_logarithmicLift (continuous_const.sub hγ) hneZ
  let base : ℝ := 1 - r
  have hbase : γ 0 = (base : ℂ) := by
    rw [heR (left_mem_Icc.mpr hc.le)]
    exact rescaledAxisLoop_left _ _ _ _ _
  have hb : base ∈ Ioo (-1) 1 := by
    constructor <;> dsimp [base] <;> linarith
  exact ⟨⟨γ, base, hsR, hsL, hOne, hMinus, hpos, hneg, hRbranch, hLbranch, hbase, hb,
    F, G, H, hF, hG, hH, hF₀, hG₀, hH₀⟩⟩

end DLMF.Legendre
