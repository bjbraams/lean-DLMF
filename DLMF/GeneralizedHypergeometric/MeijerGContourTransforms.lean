/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG

import DLMF.GeneralizedHypergeometric.MeijerGContourClosure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Changes of variable in Meijer G contour integrals

The kernel identities for parameter shifts and inversion extend to the completed
contour integrals. The transformed paths have the prescribed affine tails, and
their limiting windings give the transformed pole separation certificates.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric

open MeijerGContour

/-- Translation of both endpoints shifts the segment integrand. -/
private theorem segmentIntegral_translate (f : ℂ → ℂ) (u v μ : ℂ) :
    DLMF.Core.segmentIntegral (fun z => f (z - μ)) (u + μ) (v + μ) =
      DLMF.Core.segmentIntegral f u v := by
  simp only [DLMF.Core.segmentIntegral_def, add_sub_add_right_eq_sub]
  have h (t : ℝ) : u + μ + (t : ℂ) * (v - u) - μ = u + (t : ℂ) * (v - u) := by ring
  simp only [h]

/-- Translation adds the respective real and imaginary displacements to the point. -/
private theorem point_translate (r y : ℝ) (μ : ℂ) :
    point (r + μ.re) (y + μ.im) = point r y + μ := by
  apply Complex.ext <;> simp

/-- Translation shifts the return path and closing abscissa together. -/
private theorem returnIntegral_translate (f : ℂ → ℂ) (u v μ : ℂ) (r : ℝ) :
    returnIntegral (fun z => f (z - μ)) (u + μ) (v + μ) r =
      returnIntegral f u v (r - μ.re) := by
  have H (s : ℂ) : point r (s + μ).im = point (r - μ.re) s.im + μ := by
    rw [add_im, ← point_translate, sub_add_cancel]
  rw [returnIntegral, H, H, segmentIntegral_translate, segmentIntegral_translate,
    segmentIntegral_translate]
  rfl

/-- The contour translated by a fixed complex displacement. -/
private def translateContour (L : MeijerGContour) (μ : ℂ) : MeijerGContour where
  path t := L.path t + μ
  smooth := L.smooth.add contDiff_const
  kind := L.kind

/-- Translation preserves the affine tail geometry. -/
private theorem geometry_translateContour (L : MeijerGContour) (μ : ℂ)
    (hL : L.Geometry) : (translateContour L μ).Geometry := by
  obtain ⟨U, hU, u, v, hg⟩ := hL
  refine ⟨U, hU, u + μ, v + μ, ?_⟩
  cases hk : L.kind <;> simp only [translateContour, hk] at hg ⊢
  all_goals
    exact ⟨fun t ht => by rw [hg.1 t ht]; ring, fun t ht => by rw [hg.2 t ht]; ring⟩

/-- Vertical truncations eventually bracket a fixed height. -/
private theorem eventually_vertical_brackets (L : MeijerGContour) (hL : L.Geometry)
    (hk : L.kind = .vertical) (q : ℂ) :
    ∀ᶠ R : ℝ in atTop, (L.path (-R)).im < q.im ∧ q.im < (L.path R).im := by
  obtain ⟨U, _, u, v, hg⟩ := hL
  rw [hk] at hg
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (u.im - q.im),
    eventually_gt_atTop (q.im - v.im)] with R hR h₁ h₂
  rw [hg.1 (-R) (neg_le_neg hR), hg.2 R hR]
  simp only [add_im, mul_im, I_re, I_im, ofReal_im, ofReal_re, zero_mul, one_mul, zero_add]
  exact ⟨by linarith, by linarith⟩

/-- Translated winding agrees eventually with winding about the translated-back pole. -/
private theorem eventually_winding_translateContour (L : MeijerGContour) (hL : L.Geometry)
    (q μ : ℂ) :
    (fun R : ℝ => (translateContour L μ).winding (q + μ) R) =ᶠ[atTop]
      fun R => L.winding q R := by
  let L' := translateContour L μ
  have hpath (t : ℝ) : L'.path t = L.path t + μ := rfl
  have hderiv (t : ℝ) : deriv L'.path t = deriv L.path t := deriv_add_const μ
  have he (t : ℝ) : deriv L'.path t * (L'.path t - (q + μ))⁻¹ =
      deriv L.path t * (L.path t - q)⁻¹ := by
    rw [hpath, hderiv, add_sub_add_right_eq_sub]
  have hκ : (fun z : ℂ => (z - (q + μ))⁻¹) = fun z => ((z - μ) - q)⁻¹ := by
    funext z
    congr 1
    ring
  by_cases hk : L.kind = .vertical
  · have hk' : L'.kind = .vertical := hk
    filter_upwards [eventually_vertical_brackets L hL hk q,
      eventually_gt_atTop q.re, eventually_gt_atTop (q.re + μ.re)] with R hR hr hr'
    change L'.winding (q + μ) R = L.winding q R
    rw [winding_eq_vertical_integral hk', winding_eq_vertical_integral hk,
      intervalIntegral.integral_congr (fun t _ => he t), hpath, hpath, hκ,
      returnIntegral_translate (fun z => (z - q)⁻¹) _ _ μ R,
      returnIntegral_eq_of_to_right hR.2 hR.1 hr (by linarith)]
  · have hk' : L'.kind ≠ .vertical := hk
    refine Eventually.of_forall fun R => ?_
    change L'.winding (q + μ) R = L.winding q R
    rw [winding_eq_rightLoop_integral hk', winding_eq_rightLoop_integral hk,
      intervalIntegral.integral_congr (fun t _ => he t), hpath, hpath, hκ,
      segmentIntegral_translate (fun z => (z - q)⁻¹) _ _ μ]

/-- Shifting the parameters and contour together preserves admissibility. -/
private theorem admissible_translateContour {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (μ : ℂ) : (translateContour L μ).Admissible (P.shift μ) := by
  refine ⟨hL.1.shift μ, geometry_translateContour L μ hL.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro b hb k t h
    simp only [MeijerGParameters.shift, ← List.map_take, List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    apply hL.2.2.1.1 b hb k t
    change L.path t + μ = b + μ + k at h
    linear_combination h
  · intro a ha k t h
    simp only [MeijerGParameters.shift, ← List.map_take, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    apply hL.2.2.1.2 a ha k t
    change L.path t + μ = a + μ - 1 - k at h
    linear_combination h
  · intro b hb k
    simp only [MeijerGParameters.shift, ← List.map_take, List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    have H := hL.2.2.2.1 b hb k
    change Tendsto (fun R => (translateContour L μ).winding (b + μ + k) R) atTop
      (𝓝 (if L.kind = .leftLoop then 0 else -1))
    rw [show b + μ + (k : ℂ) = b + k + μ by ring]
    exact H.congr' (eventually_winding_translateContour L hL.2.1 (b + k) μ).symm
  · intro a ha k
    simp only [MeijerGParameters.shift, ← List.map_take, List.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    have H := hL.2.2.2.2 a ha k
    change Tendsto (fun R => (translateContour L μ).winding (a + μ - 1 - k) R) atTop
      (𝓝 (if L.kind = .leftLoop then 1 else 0))
    rw [show a + μ - 1 - (k : ℂ) = a - 1 - k + μ by ring]
    exact H.congr' (eventually_winding_translateContour L hL.2.1 (a - 1 - k) μ).symm

/-- Translating the integration path by the common parameter shift gives the shifted value. -/
theorem meijerGHasValueLog_shift {P : MeijerGParameters} (μ : ℂ) {w v : ℂ}
    (h : MeijerGHasValueLog P w v) : MeijerGHasValueLog (P.shift μ) w (exp (μ * w) * v) := by
  obtain ⟨L, hL, hw, hi, rfl⟩ := h
  let L' := translateContour L μ
  have hm : (P.shift μ).m = P.m := rfl
  have hn : (P.shift μ).n = P.n := rfl
  have hR : MeijerGContourRegion (P.shift μ) L'.kind w := by
    cases hk : L.kind <;>
      simpa only [L', translateContour, hk, MeijerGContourRegion, MeijerGParameters.shift_p,
        MeijerGParameters.shift_q, hm, hn] using hw
  have he : (fun t : ℝ => deriv L'.path t * meijerGKernelLog (P.shift μ) w (L'.path t)) =
      fun t => exp (μ * w) * (deriv L.path t * meijerGKernelLog P w (L.path t)) := by
    funext t
    have hd : deriv L'.path t = deriv L.path t := deriv_add_const μ
    have hp : L'.path t = L.path t + μ := rfl
    rw [hd, hp, meijerGKernelLog_shift_add]
    ring
  refine ⟨L', admissible_translateContour hL μ, hR, he ▸ hi.const_mul _, ?_⟩
  rw [he, integral_const_mul]
  ring

/-- Reversing a segment changes the sign of its integral. -/
private theorem segmentIntegral_symm (f : ℂ → ℂ) (u v : ℂ) :
    DLMF.Core.segmentIntegral f v u = -DLMF.Core.segmentIntegral f u v := by
  have h (t : ℝ) : v + (t : ℂ) * (u - v) = u + ((1 - t : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  simp only [DLMF.Core.segmentIntegral_def, h,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => f (u + (t : ℂ) * (v - u))),
    sub_self, sub_zero, ← neg_mul, neg_sub]

/-- Reflection of a segment introduces the sign of the differential. -/
private theorem segmentIntegral_reflect (f : ℂ → ℂ) (u v : ℂ) :
    DLMF.Core.segmentIntegral (fun z => -f (-z)) (-u) (-v) =
      DLMF.Core.segmentIntegral f u v := by
  have hd : -v - -u = -(v - u) := by ring
  have he (t : ℝ) : -(-u + (t : ℂ) * -(v - u)) = u + (t : ℂ) * (v - u) := by ring
  simp only [DLMF.Core.segmentIntegral_def, he, hd, intervalIntegral.integral_neg, neg_mul_neg]

/-- Reflection converts the return integral to the reflected integrand. -/
private theorem returnIntegral_reflect (f : ℂ → ℂ) (u v : ℂ) (R : ℝ) :
    returnIntegral (fun z => -f (-z)) (-v) (-u) R = -returnIntegral f u v (-R) := by
  have hp (z : ℂ) : point R (-z).im = -point (-R) z.im := by
    apply Complex.ext <;> simp
  rw [returnIntegral, hp, hp, segmentIntegral_reflect, segmentIntegral_reflect,
    segmentIntegral_reflect, returnIntegral]
  rw [segmentIntegral_symm f (point (-R) v.im) v,
    segmentIntegral_symm f (point (-R) u.im) (point (-R) v.im),
    segmentIntegral_symm f u (point (-R) u.im)]
  ring

/-- Dual contour type exchanging right and left loops and preserving vertical paths. -/
private def reflectKind : MeijerContourKind → MeijerContourKind
  | .vertical => .vertical
  | .rightLoop => .leftLoop
  | .leftLoop => .rightLoop

/-- The negated contour with parameter direction reversed. -/
private def reflectContour (L : MeijerGContour) : MeijerGContour where
  path t := -L.path (-t)
  smooth := (L.smooth.comp contDiff_id.neg).neg
  kind := reflectKind L.kind

/-- The two signs in the reflected path derivative cancel. -/
private theorem deriv_reflectContour (L : MeijerGContour) (t : ℝ) :
    deriv (reflectContour L).path t = deriv L.path (-t) := by
  simp only [reflectContour, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- Reflection gives the prescribed dual tail geometry. -/
private theorem geometry_reflectContour (L : MeijerGContour) (hL : L.Geometry) :
    (reflectContour L).Geometry := by
  obtain ⟨U, hU, u, v, hg⟩ := hL
  refine ⟨U, hU, -v, -u, ?_⟩
  cases hk : L.kind <;> simp only [reflectContour, reflectKind, hk] at hg ⊢
  all_goals exact ⟨fun t ht => by rw [hg.2 (-t) (by linarith)]; push_cast; ring,
    fun t ht => by rw [hg.1 (-t) (neg_le_neg ht)]; push_cast; ring⟩

/-- Reflection relates the two Cauchy integrals at opposite poles. -/
private theorem cauchyIntegral_reflect (L : MeijerGContour) (q : ℂ) (R : ℝ) :
    (∫ t in -R..R, deriv (reflectContour L).path t * ((reflectContour L).path t - -q)⁻¹) =
      -(∫ t in -R..R, deriv L.path t * (L.path t - q)⁻¹) := by
  have h (t : ℝ) : (reflectContour L).path t - -q = -(L.path (-t) - q) := by
    simp [reflectContour]
    ring
  simp only [deriv_reflectContour, h, inv_neg, mul_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg (fun t => deriv L.path t * (L.path t - q)⁻¹), neg_neg]

/-- The reflected winding eventually satisfies the dual winding relation. -/
private theorem eventually_winding_reflectContour (L : MeijerGContour) (hL : L.Geometry)
    (q : ℂ) :
    (fun R : ℝ => (reflectContour L).winding (-q) R) =ᶠ[atTop]
      fun R => if L.kind = .vertical then -L.winding q R - 1 else -L.winding q R := by
  let L' := reflectContour L
  let f (z : ℂ) := (z - q)⁻¹
  have hκ : (fun z : ℂ => (z - -q)⁻¹) = fun z => -f (-z) := by
    funext z
    dsimp only [f]
    rw [← inv_neg]
    congr 1
    ring
  have hp (t : ℝ) : L'.path t = -L.path (-t) := rfl
  by_cases hk : L.kind = .vertical
  · have hk' : L'.kind = .vertical := by simp [L', reflectContour, reflectKind, hk]
    filter_upwards [eventually_vertical_brackets L hL hk q,
      eventually_gt_atTop q.re, eventually_gt_atTop (-q.re)] with R hR hr hr'
    have h := left_returnIntegral_sub_right (q := q) (u := L.path R) (v := L.path (-R))
      (show -R < q.re by linarith) hr hR.2 hR.1
    change L'.winding (-q) R =
      (if L.kind = .vertical then -L.winding q R - 1 else -L.winding q R)
    rw [ite_eq_left hk, winding_eq_vertical_integral hk', winding_eq_vertical_integral hk,
      cauchyIntegral_reflect, hp, hp, neg_neg, hκ, returnIntegral_reflect f]
    dsimp only [f]
    linear_combination -h
  · have hk' : L'.kind ≠ .vertical := by
      cases h : L.kind <;> simp_all [L', reflectContour, reflectKind]
    refine Eventually.of_forall fun R => ?_
    change L'.winding (-q) R =
      (if L.kind = .vertical then -L.winding q R - 1 else -L.winding q R)
    rw [ite_eq_right hk, winding_eq_rightLoop_integral hk', winding_eq_rightLoop_integral hk,
      cauchyIntegral_reflect, hp, hp, neg_neg, hκ, segmentIntegral_reflect f,
      segmentIntegral_symm f (L.path R) (L.path (-R))]
    dsimp only [f]
    ring

/-- Reflection transports the limiting winding constraints. -/
private theorem tendsto_winding_reflectContour {L : MeijerGContour} (hL : L.Geometry) {q κ : ℂ}
    (h : Tendsto (fun R : ℝ => L.winding q R) atTop (𝓝 κ)) :
    Tendsto (fun R : ℝ => (reflectContour L).winding (-q) R) atTop
      (𝓝 (if L.kind = .vertical then -κ - 1 else -κ)) := by
  have he := eventually_winding_reflectContour L hL q
  by_cases hk : L.kind = .vertical
  · simp only [hk, ite_true] at he ⊢
    exact (h.neg.sub_const 1).congr' he.symm
  · simp only [hk, ite_false] at he ⊢
    exact h.neg.congr' he.symm

/-- The reflected contour is admissible for the dual parameters. -/
private theorem admissible_reflectContour {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) : (reflectContour L).Admissible P.dual := by
  refine ⟨hL.1.dual, geometry_reflectContour L hL.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro b hb k t h
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    apply hL.2.2.1.2 a ha k (-t)
    change -L.path (-t) = 1 - a + k at h
    linear_combination -h
  · intro a ha k t h
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    apply hL.2.2.1.1 b hb k (-t)
    change -L.path (-t) = 1 - b - 1 - k at h
    linear_combination -h
  · intro b hb k
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have H := tendsto_winding_reflectContour hL.2.1 (hL.2.2.2.2 a ha k)
    rw [show 1 - a + (k : ℂ) = -(a - 1 - k) by ring]
    cases hk : L.kind <;> simpa [reflectContour, reflectKind, hk] using H
  · intro a ha k
    simp only [MeijerGParameters.dual, ← List.map_take, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have H := tendsto_winding_reflectContour hL.2.1 (hL.2.2.2.1 b hb k)
    rw [show 1 - b - 1 - (k : ℂ) = -(b + k) by ring]
    cases hk : L.kind <;> simpa [reflectContour, reflectKind, hk] using H

/-- Negating the logarithmic argument transports the convergence region to the dual contour. -/
private theorem region_reflectContour {P : MeijerGParameters} {L : MeijerGContour} {w : ℂ}
    (hw : MeijerGContourRegion P L.kind (-w)) :
    MeijerGContourRegion P.dual (reflectContour L).kind w := by
  have hm : P.dual.m = P.n := rfl
  have hn : P.dual.n = P.m := rfl
  cases hk : L.kind
  · simp only [hk, reflectContour, reflectKind, MeijerGContourRegion, MeijerGParameters.dual_p,
      MeijerGParameters.dual_q, hm, hn, neg_im, abs_neg] at hw ⊢
    exact ⟨by omega, by convert hw.2 using 1; ring⟩
  · simp only [hk, reflectContour, reflectKind, MeijerGContourRegion, MeijerGParameters.dual_p,
      MeijerGParameters.dual_q, neg_re, neg_lt_zero] at hw ⊢
    exact hw.imp_right fun h => ⟨h.1.symm, by omega, h.2.2⟩
  · simp only [hk, reflectContour, reflectKind, MeijerGContourRegion, MeijerGParameters.dual_p,
      MeijerGParameters.dual_q, neg_re, neg_pos] at hw ⊢
    exact hw.imp_right fun h => ⟨h.1.symm, by omega, h.2.2⟩

/-- Reflecting the contour and reversing its orientation gives the inverted Meijer G value. -/
theorem meijerGHasValueLog_dual {P : MeijerGParameters} {w v : ℂ}
    (h : MeijerGHasValueLog P (-w) v) : MeijerGHasValueLog P.dual w v := by
  obtain ⟨L, hL, hw, hi, rfl⟩ := h
  let L' := reflectContour L
  let F (t : ℝ) := deriv L.path t * meijerGKernelLog P (-w) (L.path t)
  have he : (fun t => deriv L'.path t * meijerGKernelLog P.dual w (L'.path t)) = F ∘ Neg.neg := by
    funext t
    rw [deriv_reflectContour L t]
    change deriv L.path (-t) * meijerGKernelLog P.dual w (-L.path (-t)) = F (-t)
    have H := meijerGKernelLog_dual_neg P (-w) (L.path (-t))
    rw [neg_neg] at H
    rw [H]
  have hμ : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    volume.measurePreserving_neg
  refine ⟨L', admissible_reflectContour hL, region_reflectContour hw,
    he ▸ hμ.integrable_comp_of_integrable hi, ?_⟩
  rw [he]
  change (2 * (π : ℂ) * I)⁻¹ * (∫ t : ℝ, F t) =
    (2 * (π : ℂ) * I)⁻¹ * ∫ t : ℝ, F (-t)
  rw [hμ.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding F]

end DLMF.Hypergeometric
