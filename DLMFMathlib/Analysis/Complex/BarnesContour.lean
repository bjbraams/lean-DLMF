/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import DLMFMathlib.Analysis.Complex.SmoothContourSegments
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Path
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Barnes contours with finite deformations and vertical tails

A finite central path is completed by upward vertical tails. Its relative Cauchy
index against a fixed vertical baseline records precisely which Gamma poles were
moved to its left. Unlike a graph contour, this can separate interlaced real pole
families. Sources: Kristensson, *Second Order Differential Equations*, Chapter 5,
§§5.4–5.5, pp. 80–88; Olver, *Asymptotics and Special Functions*, Chapter 8,
§6, pp. 299–302. The integral definition is totalized; application theorems assert
absolute convergence of the two tails separately.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace Complex

/-- The relative Cauchy index of the central path and the oppositely oriented
vertical closing segment. Equal endpoints make their union a closed cycle. -/
def barnesRelativeIndex (γ : ℝ → ℂ) (σ T : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * I)) *
    ((∫ t in (0 : ℝ)..1, (γ t - z)⁻¹ * deriv γ t) -
      ∫ t in -T..T, ((σ : ℂ) + I * t - z)⁻¹ * I)

/-- The defining Cauchy-integral difference for a Barnes contour index. -/
theorem barnesRelativeIndex_def (γ : ℝ → ℂ) (σ T : ℝ) (z : ℂ) :
    barnesRelativeIndex γ σ T z = (1 / (2 * Real.pi * I)) *
      ((∫ t in (0 : ℝ)..1, (γ t - z)⁻¹ * deriv γ t) -
        ∫ t in -T..T, ((σ : ℂ) + I * t - z)⁻¹ * I) := rfl

/-- A Barnes contour separates the poles `-left i-k` from `right j+k`,
for natural `k`. Relative indices encode the finite deformations from a vertical
baseline lying to the left of all right pole families. -/
structure BarnesContour {m n : ℕ} (left : Fin m → ℂ) (right : Fin n → ℂ) where
  /-- The common real part of the two vertical tails. -/
  baseline : ℝ
  /-- The positive height beyond every horizontal pole line. -/
  height : ℝ
  /-- The finite central path, parametrized on `[0,1]`. -/
  curve : ℝ → ℂ
  /-- The tail endpoints have distinct heights. -/
  height_pos : 0 < height
  /-- All left poles lie between the two tail heights. -/
  left_height : ∀ i, |(left i).im| < height
  /-- All right poles lie between the two tail heights. -/
  right_height : ∀ j, |(right j).im| < height
  /-- The straight baseline is left of every right family. -/
  baseline_lt_right : ∀ j, baseline < (right j).re
  /-- No left pole lies on the comparison baseline. -/
  baseline_ne_left : ∀ i (k : ℕ), baseline ≠ (-left i - k).re
  /-- The central path has the regularity required for its ordinary contour integral. -/
  piecewiseC1 : TauCeti.IsPiecewiseC1On curve 0 1
  /-- The path starts at the lower tail. -/
  lower_endpoint : curve 0 = (baseline : ℂ) - I * height
  /-- The path ends at the upper tail. -/
  upper_endpoint : curve 1 = (baseline : ℂ) + I * height
  /-- Left poles never lie on the central path. -/
  avoids_left : ∀ i (k : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, curve t ≠ -left i - k
  /-- Right poles never lie on the central path. -/
  avoids_right : ∀ j (k : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, curve t ≠ right j + k
  /-- Every left pole to the right of the original baseline is enclosed once positively. -/
  separates_left : ∀ i (k : ℕ),
    barnesRelativeIndex curve baseline height (-left i - k) =
      if baseline < (-left i - k).re then 1 else 0
  /-- No right pole is moved to the left of the contour. -/
  separates_right : ∀ j (k : ℕ),
    barnesRelativeIndex curve baseline height (right j + k) = 0

namespace BarnesContour

/-- Absolute integrability of the two vertical tails and the ordinary central
curve integral. This predicate supplies the convergence meaning of the completed
Barnes integral. -/
def IsIntegrable {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Iio (-C.height)) ∧
    IntervalIntegrable (fun t : ℝ => H (C.curve t) * deriv C.curve t) volume 0 1 ∧
    IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Ioi C.height)

/-- The three explicit integrability requirements for a Barnes contour. -/
theorem isIntegrable_iff {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) :
    C.IsIntegrable H ↔
      IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Iio (-C.height)) ∧
        IntervalIntegrable (fun t : ℝ => H (C.curve t) * deriv C.curve t) volume 0 1 ∧
        IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Ioi C.height) := Iff.rfl

/-- Construct integrable Barnes data from its lower, central and upper pieces.
The contour of Kristensson, Chapter 5, §§5.4–5.5, pp. 80–88. -/
theorem IsIntegrable.mk {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    {C : BarnesContour left right} {H : ℂ → ℂ}
    (hl : IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Iio (-C.height)))
    (hc : IntervalIntegrable (fun t : ℝ => H (C.curve t) * deriv C.curve t) volume 0 1)
    (hu : IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Ioi C.height)) :
    C.IsIntegrable H := ⟨hl, hc, hu⟩

/-- The lower tail of integrable Barnes data is absolutely integrable.
The contour of Kristensson, Chapter 5, §§5.4–5.5, pp. 80–88. -/
theorem IsIntegrable.lower {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    {C : BarnesContour left right} {H : ℂ → ℂ} (h : C.IsIntegrable H) :
    IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Iio (-C.height)) := h.1

/-- The upper tail of integrable Barnes data is absolutely integrable.
The contour of Kristensson, Chapter 5, §§5.4–5.5, pp. 80–88. -/
theorem IsIntegrable.upper {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    {C : BarnesContour left right} {H : ℂ → ℂ} (h : C.IsIntegrable H) :
    IntegrableOn (fun t : ℝ => I * H ((C.baseline : ℂ) + I * t)) (Ioi C.height) := h.2.2


/-- The complete upward Barnes integral: lower vertical tail, central deformation,
and upper vertical tail. Each tail is an actual half-line integral. -/
def integral {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) : ℂ :=
  (∫ t in Iio (-C.height), I * H ((C.baseline : ℂ) + I * t)) +
    (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) +
      ∫ t in Ioi C.height, I * H ((C.baseline : ℂ) + I * t)

/-- The defining three pieces of the completed Barnes integral. -/
theorem integral_def {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) :
    C.integral H =
      (∫ t in Iio (-C.height), I * H ((C.baseline : ℂ) + I * t)) +
        (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) +
          ∫ t in Ioi C.height, I * H ((C.baseline : ℂ) + I * t) := rfl


/-- Truncate the two vertical tails at heights `-T` and `T`, retaining the same
central deformation. The ordinary truncation has `T >= C.height`. -/
def partialIntegral {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) (T : ℝ) : ℂ :=
  (∫ t in -T..(-C.height), I * H ((C.baseline : ℂ) + I * t)) +
    (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) +
      ∫ t in C.height..T, I * H ((C.baseline : ℂ) + I * t)

/-- The three finite intervals in a truncated Barnes integral. -/
theorem partialIntegral_def {m n : ℕ} {left : Fin m → ℂ} {right : Fin n → ℂ}
    (C : BarnesContour left right) (H : ℂ → ℂ) (T : ℝ) :
    C.partialIntegral H T =
      (∫ t in -T..(-C.height), I * H ((C.baseline : ℂ) + I * t)) +
        (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) +
          ∫ t in C.height..T, I * H ((C.baseline : ℂ) + I * t) := rfl


end BarnesContour

open TauCeti.Contour SmoothContourSegment

private def pole_family {m : ℕ} (p : Fin m → ℂ) (e : ℝ) : Set ℂ :=
  ⋃ i, range fun k : ℕ => p i + (e : ℂ) * (k : ℂ)

private theorem pole_family_countable {m : ℕ} (p : Fin m → ℂ) (e : ℝ) :
    (pole_family p e).Countable :=
  countable_iUnion fun _ => countable_range _

private theorem pole_family_finite_re {m : ℕ} (p : Fin m → ℂ) {e : ℝ} (he : |e| = 1) (B : ℝ) :
    (pole_family p e ∩ {z | |z.re| ≤ B}).Finite := by
  rw [pole_family, iUnion_inter]
  apply finite_iUnion
  intro i
  obtain ⟨N, hN⟩ := exists_nat_ge (B + |(p i).re|)
  refine ((finite_le_nat N).image (fun k : ℕ => p i + (e : ℂ) * (k : ℂ))).subset ?_
  rintro z ⟨⟨k, rfl⟩, h⟩
  have hRe : |(p i).re + e * (k : ℝ)| ≤ B := by
    simpa only [mem_ofPred_eq, add_re, mul_re, ofReal_re, ofReal_im, natCast_re, natCast_im,
      zero_mul, sub_zero] using h
  have hk : (k : ℝ) ≤ B + |(p i).re| := by
    calc
      (k : ℝ) = |e * (k : ℝ)| := by
        rw [abs_mul, he, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ = |((p i).re + e * (k : ℝ)) - (p i).re| := by
        rw [add_sub_cancel_left]
      _ ≤ |(p i).re + e * (k : ℝ)| + |(p i).re| := abs_sub _ _
      _ ≤ B + |(p i).re| := add_le_add_left hRe _
  exact ⟨k, by exact_mod_cast hk.trans hN, rfl⟩

private theorem pole_family_im {m : ℕ} {p : Fin m → ℂ} {e : ℝ} {z : ℂ}
    (hz : z ∈ pole_family p e) : ∃ i, z.im = (p i).im := by
  rcases mem_iUnion.mp hz with ⟨i, k, rfl⟩
  exact ⟨i, by simp [mul_im]⟩

private theorem exists_radius_lt_dist_of_finite_re {S : Set ℂ}
    (hS : ∀ B : ℝ, (S ∩ {z | |z.re| ≤ B}).Finite) (p : ℂ) :
    ∃ r > 0, ∀ q ∈ S, q ≠ p → r ≤ dist q p := by
  let V := (S ∩ {z | |z.re| ≤ |p.re| + 1}) \ {p}
  have hV : V.Finite := (hS (|p.re| + 1)).subset sdiff_subset
  have hp : p ∈ Vᶜ := fun h => h.2 rfl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV.isClosed.isOpen_compl p hp
  refine ⟨min r 1, lt_min hr zero_lt_one, fun q hq hne => le_of_not_gt fun hd => ?_⟩
  have hd1 : dist q p < 1 := hd.trans_le (min_le_right _ _)
  have hqRe : |q.re| ≤ |p.re| + 1 := by
    have H := abs_re_le_norm (q - p)
    rw [sub_re, ← dist_eq_norm] at H
    calc
      |q.re| = |(q.re - p.re) + p.re| := by rw [sub_add_cancel]
      _ ≤ |q.re - p.re| + |p.re| := abs_add_le _ _
      _ ≤ 1 + |p.re| := add_le_add_left (H.trans hd1.le) _
      _ = |p.re| + 1 := add_comm _ _
  exact hball (Metric.mem_ball.mpr (hd.trans_le (min_le_left _ _))) ⟨⟨hq, hqRe⟩, hne⟩

private theorem notMem_segment_of_re {a b q : ℂ} (hab : b.re = a.re) (hq : q.re ≠ a.re) :
    q ∉ segment ℝ a b := by
  rw [segment_eq_image']
  rintro ⟨t, -, rfl⟩
  exact hq (by simp [hab])

private theorem notMem_segment_of_im {a b q : ℂ} (hab : b.im = a.im) (hq : q.im ≠ a.im) :
    q ∉ segment ℝ a b := by
  rw [segment_eq_image']
  rintro ⟨t, -, rfl⟩
  exact hq (by simp [hab])

private theorem exists_single_pole_loop {S : Set ℂ} {base p : ℂ}
    (hS : S.Countable) (hbase : ∀ q ∈ S, q.im ≠ base.im)
    (hsep : ∃ ε > 0, ∀ q ∈ S, q ≠ p → ε ≤ dist q p) :
    ∃ γ : SmoothContourSegment base base,
      (∀ q ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, γ.curve t ≠ q) ∧
        ∀ q ∈ S, windingNumber γ.curve 0 1 q = if q = p then 1 else 0 := by
  classical
  obtain ⟨ε, hε, hsmall⟩ := hsep
  have hcount := (hS.image re).dense_compl ℝ
  obtain ⟨x, hx, hx'⟩ := hcount.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right p.re hε))
  let r := x - p.re
  have hr : 0 < r := sub_pos.mpr hx'.1
  have hr' : r < ε := sub_lt_iff_lt_add'.mpr hx'.2
  let a := p + (r : ℂ)
  let b := (x : ℂ) + (base.im : ℂ) * I
  have hre : a.re = b.re := by simp [a, b, r]
  have him : base.im = b.im := by simp [b]
  have hhor (q : ℂ) (hq : q ∈ S) : q ∉ segment ℝ base b :=
    notMem_segment_of_im him.symm (hbase q hq)
  have hver (q : ℂ) (hq : q ∈ S) : q ∉ segment ℝ b a :=
    notMem_segment_of_re hre (fun h => hx ⟨q, hq, h.trans (by simp [b])⟩)
  have hsph (q : ℂ) (hq : q ∈ S) : q ∉ Metric.sphere p r := by
    rw [Metric.mem_sphere]
    by_cases h : q = p
    · simpa [h] using hr.ne
    · exact (hr'.trans_le (hsmall q hq h)).ne'
  let out := (line base b).trans (line b a)
  let back := (line a b).trans (line b base)
  let loop := circle p r
  have hO (q : ℂ) (hq : q ∈ S) : ∀ t ∈ Icc (0 : ℝ) 1, out.curve t ≠ q :=
    fun t ht => trans_curve_ne (fun t _ => line_curve_ne (hhor q hq) t)
      (fun t _ => line_curve_ne (hver q hq) t) ht
  have hB (q : ℂ) (hq : q ∈ S) : ∀ t ∈ Icc (0 : ℝ) 1, back.curve t ≠ q :=
    fun t ht => trans_curve_ne
      (fun t _ => line_curve_ne (by rw [segment_symm]; exact hver q hq) t)
      (fun t _ => line_curve_ne (by rw [segment_symm]; exact hhor q hq) t) ht
  have hL (q : ℂ) (hq : q ∈ S) : ∀ t ∈ Icc (0 : ℝ) 1, loop.curve t ≠ q :=
    fun t _ h => hsph q hq (h ▸ circle_curve_mem_sphere p hr.le t)
  refine ⟨(out.trans loop).trans back, fun q hq t ht => ?_, fun q hq => ?_⟩
  · exact trans_curve_ne
      (fun s hs => trans_curve_ne (hO q hq) (hL q hq) hs) (hB q hq) ht
  · rw [windingNumber_trans (fun s hs => trans_curve_ne (hO q hq) (hL q hq) hs) (hB q hq),
      windingNumber_trans (hO q hq) (hL q hq)]
    have hback : windingNumber back.curve 0 1 q = -windingNumber out.curve 0 1 q := by
      dsimp only [out, back]
      rw [windingNumber_trans
        (fun t _ => line_curve_ne (by rw [segment_symm]; exact hver q hq) t)
        (fun t _ => line_curve_ne (by rw [segment_symm]; exact hhor q hq) t),
        windingNumber_trans (fun t _ => line_curve_ne (hhor q hq) t)
          (fun t _ => line_curve_ne (hver q hq) t),
        windingNumber_line_swap (hver q hq), windingNumber_line_swap (hhor q hq)]
      ring
    rw [hback, show windingNumber out.curve 0 1 q + windingNumber loop.curve 0 1 q +
      -windingNumber out.curve 0 1 q = windingNumber loop.curve 0 1 q by ring]
    by_cases h : q = p
    · subst q
      simpa [loop] using windingNumber_circle_center p hr
    · rw [ite_eq_right h]
      exact windingNumber_circle_exterior hr.le (hr'.trans_le (hsmall q hq h))

private theorem exists_finite_pole_loop {S : Set ℂ} {base : ℂ}
    (hS : S.Countable) (hbase : ∀ q ∈ S, q.im ≠ base.im)
    (hsep : ∀ p ∈ S, ∃ ε > 0, ∀ q ∈ S, q ≠ p → ε ≤ dist q p)
    (F : Finset ℂ) (hF : ↑F ⊆ S) :
    ∃ γ : SmoothContourSegment base base,
      (∀ q ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, γ.curve t ≠ q) ∧
        ∀ q ∈ S, windingNumber γ.curve 0 1 q = if q ∈ F then 1 else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨line base base, fun q hq t _ => ?_, fun q _ => by simp⟩
    exact line_curve_ne (notMem_segment_of_im rfl (hbase q hq)) t
  | insert p F hp ih =>
    obtain ⟨γ, hγ, hw⟩ := ih (fun q hq => hF (Finset.mem_insert_of_mem hq))
    obtain ⟨δ, hδ, hv⟩ :=
      exists_single_pole_loop hS hbase (hsep p (hF (Finset.mem_insert_self _ _)))
    refine ⟨γ.trans δ, fun q hq t ht => trans_curve_ne (hγ q hq) (hδ q hq) ht, fun q hq => ?_⟩
    rw [windingNumber_trans (hγ q hq) (hδ q hq), hw q hq, hv q hq]
    by_cases h : q = p
    · subst q
      simp [hp]
    · simp [h]

private theorem windingNumber_barnes_baseline {σ T : ℝ} {w : ℂ} (hw : w.re ≠ σ) :
    windingNumber (line ((σ : ℂ) - I * T) ((σ : ℂ) + I * T)).curve 0 1 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∫ t : ℝ in -T..T, ((σ : ℂ) + I * t - w)⁻¹ * I := by
  let v (t : ℝ) : ℂ := (σ : ℂ) + I * t
  have hv : ContDiff ℝ 1 v := contDiff_const.add (contDiff_const.mul ofRealCLM.contDiff)
  have hd (t : ℝ) : deriv v t = I := by
    exact (show HasDerivAt v I t by
      simpa only [v, id_eq, ofReal_one, mul_one] using
        (((hasDerivAt_id t).ofReal_comp.const_mul I).const_add (σ : ℂ))).deriv
  have hvs (t : ℝ) : v t ≠ w := fun h => hw (by simpa [v] using (congrArg re h).symm)
  have hwd := windingNumber_comp_mul_add (γ := v) (a := 0) (b := 1) (r := 2 * T) (s := -T)
    (fun t _ => hv.differentiable (by norm_num) t) (hv.continuous_deriv le_rfl).continuousOn
    (fun t _ => hvs t)
  have hn : w ∉ segment ℝ ((σ : ℂ) - I * T) ((σ : ℂ) + I * T) :=
    notMem_segment_of_re (by simp) (by simpa using hw)
  have heq : (fun t : ℝ => (σ : ℂ) - I * T +
      t • (((σ : ℂ) + I * T) - ((σ : ℂ) - I * T))) = v ∘ fun t => 2 * T * t + -T := by
    funext t
    simp only [v, Function.comp_apply, real_smul, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_neg]
    ring
  have hAC : AbsolutelyContinuousOnInterval v (-T) T :=
    hv.contDiffOn.absolutelyContinuousOnInterval
  rw [windingNumber_line hn, heq, hwd]
  simp only [mul_zero, zero_add, mul_one, show 2 * T + -T = T by ring]
  rw [hAC.windingNumber_eq_integral (by rintro ⟨t, -, h⟩; exact hvs t h)]
  simp only [hd, v]

private theorem left_pole_family_finite_right {m : ℕ} (left : Fin m → ℂ) (σ : ℝ) :
    (pole_family (fun i => -left i) (-1) ∩ {z | σ < z.re}).Finite := by
  rw [pole_family, iUnion_inter]
  apply finite_iUnion
  intro i
  obtain ⟨N, hN⟩ := exists_nat_ge (-(left i).re - σ)
  refine ((finite_le_nat N).image (fun k : ℕ => -left i - k)).subset ?_
  rintro z ⟨⟨k, rfl⟩, h⟩
  have hk : σ < -(left i).re - (k : ℝ) := by
    simpa [sub_eq_add_neg] using h
  refine ⟨k, ?_, by simp [sub_eq_add_neg]⟩
  have : (k : ℝ) ≤ N := (le_of_lt (by linarith : (k : ℝ) < -(left i).re - σ)).trans hN
  exact_mod_cast this

private theorem abs_im_lt_barnes_height {m n : ℕ} (left : Fin m → ℂ) (right : Fin n → ℂ) :
    ∃ T > (0 : ℝ), (∀ i, |(left i).im| < T) ∧ (∀ j, |(right j).im| < T) := by
  let L := ∑ i, |(left i).im|
  let R := ∑ j, |(right j).im|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + L + R, by linarith, fun i => ?_, fun j => ?_⟩
  · have H : |(left i).im| ≤ L :=
      Finset.single_le_sum (f := fun i => |(left i).im|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  · have H : |(right j).im| ≤ R :=
      Finset.single_le_sum (f := fun j => |(right j).im|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    linarith

/-- Disjoint Gamma pole families admit a Barnes contour whose central deformation is globally
continuously differentiable and stationary beyond its two endpoints. -/
theorem exists_barnesContour_smooth {m n : ℕ} (left : Fin m → ℂ) (right : Fin n → ℂ)
    (hdisjoint : ∀ i j (k l : ℕ), -left i - k ≠ right j + l) :
    ∃ C : BarnesContour left right, ContDiff ℝ 1 C.curve ∧
      (∀ t ≤ 0, C.curve t = C.curve 0) ∧ (∀ t ≥ 1, C.curve t = C.curve 1) := by
  classical
  let A := pole_family (fun i => -left i) (-1)
  let B := pole_family right 1
  let S := A ∪ B
  have hA (q : ℂ) : q ∈ A ↔ ∃ (i : Fin m) (k : ℕ), -left i - k = q := by
    simp [A, pole_family, sub_eq_add_neg]
  have hB (q : ℂ) : q ∈ B ↔ ∃ (j : Fin n) (k : ℕ), right j + k = q := by
    simp [B, pole_family]
  have hS : S.Countable := (pole_family_countable _ _).union (pole_family_countable _ _)
  have hSf (R : ℝ) : (S ∩ {q | |q.re| ≤ R}).Finite := by
    dsimp only [S]
    rw [union_inter_distrib_right]
    exact (pole_family_finite_re _ (by norm_num) R).union
      (pole_family_finite_re _ (by norm_num) R)
  obtain ⟨T, hT, hLT, hRT⟩ := abs_im_lt_barnes_height left right
  let R := ∑ j, |(right j).re|
  have hbound (j : Fin n) : -1 - R < (right j).re := by
    have H : |(right j).re| ≤ R :=
      Finset.single_le_sum (f := fun j => |(right j).re|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    linarith [neg_abs_le (right j).re]
  obtain ⟨σ, hσ, hσbound⟩ := ((hS.image re).dense_compl ℝ).exists_mem_open
    (isOpen_Iio (a := -1 - R)) nonempty_Iio
  have hre (q : ℂ) (hq : q ∈ S) : q.re ≠ σ := fun h => hσ ⟨q, hq, h⟩
  let a := (σ : ℂ) - I * T
  let b := (σ : ℂ) + I * T
  have hbase (q : ℂ) (hq : q ∈ S) : q.im ≠ b.im := by
    have H : |q.im| < T := by
      rcases hq with hq | hq
      · obtain ⟨i, hi⟩ := pole_family_im hq
        rw [hi]
        simpa only [neg_im, abs_neg] using hLT i
      · obtain ⟨j, hj⟩ := pole_family_im hq
        exact hj ▸ hRT j
    have hqT := (abs_lt.mp H).2
    simpa only [b, add_im, ofReal_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      ofReal_re] using hqT.ne
  let F := (left_pole_family_finite_right left σ).toFinset
  have hF (q : ℂ) : q ∈ F ↔ q ∈ A ∧ σ < q.re := Set.Finite.mem_toFinset _
  obtain ⟨δ, hδ, hδw⟩ := exists_finite_pole_loop hS hbase
    (fun p _ => exists_radius_lt_dist_of_finite_re hSf p) F
    (fun q hq => Or.inl ((hF q).mp hq).1)
  have hab (q : ℂ) (hq : q ∈ S) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : (line a b).curve t ≠ q :=
    line_curve_ne (notMem_segment_of_re (by simp [a, b]) (by simpa [a] using hre q hq)) t
  let γ := (line a b).trans δ
  have hγ (q : ℂ) (hq : q ∈ S) : ∀ t ∈ Icc (0 : ℝ) 1, γ.curve t ≠ q :=
    fun t ht => trans_curve_ne (hab q hq) (hδ q hq) ht
  have hidx (q : ℂ) (hq : q ∈ S) :
      barnesRelativeIndex γ.curve σ T q = if q ∈ F then 1 else 0 := by
    rw [barnesRelativeIndex_def, one_div, mul_sub, ← windingNumber_eq_integral (hγ q hq),
      ← windingNumber_barnes_baseline (hre q hq)]
    change windingNumber γ.curve 0 1 q - windingNumber (line a b).curve 0 1 q = _
    dsimp only [γ]
    rw [windingNumber_trans (hab q hq) (hδ q hq), hδw q hq, add_sub_cancel_left]
  have ha (i : Fin m) (k : ℕ) : -left i - k ∈ A := (hA _).mpr ⟨i, k, rfl⟩
  have hb (j : Fin n) (k : ℕ) : right j + k ∈ B := (hB _).mpr ⟨j, k, rfl⟩
  refine ⟨{
    baseline := σ
    height := T
    curve := γ.curve
    height_pos := hT
    left_height := hLT
    right_height := hRT
    baseline_lt_right := fun j => hσbound.trans (hbound j)
    baseline_ne_left := fun i k => (hre _ (Or.inl (ha i k))).symm
    piecewiseC1 := TauCeti.IsPiecewiseC1On.of_contDiffOn γ.smooth.contDiffOn
    lower_endpoint := γ.eq_left 0 le_rfl
    upper_endpoint := γ.eq_right 1 le_rfl
    avoids_left := fun i k => hγ _ (Or.inl (ha i k))
    avoids_right := fun j k => hγ _ (Or.inr (hb j k))
    separates_left := fun i k => by
      rw [hidx _ (Or.inl (ha i k))]
      simp only [hF, ha, true_and]
    separates_right := fun j k => by
      rw [hidx _ (Or.inr (hb j k))]
      apply ite_eq_right
      intro hq
      obtain ⟨i, l, hh⟩ := (hA _).mp ((hF _).mp hq).1
      exact hdisjoint i j l k hh }, γ.smooth, ?_, ?_⟩
  · exact fun t ht => (γ.eq_left t ht).trans (γ.eq_left 0 le_rfl).symm
  · exact fun t ht => (γ.eq_right t ht).trans (γ.eq_right 1 le_rfl).symm

/-- Disjoint opposite Gamma pole families admit a contour with finite deformations
and vertical tails. Kristensson, Chapter 5, §§5.4–5.5, pp. 80–88; Olver,
Chapter 8, §6, pp. 299–302. Coinciding poles within one family are permitted. -/
theorem nonempty_barnesContour {m n : ℕ} (left : Fin m → ℂ) (right : Fin n → ℂ)
    (hdisjoint : ∀ i j (k l : ℕ), -left i - k ≠ right j + l) :
    Nonempty (BarnesContour left right) := by
  obtain ⟨C, -, -, -⟩ := exists_barnesContour_smooth left right hdisjoint
  exact ⟨C⟩

end Complex
