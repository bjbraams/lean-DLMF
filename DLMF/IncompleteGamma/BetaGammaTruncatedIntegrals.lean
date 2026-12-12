/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gamma-weighted integrals on a finite positive interval

The gamma phase has a stationary point at the shape ratio. Subtract the value
of an amplitude at that point and integrate its divided difference by parts.
For a tail divided by the full mass on the interval, this subtraction cancels
the constant term. The normalized tail difference is bounded both away from
and at the saddle, using the one-sided tail bound and the first absolute
displacement moment, respectively.
-/

public noncomputable section

open MeasureTheory Set

namespace DLMF.Statistical.IncompleteBetaGeneral

/-- The nonnegative real gamma phase, normalized to vanish at the saddle. -/
@[expose]
def gammaPhase (m u : ℝ) : ℝ := u - m - m * Real.log (u / m)

/-- The gamma phase vanishes at its saddle. -/
theorem gammaPhase_center {m : ℝ} (hm : 0 < m) : gammaPhase m m = 0 := by
  simp [gammaPhase, hm.ne']

/-- The gamma phase is positive away from the saddle on the positive axis. -/
theorem gammaPhase_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) (h : u ≠ m) :
    0 < gammaPhase m u := by
  have H := Real.log_lt_sub_one_of_pos (div_pos hu hm) (fun he => h ((div_eq_one_iff_eq
    hm.ne').mp he))
  have hM := mul_lt_mul_of_pos_left H hm
  have hE : m * (u / m - 1) = u - m := by field_simp [hm.ne']
  rw [hE] at hM
  exact sub_pos.mpr hM

/-- The exponential of the negative gamma phase times the shape scale. -/
@[expose]
def gammaWeight (m a u : ℝ) : ℝ := Real.exp (-a * gammaPhase m u)

/-- The real gamma weight is positive. -/
theorem gammaWeight_pos (m a u : ℝ) : 0 < gammaWeight m a u := Real.exp_pos _

/-- The gamma weight derivative separates the linear displacement from the saddle. -/
theorem hasDerivAt_gammaWeight {m a u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    HasDerivAt (gammaWeight m a) (-a * (u - m) * (gammaWeight m a u / u)) u := by
  have hw := ((hasDerivAt_id u).div_const m).log (div_pos hu hm).ne'
  have hφ := ((hasDerivAt_id u).sub_const m).fun_sub (hw.const_mul m)
  have H := (hφ.const_mul (-a)).exp
  refine (show HasDerivAt (gammaWeight m a) _ u from H).congr_deriv ?_
  simp only [gammaWeight, gammaPhase, id_eq]
  field_simp [hm.ne', hu.ne']

/-- A gamma-weighted integral on a finite subinterval of the positive axis. -/
@[expose]
def gammaWeightedIntegral (m a l r : ℝ) (f : ℝ → ℝ) :=
  ∫ u in l..r, gammaWeight m a u / u * f u

/-- The gamma-weighted integral exists for a continuous amplitude. -/
theorem gammaWeightedIntegral_intervalIntegrable {m a l r : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hr : l ≤ r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l r)) :
    IntervalIntegrable (fun u => gammaWeight m a u / u * f u) volume l r := by
  have hW : ContinuousOn (gammaWeight m a) (Icc l r) := fun _ h =>
    (hasDerivAt_gammaWeight hm (hl.trans_le h.1)).continuousAt.continuousWithinAt
  have h := (hW.div continuous_id.continuousOn (fun u hu => (hl.trans_le hu.1).ne')).mul hf
  exact h.intervalIntegrable_of_Icc hr

/-- An interior point splits a finite gamma-weighted integral. -/
theorem gammaWeightedIntegral_split {m a l r w : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hw : w ∈ Icc l r) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
    gammaWeightedIntegral m a l w f + gammaWeightedIntegral m a w r f =
      gammaWeightedIntegral m a l r f :=
  intervalIntegral.integral_add_adjacent_intervals
    (gammaWeightedIntegral_intervalIntegrable hm hl hw.1 (hf.mono (Icc_subset_Icc_right hw.2)))
    (gammaWeightedIntegral_intervalIntegrable hm (hl.trans_le hw.1) hw.2
      (hf.mono (Icc_subset_Icc_left hw.1)))

/-- The constant-amplitude mass of a positive interval is positive. -/
theorem gammaWeightedIntegral_const_pos {m a l r : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hr : l < r) : 0 < gammaWeightedIntegral m a l r (fun _ => 1) := by
  have hw : ContinuousOn (gammaWeight m a) (Icc l r) := fun _ h =>
    (hasDerivAt_gammaWeight hm (hl.trans_le h.1)).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun u : ℝ => gammaWeight m a u / u * 1) (Icc l r) :=
    (hw.div continuous_id.continuousOn (fun _ hu => (hl.trans_le hu.1).ne')).mul continuousOn_const
  refine intervalIntegral.integral_pos hr hh ?_ ⟨l, ⟨le_rfl, hr.le⟩, ?_⟩
  · intro u hu
    exact mul_nonneg (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans hu.1).le) zero_le_one
  · exact mul_pos (div_pos (gammaWeight_pos _ _ _) hl) zero_lt_one

/-- A bounded amplitude gives a corresponding bound by the interval mass. -/
theorem norm_gammaWeightedIntegral_le {m a l r C : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hr : l ≤ r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l r)) (hC : ∀ u ∈ Icc l r, |f u| ≤ C) :
    |gammaWeightedIntegral m a l r f| ≤ C * gammaWeightedIntegral m a l r (fun _ => 1) := by
  have hf₁ := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr hf
  have hW := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc l r))
  refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
  unfold gammaWeightedIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hr hf₁.abs (hW.const_mul C)
  intro x hx
  have h := div_nonneg (gammaWeight_pos m a x).le (hl.trans_le hx.1).le
  rw [abs_mul, abs_of_nonneg h, mul_one]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x hx) h

/-- Separate the saddle value and integrate the gamma-weighted amplitude by parts. -/
theorem gammaWeightedIntegral_step {m a l r : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hl : 0 < l) (hr : l ≤ r) {p q p' : ℝ → ℝ}
    (hp : ContinuousOn p (Icc l r)) (hp' : ContinuousOn p' (Icc l r))
    (hSplit : ∀ u ∈ Icc l r, p u = p m + (u - m) * q u)
    (hDeriv : ∀ u ∈ Icc l r, HasDerivAt q (p' u / u) u) :
    gammaWeightedIntegral m a l r p = p m * gammaWeightedIntegral m a l r (fun _ => 1) +
      (gammaWeight m a l * q l - gammaWeight m a r * q r) / a +
      gammaWeightedIntegral m a l r p' / a := by
  let W := gammaWeight m a
  let F (u : ℝ) := -(W u) * q u / a
  let U (u : ℝ) := W u / u * p u - p m * (W u / u * 1) - (W u / u * p' u) / a
  have hd (u : ℝ) (hu : u ∈ Icc l r) : HasDerivAt F (U u) u := by
    have H := ((hasDerivAt_gammaWeight (a := a) hm (hl.trans_le hu.1)).neg.fun_mul (hDeriv
      u hu)).div_const a
    refine (show HasDerivAt F _ u from H).congr_deriv ?_
    simp only [U, W, Pi.neg_apply]
    rw [hSplit u hu]
    field_simp [ha.ne', (hl.trans_le hu.1).ne']
    ring
  have hI := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr hp
  have hJ := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc l r))
  have hP := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hr hp'
  have hU : IntervalIntegrable U volume l r :=
    (hI.sub (hJ.const_mul (p m))).sub (hP.div_const a)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (by simpa only [uIcc_of_le hr] using hu)) hU
  dsimp only [U] at he
  rw [intervalIntegral.integral_sub (hI.sub (hJ.const_mul (p m))) (hP.div_const a),
    intervalIntegral.integral_sub hI (hJ.const_mul (p m)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at he
  change gammaWeightedIntegral m a l r p - p m * gammaWeightedIntegral m a l r (fun _ => 1) -
      gammaWeightedIntegral m a l r p' / a = F r - F l at he
  dsimp only [F, W] at he
  linear_combination he

/-- Right tail estimate for the weighted gamma integral. -/
private theorem gammaWeightedIntegral_right_le {m a u r : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hu : m < u) (hr : u ≤ r) :
    gammaWeightedIntegral m a u r (fun _ => 1) ≤ gammaWeight m a u / (a * (u - m)) := by
  let W := gammaWeight m a
  let F (s : ℝ) := -W s / (a * (u - m))
  let p (s : ℝ) := (s - m) / (u - m)
  have hu₀ := hm.trans hu
  have hp : ContinuousOn p (Icc u r) := by dsimp only [p]; fun_prop
  have hI := gammaWeightedIntegral_intervalIntegrable (a := a) hm hu₀ hr hp
  have H (s : ℝ) (hs : s ∈ uIcc u r) : HasDerivAt F (W s / s * p s) s := by
    have hs' : s ∈ Icc u r := by rwa [uIcc_of_le hr] at hs
    refine (((hasDerivAt_gammaWeight (a := a) hm (hu₀.trans_le hs'.1)).neg).div_const
      (a * (u - m))).congr_deriv ?_
    dsimp only [W, p]
    field_simp [ha.ne', (sub_pos.mpr hu).ne']
  have hEq : gammaWeightedIntegral m a u r p = F r - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt H hI
  calc
    _ ≤ gammaWeightedIntegral m a u r p := by
      apply intervalIntegral.integral_mono_on hr
        (gammaWeightedIntegral_intervalIntegrable hm hu₀ hr continuousOn_const) hI
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (gammaWeight_pos _ _ _).le
        (hu₀.trans_le hs.1).le)
      exact (one_le_div (sub_pos.mpr hu)).mpr (by linarith [hs.1])
    _ ≤ _ := by
      rw [hEq]
      dsimp only [F, W]
      rw [neg_div, neg_div, sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (div_nonneg (gammaWeight_pos _ _ _).le
        (mul_nonneg ha.le (sub_nonneg.mpr hu.le))))

/-- Left tail estimate for the weighted gamma integral. -/
private theorem gammaWeightedIntegral_left_le {m a l u : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hl : 0 < l) (hu : l ≤ u) (hur : u < m) :
    gammaWeightedIntegral m a l u (fun _ => 1) ≤ gammaWeight m a u / (a * (m - u)) := by
  let W := gammaWeight m a
  let F (s : ℝ) := W s / (a * (m - u))
  let p (s : ℝ) := (m - s) / (m - u)
  have hp : ContinuousOn p (Icc l u) := by dsimp only [p]; fun_prop
  have hI := gammaWeightedIntegral_intervalIntegrable (a := a) hm hl hu hp
  have H (s : ℝ) (hs : s ∈ uIcc l u) : HasDerivAt F (W s / s * p s) s := by
    have hs' : s ∈ Icc l u := by rwa [uIcc_of_le hu] at hs
    refine ((hasDerivAt_gammaWeight (a := a) hm (hl.trans_le hs'.1)).div_const
      (a * (m - u))).congr_deriv ?_
    dsimp only [W, p]
    field_simp [ha.ne', (sub_pos.mpr hur).ne']
    ring
  have hEq : gammaWeightedIntegral m a l u p = F u - F l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt H hI
  calc
    _ ≤ gammaWeightedIntegral m a l u p := by
      apply intervalIntegral.integral_mono_on hu
        (gammaWeightedIntegral_intervalIntegrable hm hl hu continuousOn_const) hI
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (gammaWeight_pos _ _ _).le
        (hl.trans_le hs.1).le)
      exact (one_le_div (sub_pos.mpr hur)).mpr (by linarith [hs.2])
    _ ≤ _ := by
      rw [hEq]
      exact sub_le_self _ (div_nonneg (gammaWeight_pos _ _ _).le
        (mul_nonneg ha.le (sub_nonneg.mpr hur.le)))

/-- The upper tail fraction of the constant-amplitude mass on a retained interval. -/
@[expose]
def truncatedGammaFraction (m a l r w : ℝ) : ℝ :=
  gammaWeightedIntegral m a w r (fun _ => 1) / gammaWeightedIntegral m a l r (fun _ => 1)

/-- The difference after subtracting the constant-amplitude fraction of the mass. -/
@[expose]
def truncatedGammaDifference (m a l r w : ℝ) (p : ℝ → ℝ) : ℝ :=
  gammaWeightedIntegral m a w r p -
    truncatedGammaFraction m a l r w * gammaWeightedIntegral m a l r p

/-- The centered tail difference divided by the saddle weight at its endpoint and scaled
by the shape. -/
@[expose]
def truncatedGammaNormalizedDifference (m a l r w : ℝ) (p : ℝ → ℝ) : ℝ :=
  a / gammaWeight m a w * truncatedGammaDifference m a l r w p

/-- The tail fraction lies in the closed unit interval. -/
theorem truncatedGammaFraction_nonneg_le_one {m a l r w : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hr : l < r) (hw : w ∈ Icc l r) :
    0 ≤ truncatedGammaFraction m a l r w ∧ truncatedGammaFraction m a l r w ≤ 1 := by
  let L := gammaWeightedIntegral m a l w (fun _ => 1)
  let R := gammaWeightedIntegral m a w r (fun _ => 1)
  let W := gammaWeightedIntegral m a l r (fun _ => 1)
  have he : L + R = W := gammaWeightedIntegral_split hm hl hw continuousOn_const
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hw.1 (fun s hs =>
    mul_nonneg (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans_le hs.1).le) zero_le_one)
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg hw.2 (fun s hs =>
    mul_nonneg (div_nonneg (gammaWeight_pos _ _ _).le ((hl.trans_le hw.1).trans_le hs.1).le)
      zero_le_one)
  have hW : 0 < W := gammaWeightedIntegral_const_pos hm hl hr
  exact ⟨div_nonneg hR hW.le, (div_le_one hW).mpr (by linarith)⟩

/-- Complement identity for a truncated gamma fraction. -/
private theorem truncatedGammaFraction_complement {m a l r w : ℝ} (hm : 0 < m)
    (hl : 0 < l) (hr : l < r) (hw : w ∈ Icc l r) :
    1 - truncatedGammaFraction m a l r w =
      gammaWeightedIntegral m a l w (fun _ => 1) /
        gammaWeightedIntegral m a l r (fun _ => 1) := by
  let W := gammaWeightedIntegral m a l r (fun _ => 1)
  let L := gammaWeightedIntegral m a l w (fun _ => 1)
  let R := gammaWeightedIntegral m a w r (fun _ => 1)
  have he : L + R = W := gammaWeightedIntegral_split hm hl hw continuousOn_const
  have posW : 0 < W := gammaWeightedIntegral_const_pos hm hl hr
  change 1 - R / W = L / W
  rw [show (1 : ℝ) = W / W from (div_self posW.ne').symm, ← sub_div, ← he, add_sub_cancel_right]

/-- One integration-by-parts step for the centered tail difference,
including the two endpoint terms. -/
theorem truncatedGammaNormalizedDifference_step {m a l r w : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hl : 0 < l) (hL : l < r) (hw : w ∈ Icc l r)
    {p q p' : ℝ → ℝ} (hp : ContinuousOn p (Icc l r)) (hp' : ContinuousOn p' (Icc l r))
    (hSplit : ∀ u ∈ Icc l r, p u = p m + (u - m) * q u)
    (hDeriv : ∀ u ∈ Icc l r, HasDerivAt q (p' u / u) u) :
    truncatedGammaNormalizedDifference m a l r w p =
      q w + truncatedGammaNormalizedDifference m a l r w p' / a -
        ((1 - truncatedGammaFraction m a l r w) * gammaWeight m a r * q r +
          truncatedGammaFraction m a l r w * gammaWeight m a l * q l) / gammaWeight m a w := by
  have hsub := Icc_subset_Icc_left hw.1 (b := r)
  have hW := gammaWeightedIntegral_step hm ha hl hL.le hp hp' hSplit hDeriv
  have hR := gammaWeightedIntegral_step hm ha (hl.trans_le hw.1) hw.2
    (hp.mono hsub) (hp'.mono hsub) (fun u hu => hSplit u (hsub hu)) (fun u hu => hDeriv u (hsub hu))
  let θ := truncatedGammaFraction m a l r w
  have hT : gammaWeightedIntegral m a w r (fun _ => 1) =
      θ * gammaWeightedIntegral m a l r (fun _ => 1) := by
    exact ((div_mul_cancel₀ _ (gammaWeightedIntegral_const_pos (a := a) hm hl hL).ne')).symm
  unfold truncatedGammaNormalizedDifference truncatedGammaDifference
  rw [hR, hW, hT]
  field_simp [ha.ne', (gammaWeight_pos m a w).ne']
  ring

/-- Bound the weighted integral of the absolute displacement. -/
private theorem gammaWeightedIntegral_absDisplacement_le {m a l r : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hl : 0 < l) (hlm : l ≤ m) (hmr : m ≤ r) :
    gammaWeightedIntegral m a l r (fun u => |u - m|) ≤ 2 / a := by
  let f (u : ℝ) := |u - m|
  let W := gammaWeight m a
  have hC : Continuous f := by dsimp only [f]; fun_prop
  have hL : gammaWeightedIntegral m a l m f = (W m - W l) / a := by
    have hD (u : ℝ) (hu : u ∈ uIcc l m) : HasDerivAt (fun v => W v / a) (W u / u * f u) u := by
      have h := (uIcc_of_le hlm ▸ hu : u ∈ Icc l m)
      refine ((hasDerivAt_gammaWeight hm (hl.trans_le h.1)).div_const a).congr_deriv ?_
      dsimp only [f, W]
      rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
      field_simp [ha.ne']
    change (∫ y in _.._, W y / y * f y) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (gammaWeightedIntegral_intervalIntegrable hm hl hlm hC.continuousOn), sub_div]
  have hR : gammaWeightedIntegral m a m r f = (W m - W r) / a := by
    have hD (u : ℝ) (hu : u ∈ uIcc m r) : HasDerivAt (fun v => -(W v) / a) (W u / u * f u) u := by
      have h := (uIcc_of_le hmr ▸ hu : u ∈ Icc m r)
      refine ((hasDerivAt_gammaWeight hm (hm.trans_le h.1)).neg.div_const a).congr_deriv ?_
      dsimp only [f, W]
      rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
      field_simp [ha.ne']
    change (∫ y in _.._, W y / y * f y) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (gammaWeightedIntegral_intervalIntegrable hm hm hmr hC.continuousOn), sub_div]
    ring
  rw [← gammaWeightedIntegral_split hm hl ⟨hlm, hmr⟩ hC.continuousOn, hL, hR]
  have h₀ : W m = 1 := by simp only [W, gammaWeight, gammaPhase_center hm, mul_zero, Real.exp_zero]
  have h₁ := (gammaWeight_pos m a l).le
  have h₂ := (gammaWeight_pos m a r).le
  rw [h₀, ← add_div]
  exact div_le_div_of_nonneg_right (by dsimp only [W]; linarith) ha.le

set_option maxHeartbeats 600000 in
/-- At a fixed point of the retained interval, the normalized centered tail
difference stays bounded as the shape increases. -/
theorem abs_truncatedGammaNormalizedDifference_le {m l r w : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hL : l < m) (hR : m < r) (hw : w ∈ Icc l r)
    {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc l r)) (hq : ContinuousOn q (Icc l r))
    (hSplit : ∀ u ∈ Icc l r, p u = p m + (u - m) * q u) :
    ∃ B, ∀ a : ℝ, 0 < a → |truncatedGammaNormalizedDifference m a l r w p| ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC m ⟨hL.le, hR.le⟩)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM m ⟨hL.le, hR.le⟩)
  have hC' (u : ℝ) (hu : u ∈ Icc l r) : |p u| ≤ C := by simpa only [Real.norm_eq_abs] using hC u hu
  have hM' (u : ℝ) (hu : u ∈ Icc l r) : |q u| ≤ M := by simpa only [Real.norm_eq_abs] using hM u hu
  rcases lt_trichotomy w m with h | he | h
  · refine ⟨2 * C / (m - w), ?_⟩
    intro a ha
    let W := gammaWeightedIntegral m a l r (fun _ => 1)
    let L := gammaWeightedIntegral m a l w (fun _ => 1)
    let Wp := gammaWeightedIntegral m a l r p
    let Lp := gammaWeightedIntegral m a l w p
    let θ := truncatedGammaFraction m a l r w
    have hW : 0 < W := gammaWeightedIntegral_const_pos hm hl (hL.trans hR)
    have hEq : truncatedGammaDifference m a l r w p = (1 - θ) * Wp - Lp := by
      have hI : Lp + gammaWeightedIntegral m a w r p = Wp :=
        gammaWeightedIntegral_split hm hl hw hp
      change gammaWeightedIntegral m a w r p - θ * Wp = _
      rw [show gammaWeightedIntegral m a w r p = Wp - Lp by linarith]
      ring
    have hB := norm_gammaWeightedIntegral_le (a := a) hm hl hw.1 (hp.mono (Icc_subset_Icc_right
      hw.2))
      (fun u hu => hC' u ⟨hu.1, hu.2.trans hw.2⟩)
    have hMain : |truncatedGammaDifference m a l r w p| ≤ 2 * C * L := by
      rw [hEq, abs_sub_comm]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (truncatedGammaFraction_nonneg_le_one
        (a := a) hm hl (hL.trans hR) hw).2),
        truncatedGammaFraction_complement hm hl (hL.trans hR) hw]
      have hB' := norm_gammaWeightedIntegral_le (a := a) hm hl (hL.trans hR).le hp hC'
      have hL₀ : 0 ≤ L := intervalIntegral.integral_nonneg hw.1 (fun u hu =>
        mul_nonneg (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans_le hu.1).le) zero_le_one)
      calc
        _ ≤ C * L + L / W * (C * W) := add_le_add hB (mul_le_mul_of_nonneg_left hB'
          (div_nonneg hL₀ hW.le))
        _ = _ := by field_simp [hW.ne']; ring
    have hG := gammaWeight_pos m a w
    rw [truncatedGammaNormalizedDifference, abs_mul, abs_of_pos (div_pos ha hG)]
    refine (mul_le_mul_of_nonneg_left (hMain.trans (mul_le_mul_of_nonneg_left
      (gammaWeightedIntegral_left_le hm ha hl hw.1 h) (by positivity))) (by positivity)).trans_eq ?_
    field_simp [hG.ne', ha.ne', (sub_pos.mpr h).ne']
  · subst w
    refine ⟨4 * M, ?_⟩
    intro a ha
    let f (u : ℝ) := (u - m) * q u
    let θ := truncatedGammaFraction m a l r m
    have hC : ContinuousOn f (Icc l r) :=
      (continuous_id.continuousOn.sub continuousOn_const).mul hq
    have H (v : ℝ) (hv : v ∈ Icc l r) :
        gammaWeightedIntegral m a v r p =
          p m * gammaWeightedIntegral m a v r (fun _ => 1) + gammaWeightedIntegral m a v r f := by
      have hJ := gammaWeightedIntegral_intervalIntegrable (a := a) hm (hl.trans_le hv.1) hv.2
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc v r))
      have hF := gammaWeightedIntegral_intervalIntegrable (a := a) hm (hl.trans_le hv.1) hv.2
        (hC.mono (Icc_subset_Icc_left hv.1))
      unfold gammaWeightedIntegral
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hJ.const_mul
        _) hF]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hv.2] at hu
      dsimp only
      rw [hSplit u (Icc_subset_Icc_left hv.1 hu)]
      dsimp only [f]
      ring
    have hW := gammaWeightedIntegral_const_pos (a := a) hm hl (hL.trans hR)
    have hCancel : gammaWeightedIntegral m a m r (fun _ => 1) =
        θ * gammaWeightedIntegral m a l r (fun _ => 1) := (div_mul_cancel₀ _ hW.ne').symm
    have hD : truncatedGammaDifference m a l r m p = truncatedGammaDifference m a l r m f := by
      unfold truncatedGammaDifference
      rw [H m ⟨hL.le, hR.le⟩, H l ⟨le_rfl, (hL.trans hR).le⟩, hCancel]
      dsimp only [θ]
      ring
    have hDom : (∫ u in l..r, |gammaWeight m a u / u * f u|) ≤ M * (2 / a) := by
      calc
        _ ≤ M * gammaWeightedIntegral m a l r (fun u => |u - m|) := by
          unfold gammaWeightedIntegral
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_mono_on (hL.trans hR).le
            (gammaWeightedIntegral_intervalIntegrable hm hl (hL.trans hR).le hC).abs
            ((gammaWeightedIntegral_intervalIntegrable hm hl (hL.trans hR).le
              (continuous_id.sub continuous_const).abs.continuousOn).const_mul M)
          intro u hu
          dsimp only [f]
          rw [abs_mul, abs_of_nonneg (div_nonneg (gammaWeight_pos _ _ _).le
            (hl.trans_le hu.1).le), abs_mul]
          calc
            _ ≤ (gammaWeight m a u / u) * (|u - m| * M) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM' u hu) (abs_nonneg _))
                (div_nonneg (gammaWeight_pos _ _ _).le (hl.trans_le hu.1).le)
            _ = _ := by simp only [Pi.sub_apply, id_eq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gammaWeightedIntegral_absDisplacement_le hm
          ha hl hL.le hR.le) hM₀
    have hMbound : |gammaWeightedIntegral m a l r f| ≤ M * (2 / a) :=
      (intervalIntegral.abs_integral_le_integral_abs (hL.trans hR).le).trans hDom
    have hRightBound : |gammaWeightedIntegral m a m r f| ≤ M * (2 / a) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hR.le).trans ?_
      have hi := (gammaWeightedIntegral_intervalIntegrable (a := a) hm hl (hL.trans hR).le hC).abs
      have hI := intervalIntegral.integral_mono_interval hL.le hR.le le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
      exact hI.trans hDom
    obtain ⟨hθ₀, hθ₁⟩ := truncatedGammaFraction_nonneg_le_one (a := a) hm hl (hL.trans hR) hw
    have hAbs : |truncatedGammaDifference m a l r m f| ≤ M * (2 / a) + M * (2 / a) := by
      unfold truncatedGammaDifference
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hθ₀]
      refine add_le_add hRightBound ?_
      exact (mul_le_mul_of_nonneg_left hMbound hθ₀).trans (mul_le_of_le_one_left (by
        positivity) hθ₁)
    rw [truncatedGammaNormalizedDifference, hD, gammaWeight, gammaPhase_center hm, mul_zero,
      Real.exp_zero, div_one, abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left hAbs ha.le).trans_eq ?_
    field_simp [ha.ne']
    ring
  · refine ⟨2 * C / (w - m), ?_⟩
    intro a ha
    let Q := gammaWeightedIntegral m a w r (fun _ => 1)
    let W := gammaWeightedIntegral m a l r (fun _ => 1)
    have hW : 0 < W := gammaWeightedIntegral_const_pos hm hl (hL.trans hR)
    have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg hw.2 (fun u hu =>
      mul_nonneg (div_nonneg (gammaWeight_pos _ _ _).le (hm.trans h |>.trans_le hu.1).le)
        zero_le_one)
    have hB := norm_gammaWeightedIntegral_le (a := a) hm (hm.trans h) hw.2
      (hp.mono (Icc_subset_Icc_left hw.1)) (fun u hu => hC' u ⟨hw.1.trans hu.1, hu.2⟩)
    have hB' := norm_gammaWeightedIntegral_le (a := a) hm hl (hL.trans hR).le hp hC'
    have hMain : |truncatedGammaDifference m a l r w p| ≤ 2 * C * Q := by
      change |gammaWeightedIntegral m a w r p - Q / W * gammaWeightedIntegral m a l r p| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hQ hW.le)]
      calc
        _ ≤ C * Q + Q / W * (C * W) := add_le_add hB (mul_le_mul_of_nonneg_left hB'
          (div_nonneg hQ hW.le))
        _ = _ := by field_simp [hW.ne']; ring
    have hG := gammaWeight_pos m a w
    rw [truncatedGammaNormalizedDifference, abs_mul, abs_of_pos (div_pos ha hG)]
    refine (mul_le_mul_of_nonneg_left (hMain.trans (mul_le_mul_of_nonneg_left
      (gammaWeightedIntegral_right_le hm ha h hw.2) (by positivity))) (by positivity)).trans_eq ?_
    field_simp [hG.ne', ha.ne', (sub_pos.mpr h).ne']

end DLMF.Statistical.IncompleteBetaGeneral
