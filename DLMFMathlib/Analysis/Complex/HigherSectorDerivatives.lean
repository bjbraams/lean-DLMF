/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Complex.Sector
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Liouville

/-!
# Arbitrary-order derivative bounds inside sectors

Olver, *Asymptotics and Special Functions*, Chapter 1, Theorem 4.2, pp. 9–10.. A function
holomorphic in the open sector `|arg (z e^{-iθ})| < ω`, `‖z‖ > R`, and bounded there by a
multiple of `‖z‖^p` has `m`-th derivative bounded by a multiple of `‖z‖^(p - m)` in every
properly smaller closed sector `|arg (z e^{-iθ})| ≤ η`. The circle radius in Cauchy's estimate
(Mathlib's `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) is a fixed positive
multiple of `‖z‖`, so the constant is independent of the radial cutoff and of the function;
this also gives the little-o form.

## Main results

* `Complex.exists_pos_norm_iteratedDeriv_le_of_sector_bound`: Cauchy's estimate with a uniform
  constant.
* `Complex.norm_iteratedDeriv_le_of_sector_bound`: the same with the explicit constant of
  Olver's proof.
* `Complex.isBigO_iteratedDeriv_of_sector`, `Complex.isLittleO_iteratedDeriv_of_sector`: the
  big-oh and little-oh forms.
-/

public noncomputable section

open Set Metric Filter Asymptotics
open scoped Real

namespace Complex

/-- Cauchy's estimate for the `m`-th derivative transfers a power bound in an open sector to the
power lowered by `m` in an interior closed sector. The constant is independent of the function
and the radial cutoff. -/
theorem exists_pos_norm_iteratedDeriv_le_of_sector_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {ω ω' : ℝ} (hω : ω ≤ π)
    (hωω' : ω' < ω) (θ ν : ℝ) (m : ℕ) : ∃ K > 0, ∀ (f : ℂ → F) (A B : ℝ), 0 ≤ B →
      DifferentiableOn ℂ f {w | A < ‖w‖ ∧ |(w * exp (-(θ * I))).arg| < ω} →
      (∀ w, A < ‖w‖ → |(w * exp (-(θ * I))).arg| < ω → ‖f w‖ ≤ B * ‖w‖ ^ ν) →
      ∀ z : ℂ, 2 * max A 0 < ‖z‖ → |(z * exp (-(θ * I))).arg| ≤ ω' →
        ‖iteratedDeriv m f z‖ ≤ K * B * ‖z‖ ^ (ν - m) := by
  obtain ⟨c, hc, _hc2, hb⟩ := exists_pos_forall_closedBall_rotated_arg_lt hω hωω' θ
  refine ⟨m.factorial * 2 ^ |ν| / c ^ m, by positivity, fun f A B hB hf hbound z hz harg => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith [le_max_right A 0]
  have hsub : closedBall z (c * ‖z‖) ⊆ {w | A < ‖w‖ ∧ |(w * exp (-(θ * I))).arg| < ω} := by
    intro w hw
    have h := hb z hz0 harg w hw
    exact ⟨by linarith [le_max_left A 0, h.2.1], h.1⟩
  have hd := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (mul_pos hc hz0)
    (hf.diffContOnCl_ball hsub) (C := B * 2 ^ |ν| * ‖z‖ ^ ν) (fun w hw => by
      have hwc := sphere_subset_closedBall hw
      have h := hb z hz0 harg w hwc
      calc ‖f w‖ ≤ B * ‖w‖ ^ ν := hbound w (hsub hwc).1 h.1
        _ ≤ B * (2 ^ |ν| * ‖z‖ ^ ν) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_two_rpow_abs_mul hz0 h.2.1 h.2.2) hB
        _ = B * 2 ^ |ν| * ‖z‖ ^ ν := by ring)
  refine hd.trans_eq ?_
  rw [Real.rpow_sub hz0, Real.rpow_natCast, mul_pow]
  field_simp

/-- Eventual form of `exists_pos_norm_iteratedDeriv_le_of_sector_bound` along the sectorial
filters at infinity. -/
theorem exists_pos_eventually_norm_iteratedDeriv_le_of_sector {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {ω η : ℝ} (hηω : η < ω) (hω : ω ≤ π) (θ p R : ℝ)
    (m : ℕ) : ∃ K > 0, ∀ (f : ℂ → F) (B : ℝ), 0 ≤ B →
      DifferentiableOn ℂ f {z | R < ‖z‖ ∧ |arg (z * exp (-(θ * I)))| < ω} →
      (∀ᶠ z in comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z | |arg (z * exp (-(θ * I)))| < ω},
        ‖f z‖ ≤ B * ‖z‖ ^ p) →
      ∀ᶠ z in comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z | |arg (z * exp (-(θ * I)))| ≤ η},
        ‖iteratedDeriv m f z‖ ≤ K * B * ‖z‖ ^ (p - m) := by
  obtain ⟨K, hK, hder⟩ := exists_pos_norm_iteratedDeriv_le_of_sector_bound (F := F) hω hηω θ p m
  refine ⟨K, hK, fun f B hB hf hev => ?_⟩
  rw [eventually_inf_principal, eventually_comap, eventually_atTop] at hev
  obtain ⟨A, hA⟩ := hev
  set A' := max A R
  have hbd (w : ℂ) (hw : A' < ‖w‖) (harg : |arg (w * exp (-(θ * I)))| < ω) :
      ‖f w‖ ≤ B * ‖w‖ ^ p :=
    hA ‖w‖ (le_max_left A R |>.trans hw.le) w rfl harg
  have hf' : DifferentiableOn ℂ f {w | A' < ‖w‖ ∧ |arg (w * exp (-(θ * I)))| < ω} :=
    hf.mono fun w hw => ⟨(le_max_right A R).trans_lt hw.1, hw.2⟩
  rw [eventually_inf_principal]
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (2 * max A' 0))] with z hz harg
  exact hder f A' B hB hf' hbd z hz harg

/-- A point within relative distance `c ≤ sin δ / 2` of `1` has argument of absolute value
less than `δ`, for `0 < δ ≤ π / 2`. -/
theorem abs_arg_lt_of_norm_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) {u : ℂ}
    (hu : ‖u - 1‖ ≤ Real.sin δ / 2) : |arg u| < δ := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hs1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  set c := Real.sin δ / 2 with hc
  have him : |u.im| ≤ c := by simpa using (abs_im_le_norm (u - 1)).trans hu
  have hre : 1 - c ≤ u.re := by
    have := (abs_re_le_norm (u - 1)).trans hu
    rw [sub_re, one_re] at this
    linarith [neg_abs_le (u.re - 1)]
  have hre0 : 0 < u.re := by linarith
  have hn : 0 < ‖u‖ := norm_pos_iff.2 fun h => by simp [h] at hre0
  rw [arg_of_re_nonneg hre0.le]
  have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlt : |u.im| / ‖u‖ < Real.sin δ := by
    rw [div_lt_iff₀ hn]
    have h1 : |u.im| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    have h2 : (1 - c) ^ 2 ≤ u.re ^ 2 := pow_le_pow_left₀ (by linarith) hre 2
    have h3 : |u.im| ^ 2 < (Real.sin δ * ‖u‖) ^ 2 := by
      rw [mul_pow, hsq, sq_abs]
      rw [sq_abs] at h1
      have hc0 : 0 < c := by positivity
      have hs2 : Real.sin δ = 2 * c := by rw [hc]; ring
      rw [hs2]
      have e1 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * c ^ 2)
      have e2 := mul_le_mul_of_nonpos_left h1 (by nlinarith : 4 * c ^ 2 - 1 ≤ 0)
      have e3 : 0 < c ^ 2 * (3 - 8 * c + 8 * c ^ 2) := by
        have h38 : 0 < 3 - 8 * c + 8 * c ^ 2 := by nlinarith [sq_nonneg (c - 1 / 2)]
        exact mul_pos (pow_pos hc0 2) h38
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
  have hx : |u.im / ‖u‖| < Real.sin δ := by rwa [abs_div, abs_norm]
  have hδ' : Real.arcsin (Real.sin δ) = δ := Real.arcsin_sin (by linarith) hδ2
  rw [abs_lt] at hx ⊢
  constructor
  · have := Real.arcsin_lt_arcsin (by linarith) hx.1 (by linarith)
    rwa [Real.arcsin_neg, hδ'] at this
  · have := Real.arcsin_lt_arcsin (by linarith) hx.2 hs1
    rwa [hδ'] at this

/-- Explicit relative discs around points of a closed rotated sector `|arg (z e^{-iθ})| ≤ η`
stay in the open sector `|arg (w e^{-iθ})| < ω`, with radius factor
`sin (min (ω - η) (π / 2)) / 2`, and norms in the disc comparable to the centre norm. -/
theorem closedBall_mem_rotated_sector_of_sin_div_two {ω η : ℝ} (hη : 0 ≤ η) (hηω : η < ω)
    (hω : ω ≤ π) (θ : ℝ) {z : ℂ} (hz : 0 < ‖z‖) (harg : |arg (z * exp (-(θ * I)))| ≤ η)
    {w : ℂ} (hw : w ∈ closedBall z (Real.sin (min (ω - η) (π / 2)) / 2 * ‖z‖)) :
    |arg (w * exp (-(θ * I)))| < ω ∧ ‖z‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  set δ := min (ω - η) (π / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hδ2 : δ ≤ π / 2 := min_le_right _ _
  have hs1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  rw [mem_closedBall, dist_eq_norm] at hw
  set u := w / z
  have hu : ‖u - 1‖ ≤ Real.sin δ / 2 := by
    rw [show u - 1 = (w - z) / z by simp only [u]; field_simp, norm_div, div_le_iff₀ hz]
    exact hw
  have hu0 : u ≠ 0 := by
    rintro h
    rw [h, zero_sub, norm_neg, norm_one] at hu
    linarith
  have harg_u := abs_arg_lt_of_norm_sub_one_le hδ hδ2 hu
  have hδω : δ ≤ ω - η := min_le_left _ _
  have hz' : z * exp (-(θ * I)) ≠ 0 := mul_ne_zero hz0 (exp_ne_zero _)
  have hw' : w * exp (-(θ * I)) = z * exp (-(θ * I)) * u := by
    simp only [u]; field_simp
  have hsum := abs_add_le (arg (z * exp (-(θ * I)))) (arg u)
  have hmul : arg (w * exp (-(θ * I))) = arg (z * exp (-(θ * I))) + arg u := by
    rw [hw']
    refine arg_mul hz' hu0 ⟨?_, ?_⟩ <;>
      linarith [neg_abs_le (arg (z * exp (-(θ * I))) + arg u),
        le_abs_self (arg (z * exp (-(θ * I))) + arg u)]
  have hc2 : Real.sin δ / 2 * ‖z‖ ≤ ‖z‖ / 2 := by nlinarith
  have ht1 := norm_le_norm_add_norm_sub z w
  have ht2 := norm_le_norm_add_norm_sub w z
  rw [norm_sub_rev] at ht1
  refine ⟨?_, by linarith, by linarith⟩
  rw [hmul]
  linarith

/-- Explicit arbitrary-order Cauchy estimate inside a properly smaller rotated sector, with the
radius factor `c = sin (min (ω - η) (π / 2)) / 2`: half the sine of the angular margin, capped at
a right angle. Olver, Chapter 1, Theorem 4.2, pp. 9–10. -/
theorem norm_iteratedDeriv_le_of_sector_bound {ω η : ℝ}
    (hη : 0 ≤ η) (hηω : η < ω) (hω : ω ≤ Real.pi)
    (θ p R B : ℝ) (hB : 0 ≤ B) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f
      {z | R < ‖z‖ ∧ |arg (z * exp (-(θ * I)))| < ω})
    (hbound : ∀ z : ℂ, R < ‖z‖ → |arg (z * exp (-(θ * I)))| < ω →
      ‖f z‖ ≤ B * ‖z‖ ^ p) (m : ℕ) {z : ℂ}
    (hz : 2 * max R 0 < ‖z‖) (harg : |arg (z * exp (-(θ * I)))| ≤ η) :
    let c := Real.sin (min (ω - η) (Real.pi / 2)) / 2
    ‖iteratedDeriv m f z‖ ≤
      (m.factorial : ℝ) * (2 : ℝ) ^ |p| / c ^ m * B * ‖z‖ ^ (p - m) := by
  intro c
  have hc : 0 < c := div_pos (Real.sin_pos_of_pos_of_lt_pi
    (lt_min (by linarith) (by linarith [Real.pi_pos]))
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))) two_pos
  have hz0 : 0 < ‖z‖ := by linarith [le_max_right R 0]
  have hb := fun w (hw : w ∈ closedBall z (c * ‖z‖)) =>
    closedBall_mem_rotated_sector_of_sin_div_two hη hηω hω θ hz0 harg hw
  have hsub : closedBall z (c * ‖z‖) ⊆ {w | R < ‖w‖ ∧ |(w * exp (-(θ * I))).arg| < ω} := by
    intro w hw
    have h := hb w hw
    exact ⟨by linarith [le_max_left R 0, h.2.1], h.1⟩
  have hd := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (mul_pos hc hz0)
    (hf.diffContOnCl_ball hsub) (C := B * 2 ^ |p| * ‖z‖ ^ p) (fun w hw => by
      have hwc := sphere_subset_closedBall hw
      have h := hb w hwc
      calc ‖f w‖ ≤ B * ‖w‖ ^ p := hbound w (hsub hwc).1 h.1
        _ ≤ B * (2 ^ |p| * ‖z‖ ^ p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_two_rpow_abs_mul hz0 h.2.1 h.2.2) hB
        _ = B * 2 ^ |p| * ‖z‖ ^ p := by ring)
  refine hd.trans_eq ?_
  rw [Real.rpow_sub hz0, Real.rpow_natCast, mul_pow]
  field_simp

/-- Uniform sectorial big-oh estimates differentiate to every fixed order on a properly
interior sector. Olver, Chapter 1, Theorem 4.2, pp. 9–10. -/
theorem isBigO_iteratedDeriv_of_sector {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {ω η : ℝ}
    (hηω : η < ω) (hω : ω ≤ Real.pi) (θ p R : ℝ)
    {f : ℂ → F} (hf : DifferentiableOn ℂ f
      {z | R < ‖z‖ ∧ |arg (z * exp (-(θ * I)))| < ω})
    (hbound : f =O[comap (fun z : ℂ => ‖z‖) atTop ⊓
      𝓟 {z | |arg (z * exp (-(θ * I)))| < ω}] (fun z => ‖z‖ ^ p)) (m : ℕ) :
    iteratedDeriv m f =O[comap (fun z : ℂ => ‖z‖) atTop ⊓
      𝓟 {z | |arg (z * exp (-(θ * I)))| ≤ η}] (fun z => ‖z‖ ^ (p - m)) := by
  obtain ⟨K, -, hK⟩ := exists_pos_eventually_norm_iteratedDeriv_le_of_sector (F := F) hηω hω θ p R m
  obtain ⟨C, hC, hfC⟩ := hbound.exists_nonneg
  refine IsBigO.of_bound (K * C) ((hK f C hC hf (hfC.bound.mono fun z hz => ?_)).mono
    fun z hz => ?_)
  · rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)] at hz
  · rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]

/-- Uniform sectorial little-oh estimates differentiate to every fixed order on a properly
interior sector. Olver, Chapter 1, Theorem 4.2, pp. 9–10. -/
theorem isLittleO_iteratedDeriv_of_sector {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {ω η : ℝ}
    (hηω : η < ω) (hω : ω ≤ Real.pi) (θ p R : ℝ)
    {f : ℂ → F} (hf : DifferentiableOn ℂ f
      {z | R < ‖z‖ ∧ |arg (z * exp (-(θ * I)))| < ω})
    (hbound : f =o[comap (fun z : ℂ => ‖z‖) atTop ⊓
      𝓟 {z | |arg (z * exp (-(θ * I)))| < ω}] (fun z => ‖z‖ ^ p)) (m : ℕ) :
    iteratedDeriv m f =o[comap (fun z : ℂ => ‖z‖) atTop ⊓
      𝓟 {z | |arg (z * exp (-(θ * I)))| ≤ η}] (fun z => ‖z‖ ^ (p - m)) := by
  obtain ⟨K, hK0, hK⟩ := exists_pos_eventually_norm_iteratedDeriv_le_of_sector (F := F) hηω hω θ p
      R m
  refine IsLittleO.of_bound fun ε hε => ?_
  have hε' : 0 < ε / K := div_pos hε hK0
  refine (hK f (ε / K) hε'.le hf ((hbound.bound hε').mono fun z hz => ?_)).mono fun z hz => ?_
  · rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)] at hz
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    calc _ ≤ K * (ε / K) * ‖z‖ ^ (p - m) := hz
      _ = ε * ‖z‖ ^ (p - m) := by field_simp

end Complex
