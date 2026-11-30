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
  sorry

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
