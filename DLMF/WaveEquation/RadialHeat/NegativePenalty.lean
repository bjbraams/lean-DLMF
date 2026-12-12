/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A smooth convex penalty for negative temperatures

The penalty vanishes on the nonnegative axis and equals `x⁴ / (1 + x²)` for `x < 0`.
It is twice continuously differentiable, with nonnegative second derivative, and is
bounded above by `x²` so that mean-square convergence controls the initial energy.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace DLMF.WaveEquation

/-- Cutoff used to smooth the penalty for negative values. -/
private def negativeCutoff (f : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 0 then f x else 0

/-- Derivative of the cutoff. -/
private theorem hasDerivAt_negativeCutoff {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h₀ : f 0 = 0) (h₀' : f' 0 = 0) (x : ℝ) :
    HasDerivAt (negativeCutoff f) (negativeCutoff f' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [negativeCutoff, ite_eq_left hx.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left hy.le
  · rw [negativeCutoff, ite_eq_left (le_refl (0 : ℝ)), h₀']
    have hL : HasDerivWithinAt (negativeCutoff f) 0 (Iic 0) 0 := by
      have h : HasDerivWithinAt (negativeCutoff f) (f' 0) (Iic 0) 0 :=
        (hf 0).hasDerivWithinAt.congr_of_mem (fun y hy => by
          change (if y ≤ 0 then f y else 0) = f y
          exact ite_eq_left hy) (mem_Iic.mpr le_rfl)
      simpa only [h₀'] using h
    have hR : HasDerivWithinAt (negativeCutoff f) 0 (Ici 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        ?_ (mem_Ici.mpr le_rfl)
      intro y hy
      rcases hy.lt_or_eq with h | rfl
      · exact ite_eq_right h.not_ge
      · simp [negativeCutoff, h₀]
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [negativeCutoff, ite_eq_right hx.not_ge]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_right hy.not_ge

/-- The cutoff is continuous. -/
private theorem continuous_negativeCutoff {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0) :
    Continuous (negativeCutoff f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply hf.continuousAt.congr
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (ite_eq_left hy.le).symm
  · have hL : ContinuousWithinAt (negativeCutoff f) (Iic 0) 0 :=
      hf.continuousWithinAt.congr (fun _ hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have hR : ContinuousWithinAt (negativeCutoff f) (Ici 0) 0 :=
      continuousWithinAt_const.congr (fun y hy => by
        rcases hy.lt_or_eq with h | rfl
        · exact ite_eq_right h.not_ge
        · simp [negativeCutoff, h₀]) (by simp [negativeCutoff, h₀])
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
  · apply continuousAt_const.congr
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (ite_eq_right hy.not_ge).symm

/-- Penalty formula on the negative half-line. -/
private def negativePenaltyRaw (x : ℝ) : ℝ := x ^ 2 - 1 + (1 + x ^ 2)⁻¹

/-- First derivative formula on the negative half-line. -/
private def negativePenaltyRawDeriv (x : ℝ) : ℝ := 2 * x - (2 * x) / (1 + x ^ 2) ^ 2

/-- Second derivative formula on the negative half-line. -/
private def negativePenaltyRawSecond (x : ℝ) : ℝ :=
  2 - 2 / (1 + x ^ 2) ^ 2 + 8 * x ^ 2 / (1 + x ^ 2) ^ 3

/-- Penalty vanishing on nonnegative arguments. -/
private def negativePenalty : ℝ → ℝ := negativeCutoff negativePenaltyRaw

/-- First derivative of the extended penalty. -/
private def negativePenaltyDeriv : ℝ → ℝ := negativeCutoff negativePenaltyRawDeriv

/-- Second derivative of the extended penalty. -/
private def negativePenaltySecond : ℝ → ℝ := negativeCutoff negativePenaltyRawSecond

/-- The extended penalty has its prescribed derivative across zero. -/
private theorem hasDerivAt_negativePenalty (x : ℝ) :
    HasDerivAt negativePenalty (negativePenaltyDeriv x) x := by
  refine hasDerivAt_negativeCutoff (fun y => ?_) (by norm_num [negativePenaltyRaw])
    (by norm_num [negativePenaltyRawDeriv]) x
  have hd := (hasDerivAt_pow 2 y)
  have hZ : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * y) y := by
    simpa using hd.const_add (1 : ℝ)
  have hy : 1 + y ^ 2 ≠ 0 := by positivity
  change HasDerivAt (fun x : ℝ => x ^ 2 - 1 + (1 + x ^ 2)⁻¹) _ y
  refine ((hd.sub_const 1).add (HasDerivAt.inv hZ hy)).congr_deriv ?_
  simp only [negativePenaltyRawDeriv, Nat.cast_ofNat]
  ring

/-- The extended derivative is differentiable across zero. -/
private theorem hasDerivAt_negativePenaltyDeriv (x : ℝ) :
    HasDerivAt negativePenaltyDeriv (negativePenaltySecond x) x := by
  refine hasDerivAt_negativeCutoff (fun y => ?_) (by norm_num [negativePenaltyRawDeriv])
    (by norm_num [negativePenaltyRawSecond]) x
  have h₂ : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
    simpa using (hasDerivAt_id y).const_mul 2
  have hZ : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (1 : ℝ)
  have hd := HasDerivAt.pow hZ 2
  have hne : 1 + y ^ 2 ≠ 0 := by positivity
  refine (h₂.sub (h₂.div hd (pow_ne_zero 2 hne))).congr_deriv ?_
  simp only [negativePenaltyRawSecond, Nat.cast_ofNat, Pi.pow_apply]
  field_simp [hne]
  ring

/-- The second derivative of the penalty is continuous. -/
private theorem continuous_negativePenaltySecond : Continuous negativePenaltySecond :=
  continuous_negativeCutoff
    (by
      have h₂ : ∀ x : ℝ, (1 + x ^ 2) ^ 2 ≠ 0 := by intro x; positivity
      have h₃ : ∀ x : ℝ, (1 + x ^ 2) ^ 3 ≠ 0 := by intro x; positivity
      unfold negativePenaltyRawSecond
      fun_prop (disch := assumption))
    (by norm_num [negativePenaltyRawSecond])

/-- Alternative expression for the negative-side formula. -/
private theorem negativePenaltyRaw_eq (x : ℝ) :
    negativePenaltyRaw x = x ^ 4 / (1 + x ^ 2) := by
  dsimp only [negativePenaltyRaw]
  field_simp [show 1 + x ^ 2 ≠ 0 by positivity]
  ring

/-- The penalty is everywhere nonnegative. -/
private theorem negativePenalty_nonneg (x : ℝ) : 0 ≤ negativePenalty x := by
  rw [negativePenalty, negativeCutoff, negativePenaltyRaw_eq]
  split_ifs <;> positivity

/-- The penalty is bounded by the square of its argument. -/
private theorem negativePenalty_le_sq (x : ℝ) : negativePenalty x ≤ x ^ 2 := by
  rw [negativePenalty, negativeCutoff]
  split_ifs
  · dsimp only [negativePenaltyRaw]
    have h : (1 + x ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    linarith
  · positivity

/-- The penalty detects precisely the nonnegative half-line by its zero set. -/
private theorem negativePenalty_eq_zero_iff (x : ℝ) : negativePenalty x = 0 ↔ 0 ≤ x := by
  rw [negativePenalty, negativeCutoff, negativePenaltyRaw_eq]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h₄ : 0 < x ^ 4 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
      exact sq_pos_of_pos (sq_pos_of_ne_zero hx.ne)
    have h := div_pos h₄ (by positivity : 0 < 1 + x ^ 2)
    simp [hx.le, h.ne', hx.not_ge]
  · norm_num
  · simp [hx.not_ge, hx.le]

/-- The first derivative vanishes on nonnegative inputs. -/
private theorem negativePenaltyDeriv_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    negativePenaltyDeriv x = 0 := by
  rcases hx.lt_or_eq with h | rfl
  · simp [negativePenaltyDeriv, negativeCutoff, h.not_ge]
  · norm_num [negativePenaltyDeriv, negativeCutoff, negativePenaltyRawDeriv]

/-- Nonnegativity of the second derivative gives convexity. -/
private theorem negativePenaltySecond_nonneg (x : ℝ) : 0 ≤ negativePenaltySecond x := by
  rw [negativePenaltySecond, negativeCutoff]
  split_ifs
  · dsimp only [negativePenaltyRawSecond]
    have hden : 1 ≤ (1 + x ^ 2) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
    exact add_nonneg (sub_nonneg.mpr (div_le_self (by norm_num) hden)) (by positivity)
  · exact le_rfl

end DLMF.WaveEquation
