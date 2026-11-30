/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Uniqueness for convex unit-step recurrences

Two convex real functions on the positive ray that have the same unit increments and
agree at one agree everywhere, provided the discrete second differences at the positive
integers tend to zero. No differentiability, continuity, or prescribed rate of growth is
assumed. The proof uses Mathlib's convex secant-slope inequalities to squeeze the
fractional-interval differences, and then the common recurrence extends the equality.

The main theorem is
`ConvexOn.eqOn_of_add_one_sub_eq_of_tendsto_secondDifference`.
-/

public section
open Filter Set
open scoped Topology
/-- Convex real functions on the positive ray with the same unit increments agree when
 their values at one agree and the discrete second differences at positive integers tend
 to zero. The values at nonpositive arguments are unrestricted. -/
theorem ConvexOn.eqOn_of_add_one_sub_eq_of_tendsto_secondDifference {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioi 0) f) (hg : ConvexOn ℝ (Ioi 0) g)
    (hstep : ∀ x : ℝ, 0 < x → f (x + 1) - f x = g (x + 1) - g x)
    (hone : f 1 = g 1)
    (hlim : Tendsto (fun n : ℕ => f ((n : ℝ) + 3) - 2 * f ((n : ℝ) + 2) +
      f ((n : ℝ) + 1)) atTop (𝓝 0)) : EqOn f g (Ioi 0) := by
  have hshift (x : ℝ) (hx : 0 < x) (n : ℕ) :
      f (x + n) - g (x + n) = f x - g x := by
    induction n with
    | zero => simp only [Nat.cast_zero, add_zero]
    | succ n ih =>
      have hp : 0 < x + n := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)
      have hs := hstep (x + n) hp
      simp only [Nat.cast_succ, ← add_assoc]
      linarith
  have hnat (n : ℕ) : f ((n : ℝ) + 1) = g ((n : ℝ) + 1) := by
    have he := hshift 1 (by norm_num) n
    rw [add_comm 1, hone, sub_self] at he
    exact sub_eq_zero.mp he
  have hbase (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : f x = g x := by
    have hinc (F : ℝ → ℝ) (hF : ConvexOn ℝ (Ioi 0) F) (n : ℕ) :
        x * (F ((n : ℝ) + 2) - F ((n : ℝ) + 1)) ≤
          F ((n : ℝ) + 2 + x) - F ((n : ℝ) + 2) ∧
        F ((n : ℝ) + 2 + x) - F ((n : ℝ) + 2) ≤
          x * (F ((n : ℝ) + 3) - F ((n : ℝ) + 2)) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlo := hF.slope_mono_adjacent (x := (n : ℝ) + 1) (y := (n : ℝ) + 2)
        (z := (n : ℝ) + 2 + x) (by simp only [Set.mem_Ioi]; linarith [hn])
        (by simp only [Set.mem_Ioi]; linarith [hn]) (by linarith [hn]) (by linarith [hn])
      have hn2 : (n : ℝ) + 2 ∈ Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; linarith [hn]
      have hn3 : (n : ℝ) + 3 ∈ Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi]; linarith [hn]
      have hhi := hF.2 hn2 hn3 (by linarith : 0 ≤ 1 - x) hx.le (by ring)
      have he : (1 - x) * ((n : ℝ) + 2) + x * ((n : ℝ) + 3) =
          (n : ℝ) + 2 + x := by ring
      have hd1 : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
      have hdx : ((n : ℝ) + 2 + x) - ((n : ℝ) + 2) = x := by ring
      rw [hd1, hdx, div_one] at hlo
      have hlo' := (le_div_iff₀ hx).mp hlo
      simp only [smul_eq_mul, he] at hhi
      constructor <;> nlinarith
    have habs (n : ℕ) : |f x - g x| ≤ x * (f ((n : ℝ) + 3) -
        2 * f ((n : ℝ) + 2) + f ((n : ℝ) + 1)) := by
      have hfn := hinc f hf n
      have hgn := hinc g hg n
      have h1 := hnat n
      have h2 := hnat (n + 1)
      have h3 := hnat (n + 2)
      have hsh := hshift x hx (n + 2)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h2 h3 hsh
      have hp1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      have hp2 : (n : ℝ) + 2 + 1 = (n : ℝ) + 3 := by ring
      rw [hp1] at h2
      rw [hp2] at h3
      rw [← h1, ← h2, ← h3] at hgn
      have hsh' : f ((n : ℝ) + 2 + x) - g ((n : ℝ) + 2 + x) =
          f x - g x := by simpa only [add_comm x] using hsh
      exact abs_le.mpr ⟨by linarith [hfn.1, hgn.2], by linarith [hfn.2, hgn.1]⟩
    have hl := hlim.const_mul x
    simp only [mul_zero] at hl
    have hz : |f x - g x| ≤ 0 := ge_of_tendsto hl (Eventually.of_forall habs)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  have hall : ∀ m : ℕ, ∀ x : ℝ, 0 < x → x ≤ m + 1 → f x = g x := by
    intro m
    induction m with
    | zero =>
      intro x hx hx1
      exact hbase x hx (by simpa only [Nat.cast_zero, zero_add] using hx1)
    | succ m ih =>
      intro x hx hxm
      rcases le_or_gt x 1 with hx1 | hx1
      · exact hbase x hx hx1
      · have hs := hstep (x - 1) (by linarith)
        have hi := ih (x - 1) (by linarith) (by push_cast at hxm; linarith)
        rw [sub_add_cancel] at hs
        linarith
  intro x hx
  exact hall ⌈x⌉₊ x hx (by have := Nat.le_ceil x; linarith)
