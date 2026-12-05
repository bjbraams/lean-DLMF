/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A zero-free parabola for a three-term recurrence

Andrews, Askey and Roy, *Special Functions*, Theorem 4.16.1, pp. 231–233. This is the general
recurrence theorem,
rather than just its power-series partial-sum specialization.
-/

public noncomputable section
namespace Complex

/-- Saff–Varga's zero-free parabola for all retained recurrence polynomials.
Andrews–Askey–Roy, Theorem 4.16.1. A positive lower bound for the printed minimum
is equivalent and avoids a special convention when the index set is empty. -/
theorem recurrence_ne_zero_of_mem_parabolicRegion {p : ℤ → ℂ → ℂ}
    {b c : ℕ → ℝ} {N : ℕ} {alpha : ℝ}
    (hneg : ∀ z, p (-1) z = 0) (hzero : ∃ a : ℂ, a ≠ 0 ∧ ∀ z, p 0 z = a)
    (hbzero : b 0 = 0) (hpositive : ∀ k ∈ Finset.Icc 1 N, 0 < b k ∧ 0 < c k)
    (hrec : ∀ k ∈ Finset.Icc 1 N, ∀ z,
      p (k : ℤ) z = (1 + z / b k) * p ((k : ℤ) - 1) z -
        (z / c k) * p ((k : ℤ) - 2) z)
    (halpha : 0 < alpha)
    (hbound : ∀ k ∈ Finset.Icc 1 N, alpha ≤ b k * (1 - b (k - 1) / c k))
    {z : ℂ} (hz : z.im ^ 2 < 4 * alpha * (z.re + alpha)) :
    ∀ k ≤ N, p (k : ℤ) z ≠ 0 := by
  have hx : 0 < z.re + alpha := by nlinarith [sq_nonneg z.im]
  have key : ∀ k ≤ N, p (k : ℤ) z ≠ 0 ∧ (z * p ((k : ℤ) - 1) z / p k z).re ≤ b k := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, ha, hp⟩ := hzero
      simp [hp, ha, hneg, hbzero]
    | succ k ih =>
      intro hk
      obtain ⟨hpk, hν⟩ := ih (by omega)
      have hmem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, hk⟩
      obtain ⟨hb, hc⟩ := hpositive _ hmem
      have hal := hbound _ hmem
      rw [Nat.add_sub_cancel] at hal
      have hr := hrec _ hmem z
      push_cast at hr
      rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring] at hr
      set ν := z * p ((k : ℤ) - 1) z / p k z with hνdef
      set e : ℂ := b (k + 1) - (b (k + 1) / c (k + 1) : ℝ) * ν with hedef
      have hbC : (b (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      have hcC : (c (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hw : p ((k : ℤ) + 1) z = (z + e) * p k z / b (k + 1) := by
        rw [hr, hedef, hνdef]
        push_cast
        field_simp
        ring
      have hre : e.re = b (k + 1) - b (k + 1) / c (k + 1) * ν.re := by
        simp [hedef]
      have he1 : alpha ≤ e.re := by
        have h1 : b (k + 1) / c (k + 1) * ν.re ≤ b (k + 1) / c (k + 1) * b k :=
          mul_le_mul_of_nonneg_left hν (div_nonneg hb.le hc.le)
        have h2 : b (k + 1) * (1 - b k / c (k + 1)) = b (k + 1) - b (k + 1) / c (k + 1) * b k := by
          ring
        linarith
      have hpos : 0 < e.re * (z.re + e.re) + e.im * (z.im + e.im) := by
        nlinarith [sq_nonneg (2 * e.im + z.im), mul_nonneg (sub_nonneg.2 he1)
          (show 0 ≤ z.re + e.re + alpha by linarith)]
      have hw0 : z + e ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.zero_re] at this
        linarith
      push_cast
      refine ⟨?_, ?_⟩
      · rw [hw]
        exact div_ne_zero (mul_ne_zero hw0 hpk) hbC
      · rw [hw, show (k : ℤ) + 1 - 1 = k by ring,
          show z * p k z / ((z + e) * p k z / b (k + 1)) = b (k + 1) * (z / (z + e)) by
            field_simp, Complex.re_ofReal_mul]
        have hns : 0 < Complex.normSq (z + e) := Complex.normSq_pos.2 hw0
        have hle : (z / (z + e)).re ≤ 1 := by
          rw [Complex.div_re, ← add_div, div_le_one hns, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im]
          nlinarith
        nlinarith
  exact fun k hk => (key k hk).1

end Complex
