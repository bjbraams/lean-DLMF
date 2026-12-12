module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Energy identities for tridiagonal recurrences

When a tridiagonal eigenvector equation is summed over a finite block, the two edges
of the block are the only terms involving exterior coordinates.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace DLMF.Mathieu

/-- Finite tridiagonal energy identity including both boundary terms. -/
private theorem tridiagonal_energy_range_succ {lam p : ℝ} {d b u : ℕ → ℝ}
    (hu : ∀ k, lam * u k = d k * u k + b k * u (k + 1) +
      (if k = 0 then p else b (k - 1) * u (k - 1))) (N : ℕ) :
    lam * (∑ k ∈ range (N + 1), u k ^ 2) =
      (∑ k ∈ range (N + 1), d k * u k ^ 2) +
      2 * (∑ k ∈ range N, b k * u k * u (k + 1)) + p * u 0 + b N * u N * u (N + 1) := by
  have H (k : ℕ) := congrArg (fun x : ℝ => x * u k) (hu k)
  simp only [add_mul, mul_assoc, ← sq] at H
  have hs := sum_congr (s₁ := range (N + 1)) rfl (fun k _ => H k)
  simp only [← mul_assoc, sum_add_distrib, ← mul_sum] at hs
  rw [sum_range_succ' (f := fun k => (if k = 0 then p else b (k - 1) * u (k - 1)) * u k)] at hs
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs
  have he (k : ℕ) : b k * u (k + 1) * u k = b k * u k * u (k + 1) := by ring
  simp_rw [he] at hs
  rw [sum_range_succ (f := fun k => b k * u k * u (k + 1))] at hs
  linarith

/-- Bound the internal off diagonal energy by the squared mass. -/
private theorem abs_tridiagonal_internal_energy_le {b u : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ k, |b k| ≤ M) (N : ℕ) :
    |2 * ∑ k ∈ range N, b k * u k * u (k + 1)| ≤
      2 * M * (∑ k ∈ range (N + 1), u k ^ 2) := by
  have h (k : ℕ) : |2 * (b k * u k * u (k + 1))| ≤ M * (u k ^ 2 + u (k + 1) ^ 2) := by
    have H : 2 * (|u k| * |u (k + 1)|) ≤ u k ^ 2 + u (k + 1) ^ 2 := by
      nlinarith [sq_nonneg (|u k| - |u (k + 1)|), sq_abs (u k), sq_abs (u (k + 1))]
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ = |b k| * (2 * (|u k| * |u (k + 1)|)) := by ring
      _ ≤ M * (2 * (|u k| * |u (k + 1)|)) :=
        mul_le_mul_of_nonneg_right (hb k) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left H hM
  have hs₀ : (∑ k ∈ range N, u k ^ 2) ≤ ∑ k ∈ range (N + 1), u k ^ 2 := by
    rw [sum_range_succ (f := fun k => u k ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs₁ : (∑ k ∈ range N, u (k + 1) ^ 2) ≤ ∑ k ∈ range (N + 1), u k ^ 2 := by
    rw [sum_range_succ' (f := fun k => u k ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range N, |2 * (b k * u k * u (k + 1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, M * (u k ^ 2 + u (k + 1) ^ 2) := sum_le_sum (fun k _ => h k)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      nlinarith [mul_le_mul_of_nonneg_left hs₀ hM, mul_le_mul_of_nonneg_left hs₁ hM]

/-- Upper energy estimate on an initial finite interval. -/
private theorem tridiagonal_energy_range_succ_upper {lam p M B : ℝ} {d b u : ℕ → ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, |b k| ≤ M)
    (hu : ∀ k, lam * u k = d k * u k + b k * u (k + 1) +
      (if k = 0 then p else b (k - 1) * u (k - 1))) {N : ℕ} (hB : ∀ k ≤ N, d k ≤ B) :
    lam * (∑ k ∈ range (N + 1), u k ^ 2) - p * u 0 - b N * u N * u (N + 1) ≤
      (B + 2 * M) * (∑ k ∈ range (N + 1), u k ^ 2) := by
  have hd : (∑ k ∈ range (N + 1), d k * u k ^ 2) ≤
      B * ∑ k ∈ range (N + 1), u k ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (hB k (Nat.le_of_lt_succ (mem_range.mp hk))) (sq_nonneg _))
  have hi := le_abs_self _ |>.trans (abs_tridiagonal_internal_energy_le (u := u) hM hb N)
  rw [tridiagonal_energy_range_succ hu N]
  linarith

/-- Lower energy estimate on an initial finite interval. -/
private theorem tridiagonal_energy_range_succ_lower {lam p M A : ℝ} {d b u : ℕ → ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, |b k| ≤ M)
    (hu : ∀ k, lam * u k = d k * u k + b k * u (k + 1) +
      (if k = 0 then p else b (k - 1) * u (k - 1))) {N : ℕ} (hA : ∀ k ≤ N, A ≤ d k) :
    (A - 2 * M) * (∑ k ∈ range (N + 1), u k ^ 2) ≤
      lam * (∑ k ∈ range (N + 1), u k ^ 2) - p * u 0 - b N * u N * u (N + 1) := by
  have hd : A * (∑ k ∈ range (N + 1), u k ^ 2) ≤
      ∑ k ∈ range (N + 1), d k * u k ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (hA k (Nat.le_of_lt_succ (mem_range.mp hk))) (sq_nonneg _))
  have hi := neg_le_of_abs_le (abs_tridiagonal_internal_energy_le (u := u) hM hb N)
  rw [tridiagonal_energy_range_succ hu N]
  linarith

/-- Pass the lower tridiagonal energy estimate to an infinite series. -/
private theorem tridiagonal_energy_tsum_lower {lam p M A : ℝ} {d b u : ℕ → ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, |b k| ≤ M)
    (hu : ∀ k, lam * u k = d k * u k + b k * u (k + 1) +
      (if k = 0 then p else b (k - 1) * u (k - 1)))
    (hs : Summable fun k => u k ^ 2) (hA : ∀ k, A ≤ d k) :
    (A - 2 * M) * (∑' k, u k ^ 2) ≤ lam * (∑' k, u k ^ 2) - p * u 0 := by
  have hsum : Tendsto (fun N => ∑ k ∈ range (N + 1), u k ^ 2) atTop (𝓝 (∑' k, u k ^ 2)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hnorm : Tendsto (fun k => |u k|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
  have hbd : Tendsto (fun k => b k * u k * u (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => M * (|u k| * |u (k + 1)|)) ?_ ?_
    · exact Eventually.of_forall fun k => by
        simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (hb k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [mul_zero, Function.comp_def] using
        (hnorm.mul (hnorm.comp (tendsto_add_atTop_nat 1))).const_mul M
  have hlim := ((hsum.const_mul lam).sub_const (p * u 0)).sub hbd
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto (hsum.const_mul (A - 2 * M)) hlim
    (Eventually.of_forall fun N => tridiagonal_energy_range_succ_lower hM hb hu (fun k _ => hA k))

/-- Lower bound on the tail energy including the boundary coupling. -/
private theorem tridiagonal_energy_tail_lower {lam M A : ℝ} {d b u : ℕ → ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, |b k| ≤ M)
    (hu : ∀ k, lam * u k = d k * u k + b k * u (k + 1) +
      (if k = 0 then 0 else b (k - 1) * u (k - 1)))
    (hs : Summable fun k => u k ^ 2) {N : ℕ} (hA : ∀ k > N, A ≤ d k) :
    (A - 2 * M) * (∑' k, u (k + N + 1) ^ 2) ≤
      lam * (∑' k, u (k + N + 1) ^ 2) - b N * u N * u (N + 1) := by
  let v (k : ℕ) := u (k + N + 1)
  let d' (k : ℕ) := d (k + N + 1)
  let b' (k : ℕ) := b (k + N + 1)
  have hv (k : ℕ) : lam * v k = d' k * v k + b' k * v (k + 1) +
      (if k = 0 then b N * u N else b' (k - 1) * v (k - 1)) := by
    obtain rfl | hk := eq_or_ne k 0
    · simpa [v, d', b', Nat.add_assoc, add_comm N 1] using hu (N + 1)
    · have h₀ : k + N + 1 ≠ 0 := by omega
      simpa only [v, d', b', h₀, hk, ↓reduceIte,
        show k + 1 + N + 1 = k + N + 1 + 1 by omega,
        show k - 1 + N + 1 = k + N + 1 - 1 by omega] using hu (k + N + 1)
  have hvs : Summable (fun k => v k ^ 2) := by
    simpa only [v, Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr hs
  simpa only [v, zero_add] using tridiagonal_energy_tsum_lower hM
    (fun k => hb (k + N + 1)) hv hvs (fun k => hA (k + N + 1) (by omega))

end DLMF.Mathieu
