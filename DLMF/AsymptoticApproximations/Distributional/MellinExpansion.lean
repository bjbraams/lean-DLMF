/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic

/-!
# Products of Mellin expansions (DLMF §2.6(iv))

Algebraic expansions of the integrand in a Mellin convolution, including the partition of
cross terms between two truncation orders.
-/

public noncomputable section

open Finset

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.6.57: the product of the expansions 2.6.55 and 2.6.56: for `x, t > 0`,
`f(t)h(xt) = ∑_{j,k<n} a_j b_k t^{j+α-1-k-β} x^{-k-β} + ∑_{j<n} a_j t^{j+α-1} h_n(xt)
  + ∑_{k<n} b_k x^{-k-β} t^{-k-β} f_n(t) + f_n(t) h_n(xt)`,
where `f_n = f - ∑_{j<n} a_j t^{j+α-1}` and `h_n = h - ∑_{k<n} b_k t^{-k-β}`. -/
@[dlmf 2.6.E57, dlmf 2.6.E55, dlmf 2.6.E56]
theorem mul_comp_mul_eq_expansion (f h : ℝ → ℂ) (a b : ℕ → ℂ) (α β : ℝ) (n : ℕ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    let fn : ℝ → ℂ := fun t => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
    let hn : ℝ → ℂ := fun t => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ)
    f t * h (x * t) =
      ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
          ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) +
        ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * hn (x * t) +
        ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) * fn t +
        fn t * hn (x * t) := by
  intro fn hn
  set A : ℂ := ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) with hA
  set B : ℂ := ∑ k ∈ range n, b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) with hB
  have hf : f t = A + fn t := by simp only [fn, hA]; ring
  have hh : h (x * t) = B + hn (x * t) := by simp only [hn, hB]; ring
  have hxt : ∀ k : ℕ, (x * t) ^ (-(k : ℝ) - β) = x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) :=
    fun k => Real.mul_rpow hx.le ht.le
  have hAB : A * B = ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
      ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) := by
    rw [hA, hB, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k, show (j : ℝ) + α - 1 - k - β = ((j : ℝ) + α - 1) + (-(k : ℝ) - β) by ring,
      Real.rpow_add ht]
    push_cast
    ring
  have hAh : A * hn (x * t) = ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) *
      hn (x * t) := by rw [hA, Finset.sum_mul]
  have hBf : B * fn t = ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) *
      fn t := by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k]
  rw [hf, hh, ← hAB, ← hAh, ← hBf]
  ring

/-- The subtracted cross terms partition a square into two complementary triangles. -/
theorem mul_eq_mellinConvolution_truncated_sum (p q : ℕ → ℂ) (X Y : ℂ) (n e : ℕ) (he : e ≤ 1) :
    X * Y =
      ∑ j ∈ range n, p j * (Y - ∑ k ∈ range (j + (1 - e)), q k) +
      ∑ k ∈ range n, q k * (X - ∑ j ∈ range (k + e), p j) +
      (X - ∑ j ∈ range n, p j) * (Y - ∑ k ∈ range n, q k) := by
  have hp (j : ℕ) (hj : j ∈ range n) :
      range (j + (1 - e)) = (range n).filter fun k => k < j + (1 - e) := by
    ext k
    simp only [Finset.mem_range, mem_filter] at hj ⊢
    omega
  have hq (k : ℕ) (hk : k ∈ range n) :
      range (k + e) = (range n).filter fun j => j < k + e := by
    ext j
    simp only [Finset.mem_range, mem_filter] at hk ⊢
    omega
  have hdouble :
      (∑ j ∈ range n, p j * ∑ k ∈ range (j + (1 - e)), q k) +
        (∑ k ∈ range n, q k * ∑ j ∈ range (k + e), p j) =
      (∑ j ∈ range n, p j) * ∑ k ∈ range n, q k := by
    calc
      _ = (∑ j ∈ range n, ∑ k ∈ range n, if k < j + (1 - e) then p j * q k else 0) +
          (∑ j ∈ range n, ∑ k ∈ range n, if j < k + e then p j * q k else 0) := by
        congr 1
        · apply sum_congr rfl
          intro j hj
          rw [hp j hj, mul_sum, sum_filter]
        · symm
          rw [sum_comm]
          apply sum_congr rfl
          intro k hk
          rw [hq k hk, mul_sum, sum_filter]
          apply sum_congr rfl
          intro j _
          simp only [mul_comm]
      _ = _ := by
        rw [← sum_add_distrib, sum_mul]
        apply sum_congr rfl
        intro j _
        rw [← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro k _
        by_cases h : k < j + (1 - e)
        · simp [h, show ¬ j < k + e by omega]
        · simp [h, show j < k + e by omega]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul]
  linear_combination hdouble

end DLMF.AsymptoticApproximations
