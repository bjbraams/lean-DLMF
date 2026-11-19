/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Majorants for Frobenius coefficient sequences

The coefficient estimates in Kristensson, *Second Order Differential Equations*,
Chapter 2, Lemmas 2.7–2.9. Theorems are expressed directly in terms of the
coefficient equations, so they apply to any construction of the Frobenius recursion.
The real convolution majorant and its normed-field form retain a general positive
quadratic lower bound for the indicial factors.
-/

@[expose] public section

open scoped BigOperators

/-- A quadratic convolution recurrence has a geometric majorant once its base dominates
its coefficient bound divided by the quadratic lower bound. -/
theorem le_pow_div_pow_of_recurrence_bound {f : ℕ → ℝ} {M C r c : ℝ}
    (hM : 0 ≤ M) (hC : 1 ≤ C) (hr : 0 < r) (hc : 0 < c) (hMC : M ≤ c * C)
    (hf0 : f 0 ≤ 1)
    (hf : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ 2 * f n ≤
      ∑ j ∈ Finset.range n, ((j + 1 : ℝ) * M / r ^ (n - j)) * f j) :
    ∀ n, f n ≤ C ^ n / r ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa only [pow_zero, div_one] using hf0
    have hn1 : 1 ≤ n := hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    apply (mul_le_mul_iff_right₀ (mul_pos hc (sq_pos_of_pos hnR))).mp
    calc
      c * (n : ℝ) ^ 2 * f n ≤
          ∑ j ∈ Finset.range n, ((j + 1 : ℝ) * M / r ^ (n - j)) * f j := hf n hn1
      _ ≤ ∑ j ∈ Finset.range n, c * (n : ℝ) * (C ^ n / r ^ n) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        have hj1 : j + 1 ≤ n := hjn
        have hjR : (j + 1 : ℝ) ≤ n := by exact_mod_cast hj1
        have hpow : C ^ (j + 1) ≤ C ^ n := pow_le_pow_right₀ hC hj1
        have hrad : r ^ j * r ^ (n - j) = r ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hjn.le]
        calc
          ((j + 1 : ℝ) * M / r ^ (n - j)) * f j ≤
              ((j + 1 : ℝ) * M / r ^ (n - j)) * (C ^ j / r ^ j) :=
            mul_le_mul_of_nonneg_left (ih j hjn) (by positivity)
          _ = (j + 1 : ℝ) * M * C ^ j / r ^ n := by
            rw [← hrad]
            field_simp
          _ ≤ (j + 1 : ℝ) * c * C ^ (j + 1) / r ^ n := by
            have hmj : M * C ^ j ≤ c * C ^ (j + 1) := by
              calc
                M * C ^ j ≤ (c * C) * C ^ j :=
                  mul_le_mul_of_nonneg_right hMC (pow_nonneg hCpos.le j)
                _ = c * C ^ (j + 1) := by rw [pow_succ]; ring
            calc
              (j + 1 : ℝ) * M * C ^ j / r ^ n =
                  ((j + 1 : ℝ) / r ^ n) * (M * C ^ j) := by ring
              _ ≤ ((j + 1 : ℝ) / r ^ n) * (c * C ^ (j + 1)) :=
                mul_le_mul_of_nonneg_left hmj (by positivity)
              _ = (j + 1 : ℝ) * c * C ^ (j + 1) / r ^ n := by ring
          _ ≤ c * (n : ℝ) * (C ^ n / r ^ n) := by
            calc
              (j + 1 : ℝ) * c * C ^ (j + 1) / r ^ n ≤
                  (n : ℝ) * c * C ^ n / r ^ n := by gcongr
              _ = c * (n : ℝ) * (C ^ n / r ^ n) := by ring
      _ = c * (n : ℝ) ^ 2 * (C ^ n / r ^ n) := by simp [Finset.sum_const]; ring
/-- A Frobenius convolution recurrence with a quadratic indicial norm lower bound
has a geometric majorant over any normed field. -/
theorem norm_le_pow_div_pow_of_convolution_recurrence
    {𝕜 : Type*} [NormedField 𝕜] {p q a d : ℕ → 𝕜} {α : 𝕜} {M C r c : ℝ}
    (hM : 0 ≤ M) (hC : 1 ≤ C) (hr : 0 < r) (hc : 0 < c) (hMC : M ≤ c * C)
    (ha0 : a 0 = 1)
    (hp : ∀ n, 1 ≤ n → ‖p n‖ ≤ M / r ^ n)
    (hq : ∀ n, 1 ≤ n → ‖α * p n + q n‖ ≤ M / r ^ n)
    (hd : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ 2 ≤ ‖d n‖)
    (hrec : ∀ n : ℕ, 1 ≤ n → d n * a n =
      -∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j))) :
    ∀ n, ‖a n‖ ≤ C ^ n / r ^ n := by
  apply le_pow_div_pow_of_recurrence_bound hM hC hr hc hMC
  · rw [ha0, norm_one]
  intro n hn
  have hkernel (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖(α + j) * p (n - j) + q (n - j)‖ ≤ (j + 1 : ℝ) * M / r ^ (n - j) := by
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : 1 ≤ n - j := by omega
    have hnat : ‖(j : 𝕜)‖ ≤ (j : ℝ) := by
      have hb : ‖j • (1 : 𝕜)‖ ≤ (j : ℝ) * ‖(1 : 𝕜)‖ := norm_nsmul_le
      simpa only [nsmul_one, norm_one, mul_one] using hb
    calc
      ‖(α + j) * p (n - j) + q (n - j)‖ =
          ‖(α * p (n - j) + q (n - j)) + (j : 𝕜) * p (n - j)‖ := by
        congr 1
        ring
      _ ≤ ‖α * p (n - j) + q (n - j)‖ + ‖(j : 𝕜)‖ * ‖p (n - j)‖ := by
        simpa only [norm_mul] using norm_add_le (α * p (n - j) + q (n - j))
          ((j : 𝕜) * p (n - j))
      _ ≤ M / r ^ (n - j) + (j : ℝ) * (M / r ^ (n - j)) :=
        add_le_add (hq _ hk) (mul_le_mul hnat (hp _ hk) (norm_nonneg _) (by positivity))
      _ = (j + 1 : ℝ) * M / r ^ (n - j) := by ring
  have he := congrArg norm (hrec n hn)
  rw [norm_mul, norm_neg] at he
  calc
    c * (n : ℝ) ^ 2 * ‖a n‖ ≤ ‖d n‖ * ‖a n‖ :=
      mul_le_mul_of_nonneg_right (hd n hn) (norm_nonneg _)
    _ = ‖∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j))‖ := he
    _ ≤ ∑ j ∈ Finset.range n, ‖a j‖ * ‖(α + j) * p (n - j) + q (n - j)‖ := by
      simpa only [norm_mul] using norm_sum_le
        (Finset.range n) (fun j => a j * ((α + j) * p (n - j) + q (n - j)))
    _ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℝ) * M / r ^ (n - j)) * ‖a j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_left (hkernel j hj) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- A positive quadratic recurrence denominator bounds any sequence whose linear
convolution kernel is nonnegative and summable. -/
theorem exists_pos_bound_of_summable_convolution_recurrence
    {f w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w)
    (hf : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ 2 * f n ≤
      ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * f j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C := by
  let L := ∑' n, w n
  have hL : 0 ≤ L := tsum_nonneg hw
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (L / c))
  have hNpos : 1 ≤ N := by exact_mod_cast (le_max_left 1 (L / c)).trans hN
  have hLN : L ≤ c * N := by
    have ht := (le_max_right 1 (L / c)).trans hN
    exact (div_le_iff₀ hc).mp ht |>.trans_eq (by ring)
  have hbdd : BddAbove (f '' (Finset.range N : Set ℕ)) :=
    ((Finset.range N).finite_toSet.image f).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  refine ⟨C, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnN : n < N
    · exact (hB (Set.mem_image_of_mem f (Finset.mem_range.mpr hnN))).trans
        (le_max_right 1 B)
    have hNn : N ≤ n := Nat.le_of_not_gt hnN
    have hn : 1 ≤ n := hNpos.trans hNn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hLn : L ≤ c * n := hLN.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hNn) hc.le)
    have hkernel : ∑ j ∈ Finset.range n, w (n - j) ≤ L := by
      have hi : Set.InjOn (fun j : ℕ => n - j) (Finset.range n : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        dsimp only at hij
        omega
      rw [← Finset.sum_image hi]
      exact hsum.sum_le_tsum _ (fun k _ => hw k)
    apply (mul_le_mul_iff_right₀ (mul_pos hc (sq_pos_of_pos hnR))).mp
    calc
      c * (n : ℝ) ^ 2 * f n ≤
          ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * f j := hf n hn
      _ ≤ ∑ j ∈ Finset.range n, (n : ℝ) * C * w (n - j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn := Finset.mem_range.mp hj
        have hjR : (j + 1 : ℝ) ≤ n := by exact_mod_cast (show j + 1 ≤ n from hjn)
        calc
          (j + 1 : ℝ) * w (n - j) * f j ≤ (j + 1 : ℝ) * w (n - j) * C :=
            mul_le_mul_of_nonneg_left (ih j hjn) (mul_nonneg (by positivity) (hw (n - j)))
          _ ≤ (n : ℝ) * C * w (n - j) := by
            nlinarith [mul_le_mul_of_nonneg_right hjR (mul_nonneg hC.le (hw (n - j)))]
      _ = (n : ℝ) * C * (∑ j ∈ Finset.range n, w (n - j)) := by
        rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * C * L :=
        mul_le_mul_of_nonneg_left hkernel (mul_nonneg hnR.le hC.le)
      _ ≤ c * (n : ℝ) ^ 2 * C := by
        nlinarith [mul_le_mul_of_nonneg_left hLn (mul_nonneg hnR.le hC.le)]

/-- Summable weighted coefficient kernels give a geometric coefficient bound for a
Frobenius convolution recurrence with a positive quadratic indicial lower bound. -/
theorem exists_pos_norm_le_div_pow_of_convolution_recurrence
    {𝕜 : Type*} [NormedField 𝕜] {p q a d : ℕ → 𝕜} {α : 𝕜} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hp : Summable (fun n => ‖p n‖ * r ^ n))
    (hq : Summable (fun n => ‖α * p n + q n‖ * r ^ n))
    (hd : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ 2 ≤ ‖d n‖)
    (hrec : ∀ n : ℕ, 1 ≤ n → d n * a n =
      -∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖a n‖ ≤ C / r ^ n := by
  let w := fun n => (‖p n‖ + ‖α * p n + q n‖) * r ^ n
  have hw : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; positivity
  have hsum : Summable w := by
    simpa only [w, add_mul] using hp.add hq
  have hboundrec : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ 2 * (‖a n‖ * r ^ n) ≤
      ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * (‖a j‖ * r ^ j) := by
    intro n hn
    have hkernel (j k : ℕ) :
        ‖(α + j) * p k + q k‖ ≤ (j + 1 : ℝ) * (‖p k‖ + ‖α * p k + q k‖) := by
      have hnat : ‖(j : 𝕜)‖ ≤ (j : ℝ) := by
        have hb : ‖j • (1 : 𝕜)‖ ≤ (j : ℝ) * ‖(1 : 𝕜)‖ := norm_nsmul_le
        simpa only [nsmul_one, norm_one, mul_one] using hb
      calc
        ‖(α + j) * p k + q k‖ = ‖(α * p k + q k) + (j : 𝕜) * p k‖ := by
          congr 1
          ring
        _ ≤ ‖α * p k + q k‖ + ‖(j : 𝕜)‖ * ‖p k‖ := by
          simpa only [norm_mul] using norm_add_le (α * p k + q k) ((j : 𝕜) * p k)
        _ ≤ ‖α * p k + q k‖ + (j : ℝ) * ‖p k‖ := by
          gcongr
        _ ≤ (j + 1 : ℝ) * (‖p k‖ + ‖α * p k + q k‖) := by
          nlinarith [norm_nonneg (p k),
            mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (norm_nonneg (α * p k + q k))]
    have he := congrArg norm (hrec n hn)
    rw [norm_mul, norm_neg] at he
    calc
      c * (n : ℝ) ^ 2 * (‖a n‖ * r ^ n) =
          (c * (n : ℝ) ^ 2 * ‖a n‖) * r ^ n := by ring
      _ ≤ (‖d n‖ * ‖a n‖) * r ^ n := by
        gcongr
        exact hd n hn
      _ = ‖∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j))‖ * r ^ n := by
        rw [he]
      _ ≤ (∑ j ∈ Finset.range n,
          ‖a j‖ * ‖(α + j) * p (n - j) + q (n - j)‖) * r ^ n := by
        gcongr
        simpa only [norm_mul] using norm_sum_le
          (Finset.range n) (fun j => a j * ((α + j) * p (n - j) + q (n - j)))
      _ ≤ (∑ j ∈ Finset.range n,
          ‖a j‖ * ((j + 1 : ℝ) * (‖p (n - j)‖ + ‖α * p (n - j) + q (n - j)‖))) * r ^ n := by
        gcongr with j hj
        exact hkernel j (n - j)
      _ = ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * (‖a j‖ * r ^ j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hrad : r ^ (n - j) * r ^ j = r ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
        dsimp only [w]
        rw [← hrad]
        ring
  obtain ⟨C, hC, hbound⟩ := exists_pos_bound_of_summable_convolution_recurrence
    hc hw hsum hboundrec
  exact ⟨C, hC, fun n => (le_div_iff₀ (pow_pos hr n)).2 (hbound n)⟩


namespace RCLike

/-- A nonresonant shifted quadratic has a positive uniform quadratic norm lower bound
on the positive natural numbers. -/
theorem exists_pos_mul_natCast_sq_le_norm_natCast_mul_sub
    {𝕜 : Type*} [RCLike 𝕜] {δ : 𝕜}
    (hnonres : ∀ n : ℕ, 1 ≤ n → δ ≠ (n : 𝕜)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ 2 ≤ ‖(n : 𝕜) * ((n : 𝕜) - δ)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖δ‖)
  have hbdd : BddAbove ((fun n : ℕ => (n : ℝ) / ‖(n : 𝕜) - δ‖) ''
      (Finset.range N : Set ℕ)) :=
    ((Finset.range N).finite_toSet.image (fun n : ℕ => (n : ℝ) / ‖(n : 𝕜) - δ‖)).bddAbove
  obtain ⟨K₀, hK₀⟩ := hbdd
  let K := max 2 K₀
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hbound (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ≤ K * ‖(n : 𝕜) - δ‖ := by
    by_cases hnN : n < N
    · have hne : (n : 𝕜) - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hnonres n hn))
      have hv : (n : ℝ) / ‖(n : 𝕜) - δ‖ ≤ K₀ :=
        hK₀ (Set.mem_image_of_mem _ (Finset.mem_range.mpr hnN))
      have hvK := hv.trans (le_max_right 2 K₀)
      exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp hvK
    · have hNn : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hnN)
      have hδ : 2 * ‖δ‖ ≤ n := hN.trans hNn
      have hnorm : (n : ℝ) - ‖δ‖ ≤ ‖(n : 𝕜) - δ‖ := by
        simpa only [norm_natCast] using norm_sub_norm_le (n : 𝕜) δ
      have hlarge : (n : ℝ) ≤ 2 * ‖(n : 𝕜) - δ‖ := by linarith
      exact hlarge.trans (mul_le_mul_of_nonneg_right (le_max_left 2 K₀) (norm_nonneg _))
  refine ⟨K⁻¹, inv_pos.mpr hK, fun n hn => ?_⟩
  have hv : (n : ℝ) / K ≤ ‖(n : 𝕜) - δ‖ :=
    (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hbound n hn)
  calc
    K⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) / K) := by ring
    _ ≤ (n : ℝ) * ‖(n : 𝕜) - δ‖ :=
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
    _ = ‖(n : 𝕜) * ((n : 𝕜) - δ)‖ := by rw [norm_mul, norm_natCast]
end RCLike

namespace Complex

/-- Kristensson, Lemma 2.7, p. 15: shifting an indicial root factors the indicial
polynomial as `n (n + α₁ - α₂)`. -/
theorem frobenius_indicial_shift {p q α₁ α₂ : ℂ}
    (hsum : α₁ + α₂ = 1 - p) (hprod : α₁ * α₂ = q) (n : ℂ) :
    (α₁ + n) * (α₁ + n - 1) + p * (α₁ + n) + q = n * (n + α₁ - α₂) := by
  rw [← hprod]
  linear_combination (α₁ + n) * hsum

/-- Kristensson, Lemma 2.8, pp. 15–16: a geometric majorant for the Frobenius
coefficients belonging to a root of largest real part. -/
theorem norm_frobenius_coefficient_le {p q a : ℕ → ℂ} {α₁ α₂ : ℂ} {M r : ℝ}
    (hM : 1 < M) (hr : 0 < r) (ha₀ : a 0 = 1)
    (hsum : α₁ + α₂ = 1 - p 0) (hprod : α₁ * α₂ = q 0)
    (horder : α₂.re ≤ α₁.re)
    (hp : ∀ n, 1 ≤ n → ‖p n‖ ≤ M / r ^ n)
    (hq : ∀ n, 1 ≤ n → ‖α₁ * p n + q n‖ ≤ M / r ^ n)
    (hrec : ∀ n, 1 ≤ n →
      ((α₁ + n) * (α₁ + n - 1) + p 0 * (α₁ + n) + q 0) * a n =
        -∑ j ∈ Finset.range n, a j * ((α₁ + j) * p (n - j) + q (n - j))) :
    ∀ n, ‖a n‖ ≤ M ^ n / r ^ n := by
  apply norm_le_pow_div_pow_of_convolution_recurrence (d := fun n =>
      (α₁ + n) * (α₁ + n - 1) + p 0 * (α₁ + n) + q 0)
    (lt_trans zero_lt_one hM).le hM.le hr (by norm_num : 0 < (1 : ℝ))
    (by simp : M ≤ (1 : ℝ) * M) ha₀ hp hq ?_ hrec
  intro n _
  rw [frobenius_indicial_shift hsum hprod, norm_mul, norm_natCast]
  have hreal : (n : ℝ) ≤ ((n : ℂ) + α₁ - α₂).re := by
    simp only [sub_re, add_re, natCast_re]
    linarith
  have hnorm : (n : ℝ) ≤ ‖(n : ℂ) + α₁ - α₂‖ := hreal.trans (re_le_norm _)
  norm_num only [one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (α := ℝ) n)]

/-- Kristensson, Lemma 2.9, pp. 16–17: the second nonresonant Frobenius recursion
also admits a geometric majorant, after enlarging the coefficient bound. -/
theorem exists_norm_frobenius_coefficient_le {p q a : ℕ → ℂ} {α₁ α₂ : ℂ} {M r : ℝ}
    (hM : 0 < M) (hr : 0 < r) (ha₀ : a 0 = 1)
    (hsum : α₁ + α₂ = 1 - p 0) (hprod : α₁ * α₂ = q 0)
    (hnonres : ∀ n : ℕ, 1 ≤ n → α₁ - α₂ ≠ n)
    (hp : ∀ n, 1 ≤ n → ‖p n‖ ≤ M / r ^ n)
    (hq : ∀ n, 1 ≤ n → ‖α₂ * p n + q n‖ ≤ M / r ^ n)
    (hrec : ∀ n, 1 ≤ n →
      ((α₂ + n) * (α₂ + n - 1) + p 0 * (α₂ + n) + q 0) * a n =
        -∑ j ∈ Finset.range n, a j * ((α₂ + j) * p (n - j) + q (n - j))) :
    ∃ M' : ℝ, 1 < M' ∧ ∀ n, ‖a n‖ ≤ M' ^ n / r ^ n := by
  let δ := α₁ - α₂
  obtain ⟨c, hc, hden⟩ :=
    RCLike.exists_pos_mul_natCast_sq_le_norm_natCast_mul_sub (δ := δ) hnonres
  let C := M / c + 1
  have hC : 1 < C := by dsimp only [C]; linarith [div_pos hM hc]
  have hMC : M ≤ c * C := by
    dsimp only [C]
    rw [mul_add, mul_div_cancel₀ M hc.ne', mul_one]
    linarith
  refine ⟨C, hC, ?_⟩
  apply norm_le_pow_div_pow_of_convolution_recurrence
    (d := fun n => (α₂ + n) * (α₂ + n - 1) + p 0 * (α₂ + n) + q 0)
    hM.le hC.le hr hc hMC ha₀ hp hq ?_ hrec
  intro n hn
  have hsum' : α₂ + α₁ = 1 - p 0 := by simpa only [add_comm] using hsum
  have hprod' : α₂ * α₁ = q 0 := by simpa only [mul_comm] using hprod
  rw [frobenius_indicial_shift hsum' hprod']
  have hshift : (n : ℂ) + α₂ - α₁ = (n : ℂ) - δ := by dsimp only [δ]; ring
  rw [hshift]
  exact hden n hn

/-- Kristensson, Lemmas 2.8–2.9 and Theorem 2.3: a geometric coefficient majorant
gives absolute convergence on the corresponding open disc. -/
theorem summable_frobenius_of_geometric_majorant {a : ℕ → ℂ} {M r : ℝ}
    (hM : 0 < M) (hr : 0 < r) (ha : ∀ n, ‖a n‖ ≤ M ^ n / r ^ n)
    {z : ℂ} (hz : ‖z‖ < r / M) : Summable (fun n => a n * z ^ n) := by
  have hratio : M * ‖z‖ / r < 1 := by
    rw [div_lt_one hr]
    have h := (lt_div_iff₀ hM).1 hz
    nlinarith
  refine (hasSum_geometric_of_lt_one (by positivity : 0 ≤ M * ‖z‖ / r)
    hratio).summable.of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖a n‖ * ‖z‖ ^ n ≤ (M ^ n / r ^ n) * ‖z‖ ^ n := by
      exact mul_le_mul_of_nonneg_right (ha n) (by positivity)
    _ = (M * ‖z‖ / r) ^ n := by rw [div_pow, mul_pow]; ring

end Complex
