/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Applications
public import DLMF.OrthogonalPolynomials.Basic.Definitions

/-!
# Maximum root discriminant with prescribed sum and product

Andrews, Askey and Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422.
The discriminant is the product of squared root differences without any
leading-coefficient factor.
## Main results

* `existsUnique_laguerre_discriminant_parameter`: the positive Laguerre parameter attaining the
  extremum is unique.
* `siegelDiscriminant_le_laguerre_maximum`: among positive configurations with prescribed sum
  and product, the discriminant is largest exactly at the scaled Laguerre zeros.

`siegelDiscriminant_le_laguerre_maximum` is admitted.
-/

public section

open Polynomial Finset

namespace DLMF.Selberg

/-- The rising factorial `(t)ₙ` as the product `∏_{k<n} (t + k)`. -/
theorem eval_ascPochhammer_eq_prod (n : ℕ) (t : ℝ) :
    (ascPochhammer ℝ n).eval t = ∏ k ∈ range n, (t + k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- The Laguerre parameter quotient `(t)ₙ / ((n + t - 1)/s)ⁿ` as `sⁿ ∏_{k<n} (t+k)/(t+n-1)`. -/
theorem laguerre_parameter_eq_prod {n : ℕ} (hn : 2 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n =
      s ^ n * ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1)) := by
  have hc : 0 < t + ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [eval_ascPochhammer_eq_prod, prod_div_distrib, prod_const, card_range, div_pow,
    show (n : ℝ) + t - 1 = t + ((n : ℝ) - 1) by ring]
  field_simp

/-- The product `∏_{k<n} (t+k)/(t+n-1)` is strictly increasing on `[0, ∞)` for `n ≥ 2`. -/
theorem strictMonoOn_laguerre_parameter_prod {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun t : ℝ => ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1))) (Set.Ici 0) := by
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hpos : ∀ z : ℝ, 0 < z → ∀ k ∈ range n, 0 < (z + k) / (z + ((n : ℝ) - 1)) :=
    fun z hz k _ => div_pos (by positivity) (by linarith)
  dsimp only
  rcases hx.eq_or_lt with rfl | hx0
  · rw [prod_eq_zero (i := 0) (by simp; omega) (by simp)]
    exact prod_pos (hpos y hxy)
  refine prod_lt_prod₀ (hpos x hx0) (fun k hk => ?_) ⟨0, by simp; omega, ?_⟩
  · have hk : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have := mem_range.mp hk
      have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [Nat.cast_zero, add_zero]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith


/-- The product `∏_{k<n} (t+k)/(t+n-1)` exceeds every `q < 1` at a suitable `t ≥ 0`
(Bernoulli's inequality). -/
theorem exists_lt_laguerre_parameter_prod {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ q < ∏ k ∈ range n, (M + k) / (M + ((n : ℝ) - 1)) := by
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set c : ℝ := (n : ℝ) - 1
  have hn0 : (0 : ℝ) < n := by linarith
  set M : ℝ := n * c / (1 - q)
  have hM : 0 < M := div_pos (mul_pos hn0 (by linarith)) (by linarith)
  refine ⟨M, hM.le, ?_⟩
  have hMc : 0 < M + c := by linarith
  have h1 : (M / (M + c)) ^ n ≤ ∏ k ∈ range n, (M + k) / (M + c) := by
    rw [← card_range n, ← prod_const, card_range]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hMc.le
  have h2 : 1 + n * (-(c / (M + c))) ≤ (M / (M + c)) ^ n := by
    have := one_add_mul_le_pow (a := -(c / (M + c)))
      (by linarith [(div_le_one hMc).mpr (by linarith : c ≤ M + c)]) n
    rwa [show 1 + -(c / (M + c)) = M / (M + c) by field_simp; ring] at this
  have h3 : n * (c / (M + c)) < 1 - q := by
    rw [mul_div_assoc', div_lt_iff₀ hMc]
    have : n * c = M * (1 - q) := by simp only [M]; field_simp [show (1 - q) ≠ 0 by linarith]
    nlinarith
  linarith


/-- The positive parameter determining a Laguerre extremum is unique.
Andrews–Askey–Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422. -/
theorem existsUnique_laguerre_discriminant_parameter {n : ℕ} (hn : 2 ≤ n)
    {s P : ℝ} (hs : 0 < s) (hP : 0 < P) (hPs : P < s ^ n) :
    ∃! t : ℝ, 0 < t ∧
      (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P := by
  set G : ℝ → ℝ := fun t => ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1))
  have hsn : 0 < s ^ n := pow_pos hs n
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hiff : ∀ t, 0 ≤ t → ((ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P ↔
      G t = P / s ^ n) := fun t ht => by
    rw [laguerre_parameter_eq_prod hn hs ht, eq_div_iff hsn.ne', mul_comm]
  have hG0 : G 0 = 0 := prod_eq_zero (i := 0) (by simp; omega) (by simp)
  have hGc : ContinuousOn G (Set.Ici 0) := continuousOn_finsetProd _ fun k _ =>
    ContinuousOn.div (continuous_id.add continuous_const).continuousOn
      (continuous_id.add continuous_const).continuousOn fun t ht =>
        (show (0 : ℝ) < id t + ((n : ℝ) - 1) by
          simp only [Set.mem_Ici] at ht; simp only [id_eq]; linarith).ne'
  obtain ⟨M, hM0, hMq⟩ := exists_lt_laguerre_parameter_prod hn
    ((div_lt_one hsn).mpr hPs)
  obtain ⟨t, ⟨ht0, -⟩, htq⟩ := intermediate_value_Ioo hM0 (hGc.mono Set.Icc_subset_Ici_self)
    ⟨by rw [hG0]; exact div_pos hP hsn, hMq⟩
  refine ⟨t, ⟨ht0, (hiff t ht0.le).mpr htq⟩, fun u ⟨hu0, huP⟩ =>
    (strictMonoOn_laguerre_parameter_prod hn).injOn (Set.mem_Ici.mpr hu0.le)
      (Set.mem_Ici.mpr ht0.le) (((hiff u hu0.le).mp huP).trans htq.symm)⟩


/-- Among positive configurations of prescribed sum and product, the largest root
discriminant is attained exactly at the scaled Laguerre zero configurations.
Andrews–Askey–Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422. The exact maximum is retained, as
are all permutations. -/
theorem siegelDiscriminant_le_laguerre_maximum {n : ℕ} (hn : 2 ≤ n)
    {s P t : ℝ} (hs : 0 < s) (hP : 0 < P) (hPs : P < s ^ n)
    (ht : 0 < t)
    (htP : (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = n * s) (hprod : ∏ i, x i = P) :
    let c := ((n : ℝ) + t - 1) / s
    let M := c ^ (-(n * (n - 1) : ℤ)) *
      ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1)
    siegelDiscriminant x ≤ M ∧
      (siegelDiscriminant x = M ↔ Function.Injective x ∧
        ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL (t - 1 : ℂ) n
          (c * x i) = 0) := by
  sorry

end DLMF.Selberg
