/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.EulerTransformation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ordinary and Abel boundary forms of Euler transformation

Olver, *Asymptotics and Special Functions*, Chapter 14, Theorem 6.1,
pp. 537–539. Natural-order convergence is retained for
alternating series instead of replacing it by an unconditional HasSum.
-/

public noncomputable section
open Filter Finset
open scoped Topology
namespace Asymptotics

/-- Alternating forward differences are binomial sums of the alternating sequence:
`(-1)ⁿ Δⁿ a 0 = ∑ₖ C(n, k) (-1)ᵏ a k`. -/
theorem neg_one_pow_smul_fwdDiff_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (n : ℕ) :
    ((-1 : ℝ) ^ n) • ((fwdDiff (1 : ℕ))^[n] a) 0 =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) • ((-1 : ℝ) ^ k • a k) := by
  rw [fwdDiff_iter_eq_sum_shift, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, zero_add, smul_eq_mul, mul_one]
  congr 1
  push_cast
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, pow_add]
  have : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination ((-1 : ℝ) ^ k * (k + m).choose k) * this

/-- The binomial recursion behind Euler's transformation of partial sums `sₖ = ∑_{j<k} u j`:
`∑ₖ C(M+1, k) sₖ = 2 ∑ₖ C(M, k) sₖ + ∑ₖ C(M, k) uₖ`. -/
theorem sum_choose_smul_partialSum_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (M : ℕ) :
    ∑ k ∈ range (M + 2), ((M + 1).choose k : ℝ) • ∑ j ∈ range k, u j =
      (2 : ℝ) • ∑ k ∈ range (M + 1), (M.choose k : ℝ) • ∑ j ∈ range k, u j +
        ∑ k ∈ range (M + 1), (M.choose k : ℝ) • u k := by
  rw [sum_range_succ', range_zero, sum_empty, smul_zero, add_zero]
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_smul, sum_add_distrib,
    sum_range_succ (fun j => u j)]
  rw [sum_range_succ (fun k => (M.choose (k + 1) : ℝ) • _), Nat.choose_succ_self, Nat.cast_zero,
    zero_smul, add_zero]
  have h := sum_range_succ' (fun k => (M.choose k : ℝ) • ∑ j ∈ range k, u j) M
  simp_rw [range_zero, sum_empty, smul_zero, add_zero, sum_range_succ (fun j => u j)] at h
  rw [← h, two_smul]
  simp only [smul_add, sum_add_distrib]
  abel

/-- Partial sums of the Euler-transformed series `∑ₙ 2^{-n-1} ∑ₖ C(n, k) uₖ` are the binomial
means `2^{-M} ∑ₖ C(M, k) sₖ` of the partial sums `sₖ` of `∑ uₖ`. -/
theorem sum_euler_eq_binomial_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (M : ℕ) :
    ∑ n ∈ range M, ((1 : ℝ) / 2 ^ (n + 1)) • ∑ k ∈ range (n + 1), (n.choose k : ℝ) • u k =
      ((1 : ℝ) / 2 ^ M) • ∑ k ∈ range (M + 1), (M.choose k : ℝ) • ∑ j ∈ range k, u j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_choose_smul_partialSum_succ, smul_add, smul_smul]
    congr 2
    rw [pow_succ]; field_simp

/-- Euler's binomial means `2^{-M} ∑ₖ C(M, k) sₖ` are a regular summation method: they converge
to the limit of every convergent sequence `s`. -/
theorem tendsto_binomial_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ → E} {L : E} (hs : Tendsto s atTop (𝓝 L)) :
    Tendsto (fun M : ℕ => ((1 : ℝ) / 2 ^ M) •
      ∑ k ∈ range (M + 1), (M.choose k : ℝ) • s k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hs (ε / 2) (by positivity)
  set B := ∑ k ∈ range K, ‖s k - L‖
  have hlim :=
    (tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)).mul_const B
  rw [zero_mul] at hlim
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hsum : ∑ k ∈ range (M + 1), (M.choose k : ℝ) = 2 ^ M := by
    exact_mod_cast Nat.sum_range_choose M
  have hrw : ((1 : ℝ) / 2 ^ M) • ∑ k ∈ range (M + 1), (M.choose k : ℝ) • s k - L =
      ((1 : ℝ) / 2 ^ M) • ∑ k ∈ range (M + 1), (M.choose k : ℝ) • (s k - L) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, smul_smul]
    rw [div_mul_cancel₀ _ (by positivity), one_smul]
  rw [dist_eq_norm, hrw, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hterm : ∀ k ∈ range (M + 1), ‖(M.choose k : ℝ) • (s k - L)‖ ≤
      (if k < K then (M : ℝ) ^ K * ‖s k - L‖ else 0) + (M.choose k : ℝ) * (ε / 2) := by
    intro k _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    split_ifs with hk
    · have h1 : (M.choose k : ℝ) ≤ (M : ℝ) ^ K := by
        calc (M.choose k : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow M k
          _ ≤ (M : ℝ) ^ K := pow_le_pow_right₀ (by exact_mod_cast hM1) hk.le
      nlinarith [norm_nonneg (s k - L), (by positivity : (0 : ℝ) ≤ (M.choose k : ℝ) * (ε / 2))]
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_left (hK k (not_lt.mp hk)).le (by positivity) |>.trans_eq'
        (by rw [dist_eq_norm])
  have hite : ∑ k ∈ range (M + 1), (if k < K then (M : ℝ) ^ K * ‖s k - L‖ else 0) ≤
      (M : ℝ) ^ K * B := by
    rw [← sum_filter, mul_sum]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
    exact mem_range.mpr (mem_filter.mp hk).2
  have hsmall : (M : ℝ) ^ K / 2 ^ M * B < ε / 2 := by
    have := hM₀ M ((le_max_left _ _).trans hM)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  calc (1 : ℝ) / 2 ^ M * ‖∑ k ∈ range (M + 1), (M.choose k : ℝ) • (s k - L)‖
      ≤ (1 : ℝ) / 2 ^ M * ((M : ℝ) ^ K * B + 2 ^ M * (ε / 2)) := by
        gcongr
        refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
        rw [sum_add_distrib, ← sum_mul, hsum]
        gcongr
    _ = (M : ℝ) ^ K / 2 ^ M * B + ε / 2 := by field_simp
    _ < ε := by linarith

/-- Euler's alternating transformation preserves every ordinarily convergent
Banach-valued series. Olver, Chapter 14, Theorem 6.1, pp. 537–539. -/
theorem tendsto_sum_alternating_fwdDiff_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {s : E}
    (ha : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n • a n)
      atTop (𝓝 s)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ((-1 : ℝ) ^ n / 2 ^ (n + 1)) • ((fwdDiff (1 : ℕ))^[n] a) 0) atTop (𝓝 s) := by
  refine (tendsto_binomial_mean ha).congr fun N => ?_
  rw [← sum_euler_eq_binomial_mean]
  refine sum_congr rfl fun n _ => ?_
  rw [← neg_one_pow_smul_fwdDiff_iter, smul_smul]
  congr 1
  ring

/-- The Abel double series behind Euler's transformation: the term
`rⁿ / 2ⁿ⁺¹ * C(n, k) * u k` for `k ≤ n`, and zero otherwise. -/
@[expose] def abelEulerTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (r : ℝ) (p : ℕ × ℕ) : E :=
  if p.2 ≤ p.1 then (r ^ p.1 / 2 ^ (p.1 + 1) * (p.1.choose p.2 : ℝ)) • u p.2 else 0

/-- The defining formula of the Abel–Euler double series. -/
theorem abelEulerTerm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (r : ℝ) (p : ℕ × ℕ) : abelEulerTerm u r p =
      if p.2 ≤ p.1 then (r ^ p.1 / 2 ^ (p.1 + 1) * (p.1.choose p.2 : ℝ)) • u p.2 else 0 :=
  rfl

/-- For a bounded sequence and `0 ≤ r < 1`, the Abel–Euler double series is summable. -/
theorem summable_abelEulerTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℕ → E} {M r : ℝ} (hu : ∀ k, ‖u k‖ ≤ M)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : Summable (abelEulerTerm u r) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu 0)
  set g : ℕ × ℕ → ℝ := fun p => if p.2 ≤ p.1 then
    r ^ p.1 / 2 ^ (p.1 + 1) * (p.1.choose p.2 : ℝ) * M else 0
  have hg0 : 0 ≤ g := fun p => by
    dsimp only [g]; split_ifs
    · have := hr.1; positivity
    · exact le_rfl
  have hinner : ∀ n, HasSum (fun k => g (n, k)) (M / 2 * r ^ n) := by
    intro n
    have h : HasSum (fun k => g (n, k)) (∑ k ∈ range (n + 1), g (n, k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        simp only [mem_range, not_lt] at hk
        simp only [g, show ¬ k ≤ n by omega, ↓reduceIte]
    convert h using 1
    rw [sum_congr rfl (g := fun k => r ^ n / 2 ^ (n + 1) * (n.choose k : ℝ) * M)
      (fun k hk => by simp only [g, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]),
      ← sum_mul, ← mul_sum]
    rw [show ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n by exact_mod_cast Nat.sum_range_choose n]
    rw [pow_succ]; field_simp
  have hgs : Summable g := by
    refine (summable_prod_of_nonneg hg0).mpr ⟨fun n => (hinner n).summable, ?_⟩
    simp_rw [fun n => (hinner n).tsum_eq]
    exact (summable_geometric_of_lt_one hr.1 hr.2).mul_left _
  refine hgs.of_norm_bounded fun p => ?_
  dsimp only [abelEulerTerm, g]
  split_ifs
  · rw [norm_smul, Real.norm_of_nonneg (by have := hr.1; positivity)]
    exact mul_le_mul_of_nonneg_left (hu _) (by have := hr.1; positivity)
  · simp

/-- Summing the Abel–Euler double series over `k` gives the `n`-th term of the Abel-weighted
alternating Euler transform. -/
theorem hasSum_abelEulerTerm_fiber_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → E) (r : ℝ) (n : ℕ) :
    HasSum (fun k => abelEulerTerm (fun j => (-1 : ℝ) ^ j • a j) r (n, k))
      (((-r) ^ n / 2 ^ (n + 1)) • ((fwdDiff (1 : ℕ))^[n] a) 0) := by
  have h : HasSum (fun k => abelEulerTerm (fun j => (-1 : ℝ) ^ j • a j) r (n, k))
      (∑ k ∈ range (n + 1), abelEulerTerm (fun j => (-1 : ℝ) ^ j • a j) r (n, k)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      simp only [mem_range, not_lt] at hk
      simp only [abelEulerTerm, show ¬ k ≤ n by omega, ↓reduceIte]
  convert h using 1
  rw [sum_congr rfl (g := fun k => (r ^ n / 2 ^ (n + 1)) •
      ((n.choose k : ℝ) • ((-1 : ℝ) ^ k • a k)))
    (fun k hk => by
      simp only [abelEulerTerm, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte, smul_smul,
        mul_assoc]),
    ← smul_sum, ← neg_one_pow_smul_fwdDiff_iter, smul_smul, neg_pow]
  congr 1
  ring

/-- Summing the Abel–Euler double series over `n` gives the `k`-th term of the rationally
substituted original series, by the negative binomial series. -/
theorem hasSum_abelEulerTerm_fiber_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (k : ℕ) :
    HasSum (fun n => abelEulerTerm u r (n, k)) (((2 - r)⁻¹ * (r / (2 - r)) ^ k) • u k) := by
  have hx : ‖r / 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one k hx).mul_left
    (r ^ k / 2 ^ (k + 1))).smul_const (u k)
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ range k, abelEulerTerm u r (i, k) = 0 :=
    sum_eq_zero fun i hi => by
      simp only [abelEulerTerm, show ¬ k ≤ i by have := mem_range.mp hi; omega, ↓reduceIte]
  rw [h0, sub_zero]
  have h2r : (2 - r) ≠ 0 := by linarith [hr.2]
  convert h using 1
  · funext m
    simp only [abelEulerTerm, Nat.le_add_left, ↓reduceIte]
    congr 1
    rw [add_comm m k, div_pow]
    ring
  · congr 1
    rw [show (1 : ℝ) - r / 2 = (2 - r) / 2 by ring, div_pow, div_pow, pow_succ, pow_succ]
    field_simp

/-- At every real Abel parameter less than one, the transformed series equals
the coherent rationally substituted original power series. Olver, Chapter 14,
Theorem 6.1, pp. 537–539. Ordinary endpoint convergence suffices. -/
theorem hasSum_abel_alternating_fwdDiff_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℕ → E} {s : E}
    (ha : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n • a n)
      atTop (𝓝 s)) {r : ℝ} (hr : r ∈ Set.Ico 0 1) :
    HasSum (fun n : ℕ => ((-r) ^ n / 2 ^ (n + 1)) • ((fwdDiff (1 : ℕ))^[n] a) 0)
      ((2 - r)⁻¹ • ∑' j : ℕ, (-(r / (2 - r))) ^ j • a j) := by
  have ht : Tendsto (fun n => (-1 : ℝ) ^ n • a n) atTop (𝓝 0) := by
    have := (ha.comp (tendsto_add_atTop_nat 1)).sub ha
    rw [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, sum_range_succ, add_sub_cancel_left]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
  have hS := (summable_abelEulerTerm (u := fun j => (-1 : ℝ) ^ j • a j)
    (fun k => hM _ ⟨k, rfl⟩) hr).hasSum
  have h1 := hS.prod_fiberwise (hasSum_abelEulerTerm_fiber_fst a r)
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS).prod_fiberwise
    fun k => hasSum_abelEulerTerm_fiber_snd (fun j => (-1 : ℝ) ^ j • a j) hr k
  have h2r : (2 - r) ≠ 0 := by linarith [hr.2]
  have h3 : HasSum (fun k => (-(r / (2 - r))) ^ k • a k)
      ((2 - r) • ∑' p, abelEulerTerm (fun j => (-1 : ℝ) ^ j • a j) r p) := by
    convert h2.const_smul (2 - r) using 1
    funext k
    rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2r, one_mul, neg_pow, mul_comm]
  rwa [h3.tsum_eq, smul_smul, inv_mul_cancel₀ h2r, one_smul]

/-- The full natural-order boundary form of Euler's translated inverse-power
series: if both series converge, their sums agree. Olver, Chapter 14,
Theorem 6.1, pp. 537–539. No absolute convergence is imposed. -/
theorem eq_of_tendsto_sum_eulerCoefficientTransform {a : ℕ → ℂ} {k z s t : ℂ}
    (hz : z ≠ 0) (hzk : z - k ≠ 0)
    (ha : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n / z ^ (n + 1))
      atTop (𝓝 s))
    (hb : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      eulerCoefficientTransform k a n / (z - k) ^ (n + 1)) atTop (𝓝 t)) :
    s = t := by
  sorry

/-- Two absolutely convergent inverse-power realizations of the same Euler
coefficient transform have the same sum, including convergent boundary points.
Olver, Chapter 14, Theorem 6.1, pp. 537–539. -/
theorem eq_of_hasSum_eulerCoefficientTransform {a : ℕ → ℂ} {k z s t : ℂ}
    (hz : z ≠ 0) (hzk : z - k ≠ 0)
    (ha : HasSum (fun n : ℕ => a n / z ^ (n + 1)) s)
    (hb : HasSum (fun n : ℕ => eulerCoefficientTransform k a n / (z - k) ^ (n + 1)) t) :
    s = t :=
  eq_of_tendsto_sum_eulerCoefficientTransform hz hzk ha.tendsto_sum_nat hb.tendsto_sum_nat

end Asymptotics
