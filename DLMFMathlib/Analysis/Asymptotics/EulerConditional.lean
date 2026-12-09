/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.EulerTransformation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Ordinary and Abel boundary forms of Euler transformation

Olver, *Asymptotics and Special Functions*, Chapter 14, Theorem 6.1,
pp. 537–539. Natural-order convergence is retained for
alternating series instead of replacing it by an unconditional HasSum.

For translated inverse-power series, the two holomorphic sums agree on their common exterior.
Abel limits along outward rays give equality at the boundary. If the two convergence circles
touch externally, the finite radial limits make the isolated singularity removable.
-/

public noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate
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

namespace EulerBoundary

open Complex Set

/-- The sum of an inverse-power series away from the origin. -/
private def inversePowerSum (a : ℕ → ℂ) (w : ℂ) : ℂ := ∑' n, a n / w ^ (n + 1)

/-- Ordinary endpoint convergence gives a geometric coefficient bound. -/
private lemma exists_coefficient_bound {a : ℕ → ℂ} {z s : ℂ} (hz : z ≠ 0)
    (ha : Tendsto (fun N : ℕ => ∑ n ∈ range N, a n / z ^ (n + 1)) atTop (𝓝 s)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖a n‖ ≤ B * ‖z‖ ^ (n + 1) := by
  have ht : Tendsto (fun n => a n / z ^ (n + 1)) atTop (𝓝 0) := by
    have h := (ha.comp (tendsto_add_atTop_nat 1)).sub ha
    rw [sub_self] at h
    exact h.congr fun n => by simp [sum_range_succ]
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
  have hb (n : ℕ) : ‖a n / z ^ (n + 1)‖ ≤ B := hB _ ⟨n, rfl⟩
  refine ⟨B, (norm_nonneg _).trans (hb 0), fun n => ?_⟩
  simpa only [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)] using hb n

/-- Estimate each summand by a geometric term on an exterior annulus. -/
private lemma norm_term_le {a : ℕ → ℂ} {B R r : ℝ} (hr : 0 < r)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ B * R ^ (n + 1)) {w : ℂ} (hw : r ≤ ‖w‖) (n : ℕ) :
    ‖a n / w ^ (n + 1)‖ ≤ B * (R / r) ^ (n + 1) := by
  rw [norm_div, norm_pow, div_pow, ← mul_div_assoc]
  exact div_le_div₀ ((norm_nonneg _).trans (ha n)) (ha n) (pow_pos hr _)
    (pow_le_pow_left₀ hr.le hw _)

/-- The inverse-power series is holomorphic where the geometric majorant converges. -/
private lemma differentiableAt_inversePowerSum {a : ℕ → ℂ} {B R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ B * R ^ (n + 1)) {w : ℂ} (hw : R < ‖w‖) :
    DifferentiableAt ℂ (inversePowerSum a) w := by
  let r := (R + ‖w‖) / 2
  have hr₀ : 0 < r := by dsimp [r]; linarith
  have hr₁ : R < r := by dsimp [r]; linarith
  have hr₂ : r < ‖w‖ := by dsimp [r]; linarith
  let S : Set ℂ := {v | r < ‖v‖}
  have ho : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hs : Summable (fun n : ℕ => B * (R / r) ^ (n + 1)) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (R / r) ^ n) 1).2
      (summable_geometric_of_lt_one (div_nonneg hR hr₀.le) ((div_lt_one hr₀).2 hr₁))).mul_left B
  refine (differentiableOn_tsum_of_summable_norm hs (F := fun n v => a n / v ^ (n + 1))
    ?_ ho (fun n _v hv => norm_term_le hr₀ ha hv.le n)).differentiableAt (ho.mem_nhds hr₂)
  intro n v hv
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (hr₀.trans hv)
  have hd : DifferentiableAt ℂ (fun z : ℂ => z ^ (n + 1)) v := differentiableAt_id.pow _
  exact ((differentiableAt_const (a n)).div hd (pow_ne_zero _ hv₀)).differentiableWithinAt

/-- The geometric estimate on the sum controls its growth near the circle of convergence. -/
private lemma norm_inversePowerSum_le {a : ℕ → ℂ} {B R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ B * R ^ (n + 1)) {w : ℂ} (hw : R < ‖w‖) :
    ‖inversePowerSum a w‖ ≤ B * (R / (‖w‖ - R)) := by
  let q := R / ‖w‖
  have hnorm : 0 < ‖w‖ := hR.trans_lt hw
  have hq₀ : 0 ≤ q := div_nonneg hR hnorm.le
  have hq₁ : q < 1 := (div_lt_one hnorm).2 hw
  have hu : Summable fun n : ℕ => B * q ^ (n + 1) :=
    ((summable_nat_add_iff (f := fun n : ℕ => q ^ n) 1).2
      (summable_geometric_of_lt_one hq₀ hq₁)).mul_left B
  have ht (n : ℕ) : ‖a n / w ^ (n + 1)‖ ≤ B * q ^ (n + 1) :=
    norm_term_le hnorm ha le_rfl n
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hu
  calc ‖inversePowerSum a w‖ ≤ ∑' n : ℕ, ‖a n / w ^ (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, B * q ^ (n + 1) := hs.tsum_le_tsum ht hu
    _ = _ := by
      simp_rw [pow_succ, ← mul_assoc, mul_comm B (q ^ _), mul_assoc, mul_comm (q ^ _) (B * q)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
      dsimp [q]
      field_simp

/-- Squared norms along a ray in the complex plane. -/
private lemma norm_ray_sq (u d : ℂ) (t : ℝ) :
    ‖u + (t : ℂ) * d‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * (d * conj u).re + t ^ 2 * ‖d‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, conj_re, conj_im]
  ring

/-- The inverse-power series tends to its ordinary endpoint sum along each strictly outward ray. -/
private lemma tendsto_inversePowerSum_ray {a : ℕ → ℂ} {u d s : ℂ} (hu : u ≠ 0)
    (hd : 0 < (d * conj u).re)
    (ha : Tendsto (fun N : ℕ => ∑ n ∈ range N, a n / u ^ (n + 1)) atTop (𝓝 s)) :
    Tendsto (fun t : ℝ => inversePowerSum a (u + (t : ℂ) * d)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  let L : Filter ℝ := 𝓝[>] (0 : ℝ)
  let w : ℝ → ℂ := fun t => u + (t : ℂ) * d
  let q : ℝ → ℂ := fun t => u / w t
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw (t : ℝ) (ht : 0 < t) : ‖u‖ < ‖w t‖ := by
    have he := norm_ray_sq u d t
    change ‖w t‖ ^ 2 = _ at he
    by_contra! hle
    have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [mul_pos ht hd, mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)]
  have hw₀ (t : ℝ) (ht : 0 < t) : w t ≠ 0 := norm_pos_iff.mp (hu₀.trans (hw t ht))
  have hq : Tendsto q L (𝓝 1) := by
    have hc : Continuous w := by unfold w; fun_prop
    have hwL : Tendsto w L (𝓝 (w 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcL : Tendsto (fun _ : ℝ => u) L (𝓝 u) := tendsto_const_nhds
    have h := hcL.div hwL (show w 0 ≠ 0 by simpa [w] using hu)
    change Tendsto q L (𝓝 (u / w 0)) at h
    simpa [w, hu] using h
  let C := (2 * ‖u‖ + ‖d‖) * ‖d‖ / (d * conj u).re
  have ht : ∀ᶠ t : ℝ in L, t ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht hu
    exact ⟨hu, ht⟩
  have hmem : ∀ᶠ t in L, q t ∈ Complex.stolzSet (C + 1) := by
    filter_upwards [ht] with t ht
    have hwt := hw t ht.1
    have hwt₀ : 0 < ‖w t‖ := hu₀.trans hwt
    have hwb : ‖w t‖ ≤ ‖u‖ + ‖d‖ := by
      calc ‖w t‖ ≤ ‖u‖ + ‖(t : ℂ) * d‖ := norm_add_le _ _
        _ = ‖u‖ + t * ‖d‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg d)]
    have hp : t * (d * conj u).re ≤ (‖w t‖ - ‖u‖) * (2 * ‖u‖ + ‖d‖) := by
      have he := norm_ray_sq u d t
      change ‖w t‖ ^ 2 = _ at he
      have h := mul_le_mul_of_nonneg_left (show ‖w t‖ + ‖u‖ ≤ 2 * ‖u‖ + ‖d‖ by linarith)
        (sub_nonneg.mpr hwt.le)
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖), mul_pos ht.1 hd]
    have hq_eq : ‖q t‖ = ‖u‖ / ‖w t‖ := norm_div _ _
    have hdist : ‖q t - 1‖ = t * ‖d‖ / ‖w t‖ := by
      change ‖u / w t - 1‖ = _
      rw [div_sub_one (hw₀ t ht.1), show u - w t = -((t : ℂ) * d) by dsimp [w]; ring,
        norm_div, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    have hC : t * ‖d‖ ≤ C * (‖w t‖ - ‖u‖) := by
      dsimp [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg d)]
    refine ⟨by rw [hq_eq]; exact (div_lt_one hwt₀).2 hwt, ?_⟩
    rw [norm_sub_rev, hdist, hq_eq,
      show 1 - ‖u‖ / ‖w t‖ = (‖w t‖ - ‖u‖) / ‖w t‖ by field_simp,
      ← mul_div_assoc (C + 1), div_lt_div_iff_of_pos_right hwt₀]
    nlinarith
  have hab := (Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzSet ha (M := C + 1)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hq, hmem⟩)
  have h := hq.mul hab
  rw [one_mul] at h
  refine h.congr' ?_
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_def, inversePowerSum, ← tsum_mul_left]
  congr 1
  funext n
  change (u / w t) * (a n / u ^ (n + 1) * (u / w t) ^ n) = a n / w t ^ (n + 1)
  rw [mul_left_comm, ← pow_succ', div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hu)]

/-- The two holomorphic representations coincide throughout their common exterior. -/
private lemma inversePowerSum_eq_shift {a : ℕ → ℂ} {A B R S : ℝ} {k w : ℂ}
    (hA : 0 ≤ A) (hR : 0 < R) (hS : 0 ≤ S) (hk : k ≠ 0)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A * R ^ (n + 1))
    (hb : ∀ n : ℕ, ‖eulerCoefficientTransform k a n‖ ≤ B * S ^ (n + 1))
    (hw : R < ‖w‖) (hwk : S < ‖w - k‖) :
    inversePowerSum a w = inversePowerSum (eulerCoefficientTransform k a) (w - k) := by
  let U : Set ℂ := {v | R < ‖v‖ ∧ S < ‖v - k‖}
  have hU₀ : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have hU₁ : IsOpen {v : ℂ | S < ‖v - k‖} := isOpen_lt continuous_const (by fun_prop)
  have hU : IsOpen U := hU₀.inter hU₁
  have hD₀ : DifferentiableOn ℂ (inversePowerSum a) U := fun _ h =>
    (differentiableAt_inversePowerSum hR.le ha h.1).differentiableWithinAt
  have hD₁ : DifferentiableOn ℂ
      (fun q => inversePowerSum (eulerCoefficientTransform k a) (q - k)) U := fun q h =>
    ((differentiableAt_inversePowerSum hS hb h.2).comp q
      (differentiableAt_id.sub_const _)).differentiableWithinAt
  -- A perpendicular ray moving away from the line of centers stays in the common exterior.
  let d : ℂ := if 0 ≤ (I * k * conj w).re then I * k else -(I * k)
  have hd₀ : d ≠ 0 := by
    dsimp [d]
    split_ifs <;> simp [hk]
  have hd₁ : 0 ≤ (d * conj w).re := by
    dsimp [d]
    split_ifs with h
    · exact h
    · rw [neg_mul, neg_re]; exact neg_nonneg.mpr (le_of_not_ge h)
  have hd₂ : 0 ≤ (d * conj (w - k)).re := by
    have h : (d * conj (w - k)).re = (d * conj w).re := by
      dsimp [d]
      split_ifs <;> simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, I_re, I_im,
        neg_re, neg_im] <;> ring
    rwa [h]
  have hmon (v : ℂ) (h : 0 ≤ (d * conj v).re) {t : ℝ} (ht : 0 ≤ t) :
      ‖v‖ ≤ ‖v + (t : ℂ) * d‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [norm_ray_sq]
    nlinarith only [mul_nonneg ht h, mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)]
  let p : ℝ → ℂ := fun t => w + (t : ℂ) * d
  let P := p '' Ici (0 : ℝ)
  have hp : Continuous p := by unfold p; fun_prop
  have hsub : P ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hw.trans_le (hmon _ hd₁ ht),
      hwk.trans_le (by simpa only [p, add_sub_right_comm] using hmon _ hd₂ ht)⟩
  have hP : IsPreconnected P := isPreconnected_Ici.image _ hp.continuousOn
  have hInf : Tendsto (fun t => ‖p t‖) atTop atTop := by
    have hl : Tendsto (fun t : ℝ => ‖d‖ * t - ‖w‖) atTop atTop :=
      tendsto_atTop.2 fun b => by
        have h : Tendsto (fun t : ℝ => ‖d‖ * t) atTop atTop :=
          tendsto_id.const_mul_atTop (norm_pos_iff.mpr hd₀)
        filter_upwards [tendsto_atTop.1 h (b + ‖w‖)] with t ht
        linarith
    refine tendsto_atTop_mono' atTop ?_ hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := norm_sub_norm_le ((t : ℂ) * d) (-w)
    simpa only [norm_mul, norm_real, Real.norm_of_nonneg ht, norm_neg, sub_neg_eq_add,
      add_comm _ w, mul_comm t] using h
  obtain ⟨t, ht₀, ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_atTop.1 hInf) (R + 2 * ‖k‖ + 1))).exists
  have htfar : R + 2 * ‖k‖ < ‖p t‖ := by linarith
  have hFar : ∀ᶠ q in 𝓝 (p t),
      inversePowerSum a q = inversePowerSum (eulerCoefficientTransform k a) (q - k) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds htfar] with q hq
    have hc (n : ℕ) : ‖a n‖ ≤ (A * R) * R ^ n :=
      (ha n).trans_eq (by rw [pow_succ]; ring)
    obtain ⟨s, ha', hb'⟩ := exists_hasSum_eulerCoefficientTransform
      (mul_nonneg hA hR.le) hR hc k hq
    exact ha'.tsum_eq.trans hb'.tsum_eq.symm
  have hE := (hD₀.analyticOnNhd hU).mono hsub |>.eqOn_of_preconnected_of_eventuallyEq
    ((hD₁.analyticOnNhd hU).mono hsub) hP ⟨t, ht₀, rfl⟩ hFar
  apply hE
  exact ⟨0, le_rfl, by simp [p]⟩

/-- A function of at most quadratic growth at an isolated singularity has a common finite limit
along any two rays on which its limits are finite. -/
private lemma eq_of_directional_limits_of_bounded_square_mul {F : ℂ → ℂ} {z d₁ d₂ s t : ℂ}
    (hF : ∀ w : ℂ, w ≠ z → DifferentiableAt ℂ F w)
    (hbound : ∃ C : ℝ, ∀ w ∈ Metric.ball z 1, w ≠ z → ‖(w - z) ^ 2 * F w‖ ≤ C)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h₁ : Tendsto (fun u : ℝ => F (z + (u : ℂ) * d₁)) (𝓝[>] (0 : ℝ)) (𝓝 s))
    (h₂ : Tendsto (fun u : ℝ => F (z + (u : ℂ) * d₂)) (𝓝[>] (0 : ℝ)) (𝓝 t)) : s = t := by
  let U := Metric.ball z 1
  have hU : U ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  let G : ℂ → ℂ := fun w => (w - z) ^ 2 * F w
  let H := Function.update G z (limUnder (𝓝[≠] z) G)
  have hG : DifferentiableOn ℂ G (U \ {z}) := fun w hw =>
    (((differentiableAt_id.sub_const _).pow _).mul (hF w hw.2)).differentiableWithinAt
  obtain ⟨C, hC⟩ := hbound
  have hHd : DifferentiableOn ℂ H U :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hU hG
      ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact hC w hw.1 hw.2⟩
  let D := dslope H z
  have hDd : DifferentiableOn ℂ D U := (Complex.differentiableOn_dslope hU).2 hHd
  let Q := dslope D z
  have hQd : DifferentiableOn ℂ Q U := (Complex.differentiableOn_dslope hU).2 hDd
  let L : Filter ℝ := 𝓝[>] (0 : ℝ)
  have hRay (d : ℂ) : Tendsto (fun u : ℝ => z + (u : ℂ) * d) L (𝓝 z) := by
    have hc : Continuous (fun u : ℝ => z + (u : ℂ) * d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hNe {d : ℂ} (hd : d ≠ 0) : ∀ᶠ u : ℝ in L, z + (u : ℂ) * d ≠ z := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    have h : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'
    exact fun he => mul_ne_zero h hd (add_left_cancel (he.trans (add_zero z).symm))
  have hFactor (d : ℂ) : Tendsto (fun u : ℝ => z + (u : ℂ) * d - z) L (𝓝 0) := by
    simpa using (hRay d).sub_const z
  have hHz : H z = 0 := by
    apply tendsto_nhds_unique ((hHd.differentiableAt hU).continuousAt.tendsto.comp (hRay d₁))
    refine (show Tendsto _ L (𝓝 (0 : ℂ)) by simpa using ((hFactor d₁).pow 2).mul h₁).congr' ?_
    filter_upwards [hNe hd₁] with u hu
    simp only [Function.update_of_ne hu, H, G, Function.comp_apply, add_sub_cancel_left]
  have hD_eq (w : ℂ) (hw : w ≠ z) : D w = (w - z) * F w := by
    unfold D
    rw [dslope_of_ne _ hw, slope_def_field, hHz, sub_zero]
    simp only [H, Function.update_of_ne hw, G]
    field_simp [sub_ne_zero.mpr hw]
  have hDz : D z = 0 := by
    apply tendsto_nhds_unique ((hDd.differentiableAt hU).continuousAt.tendsto.comp (hRay d₁))
    refine (show Tendsto _ L (𝓝 (0 : ℂ)) by simpa using (hFactor d₁).mul h₁).congr' ?_
    filter_upwards [hNe hd₁] with u hu
    simpa only [add_sub_cancel_left, Function.comp_apply] using (hD_eq _ hu).symm
  have hQ_eq (w : ℂ) (hw : w ≠ z) : Q w = F w := by
    simp only [Q, dslope_of_ne _ hw, slope_def_field, hDz, sub_zero, hD_eq w hw]
    field_simp [sub_ne_zero.mpr hw]
  have hLim {d : ℂ} (hd : d ≠ 0) :
      Tendsto (fun u : ℝ => F (z + (u : ℂ) * d)) L (𝓝 (Q z)) := by
    refine ((hQd.differentiableAt hU).continuousAt.tendsto.comp (hRay d)).congr' ?_
    filter_upwards [hNe hd] with u hu
    exact hQ_eq _ hu
  exact (tendsto_nhds_unique h₁ (hLim hd₁)).trans (tendsto_nhds_unique (hLim hd₂) h₂)

/-- The nonnegative outward projection controls the growth of the inverse-power sum. -/
private lemma norm_square_mul_inversePowerSum_le {a : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    {u w : ℂ} (hw : ‖w - u‖ ≤ 1) (hout : 0 ≤ ((w - u) * conj u).re) (hne : w ≠ u)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A * ‖u‖ ^ (n + 1)) :
    ‖u‖ < ‖w‖ ∧ ‖(w - u) ^ 2 * inversePowerSum a w‖ ≤ A * ‖u‖ * (2 * ‖u‖ + 1) := by
  have h := norm_ray_sq u (w - u) 1
  have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ((w - u) * conj u).re + ‖w - u‖ ^ 2 := by
    have he : u + (w - u) = w := by ring
    simpa only [ofReal_one, one_mul, he, one_pow, mul_one] using h
  have hgap : ‖u‖ < ‖w‖ := by
    by_contra! hle
    have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith only [hsq, hp, hout, sq_pos_of_pos hpos]
  refine ⟨hgap, ?_⟩
  have hnorm : ‖w‖ ≤ ‖u‖ + 1 := by
    have h := norm_add_le u (w - u)
    rw [add_comm, sub_add_cancel] at h
    linarith
  have hle : ‖w - u‖ ^ 2 ≤ (‖w‖ - ‖u‖) * (2 * ‖u‖ + 1) := by
    have h := mul_le_mul_of_nonneg_left (show ‖w‖ + ‖u‖ ≤ 2 * ‖u‖ + 1 by linarith)
      (sub_nonneg.mpr hgap.le)
    nlinarith only [h, hout, hsq]
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖w - u‖ ^ 2 * (A * (‖u‖ / (‖w‖ - ‖u‖))) :=
    mul_le_mul_of_nonneg_left (norm_inversePowerSum_le (norm_nonneg _) ha hgap) (sq_nonneg _)
    _ ≤ ((‖w‖ - ‖u‖) * (2 * ‖u‖ + 1)) * (A * (‖u‖ / (‖w‖ - ‖u‖))) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := by
      field_simp [sub_ne_zero.mpr hgap.ne']

/-- The sum of two unit directions has a positive projection on either direction unless they
are opposite. -/
private lemma re_add_mul_conj_pos {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u + v ≠ 0) :
    0 < ((u + v) * conj u).re := by
  have h := norm_ray_sq u v 1
  have hu' : (u * conj u).re = 1 := by
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq, hu, one_pow]
  simp only [ofReal_one, one_mul, hu, hv, one_pow, mul_one] at h
  rw [add_mul, add_re, hu']
  nlinarith only [h, sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- The two convergent exterior sums have equal boundary limits at an external contact point. -/
private lemma inversePowerSum_eq_of_opposite_rays {a : ℕ → ℂ} {z k s t : ℂ} {A B c : ℝ}
    (hz : z ≠ 0) (hzk : z - k ≠ 0) (hk : k ≠ 0) (hc : 0 < c)
    (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A * ‖z‖ ^ (n + 1))
    (hb : ∀ n : ℕ, ‖eulerCoefficientTransform k a n‖ ≤ B * ‖z - k‖ ^ (n + 1))
    (hop : z - k = -((c : ℂ) * z))
    (h₁ : Tendsto (fun N : ℕ => ∑ n ∈ range N, a n / z ^ (n + 1)) atTop (𝓝 s))
    (h₂ : Tendsto (fun N : ℕ => ∑ n ∈ range N,
      eulerCoefficientTransform k a n / (z - k) ^ (n + 1)) atTop (𝓝 t)) : s = t := by
  let R := ‖z‖
  let S := ‖z - k‖
  have hR : 0 < R := norm_pos_iff.mpr hz
  have hS : 0 ≤ S := norm_nonneg _
  let F : ℂ → ℂ := fun w => if R < ‖w‖ then inversePowerSum a w
    else inversePowerSum (eulerCoefficientTransform k a) (w - k)
  have hLeft (w : ℂ) (hw : R < ‖w‖) : F w = inversePowerSum a w := by simp [F, hw]
  have hRight (w : ℂ) (hw : S < ‖w - k‖) :
      F w = inversePowerSum (eulerCoefficientTransform k a) (w - k) := by
    dsimp [F]
    split_ifs with h
    · exact inversePowerSum_eq_shift ha₀ hR hS hk ha hb h hw
    · rfl
  have hsign (w : ℂ) :
      0 ≤ ((w - z) * conj z).re ∨ 0 ≤ (((w - k) - (z - k)) * conj (z - k)).re := by
    by_cases h : 0 ≤ ((w - z) * conj z).re
    · exact Or.inl h
    · refine Or.inr ?_
      rw [show (w - k) - (z - k) = w - z by ring, hop, map_neg, map_mul, conj_ofReal,
        mul_neg, neg_re, mul_left_comm, re_ofReal_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_ge h))
  have hgap (w : ℂ) (hw : w ≠ z) : R < ‖w‖ ∨ S < ‖w - k‖ := by
    have gap {u v : ℂ} (hne : v ≠ u) (hout : 0 ≤ ((v - u) * conj u).re) : ‖u‖ < ‖v‖ := by
      have hs := norm_ray_sq u (v - u) 1
      have he : u + (v - u) = v := by ring
      simp only [ofReal_one, one_mul, he, one_pow, mul_one] at hs
      by_contra! hle
      have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      nlinarith only [hs, h, hout, sq_pos_of_pos hpos]
    rcases hsign w with h | h
    · exact Or.inl (gap hw h)
    · exact Or.inr (gap (fun he => hw (sub_left_inj.mp he)) h)
  have hDiff (w : ℂ) (hw : w ≠ z) : DifferentiableAt ℂ F w := by
    rcases hgap w hw with h | h
    · refine (differentiableAt_inversePowerSum hR.le ha h).congr_of_eventuallyEq ?_
      have ho : IsOpen {v : ℂ | R < ‖v‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds h] with v hv
      exact hLeft v hv
    · refine ((differentiableAt_inversePowerSum hS hb h).comp w
        (differentiableAt_id.sub_const _)).congr_of_eventuallyEq ?_
      have ho : IsOpen {v : ℂ | S < ‖v - k‖} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds h] with v hv
      exact hRight v hv
  have hbound : ∃ C : ℝ, ∀ w ∈ Metric.ball z 1, w ≠ z → ‖(w - z) ^ 2 * F w‖ ≤ C := by
    refine ⟨A * R * (2 * R + 1) + B * S * (2 * S + 1), ?_⟩
    intro w hw hne
    have hdist : ‖w - z‖ ≤ 1 := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hw).le
    rcases hsign w with h | h
    · obtain ⟨hl, hm⟩ := norm_square_mul_inversePowerSum_le ha₀ hdist h hne ha
      rw [hLeft w hl]
      exact hm.trans (le_add_of_nonneg_right (by positivity))
    · have hrew : (w - k) - (z - k) = w - z := by ring
      obtain ⟨hr, hm⟩ := norm_square_mul_inversePowerSum_le hb₀
        (show ‖(w - k) - (z - k)‖ ≤ 1 by rw [hrew]; exact hdist) h
        (fun he => hne (sub_left_inj.mp he)) hb
      rw [hRight w hr, ← hrew]
      exact hm.trans (le_add_of_nonneg_left (by positivity))
  have hdot (v : ℂ) (hv : v ≠ 0) : 0 < (v * conj v).re := by
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine eq_of_directional_limits_of_bounded_square_mul hDiff hbound hz hzk ?_ ?_
  · refine (tendsto_inversePowerSum_ray hz (hdot z hz) h₁).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    rw [← hLeft]
    have hu' := mem_Ioi.mp hu
    rw [← one_add_mul, ← ofReal_one, ← ofReal_add, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_pos (mem_Ioi.mp hu) hR]
  · refine (tendsto_inversePowerSum_ray hzk (hdot _ hzk) h₂).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    rw [← add_sub_right_comm, ← hRight]
    have hu' := mem_Ioi.mp hu
    rw [add_sub_right_comm, ← one_add_mul, ← ofReal_one, ← ofReal_add, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_pos (mem_Ioi.mp hu) (norm_pos_iff.mpr hzk)]

end EulerBoundary

open Complex Set in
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
  by_cases hk : k = 0
  · subst k
    simp only [eulerCoefficientTransform_zero, sub_zero] at hb
    exact tendsto_nhds_unique ha hb
  obtain ⟨A, hA, hAcoeff⟩ := EulerBoundary.exists_coefficient_bound hz ha
  obtain ⟨B, hB, hBcoeff⟩ := EulerBoundary.exists_coefficient_bound hzk hb
  let R := ‖z‖
  let S := ‖z - k‖
  have hR : 0 < R := norm_pos_iff.mpr hz
  have hS : 0 < S := norm_pos_iff.mpr hzk
  let u := z / (R : ℂ)
  let v := (z - k) / (S : ℂ)
  have hu : ‖u‖ = 1 := by
    change ‖z / (R : ℂ)‖ = 1
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, show ‖z‖ = R from rfl, div_self hR.ne']
  have hv : ‖v‖ = 1 := by
    change ‖(z - k) / (S : ℂ)‖ = 1
    rw [norm_div, norm_real, Real.norm_of_nonneg hS.le,
      show ‖z - k‖ = S from rfl, div_self hS.ne']
  have hze : z = (R : ℂ) * u := by
    change z = (R : ℂ) * (z / (R : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hR.ne')]
  have hzke : z - k = (S : ℂ) * v := by
    change z - k = (S : ℂ) * ((z - k) / (S : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hS.ne')]
  let d := u + v
  by_cases hd : d = 0
  · have he : v = -u := eq_neg_of_add_eq_zero_left (by simpa only [d, add_comm u] using hd)
    have ho : z - k = -(((S / R : ℝ) : ℂ) * z) := by
      rw [hzke, he, hze, ofReal_div]
      field_simp [ofReal_ne_zero.mpr hR.ne']
    exact EulerBoundary.inversePowerSum_eq_of_opposite_rays hz hzk hk (div_pos hS hR)
      hA hB hAcoeff hBcoeff ho ha hb
  · have h₀ : 0 < (d * conj z).re := by
      rw [hze, map_mul, conj_ofReal, mul_left_comm, re_ofReal_mul]
      exact mul_pos hR (EulerBoundary.re_add_mul_conj_pos hu hv hd)
    have h₁ : 0 < (d * conj (z - k)).re := by
      rw [hzke, map_mul, conj_ofReal, mul_left_comm, re_ofReal_mul]
      have hn : v + u ≠ 0 := by simpa [add_comm, d] using hd
      exact mul_pos hS (by
        simpa only [add_comm, d] using EulerBoundary.re_add_mul_conj_pos hv hu hn)
    have hLa := EulerBoundary.tendsto_inversePowerSum_ray hz h₀ ha
    have hLb := EulerBoundary.tendsto_inversePowerSum_ray hzk h₁ hb
    have hout (w : ℂ) (hw : 0 < (d * conj w).re) {r : ℝ} (hr : 0 < r) :
        ‖w‖ < ‖w + (r : ℂ) * d‖ := by
      have he := EulerBoundary.norm_ray_sq w d r
      by_contra! hle
      have hp := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith only [he, hp, mul_pos hr hw, mul_nonneg (sq_nonneg r) (sq_nonneg ‖d‖)]
    apply tendsto_nhds_unique (hLa.congr' ?_) hLb
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    rw [← add_sub_right_comm]
    exact EulerBoundary.inversePowerSum_eq_shift hA hR hS.le hk hAcoeff hBcoeff
      (hout z h₀ hr) (by simpa only [add_sub_right_comm] using hout (z - k) h₁ hr)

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
