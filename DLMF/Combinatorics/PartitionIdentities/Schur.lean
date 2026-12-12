/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.Partitions
public import DLMF.QSeries.Basic.Pochhammer
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Combinatorics.PartitionIdentities.StaircaseAndPentagonal
import DLMF.Combinatorics.Staircase
import DLMF.Combinatorics.BoxedPartitions
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.QSeries.QExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The generating function of Schur partitions (DLMF 26.10.15)

The generating function `∑ p(𝒟'3, n) qⁿ = (-q;q³)_∞ (-q²;q³)_∞` of the partitions in Schur's
theorem, used for (26.10.15) in `DLMF.Combinatorics.PartitionIdentities.RogersRamanujan`.

## Main results

* `hasSum_partitionCountSchur`: `∑ p(𝒟'3, n) qⁿ = (-q;q³)_∞ (-q²;q³)_∞` for `|q| < 1`.
* `SchurSeries.qPochhammerInf_neg_mul_neg_eq`:
  `(-q;q³)_∞ (-q²;q³)_∞ = 1/((q;q⁶)_∞ (q⁵;q⁶)_∞)`.

## Implementation notes

The route (Andrews; Alladi–Gordon):
1. Staircase: a Schur partition with `m` parts `λ_1 > ⋯ > λ_m`, minus `3 (m - t)` from `λ_t`, is a
   partition of `n - 3 C(m, 2)` into `m` parts in which no multiple of `3` is repeated
   (`SchurStaircase.partitionCountSchur_eq_sum`).
2. Splitting by residues mod 3 and scaling each class gives the triple series
   `∑_{i,j,k} q^{3 C(i+j+k, 2) + i + 2j + 3 C(k+1, 2)}/((q³;q³)_i (q³;q³)_j (q³;q³)_k)`.
3. With `I = i + k`, `J = j + k` the sum over `k` is `1` (`SchurSeries.sum_termSub_eq_one`), and
   the triple series factors into two Euler sums (`SchurSeries.hasSum_tripleTerm`).
-/

public section

noncomputable section

open Finset Filter

open DLMF.QSeries
open TauCeti (norm_pow_lt_one)

namespace DLMF.Combinatorics

namespace SchurSeries

/-- `C(m + n, 2) = C(m, 2) + C(n, 2) + m n`. -/
private lemma add_choose_two (m n : ℕ) :
    (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_one_right]
    ring

/-- `(Q;Q)_{n+1} = (Q;Q)_n (1 - Q^{n+1})`. -/
private lemma qPochhammer_self_succ (Q : ℂ) (n : ℕ) :
    qPochhammer Q Q (n + 1) = qPochhammer Q Q n * (1 - Q ^ (n + 1)) := by
  rw [qPochhammer_succ, pow_succ']

/-- `Q^{ab} (Q;Q)_{k+a} (Q;Q)_{k+b} / ((Q;Q)_a (Q;Q)_b (Q;Q)_k)`. -/
private def term (Q : ℂ) (a b k : ℕ) : ℂ :=
  Q ^ (a * b) * qPochhammer Q Q (k + a) * qPochhammer Q Q (k + b) /
    (qPochhammer Q Q a * qPochhammer Q Q b * qPochhammer Q Q k)

/-- `term` with `a = I - k`, `b = J - k`, zero for `k > min I J`. -/
private def termSub (Q : ℂ) (I J k : ℕ) : ℂ :=
  if k ≤ I ∧ k ≤ J then term Q (I - k) (J - k) k else 0

section Recurrence

variable {Q : ℂ} (hQ : ‖Q‖ < 1)
include hQ

/-- Recurrence of `term` in `a` and `k`. -/
private lemma term_succ_succ (a b k : ℕ) :
    term Q (a + 1) b (k + 1) =
      Q ^ (k + b + 1) * term Q a b (k + 1) + (1 - Q ^ (k + b + 1)) * term Q (a + 1) b k := by
  unfold term
  rw [show k + 1 + (a + 1) = k + a + 1 + 1 by ring, show k + 1 + a = k + a + 1 by ring,
    show k + 1 + b = k + b + 1 by ring, show k + (a + 1) = k + a + 1 by ring,
    qPochhammer_self_succ Q (k + a + 1), qPochhammer_self_succ Q (k + b),
    qPochhammer_self_succ Q a, qPochhammer_self_succ Q k]
  have := qPochhammer_self_ne_zero hQ a; have := qPochhammer_self_ne_zero hQ b
  have := qPochhammer_self_ne_zero hQ k; have := qPochhammer_self_ne_zero hQ (k + a + 1)
  have := qPochhammer_self_ne_zero hQ (k + b)
  have := qPochhammerInf_pow_succ_ne_zero hQ a; have := qPochhammerInf_pow_succ_ne_zero hQ k
  field_simp
  ring

/-- Recurrence of `term` in `k` at `a = 0`. -/
private lemma term_zero_succ (b k : ℕ) :
    term Q 0 b (k + 1) = (1 - Q ^ (k + b + 1)) * term Q 0 b k := by
  unfold term
  simp only [Nat.add_zero]
  rw [show k + 1 + b = k + b + 1 by ring, qPochhammer_self_succ Q (k + b),
    qPochhammer_self_succ Q k]
  have := qPochhammer_self_ne_zero hQ b; have := qPochhammer_self_ne_zero hQ k
  have := qPochhammer_self_ne_zero hQ 0; have := qPochhammerInf_pow_succ_ne_zero hQ k
  field_simp

/-- The `k = 0` summand is `Q^{IJ}`. -/
private lemma termSub_zero (I J : ℕ) : termSub Q I J 0 = Q ^ (I * J) := by
  have := qPochhammer_self_ne_zero hQ I; have := qPochhammer_self_ne_zero hQ J
  simp only [termSub, zero_le, and_self, ite_true, term, Nat.sub_zero, zero_add,
    qPochhammer_zero, mul_one]
  field_simp

/-- Recurrence of `termSub` in `I`, `J`, `k`. -/
private lemma termSub_succ_succ (I J k : ℕ) :
    termSub Q (I + 1) (J + 1) (k + 1) =
      Q ^ (J + 1) * termSub Q I (J + 1) (k + 1) + (1 - Q ^ (J + 1)) * termSub Q I J k := by
  unfold termSub
  by_cases hk : k ≤ I ∧ k ≤ J
  · obtain ⟨a, rfl⟩ : ∃ a, I = k + a := ⟨I - k, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, J = k + b := ⟨J - k, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left hk, show k + a + 1 - (k + 1) = a by omega,
      show k + b + 1 - (k + 1) = b by omega, show k + a - k = a by omega,
      show k + b - k = b by omega]
    rcases a with _ | a
    · rw [ite_eq_right (by omega), mul_zero, zero_add, term_zero_succ hQ]
    · rw [ite_eq_left (by omega), show k + (a + 1) - (k + 1) = a by omega, term_succ_succ hQ]
  · rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_right (by omega)]; ring

/-- `∑_k Q^{(I-k)(J-k)} (Q)_I (Q)_J / ((Q)_{I-k} (Q)_{J-k} (Q)_k) = 1`. -/
private theorem sum_termSub_eq_one (I J : ℕ) : ∑ k ∈ range (I + 1), termSub Q I J k = 1 := by
  induction I generalizing J with
  | zero => simp [termSub_zero hQ]
  | succ I ih =>
    rcases J with _ | J
    · rw [sum_range_succ', termSub_zero hQ, mul_zero, pow_zero, add_eq_right]
      exact sum_eq_zero fun k _ => by simp [termSub]
    · rw [sum_range_succ', termSub_zero hQ]
      simp_rw [termSub_succ_succ hQ]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih J]
      have h1 := ih (J + 1)
      rw [sum_range_succ', termSub_zero hQ] at h1
      rw [sum_range_succ, show termSub Q I (J + 1) (I + 1) = 0 by simp [termSub], add_zero]
      rw [show (I + 1) * (J + 1) = (J + 1) + I * (J + 1) by ring, pow_add]
      linear_combination Q ^ (J + 1) * h1

end Recurrence

/-- The summand `q^{3 C(i+j+k, 2) + i + 2j + 3 C(k+1, 2)}/((Q;Q)_i (Q;Q)_j (Q;Q)_k)`, `Q = q³`,
of the generating function of Schur partitions with `i`, `j`, `k` parts `≡ 1, 2, 0 (mod 3)`. -/
private def tripleTerm (q : ℂ) (i j k : ℕ) : ℂ :=
  q ^ (3 * (i + j + k).choose 2 + i + 2 * j + 3 * (k + 1).choose 2) /
    (qPochhammer (q ^ 3) (q ^ 3) i * qPochhammer (q ^ 3) (q ^ 3) j *
      qPochhammer (q ^ 3) (q ^ 3) k)

/-- Exponent bookkeeping for `tripleTerm_eq`. -/
private lemma tripleTerm_exponent (a b k : ℕ) :
    3 * (a + b + k).choose 2 + a + 2 * b + 3 * (k + 1).choose 2 =
      (3 * (a + k).choose 2 + (a + k)) + (3 * (b + k).choose 2 + 2 * (b + k)) + 3 * (a * b) := by
  rw [show a + b + k = (a + k) + b by ring, add_choose_two (a + k) b, add_choose_two b k,
    add_choose_two k 1]
  rw [show (1 : ℕ).choose 2 = 0 from rfl]
  ring

/-- Splitting the summand: with `I = a + k`, `J = b + k`, it is the product of the Euler
summands in `I` and `J` and `term (q³) a b k`. -/
private lemma tripleTerm_eq {q : ℂ} (hq : ‖q‖ < 1) (a b k : ℕ) :
    tripleTerm q a b k =
      q ^ (3 * (a + k).choose 2 + (a + k)) / qPochhammer (q ^ 3) (q ^ 3) (a + k) *
        (q ^ (3 * (b + k).choose 2 + 2 * (b + k)) / qPochhammer (q ^ 3) (q ^ 3) (b + k)) *
          term (q ^ 3) a b k := by
  have hQ : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have := qPochhammer_self_ne_zero hQ a; have := qPochhammer_self_ne_zero hQ b
  have := qPochhammer_self_ne_zero hQ k; have := qPochhammer_self_ne_zero hQ (a + k)
  have := qPochhammer_self_ne_zero hQ (b + k)
  rw [tripleTerm, tripleTerm_exponent, term, add_comm k a, add_comm k b, ← pow_mul, pow_add,
    pow_add]
  field_simp

/-- The summand is bounded by `D³ |q|^{i+j+k}`. -/
private lemma norm_tripleTerm_le {q : ℂ} (hq : ‖q‖ < 1) {D : ℝ}
    (hD : ∀ n, ‖(qPochhammer (q ^ 3) (q ^ 3) n)⁻¹‖ ≤ D) (i j k : ℕ) :
    ‖tripleTerm q i j k‖ ≤ D ^ 3 * (‖q‖ ^ i * ‖q‖ ^ j * ‖q‖ ^ k) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have he : i + j + k ≤ 3 * (i + j + k).choose 2 + i + 2 * j + 3 * (k + 1).choose 2 := by
    have : k ≤ (k + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    omega
  rw [tripleTerm, div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow,
    ← pow_add, ← pow_add]
  have h3 : ‖(qPochhammer (q ^ 3) (q ^ 3) i)⁻¹‖ * ‖(qPochhammer (q ^ 3) (q ^ 3) j)⁻¹‖ *
      ‖(qPochhammer (q ^ 3) (q ^ 3) k)⁻¹‖ ≤ D * D * D := by
    gcongr <;> exact hD _
  calc _ ≤ ‖q‖ ^ (i + j + k) * (D * D * D) :=
        mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hq.le he) h3 (by positivity)
          (by positivity)
    _ = _ := by ring

/-- The triple series is absolutely summable. -/
private lemma summable_tripleTerm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun x : (ℕ × ℕ) × ℕ => tripleTerm q x.1.1 x.1.2 x.2 := by
  obtain ⟨D, hD⟩ := exists_norm_recip_qPochhammer_le (norm_pow_lt_one hq (by norm_num : 3 ≠ 0))
  have hg : Summable fun n : ℕ => ‖‖q‖ ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg q) hq
  have h3 := summable_mul_of_summable_norm (summable_mul_of_summable_norm hg hg).norm hg
  refine Summable.of_norm_bounded (h3.mul_left (D ^ 3)) fun x => ?_
  exact norm_tripleTerm_le hq hD _ _ _

/-- Euler's identity `∑ Q^{C(n,2)} xⁿ/(Q;Q)_n = (-x;Q)_∞` with `Q = q³`, as an absolutely
convergent series for `|x| < 1`. -/
private lemma hasSum_euler {q : ℂ} (hq : ‖q‖ < 1) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (q ^ 3) ^ n.choose 2 * x ^ n / qPochhammer (q ^ 3) (q ^ 3) n)
        (qPochhammerInf (-x) (q ^ 3)) ∧
      Summable fun n : ℕ => ‖(q ^ 3) ^ n.choose 2 * x ^ n / qPochhammer (q ^ 3) (q ^ 3) n‖ := by
  have hQ : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  obtain ⟨D, hD⟩ := exists_norm_recip_qPochhammer_le hQ
  have hn : Summable fun n : ℕ =>
      ‖(q ^ 3) ^ n.choose 2 * x ^ n / qPochhammer (q ^ 3) (q ^ 3) n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left D)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : (‖q‖ ^ 3) ^ n.choose 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le)
    calc _ ≤ 1 * ‖x‖ ^ n * D := by
          gcongr <;> first | exact hD n | exact (norm_pow x n).le
      _ = D * ‖x‖ ^ n := by ring
  refine ⟨?_, hn⟩
  rw [← tsum_qExp hQ x]
  exact hn.of_norm.hasSum

/-- The triple series sums to `(-q;q³)_∞ (-q²;q³)_∞`: substitute `I = i + k`, `J = j + k` and
sum over `k` by `sum_termSub_eq_one`. -/
private theorem hasSum_tripleTerm {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun x : (ℕ × ℕ) × ℕ => tripleTerm q x.1.1 x.1.2 x.2)
      (qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3)) := by
  have hQ : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  set P := qPochhammer (q ^ 3) (q ^ 3)
  set u : ℕ → ℂ := fun I => q ^ (3 * I.choose 2 + I) / P I
  set v : ℕ → ℂ := fun J => q ^ (3 * J.choose 2 + 2 * J) / P J
  have hu' : ∀ I, u I = (q ^ 3) ^ I.choose 2 * q ^ I / P I := fun I => by
    rw [← pow_mul, ← pow_add]
  have hv' : ∀ J, v J = (q ^ 3) ^ J.choose 2 * (q ^ 2) ^ J / P J := fun J => by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  obtain ⟨hu, hun⟩ := hasSum_euler hq hq
  obtain ⟨hv, hvn⟩ := hasSum_euler hq (norm_pow_lt_one hq (by norm_num : 2 ≠ 0))
  replace hu : HasSum u (qPochhammerInf (-q) (q ^ 3)) := by convert hu using 2 with I; exact hu' I
  replace hun : Summable fun I => ‖u I‖ := by convert hun using 3 with I; exact hu' I
  replace hv : HasSum v (qPochhammerInf (-(q ^ 2)) (q ^ 3)) := by
    convert hv using 2 with J; exact hv' J
  replace hvn : Summable fun J => ‖v J‖ := by convert hvn using 3 with J; exact hv' J
  have huv := hu.mul hv (summable_mul_of_summable_norm hun hvn)
  set G : (ℕ × ℕ) × ℕ → ℂ := fun y =>
    if y.2 ≤ y.1.1 ∧ y.2 ≤ y.1.2 then tripleTerm q (y.1.1 - y.2) (y.1.2 - y.2) y.2 else 0
  set e : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × ℕ := fun x => ((x.1.1 + x.2, x.1.2 + x.2), x.2)
  have he : Function.Injective e := by
    rintro ⟨⟨a, b⟩, k⟩ ⟨⟨a', b'⟩, k'⟩ h
    simp only [e, Prod.mk.injEq] at h ⊢
    omega
  have hGe : G ∘ e = fun x : (ℕ × ℕ) × ℕ => tripleTerm q x.1.1 x.1.2 x.2 := by
    ext ⟨⟨a, b⟩, k⟩
    simp [G, e]
  have hzero : ∀ y ∉ Set.range e, G y = 0 := by
    rintro ⟨⟨I, J⟩, k⟩ hy
    simp only [G]
    refine ite_eq_right fun h => absurd ⟨((I - k, J - k), k), ?_⟩ hy
    exact Prod.ext (Prod.ext (by simp only [e]; omega) (by simp only [e]; omega)) rfl
  have hGs : Summable G := (he.summable_iff hzero).mp (hGe ▸ summable_tripleTerm hq)
  have hfib : ∀ p : ℕ × ℕ, HasSum (fun k => G (p, k)) (u p.1 * v p.2) := by
    rintro ⟨I, J⟩
    have hs : ∀ k ∉ range (I + 1), G ((I, J), k) = 0 := fun k hk => by
      simp only [mem_range, not_lt] at hk
      simp only [G]; exact ite_eq_right fun h => by omega
    suffices h : ∑ k ∈ range (I + 1), G ((I, J), k) = u I * v J by
      rw [← h]; exact hasSum_sum_of_ne_finset_zero hs
    rw [← mul_one (u I * v J), ← sum_termSub_eq_one hQ I J, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [G, termSub]
    split_ifs with h
    · rw [tripleTerm_eq hq, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2]
    · rw [mul_zero]
  have hG := (hGs.hasSum.prod_fiberwise hfib).unique huv
  rw [← hGe, he.hasSum_iff hzero, ← hG]
  exact hGs.hasSum

/-- Euler's step: `(-q;q³)_∞ (-q²;q³)_∞ = 1/((q;q⁶)_∞ (q⁵;q⁶)_∞)`. -/
theorem qPochhammerInf_neg_mul_neg_eq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3) =
      1 / (qPochhammerInf (q ^ 1) (q ^ 6) * qPochhammerInf (q ^ 5) (q ^ 6)) := by
  have hQ : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h1 := qPochhammerInf_mul_neg_self (a := q) hQ
  have h2 := qPochhammerInf_mul_neg_self (a := q ^ 2) hQ
  have h3 := qPochhammerInf_eq_mul_sq_base (a := q) hQ
  have h4 := qPochhammerInf_eq_mul_sq_base (a := q ^ 2) hQ
  simp only [← pow_mul, ← pow_add, ← pow_succ'] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  rw [h3] at h1
  rw [h4] at h2
  have hA := qPochhammerInf_ne_zero_of_norm_lt_one hq h6
  have hB := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num : 2 ≠ 0)) h6
  have hC := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num : 4 ≠ 0)) h6
  have hD := qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num : 5 ≠ 0)) h6
  rw [pow_one]
  field_simp
  refine mul_right_cancel₀ (mul_ne_zero hB hC) ?_
  linear_combination (qPochhammerInf (-(q ^ 2)) (q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 6) *
    qPochhammerInf (q ^ 5) (q ^ 6)) * h1 + qPochhammerInf (q ^ 2) (q ^ 6) * h2

end SchurSeries

namespace SchurStaircase

/-- Consecutive parts of a Schur partition in decreasing order: a drop of at least `3`, exactly
`3` only between non-multiples of `3`. -/
private def SchurStep (a b : ℕ) : Prop := b + 3 ≤ a ∧ (b + 3 = a → ¬ 3 ∣ b)

/-- Consecutive entries after subtracting the staircase: weakly decreasing, equal entries are
not multiples of `3`. -/
private def ShiftedStep (a b : ℕ) : Prop := b ≤ a ∧ (b = a → ¬ 3 ∣ b)

/-- Schur steps compose. -/
private instance : IsTrans ℕ SchurStep := ⟨fun a b c h1 h2 => ⟨by unfold SchurStep at *; omega,
  fun h => by unfold SchurStep at *; omega⟩⟩

/-- Shifted steps compose. -/
private instance : IsTrans ℕ ShiftedStep := ⟨fun a b c h1 h2 => ⟨by unfold ShiftedStep at *; omega,
  fun h => by
    unfold ShiftedStep at *
    rw [show c = b by omega]; exact h1.2 (by omega)⟩⟩

/-- Subtracting the staircase turns Schur steps into shifted steps. -/
private lemma isChain_staircaseSub {l : List ℕ} (hc : l.IsChain SchurStep)
    (hd : DominatesStaircase 3 0 l) : (staircaseSub 3 0 l).IsChain ShiftedStep := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp [staircaseSub]
    · have h2 : SchurStep a b := (List.isChain_cons_cons.mp hc).1
      have hb := hd.2.1
      simp only [staircaseSub, List.length_cons] at ih hb ⊢
      refine List.IsChain.cons_cons ?_ (ih hc.tail hd.2)
      unfold SchurStep at h2
      refine ⟨by omega, fun h h3 => h2.2 (by omega) ?_⟩
      have : b = b - (3 * t'.length + 0) + 3 * t'.length := by omega
      rw [this]; exact dvd_add h3 (dvd_mul_right 3 _)

/-- Adding the staircase turns shifted steps into Schur steps. -/
private lemma isChain_staircaseAdd {l : List ℕ} (hc : l.IsChain ShiftedStep) :
    (staircaseAdd 3 0 l).IsChain SchurStep := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · simp [staircaseAdd]
    · have h2 : ShiftedStep a b := (List.isChain_cons_cons.mp hc).1
      simp only [staircaseAdd, List.length_cons] at ih ⊢
      refine List.IsChain.cons_cons ?_ (ih hc.tail)
      unfold ShiftedStep at h2
      refine ⟨by omega, fun h h3 => h2.2 (by omega) ?_⟩
      exact (Nat.dvd_add_right (dvd_mul_right 3 t'.length)).mp (by simpa [add_comm] using h3)

/-- Subtracting the staircase undoes adding it. -/
private lemma staircaseSub_staircaseAdd (l : List ℕ) :
    staircaseSub 3 0 (staircaseAdd 3 0 l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [staircaseSub, staircaseAdd, ih]

/-- On a list that dominates the staircase, adding the staircase undoes subtracting it. -/
private lemma staircaseAdd_staircaseSub {l : List ℕ} (h : DominatesStaircase 3 0 l) :
    staircaseAdd 3 0 (staircaseSub 3 0 l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [DominatesStaircase] at h
    simp only [staircaseSub, staircaseAdd, length_staircaseSub, ih h.2, List.cons.injEq, and_true]
    omega

/-- Adding the staircase to a list of length `m` raises its sum by `3 C(m, 2)`. -/
private lemma sum_staircaseAdd (l : List ℕ) :
    (staircaseAdd 3 0 l).sum = l.sum + 3 * l.length.choose 2 := by
  induction l with
  | nil => simp [staircaseAdd]
  | cons a t ih =>
    simp only [staircaseAdd, List.sum_cons, ih, List.length_cons, Nat.choose_succ_succ',
      Nat.choose_one_right]
    ring

/-- A staircase domination with a larger offset implies one with a smaller offset. -/
private lemma dominatesStaircase_zero {l : List ℕ} (h : DominatesStaircase 3 1 l) :
    DominatesStaircase 3 0 l := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨by have := h.1; omega, ih h.2⟩

/-- A chain of Schur steps with entries at least `1` dominates the staircase `3 (len - 1 - i) + 1`.
-/
private lemma dominatesStaircase_of_isChain {l : List ℕ} (hc : l.IsChain SchurStep)
    (hs : ∀ x ∈ l, 1 ≤ x) : DominatesStaircase 3 1 l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    refine ⟨?_, ih hc.tail fun x hx => hs x (List.mem_cons_of_mem a hx)⟩
    rcases t with _ | ⟨b, t'⟩
    · simpa using hs a (by simp)
    · have h1 := (ih hc.tail fun x hx => hs x (List.mem_cons_of_mem a hx)).1
      have h2 : b + 3 ≤ a := (List.isChain_cons_cons.mp hc).1.1
      simp only [List.length_cons] at h1 ⊢
      omega

/-- Entries of a list dominating the staircase `3 (len - 1 - i) + 1`, staircase removed, are
positive. -/
private lemma one_le_of_mem_staircaseSub {l : List ℕ} (h : DominatesStaircase 3 1 l) {x : ℕ}
    (hx : x ∈ staircaseSub 3 0 l) : 1 ≤ x := by
  induction l with
  | nil => simp [staircaseSub] at hx
  | cons a t ih =>
    simp only [staircaseSub, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := h.1; omega
    · exact ih h.2 hx

/-- Adding the staircase keeps entries positive. -/
private lemma one_le_of_mem_staircaseAdd {l : List ℕ} (hs : ∀ y ∈ l, 1 ≤ y) {x : ℕ}
    (hx : x ∈ staircaseAdd 3 0 l) : 1 ≤ x := by
  induction l with
  | nil => simp [staircaseAdd] at hx
  | cons a t ih =>
    simp only [staircaseAdd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := hs a (by simp); omega
    · exact ih (fun y hy => hs y (List.mem_cons_of_mem a hy)) hx

/-- A weakly decreasing list whose multiset satisfies Schur's condition is a pairwise chain of
Schur steps. -/
private lemma pairwise_schurStep {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (h3 : ∀ a ∈ l, ∀ b ∈ l.erase a, a + 3 ≤ b ∨ b + 3 ≤ a)
    (h6 : ∀ a ∈ l, ∀ b ∈ l.erase a, 3 ∣ a → 3 ∣ b → a + 6 ≤ b ∨ b + 6 ≤ a) :
    l.Pairwise SchurStep := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons c t ih =>
    rw [List.pairwise_cons] at hsort ⊢
    refine ⟨fun b hb => ?_, ih hsort.2 (fun a ha b hb => ?_) fun a ha b hb => ?_⟩
    · have hb' : b ∈ (c :: t).erase c := by simpa using hb
      have h1 := h3 c (by simp) b hb'
      have h2 := hsort.1 b hb
      refine ⟨by omega, fun he hb3 => ?_⟩
      have := h6 c (by simp) b hb' (by rw [← he]; exact dvd_add hb3 (dvd_refl 3)) hb3
      omega
    · exact h3 a (List.mem_cons_of_mem c ha) b
        (((List.sublist_cons_self c t).erase a).subset hb)
    · exact h6 a (List.mem_cons_of_mem c ha) b
        (((List.sublist_cons_self c t).erase a).subset hb)

/-- A pairwise chain of Schur steps satisfies Schur's condition. -/
private lemma schur_of_pairwise {l : List ℕ} (h : l.Pairwise SchurStep) :
    (∀ a ∈ l, ∀ b ∈ l.erase a, a + 3 ≤ b ∨ b + 3 ≤ a) ∧
      ∀ a ∈ l, ∀ b ∈ l.erase a, 3 ∣ a → 3 ∣ b → a + 6 ≤ b ∨ b + 6 ≤ a := by
  have key : ∀ a b : ℕ, SchurStep a b → b + 3 ≤ a ∧ (3 ∣ a → 3 ∣ b → b + 6 ≤ a) :=
    fun a b hab => ⟨hab.1, fun ha hb => by
      rcases Nat.lt_or_ge (b + 3) a with h' | h'
      · obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; omega
      · exact absurd hb (hab.2 (by have := hab.1; omega))⟩
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨ih3, ih6⟩ := ih h.2
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩ <;>
    · by_cases hac : c = a
      · subst hac
        rw [List.erase_cons_head] at hb
        have := key c b (h.1 b hb)
        first | exact Or.inr this.1 | exact fun h1 h2 => Or.inr (this.2 h1 h2)
      · rw [List.erase_cons_tail (by simpa using hac)] at hb
        have ha' : a ∈ t := by
          rcases List.mem_cons.mp ha with h' | h'
          · exact absurd h'.symm hac
          · exact h'
        rcases List.mem_cons.mp hb with rfl | hb
        · have := key b a (h.1 a ha')
          first | exact Or.inl this.1 | exact fun h1 h2 => Or.inl (this.2 h2 h1)
        · first | exact ih3 a ha' b hb | exact ih6 a ha' b hb

/-- A pairwise chain of shifted steps has no repeated multiple of `3`. -/
private lemma nodup_filter_of_pairwise {l : List ℕ} (h : l.Pairwise ShiftedStep) :
    (l.filter fun x => 3 ∣ x).Nodup := by
  refine List.pairwise_filter.mpr (h.imp fun hab _ hb e => ?_)
  simp only [decide_eq_true_eq] at hb
  exact hab.2 e.symm hb

/-- A weakly decreasing list without repeated multiple of `3` is a pairwise chain of shifted
steps. -/
private lemma pairwise_shiftedStep {l : List ℕ} (hsort : l.Pairwise (· ≥ ·))
    (h : (l.filter fun x => 3 ∣ x).Nodup) : l.Pairwise ShiftedStep := by
  have h' := List.pairwise_filter.mp h
  refine (hsort.and h').imp fun ⟨hab, hn⟩ => ⟨hab, fun e hb => ?_⟩
  subst e
  exact hn (by simpa using hb) (by simpa using hb) rfl

/-- Schur steps compose (for chains). -/
private instance : Trans SchurStep SchurStep SchurStep := ⟨fun h1 h2 => _root_.trans h1 h2⟩

/-- Shifted steps compose (for chains). -/
private instance : Trans ShiftedStep ShiftedStep ShiftedStep := ⟨fun h1 h2 => _root_.trans h1 h2⟩

/-- Sorting a weakly decreasing list in decreasing order gives the list back. -/
private lemma sort_coe_of_pairwise_ge {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) :
    (↑L : Multiset ℕ).sort (· ≥ ·) = L := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hL

/-- The decreasing parts of a Schur partition of `n` with `m` parts, staircase removed. -/
private lemma source_facts {n m : ℕ} (p : n.Partition) (hS : SchurCondition p)
    (hc : p.parts.card = m) :
    DominatesStaircase 3 0 (partsSortDesc p) ∧ (staircaseSub 3 0 (partsSortDesc p)).length = m ∧
      (staircaseSub 3 0 (partsSortDesc p)).sum + 3 * m.choose 2 = n ∧
      (staircaseSub 3 0 (partsSortDesc p)).Pairwise ShiftedStep ∧
      ∀ x ∈ staircaseSub 3 0 (partsSortDesc p), 1 ≤ x := by
  set l := partsSortDesc p
  have hcoe : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have hmem : ∀ a, a ∈ l ↔ a ∈ p.parts := fun a => by rw [← hcoe, Multiset.mem_coe]
  have herase : ∀ a b, b ∈ l.erase a ↔ b ∈ p.parts.erase a := fun a b => by
    rw [← hcoe, Multiset.coe_erase, Multiset.mem_coe]
  have hP : l.Pairwise SchurStep :=
    pairwise_schurStep (Multiset.pairwise_sort _ _)
      (fun a ha b hb => hS.1 a ((hmem a).1 ha) b ((herase a b).1 hb))
      (fun a ha b hb => hS.2 a ((hmem a).1 ha) b ((herase a b).1 hb))
  have hD1 := dominatesStaircase_of_isChain hP.isChain fun x hx => p.parts_pos ((hmem x).1 hx)
  have hD0 := dominatesStaircase_zero hD1
  have hlen : l.length = m := by rw [← hc, ← hcoe, Multiset.coe_card]
  have hsum := sum_staircaseAdd (staircaseSub 3 0 l)
  rw [staircaseAdd_staircaseSub hD0, length_staircaseSub, hlen] at hsum
  have hps : l.sum = n := by rw [← p.parts_sum, ← hcoe, Multiset.sum_coe]
  exact ⟨hD0, by rw [length_staircaseSub, hlen], by omega,
    (isChain_staircaseSub hP.isChain hD0).pairwise,
    fun x hx => one_le_of_mem_staircaseSub hD1 hx⟩

/-- The decreasing parts of a target partition of `N` with `m` parts, staircase added. -/
private lemma target_facts {N m : ℕ} (q : N.Partition) (hc : q.parts.card = m)
    (hn : (q.parts.filter (3 ∣ ·)).Nodup) :
    (staircaseAdd 3 0 (partsSortDesc q)).sum = N + 3 * m.choose 2 ∧
      (staircaseAdd 3 0 (partsSortDesc q)).length = m ∧
      (staircaseAdd 3 0 (partsSortDesc q)).Pairwise SchurStep ∧
      (partsSortDesc q).Pairwise ShiftedStep ∧
      ∀ x ∈ staircaseAdd 3 0 (partsSortDesc q), 1 ≤ x := by
  set l := partsSortDesc q
  have hcoe : (↑l : Multiset ℕ) = q.parts := Multiset.sort_eq _ _
  have hlen : l.length = m := by rw [← hc, ← hcoe, Multiset.coe_card]
  have hS : l.Pairwise ShiftedStep := by
    refine pairwise_shiftedStep (Multiset.pairwise_sort _ _) ?_
    rw [← hcoe, Multiset.filter_coe, Multiset.coe_nodup] at hn
    exact hn
  refine ⟨?_, by rw [length_staircaseAdd, hlen], (isChain_staircaseAdd hS.isChain).pairwise, hS,
    fun x hx => one_le_of_mem_staircaseAdd (fun y hy => q.parts_pos (by
      rw [← hcoe]; exact Multiset.mem_coe.mpr hy)) hx⟩
  rw [sum_staircaseAdd, hlen, ← q.parts_sum, ← hcoe, Multiset.sum_coe]

/-- The staircase bijection for Schur partitions: those of `n` with `m` parts correspond to the
partitions of `n - 3 C(m, 2)` into `m` parts in which no multiple of `3` is repeated. -/
private theorem card_schur_eq (m : ℕ) {n N : ℕ} (hN : N + 3 * m.choose 2 = n) :
    #{p : n.Partition | SchurCondition p ∧ p.parts.card = m} =
      #{q : N.Partition | q.parts.card = m ∧ (q.parts.filter (3 ∣ ·)).Nodup} := by
  refine card_bij' (fun p hp => ⟨↑(staircaseSub 3 0 (partsSortDesc p)),
      fun {x} hx => by
        simp only [mem_filter, mem_univ, true_and] at hp
        exact (source_facts p hp.1 hp.2).2.2.2.2 x (Multiset.mem_coe.mp hx), by
        simp only [mem_filter, mem_univ, true_and] at hp
        have := (source_facts p hp.1 hp.2).2.2.1
        rw [Multiset.sum_coe]; omega⟩)
    (fun q hq => ⟨↑(staircaseAdd 3 0 (partsSortDesc q)),
      fun {x} hx => by
        simp only [mem_filter, mem_univ, true_and] at hq
        exact (target_facts q hq.1 hq.2).2.2.2.2 x (Multiset.mem_coe.mp hx), by
        simp only [mem_filter, mem_univ, true_and] at hq
        rw [Multiset.sum_coe, (target_facts q hq.1 hq.2).1, hN]⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨-, hlen, -, hpw, -⟩ := source_facts p hp.1 hp.2
    refine ⟨by rw [Multiset.coe_card, hlen], ?_⟩
    rw [Multiset.filter_coe, Multiset.coe_nodup]
    exact nodup_filter_of_pairwise hpw
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨-, hlen, hpw, -, -⟩ := target_facts q hq.1 hq.2
    have hcoe : ∀ a, (↑(staircaseAdd 3 0 (partsSortDesc q)) : Multiset ℕ).erase a =
        ↑((staircaseAdd 3 0 (partsSortDesc q)).erase a) := fun a => Multiset.coe_erase _ _
    obtain ⟨h3, h6⟩ := schur_of_pairwise hpw
    refine ⟨⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩, by rw [Multiset.coe_card, hlen]⟩
    · rw [hcoe] at hb; exact h3 a ha b hb
    · rw [hcoe] at hb; exact h6 a ha b hb
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨hD0, -, -, hpw, -⟩ := source_facts p hp.1 hp.2
    apply Nat.Partition.ext
    change (↑(staircaseAdd 3 0 ((↑(staircaseSub 3 0 (partsSortDesc p)) : Multiset ℕ).sort
      (· ≥ ·))) : Multiset ℕ) = p.parts
    rw [sort_coe_of_pairwise_ge (hpw.imp fun h => h.1), staircaseAdd_staircaseSub hD0]
    exact Multiset.sort_eq _ _
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    obtain ⟨-, -, hpw, -, -⟩ := target_facts q hq.1 hq.2
    apply Nat.Partition.ext
    change (↑(staircaseSub 3 0 ((↑(staircaseAdd 3 0 (partsSortDesc q)) : Multiset ℕ).sort
      (· ≥ ·))) : Multiset ℕ) = q.parts
    rw [sort_coe_of_pairwise_ge (hpw.imp fun h => by have := h.1; omega),
      staircaseSub_staircaseAdd]
    exact Multiset.sort_eq _ _

/-- Schur partitions by number of parts: `p(𝒟'3, n) = ∑_m #{μ ⊢ n - 3 C(m, 2) : m parts, no
multiple of 3 repeated}`. -/
private theorem partitionCountSchur_eq_sum (n : ℕ) :
    partitionCountSchur n = ∑ m ∈ range (n + 1) with 3 * m.choose 2 ≤ n,
      #{q : (n - 3 * m.choose 2).Partition | q.parts.card = m ∧
        (q.parts.filter (3 ∣ ·)).Nodup} := by
  rw [partitionCountSchur, card_eq_sum_card_fiberwise (f := fun p : n.Partition => p.parts.card)
    (t := range (n + 1)) (fun p _ => by simpa [Nat.lt_succ_iff] using p.card_parts_le),
    sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [filter_filter]
  split_ifs with h
  · exact card_schur_eq m (by omega)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨hS, hc⟩
    have := (source_facts p hS hc).2.2.1
    omega

/-- Sum of a multiset of positive entries after `y ↦ 3y + r - 3`. -/
private lemma sum_map_scale_up (r : ℕ) (s : Multiset ℕ) (hs : ∀ y ∈ s, 1 ≤ y) :
    (s.map fun y => 3 * y + r - 3).sum + 3 * Multiset.card s = 3 * s.sum + r * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h3 : 3 * a + r - 3 + 3 = 3 * a + r := by omega
    nlinarith

/-- Sum of a multiset of entries `≡ r (mod 3)` after `x ↦ (x + 3 - r)/3`. -/
private lemma sum_map_scale_down (r : ℕ) (hr3 : r ≤ 3) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, x % 3 = r % 3 ∧ 1 ≤ x) :
    3 * (s.map fun x => (x + 3 - r) / 3).sum + r * Multiset.card s =
      s.sum + 3 * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have := ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h3 : 3 * ((a + 3 - r) / 3) + r = a + 3 := by omega
    nlinarith

/-- Partitions into `i` parts of one residue class `r (mod 3)` (`r = 3` for multiples of `3`),
optionally distinct, against partitions into `i` parts, by `x ↦ (x + 3 - r)/3`. -/
private lemma card_residue_eq (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (d : Prop) [Decidable d] (i : ℕ)
    {n M : ℕ} (h : n + 3 * i = 3 * M + r * i) :
    #{p : n.Partition | (∀ x ∈ p.parts, x % 3 = r % 3) ∧ p.parts.card = i ∧
        (d → p.parts.Nodup)} =
      #{p : M.Partition | p.parts.card = i ∧ (d → p.parts.Nodup)} := by
  have hfg : ∀ x, x % 3 = r % 3 → 1 ≤ x → 3 * ((x + 3 - r) / 3) + r - 3 = x := by omega
  have hgf : ∀ y, 1 ≤ y → (3 * y + r - 3 + 3 - r) / 3 = y := by omega
  refine card_bij' (fun p hp => ⟨p.parts.map fun x => (x + 3 - r) / 3, fun {y} hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      simp only [mem_filter, mem_univ, true_and] at hp
      have := hp.1 x hx; have := p.parts_pos hx; omega, by
      simp only [mem_filter, mem_univ, true_and] at hp
      have := sum_map_scale_down r hr3 p.parts fun x hx => ⟨hp.1 x hx, p.parts_pos hx⟩
      rw [p.parts_sum, hp.2.1] at this
      omega⟩)
    (fun q hq => ⟨q.parts.map fun y => 3 * y + r - 3, fun {x} hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := q.parts_pos hy; omega, by
      have := sum_map_scale_up r q.parts fun y hy => q.parts_pos hy
      simp only [mem_filter, mem_univ, true_and] at hq
      rw [q.parts_sum, hq.1] at this
      omega⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨by rw [Multiset.card_map, hp.2.1], fun hd => (hp.2.2 hd).map_on fun x hx y hy e => ?_⟩
    rw [← hfg x (hp.1 x hx) (p.parts_pos hx), ← hfg y (hp.1 y hy) (p.parts_pos hy), e]
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨fun x hx => ?_, by rw [Multiset.card_map, hq.1],
      fun hd => (hq.2 hd).map_on fun x hx y hy e => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      have := q.parts_pos hy; omega
    · rw [← hgf x (q.parts_pos hx), ← hgf y (q.parts_pos hy), e]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    apply Nat.Partition.ext
    change Multiset.map _ (Multiset.map _ p.parts) = p.parts
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx => hfg x (hp.1 x hx) (p.parts_pos hx)).trans
      (Multiset.map_id' _)
  · intro q _
    apply Nat.Partition.ext
    change Multiset.map _ (Multiset.map _ q.parts) = q.parts
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun y hy => hgf y (q.parts_pos hy)).trans (Multiset.map_id' _)

/-- `PartsDifferAtLeast 1` says that the parts are distinct. -/
private lemma partsDifferAtLeast_one_iff {n : ℕ} (p : n.Partition) :
    PartsDifferAtLeast 1 p ↔ p.parts.Nodup := by
  classical
  rw [partsDifferAtLeast_iff, Multiset.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_contra! ha
    have hmem : a ∈ p.parts := Multiset.count_pos.mp (by omega)
    have hmem' : a ∈ p.parts.erase a := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    have := h a hmem a hmem'
    omega
  · intro h a ha b hb
    have hne : b ≠ a := by
      rintro rfl
      have h1 := h b
      have h2 : 0 < Multiset.count b (p.parts.erase b) := Multiset.count_pos.mpr hb
      rw [Multiset.count_erase_self] at h2
      omega
    omega

/-- A partition into `i` parts `≡ r (mod 3)` has size `3 N + r i`. -/
private lemma exists_eq_of_residue (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) {n : ℕ} (p : n.Partition)
    (hp : ∀ x ∈ p.parts, x % 3 = r % 3) : ∃ N, n = 3 * N + r * Multiset.card p.parts := by
  have h := sum_map_scale_down r hr3 p.parts fun x hx => ⟨hp x hx, p.parts_pos hx⟩
  have hle : Multiset.card p.parts ≤ (p.parts.map fun x => (x + 3 - r) / 3).sum := by
    have := Multiset.card_nsmul_le_sum (s := p.parts.map fun x => (x + 3 - r) / 3) (a := 1)
      fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        have := hp x hx; have := p.parts_pos hx; omega
    simpa using this
  refine ⟨(p.parts.map fun x => (x + 3 - r) / 3).sum - Multiset.card p.parts, ?_⟩
  rw [p.parts_sum] at h
  omega

/-- Partitions of `3 N + r i` into `i` parts `≡ r (mod 3)`, `r = 1, 2`: `p_{≤ i}(N)`. -/
private lemma card_residue_eq_atMost (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 2) (i N : ℕ) :
    #{p : (3 * N + r * i).Partition | (∀ x ∈ p.parts, x % 3 = r % 3) ∧ p.parts.card = i ∧
        (False → p.parts.Nodup)} = partitionCountAtMostParts i N := by
  rw [card_residue_eq r hr1 (by omega) False i (M := N + i) (by ring)]
  have h := card_partsDiffer_exactLength 0 1 i (N + i) le_rfl
  split_ifs at h with hh
  · rw [show N + i - (0 * i.choose 2 + 1 * i) = N by omega] at h
    rw [← h]
    congr 1
    refine filter_congr fun p _ => ?_
    simp only [false_imp_iff, and_true]
    exact ⟨fun hc => ⟨fun a _ b _ => by omega, fun x hx => p.parts_pos hx, hc⟩, fun h => h.2.2⟩
  · omega

/-- Partitions of `3 M` into `k` distinct multiples of `3`: `p_{≤ k}(M - C(k+1, 2))`. -/
private lemma card_residue_zero_eq (k M : ℕ) :
    #{p : (3 * M).Partition | (∀ x ∈ p.parts, x % 3 = 3 % 3) ∧
        p.parts.card = k ∧ (True → p.parts.Nodup)} =
      if (k + 1).choose 2 ≤ M then partitionCountAtMostParts k (M - (k + 1).choose 2) else 0 := by
  rw [card_residue_eq 3 (by norm_num) le_rfl True k (M := M) (by ring)]
  have hc : (k + 1).choose 2 = 1 * k.choose 2 + 1 * k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  rw [hc, ← card_partsDiffer_exactLength 1 1 k M le_rfl]
  congr 1
  refine filter_congr fun p _ => ?_
  rw [partsDifferAtLeast_one_iff]
  simp only [true_imp_iff]
  exact ⟨fun hc => ⟨hc.2, fun x hx => p.parts_pos hx, hc.1⟩, fun h => ⟨h.2.2, h.1⟩⟩

/-- Splitting the parts of a partition by a predicate `D`: the count of partitions whose
`D`-parts satisfy `Φ` and other parts satisfy `Ψ` is a convolution. -/
private lemma card_split (D : ℕ → Prop) [DecidablePred D] (Φ Ψ : Multiset ℕ → Prop)
    [DecidablePred Φ] [DecidablePred Ψ] (N : ℕ) :
    #{μ : N.Partition | Φ (μ.parts.filter D) ∧ Ψ (μ.parts.filter fun x => ¬ D x)} =
      ∑ a ∈ antidiagonal N, #{α : a.1.Partition | (∀ x ∈ α.parts, D x) ∧ Φ α.parts} *
        #{β : a.2.Partition | (∀ x ∈ β.parts, ¬ D x) ∧ Ψ β.parts} := by
  rw [card_eq_sum_card_fiberwise (f := fun μ : N.Partition =>
    ((μ.parts.filter D).sum, (μ.parts.filter fun x => ¬ D x).sum)) (t := antidiagonal N)
    (fun μ _ => by simp [Multiset.sum_filter_add_sum_filter_not, μ.parts_sum])]
  refine sum_congr rfl fun a ha => ?_
  rw [← card_product, filter_filter]
  refine card_bij' (fun μ hμ => (⟨μ.parts.filter D,
      fun hx => μ.parts_pos (Multiset.mem_of_mem_filter hx), by
      simp only [mem_filter, mem_univ, true_and] at hμ; rw [← hμ.2]⟩,
      ⟨μ.parts.filter fun x => ¬ D x, fun hx => μ.parts_pos (Multiset.mem_of_mem_filter hx), by
      simp only [mem_filter, mem_univ, true_and] at hμ; rw [← hμ.2]⟩))
    (fun αβ _ => ⟨αβ.1.parts + αβ.2.parts, fun hx => by
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact αβ.1.parts_pos hx
      · exact αβ.2.parts_pos hx, by
      rw [Multiset.sum_add, αβ.1.parts_sum, αβ.2.parts_sum]; exact mem_antidiagonal.mp ha⟩)
    ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [mem_filter, mem_univ, true_and, mem_product] at hμ ⊢
    exact ⟨⟨fun x hx => (Multiset.mem_filter.mp hx).2, hμ.1.1⟩,
      ⟨fun x hx => (Multiset.mem_filter.mp hx).2, hμ.1.2⟩⟩
  · rintro ⟨α, β⟩ hαβ
    simp only [mem_filter, mem_univ, true_and, mem_product] at hαβ ⊢
    have h1 : (α.parts + β.parts).filter D = α.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hαβ.1.1,
        Multiset.filter_eq_nil.mpr hαβ.2.1, add_zero]
    have h2 : (α.parts + β.parts).filter (fun x => ¬ D x) = β.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun x hx => not_not.mpr (hαβ.1.1 x hx),
        Multiset.filter_eq_self.mpr hαβ.2.1, zero_add]
    refine ⟨⟨by rw [h1]; exact hαβ.1.2, by rw [h2]; exact hαβ.2.2⟩, ?_⟩
    rw [h1, h2, α.parts_sum, β.parts_sum]
  · intro μ _
    exact Nat.Partition.ext (Multiset.filter_add_not D μ.parts)
  · rintro ⟨α, β⟩ hαβ
    simp only [mem_filter, mem_univ, true_and, mem_product] at hαβ
    refine Prod.ext (Nat.Partition.ext ?_) (Nat.Partition.ext ?_)
    · change (α.parts + β.parts).filter D = α.parts
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hαβ.1.1,
        Multiset.filter_eq_nil.mpr hαβ.2.1, add_zero]
    · change (α.parts + β.parts).filter (fun x => ¬ D x) = β.parts
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun x hx => not_not.mpr (hαβ.1.1 x hx),
        Multiset.filter_eq_self.mpr hαβ.2.1, zero_add]

/-- A count supported on `3 N + e` with values `p_{≤ i}(N)` has generating function
`q^e/(q³;q³)_i`. -/
private lemma hasSum_reindex {q : ℂ} (hq : ‖q‖ < 1) (e i : ℕ) (c : ℕ → ℕ)
    (h1 : ∀ N, c (3 * N + e) = partitionCountAtMostParts i N)
    (h0 : ∀ n, c n ≠ 0 → ∃ N, n = 3 * N + e) :
    HasSum (fun n => (c n : ℂ) * q ^ n) (q ^ e * ∏ j ∈ Icc 1 i, (1 - (q ^ 3) ^ j)⁻¹) := by
  have hQ : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have H := (hasSum_partitionCountAtMostParts hQ i).mul_left (q ^ e)
  have hg : Function.Injective fun N : ℕ => 3 * N + e := fun a b h => by simp at h; omega
  rw [← hg.hasSum_iff]
  · convert H using 1
    ext N
    simp only [Function.comp, h1, ← pow_mul, pow_add]
    ring
  · intro n hn
    by_contra hc
    obtain ⟨N, rfl⟩ := h0 n (by intro h; apply hc; simp [h])
    exact hn ⟨N, rfl⟩

/-- Absolute convergence of a natural-number power series that converges on the unit disk. -/
private lemma summable_norm_of_hasSum (c : ℕ → ℕ)
    (h : ∀ q : ℂ, ‖q‖ < 1 → ∃ A, HasSum (fun n => (c n : ℂ) * q ^ n) A) {q : ℂ}
    (hq : ‖q‖ < 1) : Summable fun n => ‖(c n : ℂ) * q ^ n‖ := by
  obtain ⟨A, hA⟩ := h (‖q‖ : ℂ) (by simpa using hq)
  have hs : Summable fun n => (((c n : ℝ) * ‖q‖ ^ n : ℝ) : ℂ) := by
    convert hA.summable using 2 with n; push_cast; rfl
  convert Complex.summable_ofReal.mp hs using 2 with n
  simp [norm_pow]

/-- Cauchy product of two natural-number power series converging on the unit disk. -/
private lemma hasSum_conv (c₁ c₂ : ℕ → ℕ) (A B : ℂ → ℂ)
    (h₁ : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (c₁ n : ℂ) * q ^ n) (A q))
    (h₂ : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (c₂ n : ℂ) * q ^ n) (B q)) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n => ((∑ a ∈ antidiagonal n, c₁ a.1 * c₂ a.2 : ℕ) : ℂ) * q ^ n)
      (A q * B q) := by
  have hn₁ := summable_norm_of_hasSum c₁ (fun q hq => ⟨_, h₁ q hq⟩) hq
  have hn₂ := summable_norm_of_hasSum c₂ (fun q hq => ⟨_, h₂ q hq⟩) hq
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hn₁ hn₂
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn₁ hn₂
  rw [(h₁ q hq).tsum_eq, (h₂ q hq).tsum_eq] at he
  rw [he]
  convert hs.of_norm.hasSum using 2 with n
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [← mem_antidiagonal.mp ha, pow_add]
  ring

/-- Generating function of partitions into `i` parts `≡ r (mod 3)`, `r = 1, 2`. -/
private lemma hasSum_residue {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (i : ℕ) :
    HasSum (fun n => (#{p : n.Partition | (∀ x ∈ p.parts, x % 3 = r % 3) ∧ p.parts.card = i ∧
        (False → p.parts.Nodup)} : ℂ) * q ^ n)
      (q ^ (r * i) * ∏ j ∈ Icc 1 i, (1 - (q ^ 3) ^ j)⁻¹) := by
  refine hasSum_reindex hq (r * i) i _ (card_residue_eq_atMost r hr1 hr2 i) fun n hn => ?_
  obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hn
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨N, hN⟩ := exists_eq_of_residue r hr1 (by omega) p hp.1
  exact ⟨N, by rw [hN, hp.2.1]⟩

/-- Generating function of partitions into `k` distinct multiples of `3`. -/
private lemma hasSum_residue_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n => (#{p : n.Partition | (∀ x ∈ p.parts, x % 3 = 3 % 3) ∧ p.parts.card = k ∧
        (True → p.parts.Nodup)} : ℂ) * q ^ n)
      (q ^ (3 * (k + 1).choose 2) * ∏ j ∈ Icc 1 k, (1 - (q ^ 3) ^ j)⁻¹) := by
  refine hasSum_reindex hq (3 * (k + 1).choose 2) k _ (fun N => ?_) fun n hn => ?_
  · rw [show 3 * N + 3 * (k + 1).choose 2 = 3 * (N + (k + 1).choose 2) by ring,
      card_residue_zero_eq]
    split_ifs with h
    · rw [Nat.add_sub_cancel]
    · omega
  · obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hn
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨M, hM⟩ := exists_eq_of_residue 3 (by norm_num) le_rfl p hp.1
    rw [show 3 * M + 3 * Multiset.card p.parts = 3 * (M + k) by rw [hp.2.1]; ring] at hM
    rw [hM, card_residue_zero_eq] at hn
    split_ifs at hn with h
    · exact ⟨M + k - (k + 1).choose 2, by omega⟩
    · exact absurd rfl hn

/-- Partitions of `n` into `i` parts `≡ r (mod 3)`, distinct if `d`. -/
private def countRes (r : ℕ) (d : Prop) [Decidable d] (i n : ℕ) : ℕ :=
  #{p : n.Partition | (∀ x ∈ p.parts, x % 3 = r % 3) ∧ p.parts.card = i ∧ (d → p.parts.Nodup)}

/-- Partitions of `n` into `l` parts prime to `3`. -/
private def countPrime (l n : ℕ) : ℕ :=
  #{p : n.Partition | (∀ x ∈ p.parts, ¬ x % 3 = 0) ∧ p.parts.card = l}

/-- `card s = card (filter D s) + card (filter ¬D s)`. -/
private lemma card_eq_card_filter_add (D : ℕ → Prop) [DecidablePred D] (s : Multiset ℕ) :
    Multiset.card s = Multiset.card (s.filter D) + Multiset.card (s.filter fun x => ¬ D x) := by
  rw [← Multiset.card_add, Multiset.filter_add_not]

/-- Splitting parts prime to `3` into the classes `1` and `2 (mod 3)`. -/
private lemma countPrime_eq (l n : ℕ) :
    countPrime l n = ∑ i ∈ range (l + 1), ∑ a ∈ antidiagonal n,
      countRes 1 False i a.1 * countRes 2 False (l - i) a.2 := by
  unfold countPrime
  have H : ∀ β ∈ ({β : n.Partition | (∀ x ∈ β.parts, ¬ x % 3 = 0) ∧ β.parts.card = l} :
      Finset n.Partition), Multiset.card (β.parts.filter fun x => x % 3 = 1) ∈ range (l + 1) := by
    intro β hβ
    simp only [mem_filter, mem_univ, true_and] at hβ
    rw [mem_range, Nat.lt_succ_iff, ← hβ.2]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  rw [card_eq_sum_card_fiberwise H]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_filter]
  have hc := card_split (fun x => x % 3 = 1) (fun α => Multiset.card α = i)
    (fun γ => Multiset.card γ = l - i ∧ ∀ x ∈ γ, ¬ x % 3 = 0) n
  convert hc using 1
  · congr 1
    refine filter_congr fun β _ => ?_
    have hcard := card_eq_card_filter_add (fun x => x % 3 = 1) β.parts
    have hil := mem_range.mp hi
    constructor
    · rintro ⟨⟨h0, hl⟩, h1⟩
      exact ⟨h1, by omega, fun x hx => h0 x (Multiset.mem_of_mem_filter hx)⟩
    · rintro ⟨h1, h2, h0⟩
      refine ⟨⟨fun x hx => ?_, by omega⟩, h1⟩
      by_cases hx1 : x % 3 = 1
      · omega
      · exact h0 x (Multiset.mem_filter.mpr ⟨hx, hx1⟩)
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    · unfold countRes
      congr 1
      refine filter_congr fun α _ => ?_
      simp
    · unfold countRes
      congr 1
      refine filter_congr fun γ _ => ?_
      simp only [IsEmpty.forall_iff, and_true]
      constructor
      · rintro ⟨h2, hc⟩
        exact ⟨fun x hx => by have := h2 x hx; omega, hc, fun x hx => by have := h2 x hx; omega⟩
      · rintro ⟨h1, hc, h0⟩
        exact ⟨fun x hx => by have := h1 x hx; have := h0 x hx; omega, hc⟩

/-- Partitions of `N` into `m` parts with no repeated multiple of `3`. -/
private def countShifted (m N : ℕ) : ℕ :=
  #{q : N.Partition | q.parts.card = m ∧ (q.parts.filter (3 ∣ ·)).Nodup}

/-- Splitting off the multiples of `3`. -/
private lemma countShifted_eq (m N : ℕ) :
    countShifted m N = ∑ k ∈ range (m + 1), ∑ a ∈ antidiagonal N,
      countRes 3 True k a.1 * countPrime (m - k) a.2 := by
  unfold countShifted
  have H : ∀ β ∈ ({q : N.Partition | q.parts.card = m ∧ (q.parts.filter (3 ∣ ·)).Nodup} :
      Finset N.Partition), Multiset.card (β.parts.filter fun x => x % 3 = 0) ∈ range (m + 1) := by
    intro β hβ
    simp only [mem_filter, mem_univ, true_and] at hβ
    rw [mem_range, Nat.lt_succ_iff, ← hβ.1]; exact Multiset.card_le_card (Multiset.filter_le _ _)
  rw [card_eq_sum_card_fiberwise H]
  refine sum_congr rfl fun k hk => ?_
  have hkm := mem_range.mp hk
  rw [filter_filter]
  have hc := card_split (fun x => x % 3 = 0) (fun α => Multiset.card α = k ∧ α.Nodup)
    (fun β => Multiset.card β = m - k) N
  convert hc using 1
  · congr 1
    refine filter_congr fun β _ => ?_
    have hcard := card_eq_card_filter_add (fun x => x % 3 = 0) β.parts
    have hf : β.parts.filter (3 ∣ ·) = β.parts.filter fun x => x % 3 = 0 :=
      Multiset.filter_congr fun x _ => Nat.dvd_iff_mod_eq_zero
    rw [hf]
    constructor
    · rintro ⟨⟨hm, hn⟩, h0⟩
      exact ⟨⟨h0, hn⟩, by omega⟩
    · rintro ⟨⟨h0, hn⟩, h2⟩
      exact ⟨⟨by omega, hn⟩, h0⟩
  · refine sum_congr rfl fun a _ => ?_
    congr 1

/-- The generating function `q^{r i}/(q³;q³)_i` of `countRes r d i`. -/
private def genRes (e i : ℕ) (q : ℂ) : ℂ := q ^ e * ∏ j ∈ Icc 1 i, (1 - (q ^ 3) ^ j)⁻¹

/-- The generating function of `countPrime l`. -/
private def genPrime (l : ℕ) (q : ℂ) : ℂ :=
  ∑ i ∈ range (l + 1), genRes (1 * i) i q * genRes (2 * (l - i)) (l - i) q

/-- The generating function of `countShifted m`. -/
private def genShifted (m : ℕ) (q : ℂ) : ℂ :=
  ∑ k ∈ range (m + 1), genRes (3 * (k + 1).choose 2) k q * genPrime (m - k) q

/-- Generating function of `countPrime l`. -/
private lemma hasSum_countPrime (l : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (countPrime l n : ℂ) * q ^ n) (genPrime l q) := by
  simp_rw [countPrime_eq, Nat.cast_sum, sum_mul]
  refine hasSum_sum fun i _ => ?_
  have := hasSum_conv (countRes 1 False i) (countRes 2 False (l - i)) (genRes (1 * i) i)
    (genRes (2 * (l - i)) (l - i)) (fun q hq => hasSum_residue hq 1 le_rfl (by norm_num) i)
    (fun q hq => hasSum_residue hq 2 (by norm_num) le_rfl (l - i)) hq
  simpa only [Nat.cast_sum, sum_mul] using this

/-- Generating function of `countShifted m`. -/
private lemma hasSum_countShifted (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (countShifted m n : ℂ) * q ^ n) (genShifted m q) := by
  simp_rw [countShifted_eq, Nat.cast_sum, sum_mul]
  refine hasSum_sum fun k _ => ?_
  have := hasSum_conv (countRes 3 True k) (countPrime (m - k))
    (genRes (3 * (k + 1).choose 2) k) (genPrime (m - k))
    (fun q hq => hasSum_residue_zero hq k) (fun q hq => hasSum_countPrime (m - k) hq) hq
  simpa only [Nat.cast_sum, sum_mul] using this

end SchurStaircase

/-- The triple summand as `q^{3 C(m, 2)}` times the three class generating functions. -/
private lemma tripleTerm_eq_genRes (q : ℂ) (i j k : ℕ) :
    SchurSeries.tripleTerm q i j k = q ^ (3 * (i + j + k).choose 2) *
      (SchurStaircase.genRes (3 * (k + 1).choose 2) k q *
        (SchurStaircase.genRes (1 * i) i q * SchurStaircase.genRes (2 * j) j q)) := by
  simp only [SchurSeries.tripleTerm, SchurStaircase.genRes, qPochhammer_self_eq_prod,
    ← prod_inv_distrib, pow_add, div_eq_mul_inv, mul_inv]
  ring

/-- Grouping the triple series by the number of parts `m = i + j + k`. -/
private lemma hasSum_genShifted {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m => q ^ (3 * m.choose 2) * SchurStaircase.genShifted m q)
      (qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3)) := by
  set F : ℕ × (ℕ × ℕ) → ℂ := fun y => if y.2.1 ≤ y.1 ∧ y.2.2 ≤ y.1 - y.2.1 then
    SchurSeries.tripleTerm q y.2.2 (y.1 - y.2.1 - y.2.2) y.2.1 else 0
  set e : (ℕ × ℕ) × ℕ → ℕ × (ℕ × ℕ) := fun x => (x.1.1 + x.1.2 + x.2, (x.2, x.1.1))
  have he : Function.Injective e := by
    rintro ⟨⟨a, b⟩, k⟩ ⟨⟨a', b'⟩, k'⟩ h
    simp only [e, Prod.mk.injEq] at h ⊢
    omega
  have hFe : F ∘ e = fun x : (ℕ × ℕ) × ℕ => SchurSeries.tripleTerm q x.1.1 x.1.2 x.2 := by
    ext ⟨⟨a, b⟩, k⟩
    simp only [F, e, Function.comp_apply]
    split_ifs with hc
    · rw [show a + b + k - k - a = b by omega]
    · exact absurd ⟨by omega, by omega⟩ hc
  have hzero : ∀ y ∉ Set.range e, F y = 0 := by
    rintro ⟨m, k, i⟩ hy
    refine ite_eq_right fun h => absurd ⟨((i, m - k - i), k), ?_⟩ hy
    dsimp only at h
    simp only [e, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩
  have hF := (he.hasSum_iff hzero).mp (hFe ▸ SchurSeries.hasSum_tripleTerm hq)
  refine hF.prod_fiberwise fun m => ?_
  have hs : ∀ y ∉ range (m + 1) ×ˢ range (m + 1), F (m, y) = 0 := by
    rintro ⟨k, i⟩ hy
    simp only [mem_product, mem_range, not_and_or, not_lt] at hy
    exact ite_eq_right fun h => by dsimp only at h; omega
  have key : ∀ k ∈ range (m + 1), ∑ i ∈ range (m + 1), F (m, (k, i)) =
      ∑ i ∈ range (m - k + 1), q ^ (3 * m.choose 2) *
        (SchurStaircase.genRes (3 * (k + 1).choose 2) k q *
          (SchurStaircase.genRes (1 * i) i q *
            SchurStaircase.genRes (2 * (m - k - i)) (m - k - i) q)) := by
    intro k hk
    have hkm := mem_range.mp hk
    rw [← sum_subset (range_mono (show m - k + 1 ≤ m + 1 by omega)) fun i _ hi => by
      simp only [mem_range, not_lt] at hi
      exact ite_eq_right fun h => by dsimp only at h; omega]
    refine sum_congr rfl fun i hi => ?_
    have him := mem_range.mp hi
    simp only [F]
    split_ifs with hc
    · rw [tripleTerm_eq_genRes, show i + (m - k - i) + k = m by omega]
    · exact absurd ⟨by omega, by omega⟩ hc
  rw [show q ^ (3 * m.choose 2) * SchurStaircase.genShifted m q =
      ∑ y ∈ range (m + 1) ×ˢ range (m + 1), F (m, y) by
    rw [sum_product, sum_congr rfl key, SchurStaircase.genShifted, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [SchurStaircase.genPrime, mul_sum, mul_sum]]
  exact hasSum_sum_of_ne_finset_zero hs

/-- `c(n, m)`: the Schur partitions of `n` with `m` parts. -/
private def schurCount (n m : ℕ) : ℕ :=
  if 3 * m.choose 2 ≤ n then SchurStaircase.countShifted m (n - 3 * m.choose 2) else 0

/-- `c(n, m) = 0` for `m > n`. -/
private lemma schurCount_eq_zero {n m : ℕ} (hm : m ∉ range (n + 1)) : schurCount n m = 0 := by
  simp only [mem_range, not_lt] at hm
  unfold schurCount
  split_ifs with h
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc : m' ≤ (m' + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    obtain rfl : n = 0 := by omega
    obtain rfl : m' = 0 := by omega
    unfold SchurStaircase.countShifted
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.card_parts_le
    omega
  · rfl

/-- `∑_m c(n, m) = p(𝒟'3, n)`. -/
private lemma sum_schurCount (n : ℕ) :
    ∑ m ∈ range (n + 1), schurCount n m = partitionCountSchur n := by
  rw [SchurStaircase.partitionCountSchur_eq_sum, sum_filter]
  rfl

/-- The generating function of Schur partitions: `∑ p(𝒟'3, n) qⁿ = (-q;q³)_∞ (-q²;q³)_∞`. -/
theorem hasSum_partitionCountSchur {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (partitionCountSchur n : ℂ) * q ^ n)
      (qPochhammerInf (-q) (q ^ 3) * qPochhammerInf (-(q ^ 2)) (q ^ 3)) := by
  set G : ℕ × ℕ → ℂ := fun x => (schurCount x.1 x.2 : ℂ) * q ^ x.1
  have hrow : ∀ n, HasSum (fun m => G (n, m)) ((partitionCountSchur n : ℂ) * q ^ n) := by
    intro n
    rw [← sum_schurCount, Nat.cast_sum, sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by
      simp only [G, schurCount_eq_zero hm, Nat.cast_zero, zero_mul]
  have hnorm : Summable fun x => ‖G x‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun n =>
      summable_of_ne_finset_zero (s := range (n + 1)) fun m hm => by
        simp [G, schurCount_eq_zero hm], ?_⟩
    have hrw : ∀ n, ∑' m, ‖G (n, m)‖ = (partitionCountSchur n : ℝ) * ‖q‖ ^ n := by
      intro n
      rw [tsum_eq_sum (s := range (n + 1)) fun m hm => by simp [G, schurCount_eq_zero hm],
        ← sum_schurCount, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      simp [G, norm_pow]
    simp_rw [hrw]
    have hd := (hasSum_partitionCountDiff (q := (‖q‖ : ℂ)) (by simpa using hq) 3).1.summable
    have hd' : Summable fun n => (partitionCountDiff 3 n : ℝ) * ‖q‖ ^ n := by
      rw [← Complex.summable_ofReal]; convert hd using 2 with n; push_cast; rfl
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hd'
    have hle : partitionCountSchur n ≤ partitionCountDiff 3 n :=
      Finset.card_le_card fun p => by simp only [mem_filter]; exact fun h => ⟨h.1, h.2.1⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hG := hnorm.of_norm.hasSum
  have hcol : ∀ m, HasSum (fun n => G (n, m)) (q ^ (3 * m.choose 2) *
      SchurStaircase.genShifted m q) := by
    intro m
    have H := (SchurStaircase.hasSum_countShifted m hq).mul_left (q ^ (3 * m.choose 2))
    have hg : Function.Injective fun N : ℕ => N + 3 * m.choose 2 := fun a b h => by
      simp only at h; omega
    rw [← hg.hasSum_iff]
    · convert H using 1
      ext N
      simp only [G, schurCount, Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · intro n hn
      simp only [G]
      rw [show schurCount n m = 0 from ite_eq_right_iff.mpr fun h =>
        absurd ⟨n - 3 * m.choose 2, by simp only; omega⟩ hn, Nat.cast_zero, zero_mul]
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hG).prod_fiberwise hcol
  rw [← h2.unique (hasSum_genShifted hq)]
  exact hG.prod_fiberwise hrow


end DLMF.Combinatorics

end
