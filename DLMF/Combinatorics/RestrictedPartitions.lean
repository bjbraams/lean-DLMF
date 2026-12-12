/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.Partitions
public import DLMF.NumberTheory.Basic.Partitions
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import DLMF.QSeries.Basic.Calculus
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Basic
import DLMF.Combinatorics.BoxedPartitions

/-!
# Integer partitions: restricted number and part size (DLMF §26.9)

Partitions of `n` into at most `k` parts, possibly with every part at most `m`, on Mathlib's
`Nat.Partition`: the two-variable generating function, recurrences and the asymptotic form. The
unrestricted `p(n)` is the project's `DLMF.NumberTheory.partitionFunction`, and the Gaussian
polynomial `[m n]_q` of (26.9.4) is the project's `DLMF.QSeries.qBinom` (defined by the
`q`-Pascal rule).

The counts `partitionCountAtMostParts` (`p_k(n)`) and `partitionCountBoxed` (`p_k(≤ m, n)`), with
the values 26.9.2 and 26.9.3 (first line), are in `DLMF.Combinatorics.Basic.Partitions`; the
special values, conjugation, the lattice-path interpretation and the generating functions
26.9.4–26.9.6 are in `DLMF.Combinatorics.BoxedPartitions`.

## Main definitions

* `atMostPartsSeries`: the generating function of `p_k(n)` as a formal power series.
* `multiplesSeries`, `boundedDivisorSumSeries`: the auxiliary series `∑ₙ [j ∣ n] Xⁿ` and
  `∑_t (∑_{d ∣ t, d ≤ k} d) X^t` behind 26.9.9.

## Main results

* `hasSum_partitionCountBoxed_two`, `hasSum_qBinom_mul_pow_x`: DLMF 26.9.7, corrected.
* `partitionCountAtMostParts_succ`, `partitionCountAtMostParts_recurrence`: the recurrences
  (DLMF 26.9.8, 26.9.9).
* `partitionCountAtMostParts_isEquivalent`: `p_k(n) ∼ n^{k-1}/(k! (k-1)!)` (DLMF 26.9.10).
* `partitionCountBoxed_comm`: conjugation transposes the bounding rectangle,
  `p_k(≤ m, n) = p_m(≤ k, n)`.

## Implementation notes

* DLMF evaluates `p_k` at negative arguments as `0` (26.9.8); the Lean statements make the case
  split explicit because natural-number subtraction truncates.
* (26.9.7) as printed sums over `m, n` while the summand and both right-hand sides involve a
  fixed `m` and a free `k`; the sum is over `k, n` (verified numerically). The printed
  convergence condition `|xq| < 1` is insufficient: the `n = 0` terms give `∑_k x^k`, so the
  series needs `|x| < 1` (with `|q| < 1`). The corrected statement is used.
* All generating functions are stated with `HasSum`/`HasProd` over `ℂ` for `|q| < 1`; finite
  (polynomial) identities are stated for every `q`, which is stronger than DLMF.

## References

* NIST DLMF §26.9.
-/

public section

noncomputable section

open Finset Filter Asymptotics
open DLMF.QSeries DLMF.NumberTheory

namespace DLMF.Combinatorics

/-- Boxed partitions vanish beyond `n = k m`. -/
private lemma partitionCountBoxed_eq_zero_of_lt {k m n : ℕ} (h : k * m < n) :
    partitionCountBoxed k m n = 0 := by
  unfold partitionCountBoxed
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hk, hm⟩
  have h1 := Multiset.sum_le_card_nsmul p.parts m hm
  rw [p.parts_sum, smul_eq_mul] at h1
  have h2 : Multiset.card p.parts * m ≤ k * m := Nat.mul_le_mul_right m hk
  omega

/-- The total number of boxed partitions is `C(m+k, k)`. -/
private lemma sum_partitionCountBoxed (k m : ℕ) :
    ∑ n ∈ range (k * m + 1), partitionCountBoxed k m n = (m + k).choose k := by
  have h := hasSum_partitionCountBoxed 1 k m
  rw [qBinom_one] at h
  have h2 : HasSum (fun n => (partitionCountBoxed k m n : ℂ) * 1 ^ n)
      (∑ n ∈ range (k * m + 1), (partitionCountBoxed k m n : ℂ) * 1 ^ n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      simp only [mem_range, not_lt] at hn
      rw [partitionCountBoxed_eq_zero_of_lt (by omega)]; simp)
  have := h.unique h2
  simp only [one_pow, mul_one] at this
  exact_mod_cast this.symm

/-- (26.9.7), corrected: `∑_{k,n} p_k(≤ m, n) x^k qⁿ = ∏_{j=0}^m (1 - x q^j)⁻¹` for `|q| < 1`,
`|x| < 1`. DLMF prints the summation indices as `m, n` and the condition as `|xq| < 1`; the
sum is over `k, n` and needs `|x| < 1` (see the module docstring). -/
@[dlmf 26.9.E7 "corrected: summation over k,n (printed m,n); condition |x|<1 (printed |xq|<1)"]
theorem hasSum_partitionCountBoxed_two {q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (m : ℕ) :
    HasSum (fun kn : ℕ × ℕ => (partitionCountBoxed kn.1 m kn.2 : ℂ) * x ^ kn.1 * q ^ kn.2)
      (∏ j ∈ range (m + 1), (1 - x * q ^ j)⁻¹) := by
  set f : ℕ × ℕ → ℂ := fun kn => (partitionCountBoxed kn.1 m kn.2 : ℂ) * x ^ kn.1 * q ^ kn.2
  set g : ℕ × ℕ → ℝ := fun kn => (partitionCountBoxed kn.1 m kn.2 : ℝ) * ‖x‖ ^ kn.1
  have hg0 : 0 ≤ g := fun kn => by positivity
  have hfib : ∀ k, HasSum (fun n => g (k, n)) (((m + k).choose k : ℝ) * ‖x‖ ^ k) := by
    intro k
    have h2 : HasSum (fun n => g (k, n)) (∑ n ∈ range (k * m + 1), g (k, n)) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by
        simp only [mem_range, not_lt] at hn
        simp only [g, partitionCountBoxed_eq_zero_of_lt (show k * m < n by omega)]; simp)
    convert h2 using 1
    simp only [g, ← sum_mul]
    congr 1
    exact_mod_cast (sum_partitionCountBoxed k m).symm
  have hgs : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun k => (hfib k).summable, ?_⟩
    simp_rw [fun k => (hfib k).tsum_eq]
    have hr : ‖(‖x‖ : ℝ)‖ < 1 := by rwa [norm_norm]
    have := (hasSum_choose_mul_geometric_of_norm_lt_one m hr).summable
    convert this using 2 with k
    rw [add_comm m k, Nat.choose_symm_add]
  have hfs : Summable f := by
    refine Summable.of_norm_bounded hgs fun kn => ?_
    simp only [f, g, norm_mul, norm_pow, Complex.norm_natCast]
    have : ‖q‖ ^ kn.2 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h0 : 0 ≤ (partitionCountBoxed kn.1 m kn.2 : ℝ) * ‖x‖ ^ kn.1 := by positivity
    nlinarith
  have hrow : ∀ k, HasSum (fun n => f (k, n)) (qBinom q (m + k) k * x ^ k) := by
    intro k
    convert (hasSum_partitionCountBoxed q k m).mul_right (x ^ k) using 1
    funext n; simp only [f]; ring
  have h1 := hfs.hasSum.prod_fiberwise hrow
  have h2 := (summable_and_hasSum_qBinom_add_mul_pow q hq m x hx).2
  rw [h2.unique h1]
  exact hfs.hasSum

/-- (26.9.7), middle member: `1 + ∑_{k ≥ 1} [m+k, k]_q x^k = ∏_{j=0}^m (1 - x q^j)⁻¹` for
`|q| < 1`, `|x| < 1` (the `k = 0` term is `1`). -/
@[dlmf 26.9.E7 "corrected condition |x|<1"]
theorem hasSum_qBinom_mul_pow_x {q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (m : ℕ) :
    HasSum (fun k => qBinom q (m + k) k * x ^ k) (∏ j ∈ range (m + 1), (1 - x * q ^ j)⁻¹) := by
  exact (summable_and_hasSum_qBinom_add_mul_pow q hq m x hx).2

/-- (26.9.8): `p_k(n) = p_k(n - k) + p_{k-1}(n)` for `k ≥ 1`, with DLMF's convention
`p_k(n - k) = 0` for `n < k` made explicit. -/
@[dlmf 26.9.E8]
theorem partitionCountAtMostParts_succ (k n : ℕ) :
    partitionCountAtMostParts (k + 1) n =
      (if k + 1 ≤ n then partitionCountAtMostParts (k + 1) (n - (k + 1)) else 0) +
        partitionCountAtMostParts k n := by
  exact partitionCountAtMostParts_succ_eq k n

section LogDerivative
open PowerSeries

/-- The generating function of `p_k(n)` as a formal power series. -/
@[expose]
noncomputable def atMostPartsSeries (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (partitionCountAtMostParts k n : ℚ)

/-- `∑ₙ [j ∣ n] Xⁿ = 1/(1 - X^j)`. -/
@[expose]
noncomputable def multiplesSeries (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => if j ∣ n then 1 else 0

/-- `∑_t (∑_{d ∣ t, d ≤ k} d) X^t`. -/
@[expose]
noncomputable def boundedDivisorSumSeries (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun t => ((∑ j ∈ t.divisors with j ≤ k, j : ℕ) : ℚ)

/-- `P₀ = 1`. -/
private lemma atMostPartsSeries_zero : atMostPartsSeries 0 = 1 := by
  ext n
  rw [atMostPartsSeries, coeff_mk, partitionCountAtMostParts_zero_left, coeff_one]
  split_ifs <;> simp

/-- (26.9.8) as a power series identity. -/
private lemma atMostPartsSeries_succ_eq_X_pow_mul_add (k : ℕ) : atMostPartsSeries (k + 1) =
    X ^ (k + 1) * atMostPartsSeries (k + 1) + atMostPartsSeries k := by
  ext n
  rw [map_add, coeff_X_pow_mul']
  simp only [atMostPartsSeries, coeff_mk]
  rw [partitionCountAtMostParts_succ_eq]
  split_ifs <;> simp

/-- `(1 - X^j) G_j = 1`. -/
private lemma one_sub_X_pow_mul_multiplesSeries {j : ℕ} (hj : 1 ≤ j) : (1 - X ^ j) *
    multiplesSeries j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', multiplesSeries, coeff_mk, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · rw [ite_eq_right (by omega : n ≠ 0)]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn]
      have : j ∣ n ↔ j ∣ n - j := (Nat.dvd_sub_iff_left hjn (dvd_refl j)).symm
      by_cases h : j ∣ n
      · rw [ite_eq_left h, ite_eq_left (this.1 h)]; ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]; ring
    · rw [ite_eq_right hjn, ite_eq_right (fun h => hjn (Nat.le_of_dvd hn h))]; ring

/-- `P_{k+1} = P_k G_{k+1}`. -/
private lemma atMostPartsSeries_succ (k : ℕ) : atMostPartsSeries (k + 1) = atMostPartsSeries k *
    multiplesSeries (k + 1) := by
  have h1 : atMostPartsSeries (k + 1) * (1 - X ^ (k + 1)) = atMostPartsSeries k := by
    rw [mul_sub, mul_one]
    nth_rewrite 1 [atMostPartsSeries_succ_eq_X_pow_mul_add k]
    ring
  calc atMostPartsSeries (k + 1) = atMostPartsSeries (k + 1) *
         ((1 - X ^ (k + 1)) * multiplesSeries (k + 1)) := by
        rw [one_sub_X_pow_mul_multiplesSeries (by omega), mul_one]
    _ = atMostPartsSeries k * multiplesSeries (k + 1) := by rw [← mul_assoc, h1]

/-- `X G_j' = G_j · j X^j G_j`. -/
private lemma X_mul_derivative_multiplesSeries {j : ℕ} (hj : 1 ≤ j) :
    X * d⁄dX (multiplesSeries j) = multiplesSeries j *
        ((j : ℚ⟦X⟧) * X ^ j * multiplesSeries j) := by
  have h := congrArg (fun f : ℚ⟦X⟧ => d⁄dX f) (one_sub_X_pow_mul_multiplesSeries hj)
  rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, derivative_pow, derivative_X,
    zero_sub, mul_one, smul_eq_mul, smul_eq_mul] at h
  have hX : X * X ^ (j - 1) = (X : ℚ⟦X⟧) ^ j := by
    rw [← pow_succ']; congr 1; omega
  have hG := one_sub_X_pow_mul_multiplesSeries hj
  calc X * d⁄dX (multiplesSeries j)
      = X * d⁄dX (multiplesSeries j) * ((1 - X ^ j) * multiplesSeries j) := by rw [hG, mul_one]
    _ = X * multiplesSeries j * ((1 - X ^ j) * d⁄dX (multiplesSeries j)) := by ring
    _ = X * multiplesSeries j * (multiplesSeries j * ((j : ℚ⟦X⟧) * X ^ (j - 1))) := by
        congr 1; linear_combination h
    _ = _ := by rw [← hX]; ring

/-- `D₀ = 0`. -/
private lemma boundedDivisorSumSeries_zero : boundedDivisorSumSeries 0 = 0 := by
  ext t
  rw [boundedDivisorSumSeries, coeff_mk, map_zero]
  have : (t.divisors.filter fun j => j ≤ 0) = ∅ := by
    ext j; simp only [mem_filter, Nat.mem_divisors, notMem_empty, iff_false, not_and]
    intro hj h0
    obtain rfl : j = 0 := by omega
    exact hj.2 (Nat.eq_zero_of_zero_dvd hj.1)
  rw [this]; simp

/-- `D_{k+1} = D_k + (k+1) X^{k+1} G_{k+1}`. -/
private lemma boundedDivisorSumSeries_succ (k : ℕ) :
    boundedDivisorSumSeries (k + 1) = boundedDivisorSumSeries k + ((k + 1 : ℕ) : ℚ⟦X⟧) *
        X ^ (k + 1) * multiplesSeries (k + 1) := by
  ext t
  rw [map_add, show ((k + 1 : ℕ) : ℚ⟦X⟧) = C ((k + 1 : ℕ) : ℚ) by simp, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  simp only [boundedDivisorSumSeries, multiplesSeries, coeff_mk]
  have hsplit : ∑ j ∈ t.divisors with j ≤ k + 1, j =
      ∑ j ∈ t.divisors with j ≤ k, j + ∑ j ∈ t.divisors with j = k + 1, j := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  rw [hsplit, Nat.cast_add, add_right_inj]
  rw [Finset.sum_filter, Finset.sum_ite_eq']
  by_cases h : k + 1 ∈ t.divisors
  · rw [ite_eq_left h]
    rw [Nat.mem_divisors] at h
    have h1 : k + 1 ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1
    rw [ite_eq_left h1, ite_eq_left ((Nat.dvd_sub_iff_left h1 (dvd_refl _)).mpr h.1)]
    push_cast; ring
  · rw [ite_eq_right h]
    rw [Nat.mem_divisors, not_and_or, not_not] at h
    split_ifs with h1 h2 <;> simp
    exfalso
    rcases h with h | rfl
    · exact h ((Nat.dvd_sub_iff_left h1 (dvd_refl _)).mp h2)
    · omega

/-- The logarithmic derivative `X P_k' = P_k D_k`. -/
private lemma X_mul_derivative_atMostPartsSeries (k : ℕ) : X * d⁄dX (atMostPartsSeries k) =
    atMostPartsSeries k * boundedDivisorSumSeries k := by
  induction k with
  | zero => rw [atMostPartsSeries_zero, boundedDivisorSumSeries_zero, derivative_one]; ring
  | succ k ih =>
    rw [atMostPartsSeries_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        boundedDivisorSumSeries_succ]
    have hG := X_mul_derivative_multiplesSeries (j := k + 1) (by omega)
    calc X * (atMostPartsSeries k * d⁄dX (multiplesSeries (k + 1)) + multiplesSeries (k + 1) *
           d⁄dX (atMostPartsSeries k))
        = atMostPartsSeries k * (X * d⁄dX (multiplesSeries (k + 1))) + multiplesSeries (k + 1) *
            (X * d⁄dX (atMostPartsSeries k)) := by
          ring
      _ = _ := by rw [hG, ih]; push_cast; ring

/-- Coefficients of `X f'`. -/
private lemma coeff_X_mul_derivative (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- (26.9.9) via the logarithmic derivative of the generating function. -/
private lemma mul_partitionCountAtMostParts_eq_sum_divisors (k n : ℕ) :
    n * partitionCountAtMostParts k n =
      ∑ t ∈ Icc 1 n, partitionCountAtMostParts k (n - t) *
        ∑ j ∈ t.divisors with j ≤ k, j := by
  have h := congrArg (coeff n) (X_mul_derivative_atMostPartsSeries k)
  rw [coeff_X_mul_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (atMostPartsSeries k) * coeff b (boundedDivisorSumSeries k)),
        ← sum_range_reflect] at h
  have hp : ∀ m, coeff m (atMostPartsSeries k) = (partitionCountAtMostParts k m : ℚ) :=
      fun m => coeff_mk _ _
  have hd : ∀ m, coeff m (boundedDivisorSumSeries k) = ((∑ j ∈ m.divisors with j ≤ k, j : ℕ) : ℚ) :=
    fun m => coeff_mk _ _
  simp only [hp, hd, Nat.succ_eq_add_one] at h
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, Nat.divisors_zero, filter_empty,
    sum_empty,
    Nat.cast_zero, mul_zero, add_zero] at h
  have h4 : ∀ i ∈ range n, n - (n - (i + 1)) = i + 1 := fun i hi => by
    have := mem_range.mp hi; omega
  rw [sum_congr rfl fun i hi => by rw [h4 i hi]] at h
  have h2 : ∑ t ∈ Icc 1 n, partitionCountAtMostParts k (n - t) *
      ∑ j ∈ t.divisors with j ≤ k, j = ∑ i ∈ range n, partitionCountAtMostParts k (n - (i + 1)) *
        ∑ j ∈ (i + 1).divisors with j ≤ k, j := by
    rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => by rw [add_comm 1 i]
  rw [h2]
  exact_mod_cast h

end LogDerivative
/-- (26.9.9): `n p_k(n) = ∑_{t=1}^n p_k(n - t) ∑_{j ∣ t, j ≤ k} j` (stated multiplied by `n`,
equivalent to DLMF's form for `n ≥ 1`). -/
@[dlmf 26.9.E9]
theorem partitionCountAtMostParts_recurrence (k n : ℕ) :
    n * partitionCountAtMostParts k n =
      ∑ t ∈ Icc 1 n, partitionCountAtMostParts k (n - t) *
        ∑ j ∈ t.divisors with j ≤ k, j :=
  mul_partitionCountAtMostParts_eq_sum_divisors k n

/-! ### The asymptotic form (26.9.10) -/

/-- Upper and lower bounds for a difference of consecutive natural powers. -/
private lemma pow_succ_sub_pow_succ_bounds {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    (a - b) * (k + 1) * b ^ k ≤ a ^ (k + 1) - b ^ (k + 1) ∧
      a ^ (k + 1) - b ^ (k + 1) ≤ (a - b) * (k + 1) * a ^ k := by
  have ha : 0 ≤ a := hb.trans hab
  rw [← geom_sum₂_mul]
  have hlo : ∀ i ∈ range (k + 1), b ^ k ≤ a ^ i * b ^ (k + 1 - 1 - i) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc b ^ k = b ^ i * b ^ (k + 1 - 1 - i) := by rw [← pow_add]; congr 1; omega
      _ ≤ a ^ i * b ^ (k + 1 - 1 - i) := by gcongr
  have hhi : ∀ i ∈ range (k + 1), a ^ i * b ^ (k + 1 - 1 - i) ≤ a ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc a ^ i * b ^ (k + 1 - 1 - i) ≤ a ^ i * a ^ (k + 1 - 1 - i) := by gcongr
      _ = a ^ k := by rw [← pow_add]; congr 1; omega
  have h1 := sum_le_sum hlo
  have h2 := sum_le_sum hhi
  simp only [sum_const, card_range, nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  have hab' : 0 ≤ a - b := sub_nonneg.mpr hab
  simp only [Nat.add_sub_cancel]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hab'; linarith
  · have := mul_le_mul_of_nonneg_left h2 hab'; linarith

/-- Two-sided polynomial bounds `n^j/((j+1)! j!) ≤ p_{j+1}(n) ≤ (n + C)^j/((j+1)! j!)`. -/
private lemma partitionCountAtMostParts_bounds (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (n : ℝ) ^ j / ((j + 1).factorial * j.factorial) ≤ partitionCountAtMostParts (j + 1) n ∧
      (partitionCountAtMostParts (j + 1) n : ℝ) ≤
        ((n : ℝ) + C) ^ j / ((j + 1).factorial * j.factorial) := by
  induction j with
  | zero => exact ⟨0, le_rfl, fun n => by simp [partitionCountAtMostParts_one]⟩
  | succ j ih =>
    obtain ⟨C, hC, hb⟩ := ih
    set a : ℝ := 1 / ((j + 1).factorial * j.factorial) with ha
    set A : ℝ := 1 / ((j + 1 + 1).factorial * (j + 1).factorial) with hA
    set M : ℝ := (j + 2) * (j + 1) with hM
    have hAa : A * M = a := by
      rw [hA, ha, hM, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
      push_cast
      field_simp
      ring
    have hA0 : 0 < A := by positivity
    have hM0 : 0 < M := by positivity
    have hrec : ∀ n, (partitionCountAtMostParts (j + 2) n : ℝ) =
        (if j + 2 ≤ n then (partitionCountAtMostParts (j + 2) (n - (j + 2)) : ℝ) else 0) +
          partitionCountAtMostParts (j + 1) n := by
      intro n
      rw [partitionCountAtMostParts_succ (j + 1) n]
      split_ifs <;> simp
    have hbj : ∀ n : ℕ, a * (n : ℝ) ^ j ≤ partitionCountAtMostParts (j + 1) n ∧
        (partitionCountAtMostParts (j + 1) n : ℝ) ≤ a * ((n : ℝ) + C) ^ j := by
      intro n
      obtain ⟨h1, h2⟩ := hb n
      refine ⟨le_of_eq_of_le ?_ h1, h2.trans_eq ?_⟩ <;> rw [ha] <;> ring
    set C' : ℝ := C + M with hC'
    refine ⟨C', by positivity, fun n => ?_⟩
    have hdivA : ∀ y : ℝ, y / ((j + 1 + 1).factorial * (j + 1).factorial) = A * y := by
      intro y; rw [hA]; ring
    rw [hdivA, hdivA]
    constructor
    · induction n using Nat.strong_induction_on with
      | _ n ihn =>
        rw [hrec n]
        split_ifs with hn
        · have h1 := ihn (n - (j + 2)) (by omega)
          have h2 := (hbj n).1
          have hsub : ((n - (j + 2) : ℕ) : ℝ) = n - (j + 2) := by push_cast [Nat.cast_sub hn]; ring
          rw [hsub] at h1
          have hnm : (0 : ℝ) ≤ n - (j + 2) := by rw [← hsub]; positivity
          have key := (pow_succ_sub_pow_succ_bounds hnm (by linarith : (n : ℝ) - (j + 2) ≤ n) j).2
          have e : ((n : ℝ) - (n - (j + 2))) * ((j : ℝ) + 1) = M := by rw [hM]; ring
          rw [e] at key
          have : A * (n : ℝ) ^ (j + 1) ≤ A * ((n : ℝ) - (j + 2)) ^ (j + 1) + a * (n : ℝ) ^ j := by
            rw [← hAa]
            have := mul_le_mul_of_nonneg_left key hA0.le
            nlinarith
          linarith
        · push Not at hn
          have h2 := (hbj n).1
          have hn' : (n : ℝ) ≤ M := by
            have : (n : ℝ) < j + 2 := by exact_mod_cast hn
            rw [hM]; nlinarith
          have : A * (n : ℝ) ^ (j + 1) ≤ a * (n : ℝ) ^ j := by
            rw [← hAa, pow_succ]
            have hpos : 0 ≤ A * (n : ℝ) ^ j := by positivity
            have := mul_le_mul_of_nonneg_left hn' hpos
            nlinarith
          linarith
    · induction n using Nat.strong_induction_on with
      | _ n ihn =>
        rw [hrec n]
        split_ifs with hn
        · have h1 := ihn (n - (j + 2)) (by omega)
          have h2 := (hbj n).2
          have hsub : ((n - (j + 2) : ℕ) : ℝ) = n - (j + 2) := by push_cast [Nat.cast_sub hn]; ring
          rw [hsub] at h1
          have hnm : (0 : ℝ) ≤ n - (j + 2) := by rw [← hsub]; positivity
          have hb0 : (0 : ℝ) ≤ n - (j + 2) + C' := by rw [hC']; positivity
          have key := (pow_succ_sub_pow_succ_bounds hb0
            (by linarith : (n : ℝ) - (j + 2) + C' ≤ n + C') j).1
          have e : ((n : ℝ) + C' - (n - (j + 2) + C')) * ((j : ℝ) + 1) = M := by rw [hM]; ring
          rw [e] at key
          have hCle : (n : ℝ) + C ≤ n - (j + 2) + C' := by
            rw [hC', hM]; nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
          have hmono : ((n : ℝ) + C) ^ j ≤ ((n : ℝ) - (j + 2) + C') ^ j :=
            pow_le_pow_left₀ (by positivity) hCle j
          have : A * ((n : ℝ) - (j + 2) + C') ^ (j + 1) + a * ((n : ℝ) + C) ^ j ≤
              A * ((n : ℝ) + C') ^ (j + 1) := by
            rw [← hAa]
            have := mul_le_mul_of_nonneg_left key hA0.le
            have h3 := mul_le_mul_of_nonneg_left hmono (mul_pos hA0 hM0).le
            nlinarith
          linarith
        · push Not at hn
          have h2 := (hbj n).2
          have hle : ((n : ℝ) + C) ^ j ≤ ((n : ℝ) + C') ^ j :=
            pow_le_pow_left₀ (by positivity) (by rw [hC']; linarith) j
          have hle2 : M ≤ (n : ℝ) + C' := by rw [hC']; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
          have hpos : 0 ≤ A * ((n : ℝ) + C') ^ j := by positivity
          have : a * ((n : ℝ) + C) ^ j ≤ A * ((n : ℝ) + C') ^ (j + 1) := by
            rw [← hAa, pow_succ]
            have h3 := mul_le_mul_of_nonneg_left hle (mul_pos hA0 hM0).le
            have h4 := mul_le_mul_of_nonneg_left hle2 hpos
            nlinarith
          linarith

/-- (26.9.10): `p_k(n) ∼ n^{k-1}/(k! (k-1)!)` as `n → ∞` with `k ≥ 1` fixed. -/
@[dlmf 26.9.E10]
theorem partitionCountAtMostParts_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ => (partitionCountAtMostParts k n : ℝ)) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨C, hC, hb⟩ := partitionCountAtMostParts_bounds j
  refine isEquivalent_of_tendsto_one ?_
  have hup : Tendsto (fun n : ℕ => (1 + C / n) ^ j) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat C)).pow j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : 0 < (n : ℝ) ^ j / ((j + 1).factorial * j.factorial) := by positivity
    rw [Pi.div_apply, le_div_iff₀ hv, one_mul]
    exact (hb n).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : 0 < (n : ℝ) ^ j / ((j + 1).factorial * j.factorial) := by positivity
    rw [Pi.div_apply, div_le_iff₀ hv]
    have : (1 + C / n) ^ j * ((n : ℝ) ^ j / ((j + 1).factorial * j.factorial)) =
        ((n : ℝ) + C) ^ j / ((j + 1).factorial * j.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp
    rw [this]
    exact (hb n).2

/-- Conjugation transposes the bounding rectangle of a partition.
Andrews, Askey and Roy, *Special Functions*, Theorem 11.5.1, p. 563. -/
theorem partitionCountBoxed_comm (k m n : ℕ) :
    partitionCountBoxed k m n = partitionCountBoxed m k n := by
  rw [partitionCountBoxed_eq_card_conj]
  simp only [partitionCountBoxed, and_comm]

end DLMF.Combinatorics
