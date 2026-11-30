/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Schroder
import Mathlib.Data.Nat.Choose.Vandermonde
import DLMFMathlib.Combinatorics.SeriesTransform
import DLMF.Combinatorics.Catalan
import DLMF.Combinatorics.LatticePaths.Motzkin
public import DLMF.Combinatorics.LatticePaths.Narayana
public import Mathlib.Analysis.Real.Sqrt
import DLMFMathlib.Combinatorics.QuadraticSeries
import Mathlib.Algebra.Order.Ring.Star

/-!
# Lattice path counts and explicit formulas (DLMF §26.6(i))

Delannoy, Narayana, Motzkin and Schröder counts of lattice paths and their explicit formulas.

## Main results

* `card_latticePaths_eq_delannoy`, `card_latticePaths_above_eq_motzkin`,
  `card_latticePaths_peaks_eq_narayana`, `card_latticePaths_above_eq_largeSchroder`: the lattice
  path counts (DLMF §26.6(i)).
* `delannoy_eq_sum`, `motzkin_eq_sum`, `largeSchroder_eq_delannoy_sub`: explicit
  formulas (DLMF 26.6.1, 26.6.2, 26.6.4).
-/

public section

open Finset Filter Topology

noncomputable section

namespace DLMF.Combinatorics

/-! ### Lattice path counts (§26.6(i)) -/

/-- DLMF §26.6(i): `D(m, n)` is the number of paths from `(0, 0)` to `(m, n)` with steps
`(1, 0)`, `(0, 1)`, `(1, 1)`. -/
@[dlmf 26.6.i]
theorem card_latticePaths_eq_delannoy (m n : ℕ) :
    #(latticePaths {(1, 0), (0, 1), (1, 1)} m n) = delannoy m n := by
  have h0 : ((0 : ℕ), (0 : ℕ)) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by decide
  have key := fun m n (hmn : (m, n) ≠ (0, 0)) =>
    card_filter_latticePaths h0 (m := m) (n := n) hmn (fun _ => True)
  simp only [filter_true] at key
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [latticePaths_zero_zero h0]
    | succ n ih =>
      rw [key 0 (n + 1) (by simp), show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
          (fun s => s.1 ≤ 0 ∧ s.2 ≤ n + 1) = {(0, 1)} by
        ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
      simp [ih]
  | succ m ih =>
    induction n with
    | zero =>
      rw [key (m + 1) 0 (by simp), show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
          (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ 0) = {(1, 0)} by
        ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
      simp [ih]
    | succ n ihn =>
      rw [key (m + 1) (n + 1) (by simp), show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
          (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ n + 1) = {(1, 0), (0, 1), (1, 1)} by
        ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
      rw [sum_insert (by decide), sum_pair (by decide)]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, ih, ihn, delannoy_succ_succ]
      ring

/-- DLMF §26.6(i): `N(n, k)` is the number of lattice paths from `(0, 0)` to `(n, n)` with
steps `(1, 0)`, `(0, 1)` that stay on or above `y = x` and have exactly `k` occurrences of a
step `(0, 1)` followed by a step `(1, 0)` (`n ≥ 1`; for `n = 0` the empty path has no such
occurrence and `N(0, 0) = 0` by convention). -/
@[dlmf 26.6.i]
theorem card_latticePaths_peaks_eq_narayana {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{l ∈ latticePaths unitSteps n n | StaysWeaklyAboveDiagonal l ∧ numPeaks l = k} =
      narayana n k := by
  exact NarayanaPaths.card_latticePaths_peaks hn k

/-! ### Helpers -/

/-- A function satisfying the Delannoy boundary values and recurrence is `delannoy`. -/
private lemma eq_delannoy_of_rec (f : ℕ → ℕ → ℕ) (h0 : ∀ n, f 0 n = 1) (h1 : ∀ m, f m 0 = 1)
    (hs : ∀ m n, f (m + 1) (n + 1) = f (m + 1) n + f m (n + 1) + f m n) (m n : ℕ) :
    f m n = delannoy m n := by
  induction m generalizing n with
  | zero => simp [h0]
  | succ m ih =>
    induction n with
    | zero => simp [h1]
    | succ n ihn => rw [hs, delannoy_succ_succ, ihn, ih, ih]

/-- DLMF 26.6.1, first form. -/
private lemma delannoy_eq_sum_choose_mul_choose (m n : ℕ) :
    delannoy m n = ∑ k ∈ range (n + 1), n.choose k * (m + n - k).choose n := by
  symm
  apply eq_delannoy_of_rec (fun m n => ∑ k ∈ range (n + 1), n.choose k * (m + n - k).choose n)
  · intro n
    rw [sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [Nat.choose_eq_zero_of_lt (n := 0 + n - k) (by simp at hk; omega)]; simp
    · simp
  · intro m; simp
  · intro m n
    set H : ℕ → ℕ → ℕ := fun m n => ∑ k ∈ range (n + 1), n.choose k * (m + n - k).choose n
      with hH
    have hT : ∀ k ∈ range (n + 1),
        (n + 1).choose (k + 1) * (m + 1 + (n + 1) - (k + 1)).choose (n + 1)
        = (n + 1).choose (k + 1) * (m + (n + 1) - (k + 1)).choose (n + 1) +
          n.choose (k + 1) * (m + 1 + n - (k + 1)).choose n +
          n.choose k * (m + n - k).choose n := by
      intro k hk
      have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show m + 1 + (n + 1) - (k + 1) = (m + n - k) + 1 by omega,
        show m + (n + 1) - (k + 1) = m + n - k by omega,
        show m + 1 + n - (k + 1) = m + n - k by omega, Nat.choose_succ_succ' (m + n - k) n,
        Nat.choose_succ_succ' n k]
      ring
    have eL : H (m + 1) (n + 1) = ∑ k ∈ range (n + 1),
        (n + 1).choose (k + 1) * (m + 1 + (n + 1) - (k + 1)).choose (n + 1) +
        (m + 1 + (n + 1)).choose (n + 1) := by
      simp only [hH]; rw [sum_range_succ']; simp
    have e2 : H m (n + 1) = ∑ k ∈ range (n + 1),
        (n + 1).choose (k + 1) * (m + (n + 1) - (k + 1)).choose (n + 1) +
        (m + (n + 1)).choose (n + 1) := by
      simp only [hH]; rw [sum_range_succ']; simp
    have e1 : H (m + 1) n = ∑ k ∈ range (n + 1), n.choose (k + 1) * (m + 1 + n - (k + 1)).choose n +
        (m + 1 + n).choose n := by
      simp only [hH]
      have := sum_range_succ' (fun k => n.choose k * (m + 1 + n - k).choose n) (n + 1)
      rw [sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero] at this
      rw [this]; simp
    change H (m + 1) (n + 1) = H (m + 1) n + H m (n + 1) + H m n
    rw [eL, e1, e2, sum_congr rfl hT, sum_add_distrib, sum_add_distrib,
      show m + 1 + (n + 1) = (m + n + 1) + 1 by ring, Nat.choose_succ_succ' (m + n + 1) n,
      show m + n + 1 = m + 1 + n by ring, show m + (n + 1) = m + 1 + n by ring]
    ring

/-- DLMF 26.6.1, second form. -/
private lemma delannoy_eq_sum_two_pow_mul_choose (m n : ℕ) :
    delannoy m n = ∑ k ∈ range (n + 1), 2 ^ k * m.choose k * n.choose k := by
  symm
  apply eq_delannoy_of_rec (fun m n => ∑ k ∈ range (n + 1), 2 ^ k * m.choose k * n.choose k)
  · intro n
    rw [sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [Nat.choose_eq_zero_of_lt (n := 0) (by omega)]; simp
    · simp
  · intro m; simp
  · intro m n
    set F : ℕ → ℕ → ℕ := fun m n => ∑ k ∈ range (n + 1), 2 ^ k * m.choose k * n.choose k
      with hF
    change F (m + 1) (n + 1) = F (m + 1) n + F m (n + 1) + F m n
    have hT : ∀ k ∈ range (n + 1),
        2 ^ (k + 1) * (m + 1).choose (k + 1) * (n + 1).choose (k + 1) +
          2 ^ (k + 1) * m.choose (k + 1) * n.choose (k + 1) =
        2 ^ (k + 1) * (m + 1).choose (k + 1) * n.choose (k + 1) +
          2 ^ (k + 1) * m.choose (k + 1) * (n + 1).choose (k + 1) +
          2 * (2 ^ k * m.choose k * n.choose k) := by
      intro k _
      rw [Nat.choose_succ_succ' m k, Nat.choose_succ_succ' n k]
      ring
    have hs := sum_congr rfl hT
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
    have eL : F (m + 1) (n + 1) = ∑ k ∈ range (n + 1),
        2 ^ (k + 1) * (m + 1).choose (k + 1) * (n + 1).choose (k + 1) + 1 := by
      simp only [hF]; rw [sum_range_succ']; simp
    have e2 : F m (n + 1) = ∑ k ∈ range (n + 1),
        2 ^ (k + 1) * m.choose (k + 1) * (n + 1).choose (k + 1) + 1 := by
      simp only [hF]; rw [sum_range_succ']; simp
    have e1 : F (m + 1) n = ∑ k ∈ range (n + 1),
        2 ^ (k + 1) * (m + 1).choose (k + 1) * n.choose (k + 1) + 1 := by
      simp only [hF]
      have := sum_range_succ' (fun k => 2 ^ k * (m + 1).choose k * n.choose k) (n + 1)
      rw [sum_range_succ, Nat.choose_succ_self, mul_zero, add_zero] at this
      rw [this]; simp
    have e3 : F m n =
        ∑ k ∈ range (n + 1), 2 ^ (k + 1) * m.choose (k + 1) * n.choose (k + 1) + 1 := by
      simp only [hF]
      have := sum_range_succ' (fun k => 2 ^ k * m.choose k * n.choose k) (n + 1)
      rw [sum_range_succ, Nat.choose_succ_self, mul_zero, add_zero] at this
      rw [this]; simp
    have e4 : F m n = ∑ k ∈ range (n + 1), 2 ^ k * m.choose k * n.choose k := rfl
    omega

/-- DLMF 26.6.12 as printed fails for `n = 0` (`C(0) = 1`, empty sum). -/
private lemma not_forall_catalan_eq_sum_narayana :
    ¬ ∀ n : ℕ, catalan n = ∑ k ∈ Icc 1 n, narayana n k := by
  intro h; simpa using h 0

/-- DLMF 26.6.12 for `n ≥ 1`: `C(n) = ∑_{k=1}^{n} N(n, k)`. -/
lemma catalan_eq_sum_narayana_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    catalan n = ∑ k ∈ Icc 1 n, narayana n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv : ∑ j ∈ range (m + 1), (m + 1).choose (j + 1) * (m + 1).choose j =
      (m + 1 + (m + 1)).choose m := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [mul_comm, ← Nat.choose_symm (show m - j ≤ m + 1 by omega),
      show m + 1 - (m - j) = j + 1 by omega]
  have hc := succ_mul_catalan_eq_centralBinom (m + 1)
  have hr := Nat.choose_succ_right_eq (m + 1 + (m + 1)) m
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at hc
  rw [show m + 1 + (m + 1) - m = m + 2 by omega] at hr
  have hsum : ∑ k ∈ Icc 1 (m + 1), narayana (m + 1) k =
      ∑ j ∈ range (m + 1), narayana (m + 1) (j + 1) := by
    rw [range_eq_Ico, Finset.sum_Ico_add']
    rfl
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 1 by omega)
  rw [hsum, mul_sum]
  simp_rw [narayana_mul]
  rw [hv]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m + 2 by omega)
  rw [show m + 1 + 1 = m + 2 by ring] at hc
  calc (m + 2) * ((m + 1) * catalan (m + 1)) = (m + 1) * ((m + 2) * catalan (m + 1)) := by ring
    _ = _ := by rw [hc]; linarith

/-! ### Motzkin numbers via the Catalan series -/

/-- The Motzkin series satisfies `M = 1 + XM + X²M²`. -/
private lemma motzkinSeries_eq :
    (PowerSeries.mk fun n => (motzkin n : ℚ)) =
      1 + PowerSeries.C 1 * PowerSeries.X * (PowerSeries.mk fun n => (motzkin n : ℚ)) +
        PowerSeries.X ^ 2 * (PowerSeries.mk fun n => (motzkin n : ℚ)) ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [motzkin]
  rw [show (PowerSeries.C 1 : PowerSeries ℚ) = 1 from map_one _, one_mul, map_add, map_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add]
  rcases n with _ | n
  · simp [motzkin, PowerSeries.coeff_X_pow_mul']
  rw [show n + 1 + 1 = n + 2 by ring, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    Nat.add_sub_cancel, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  rw [show n + 2 = (n + 1) + 1 by ring, motzkin, Nat.cast_add, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i => ((motzkin i * motzkin (n + 1 - 1 - i) : ℕ) : ℚ)) (n + 1)]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (motzkin i : ℚ) * motzkin j)]
  simp

/-- `M(n) = ∑_k C(n, 2k) C(k)`. -/
lemma motzkin_eq_sum_catalan_mul_choose (n : ℕ) :
    (motzkin n : ℚ) = ∑ k ∈ range (n + 1), (catalan k : ℚ) * n.choose (2 * k) := by
  have := PowerSeries.eq_of_quadratic_eq 1 (by norm_num) motzkinSeries_eq
    (PowerSeries.catalanQuadraticSeries_eq 1 (by norm_num))
  have h := congrArg (PowerSeries.coeff n) this
  rw [PowerSeries.coeff_catalanQuadraticSeries_two, PowerSeries.coeff_mk] at h
  simpa using h

/-- DLMF §26.6(i): `M(n)` is the number of lattice paths from `(0, 0)` to `(n, n)` that stay on
or above `y = x`, with steps `(2, 0)`, `(0, 2)`, `(1, 1)`. -/
@[dlmf 26.6.i]
theorem card_latticePaths_above_eq_motzkin (n : ℕ) :
    #{l ∈ latticePaths {(2, 0), (0, 2), (1, 1)} n n | StaysWeaklyAboveDiagonal l} = motzkin n := by
  have h := MotzkinPaths.latticeCount_eq_count n 0 (by omega)
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero, MotzkinPaths.latticeCount_def,
    mul_zero, staysAbove_zero_iff] at h
  rw [h, MotzkinPaths.count_zero_eq_sum]
  exact_mod_cast (motzkin_eq_sum_catalan_mul_choose n).symm

/-- `C(n+1) = ∑_k C(n, k) M(k)`. -/
private lemma catalan_succ_eq_sum_choose_mul_motzkin (n : ℕ) :
    (catalan (n + 1) : ℚ) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * motzkin k := by
  simp_rw [motzkin_eq_sum_catalan_mul_choose, mul_sum]
  have : ∀ k ∈ range (n + 1), ∑ j ∈ range (k + 1),
      (n.choose k : ℚ) * ((catalan j : ℚ) * k.choose (2 * j)) =
      ∑ j ∈ range (n + 1), (n.choose k : ℚ) * ((catalan j : ℚ) * k.choose (2 * j)) := by
    intro k hk
    refine sum_subset (range_subset_range.mpr (by simp at hk; omega)) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (n := k) (by simp at hj; omega)]; simp
  rw [sum_congr rfl this, sum_comm, catalan_succ_eq_sum_catalan_mul_choose_mul_two_pow]
  refine sum_congr rfl fun j _ => ?_
  have h := Nat.sum_range_choose_mul_choose_eq n (2 * j)
  have h' : (∑ k ∈ range (n + 1), (n.choose k : ℚ) * k.choose (2 * j)) =
      n.choose (2 * j) * 2 ^ (n - 2 * j) := by exact_mod_cast h
  rw [mul_assoc, ← h', mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- `∑_{j < 2N} f j = ∑_{k < N} (f (2k) + f (2k+1))`. -/
private lemma sum_range_two_mul_eq_sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `M(m) = ∑_j C(m, j) a_j` with `a_j = C(j/2)` for even `j`, `0` for odd `j`. -/
lemma motzkin_eq_sum_choose_mul_ite_even (m : ℕ) :
    (motzkin m : ℤ) = ∑ j ∈ range (m + 1),
      (m.choose j : ℤ) * (if Even j then (catalan (j / 2) : ℤ) else 0) := by
  have h := motzkin_eq_sum_catalan_mul_choose m
  have h' : (motzkin m : ℤ) = ∑ k ∈ range (m + 1), (catalan k : ℤ) * m.choose (2 * k) := by
    exact_mod_cast h
  rw [h', sum_subset (range_subset_range.mpr (by omega : m + 1 ≤ 2 * (m + 1)))
    (f := fun j => (m.choose j : ℤ) * (if Even j then (catalan (j / 2) : ℤ) else 0)),
    sum_range_two_mul_eq_sum_pairs]
  · refine sum_congr rfl fun k _ => ?_
    have h1 : ¬ Even (2 * k + 1) := by simp
    rw [ite_eq_left (even_two_mul k), ite_eq_right h1, Nat.mul_div_cancel_left k two_pos]; ring
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega)]; simp

/-- DLMF 26.6.13 (helper): `M(n) = ∑_k (-1)^k C(n, k) C(n+1-k)`, by binomial inversion. -/
lemma motzkin_eq_alternating_sum_catalan (n : ℕ) :
    (motzkin n : ℤ) = ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℤ) * catalan (n + 1 - k) := by
  have hb : ∀ m, (catalan (m + 1) : ℤ) =
      ∑ k ∈ range (m + 1), (m.choose k : ℤ) * motzkin k := fun m => by
    exact_mod_cast catalan_succ_eq_sum_choose_mul_motzkin m
  rw [Int.binomial_inversion (fun k => (motzkin k : ℤ)) (fun k => (catalan (k + 1) : ℤ)) hb n,
    ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
    Nat.choose_symm (by omega), show n - k + 1 = n + 1 - k by omega]

/-- `D(n, n) = ∑_k C(2k, k) C(n+k, 2k)`. -/
lemma delannoy_diag_eq_sum (n : ℕ) :
    (delannoy n n : ℚ) = ∑ k ∈ range (n + 1), ((2 * k).choose k : ℚ) * (n + k).choose (2 * k) := by
  rw [delannoy_eq_sum_choose_mul_choose, Nat.cast_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  have := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  rw [show n + k - k = n by omega, show 2 * k - k = k by omega] at this
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega),
    show n + n - (n - k) = n + k by omega,
    Nat.choose_symm_of_eq_add (show n + k = n + k by ring), mul_comm, ← this]
  push_cast; ring

/-- `√(P/(1-x)²) = √P/(1-x)` for `1 - x > 0`. -/
lemma sqrt_div_one_sub_sq {x : ℝ} (P : ℝ) (h : 0 < 1 - x) :
    Real.sqrt (P / (1 - x) ^ 2) = Real.sqrt P / (1 - x) := by
  rw [Real.sqrt_div' P (sq_nonneg _), Real.sqrt_sq h.le]

/-- For `|x| < 3 - 2√2`: `4|x| < (1 - |x|)²`. -/
lemma four_mul_abs_lt_one_sub_abs_sq {x : ℝ} (hx : |x| < 3 - 2 * Real.sqrt 2) :
    4 * |x| < (1 - |x|) ^ 2 ∧ |x| < 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha := abs_nonneg x
  constructor
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 3 - 2 * Real.sqrt 2 - |x|)
      (by linarith : (0 : ℝ) < 3 + 2 * Real.sqrt 2 - |x|)]
  · linarith

/-- `D(m, n) = D(n, m)`. -/
private lemma delannoy_comm (m n : ℕ) : delannoy m n = delannoy n m := by
  rw [delannoy_eq_sum_two_pow_mul_choose, delannoy_eq_sum_two_pow_mul_choose,
    sum_subset (range_subset_range.mpr (by omega : n + 1 ≤ m + n + 1)),
    sum_subset (range_subset_range.mpr (by omega : m + 1 ≤ m + n + 1))]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (n := m) (by simp at hk; omega)]; simp
  · intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (n := n) (by simp at hk; omega)]; simp

/-- Shifting a series by `k` places. -/
private lemma hasSum_ite_le_sub {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (k : ℕ) :
    HasSum (fun n => if k ≤ n then f (n - k) else 0) a := by
  rw [← hasSum_nat_add_iff' k]
  simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  rw [sum_eq_zero fun i hi => by simp at hi; simp [show ¬ k ≤ i by omega], sub_zero]
  exact hf

/-- The row generating function `∑_n D(m, n) tⁿ = (1+t)^m/(1-t)^{m+1}`. -/
lemma hasSum_delannoy_mul_pow (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n => (delannoy m n : ℝ) * t ^ n) ((1 + t) ^ m / (1 - t) ^ (m + 1)) := by
  have hk : ∀ k ∈ range (m + 1), HasSum (fun n => if k ≤ n then
      (m.choose k : ℝ) * t ^ k * (((n - k + m).choose m : ℝ) * t ^ (n - k)) else 0)
      ((m.choose k : ℝ) * t ^ k * (1 / (1 - t) ^ (m + 1))) := fun k _ =>
    hasSum_ite_le_sub ((hasSum_choose_mul_geometric_of_norm_lt_one m (r := t)
      (by rwa [Real.norm_eq_abs])).mul_left _) k
  have h := hasSum_sum hk
  rw [← sum_mul] at h
  have hp : (1 + t) ^ m = ∑ k ∈ range (m + 1), (m.choose k : ℝ) * t ^ k := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
  convert h using 1
  · ext n
    rw [delannoy_comm, delannoy_eq_sum_choose_mul_choose, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    split_ifs with h
    · rw [show n - k + m = n + m - k by omega,
        show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' h]]
      push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (n := n + m - k) (by omega)]; simp
  · rw [div_eq_mul_one_div, hp]

/-! ### Explicit formulas (§26.6(i)) -/

/-- DLMF 26.6.1: `D(m, n) = ∑_{k=0}^{n} C(n, k) C(m+n-k, n) = ∑_{k=0}^{n} 2^k C(m, k) C(n, k)`. -/
@[dlmf 26.6.E1]
theorem delannoy_eq_sum (m n : ℕ) :
    delannoy m n = ∑ k ∈ range (n + 1), n.choose k * (m + n - k).choose n ∧
      delannoy m n = ∑ k ∈ range (n + 1), 2 ^ k * m.choose k * n.choose k :=
  ⟨delannoy_eq_sum_choose_mul_choose m n, delannoy_eq_sum_two_pow_mul_choose m n⟩

/-- DLMF 26.6.2: `M(n) = ∑_{k=0}^{n} (-1)^k/(n+2-k) · C(n, k) C(2n+2-2k, n+1-k)`. -/
@[dlmf 26.6.E2]
theorem motzkin_eq_sum (n : ℕ) :
    (motzkin n : ℚ) = ∑ k ∈ range (n + 1), (-1) ^ k / ((n + 2 - k : ℕ) : ℚ) *
      n.choose k * (2 * n + 2 - 2 * k).choose (n + 1 - k) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (motzkin_eq_alternating_sum_catalan n)
  push_cast at h
  rw [h]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  have hc := succ_mul_catalan_eq_centralBinom (n + 1 - k)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1 - k) = 2 * n + 2 - 2 * k by omega]
    at hc
  have hpos : ((n + 2 - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n + 2 - k ≠ 0)
  rw [← hc, show n + 1 - k + 1 = n + 2 - k by omega]
  push_cast
  field_simp

/-- DLMF 26.6.4: `r(n) = D(n, n) - D(n+1, n-1)`, `n ≥ 1`. -/
@[dlmf 26.6.E4]
theorem largeSchroder_eq_delannoy_sub {n : ℕ} (hn : 1 ≤ n) :
    (Nat.largeSchroder n : ℤ) = delannoy n n - delannoy (n + 1) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hcat : ∀ k : ℕ, (catalan k : ℚ) = (2 * k).choose k - (2 * k).choose (k + 1) := by
    intro k
    have h1 := succ_mul_catalan_eq_centralBinom k
    have h2 := Nat.choose_succ_right_eq (2 * k) k
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    rw [show 2 * k - k = k by omega] at h2
    have h1' : ((k + 1 : ℕ) : ℚ) * catalan k = (2 * k).choose k := by exact_mod_cast h1
    have h2' : ((2 * k).choose (k + 1) : ℚ) * (k + 1) = (2 * k).choose k * k := by
      exact_mod_cast h2
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    push_cast at h1' hk ⊢
    linear_combination h1' + h2'
  have hD1 : (delannoy (m + 1) (m + 1) : ℚ) =
      ∑ k ∈ range (m + 2), ((2 * k).choose k : ℚ) * (m + 1 + k).choose (2 * k) :=
    delannoy_diag_eq_sum (m + 1)
  have hD2 : (delannoy (m + 1 + 1) m : ℚ) =
      ∑ k ∈ range (m + 2), ((2 * k).choose (k + 1) : ℚ) * (m + 1 + k).choose (2 * k) := by
    rw [delannoy_eq_sum_choose_mul_choose, Nat.cast_sum, sum_range_succ' _ (m + 1),
        ← sum_range_reflect]
    simp only [mul_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    have := Nat.choose_mul (n := m + 2 + i) (k := 2 * i + 2) (s := i + 2) (by omega)
    rw [show m + 2 + i - (i + 2) = m by omega, show 2 * i + 2 - (i + 2) = i by omega] at this
    rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm (by omega),
      show m + 1 + 1 + m - (m - i) = m + 2 + i by omega,
      Nat.choose_symm_of_eq_add (show m + 2 + i = m + (i + 2) by ring),
      show 2 * (i + 1) = 2 * i + 2 by ring, show i + 1 + 1 = i + 2 by ring,
      show m + 1 + (i + 1) = m + 2 + i by ring]
    have this' : ((m + 2 + i).choose (2 * i + 2) : ℚ) * (2 * i + 2).choose (i + 2) =
        (m + 2 + i).choose (i + 2) * m.choose i := by exact_mod_cast this
    push_cast; rw [mul_comm, ← this']; ring
  have h : (Nat.largeSchroder (m + 1) : ℚ) =
      delannoy (m + 1) (m + 1) - delannoy (m + 1 + 1) m := by
    rw [Nat.largeSchroder_eq_sum_catalan_mul_choose, hD1, hD2, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hcat]; ring
  exact_mod_cast h

/-! ### Schröder paths by the reflection principle -/

/-- `(0, 0)` is not a Delannoy step. -/
private lemma zero_not_mem_delannoySteps :
    (0, 0) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by
  decide

/-- The number of paths with steps `(1, 0)`, `(0, 1)`, `(1, 1)` to `(m, n)` staying in
`x ≤ y + d`. -/
private def schroderCount (d : ℤ) (m n : ℕ) : ℕ :=
  #{l ∈ latticePaths {(1, 0), (0, 1), (1, 1)} m n | StaysAbove d l}

/-- The Schröder path count vanishes at a negative endpoint coordinate. -/
private lemma schroderCount_of_neg {d : ℤ} (hd : d < 0) (m n : ℕ) :
    schroderCount d m n = 0 := by
  rw [schroderCount, card_eq_zero, filter_eq_empty_iff]
  intro l _ h
  have := h 0 (by simp)
  simp at this; omega

/-- The empty Schröder path is the unique path from the origin to itself. -/
private lemma schroderCount_zero_zero {d : ℤ} (hd : 0 ≤ d) : schroderCount d 0 0 = 1 := by
  rw [schroderCount, latticePaths_zero_zero zero_not_mem_delannoySteps, filter_singleton]
  have : StaysAbove d [] := by simpa [StaysAbove] using hd
  simp [this]

/-- The Schröder path count is the sum over its final-step possibilities. -/
private lemma schroderCount_eq_sum {d : ℤ} (hd : 0 ≤ d) {m n : ℕ} (hmn : (m, n) ≠ (0, 0)) :
    schroderCount d m n = ∑ s ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun s => s.1 ≤ m ∧ s.2 ≤ n), schroderCount (d + s.2 - s.1) (m - s.1) (n - s.2) := by
  rw [schroderCount, card_filter_latticePaths zero_not_mem_delannoySteps hmn]
  refine sum_congr rfl fun s _ => ?_
  rw [schroderCount]
  congr 1
  refine filter_congr fun l _ => ?_
  rw [staysAbove_cons]
  simp [hd]

/-- The interior Schröder path counts satisfy the three-step recurrence. -/
private lemma schroderCount_succ_succ {d : ℤ} (hd : 0 ≤ d) (m n : ℕ) :
    schroderCount d (m + 1) (n + 1) = schroderCount (d - 1) m (n + 1) +
      schroderCount (d + 1) (m + 1) n + schroderCount d m n := by
  rw [schroderCount_eq_sum hd (by simp),
    show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ n + 1) = {(1, 0), (0, 1), (1, 1)} by
    ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
  rw [sum_insert (by decide), sum_pair (by decide)]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, Nat.add_sub_cancel, Nat.sub_zero, sub_zero,
    add_sub_cancel_right, add_assoc]

/-- The Schröder count on the vertical coordinate axis. -/
private lemma schroderCount_zero_succ {d : ℤ} (hd : 0 ≤ d) (n : ℕ) :
    schroderCount d 0 (n + 1) = schroderCount (d + 1) 0 n := by
  rw [schroderCount_eq_sum hd (by simp),
    show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun s => s.1 ≤ 0 ∧ s.2 ≤ n + 1) = {(0, 1)} by
    ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
  simp

/-- The Schröder count on the horizontal coordinate axis. -/
private lemma schroderCount_succ_zero {d : ℤ} (hd : 0 ≤ d) (m : ℕ) :
    schroderCount d (m + 1) 0 = schroderCount (d - 1) m 0 := by
  rw [schroderCount_eq_sum hd (by simp),
    show ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)).filter
      (fun s => s.1 ≤ m + 1 ∧ s.2 ≤ 0) = {(1, 0)} by
    ext ⟨a, b⟩; simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]; omega]
  simp

/-- The reflection count: Schröder-type paths to `(m, n)` staying in `x ≤ y + d`, `m ≤ n + d`,
number `D(m, n) - D(m-d-1, n+d+1)`. -/
private lemma schroderCount_eq_delannoy_sub (N : ℕ) : ∀ (d m n : ℕ), m + n = N → m ≤ n + d →
    (schroderCount d m n : ℤ) =
      delannoy m n - if d < m then (delannoy (m - d - 1) (n + d + 1) : ℤ) else 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m n h hle
    rcases m with _ | m
    · rcases n with _ | n
      · simp [schroderCount_zero_zero (Int.natCast_nonneg d)]
      rw [schroderCount_zero_succ (Int.natCast_nonneg d),
        show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring,
        ih _ (by omega) (d + 1) 0 n rfl (by omega)]
      simp
    rcases n with _ | n
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [schroderCount_succ_zero (Int.natCast_nonneg _),
        show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring,
        ih _ (by omega) d m 0 rfl (by omega)]
      simp [show ¬ d + 1 < m + 1 by omega, show ¬ d < m by omega]
    rw [schroderCount_succ_succ (Int.natCast_nonneg _)]
    push_cast
    rcases d with _ | d
    · rw [schroderCount_of_neg (by norm_num), show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num,
        ih _ (by omega) 1 (m + 1) n rfl (by omega), ih _ (by omega) 0 m n rfl (by omega),
        delannoy_succ_succ]
      rcases m with _ | m
      · simp
      · simp only [show 1 < m + 1 + 1 by omega, show 0 < m + 1 + 1 by omega,
          show 0 < m + 1 by omega, ite_true]
        rw [show m + 1 + 1 - 0 - 1 = m + 1 by omega, show m + 1 + 1 - 1 - 1 = m by omega,
          show m + 1 - 0 - 1 = m by omega, show n + 1 + 0 + 1 = n + 1 + 1 by omega,
          show n + 1 + 1 = n + 2 by omega, show n + 0 + 1 = n + 1 by omega,
          delannoy_succ_succ m (n + 1)]
        push_cast; ring
    · rw [show ((d + 1 : ℕ) : ℤ) - 1 = ((d : ℕ) : ℤ) by push_cast; ring,
        show ((d + 1 : ℕ) : ℤ) + 1 = ((d + 2 : ℕ) : ℤ) by push_cast; ring,
        ih _ (by omega) d m (n + 1) rfl (by omega),
        ih _ (by omega) (d + 2) (m + 1) n rfl (by omega),
        ih _ (by omega) (d + 1) m n rfl (by omega), delannoy_succ_succ]
      by_cases hdm : d < m
      · obtain ⟨e, rfl⟩ : ∃ e, m = d + 1 + e := ⟨m - d - 1, by omega⟩
        simp only [hdm, show d + 1 < d + 1 + e + 1 by omega, ite_true]
        rw [show d + 1 + e - d - 1 = e by omega, show d + 1 + e + 1 - (d + 1) - 1 = e by omega]
        rcases e with _ | e
        · simp only [show ¬ d + 2 < d + 1 + 0 + 1 by omega, show ¬ d + 1 < d + 1 + 0 by omega,
            ite_false, delannoy_zero_left]
          push_cast; ring
        · simp only [show d + 2 < d + 1 + (e + 1) + 1 by omega,
            show d + 1 < d + 1 + (e + 1) by omega,
            ite_true, show d + 1 + (e + 1) + 1 - (d + 2) - 1 = e by omega,
            show d + 1 + (e + 1) - (d + 1) - 1 = e by omega]
          rw [show n + 1 + (d + 1) + 1 = (n + (d + 2)) + 1 by omega,
            show n + (d + 2) + 1 = (n + (d + 2)) + 1 by omega,
            show n + (d + 1) + 1 = n + (d + 2) by omega,
            show n + 1 + d + 1 = n + (d + 2) by omega, delannoy_succ_succ e (n + (d + 2))]
          push_cast; ring
      · simp only [hdm, show ¬ d + 1 < m + 1 by omega, show ¬ d + 2 < m + 1 by omega,
          show ¬ d + 1 < m by omega, ite_false]
        push_cast; ring

/-- DLMF §26.6(i): the Schröder number `r(n)` (Mathlib `Nat.largeSchroder n`) is the number of
paths from `(0, 0)` to `(n, n)` with steps `(1, 0)`, `(0, 1)`, `(1, 1)` that stay on or above
`y = x`. -/
@[dlmf 26.6.i]
theorem card_latticePaths_above_eq_largeSchroder (n : ℕ) :
    #{l ∈ latticePaths {(1, 0), (0, 1), (1, 1)} n n | StaysWeaklyAboveDiagonal l} =
      Nat.largeSchroder n := by
  have h := schroderCount_eq_delannoy_sub (n + n) 0 n n rfl (by omega)
  simp only [schroderCount, Nat.cast_zero, staysAbove_zero_iff] at h
  rcases n with _ | n
  · simpa using h
  · have h2 := largeSchroder_eq_delannoy_sub (n := n + 1) (by omega)
    simp only [show 0 < n + 1 by omega, ite_true, Nat.add_sub_cancel, Nat.sub_zero,
      add_zero] at h h2
    rw [delannoy_comm n (n + 1 + 1)] at h
    exact_mod_cast h.trans h2.symm

end DLMF.Combinatorics
