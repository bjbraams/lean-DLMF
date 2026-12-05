/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Binomial
public import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.PowerSeries.Derivative
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Basic.Classical

/-!
# Positivity criteria for Laguerre, Jacobi and Gegenbauer polynomials

Andrews, Askey and Roy, *Special Functions*, §§7.2, 7.4–7.6. The real-variable
statements take real parts of the existing complex-normalized polynomial functions.
The integral and kernel statements retain their convergence conditions.
-/

public section

open MeasureTheory Filter Finset
open scoped Real Topology

noncomputable section

namespace DLMF.OrthogonalPolynomials.PositivityCriteria

/-- The triple Laguerre integral with an exponential decay parameter.
Andrews–Askey–Roy, *Special Functions*, §7.2, pp. 363–371. -/
@[expose]
def laguerreTripleIntegral (α decay : ℝ) (k m n : ℕ) : ℝ :=
  ∫ x : ℝ in Set.Ioi 0,
    x ^ α * Real.exp (-decay * x) *
      (laguerrePolynomialL α k x).re * (laguerrePolynomialL α m x).re *
      (laguerrePolynomialL α n x).re

/-- The defining integral of the triple Laguerre product. -/
theorem laguerreTripleIntegral_def (α decay : ℝ) (k m n : ℕ) :
    laguerreTripleIntegral α decay k m n =
      ∫ x : ℝ in Set.Ioi 0, x ^ α * Real.exp (-decay * x) *
        (laguerrePolynomialL α k x).re * (laguerrePolynomialL α m x).re *
        (laguerrePolynomialL α n x).re := rfl

section BinomialTriple

open Polynomial

/-- The zero-extended coefficient `binom(j + β, j) = (β + 1)_j / j!` of `(1 - x)^(-β-1)`,
indexed by an integer `j` and zero for `j < 0`. -/
noncomputable def multisetCoeff (β : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then (ascPochhammer ℝ j.toNat).eval (β + 1) / (j.toNat.factorial : ℝ) else 0

/-- `multisetCoeff` at a natural index. -/
theorem multisetCoeff_natCast (β : ℝ) (t : ℕ) :
    multisetCoeff β t = (ascPochhammer ℝ t).eval (β + 1) / (t.factorial : ℝ) := by
  simp [multisetCoeff]

/-- `multisetCoeff` vanishes at negative indices. -/
theorem multisetCoeff_of_neg (β : ℝ) {j : ℤ} (hj : j < 0) : multisetCoeff β j = 0 := by
  simp [multisetCoeff, not_le.mpr hj]

/-- `multisetCoeff β t = binom(t + β, t)`. -/
theorem multisetCoeff_eq_choose (β : ℝ) (t : ℕ) :
    multisetCoeff β t = Ring.choose ((t : ℝ) + β) t := by
  rw [multisetCoeff_natCast, show (t : ℝ) + β = (β + 1) + t - 1 by ring, ← Ring.multichoose_eq]
  symm
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, ascPochhammer_smeval_eq_eval]

/-- The coefficients of `(1 - x)^(-β-1)` are nonnegative for `β ≥ -1`. -/
theorem multisetCoeff_nonneg {β : ℝ} (hβ : -1 ≤ β) (j : ℤ) : 0 ≤ multisetCoeff β j := by
  unfold multisetCoeff
  split_ifs
  · refine div_nonneg ?_ (by positivity)
    induction j.toNat with
    | zero => simp
    | succ t ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  · exact le_rfl

/-- Pascal's rule for the zero-extended coefficients. -/
theorem multisetCoeff_sub_one (β : ℝ) (j : ℤ) :
    multisetCoeff (β - 1) j = multisetCoeff β j - multisetCoeff β (j - 1) := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [multisetCoeff_of_neg _ hj, multisetCoeff_of_neg _ hj, multisetCoeff_of_neg _ (by omega),
      sub_zero]
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rcases t with _ | t
  · simp [multisetCoeff]
  · have h1 : (ascPochhammer ℝ (t + 1)).eval (β - 1 + 1) =
        (β - 1 + 1) * (ascPochhammer ℝ t).eval (β + 1) := by
      rw [ascPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, sub_add_cancel]
    rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℕ) by push_cast; ring, multisetCoeff_natCast,
      multisetCoeff_natCast, multisetCoeff_natCast, h1, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The absorption identity `(j + 1) binom(j + 1 + γ, j + 1) = (γ + 1) binom(j + γ + 1, j)`. -/
theorem succ_mul_multisetCoeff (γ : ℝ) (j : ℤ) :
    ((j : ℝ) + 1) * multisetCoeff γ (j + 1) = (γ + 1) * multisetCoeff (γ + 1) j := by
  rcases lt_or_ge j 0 with hj | hj
  · rcases eq_or_lt_of_le (show j ≤ -1 by omega) with h | h
    · subst h
      simp [multisetCoeff_of_neg]
    · rw [multisetCoeff_of_neg _ (by omega), multisetCoeff_of_neg _ hj]
      ring
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rw [show ((t : ℕ) : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring, multisetCoeff_natCast,
    multisetCoeff_natCast, ascPochhammer_succ_left, Nat.factorial_succ]
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one]
  push_cast
  field_simp

/-- The coefficient of `r^m s^n` in `(1 - r)^(-β-1) (1 - s)^(-γ-1) (1 - r s)^(α+1)`, for integer
indices (zero if one is negative). -/
noncomputable def binomialTripleSum (α β γ : ℝ) (m n : ℤ) : ℝ :=
  ∑ k ∈ range (m.toNat + 1),
    multisetCoeff β (m - k) * multisetCoeff γ (n - k) * multisetCoeff (-α - 2) k

/-- The terms of `binomialTripleSum` vanish beyond `min m n`. -/
theorem binomialTripleSum_term_eq_zero (α β γ : ℝ) {m n : ℤ} {k : ℕ}
    (hk : m.toNat < k ∨ n.toNat < k) :
    multisetCoeff β (m - k) * multisetCoeff γ (n - k) * multisetCoeff (-α - 2) k = 0 := by
  rcases hk with hk | hk
  · rw [multisetCoeff_of_neg β (by omega), zero_mul, zero_mul]
  · rw [multisetCoeff_of_neg γ (by omega), mul_zero, zero_mul]

/-- `binomialTripleSum` may be summed over any range beyond `min m n`. -/
theorem binomialTripleSum_eq_sum_range (α β γ : ℝ) {m n : ℤ} {L : ℕ}
    (hL : min m.toNat n.toNat + 1 ≤ L) :
    binomialTripleSum α β γ m n = ∑ k ∈ range L,
      multisetCoeff β (m - k) * multisetCoeff γ (n - k) * multisetCoeff (-α - 2) k := by
  have key : ∀ N, min m.toNat n.toNat + 1 ≤ N → ∑ k ∈ range N,
      multisetCoeff β (m - k) * multisetCoeff γ (n - k) * multisetCoeff (-α - 2) k =
      ∑ k ∈ range (min m.toNat n.toNat + 1),
        multisetCoeff β (m - k) * multisetCoeff γ (n - k) * multisetCoeff (-α - 2) k := by
    intro N hN
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    exact binomialTripleSum_term_eq_zero α β γ (by omega)
  rw [binomialTripleSum, key _ (by omega), key _ hL]

/-- The symmetry `r ↔ s` of `binomialTripleSum`. -/
theorem binomialTripleSum_comm (α β γ : ℝ) (m n : ℤ) :
    binomialTripleSum α β γ m n = binomialTripleSum α γ β n m := by
  rw [binomialTripleSum_eq_sum_range α β γ (L := m.toNat + n.toNat + 1) (by omega),
    binomialTripleSum_eq_sum_range α γ β (L := m.toNat + n.toNat + 1) (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Termwise nonnegativity when `(1 - r s)` has a nonpositive exponent. -/
theorem binomialTripleSum_nonneg_of_le {α β γ : ℝ} (hα : α ≤ -1) (hβ : -1 ≤ β) (hγ : -1 ≤ γ)
    (m n : ℤ) : 0 ≤ binomialTripleSum α β γ m n :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (multisetCoeff_nonneg hβ _)
    (multisetCoeff_nonneg hγ _)) (multisetCoeff_nonneg (by linarith) _)

/-- Multiplication by `1 - r` lowers `β` by one. -/
theorem binomialTripleSum_sub_one_left (α β γ : ℝ) (m n : ℤ) :
    binomialTripleSum α (β - 1) γ m n =
      binomialTripleSum α β γ m n - binomialTripleSum α β γ (m - 1) n := by
  set L := m.toNat + n.toNat + 1
  rw [binomialTripleSum_eq_sum_range _ _ _ (L := L) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L) (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [multisetCoeff_sub_one, show m - k - 1 = m - 1 - k by ring]
  ring

/-- Multiplication by `1 - s` lowers `γ` by one. -/
theorem binomialTripleSum_sub_one_right (α β γ : ℝ) (m n : ℤ) :
    binomialTripleSum α β (γ - 1) m n =
      binomialTripleSum α β γ m n - binomialTripleSum α β γ m (n - 1) := by
  rw [binomialTripleSum_comm, binomialTripleSum_sub_one_left, binomialTripleSum_comm,
    binomialTripleSum_comm α γ β]

/-- Multiplication by `1 - r s` raises `α` by one. -/
theorem binomialTripleSum_succ_param (α β γ : ℝ) (m n : ℤ) :
    binomialTripleSum α β γ m n =
      binomialTripleSum (α - 1) β γ m n - binomialTripleSum (α - 1) β γ (m - 1) (n - 1) := by
  set L := m.toNat + n.toNat + 1
  rw [binomialTripleSum_eq_sum_range _ _ _ (L := L + 1) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L + 1) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L) (by omega)]
  have hc (k : ℕ) : multisetCoeff (-α - 2) k =
      multisetCoeff (-(α - 1) - 2) k - multisetCoeff (-(α - 1) - 2) (k - 1) := by
    rw [← multisetCoeff_sub_one]
    congr 1
    ring
  simp_rw [hc, mul_sub, Finset.sum_sub_distrib]
  rw [sub_right_inj, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_sub, multisetCoeff_of_neg _ (show (-1 : ℤ) < 0 by norm_num),
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [show m - (k + 1) = m - 1 - k by ring, show n - (k + 1) = n - 1 - k by ring,
    show (k : ℤ) + 1 - 1 = k by ring]

/-- Differentiation in `s`: the coefficient identity of
`∂ₛ[(1 - s)^(-γ-1) (1 - r s)^(α+1)]`. -/
theorem succ_mul_binomialTripleSum (α β γ : ℝ) (m n : ℤ) :
    ((n : ℝ) + 1) * binomialTripleSum α β γ m (n + 1) =
      (γ + 1) * binomialTripleSum α β (γ + 1) m n -
        (α + 1) * binomialTripleSum (α - 1) β γ (m - 1) n := by
  set L := m.toNat + n.toNat + 2
  rw [binomialTripleSum_eq_sum_range _ _ _ (L := L + 1) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L + 1) (by omega),
    binomialTripleSum_eq_sum_range _ _ _ (L := L) (by omega), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  have hterm (k : ℕ) : ((n : ℝ) + 1) * (multisetCoeff β (m - k) *
      multisetCoeff γ (n + 1 - k) * multisetCoeff (-α - 2) k) =
      (γ + 1) * (multisetCoeff β (m - k) * multisetCoeff (γ + 1) (n - k) *
        multisetCoeff (-α - 2) k) + multisetCoeff β (m - k) * multisetCoeff γ (n + 1 - k) *
          ((k : ℝ) * multisetCoeff (-α - 2) k) := by
    have h := succ_mul_multisetCoeff γ (n - k)
    rw [show n - k + 1 = n + 1 - k by ring] at h
    push_cast at h
    linear_combination (multisetCoeff β (m - k) * multisetCoeff (-α - 2) k) * h
  have h2 : ∑ k ∈ range (L + 1), multisetCoeff β (m - k) * multisetCoeff γ (n + 1 - k) *
      ((k : ℝ) * multisetCoeff (-α - 2) k) = -∑ k ∈ range L, (α + 1) *
        (multisetCoeff β (m - 1 - k) * multisetCoeff γ (n - k) *
          multisetCoeff (-(α - 1) - 2) k) := by
    rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := succ_mul_multisetCoeff (-α - 2) k
    push_cast at h ⊢
    rw [h, show m - (k + 1) = m - 1 - k by ring, show n + 1 - (k + 1) = n - k by ring,
      show -α - 2 + 1 = -(α - 1) - 2 by ring]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [h2]
  ring

/-- The positivity-preserving recurrence in `s`:
`(n + 1) T(α, β, γ; m, n + 1) = (γ + 1) T(α - 1, β - 1, γ + 1; m, n) +
(γ - α) T(α - 1, β, γ; m - 1, n)`. -/
theorem succ_mul_binomialTripleSum_eq_add (α β γ : ℝ) (m n : ℤ) :
    ((n : ℝ) + 1) * binomialTripleSum α β γ m (n + 1) =
      (γ + 1) * binomialTripleSum (α - 1) (β - 1) (γ + 1) m n +
        (γ - α) * binomialTripleSum (α - 1) β γ (m - 1) n := by
  have h0 := succ_mul_binomialTripleSum α β γ m n
  have h4 := binomialTripleSum_succ_param α β (γ + 1) m n
  have h3 := binomialTripleSum_sub_one_right (α - 1) β (γ + 1) (m - 1) n
  have h2 := binomialTripleSum_sub_one_left (α - 1) β (γ + 1) m n
  rw [add_sub_cancel_right] at h3
  rw [h0, h4, h3, h2]
  ring

/-- The mirror recurrence in `r`. -/
theorem succ_mul_binomialTripleSum_eq_add' (α β γ : ℝ) (m n : ℤ) :
    ((m : ℝ) + 1) * binomialTripleSum α β γ (m + 1) n =
      (β + 1) * binomialTripleSum (α - 1) (β + 1) (γ - 1) m n +
        (β - α) * binomialTripleSum (α - 1) β γ m (n - 1) := by
  rw [binomialTripleSum_comm, succ_mul_binomialTripleSum_eq_add, binomialTripleSum_comm,
    binomialTripleSum_comm (α - 1) γ β]

/-- The row `m = 0` of `binomialTripleSum`. -/
theorem binomialTripleSum_zero_left (α β γ : ℝ) (n : ℕ) :
    binomialTripleSum α β γ 0 n = multisetCoeff γ n := by
  simp [binomialTripleSum, multisetCoeff]

/-- The column `n = 0` of `binomialTripleSum`. -/
theorem binomialTripleSum_zero_right (α β γ : ℝ) (m : ℕ) :
    binomialTripleSum α β γ m 0 = multisetCoeff β m := by
  rw [binomialTripleSum_comm, binomialTripleSum_zero_left]

/-- Nonnegativity when `(1 - r s)` has an exponent at most `1`, from the mirror recurrence and
termwise nonnegativity. -/
theorem binomialTripleSum_nonneg_of_nonpos {α β γ : ℝ} (hα : α ≤ 0) (hαβ : α ≤ β)
    (hβ : -1 ≤ β) (hγ : 0 ≤ γ) (m n : ℕ) : 0 ≤ binomialTripleSum α β γ m n := by
  rcases m with _ | m
  · rw [Nat.cast_zero, binomialTripleSum_zero_left]
    exact multisetCoeff_nonneg (by linarith) _
  have h := succ_mul_binomialTripleSum_eq_add' α β γ m n
  push_cast at h
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine nonneg_of_mul_nonneg_right ?_ hpos
  push_cast
  rw [h]
  exact add_nonneg (mul_nonneg (by linarith) (binomialTripleSum_nonneg_of_le (by linarith)
    (by linarith) (by linarith) _ _)) (mul_nonneg (by linarith)
    (binomialTripleSum_nonneg_of_le (by linarith) hβ (by linarith) _ _))

/-- Nonnegativity of `binomialTripleSum` for `0 ≤ α ≤ min(β, γ)`, by induction on `⌈α⌉`
with the recurrence `succ_mul_binomialTripleSum_eq_add`. -/
theorem binomialTripleSum_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hαγ : α ≤ γ)
    (m n : ℕ) : 0 ≤ binomialTripleSum α β γ m n := by
  obtain ⟨K, hK⟩ := exists_nat_ge α
  induction K generalizing α β γ m n with
  | zero =>
    exact binomialTripleSum_nonneg_of_nonpos (by exact_mod_cast hK) hαβ (by linarith)
      (by linarith) m n
  | succ K ih =>
    rcases n with _ | n
    · rw [Nat.cast_zero, binomialTripleSum_zero_right]
      exact multisetCoeff_nonneg (by linarith) _
    rcases m with _ | m
    · rw [Nat.cast_zero, binomialTripleSum_zero_left]
      exact multisetCoeff_nonneg (by linarith) _
    have h := succ_mul_binomialTripleSum_eq_add α β γ (m + 1 : ℕ) n
    push_cast at h
    rw [add_sub_cancel_right] at h
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine nonneg_of_mul_nonneg_right ?_ hpos
    have hK' : α - 1 ≤ K := by push_cast at hK; linarith
    have h1 : 0 ≤ binomialTripleSum (α - 1) (β - 1) (γ + 1) (m + 1 : ℕ) n := by
      rcases le_or_gt 0 (α - 1) with ha | ha
      · exact ih ha (by linarith) (by linarith) _ _ hK'
      · exact binomialTripleSum_nonneg_of_nonpos ha.le (by linarith) (by linarith)
          (by linarith) _ _
    have h2 : 0 ≤ binomialTripleSum (α - 1) β γ m n := by
      rcases le_or_gt 0 (α - 1) with ha | ha
      · exact ih ha (by linarith) (by linarith) _ _ hK'
      · exact binomialTripleSum_nonneg_of_nonpos ha.le (by linarith) (by linarith)
          (by linarith) _ _
    push_cast at h1 ⊢
    rw [h]
    exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (by linarith) h2)

end BinomialTriple

/-- The polynomial-binomial coefficient inequality underlying Laguerre positivity.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.2.1, p. 363. -/
theorem sum_binomial_triple_nonneg {α β γ : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hαγ : α ≤ γ) (m n : ℕ) :
    0 ≤ ∑ k ∈ range (min m n + 1),
      Ring.choose ((m - k : ℕ) + β) (m - k) *
        Ring.choose ((n - k : ℕ) + γ) (n - k) * Ring.choose ((k : ℝ) - α - 2) k := by
  convert binomialTripleSum_nonneg hα hαβ hαγ m n using 1
  rw [binomialTripleSum_eq_sum_range α β γ (L := min m n + 1) (by simp)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := by simp only [Finset.mem_range] at hk; omega
  have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
  rw [show (m : ℤ) - k = ((m - k : ℕ) : ℤ) by push_cast [hkm]; ring,
    show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by push_cast [hkn]; ring,
    multisetCoeff_eq_choose, multisetCoeff_eq_choose, multisetCoeff_eq_choose,
    show (k : ℝ) + (-α - 2) = k - α - 2 by ring]

/-- Nonnegativity of the Laguerre triple product with decay three.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.2.2, p. 364. -/
theorem laguerreTripleIntegral_three_nonneg {α : ℝ} (hα : -1 / 2 ≤ α)
    (k m n : ℕ) : 0 ≤ laguerreTripleIntegral α 3 k m n := by
  sorry

/-- Strict positivity of the Laguerre triple product with decay three for nonnegative
parameter. Andrews–Askey–Roy, *Special Functions*, Theorem 7.2.2, p. 364. -/
theorem laguerreTripleIntegral_three_pos {α : ℝ} (hα : 0 ≤ α)
    (k m n : ℕ) : 0 < laguerreTripleIntegral α 3 k m n := by
  sorry

section DampedLaguerre

open Polynomial

/-- `L_k^{(α)}(0) = (α + 1)_k / k!` is positive for `α > -1`. -/
theorem eval_zero_laguerreRealPolynomial_pos {α : ℝ} (hα : -1 < α) (k : ℕ) :
    0 < (laguerreRealPolynomial α k).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, laguerreRealPolynomial_coeff, laguerreCoeffR_def]
  simp only [show 0 < k + 1 by omega, ↓reduceIte, ascPochhammer_zero, eval_one,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact div_pos (ascPochhammer_pos k _ (by linarith)) (by positivity)

/-- The Laguerre multiplication formula (DLMF 18.18.12) for the real Laguerre polynomials. -/
theorem eval_mul_laguerreRealPolynomial {α : ℝ} (hα : -1 < α) (lam u : ℝ) (m : ℕ) :
    (laguerreRealPolynomial α m).eval (lam * u) = ∑ k ∈ range (m + 1),
      (laguerreRealPolynomial α m).eval 0 * (m.choose k * lam ^ k * (1 - lam) ^ (m - k) /
        (laguerreRealPolynomial α k).eval 0) * (laguerreRealPolynomial α k).eval u := by
  have h := laguerrePolynomialL_multiplication (α := (α : ℂ)) (by simpa using hα) lam u m
  have h0 (k : ℕ) : laguerrePolynomialL (α : ℂ) k 0 =
      (((laguerreRealPolynomial α k).eval 0 : ℝ) : ℂ) := by
    rw [eval_laguerreRealPolynomial]; simp
  simp only [h0, ← eval_laguerreRealPolynomial] at h
  rw [div_eq_iff (by exact_mod_cast (eval_zero_laguerreRealPolynomial_pos hα m).ne'),
    Finset.sum_mul] at h
  apply Complex.ofReal_injective
  push_cast
  rw [eval_laguerreRealPolynomial, show (((lam * u : ℝ)) : ℂ) = (lam : ℂ) * u by push_cast; rfl, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- For `0 < λ < 1` the Laguerre polynomials at `λ x` have a positive Laguerre-orthogonal
inner product. -/
theorem integral_laguerreRealPolynomial_comp_mul_pos {α : ℝ} (hα : -1 < α) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1) (m n : ℕ) :
    0 < ∫ u, (laguerreRealPolynomial α m).eval (lam * u) *
      (laguerreRealPolynomial α n).eval (lam * u) ∂laguerreMeasure α := by
  set P := laguerreRealPolynomial α
  have h := laguerre_isOrthogonalPolynomials hα
  set a : ℕ → ℕ → ℝ := fun m k => (P m).eval 0 * (m.choose k * lam ^ k * (1 - lam) ^ (m - k) /
    (P k).eval 0)
  have ha (m k : ℕ) : 0 ≤ a m k := by
    have := eval_zero_laguerreRealPolynomial_pos hα m
    have := eval_zero_laguerreRealPolynomial_pos hα k
    have : 0 ≤ 1 - lam := by linarith
    positivity
  have ha0 (m : ℕ) : 0 < a m 0 := by
    have := eval_zero_laguerreRealPolynomial_pos hα m
    have := eval_zero_laguerreRealPolynomial_pos hα 0
    have : 0 < 1 - lam := by linarith
    simp only [a, Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    positivity
  have hexp (m : ℕ) (u : ℝ) : (P m).eval (lam * u) = ∑ k ∈ range (m + 1), a m k * (P k).eval u :=
    eval_mul_laguerreRealPolynomial hα lam u m
  simp_rw [hexp, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => by
    simpa only [mul_mul_mul_comm] using (h.integrable_mul (P k) (P l)).const_mul (a m k * a n l)]
  have hkl (k l : ℕ) : (∫ u, a m k * (P k).eval u * (a n l * (P l).eval u) ∂laguerreMeasure α) =
      a m k * a n l * ∫ u, (P k).eval u * (P l).eval u ∂laguerreMeasure α := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring
  have hint (k l : ℕ) : Integrable (fun u => a m k * (P k).eval u * (a n l * (P l).eval u))
      (laguerreMeasure α) := by
    simpa only [mul_mul_mul_comm] using (h.integrable_mul (P k) (P l)).const_mul (a m k * a n l)
  have hinner (k : ℕ) : (∫ u, ∑ l ∈ range (n + 1), a m k * (P k).eval u *
      (a n l * (P l).eval u) ∂laguerreMeasure α) =
      if k ∈ range (n + 1) then a m k * a n k * ∫ u, (P k).eval u ^ 2 ∂laguerreMeasure α
      else 0 := by
    rw [integral_finsetSum _ fun l _ => hint k l]
    simp_rw [hkl]
    split_ifs with hk
    · rw [Finset.sum_eq_single_of_mem k hk fun l _ hlk => by rw [h.2.2.2 k l (Ne.symm hlk),
        mul_zero]]
      simp only [sq]
    · exact Finset.sum_eq_zero fun l hl => by
        rw [h.2.2.2 k l (fun hkl' => hk (hkl' ▸ hl)), mul_zero]
  simp_rw [hinner]
  refine Finset.sum_pos' (fun k _ => ?_) ⟨0, by simp, ?_⟩
  · split_ifs
    · exact mul_nonneg (mul_nonneg (ha m k) (ha n k)) (h.2.2.1 k).le
    · exact le_rfl
  · simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
    exact mul_pos (mul_pos (ha0 m) (ha0 n)) (h.2.2.1 0)

end DampedLaguerre

/-- Every Laguerre coefficient of an exponentially damped Laguerre polynomial is positive.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.2.3, p. 365. -/
theorem integral_damped_laguerre_mul_pos {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε)
    (m n : ℕ) :
    0 < ∫ x : ℝ in Set.Ioi 0, x ^ α * Real.exp (-(1 + ε) * x) *
      (laguerrePolynomialL α m x).re * (laguerrePolynomialL α n x).re := by
  set P := laguerreRealPolynomial α
  set p : ℝ := 1 + ε
  have hp : 0 < p := by positivity
  have hre (k : ℕ) (x : ℝ) : (laguerrePolynomialL α k x).re = (P k).eval x := by
    rw [← eval_laguerreRealPolynomial, Complex.ofReal_re]
  set g : ℝ → ℝ := fun u => (u / p) ^ α * Real.exp (-u) * (P m).eval (p⁻¹ * u) *
    (P n).eval (p⁻¹ * u)
  have hsub := integral_comp_mul_left_Ioi g 0 hp
  rw [mul_zero] at hsub
  have hlhs : (∫ x : ℝ in Set.Ioi 0, x ^ α * Real.exp (-(1 + ε) * x) *
      (laguerrePolynomialL α m x).re * (laguerrePolynomialL α n x).re) =
      ∫ x in Set.Ioi 0, g (p * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [g, hre]
    rw [mul_div_cancel_left₀ _ hp.ne', ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, neg_mul]
  have hw : Measurable (laguerreWeight α) := by unfold laguerreWeight; fun_prop
  have hrhs : (∫ x in Set.Ioi 0, g x) = (p ^ α)⁻¹ * ∫ u, (P m).eval (p⁻¹ * u) *
      (P n).eval (p⁻¹ * u) ∂laguerreMeasure α := by
    rw [laguerreMeasure, integral_weightMeasure measurableSet_Ioi hw
      (fun x hx => (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [g, laguerreWeight]
    rw [Real.div_rpow (le_of_lt hu) hp.le]
    field_simp
  rw [hlhs, hsub, hrhs, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hp) (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hp _))
    (integral_laguerreRealPolynomial_comp_mul_pos hα (inv_pos.mpr hp)
      (inv_lt_one_of_one_lt₀ (by linarith)) m n))

/-- Sarmanov's characterization: coefficients of a nonnegative Laguerre product kernel
are moments of a finite measure on `[0,1]`. Andrews–Askey–Roy, *Special Functions*,
Theorem 7.2.5, pp. 366–367. Absolute local uniform
convergence specifies an ordinary function kernel, rather than a distribution. -/
theorem exists_measure_moments_of_laguerre_kernel_nonneg {α : ℝ} (hα : -1 < α)
    (a : ℕ → ℝ)
    (hsum : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Summable (fun n =>
      a n * (laguerrePolynomialL α n x).re * (laguerrePolynomialL α n y).re /
        (laguerrePolynomialL α n 0).re))
    (huniform : TendstoLocallyUniformlyOn
      (fun N (xy : ℝ × ℝ) => ∑ n ∈ range N,
        |a n * (laguerrePolynomialL α n xy.1).re * (laguerrePolynomialL α n xy.2).re /
          (laguerrePolynomialL α n 0).re|)
      (fun xy => ∑' n, |a n * (laguerrePolynomialL α n xy.1).re *
        (laguerrePolynomialL α n xy.2).re / (laguerrePolynomialL α n 0).re|)
      atTop {xy : ℝ × ℝ | 0 ≤ xy.1 ∧ 0 ≤ xy.2})
    (hpositive : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      0 ≤ ∑' n, a n * (laguerrePolynomialL α n x).re *
        (laguerrePolynomialL α n y).re / (laguerrePolynomialL α n 0).re) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, a n = ∫ r : ℝ, r ^ n ∂ρ := by
  sorry

/-- The sharp lower-parameter threshold for triple Laguerre positivity with decay two.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.2.6, p. 368. -/
theorem laguerreTripleIntegral_two_nonneg {α : ℝ}
    (hα : (-5 + Real.sqrt 17) / 2 ≤ α) (k m n : ℕ) :
    0 ≤ laguerreTripleIntegral α 2 k m n ∧
      (laguerreTripleIntegral α 2 k m n = 0 ↔
        α = (-5 + Real.sqrt 17) / 2 ∧ k = 1 ∧ m = 1 ∧ n = 1) := by
  sorry

/-- Koornwinder's scaled Laguerre positivity integral.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.2.7, p. 370. -/
theorem integral_laguerre_scaled_triple_nonneg {α a b : ℝ}
    (hα : 0 ≤ α) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (k m n : ℕ) :
    0 ≤ ∫ x : ℝ in Set.Ioi 0, x ^ α * Real.exp (-x) *
      (laguerrePolynomialL α k (a * x)).re * (laguerrePolynomialL α m (b * x)).re *
      (laguerrePolynomialL α n x).re := by
  sorry

/-- Positive normalized Gegenbauer partial sums.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.4.1, p. 381. -/
theorem sum_normalized_gegenbauer_pos {ν θ : ℝ} (hν : 1 / 2 ≤ ν)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi) (n : ℕ) :
    0 < ∑ k ∈ range (n + 1),
      (ultrasphericalPolynomial ν k (Real.cos θ)).re /
        (ultrasphericalPolynomial ν k 1).re := by
  sorry

/-- Askey–Gasper positivity in the Jacobi form used by the de Branges application.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.4.2, p. 382. -/
theorem sum_jacobi_zero_second_parameter_pos {α x : ℝ} (hα : -1 < α)
    (hx : -1 < x) (hx1 : x ≤ 1) (n : ℕ) :
    0 < ∑ k ∈ range (n + 1), (jacobiPolynomialP α 0 k x).re := by
  sorry

/-- Increasing equal Jacobi parameters converts a nonzero nonnegative polynomial sum
to a strictly positive sum in the open interval.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.5.2, p. 385. -/
theorem sum_normalized_jacobi_pos_of_parameter_lt {α β : ℝ}
    (hα : -1 < α) (hαβ : α < β) (n : ℕ) (a : ℕ → ℝ)
    (hne : ∃ k ≤ n, a k ≠ 0)
    (hpositive : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
      0 ≤ ∑ k ∈ range (n + 1), a k * (jacobiPolynomialP α α k x).re /
        (jacobiPolynomialP α α k 1).re)
    {y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    0 < ∑ k ∈ range (n + 1), a k * (jacobiPolynomialP β β k y).re /
      (jacobiPolynomialP β β k 1).re := by
  sorry

section Cesaro

open PowerSeries
open scoped PowerSeries

/-- The coefficients of `(1 - X) F` above the constant term. -/
private theorem coeff_one_sub_X_mul (F : ℝ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * F) = coeff (n + 1) F - coeff n F := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]

/-- The constant coefficient of `(1 - X) F`. -/
private theorem coeff_zero_one_sub_X_mul (F : ℝ⟦X⟧) : coeff 0 ((1 - X) * F) = coeff 0 F := by
  simp [sub_mul]

/-- The coefficients of `(1 - a X + X²) F` from degree two on. -/
private theorem coeff_quad_mul (a : ℝ) (F : ℝ⟦X⟧) (n : ℕ) :
    coeff (n + 2) ((1 - C a * X + X ^ 2) * F) =
      coeff (n + 2) F - a * coeff (n + 1) F + coeff n F := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]

/-- The linear coefficient of `(1 - a X + X²) F`. -/
private theorem coeff_one_quad_mul (a : ℝ) (F : ℝ⟦X⟧) :
    coeff 1 ((1 - C a * X + X ^ 2) * F) = coeff 1 F - a * coeff 0 F := by
  rw [add_mul, sub_mul, one_mul, mul_assoc, pow_two, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, add_zero]

/-- The constant coefficient of `(1 - a X + X²) F`. -/
private theorem coeff_zero_quad_mul (a : ℝ) (F : ℝ⟦X⟧) :
    coeff 0 ((1 - C a * X + X ^ 2) * F) = coeff 0 F := by
  simp [add_mul, sub_mul, pow_two, mul_assoc]

/-- The cosine sequence satisfies the Chebyshev recurrence. -/
theorem cos_succ_succ_mul (θ : ℝ) (n : ℕ) :
    Real.cos ((n + 2 : ℕ) * θ) = 2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) -
      Real.cos (n * θ) := by
  have h1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
  have h2 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring


/-- The coefficient `(a)_k / k!` of `(1 - X)^(-a)`. -/
noncomputable def binomSeriesCoeff (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / (k.factorial : ℝ)

/-- The constant coefficient `(a)_0 / 0! = 1`. -/
theorem binomSeriesCoeff_zero (a : ℝ) : binomSeriesCoeff a 0 = 1 := by
  simp [binomSeriesCoeff]

/-- Pascal's rule for `(a)_k / k!`. -/
theorem binomSeriesCoeff_succ_sub (a : ℝ) (k : ℕ) :
    binomSeriesCoeff (a + 1) (k + 1) - binomSeriesCoeff (a + 1) k = binomSeriesCoeff a (k + 1) := by
  have h1 : (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
  simp only [binomSeriesCoeff]
  rw [h1, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The absorption rule `(k + 1) (a)_{k+1}/(k+1)! = (a + k) (a)_k / k!`. -/
theorem succ_mul_binomSeriesCoeff (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * binomSeriesCoeff a (k + 1) = (a + k) * binomSeriesCoeff a k := by
  simp only [binomSeriesCoeff]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(1 - X) · mk (a+1)-coefficients = mk a-coefficients`. -/
private theorem one_sub_X_mul_binomSeries (a : ℝ) :
    (1 - X) * mk (binomSeriesCoeff (a + 1)) = mk (binomSeriesCoeff a) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_one_sub_X_mul]; simp [binomSeriesCoeff_zero]
  · rw [coeff_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, binomSeriesCoeff_succ_sub]

/-- Coefficients of a product of power series with nonnegative coefficients are nonnegative. -/
private theorem coeff_mul_nonneg {F G : ℝ⟦X⟧} (hF : ∀ n, 0 ≤ coeff n F) (hG : ∀ n, 0 ≤ coeff n G)
    (n : ℕ) : 0 ≤ coeff n (F * G) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hF _) (hG _)

/-- The Fejér sums `|∑_{j ≤ n} e^{ijθ}|²`. -/
noncomputable def fejerSum (θ : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range (n + 1), Real.cos (j * θ)) ^ 2 + (∑ j ∈ range (n + 1), Real.sin (j * θ)) ^ 2

/-- The Dirichlet sums `2 ∑_{k ≤ n} cos kθ - 1`. -/
noncomputable def dirichletSum (θ : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ k ∈ range (n + 1), Real.cos (k * θ) - 1

/-- Consecutive Fejér sums differ by a Dirichlet sum. -/
theorem fejerSum_succ (θ : ℝ) (n : ℕ) :
    fejerSum θ (n + 1) = fejerSum θ n + dirichletSum θ (n + 1) := by
  have hrefl : ∑ j ∈ range (n + 1), Real.cos (((n + 1 : ℕ) - j : ℝ) * θ) =
      ∑ k ∈ range (n + 2), Real.cos (k * θ) - 1 := by
    rw [Finset.sum_range_succ' (fun k : ℕ => Real.cos (k * θ)), Nat.cast_zero, zero_mul,
      Real.cos_zero, add_sub_cancel_right, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    push_cast [Nat.cast_sub (by omega : j ≤ n)]
    ring
  have hcos (j : ℕ) : Real.cos (((n + 1 : ℕ) - j : ℝ) * θ) =
      Real.cos ((n + 1 : ℕ) * θ) * Real.cos (j * θ) +
        Real.sin ((n + 1 : ℕ) * θ) * Real.sin (j * θ) := by
    rw [sub_mul, Real.cos_sub]
  simp_rw [hcos, Finset.sum_add_distrib, ← Finset.mul_sum] at hrefl
  rw [Finset.sum_range_succ _ (n + 1)] at hrefl
  unfold fejerSum dirichletSum
  rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
  have hp := Real.cos_sq_add_sin_sq (((n + 1 : ℕ) : ℝ) * θ)
  linear_combination 2 * hrefl + hp

/-- The Fejér sums are nonnegative. -/
theorem fejerSum_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ fejerSum θ n := by
  unfold fejerSum; positivity

/-- The Fejér series times `(1 - X)² (1 - 2 cos θ X + X²)` is `1 - X²`. -/
private theorem fejer_series_mul (θ : ℝ) :
    (1 - X) ^ 2 * (1 - C (2 * Real.cos θ) * X + X ^ 2) * mk (fejerSum θ) = 1 - X ^ 2 := by
  have hA : (1 - X) * mk (fejerSum θ) = mk (dirichletSum θ) := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_one_sub_X_mul]
      simp [fejerSum, dirichletSum]
      norm_num
    · rw [coeff_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, fejerSum_succ]
      ring
  set c : ℕ → ℝ := fun k => if k = 0 then 1 else 2 * Real.cos (k * θ)
  have hD : (1 - X) * mk (dirichletSum θ) = mk c := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_one_sub_X_mul]
      simp [dirichletSum, c]
      norm_num
    · rw [coeff_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk]
      simp only [dirichletSum, c, Finset.sum_range_succ _ (n + 1)]
      simp
      ring
  have hc : (1 - C (2 * Real.cos θ) * X + X ^ 2) * mk c = 1 - X ^ 2 := by
    ext n
    rcases n with _ | _ | n
    · rw [coeff_zero_quad_mul]; simp [c]
    · rw [coeff_one_quad_mul]; simp [c, coeff_X_pow]
    · rw [coeff_quad_mul]
      simp only [coeff_mk, c, map_sub, coeff_one, coeff_X_pow]
      rcases n with _ | n
      · simp [Real.cos_two_mul]
        ring
      · simp only [show n + 1 + 2 ≠ 0 by omega, show n + 1 + 1 ≠ 0 by omega,
          show n + 1 ≠ 0 by omega, ↓reduceIte]
        have := cos_succ_succ_mul θ (n + 1)
        push_cast at this ⊢
        linear_combination 2 * this
  calc (1 - X) ^ 2 * (1 - C (2 * Real.cos θ) * X + X ^ 2) * mk (fejerSum θ) =
      (1 - C (2 * Real.cos θ) * X + X ^ 2) * ((1 - X) * ((1 - X) * mk (fejerSum θ))) := by ring
    _ = 1 - X ^ 2 := by rw [hA, hD, hc]

/-- The series of `2 + 2 cos((j+1)θ)`, the derivative of `-log((1-X)²(1-2cos θ X+X²))`. -/
private theorem logDeriv_series_mul (θ : ℝ) :
    (1 - X) * (1 - 2 * C (Real.cos θ) * X + X ^ 2) *
        mk (fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)) =
      2 * (1 - 2 * C (Real.cos θ) * X + X ^ 2) + 2 * ((C (Real.cos θ) - X) * (1 - X)) := by
  have hE : (1 - 2 * C (Real.cos θ) * X + X ^ 2 : ℝ⟦X⟧) = 1 - C (2 * Real.cos θ) * X + X ^ 2 := by
    rw [map_mul, map_ofNat]
  have h1 : (1 - X) * mk (fun _ : ℕ => (1 : ℝ)) = 1 := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_one_sub_X_mul]; simp
    · rw [coeff_one_sub_X_mul]; simp
  have h2 : (1 - C (2 * Real.cos θ) * X + X ^ 2) * mk (fun j : ℕ => Real.cos ((j + 1 : ℕ) * θ)) =
      C (Real.cos θ) - X := by
    ext n
    rcases n with _ | _ | n
    · rw [coeff_zero_quad_mul]; simp
    · rw [coeff_one_quad_mul]; simp
      rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.cos_two_mul]; ring
    · rw [coeff_quad_mul]
      simp only [coeff_mk, map_sub, coeff_C, coeff_X, show n + 2 ≠ 0 by omega,
        show n + 2 ≠ 1 by omega, ↓reduceIte, sub_zero]
      have := cos_succ_succ_mul θ (n + 1)
      push_cast at this ⊢
      rw [show (n : ℝ) + 2 + 1 = n + 1 + 2 by ring]
      linear_combination this
  have hmk : mk (fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)) =
      2 * mk (fun _ : ℕ => (1 : ℝ)) + 2 * mk (fun j : ℕ => Real.cos ((j + 1 : ℕ) * θ)) := by
    ext n
    simp only [coeff_mk, map_add]
    rw [show (2 : ℝ⟦X⟧) = C 2 by rw [map_ofNat], coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk]
    ring
  rw [hE, hmk]
  linear_combination (2 * (1 - C (2 * Real.cos θ) * X + X ^ 2)) * h1 + (2 * (1 - X)) * h2

/-- The Gegenbauer recurrence as a differential equation for the generating series:
`(1 - 2xX + X²) Q' = 2ν (x - X) Q`. -/
private theorem gegenbauer_series_deriv {ν x : ℝ} (Cg : ℕ → ℝ) (h0 : Cg 0 = 1)
    (h1 : Cg 1 = 2 * ν * x)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * x * Cg (n + 1) - (n + 2 * ν) * Cg n) :
    (1 - 2 * C x * X + X ^ 2) * d⁄dX (mk Cg) = 2 * C ν * ((C x - X) * mk Cg) := by
  have hlin (m : ℕ) : coeff (m + 1) ((C x - X) * mk Cg) = x * Cg (m + 1) - Cg m := by
    rw [sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk]
  have hlin0 : coeff 0 ((C x - X) * mk Cg) = x * Cg 0 := by
    rw [sub_mul, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_mk, sub_zero]
  rw [show (2 : ℝ⟦X⟧) * C x = C (2 * x) by rw [map_mul, map_ofNat],
    show (2 : ℝ⟦X⟧) * C ν = C (2 * ν) by rw [map_mul, map_ofNat]]
  ext m
  rw [coeff_C_mul]
  rcases m with _ | _ | m
  · rw [coeff_zero_quad_mul, coeff_derivative, hlin0, coeff_mk, h1, h0]
    ring
  · rw [coeff_one_quad_mul, coeff_derivative, coeff_derivative, hlin, coeff_mk, coeff_mk]
    have := hrec 0
    push_cast at this ⊢
    linear_combination this
  · rw [coeff_quad_mul, coeff_derivative, coeff_derivative, coeff_derivative, hlin, coeff_mk,
      coeff_mk, coeff_mk]
    have := hrec (m + 1)
    push_cast at this ⊢
    linear_combination this

/-- The binomial series `(1 - X)^(-a)` satisfies `(1 - X) P' = a P`. -/
private theorem binomSeries_deriv (a : ℝ) :
    (1 - X) * d⁄dX (mk (binomSeriesCoeff a)) = C a * mk (binomSeriesCoeff a) := by
  ext m
  rw [coeff_C_mul]
  rcases m with _ | m
  · rw [coeff_zero_one_sub_X_mul, coeff_derivative, coeff_mk, coeff_mk]
    have := succ_mul_binomSeriesCoeff a 0
    simp only [zero_add, Nat.cast_zero, add_zero, one_mul] at this ⊢
    linarith
  · rw [coeff_one_sub_X_mul, coeff_derivative, coeff_derivative]
    simp only [coeff_mk]
    have h1 := succ_mul_binomSeriesCoeff a (m + 1)
    push_cast at h1 ⊢
    linear_combination h1

/-- AAR Lemma 7.6.3 in coefficient form: `(1 - X)^(-2ν) Σ C_k X^k` has nonnegative coefficients,
because it satisfies `F' = ν S F` with `S = Σ (2 + 2 cos((j+1)θ)) X^j`. -/
private theorem coeff_binomSeries_mul_gegenbauer_nonneg {ν θ : ℝ} (hν : 0 < ν) (Cg : ℕ → ℝ)
    (h0 : Cg 0 = 1) (h1 : Cg 1 = 2 * ν * Real.cos θ)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * Real.cos θ * Cg (n + 1) - (n + 2 * ν) * Cg n) (m : ℕ) :
    0 ≤ coeff m (mk (binomSeriesCoeff (2 * ν)) * mk Cg) := by
  set E : ℝ⟦X⟧ := 1 - 2 * C (Real.cos θ) * X + X ^ 2
  set S : ℝ⟦X⟧ := mk fun j : ℕ => 2 + 2 * Real.cos ((j + 1 : ℕ) * θ)
  set F : ℝ⟦X⟧ := mk (binomSeriesCoeff (2 * ν)) * mk Cg
  have hQ := gegenbauer_series_deriv Cg h0 h1 hrec
  have hP0 := binomSeries_deriv (2 * ν)
  rw [map_mul, map_ofNat] at hP0
  have hS : (1 - X) * E * S = 2 * E + 2 * ((C (Real.cos θ) - X) * (1 - X)) :=
    logDeriv_series_mul θ
  have hD : (1 - X) * E ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [E] at this
  have hF' : d⁄dX F = C ν * (S * F) := by
    refine mul_left_cancel₀ hD ?_
    simp only [F, Derivation.leibniz, smul_eq_mul]
    linear_combination (E * mk Cg) * hP0 + ((1 - X) * mk (binomSeriesCoeff (2 * ν))) * hQ -
      (C ν * mk (binomSeriesCoeff (2 * ν)) * mk Cg) * hS
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [F, coeff_mul, h0, binomSeriesCoeff_zero]
    · have hc := congrArg (coeff m) hF'
      rw [coeff_derivative, coeff_C_mul, coeff_mul m S F] at hc
      have hs : 0 ≤ ∑ p ∈ Finset.antidiagonal m, coeff p.1 S * coeff p.2 F :=
        Finset.sum_nonneg fun p hp => by
          have hp2 : p.2 < m + 1 := by
            have := Finset.mem_antidiagonal.mp hp; omega
          refine mul_nonneg ?_ (ih _ hp2)
          simp only [S, coeff_mk]
          nlinarith [Real.neg_one_le_cos (((p.1 + 1 : ℕ) : ℝ) * θ)]
      nlinarith [mul_nonneg hν.le hs, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The series of `(k + ν)/ν · C_k` is `(1 - X²)/(1 - 2xX + X²)` times that of `C_k`. -/
private theorem gegenbauer_weighted_series {ν x : ℝ} (hν : 0 < ν) (Cg : ℕ → ℝ) (h0 : Cg 0 = 1)
    (h1 : Cg 1 = 2 * ν * x)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * x * Cg (n + 1) - (n + 2 * ν) * Cg n) :
    (1 - 2 * C x * X + X ^ 2) * mk (fun k => ((k : ℝ) + ν) / ν * Cg k) =
      (1 - X ^ 2) * mk Cg := by
  have hsq (F : ℝ⟦X⟧) : (1 - X ^ 2) * F = F - X * (X * F) := by ring
  rw [show (2 : ℝ⟦X⟧) * C x = C (2 * x) by rw [map_mul, map_ofNat], hsq]
  ext m
  rcases m with _ | _ | m
  · rw [coeff_zero_quad_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_mk, coeff_mk, h0]
    field_simp
    ring
  · rw [coeff_one_quad_mul, map_sub, coeff_succ_X_mul, coeff_zero_X_mul, sub_zero, coeff_mk,
      coeff_mk, coeff_mk, h0, h1]
    field_simp
    ring
  · rw [coeff_quad_mul, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk,
      coeff_mk, coeff_mk, coeff_mk]
    have := hrec m
    field_simp
    push_cast at this ⊢
    linear_combination this

/-- An abstract form of AAR Theorem 7.6.1: for a sequence with the Gegenbauer initial values and
recurrence at `x = cos θ`, the `(C, 2ν+1)` means of `∑ (k+ν)/ν C_k` are nonnegative. -/
theorem cesaro_gegenbauer_sum_nonneg {ν θ : ℝ} (hν : 0 < ν) (Cg : ℕ → ℝ) (h0 : Cg 0 = 1)
    (h1 : Cg 1 = 2 * ν * Real.cos θ)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 2) * Cg (n + 2) =
      2 * (n + ν + 1) * Real.cos θ * Cg (n + 1) - (n + 2 * ν) * Cg n) (n : ℕ) :
    0 ≤ ∑ k ∈ range (n + 1),
      ((ascPochhammer ℝ (n - k)).eval (2 * ν + 2) / (n - k).factorial) *
        ((k + ν) / ν) * Cg k := by
  set E : ℝ⟦X⟧ := 1 - 2 * C (Real.cos θ) * X + X ^ 2
  set P2 : ℝ⟦X⟧ := mk (binomSeriesCoeff (2 * ν + 2))
  set W : ℝ⟦X⟧ := mk fun k => ((k : ℝ) + ν) / ν * Cg k
  set F : ℝ⟦X⟧ := mk (binomSeriesCoeff (2 * ν)) * mk Cg
  have hP2 : (1 - X) ^ 2 * P2 = mk (binomSeriesCoeff (2 * ν)) := by
    have h1 := one_sub_X_mul_binomSeries (2 * ν + 1)
    rw [show 2 * ν + 1 + 1 = 2 * ν + 2 by ring] at h1
    rw [pow_two, mul_assoc, h1, one_sub_X_mul_binomSeries]
  have hD2 : (1 - X) ^ 2 * E ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [E] at this
  have hG : P2 * W = mk (fejerSum θ) * F := by
    refine mul_left_cancel₀ hD2 ?_
    have hfe := fejer_series_mul θ
    rw [show C (2 * Real.cos θ) = 2 * C (Real.cos θ) by rw [map_mul, map_ofNat]] at hfe
    calc (1 - X) ^ 2 * E * (P2 * W) = ((1 - X) ^ 2 * P2) * (E * W) := by ring
      _ = (1 - X ^ 2) * F := by rw [hP2, gegenbauer_weighted_series hν Cg h0 h1 hrec]; ring
      _ = (1 - X) ^ 2 * E * (mk (fejerSum θ) * F) := by rw [← hfe]; ring
  have hcoeff := coeff_mul_nonneg (F := mk (fejerSum θ))
    (fun k => by rw [coeff_mk]; exact fejerSum_nonneg θ k)
    (coeff_binomSeries_mul_gegenbauer_nonneg hν Cg h0 h1 hrec) n
  rw [← hG, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i W * coeff j P2)] at hcoeff
  convert hcoeff using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [W, P2, coeff_mk, binomSeriesCoeff]
  ring

end Cesaro

/-- Positivity of the Cesàro mean of order `2ν+1` of the Gegenbauer reproducing kernel.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.6.1, p. 387. -/
theorem gegenbauer_cesaro_kernel_nonneg {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1) 1) (n : ℕ) :
    0 ≤ ∑ k ∈ range (n + 1),
      ((ascPochhammer ℝ (n - k)).eval (2 * ν + 2) / (n - k).factorial) *
        ((k + ν) / ν) * (ultrasphericalPolynomial ν k x).re := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have hν' : -1 / 2 < (ν : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  refine cesaro_gegenbauer_sum_nonneg (θ := Real.arccos x) hν
    (fun k => (ultrasphericalPolynomial ν k x).re) ?_ ?_ ?_ n
  · simp [ultrasphericalPolynomial_zero]
  · simp only [ultrasphericalPolynomial_one_eq hν', hcos]
    simp [Complex.mul_re]
  · intro m
    have h := congrArg Complex.re (ultrasphericalPolynomial_recurrence hν' m (x : ℂ))
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.add_im, Complex.mul_im, Complex.one_re, Complex.one_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h
    rw [hcos]
    linear_combination h

section DampedLaguerreFunction

open Polynomial

/-- The Laguerre measure has a finite exponential moment. -/
theorem integrable_exp_abs_laguerreMeasure {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : ℝ => Real.exp (1 / 2 * |x|)) (laguerreMeasure α) := by
  have hwpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < laguerreWeight α x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  rw [laguerreMeasure, integrable_weightMeasure_iff measurableSet_Ioi
    (by unfold laguerreWeight; fun_prop) fun x hx => (hwpos x hx).le]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos (b := 1 / 2)
    (by norm_num)).congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : (0 : ℝ) < x := hx
  simp only [laguerreWeight, Real.rpow_one, abs_of_pos hx, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The orthogonality relation of the real Laguerre polynomials against the weight on the ray. -/
theorem integral_laguerreRealPolynomial_mul_weight {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), (laguerreRealPolynomial α m).eval x *
      (laguerreRealPolynomial α n).eval x * laguerreWeight α x) =
      if m = n then ∫ x, (laguerreRealPolynomial α n).eval x ^ 2 ∂laguerreMeasure α else 0 := by
  have h := laguerre_isOrthogonalPolynomials hα
  have hw : Measurable (laguerreWeight α) := by unfold laguerreWeight; fun_prop
  have hwnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ laguerreWeight α x := fun x hx =>
    (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le
  have he : (∫ x in Set.Ioi (0 : ℝ), (laguerreRealPolynomial α m).eval x *
      (laguerreRealPolynomial α n).eval x * laguerreWeight α x) =
      ∫ x, (laguerreRealPolynomial α m).eval x * (laguerreRealPolynomial α n).eval x
        ∂laguerreMeasure α := by
    rw [laguerreMeasure, integral_weightMeasure measurableSet_Ioi hw hwnn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  rw [he]
  split_ifs with hmn
  · subst hmn
    simp only [sq]
  · exact h.2.2.2 m n hmn

end DampedLaguerreFunction

open Polynomial in
/-- Exponential damping turns nonnegative Laguerre coefficients of a nonzero weighted
`L²` function into strictly positive coefficients. Andrews–Askey–Roy,
*Special Functions*, Corollary 7.2.4, p. 366.
The weighted `L²` setting gives the convergent orthogonal expansion. -/
theorem integral_damped_laguerre_mul_function_pos {α ε : ℝ}
    (hα : -1 < α) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Set.Ioi 0)).withDensity
      (fun x : ℝ => ENNReal.ofReal (x ^ α * Real.exp (-x)))))
    (hne : ¬ f =ᵐ[((volume.restrict (Set.Ioi 0)).withDensity
      (fun x : ℝ => ENNReal.ofReal (x ^ α * Real.exp (-x))))] 0)
    (hcoeff : ∀ n : ℕ,
      0 ≤ ∫ x : ℝ in Set.Ioi 0,
        f x * (laguerrePolynomialL α n x).re * x ^ α * Real.exp (-x)) (n : ℕ) :
    0 < ∫ x : ℝ in Set.Ioi 0,
      Real.exp (-ε * x) * f x * (laguerrePolynomialL α n x).re * x ^ α * Real.exp (-x) := by
  set P := laguerreRealPolynomial α
  set w := laguerreWeight α
  have h := laguerre_isOrthogonalPolynomials hα
  set c : ℕ → ℝ := fun k => ∫ x, (P k).eval x ^ 2 ∂laguerreMeasure α
  have hc : ∀ k, 0 < c k := h.2.2.1
  have hw : Measurable w := by unfold w laguerreWeight; fun_prop
  have hwnn : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ w x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le)
  have horth : ∀ m k, (∫ x, (P m).eval x * (P k).eval x * w x ∂(volume.restrict (Set.Ioi 0))) =
      if m = k then c k else 0 := integral_laguerreRealPolynomial_mul_weight hα
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (w x)) :=
    ⟨1 / 2, by norm_num, integrable_exp_abs_laguerreMeasure hα⟩
  have hmem := fun k => TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) hexp P c k
  have hdeg : ∀ k, (P k).degree = (k : WithBot ℕ) := fun k => by
    rw [degree_eq_natDegree (laguerreRealPolynomial_ne_zero hα k),
      laguerreRealPolynomial_natDegree hα k]
  have hcomplete := TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ) P w c hdeg hc
    hexp hmem
  set ν := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (w x)
  obtain ⟨b, hbdef⟩ : ∃ b, b = TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℝ)
      (fun k x => (P k).eval x) w c hwnn hw.aemeasurable hc horth hmem hcomplete := ⟨_, rfl⟩
  have hb (k : ℕ) : ⇑(b k) =ᵐ[ν] fun x => (P k).eval x / Real.sqrt (c k) := by
    rw [hbdef, TauCeti.coe_hilbertBasisOfWeightedMeasure]
    exact TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ) _ w c hmem k
  have hwnn' : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ w x := fun x hx =>
    (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le
  have hν (φ : ℝ → ℝ) : ∫ x, φ x ∂ν = ∫ x in Set.Ioi 0, w x * φ x :=
    integral_weightMeasure measurableSet_Ioi hw hwnn' φ
  have hre (k : ℕ) (x : ℝ) : (laguerrePolynomialL α k x).re = (P k).eval x := by
    rw [← eval_laguerreRealPolynomial, Complex.ofReal_re]
  have hf' : MemLp f 2 ν := hf
  have hG : MemLp (fun x => Real.exp (-ε * x) * (P n).eval x) 2 ν := by
    refine (h.memLp_eval (P n)).mono (by fun_prop) ?_
    filter_upwards [ae_weightMeasure_mem measurableSet_Ioi w] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  set F := hf'.toLp f
  set G := hG.toLp _
  have hinner (u v : Lp ℝ 2 ν) : inner ℝ u v = ∫ x, u x * v x ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hFb (k : ℕ) : inner ℝ F (b k) = (Real.sqrt (c k))⁻¹ *
      ∫ x in Set.Ioi 0, f x * (laguerrePolynomialL α k x).re * x ^ α * Real.exp (-x) := by
    rw [hinner, integral_congr_ae (g := fun x => f x * ((P k).eval x / Real.sqrt (c k)))
      (by filter_upwards [hf'.coeFn_toLp, hb k] with x h1 h2; rw [h1, h2]), hν,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hre, w, laguerreWeight]
    ring
  have hbG (k : ℕ) : inner ℝ (b k) G = (Real.sqrt (c k))⁻¹ *
      ∫ x in Set.Ioi 0, x ^ α * Real.exp (-(1 + ε) * x) *
        (laguerrePolynomialL α k x).re * (laguerrePolynomialL α n x).re := by
    rw [hinner, integral_congr_ae (g := fun x => (P k).eval x / Real.sqrt (c k) *
      (Real.exp (-ε * x) * (P n).eval x))
      (by filter_upwards [hb k, hG.coeFn_toLp] with x h1 h2; rw [h1, h2]), hν,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hre, w, laguerreWeight]
    rw [show -(1 + ε) * x = -x + -ε * x by ring, Real.exp_add]
    ring
  have hFG : inner ℝ F G = ∫ x in Set.Ioi 0,
      Real.exp (-ε * x) * f x * (laguerrePolynomialL α n x).re * x ^ α * Real.exp (-x) := by
    rw [hinner, integral_congr_ae (g := fun x => f x * (Real.exp (-ε * x) * (P n).eval x))
      (by filter_upwards [hf'.coeFn_toLp, hG.coeFn_toLp] with x h1 h2; rw [h1, h2]), hν]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hre, w, laguerreWeight]
    ring
  have hFb0 (k : ℕ) : 0 ≤ inner ℝ F (b k) := by
    rw [hFb]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hcoeff k)
  have hbG0 (k : ℕ) : 0 < inner ℝ (b k) G := by
    rw [hbG]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hc k)))
      (integral_damped_laguerre_mul_pos hα hε k n)
  obtain ⟨k, hk⟩ : ∃ k, inner ℝ F (b k) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF0 : F = 0 := by
      have hs := b.hasSum_repr F
      simp only [b.repr_apply_apply, real_inner_comm F, hall, zero_smul] at hs
      exact hs.unique hasSum_zero
    apply hne
    have := hf'.coeFn_toLp
    rw [show hf'.toLp f = F from rfl, hF0] at this
    exact this.symm.trans (Lp.coeFn_zero ℝ 2 ν)
  rw [← hFG, ← (b.hasSum_inner_mul_inner F G).tsum_eq]
  exact Summable.tsum_pos (b.hasSum_inner_mul_inner F G).summable
    (fun i => mul_nonneg (hFb0 i) (hbG0 i).le) k
    (mul_pos (lt_of_le_of_ne (hFb0 k) (Ne.symm hk)) (hbG0 k))

end DLMF.OrthogonalPolynomials.PositivityCriteria
