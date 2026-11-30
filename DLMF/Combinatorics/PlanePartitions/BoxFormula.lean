/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.PlanePartitions
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.PartialEquiv
public import DLMF.Combinatorics.PlanePartitions.Tableaux

/-!
# Plane partitions in a box (DLMF §26.12(i)–(ii))

A plane partition is, following DLMF §26.12(i), a finite set `π ⊆ ℕ × ℕ × ℕ` of points with
positive coordinates such that `(r, s, t) ∈ π` implies `B(r, s, t) ⊆ π`, where
`B(r, s, t) = [1, r] × [1, s] × [1, t]`; `|π|` is `π.card`. This file proves MacMahon's box
formula (26.12.4) and the product formulas for the symmetry classes. The definitions (`planeBox`,
`IsPlanePartition`, `planePartitionsIn`, `planePartitionCount`, the symmetry classes, complement
and transpose, and the strict shifted and descending plane partitions) are in
`DLMF.Combinatorics.Basic.PlanePartitions`.

## Main definitions

* `IsPlaneArray`, `planePartitionToArray`, `arrayToPlanePartition`: the array description.
* `planePartitionExample`: the plane partition of 75 of (26.12.2).
* `planeBoxProduct`, `asmProduct`: the products in 26.12.9–26.12.11 and 26.12.16–26.12.19.

## Main results

* `planePartitionCount_eq_card_arrays`: the equivalent array description (DLMF §26.12(i)).
* `planePartitionCount_three`, `planePartitionExample_spec`: the examples (DLMF 26.12.1, 26.12.2).
* `card_planePartitionsIn`: MacMahon's box formula (DLMF 26.12.4).
* `card_symmetric_planePartitionsIn`, `card_cyclicallySymmetric_planePartitionsIn`,
  `card_cyclicallySymmetric_planePartitionsIn'`, `card_totallySymmetric_planePartitionsIn`:
  DLMF 26.12.5–26.12.8.
* `card_selfComplementary_even`, `card_selfComplementary_odd_even`,
  `card_selfComplementary_odd_odd`: self-complementary plane partitions (DLMF 26.12.9–26.12.11).
* `card_transposeComplement`, `card_symmetric_selfComplementary_even`,
  `card_symmetric_selfComplementary_odd`, `card_cyclicallySymmetric_transposeComplement`:
  DLMF 26.12.12–26.12.15.
* `card_cyclicallySymmetric_selfComplementary`, `card_totallySymmetric_selfComplementary`:
  DLMF 26.12.16, 26.12.17.
* `isDescendingPlanePartition_example`, `card_descendingPlanePartitionIn`: descending plane
  partitions (DLMF 26.12.18, 26.12.19).

## Implementation notes

* Counts in boxes are stated as rational numbers (`ℚ`), as DLMF's products are. A descending
  plane partition "in `B(r, r, r)`" is one with all parts at most `r`
  (`DescendingPlanePartitionIn`).
* §26.12(i), transpose complement: DLMF says "equal to the reflection through the `(x, y)`-plane
  of its complement". The count (26.12.12) is that of plane partitions whose complement is their
  transpose `(h, j, k) ↦ (j, h, k)` (reflection in the plane `x = y`); with the literal
  reflection `k ↦ t + 1 - k` the counts differ (`r = 1`, `t = 1`: none versus one; verified by
  brute force). The transpose reading is used.
* Table 26.12.1 beyond its first entries is numerical and out of scope.

## References

* NIST DLMF §26.12.
-/

public section

noncomputable section

open Finset Filter

namespace DLMF.Combinatorics

/-! ### MacMahon's box formula

Proof of (26.12.4) and (26.12.21) via Jacobi's bialternant formula
`TauCeti.diagramSchurPoly_mul_alternant`: a plane partition in `B(r, s, t)` is a semistandard
tableau of the rectangular shape `r × t` in the alphabet `{0, …, r + s - 1}` (the column heights in
the `j` direction, shifted by the row index), and the Schur polynomial at `xₖ = Xᵏ` is a quotient
of two Vandermonde products. -/

section MacMahonBox

open Polynomial

/-! The array description of §26.12(i). -/

/-- The array condition of §26.12(i). -/
@[expose]
def IsPlaneArray (n : ℕ) (a : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, a (i + 1) j ≤ a i j) ∧ (∀ i j, a i (j + 1) ≤ a i j) ∧
    (Function.support (Function.uncurry a)).Finite ∧
    ∑ᶠ ij : ℕ × ℕ, Function.uncurry a ij = n

/-- Arrays are antitone in both indices. -/
private lemma planeArray_antitone {a : ℕ → ℕ → ℕ} (h1 : ∀ i j, a (i + 1) j ≤ a i j)
    (h2 : ∀ i j, a i (j + 1) ≤ a i j) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    a i' j' ≤ a i j := by
  have hA : ∀ j, Antitone fun i => a i j := fun j => antitone_nat_of_succ_le fun i => h1 i j
  have hB : ∀ i, Antitone fun j => a i j := fun i => antitone_nat_of_succ_le fun j => h2 i j
  exact (hB i' hj).trans (hA j hi)

/-- Bounds for an array of sum `n`: nonzero entries lie in `[0, n)²` and are at most `n`. -/
private lemma planeArray_bound {n : ℕ} {a : ℕ → ℕ → ℕ} (ha : IsPlaneArray n a) {i j : ℕ}
    (hij : a i j ≠ 0) : i < n ∧ j < n ∧ a i j ≤ n := by
  obtain ⟨h1, h2, hfin, hsum⟩ := ha
  rw [finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset] at hsum
  have key : ∀ s : Finset (ℕ × ℕ), ∑ x ∈ s, Function.uncurry a x ≤ n := fun s => by
    rw [← hsum]
    refine sum_le_sum_of_ne_zero fun x _ hx => ?_
    simpa using hx
  refine ⟨?_, ?_, ?_⟩
  · have := key ((range (i + 1)).image fun i' => (i', j))
    rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)] at this
    simp only [Function.uncurry_apply_pair] at this
    have hge : ∑ i' ∈ range (i + 1), 1 ≤ ∑ i' ∈ range (i + 1), Function.uncurry a (i', j) :=
      sum_le_sum fun i' hi' => by
        have := planeArray_antitone h1 h2 (i := i') (i' := i) (j := j) (j' := j)
          (by simp at hi'; omega) le_rfl
        simp only [Function.uncurry_apply_pair]; omega
    simp only [Function.uncurry_apply_pair, sum_const, card_range, smul_eq_mul, mul_one] at hge
    omega
  · have := key ((range (j + 1)).image fun j' => (i, j'))
    rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)] at this
    simp only [Function.uncurry_apply_pair] at this
    have hge : ∑ j' ∈ range (j + 1), 1 ≤ ∑ j' ∈ range (j + 1), Function.uncurry a (i, j') :=
      sum_le_sum fun j' hj' => by
        have := planeArray_antitone h1 h2 (i := i) (i' := i) (j := j') (j' := j) le_rfl
          (by simp at hj'; omega)
        simp only [Function.uncurry_apply_pair]; omega
    simp only [Function.uncurry_apply_pair, sum_const, card_range, smul_eq_mul, mul_one] at hge
    omega
  · simpa using key {(i, j)}

/-- The array of a plane partition. -/
@[expose]
def planePartitionToArray (n : ℕ) (π : Finset (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  fun i j => #(planeColumn π n (i + 1) (j + 1))

/-- The plane partition of an array. -/
@[expose]
def arrayToPlanePartition (n : ℕ) (a : ℕ → ℕ → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (planeBox n n n).filter fun x => x.2.1 ≤ a (x.1 - 1) (x.2.2 - 1)

/-- `|π|` as the sum of its column heights. -/
private lemma card_eq_sum_card_planeColumn {r s t : ℕ} {π : Finset (ℕ × ℕ × ℕ)}
    (hsub : π ⊆ planeBox r s t) :
    #π = ∑ h ∈ Icc 1 r, ∑ k ∈ Icc 1 t, #(planeColumn π s h k) := by
  rw [card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ × ℕ => (x.1, x.2.2))
    (t := Icc 1 r ×ˢ Icc 1 t), sum_product]
  · refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    refine card_nbij' (fun x => x.2.1) (fun j => (h, j, k)) ?_ ?_ ?_ ?_
    · rintro ⟨h', j, k'⟩ hx
      simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx
      obtain ⟨hx, rfl, rfl⟩ := hx
      have := mem_planeBox.mp (hsub hx)
      simp only [planeColumn, mem_coe, mem_filter, mem_Icc]
      exact ⟨⟨this.2.2.1, this.2.2.2.1⟩, hx⟩
    · intro j hj
      simp only [planeColumn, mem_coe, mem_filter] at hj
      simp [hj.2]
    · rintro ⟨h', j, k'⟩ hx
      simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx
      obtain ⟨_, rfl, rfl⟩ := hx
      rfl
    · intro j _; rfl
  · rintro ⟨h, j, k⟩ hx
    have := mem_planeBox.mp (hsub hx)
    simp only [mem_coe, mem_product, mem_Icc]
    omega

/-- The columns of `arrayToPlanePartition`. -/
private lemma planeColumn_arrayToPlanePartition {n : ℕ} {a : ℕ → ℕ → ℕ}
    (ha : IsPlaneArray n a) {h k : ℕ}
    (hh : 1 ≤ h ∧ h ≤ n) (hk : 1 ≤ k ∧ k ≤ n) :
    planeColumn (arrayToPlanePartition n a) n h k = Icc 1 (a (h - 1) (k - 1)) := by
  have hle : a (h - 1) (k - 1) ≤ n := by
    by_cases h0 : a (h - 1) (k - 1) = 0
    · omega
    · exact (planeArray_bound ha h0).2.2
  ext j
  simp only [planeColumn, arrayToPlanePartition, mem_filter, mem_Icc, mem_planeBox]
  constructor
  · rintro ⟨⟨hj1, _⟩, _, hj⟩; exact ⟨hj1, hj⟩
  · rintro ⟨hj1, hj2⟩; exact ⟨⟨hj1, by omega⟩, ⟨hh.1, hh.2, hj1, by omega, hk.1, hk.2⟩, hj2⟩

/-- `arrayToPlanePartition` of an array is a plane partition of `n` in `B(n, n, n)`. -/
private lemma arrayToPlanePartition_mem {n : ℕ} {a : ℕ → ℕ → ℕ} (ha : IsPlaneArray n a) :
    arrayToPlanePartition n a ∈
        {π ∈ (planeBox n n n).powerset | IsPlanePartition π ∧ π.card = n} := by
  simp only [mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · rintro ⟨h, j, k⟩ hx
    simp only [arrayToPlanePartition, mem_filter, mem_planeBox] at hx
    obtain ⟨⟨h1, h2, j1, j2, k1, k2⟩, hle⟩ := hx
    refine ⟨h1, j1, k1, ?_⟩
    rintro ⟨h', j', k'⟩ hy
    simp only [mem_planeBox] at hy
    simp only [arrayToPlanePartition, mem_filter, mem_planeBox]
    refine ⟨⟨hy.1, by omega, hy.2.2.1, by omega, hy.2.2.2.2.1, by omega⟩, ?_⟩
    have := planeArray_antitone ha.1 ha.2.1 (i := h' - 1) (i' := h - 1) (j := k' - 1) (j' := k - 1)
      (by omega) (by omega)
    omega
  · rw [card_eq_sum_card_planeColumn (π := arrayToPlanePartition n a) (r := n) (s := n) (t := n)
      (filter_subset _ _)]
    have hsupp : Function.support (Function.uncurry a) ⊆ ↑(range n ×ˢ range n) := by
      rintro ⟨i, j⟩ hx
      have := planeArray_bound ha hx
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    have hs := ha.2.2.2
    rw [finsum_eq_sum_of_support_subset _ hsupp, sum_product] at hs
    refine Eq.trans ?_ hs
    refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro i hi; simp at hi; omega
    · intro i hi; simp
    · intro h hh
      simp only [mem_Icc] at hh
      refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp at hj ⊢; omega
      · intro j hj; simp at hj ⊢; omega
      · intro j hj; simp at hj; omega
      · intro j hj; simp
      · intro k hk
        simp only [mem_Icc] at hk
        rw [planeColumn_arrayToPlanePartition ha hh hk, Nat.card_Icc, Nat.add_sub_cancel]
        rfl

/-- The second form of (26.12.21) (helper used before its statement). -/
lemma sum_planePartitionsIn_pow_eq_prod_div {q : ℂ} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (r s t : ℕ) :
    ∑ π ∈ planePartitionsIn r s t, q ^ π.card =
      ∏ h ∈ Icc 1 r, ∏ j ∈ Icc 1 s, (1 - q ^ (h + j + t - 1)) / (1 - q ^ (h + j - 1)) := by
  have hne : ∀ m : ℕ, 0 < m → (1 - q ^ m) ≠ 0 := fun m hm h => hq m hm (sub_eq_zero.mp h).symm
  have hp := congrArg (Polynomial.aeval q) (sum_planePartitionsIn_X_pow_mul_prod r s t)
  simp only [map_mul, map_sum, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_X] at hp
  have hD : ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, (1 - q ^ (h + k - 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun h hh => prod_ne_zero_iff.mpr fun k hk => by
      simp only [mem_Icc] at hh hk; exact hne _ (by omega)
  rw [eq_div_of_mul_eq hD hp, ← prod_div_distrib]
  exact prod_congr rfl fun h _ => (prod_div_distrib _ _).symm

end MacMahonBox

/-- §26.12(i), the array definition: `pp(n)` is the number of arrays `(a_{ij})` of
nonnegative integers with finitely many nonzero entries, weakly decreasing across rows and down
columns, with sum `n`. -/
@[dlmf 26.12.i]
theorem planePartitionCount_eq_card_arrays (n : ℕ) :
    planePartitionCount n =
      Nat.card {a : ℕ → ℕ → ℕ // (∀ i j, a (i + 1) j ≤ a i j) ∧ (∀ i j, a i (j + 1) ≤ a i j) ∧
        (Function.support (Function.uncurry a)).Finite ∧
        ∑ᶠ ij : ℕ × ℕ, Function.uncurry a ij = n} := by
  change _ = Nat.card {a : ℕ → ℕ → ℕ // IsPlaneArray n a}
  rw [planePartitionCount, ← Nat.card_eq_finsetCard]
  -- forward map facts
  have hfwd : ∀ π : Finset (ℕ × ℕ × ℕ), π ∈ {π ∈ (planeBox n n n).powerset |
      IsPlanePartition π ∧ π.card = n} → IsPlaneArray n (planePartitionToArray n π) := by
    intro π hπ
    simp only [mem_filter, mem_powerset] at hπ
    obtain ⟨hsub, hπ, hcard⟩ := hπ
    have hsupp : Function.support (Function.uncurry (planePartitionToArray n π)) ⊆
        ↑(range n ×ˢ range n) := by
      rintro ⟨i, j⟩ hx
      simp only [Function.mem_support, Function.uncurry_apply_pair, planePartitionToArray, ne_eq,
        card_eq_zero, ← nonempty_iff_ne_empty] at hx
      obtain ⟨j', hj'⟩ := hx
      simp only [planeColumn, mem_filter] at hj'
      have := mem_planeBox.mp (hsub hj'.2)
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    refine ⟨fun i j => card_planeColumn_antitone hπ (by omega) (by omega) (by omega) le_rfl,
      fun i j => card_planeColumn_antitone hπ (by omega) le_rfl (by omega) (by omega),
      (finite_toSet _).subset hsupp, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp, sum_product]
    refine Eq.trans ?_ hcard
    rw [card_eq_sum_card_planeColumn hsub]
    refine sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro i hi; simp
    · intro i hi; simp at hi; omega
    · intro i _
      refine sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp at hj ⊢; omega
      · intro j hj; simp at hj ⊢; omega
      · intro j hj; simp
      · intro j hj; simp at hj; omega
      · intro j _; rfl
  refine Nat.card_congr
    { toFun := fun π => ⟨planePartitionToArray n π, hfwd π π.2⟩
      invFun := fun a => ⟨arrayToPlanePartition n a, arrayToPlanePartition_mem a.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨π, hπ⟩
    refine Subtype.ext ?_
    simp only [mem_filter, mem_powerset] at hπ
    obtain ⟨hsub, hπ, -⟩ := hπ
    ext ⟨h, j, k⟩
    change (h, j, k) ∈ (planeBox n n n).filter _ ↔ _
    rw [mem_filter]
    simp only [planePartitionToArray]
    constructor
    · rintro ⟨hb, hle⟩
      have hb' := mem_planeBox.mp hb
      rw [show h - 1 + 1 = h by omega, show k - 1 + 1 = k by omega] at hle
      exact (mem_iff_le_card_planeColumn hπ (by omega) (by omega)).mpr hle
    · intro hx
      have hb := hsub hx
      have hb' := mem_planeBox.mp hb
      refine ⟨hb, ?_⟩
      rw [show h - 1 + 1 = h by omega, show k - 1 + 1 = k by omega]
      exact (mem_iff_le_card_planeColumn hπ (by omega) (by omega)).mp hx
  · rintro ⟨a, ha⟩
    refine Subtype.ext ?_
    funext i j
    simp only [planePartitionToArray]
    by_cases hij : i < n ∧ j < n
    · rw [planeColumn_arrayToPlanePartition ha (by omega) (by omega), Nat.card_Icc]
      simp
    · have h0 : a i j = 0 := by
        by_contra h0
        have := planeArray_bound ha h0
        omega
      rw [h0, card_eq_zero]
      ext j'
      simp only [planeColumn, arrayToPlanePartition, mem_filter, mem_planeBox, notMem_empty,
        iff_false]
      omega

/-- (26.12.1): there are six plane partitions of 3. -/
@[dlmf 26.12.E1]
theorem planePartitionCount_three : planePartitionCount 3 = 6 := by
  have : planePartitionCount 3 =
      #((planeBox 3 3 3).powersetCard 3 |>.filter IsPlanePartition) := by
    unfold planePartitionCount
    rw [Finset.powersetCard_eq_filter, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun π _ => and_comm)
  rw [this]
  decide +kernel

/-- The plane partition of 75 of (26.12.2), as the set of its blocks: the array
`6 5 5 4 3 3 / 6 4 3 3 1 / 6 4 3 1 1 / 4 2 2 1 / 3 1 1 / 1 1 1`. -/
@[expose]
def planePartitionExample : Finset (ℕ × ℕ × ℕ) :=
  ((planeBox 6 6 6).filter fun x =>
    x.2.2 ≤ ([[6, 5, 5, 4, 3, 3], [6, 4, 3, 3, 1], [6, 4, 3, 1, 1], [4, 2, 2, 1], [3, 1, 1],
      [1, 1, 1]].getD (x.1 - 1) []).getD (x.2.1 - 1) 0)

/-- (26.12.2) and Figure 26.12.1: the array (26.12.2) is a cyclically symmetric plane partition
of 75. -/
@[dlmf 26.12.E2]
theorem planePartitionExample_spec :
    IsPlanePartition planePartitionExample ∧ planePartitionExample.card = 75 ∧
      ∀ x ∈ planePartitionExample, (x.2.1, x.2.2, x.1) ∈ planePartitionExample := by
  decide +kernel

/-- (26.12.4): the number of plane partitions in `B(r, s, t)` is
`∏_{(h,j,k) ∈ B} (h+j+k-1)/(h+j+k-2) = ∏_{h=1}^r ∏_{j=1}^s (h+j+t-1)/(h+j-1)`. -/
@[dlmf 26.12.E4]
theorem card_planePartitionsIn (r s t : ℕ) :
    ((planePartitionsIn r s t).card : ℚ) =
        ∏ x ∈ planeBox r s t, ((x.1 + x.2.1 + x.2.2 - 1 : ℚ) / (x.1 + x.2.1 + x.2.2 - 2)) ∧
      ((planePartitionsIn r s t).card : ℚ) =
        ∏ h ∈ Icc 1 r, ∏ j ∈ Icc 1 s, ((h + j + t - 1 : ℚ) / (h + j - 1)) := by
  have h2 : ((planePartitionsIn r s t).card : ℚ) =
      ∏ h ∈ Icc 1 r, ∏ j ∈ Icc 1 s, ((h + j + t - 1 : ℚ) / (h + j - 1)) := by
    have hc := card_planePartitionsIn_mul_prod r s t
    have hD : ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, ((h + k - 1 : ℕ) : ℚ) ≠ 0 :=
      prod_ne_zero_iff.mpr fun h hh => prod_ne_zero_iff.mpr fun k hk => by
        simp only [mem_Icc] at hh hk; exact_mod_cast (by omega : h + k - 1 ≠ 0)
    rw [eq_div_of_mul_eq hD hc, ← prod_div_distrib]
    refine prod_congr rfl fun h hh => ?_
    rw [← prod_div_distrib]
    refine prod_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hh hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  exact ⟨h2.trans (prod_planeBox_div_eq_prod_Icc r s t).symm, h2⟩

/-- (26.12.5): the number of symmetric plane partitions in `B(r, r, t)` is
`∏_{h=1}^r (2h+t-1)/(2h-1) ∏_{1≤h<j≤r} (h+j+t-1)/(h+j-1)`. -/
@[dlmf 26.12.E5]
theorem card_symmetric_planePartitionsIn (r t : ℕ) :
    ((planePartitionsIn r r t).filter IsSymmetricPP).card =
      (∏ h ∈ Icc 1 r, ((2 * h + t - 1 : ℚ) / (2 * h - 1))) *
        ∏ h ∈ Icc 1 r, ∏ j ∈ Ioc h r, ((h + j + t - 1 : ℚ) / (h + j - 1)) := by
  sorry

/-- (26.12.6): the number of cyclically symmetric plane partitions in `B(r, r, r)` is
`∏_{h=1}^r (3h-1)/(3h-2) ∏_{1≤h<j≤r} (h+2j-1)/(h+j-1)`. -/
@[dlmf 26.12.E6]
theorem card_cyclicallySymmetric_planePartitionsIn (r : ℕ) :
    ((planePartitionsIn r r r).filter IsCyclicallySymmetricPP).card =
      (∏ h ∈ Icc 1 r, ((3 * h - 1 : ℚ) / (3 * h - 2))) *
        ∏ h ∈ Icc 1 r, ∏ j ∈ Ioc h r, ((h + 2 * j - 1 : ℚ) / (h + j - 1)) := by
  sorry

/-- (26.12.7): the equivalent form `∏_{h=1}^r ((3h-1)/(3h-2) ∏_{j=h}^r (r+h+j-1)/(2h+j-1))`. -/
@[dlmf 26.12.E7]
theorem card_cyclicallySymmetric_planePartitionsIn' (r : ℕ) :
    ((planePartitionsIn r r r).filter IsCyclicallySymmetricPP).card =
      ∏ h ∈ Icc 1 r, (((3 * h - 1 : ℚ) / (3 * h - 2)) *
        ∏ j ∈ Icc h r, ((r + h + j - 1 : ℚ) / (2 * h + j - 1))) := by
  sorry

/-- (26.12.8): the number of totally symmetric plane partitions in `B(r, r, r)` is
`∏_{1≤h≤j≤r} (h+j+r-1)/(h+2j-2)`. -/
@[dlmf 26.12.E8]
theorem card_totallySymmetric_planePartitionsIn (r : ℕ) :
    ((planePartitionsIn r r r).filter IsTotallySymmetricPP).card =
      ∏ h ∈ Icc 1 r, ∏ j ∈ Icc h r, ((h + j + r - 1 : ℚ) / (h + 2 * j - 2)) := by
  sorry

/-- The box product `∏_{h=1}^r ∏_{j=1}^s (h+j+t-1)/(h+j-1)` of (26.12.4). -/
@[expose]
def planeBoxProduct (r s t : ℕ) : ℚ :=
  ∏ h ∈ Icc 1 r, ∏ j ∈ Icc 1 s, ((h + j + t - 1 : ℚ) / (h + j - 1))

/-- (26.12.9): the number of self-complementary plane partitions in `B(2r, 2s, 2t)` is
`(∏_{h=1}^r ∏_{j=1}^s (h+j+t-1)/(h+j-1))²`. -/
@[dlmf 26.12.E9]
theorem card_selfComplementary_even (r s t : ℕ) :
    ((planePartitionsIn (2 * r) (2 * s) (2 * t)).filter
        fun π => π = planeComplement (2 * r) (2 * s) (2 * t) π).card =
      planeBoxProduct r s t ^ 2 := by
  sorry

/-- (26.12.10): in `B(2r+1, 2s, 2t)` the number is
`(∏_{h=1}^r ∏_{j=1}^s …)(∏_{h=1}^{r+1} ∏_{j=1}^s …)`. -/
@[dlmf 26.12.E10]
theorem card_selfComplementary_odd_even (r s t : ℕ) :
    ((planePartitionsIn (2 * r + 1) (2 * s) (2 * t)).filter
        fun π => π = planeComplement (2 * r + 1) (2 * s) (2 * t) π).card =
      planeBoxProduct r s t * planeBoxProduct (r + 1) s t := by
  sorry

/-- (26.12.11): in `B(2r+1, 2s+1, 2t)` the number is
`(∏_{h=1}^{r+1} ∏_{j=1}^s …)(∏_{h=1}^r ∏_{j=1}^{s+1} …)`. -/
@[dlmf 26.12.E11]
theorem card_selfComplementary_odd_odd (r s t : ℕ) :
    ((planePartitionsIn (2 * r + 1) (2 * s + 1) (2 * t)).filter
        fun π => π = planeComplement (2 * r + 1) (2 * s + 1) (2 * t) π).card =
      planeBoxProduct (r + 1) s t * planeBoxProduct r (s + 1) t := by
  sorry

/-- (26.12.12): the number of transpose complement plane partitions in `B(r, r, 2t)` (complement
equal to the transpose; see the module docstring) is
`C(t+r-1, r-1) ∏_{1≤h≤j≤r-2} (h+j+2t+1)/(h+j+1)`. At `r = 0` both sides are `1` (with truncated
subtraction in `ℕ`). -/
@[dlmf 26.12.E12 "clarified: transpose complement = complement equals transpose (h,j,k) ↦ (j,h,k)"]
theorem card_transposeComplement (r t : ℕ) :
    ((planePartitionsIn r r (2 * t)).filter
        fun π => planeComplement r r (2 * t) π = planeTranspose π).card =
      ((t + r - 1).choose (r - 1) : ℚ) *
        ∏ h ∈ Icc 1 (r - 2), ∏ j ∈ Icc h (r - 2), ((h + j + 2 * t + 1 : ℚ) / (h + j + 1)) := by
  sorry

/-- (26.12.13): the number of symmetric self-complementary plane partitions in `B(2r, 2r, 2t)`
is `∏_{h=1}^r ∏_{j=1}^r (h+j+t-1)/(h+j-1)`. -/
@[dlmf 26.12.E13]
theorem card_symmetric_selfComplementary_even (r t : ℕ) :
    ((planePartitionsIn (2 * r) (2 * r) (2 * t)).filter
        fun π => IsSymmetricPP π ∧ π = planeComplement (2 * r) (2 * r) (2 * t) π).card =
      planeBoxProduct r r t := by
  sorry

/-- (26.12.14): in `B(2r+1, 2r+1, 2t)` the number is `∏_{h=1}^r ∏_{j=1}^{r+1} …`. -/
@[dlmf 26.12.E14]
theorem card_symmetric_selfComplementary_odd (r t : ℕ) :
    ((planePartitionsIn (2 * r + 1) (2 * r + 1) (2 * t)).filter
        fun π => IsSymmetricPP π ∧ π = planeComplement (2 * r + 1) (2 * r + 1) (2 * t) π).card =
      planeBoxProduct r (r + 1) t := by
  sorry

/-- (26.12.15): the number of cyclically symmetric transpose complement plane partitions in
`B(2r, 2r, 2r)` is `∏_{h=0}^{r-1} (3h+1)(6h)!(2h)!/((4h+1)!(4h)!)`. -/
@[dlmf 26.12.E15]
theorem card_cyclicallySymmetric_transposeComplement (r : ℕ) :
    ((planePartitionsIn (2 * r) (2 * r) (2 * r)).filter fun π => IsCyclicallySymmetricPP π ∧
        planeComplement (2 * r) (2 * r) (2 * r) π = planeTranspose π).card =
      ∏ h ∈ range r, ((3 * h + 1) * (6 * h).factorial * (2 * h).factorial : ℚ) /
        ((4 * h + 1).factorial * (4 * h).factorial) := by
  sorry

/-- The product `∏_{h=0}^{r-1} (3h+1)!/(r+h)!` of (26.12.16), (26.12.17), (26.12.19). -/
@[expose]
def asmProduct (r : ℕ) : ℚ := ∏ h ∈ range r, ((3 * h + 1).factorial : ℚ) / (r + h).factorial

/-- (26.12.16): the number of cyclically symmetric self-complementary plane partitions in
`B(2r, 2r, 2r)` is `(∏_{h=0}^{r-1} (3h+1)!/(r+h)!)²`. -/
@[dlmf 26.12.E16]
theorem card_cyclicallySymmetric_selfComplementary (r : ℕ) :
    ((planePartitionsIn (2 * r) (2 * r) (2 * r)).filter fun π => IsCyclicallySymmetricPP π ∧
        π = planeComplement (2 * r) (2 * r) (2 * r) π).card = asmProduct r ^ 2 := by
  sorry

/-- (26.12.17): the number of totally symmetric self-complementary plane partitions in
`B(2r, 2r, 2r)` is `∏_{h=0}^{r-1} (3h+1)!/(r+h)!`. -/
@[dlmf 26.12.E17]
theorem card_totallySymmetric_selfComplementary (r : ℕ) :
    ((planePartitionsIn (2 * r) (2 * r) (2 * r)).filter fun π => IsTotallySymmetricPP π ∧
        π = planeComplement (2 * r) (2 * r) (2 * r) π).card = asmProduct r := by
  sorry

/-- (26.12.18): the example `6 6 6 4 3 / 3 3 / 2` is a strict shifted (indeed descending) plane
partition. -/
@[dlmf 26.12.E18]
theorem isDescendingPlanePartition_example : IsDescendingPlanePartition
    [[6, 6, 6, 4, 3], [3, 3], [2]] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl <;> refine ⟨by simp, by simp, by simp⟩
  · intro i hi
    have hi3 : i < 2 := by simp at hi; omega
    interval_cases i
    · refine ⟨by simp, fun p hp => ?_⟩
      have : p < 2 := by simpa using hp
      interval_cases p <;> simp
    · refine ⟨by simp, fun p hp => ?_⟩
      have : p = 0 := by simpa using hp
      subst this; simp
  · intro i hi
    have hi3 : i < 3 := by simp at hi; omega
    interval_cases i <;> simp

/-- (26.12.19): the number of descending plane partitions in `B(r, r, r)` is
`∏_{h=0}^{r-1} (3h+1)!/(r+h)!`. -/
@[dlmf 26.12.E19]
theorem card_descendingPlanePartitionIn (r : ℕ) : (Nat.card (DescendingPlanePartitionIn r) : ℚ) =
    asmProduct r := by
  sorry

end DLMF.Combinatorics
end
end
