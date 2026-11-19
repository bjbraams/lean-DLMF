/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Elements of finite rank in ordered sets

The `n`-th least element is characterized by exactly `n` elements below it. The
construction works for a linear order with a zero fallback, including infinite sets
that have an element of the prescribed finite rank. The uniqueness proof uses the
strict increase in finite cardinality after inserting a smaller element.

## Main definitions

* `Set.nthLeast`: the finite-rank element, or zero when it does not exist.

## Main results

* `Set.nthLeast_spec` and `Set.nthLeast_eq_of`: characterization and uniqueness.
* `Set.exists_encard_inter_Iio_eq`: finite sets contain every rank below their size.
* `StrictMono.encard_range_inter_Iio_eq`: strictly increasing maps preserve initial-segment counts.
-/

public noncomputable section

open Set
open scoped Classical

namespace Set

variable {α : Type*} [LinearOrder α] [Zero α]

/-- The element of a linearly ordered set with exactly `n` smaller elements in `S`,
counting from zero. The value is zero when there is no such element. -/
@[expose] def nthLeast (S : Set α) (n : ℕ) : α :=
  if h : ∃ x ∈ S, (S ∩ Iio x).encard = n then h.choose else 0

/-- The finite-rank selector is the chosen rank witness, or zero when no witness exists. -/
theorem nthLeast_def (S : Set α) (n : ℕ) :
    nthLeast S n = if h : ∃ x ∈ S, (S ∩ Iio x).encard = n then h.choose else 0 := rfl

/-- If no element has rank `n`, the finite-rank selector has its zero fallback value. -/
theorem nthLeast_eq_zero_of_not_exists {S : Set α} {n : ℕ}
    (h : ¬ ∃ x ∈ S, (S ∩ Iio x).encard = n) : nthLeast S n = 0 := by
  simp only [nthLeast_def, dite_eq_right h]

/-- The defining property of `nthLeast`. -/
theorem nthLeast_spec {S : Set α} {n : ℕ} (h : ∃ x ∈ S, (S ∩ Iio x).encard = n) :
    nthLeast S n ∈ S ∧ (S ∩ Iio (nthLeast S n)).encard = n := by
  simp only [nthLeast, dite_eq_left h]; exact h.choose_spec

omit [Zero α] in
/-- The element of `S` with exactly `n` smaller elements is unique. -/
theorem eq_of_encard_inter_Iio_eq {S : Set α} {n : ℕ} {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxn : (S ∩ Iio x).encard = n) (hyn : (S ∩ Iio y).encard = n) : x = y := by
  by_contra hne
  have key : ∀ {x y : α}, x ∈ S → x < y → (S ∩ Iio x).encard = n →
      (S ∩ Iio y).encard = n → False := by
    intro x y hx hxy hxn hyn
    have hsub : insert x (S ∩ Iio x) ⊆ S ∩ Iio y := by
      intro t ht
      rcases ht with rfl | ⟨htS, htx⟩
      · exact ⟨hx, hxy⟩
      · exact ⟨htS, lt_trans htx hxy⟩
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_insert_of_notMem (fun h : x ∈ S ∩ Iio x => lt_irrefl x h.2), hxn, hyn] at h1
    have : ((n : ℕ∞) + 1) ≤ n := h1
    norm_cast at this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key hx h hxn hyn
  · exact key hy h hyn hxn

/-- `nthLeast S n` is the unique element of `S` with exactly `n` smaller elements. -/
theorem nthLeast_eq_of {S : Set α} {n : ℕ} {x : α} (hx : x ∈ S) (hxn : (S ∩ Iio x).encard = n) :
    nthLeast S n = x := by
  have h := nthLeast_spec ⟨x, hx, hxn⟩
  exact eq_of_encard_inter_Iio_eq h.1 hx h.2 hxn


omit [Zero α] in
/-- The elements of a finite linearly ordered set can be enumerated in increasing order. -/
theorem exists_encard_inter_Iio_eq {S : Set α} {n : ℕ} (hS : S.encard = n)
    {k : ℕ} (hk : k < n) : ∃ x ∈ S, (S ∩ Iio x).encard = k := by
  classical
  have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
  have hcard : hfin.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card S hfin, Set.ncard_def, hS]; rfl
  set f := hfin.toFinset.orderEmbOfFin hcard
  have hmem : ∀ j, f j ∈ S := fun j => by
    have := hfin.toFinset.orderEmbOfFin_mem hcard j
    rwa [Set.Finite.mem_toFinset] at this
  refine ⟨f ⟨k, hk⟩, hmem _, ?_⟩
  have hset : S ∩ Iio (f ⟨k, hk⟩) = f '' ((Finset.Iio (⟨k, hk⟩ : Fin n) : Finset (Fin n)) :
      Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨hy, hlt⟩
      have : y ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]; simpa using hy
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, by simpa using f.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hmem j, f.lt_iff_lt.mpr (by simpa using hj)⟩
  rw [hset, f.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Fin.card_Iio]


end Set

/-- Exactly `n` elements of the range of a strictly increasing sequence precede its `n`-th
term. -/
theorem StrictMono.encard_range_inter_Iio {α : Type*} [LinearOrder α]
    {f : ℕ → α} (hf : StrictMono f) (n : ℕ) :
    (range f ∩ Iio (f n)).encard = n := by
  have hset : range f ∩ Iio (f n) = f '' ((Finset.range n : Finset ℕ) : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨⟨m, rfl⟩, hm⟩
      exact ⟨m, Finset.mem_range.mpr (hf.lt_iff_lt.mp hm), rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, hf (Finset.mem_range.mp hm)⟩
  rw [hset, hf.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- The finite-rank selector recovers a strictly increasing sequence from its range. -/
theorem StrictMono.nthLeast_range {α : Type*} [LinearOrder α] [Zero α]
    {f : ℕ → α} (hf : StrictMono f) (n : ℕ) : Set.nthLeast (range f) n = f n := by
  exact Set.nthLeast_eq_of ⟨n, rfl⟩ (hf.encard_range_inter_Iio n)

/-- A strictly increasing map preserves the number of elements below each indexed value. -/
theorem StrictMono.encard_range_inter_Iio_eq {ι α : Type*} [LinearOrder ι] [LinearOrder α]
    {f : ι → α} (hf : StrictMono f) (i : ι) :
    (Set.range f ∩ Set.Iio (f i)).encard = (Set.Iio i).encard := by
  have hset : Set.range f ∩ Set.Iio (f i) = f '' Set.Iio i := by
    ext y
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, hf.lt_iff_lt.mp hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hf hj⟩
  rw [hset, hf.injective.encard_image]
