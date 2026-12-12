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

/-!
# Plane partitions in a box as tableaux

The bijection between plane partitions in a box and semistandard tableaux of rectangular shape,
and MacMahon's box formula in polynomial and counting form, the input to
`card_planePartitionsIn` in `DLMF.Combinatorics.PlanePartitions.BoxFormula`.

## Main definitions

* `rectangleDiagram`, `planePartitionToTableau`, `tableauToPlanePartition`: plane partitions in
  a box as semistandard tableaux of rectangular shape.

## Main results

* `sum_planePartitionsIn_X_pow_mul_prod`: MacMahon's box formula as a polynomial identity, via
  Jacobi's bialternant formula.
* `card_planePartitionsIn_mul_prod`: the counting form `#PP(r,s,t) ∏ (h+k-1) = ∏ (h+k+t-1)`.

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

/-- The rectangular Young diagram with `r` rows of length `t`. -/
@[expose]
def rectangleDiagram (r t : ℕ) : YoungDiagram where
  cells := range r ×ˢ range t
  isLowerSet := by
    intro a b hba ha
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at ha ⊢
    exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩

/-- Membership in the rectangle. -/
private lemma mem_rectangleDiagram {r t i c : ℕ} : (i, c) ∈ rectangleDiagram r t ↔ i <
    r ∧ c < t := by
  change (i, c) ∈ range r ×ˢ range t ↔ _
  simp

/-- The column of heights over `(h, k)`. -/
@[expose]
def planeColumn (π : Finset (ℕ × ℕ × ℕ)) (s h k : ℕ) : Finset ℕ :=
  (Icc 1 s).filter fun j => (h, j, k) ∈ π

/-- The column over `(h, k)` of a plane partition is an initial segment `[1, m]`. -/
lemma mem_iff_le_card_planeColumn {π : Finset (ℕ × ℕ × ℕ)}
    (hπ : IsPlanePartition π) {s h j k : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ s) : (h, j, k) ∈ π ↔ j ≤ #(planeColumn π s h k) := by
  constructor
  · intro hx
    have : Icc 1 j ⊆ planeColumn π s h k := by
      intro j' hj'
      rw [mem_Icc] at hj'
      have := hπ _ hx
      simp only [planeColumn, mem_filter, mem_Icc]
      exact ⟨⟨hj'.1, hj'.2.trans hjs⟩,
        mem_of_isPlanePartition_of_le hπ hx this.1 le_rfl hj'.1 hj'.2 this.2.2.1 le_rfl⟩
    simpa using card_le_card this
  · intro hle
    by_contra hx
    have : planeColumn π s h k ⊆ Icc 1 (j - 1) := by
      intro j' hj'
      simp only [planeColumn, mem_filter, mem_Icc] at hj' ⊢
      refine ⟨hj'.1.1, ?_⟩
      by_contra hlt
      exact hx (mem_of_isPlanePartition_of_le hπ hj'.2 (hπ _ hj'.2).1 le_rfl hj1 (by omega)
          (hπ _ hj'.2).2.2.1
        le_rfl)
    have := card_le_card this
    simp at this; omega

/-- A column of a plane partition in `B(r, s, t)` has height at most `s`. -/
private lemma card_planeColumn_le (π : Finset (ℕ × ℕ × ℕ)) (s h k : ℕ) :
    #(planeColumn π s h k) ≤ s := by
  simpa [planeColumn] using card_le_card (filter_subset (fun j => (h, j, k) ∈ π) (Icc 1 s))

/-- Column heights of a plane partition are antitone. -/
lemma antitone_card_planeColumn {π : Finset (ℕ × ℕ × ℕ)} (hπ : IsPlanePartition π)
    {s h k h' k' : ℕ}
    (h1 : 1 ≤ h') (h2 : h' ≤ h) (k1 : 1 ≤ k') (k2 : k' ≤ k) :
    #(planeColumn π s h k) ≤ #(planeColumn π s h' k') := by
  refine card_le_card fun j hj => ?_
  simp only [planeColumn, mem_filter] at hj ⊢
  exact ⟨hj.1, mem_of_isPlanePartition_of_le hπ hj.2 h1 h2 (mem_Icc.mp hj.1).1 le_rfl k1 k2⟩

/-- Entries of a semistandard tableau grow by at least one per row down a column. -/
private lemma add_sub_le_ssyt_of_le {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {i i' c : ℕ}
    (hii : i ≤ i') (hc : (i', c) ∈ μ) : T i c + (i' - i) ≤ T i' c := by
  induction i', hii using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (m, c) ∈ μ := μ.up_left_mem (Nat.le_succ m) le_rfl hc
    have := T.col_strict (i1 := m) (i2 := m + 1) (Nat.lt_succ_self m) hc
    have := ih hm'
    omega

/-- The tableau of a plane partition. -/
@[expose]
def planePartitionToTableau (r s t : ℕ) (π : Finset (ℕ × ℕ × ℕ)) (hπ : IsPlanePartition π) :
    SemistandardYoungTableau (rectangleDiagram r t) where
  entry i c := if i < r ∧ c < t then #(planeColumn π s (r - i) (t - c)) + i else 0
  row_weak' := by
    intro i c1 c2 hc hcell
    rw [mem_rectangleDiagram] at hcell
    have e1 : i < r ∧ c1 < t := ⟨hcell.1, by omega⟩
    simp only [e1, hcell, and_self, ↓reduceIte]
    have := antitone_card_planeColumn (s := s) hπ (h := r - i) (h' := r - i)
        (k := t - c1) (k' := t - c2)
      (by omega) le_rfl (by omega) (by omega)
    omega
  col_strict' := by
    intro i1 i2 c hi hcell
    rw [mem_rectangleDiagram] at hcell
    have e1 : i1 < r ∧ c < t := ⟨by omega, hcell.2⟩
    simp only [e1, hcell, and_self, ↓reduceIte]
    have := antitone_card_planeColumn (s := s) hπ (h := r - i1) (h' := r - i2)
        (k := t - c) (k' := t - c)
      (by omega) (by omega) (by omega) le_rfl
    omega
  zeros' := by
    intro i c hc
    rw [mem_rectangleDiagram] at hc
    simp only [hc, ↓reduceIte]

/-- The entries of `planePartitionToTableau`. -/
private lemma planePartitionToTableau_apply (r s t : ℕ) (π : Finset (ℕ × ℕ × ℕ))
    (hπ : IsPlanePartition π) (i c : ℕ) :
    planePartitionToTableau r s t π hπ i c = if i < r ∧ c < t then
        #(planeColumn π s (r - i) (t - c)) + i else 0 :=
  rfl

/-- The plane partition of a tableau. -/
@[expose]
def tableauToPlanePartition (r s t : ℕ) (T : SemistandardYoungTableau (rectangleDiagram r t)) :
    Finset (ℕ × ℕ × ℕ) :=
  (planeBox r s t).filter fun x => x.2.1 + (r - x.1) ≤ T (r - x.1) (t - x.2.2)

/-- `tableauToPlanePartition` produces a plane partition in the box. -/
private lemma tableauToPlanePartition_mem (r s t : ℕ)
    (T : SemistandardYoungTableau (rectangleDiagram r t)) :
    tableauToPlanePartition r s t T ∈ planePartitionsIn r s t := by
  rw [mem_planePartitionsIn]
  refine ⟨filter_subset _ _, ?_⟩
  rintro ⟨h, j, k⟩ hx
  simp only [tableauToPlanePartition, mem_filter, mem_planeBox] at hx
  obtain ⟨⟨h1, h2, j1, j2, k1, k2⟩, hle⟩ := hx
  refine ⟨h1, j1, k1, ?_⟩
  rintro ⟨h', j', k'⟩ hy
  simp only [mem_planeBox] at hy
  simp only [tableauToPlanePartition, mem_filter, mem_planeBox]
  refine ⟨⟨hy.1, by omega, hy.2.2.1, by omega, hy.2.2.2.2.1, by omega⟩, ?_⟩
  have hrow := T.row_weak (i := r - h) (j1 := t - k) (j2 := t - k')
  have hcol := add_sub_le_ssyt_of_le T (i := r - h) (i' := r - h') (c := t - k') (by omega)
    (mem_rectangleDiagram.mpr ⟨by omega, by omega⟩)
  rcases Nat.lt_or_ge (t - k) (t - k') with hlt | hge
  · have := hrow hlt (mem_rectangleDiagram.mpr ⟨by omega, by omega⟩)
    omega
  · have : t - k = t - k' := by omega
    rw [this] at hle
    omega

/-- `tableauToPlanePartition` inverts `planePartitionToTableau`. -/
private lemma tableauToPlanePartition_planePartitionToTableau {r s t : ℕ} {π : Finset (ℕ × ℕ × ℕ)}
    (hπ' : π ∈ planePartitionsIn r s t) :
    tableauToPlanePartition r s t
        (planePartitionToTableau r s t π (mem_planePartitionsIn.mp hπ').2) = π := by
  obtain ⟨hsub, hπ⟩ := mem_planePartitionsIn.mp hπ'
  ext ⟨h, j, k⟩
  rw [tableauToPlanePartition, mem_filter]
  simp only [planePartitionToTableau_apply]
  constructor
  · rintro ⟨hb, hle⟩
    rw [mem_planeBox] at hb
    have e1 : r - h < r ∧ t - k < t := ⟨by omega, by omega⟩
    simp only [e1, and_self, ↓reduceIte] at hle
    rw [show r - (r - h) = h by omega, show t - (t - k) = k by omega] at hle
    exact (mem_iff_le_card_planeColumn hπ (s := s) (by omega) (by omega)).mpr (by omega)
  · intro hx
    have hb := hsub hx
    refine ⟨hb, ?_⟩
    rw [mem_planeBox] at hb
    have e1 : r - h < r ∧ t - k < t := ⟨by omega, by omega⟩
    simp only [e1, and_self, ↓reduceIte]
    rw [show r - (r - h) = h by omega, show t - (t - k) = k by omega]
    have := (mem_iff_le_card_planeColumn hπ (s := s) (by omega) (by omega)).mp hx
    omega

/-- Entry bounds `i ≤ T i c ≤ i + s` for a tableau with entries below `r + s`. -/
private lemma le_ssyt_entry_le_add {r s t : ℕ} (T : SemistandardYoungTableau (rectangleDiagram r t))
    (hT : ∀ i c, (i, c) ∈ rectangleDiagram r t → T i c < r + s) {i c : ℕ}
    (hc : (i, c) ∈ rectangleDiagram r t) : i ≤ T i c ∧ T i c ≤ i + s := by
  have hc' := mem_rectangleDiagram.mp hc
  refine ⟨SemistandardYoungTableau.le_entry T hc, ?_⟩
  have h1 := add_sub_le_ssyt_of_le T (i := i) (i' := r - 1) (c := c) (by omega)
    (mem_rectangleDiagram.mpr ⟨by omega, hc'.2⟩)
  have h2 := hT (r - 1) c (mem_rectangleDiagram.mpr ⟨by omega, hc'.2⟩)
  omega

/-- `planePartitionToTableau` inverts `tableauToPlanePartition` on bounded tableaux. -/
private lemma planePartitionToTableau_tableauToPlanePartition {r s t : ℕ}
    (T : SemistandardYoungTableau (rectangleDiagram r t))
    (hT : ∀ i c, (i, c) ∈ rectangleDiagram r t → T i c < r + s) :
    planePartitionToTableau r s t (tableauToPlanePartition r s t T)
      (mem_planePartitionsIn.mp (tableauToPlanePartition_mem r s t T)).2 = T := by
  ext i c
  rw [planePartitionToTableau_apply]
  split_ifs with hc
  · have hc' := mem_rectangleDiagram.mpr hc
    obtain ⟨hle1, hle2⟩ := le_ssyt_entry_le_add T hT hc'
    have hf : planeColumn (tableauToPlanePartition r s t T) s (r - i) (t - c) =
        Icc 1 (T i c - i) := by
      ext j
      simp only [planeColumn, tableauToPlanePartition, mem_filter, mem_Icc, mem_planeBox]
      rw [show r - (r - i) = i by omega, show t - (t - c) = c by omega]
      constructor
      · rintro ⟨⟨hj1, _⟩, _, hj⟩; exact ⟨hj1, by omega⟩
      · rintro ⟨hj1, hj2⟩
        exact ⟨⟨hj1, by omega⟩, ⟨by omega, by omega, hj1, by omega, by omega, by omega⟩, by omega⟩
    rw [hf, Nat.card_Icc]
    omega
  · exact (T.zeros (fun h => hc (mem_rectangleDiagram.mp h))).symm

/-- The tableau of a plane partition in `B(r, s, t)` has entries below `r + s`. -/
private lemma planePartitionToTableau_lt {r s t : ℕ} {π : Finset (ℕ × ℕ × ℕ)}
    (hπ : IsPlanePartition π) :
    ∀ i c, (i, c) ∈ rectangleDiagram r t → planePartitionToTableau r s t π hπ i c < r + s := by
  intro i c hc
  rw [mem_rectangleDiagram] at hc
  rw [planePartitionToTableau_apply]
  simp only [hc, and_self, ↓reduceIte]
  have := card_planeColumn_le π s (r - i) (t - c)
  omega

/-- The entry sum of the tableau of a plane partition. -/
private lemma sum_planePartitionToTableau {r s t : ℕ} {π : Finset (ℕ × ℕ × ℕ)}
    (hπ' : π ∈ planePartitionsIn r s t) :
    ∑ x ∈ (rectangleDiagram r t).cells,
        planePartitionToTableau r s t π (mem_planePartitionsIn.mp hπ').2 x.1 x.2 =
      #π + t * ∑ i ∈ range r, i := by
  obtain ⟨hsub, hπ⟩ := mem_planePartitionsIn.mp hπ'
  have hcells : (rectangleDiagram r t).cells = range r ×ˢ range t := rfl
  rw [hcells, sum_product]
  have h1 : ∀ i ∈ range r, ∑ c ∈ range t, planePartitionToTableau r s t π hπ i c =
      ∑ c ∈ range t, #(planeColumn π s (r - i) (t - c)) + t * i := by
    intro i hi
    rw [mem_range] at hi
    rw [show t * i = ∑ c ∈ range t, i by simp, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [mem_range] at hc
    rw [planePartitionToTableau_apply]
    simp only [hi, hc, and_self, ↓reduceIte]
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum]
  congr 1
  -- #π as a sum of fibers
  rw [card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ × ℕ => (x.1, x.2.2))
    (t := Icc 1 r ×ˢ Icc 1 t)]
  · rw [sum_product]
    refine sum_nbij' (fun i => r - i) (fun h => r - h) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; omega
    · intro h hh; simp at hh ⊢; omega
    · intro i hi; simp at hi; omega
    · intro h hh; simp at hh; omega
    · intro i hi
      simp only [mem_range] at hi
      refine sum_nbij' (fun c => t - c) (fun k => t - k) ?_ ?_ ?_ ?_ ?_
      · intro c hc; simp at hc ⊢; omega
      · intro k hk; simp at hk ⊢; omega
      · intro c hc; simp at hc; omega
      · intro k hk; simp at hk; omega
      · intro c hc
        simp only [mem_range] at hc
        refine card_nbij' (fun j => (r - i, j, t - c)) (fun x => x.2.1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [planeColumn, mem_coe, mem_filter] at hj
          simp [hj.2]
        · rintro ⟨h, j, k⟩ hx
          simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx
          obtain ⟨hx, rfl, rfl⟩ := hx
          have := mem_planeBox.mp (hsub hx)
          simp only [planeColumn, mem_coe, mem_filter, mem_Icc]
          exact ⟨⟨this.2.2.1, this.2.2.2.1⟩, hx⟩
        · intro j _; rfl
        · rintro ⟨h, j, k⟩ hx
          simp only [mem_coe, mem_filter, Prod.mk.injEq] at hx
          obtain ⟨_, rfl, rfl⟩ := hx
          rfl
  · rintro ⟨h, j, k⟩ hx
    have := mem_planeBox.mp (hsub hx)
    simp only [mem_coe, mem_product, mem_Icc]
    omega

/-- A product over pairs `i < j` in `Fin N` as a double product over `range N`. -/
private lemma prod_fin_Ioi_eq_prod_range_ite {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, f i j =
      ∏ i ∈ range N, ∏ j ∈ range N, if i < j then f i j else 1 := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range N, if i < j then f i j else 1)]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => if (i : ℕ) < j then f i j else 1), ← prod_filter]
  refine prod_congr ?_ fun _ _ => rfl
  ext j; simp

/-- A sum over pairs `i < j` in `Fin N` as a double sum over `range N`. -/
private lemma sum_fin_Ioi_eq_sum_range_ite (N : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, f i j =
      ∑ i ∈ range N, ∑ j ∈ range N, if i < j then f i j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range N, if i < j then f i j else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) < j then f i j else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp

/-- `1 - X ^ m ≠ 0` in `ℤ[X]` for `m > 0`. -/
private lemma one_sub_X_pow_ne_zero {m : ℕ} (hm : 0 < m) : (1 - X ^ m : ℤ[X]) ≠ 0 := by
  have := X_pow_sub_C_ne_zero (R := ℤ) hm 1
  rw [map_one] at this
  intro h; apply this; rw [← neg_sub, h, neg_zero]

/-- Vandermonde product for a strictly decreasing exponent sequence. -/
private lemma prod_X_pow_sub_X_pow_of_strictAnti (N : ℕ) (α : ℕ → ℕ)
    (hα : ∀ i j, i < j → j < N → α j < α i) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, ((X : ℤ[X]) ^ α j - X ^ α i) =
      X ^ (∑ i : Fin N, ∑ j ∈ Ioi i, α j) *
        ∏ i ∈ range N, ∏ j ∈ range N, if i < j then (1 - X ^ (α i - α j)) else 1 := by
  rw [← prod_fin_Ioi_eq_prod_range_ite N (fun i j => 1 - (X : ℤ[X]) ^ (α i - α j)),
      ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hij : (i : ℕ) < j := by simpa using hj
  have := hα i j hij j.isLt
  rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' this.le]

/-- Splitting the pairs `i < j` into the cross pairs `i < r ≤ j` and the rest. -/
private lemma prod_range_ite_lt_split {M : Type*} [CommMonoid M] (N r : ℕ) (hr : r ≤ N)
    (F : ℕ → ℕ → M) :
    ∏ i ∈ range N, ∏ j ∈ range N, (if i < j then F i j else 1) =
      (∏ i ∈ range N, ∏ j ∈ range N, if i < j ∧ ¬(i < r ∧ r ≤ j) then F i j else 1) *
        ∏ i ∈ range r, ∏ j ∈ Ico r N, F i j := by
  have hc : ∏ i ∈ range N, ∏ j ∈ range N, (if i < j ∧ (i < r ∧ r ≤ j) then F i j else 1) =
      ∏ i ∈ range r, ∏ j ∈ Ico r N, F i j := by
    have h1 : ∀ i ∈ range N, ∏ j ∈ range N, (if i < j ∧ (i < r ∧ r ≤ j) then F i j else 1) =
        if i < r then ∏ j ∈ Ico r N, F i j else 1 := by
      intro i _
      split_ifs with hi
      · rw [← prod_filter]
        refine prod_congr ?_ fun _ _ => rfl
        ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
      · exact prod_eq_one fun j _ => by split_ifs with h; exacts [absurd h.2.1 hi, rfl]
    rw [prod_congr rfl h1, ← prod_filter]
    refine prod_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_range]; omega
  rw [← hc, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i < r ∧ r ≤ j
  · have : i < j := by omega
    simp [h, this]
  · simp [h]

/-- The Vandermonde algebra behind MacMahon's formula: the bialternant identity for the
rectangle `r × t` in `r + s` variables at `xₖ = Xᵏ`, reduced to the cross pairs. -/
private lemma bialternant_rectangle_cross (r s t : ℕ) (G : ℤ[X])
    (h : X ^ (∑ i : Fin (r + s), ∑ j ∈ Ioi i, (if (j : ℕ) < r then t else 0)) * G *
        ∏ i : Fin (r + s), ∏ j ∈ Ioi i,
          ((X : ℤ[X]) ^ (r + s - 1 - (j : ℕ)) - X ^ (r + s - 1 - (i : ℕ))) =
      ∏ i : Fin (r + s), ∏ j ∈ Ioi i,
          ((X : ℤ[X]) ^ ((if (j : ℕ) < r then t else 0) + (r + s - 1 - (j : ℕ))) -
            X ^ ((if (i : ℕ) < r then t else 0) + (r + s - 1 - (i : ℕ))))) :
    G * ∏ i ∈ range r, ∏ j ∈ Ico r (r + s), (1 - (X : ℤ[X]) ^ (j - i)) =
      ∏ i ∈ range r, ∏ j ∈ Ico r (r + s), (1 - (X : ℤ[X]) ^ (t + j - i)) := by
  set N := r + s with hN
  set g : ℕ → ℕ := fun i => if i < r then t else 0 with hg
  set δ : ℕ → ℕ := fun i => N - 1 - i with hδ
  set β : ℕ → ℕ := fun i => g i + δ i with hβ
  have hδd : ∀ i j, i < j → j < N → δ j < δ i := fun i j hij hj => by simp only [hδ]; omega
  have hβd : ∀ i j, i < j → j < N → β j < β i := fun i j hij hj => by
    simp only [hβ, hδ, hg]; split_ifs <;> omega
  have h' := h
  change X ^ (∑ i : Fin N, ∑ j ∈ Ioi i, g j) * G *
      ∏ i : Fin N, ∏ j ∈ Ioi i, ((X : ℤ[X]) ^ δ j - X ^ δ i) =
    ∏ i : Fin N, ∏ j ∈ Ioi i, ((X : ℤ[X]) ^ β j - X ^ β i) at h'
  rw [prod_X_pow_sub_X_pow_of_strictAnti N δ hδd, prod_X_pow_sub_X_pow_of_strictAnti N β hβd] at h'
  have hE : ∑ i : Fin N, ∑ j ∈ Ioi i, β j =
      ∑ i : Fin N, ∑ j ∈ Ioi i, δ j + ∑ i : Fin N, ∑ j ∈ Ioi i, g j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [hβ]; ring
  have hr : r ≤ N := by omega
  rw [hE, prod_range_ite_lt_split N r hr, prod_range_ite_lt_split N r hr] at h'
  have hC : (∏ i ∈ range N, ∏ j ∈ range N,
        if i < j ∧ ¬(i < r ∧ r ≤ j) then (1 - (X : ℤ[X]) ^ (β i - β j)) else 1) =
      ∏ i ∈ range N, ∏ j ∈ range N,
        if i < j ∧ ¬(i < r ∧ r ≤ j) then (1 - (X : ℤ[X]) ^ (δ i - δ j)) else 1 := by
    refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    simp only [mem_range] at hi hj
    split_ifs with hc
    · congr 2; simp only [hβ, hg, hδ]; split_ifs <;> omega
    · rfl
  rw [hC] at h'
  set C := ∏ i ∈ range N, ∏ j ∈ range N,
        if i < j ∧ ¬(i < r ∧ r ≤ j) then (1 - (X : ℤ[X]) ^ (δ i - δ j)) else 1 with hCdef
  have hC0 : C ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mpr fun j hj => ?_
    simp only [mem_range] at hi hj
    split_ifs with hc
    · exact one_sub_X_pow_ne_zero (by simp only [hδ]; omega)
    · exact one_ne_zero
  have hX : (X : ℤ[X]) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, δ j + ∑ i : Fin N, ∑ j ∈ Ioi i, g j) * C ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) hC0
  have key : (X : ℤ[X]) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, δ j + ∑ i : Fin N, ∑ j ∈ Ioi i, g j) * C *
      (G * ∏ i ∈ range r, ∏ j ∈ Ico r N, (1 - (X : ℤ[X]) ^ (δ i - δ j))) =
      (X : ℤ[X]) ^ (∑ i : Fin N, ∑ j ∈ Ioi i, δ j + ∑ i : Fin N, ∑ j ∈ Ioi i, g j) * C *
      ∏ i ∈ range r, ∏ j ∈ Ico r N, (1 - (X : ℤ[X]) ^ (β i - β j)) := by
    linear_combination h'
  have key2 := mul_left_cancel₀ hX key
  convert key2 using 1
  · congr 1
    refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    simp only [mem_range, mem_Ico] at hi hj
    congr 2; simp only [hδ]; omega
  · refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
    simp only [mem_range, mem_Ico] at hi hj
    congr 2; simp only [hβ, hδ, hg]; split_ifs <;> omega

/-- An alternant evaluated at the geometric progression `xₖ = Xᵏ` is a Vandermonde product. -/
private lemma eval_X_pow_alternant {N : ℕ} (α : Fin N → ℕ) :
    MvPolynomial.eval (fun k : Fin N => (X : ℤ[X]) ^ (k : ℕ))
        (TauCeti.alternant (Fin N) ℤ[X] α) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, ((X : ℤ[X]) ^ α j - X ^ α i) := by
  rw [TauCeti.alternant_def, RingHom.map_det, ← Matrix.det_vandermonde, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.vandermonde, ← pow_mul, mul_comm]

/-- The monomial of a tableau at a geometric progression. -/
private lemma prod_X_pow_weight {N : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT N μ) :
    ∏ k : Fin N, ((X : ℤ[X]) ^ (k : ℕ)) ^ TauCeti.BoundedSSYT.weight T k =
      X ^ (∑ x ∈ μ.cells, T.1 x.1 x.2) := by
  simp only [← pow_mul]
  rw [prod_pow_eq_pow_sum]
  congr 1
  simp only [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => k * #(μ.cells.filter fun c => T.1 c.1 c.2 = k)) N,
    ← sum_fiberwise_of_maps_to (g := fun c : ℕ × ℕ => T.1 c.1 c.2) (t := range N)
      (fun c hc => mem_range.mpr
        (TauCeti.BoundedSSYT.entry_lt T ((YoungDiagram.mem_cells _).mp hc)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (g := fun _ => k) (fun c hc => (mem_filter.mp hc).2), sum_const, smul_eq_mul,
    mul_comm]

/-- The exponent `∑_{i<j} λ_j` for the rectangle `r × t`. -/
private lemma sum_rectangle_exponent (r s t : ℕ) :
    ∑ i : Fin (r + s), ∑ j ∈ Ioi i, (if (j : ℕ) < r then t else 0) = t * ∑ i ∈ range r, i := by
  rw [sum_fin_Ioi_eq_sum_range_ite (r + s) (fun _ j => if j < r then t else 0), sum_comm]
  have : ∀ j ∈ range (r + s), (∑ i ∈ range (r + s), if i < j then (if j < r then t else 0) else 0) =
      if j < r then t * j else 0 := by
    intro j hj
    rw [mem_range] at hj
    rw [← sum_filter, sum_const, smul_eq_mul]
    have : #((range (r + s)).filter (· < j)) = j := by
      rw [show (range (r + s)).filter (· < j) = range j by
        ext i; simp only [mem_filter, mem_range]; omega, card_range]
    rw [this]
    split_ifs <;> ring
  rw [sum_congr rfl this, ← sum_filter, mul_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_filter, mem_range]; omega

/-- MacMahon's box formula as a polynomial identity (proof via Jacobi's bialternant formula). -/
lemma sum_planePartitionsIn_X_pow_mul_prod (r s t : ℕ) :
    (∑ π ∈ planePartitionsIn r s t, (X : ℤ[X]) ^ #π) *
        ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, (1 - (X : ℤ[X]) ^ (h + k - 1)) =
      ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, (1 - (X : ℤ[X]) ^ (h + k + t - 1)) := by
  set N := r + s with hN
  have hcol : (rectangleDiagram r t).colLen 0 ≤ N := by
    by_contra h
    push Not at h
    have := YoungDiagram.mem_iff_lt_colLen.mpr h
    rw [mem_rectangleDiagram] at this; omega
  have hrow : ∀ i, (rectangleDiagram r t).rowLen i = if i < r then t else 0 := by
    intro i
    apply le_antisymm
    · by_contra h
      push Not at h
      have := YoungDiagram.mem_iff_lt_rowLen.mpr h
      rw [mem_rectangleDiagram] at this
      split_ifs at this with hi <;> omega
    · split_ifs with hi
      · by_contra h
        push Not at h
        have := (mem_rectangleDiagram (r := r) (t := t) (i := i)
          (c := (rectangleDiagram r t).rowLen i)).mpr ⟨hi, h⟩
        exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp this) (lt_irrefl _)
      · exact Nat.zero_le _
  have hb := congrArg (MvPolynomial.eval (fun k : Fin N => (X : ℤ[X]) ^ (k : ℕ)))
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℤ[X]) N (rectangleDiagram r t) hcol)
  rw [map_mul, eval_X_pow_alternant, eval_X_pow_alternant, TauCeti.eval_diagramSchurPoly] at hb
  simp only [YoungDiagram.betaNumber_def, hrow, prod_X_pow_weight] at hb
  -- the tableau sum
  have hsum : ∑ T : TauCeti.BoundedSSYT N (rectangleDiagram r t),
      (X : ℤ[X]) ^ (∑ x ∈ (rectangleDiagram r t).cells, T.1 x.1 x.2) =
      X ^ (t * ∑ i ∈ range r, i) * ∑ π ∈ planePartitionsIn r s t, (X : ℤ[X]) ^ #π := by
    rw [mul_sum]
    symm
    refine sum_bij' (fun π hπ => ⟨planePartitionToTableau r s t π (mem_planePartitionsIn.mp hπ).2,
        planePartitionToTableau_lt _⟩) (fun T _ => tableauToPlanePartition r s t T.1)
            (fun _ _ => mem_univ _)
      (fun T _ => tableauToPlanePartition_mem r s t T.1)
          (fun π hπ => tableauToPlanePartition_planePartitionToTableau hπ)
      (fun T _ => Subtype.ext (planePartitionToTableau_tableauToPlanePartition T.1 T.2)) ?_
    intro π hπ
    rw [← pow_add]
    exact congrArg _ (by rw [sum_planePartitionToTableau hπ]; ring)
  rw [hsum, ← sum_rectangle_exponent r s t] at hb
  have key := bialternant_rectangle_cross r s t _ hb
  convert key using 1
  · congr 1
    refine prod_nbij' (fun h => r - h) (fun i => r - i) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp at hh ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro h hh; simp at hh; omega
    · intro i hi; simp at hi; omega
    · intro h hh
      simp only [mem_Icc] at hh
      refine prod_nbij' (fun k => k + r - 1) (fun j => j + 1 - r) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp at hk ⊢; omega
      · intro j hj; simp at hj ⊢; omega
      · intro k hk; simp at hk; omega
      · intro j hj; simp at hj; omega
      · intro k hk
        simp only [mem_Icc] at hk
        congr 2; omega
  · refine prod_nbij' (fun h => r - h) (fun i => r - i) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp at hh ⊢; omega
    · intro i hi; simp at hi ⊢; omega
    · intro h hh; simp at hh; omega
    · intro i hi; simp at hi; omega
    · intro h hh
      simp only [mem_Icc] at hh
      refine prod_nbij' (fun k => k + r - 1) (fun j => j + 1 - r) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp at hk ⊢; omega
      · intro j hj; simp at hj ⊢; omega
      · intro k hk; simp at hk; omega
      · intro j hj; simp at hj; omega
      · intro k hk
        simp only [mem_Icc] at hk
        congr 2; omega

/-- Telescoping product in a field. -/
lemma prod_Icc_div_sub_one {K : Type*} [Field K] (f : ℕ → K) (t : ℕ) (hf : ∀ k ≤ t, f k ≠ 0) :
    ∏ k ∈ Icc 1 t, f k / f (k - 1) = f t / f 0 := by
  induction t with
  | zero => simp [div_self (hf 0 le_rfl)]
  | succ n ih =>
    have h0 : f 0 ≠ 0 := hf 0 (by omega)
    rw [prod_Icc_succ_top (by omega), ih fun k hk => hf k (by omega), Nat.add_sub_cancel]
    have hn : f n ≠ 0 := hf n (by omega)
    field_simp

/-- The counting form: `#PP(r,s,t) ∏ (h+k-1) = ∏ (h+k+t-1)`. -/
lemma card_planePartitionsIn_mul_prod (r s t : ℕ) :
    ((planePartitionsIn r s t).card : ℚ) * ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, ((h + k - 1 : ℕ) : ℚ) =
      ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, ((h + k + t - 1 : ℕ) : ℚ) := by
  have hp := sum_planePartitionsIn_X_pow_mul_prod r s t
  simp only [← mul_neg_geom_sum (X : ℤ[X]), prod_mul_distrib, prod_const, Nat.card_Icc,
    Nat.add_sub_cancel] at hp
  have hne : ((1 - X : ℤ[X]) ^ s) ^ r ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by simpa using one_sub_X_pow_ne_zero (m := 1) one_pos))
  have hp' : (∑ π ∈ planePartitionsIn r s t, (X : ℤ[X]) ^ #π) *
      ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, ∑ i ∈ range (h + k - 1), (X : ℤ[X]) ^ i =
      ∏ h ∈ Icc 1 r, ∏ k ∈ Icc 1 s, ∑ i ∈ range (h + k + t - 1), (X : ℤ[X]) ^ i := by
    apply mul_left_cancel₀ hne
    linear_combination hp
  have := congrArg (Polynomial.aeval (1 : ℚ)) hp'
  simpa [map_prod, map_sum] using this

/-- Box product equals the double product (rational form). -/
lemma prod_planeBox_div_eq_prod_Icc (r s t : ℕ) :
    ∏ x ∈ planeBox r s t, ((x.1 + x.2.1 + x.2.2 - 1 : ℚ) / (x.1 + x.2.1 + x.2.2 - 2)) =
      ∏ h ∈ Icc 1 r, ∏ j ∈ Icc 1 s, ((h + j + t - 1 : ℚ) / (h + j - 1)) := by
  rw [planeBox, prod_product]
  refine prod_congr rfl fun h hh => ?_
  rw [prod_product]
  refine prod_congr rfl fun j hj => ?_
  simp only [mem_Icc] at hh hj
  have := prod_Icc_div_sub_one (fun k : ℕ => (h + j + k - 1 : ℚ)) t (fun k _ => by
    have : (1 : ℚ) ≤ h := by exact_mod_cast hh.1
    have : (1 : ℚ) ≤ j := by exact_mod_cast hj.1
    have : (0 : ℚ) ≤ k := by positivity
    intro h0; linarith)
  simp only [Nat.cast_zero, add_zero] at this
  rw [← this]
  refine prod_congr rfl fun k hk => ?_
  simp only [mem_Icc] at hk
  rw [Nat.cast_sub hk.1]
  ring_nf

end MacMahonBox

end DLMF.Combinatorics

end

end
