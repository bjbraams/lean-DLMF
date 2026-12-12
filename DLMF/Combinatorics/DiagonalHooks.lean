/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.Combinatorics.Young.Partitions
import DLMF.Combinatorics.Staircase
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin


/-!
# Diagonal hooks of self-conjugate partitions

Andrews, Askey and Roy, *Special Functions*, §11.5, pp. 563–566.
A symmetric Young diagram is the disjoint union of its diagonal hooks.
Their odd lengths decrease along the diagonal. Conversely, a decreasing
list of odd lengths determines nested row endpoints and a symmetric diagram.
-/

public noncomputable section

open Finset YoungDiagram
open scoped Classical

namespace DLMF.Combinatorics

/-- The multiset of hook lengths of diagonal cells in the partition's Young diagram.
Andrews–Askey–Roy, §11.5. Cells use zero-based row and column indices. -/
@[expose]
def diagonalHookLengths {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  ((Multiset.range n).filter (fun i => (i, i) ∈ YoungDiagram.ofPartition p)).map
    (fun i => (YoungDiagram.ofPartition p).rowLen i +
      (YoungDiagram.ofPartition p).colLen i - (2 * i + 1))

/-- The finite definition of the diagonal hook multiset. -/
theorem diagonalHookLengths_def {n : ℕ} (p : Nat.Partition n) :
    diagonalHookLengths p =
      ((Multiset.range n).filter (fun i => (i, i) ∈ YoungDiagram.ofPartition p)).map
        (fun i => (YoungDiagram.ofPartition p).rowLen i +
          (YoungDiagram.ofPartition p).colLen i - (2 * i + 1)) := rfl

/-- Membership in the hook multiset is witnessed by an actual diagonal cell. -/
theorem mem_diagonalHookLengths_iff {n a : ℕ} (p : Nat.Partition n) :
    a ∈ diagonalHookLengths p ↔ ∃ i, i < n ∧ (i, i) ∈ YoungDiagram.ofPartition p ∧
      (YoungDiagram.ofPartition p).rowLen i + (YoungDiagram.ofPartition p).colLen i -
        (2 * i + 1) = a := by
  simp [diagonalHookLengths, Multiset.mem_map, Multiset.mem_filter, and_assoc]

/-- A diagonal cell index is below the diagram size. -/
private theorem diag_index_lt_card {μ : YoungDiagram} {i : ℕ} (hi : (i, i) ∈ μ) :
    i < μ.card := by
  refine (mem_iff_lt_rowLen.mp hi).trans_le ?_
  rw [rowLen_eq_card]
  exact card_le_card fun c hc => (mem_row_iff.mp hc).1

/-- Every finite diagram omits some diagonal cell. -/
private theorem exists_missing_diag (μ : YoungDiagram) : ∃ i : ℕ, (i, i) ∉ μ :=
  ⟨μ.card, fun h => (lt_irrefl _ (diag_index_lt_card h))⟩

/-- Number of occupied diagonal positions. -/
private def diagLength (μ : YoungDiagram) : ℕ :=
  Nat.find (exists_missing_diag μ)

/-- Diagonal membership is equivalent to lying below the diagonal length. -/
private theorem mem_diag_iff {μ : YoungDiagram} {i : ℕ} :
    (i, i) ∈ μ ↔ i < diagLength μ := by
  constructor
  · intro hi
    by_contra! h
    exact Nat.find_spec (exists_missing_diag μ) (μ.up_left_mem h h hi)
  · intro hi
    exact not_not.mp (Nat.find_min (exists_missing_diag μ) hi)

/-- The diagonal length cannot exceed the diagram size. -/
private theorem diagLength_le_card (μ : YoungDiagram) : diagLength μ ≤ μ.card :=
  Nat.find_min' (exists_missing_diag μ) (fun h => (lt_irrefl _ (diag_index_lt_card h)))

/-- Rows and columns have equal lengths for a self-conjugate diagram. -/
private theorem colLen_eq_rowLen {μ : YoungDiagram} (h : μ.transpose = μ) (i : ℕ) :
    μ.colLen i = μ.rowLen i := by
  rw [← rowLen_transpose, h]

/-- Membership in a symmetric diagram via the nearer diagonal row. -/
private theorem mem_iff_diagonal_row (μ : YoungDiagram) (h : μ.transpose = μ) (i j : ℕ) :
    (i, j) ∈ μ ↔ min i j < diagLength μ ∧ max i j < μ.rowLen (min i j) := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij, mem_iff_lt_rowLen]
    exact ⟨fun h => ⟨mem_diag_iff.mp (mem_iff_lt_rowLen.mpr (hij.trans_lt h)), h⟩, And.right⟩
  · have hs : (i, j) ∈ μ ↔ (j, i) ∈ μ := by
      nth_rw 1 [← h]
      exact mem_transpose
    rw [hs, min_eq_right hji, max_eq_left hji, mem_iff_lt_rowLen]
    exact ⟨fun h => ⟨mem_diag_iff.mp (mem_iff_lt_rowLen.mpr (hji.trans_lt h)), h⟩, And.right⟩

/-- Size of the hook based at a diagonal cell. -/
private def diagonalHookSize (μ : YoungDiagram) (i : ℕ) : ℕ :=
  2 * (μ.rowLen i - (i + 1)) + 1

/-- List of diagonal hook sizes in order. -/
private def diagonalHookList (μ : YoungDiagram) : List ℕ :=
  List.ofFn (fun i : Fin (diagLength μ) => diagonalHookSize μ i.val)

/-- Later diagonal hooks are strictly smaller. -/
private theorem diagonalHookSize_strict {μ : YoungDiagram} {i j : ℕ}
    (hij : i < j) (hj : j < diagLength μ) :
    diagonalHookSize μ j < diagonalHookSize μ i := by
  have hh := μ.rowLen_anti i j hij.le
  have h := mem_iff_lt_rowLen.mp (mem_diag_iff.mpr hj)
  unfold diagonalHookSize
  omega

/-- The diagonal hook list is strictly decreasing. -/
private theorem diagonalHookList_strict (μ : YoungDiagram) :
    (diagonalHookList μ).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  simp only [diagonalHookList, List.length_ofFn, List.getElem_ofFn]
  intro i j _ hj hij
  exact diagonalHookSize_strict hij hj

/-- Symmetric diagonal hooks have odd size. -/
private theorem diagonalHookList_odd (μ : YoungDiagram) {a : ℕ}
    (ha : a ∈ diagonalHookList μ) : Odd a := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨μ.rowLen i.val - (i.val + 1), rfl⟩

/-- Cells forming a diagonal hook with specified endpoints. -/
private def diagonalHookCells (u v i : ℕ) : Finset (ℕ × ℕ) :=
  (({i} : Finset ℕ) ×ˢ Ico i u) ∪ (Ico (i + 1) v ×ˢ ({i} : Finset ℕ))

/-- Coordinate characterization of a diagonal hook. -/
private theorem mem_diagonalHookCells {u v i a b : ℕ} :
    (a, b) ∈ diagonalHookCells u v i ↔
      (a = i ∧ i ≤ b ∧ b < u) ∨ (i + 1 ≤ a ∧ a < v ∧ b = i) := by
  simp only [diagonalHookCells, mem_union, mem_product, mem_singleton, mem_Ico, and_assoc]

/-- Symmetric hook membership via the minimum and maximum coordinates. -/
private theorem mem_diagonalHookCells_symm {u i a b : ℕ} :
    (a, b) ∈ diagonalHookCells u u i ↔ min a b = i ∧ max a b < u := by
  rw [mem_diagonalHookCells]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    omega
  · rw [min_eq_right hba, max_eq_left hba]
    omega

/-- Cardinality formula for a diagonal hook. -/
private theorem card_diagonalHookCells (u v i : ℕ) :
    (diagonalHookCells u v i).card = u - i + (v - (i + 1)) := by
  unfold diagonalHookCells
  have hd : Disjoint (({i} : Finset ℕ) ×ˢ Ico i u) (Ico (i + 1) v ×ˢ ({i} : Finset ℕ)) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton, mem_Ico] at h1 h2
    omega
  rw [card_union_of_disjoint hd]
  simp

/-- The smaller coordinate indexes the hook containing a diagram cell. -/
private theorem diagonalHook_fiber (μ : YoungDiagram) (hμ : μ.transpose = μ) (i : ℕ) :
    μ.cells.filter (fun c => min c.1 c.2 = i) =
      diagonalHookCells (μ.rowLen i) (μ.rowLen i) i := by
  ext ⟨a, b⟩
  rw [mem_filter, mem_cells, mem_diagonalHookCells_symm, mem_iff_diagonal_row μ hμ]
  constructor
  · rintro ⟨⟨_, hx⟩, h⟩
    exact ⟨h, h ▸ hx⟩
  · rintro ⟨h, hx⟩
    have H : min a b ≤ max a b := (min_le_left _ _).trans (le_max_left _ _)
    refine ⟨⟨?_, ?_⟩, h⟩
    · apply mem_diag_iff.mp
      apply mem_iff_lt_rowLen.mpr
      exact H.trans_lt (h.symm ▸ hx)
    · exact h.symm ▸ hx

/-- Diagonal hook sizes sum to the diagram size. -/
private theorem sum_diagonalHookList (μ : YoungDiagram) (hμ : μ.transpose = μ) :
    (diagonalHookList μ).sum = μ.card := by
  have hcount : μ.card = ∑ i ∈ range (diagLength μ),
      (μ.cells.filter (fun c => min c.1 c.2 = i)).card := by
    apply card_eq_sum_card_fiberwise
    rintro ⟨a, b⟩ hab
    change min a b ∈ range (diagLength μ)
    exact mem_range.mpr ((mem_iff_diagonal_row μ hμ a b).mp hab).1
  unfold diagonalHookList
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range, hcount]
  refine sum_congr rfl fun i hi => ?_
  rw [diagonalHook_fiber μ hμ, card_diagonalHookCells]
  have h : i < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_diag_iff.mpr (mem_range.mp hi))
  unfold diagonalHookSize
  omega

/-- Multiset representation of the diagonal hook sizes. -/
private theorem diagonalHookList_coe (p : ℕ) (μ : YoungDiagram) (hμ : μ.transpose = μ)
    (hp : μ.card = p) :
    (↑(diagonalHookList μ) : Multiset ℕ) =
      ((Multiset.range p).filter (fun i => (i, i) ∈ μ)).map
        (fun i => μ.rowLen i + μ.colLen i - (2 * i + 1)) := by
  have hfilter : (Multiset.range p).filter (fun i => (i, i) ∈ μ) =
      Multiset.range (diagLength μ) := by
    apply (Multiset.Nodup.ext ((Multiset.nodup_range p).filter _) (Multiset.nodup_range _)).mpr
    intro i
    simp only [Multiset.mem_filter, Multiset.mem_range, mem_diag_iff]
    exact ⟨And.right, fun hi => ⟨hi.trans_le (hp ▸ diagLength_le_card μ), hi⟩⟩
  rw [hfilter]
  have hMap : ∀ i ∈ Multiset.range (diagLength μ),
      μ.rowLen i + μ.colLen i - (2 * i + 1) = diagonalHookSize μ i := by
    intro i hi
    have h := mem_iff_lt_rowLen.mp (mem_diag_iff.mpr (Multiset.mem_range.mp hi))
    rw [colLen_eq_rowLen hμ]
    unfold diagonalHookSize
    omega
  rw [Multiset.map_congr rfl hMap, ← Multiset.coe_range, Multiset.map_coe]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  apply List.ext_getElem (by simp [diagonalHookList])
  intro i _ _
  simp [diagonalHookList]


/-- Exclusive endpoint computed from an odd hook size. -/
private def hookEnd (L : List ℕ) (i : ℕ) : ℕ :=
  if h : i < L.length then i + 1 + L[i] / 2 else 0

/-- Endpoint formula at a valid list index. -/
private theorem hookEnd_eq {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    hookEnd L i = i + 1 + L[i] / 2 := by simp [hookEnd, hi]

/-- Endpoints decrease weakly along a strictly decreasing odd hook list. -/
private theorem hookEnd_anti {L : List ℕ} (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    hookEnd L j ≤ hookEnd L i := by
  have hadj {k : ℕ} (hk : k + 1 < L.length) : hookEnd L (k + 1) ≤ hookEnd L k := by
    have hk' : k < L.length := by omega
    have h := List.pairwise_iff_getElem.mp hS k (k + 1) hk' hk (by omega)
    obtain ⟨a, ha⟩ := hO L[k] (List.getElem_mem hk')
    obtain ⟨b, hb⟩ := hO L[k + 1] (List.getElem_mem hk)
    rw [hookEnd_eq hk, hookEnd_eq hk']
    omega
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (hadj hj).trans (ih (Nat.lt_of_succ_lt hj))

/-- Cells reconstructed from the hook lengths. -/
private def hookDiagramCells (L : List ℕ) : Finset (ℕ × ℕ) :=
  (range L.length).biUnion fun i => diagonalHookCells (hookEnd L i) (hookEnd L i) i

/-- Coordinate criterion for membership in the reconstructed cells. -/
private theorem mem_hookDiagramCells {L : List ℕ} {a b : ℕ} :
    (a, b) ∈ hookDiagramCells L ↔
      min a b < L.length ∧ max a b < hookEnd L (min a b) := by
  constructor
  · intro h
    obtain ⟨i, hi, hC⟩ := mem_biUnion.mp h
    obtain ⟨rfl, hM⟩ := mem_diagonalHookCells_symm.mp hC
    exact ⟨mem_range.mp hi, hM⟩
  · rintro ⟨hi, hM⟩
    exact mem_biUnion.mpr ⟨min a b, mem_range.mpr hi, mem_diagonalHookCells_symm.mpr ⟨rfl, hM⟩⟩

/-- Young diagram reconstructed from decreasing odd hooks. -/
private def diagramOfHookList (L : List ℕ) (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) : YoungDiagram where
  cells := hookDiagramCells L
  isLowerSet := by
    rintro ⟨c, d⟩ ⟨a, b⟩ hcd h
    change a ≤ c ∧ b ≤ d at hcd
    obtain ⟨hi, hM⟩ := mem_hookDiagramCells.mp h
    have hmin : min a b ≤ min c d := min_le_min hcd.1 hcd.2
    have hmax : max a b ≤ max c d := max_le_max hcd.1 hcd.2
    exact mem_hookDiagramCells.mpr ⟨hmin.trans_lt hi,
      (hmax.trans_lt hM).trans_le (hookEnd_anti hS hO hmin hi)⟩

/-- Membership via diagonal index and reconstructed endpoint. -/
private theorem mem_diagramOfHookList {L : List ℕ} {hS : L.Pairwise (· > ·)}
    {hO : ∀ a ∈ L, Odd a} {a b : ℕ} :
    (a, b) ∈ diagramOfHookList L hS hO ↔
      min a b < L.length ∧ max a b < hookEnd L (min a b) :=
  mem_hookDiagramCells

/-- The reconstructed diagram is symmetric. -/
private theorem diagramOfHookList_transpose (L : List ℕ) (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) :
    (diagramOfHookList L hS hO).transpose = diagramOfHookList L hS hO := by
  have H (a b : ℕ) : (b, a) ∈ diagramOfHookList L hS hO ↔ (a, b) ∈ diagramOfHookList L hS hO := by
    rw [mem_diagramOfHookList, mem_diagramOfHookList, min_comm b a, max_comm b a]
  apply YoungDiagram.ext
  ext ⟨a, b⟩
  simp only [mem_cells, mem_transpose, Prod.swap_prod_mk]
  exact H a b

/-- Reconstruction gives one diagonal cell per hook. -/
private theorem diagLength_diagramOfHookList (L : List ℕ) (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) :
    diagLength (diagramOfHookList L hS hO) = L.length := by
  have h (i : ℕ) : i < diagLength (diagramOfHookList L hS hO) ↔ i < L.length := by
    rw [← mem_diag_iff, mem_diagramOfHookList, min_self, max_self]
    exact ⟨And.left, fun hi => ⟨hi, by rw [hookEnd_eq hi]; omega⟩⟩
  apply le_antisymm
  · by_contra! hlt
    exact (lt_irrefl _ ((h L.length).mp hlt))
  · by_contra! hlt
    exact (lt_irrefl _ ((h _).mpr hlt))

/-- Row length at each reconstructed diagonal position. -/
private theorem rowLen_diagramOfHookList {L : List ℕ} (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) {i : ℕ} (hi : i < L.length) :
    (diagramOfHookList L hS hO).rowLen i = hookEnd L i := by
  have h (j : ℕ) : j < (diagramOfHookList L hS hO).rowLen i ↔ j < hookEnd L i := by
    rw [← mem_iff_lt_rowLen, mem_diagramOfHookList]
    rcases le_total i j with hij | hji
    · simp [min_eq_left hij, max_eq_right hij, hi]
    · have hJ : j < L.length := hji.trans_lt hi
      have hI : i < hookEnd L i := by rw [hookEnd_eq hi]; omega
      have hM : i < hookEnd L j := hI.trans_le (hookEnd_anti hS hO hji hi)
      simp [min_eq_right hji, max_eq_left hji, hJ, hM, hji.trans_lt hI]
  apply le_antisymm
  · by_contra! hlt
    exact (lt_irrefl _ ((h _).mp hlt))
  · by_contra! hlt
    exact (lt_irrefl _ ((h _).mpr hlt))

/-- Taking diagonal hooks recovers the original list. -/
private theorem diagonalHookList_diagramOfHookList {L : List ℕ} (hS : L.Pairwise (· > ·))
    (hO : ∀ a ∈ L, Odd a) :
    diagonalHookList (diagramOfHookList L hS hO) = L := by
  apply List.ext_getElem (by simp [diagonalHookList, diagLength_diagramOfHookList])
  intro i _ hi
  simp only [diagonalHookList, List.getElem_ofFn, diagonalHookSize]
  rw [rowLen_diagramOfHookList hS hO hi, hookEnd_eq hi]
  obtain ⟨k, hk⟩ := hO L[i] (List.getElem_mem hi)
  omega

/-- Diagonal hooks determine a self-conjugate diagram. -/
private theorem diagonalHookList_injective_of_transpose_eq
    {μ ν : YoungDiagram} (hμ : μ.transpose = μ) (hν : ν.transpose = ν)
    (h : diagonalHookList μ = diagonalHookList ν) : μ = ν := by
  have hd : diagLength μ = diagLength ν := by
    simpa only [diagonalHookList, List.length_ofFn] using congrArg List.length h
  have hrow (i : ℕ) (hi : i < diagLength μ) : μ.rowLen i = ν.rowLen i := by
    have hv : i < diagLength ν := hd ▸ hi
    have hu' : i < (diagonalHookList μ).length := by simpa [diagonalHookList] using hi
    have hv' : i < (diagonalHookList ν).length := by simpa [diagonalHookList] using hv
    have hh := congrArg (fun l : List ℕ => l[i]?) h
    rw [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv'] at hh
    have hV : diagonalHookSize μ i = diagonalHookSize ν i := by
      simpa only [diagonalHookList, List.getElem_ofFn] using Option.some.inj hh
    have hU1 := mem_iff_lt_rowLen.mp (mem_diag_iff.mpr hi)
    have hV1 := mem_iff_lt_rowLen.mp (mem_diag_iff.mpr hv)
    unfold diagonalHookSize at hV
    omega
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [mem_cells]
  rw [mem_iff_diagonal_row μ hμ, mem_iff_diagonal_row ν hν, ← hd]
  exact and_congr_right (fun hh => by rw [hrow _ hh])


/-- Conjugation of a partition transposes its diagram. -/
private theorem ofPartition_conjugate {n : ℕ} (p : n.Partition) :
    ofPartition p.conjugate = (ofPartition p).transpose := by
  rw [Nat.Partition.conjugate, ofPartition_toPartition]

/-- Transposition criterion for the partition diagram. -/
private theorem transpose_ofPartition_eq {n : ℕ} {p : n.Partition} (hp : p.conjugate = p) :
    (ofPartition p).transpose = ofPartition p :=
  (ofPartition_conjugate p).symm.trans (congrArg ofPartition hp)

/-- Map from self-conjugate partitions to distinct odd parts. -/
private def partitionHookMap (n : ℕ) (p : {p : n.Partition // p.conjugate = p}) :
    {p : n.Partition // p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a} := by
  let μ := ofPartition p.val
  let L := diagonalHookList μ
  have hμ : μ.transpose = μ := transpose_ofPartition_eq p.property
  refine ⟨⟨↑L, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨k, hk⟩ := diagonalHookList_odd μ (Multiset.mem_coe.mp ha)
    omega
  · rw [Multiset.sum_coe, sum_diagonalHookList μ hμ, card_ofPartition]
  · refine ⟨Multiset.coe_nodup.mpr ((diagonalHookList_strict μ).imp (fun h => h.ne')),
      fun a ha => diagonalHookList_odd μ (Multiset.mem_coe.mp ha)⟩

/-- The diagonal hook map is injective. -/
private theorem injective_partitionHookMap (n : ℕ) : Function.Injective (partitionHookMap n) := by
  intro p q hpq
  have hparts := congrArg
    (fun p : {p : n.Partition // p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a} => p.val.parts) hpq
  change (diagonalHookList (ofPartition p.val) : Multiset ℕ) =
    (diagonalHookList (ofPartition q.val) : Multiset ℕ) at hparts
  have hL := (Multiset.coe_eq_coe.mp hparts).eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    ((diagonalHookList_strict _).imp (fun h => h.le))
    ((diagonalHookList_strict _).imp (fun h => h.le))
  apply Subtype.ext
  apply YoungDiagram.ofPartition_injective
  exact diagonalHookList_injective_of_transpose_eq
    (transpose_ofPartition_eq p.property) (transpose_ofPartition_eq q.property) hL

/-- Every partition into distinct odd parts arises from diagonal hooks. -/
private theorem surjective_partitionHookMap (n : ℕ) : Function.Surjective (partitionHookMap n) := by
  intro q
  let L := partsSortDesc q.val
  have hL : (L : Multiset ℕ) = q.val.parts := Multiset.sort_eq _ _
  have hSort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hN : L.Nodup := Multiset.coe_nodup.mp (hL ▸ q.property.1)
  have hS : L.Pairwise (· > ·) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hLe := List.pairwise_iff_getElem.mp hSort i j hi hj hij
    have hNe : L[i] ≠ L[j] := by
      intro h
      have hEq := List.nodup_iff_injective_get.mp hN
        (show L.get ⟨i, hi⟩ = L.get ⟨j, hj⟩ from h)
      exact (ne_of_lt hij) (congrArg Fin.val hEq)
    omega
  have hO : ∀ a ∈ L, Odd a := by
    intro a ha
    exact q.property.2 a (hL ▸ Multiset.mem_coe.mpr ha)
  let μ := diagramOfHookList L hS hO
  have hμ : μ.transpose = μ := diagramOfHookList_transpose L hS hO
  have hH : diagonalHookList μ = L := diagonalHookList_diagramOfHookList hS hO
  have hC : μ.card = n := by
    rw [← sum_diagonalHookList μ hμ, hH, ← Multiset.sum_coe, hL, q.val.parts_sum]
  let p := μ.toPartition hC
  have hp : ofPartition p = μ := ofPartition_toPartition hC
  have hconj : p.conjugate = p := by
    apply YoungDiagram.ofPartition_injective
    rw [ofPartition_conjugate, hp, hμ]
  refine ⟨⟨p, hconj⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
  change (↑(diagonalHookList (ofPartition p)) : Multiset ℕ) = q.val.parts
  rw [hp, hH, hL]

/-- The classical self-conjugate/distinct-odd bijection sends a partition to its actual diagonal
hook lengths, rather than merely asserting equinumerosity. Andrews–Askey–Roy,
§11.5. -/
theorem exists_equiv_selfConjugate_distinct_odd_diagonalHooks (n : ℕ) :
    ∃ e : {p : n.Partition // p.conjugate = p} ≃
      {p : n.Partition // p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a},
      ∀ p, (e p).val.parts = diagonalHookLengths p.val := by
  let e := Equiv.ofBijective (partitionHookMap n)
    ⟨injective_partitionHookMap n, surjective_partitionHookMap n⟩
  refine ⟨e, fun p => ?_⟩
  exact diagonalHookList_coe n (ofPartition p.val) (transpose_ofPartition_eq p.property)
    (card_ofPartition p.val)

/-- Self-conjugate partitions and partitions into distinct odd parts are equinumerous.
Andrews–Askey–Roy, *Special Functions*, §11.5. -/
theorem nonempty_equiv_selfConjugate_distinct_odd (n : ℕ) :
    Nonempty ({p : n.Partition // p.conjugate = p} ≃
      {p : n.Partition // p.parts.Nodup ∧ ∀ a ∈ p.parts, Odd a}) := by
  exact ⟨(exists_equiv_selfConjugate_distinct_odd_diagonalHooks n).choose⟩

end DLMF.Combinatorics
