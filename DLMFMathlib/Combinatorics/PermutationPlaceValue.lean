/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Lexicographic permutation values and their palindromic differences

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), §2.2,
(2.30)–(2.58).03–RL-2.04. The palindrome theorem does not
require the numerical values to be increasing in a base smaller than `n`.
-/

public noncomputable section
namespace List

/-- All permutations of `0,…,n-1` in lexicographic order,
Rao–Lakshminarayanan (2.30)–(2.43). -/
@[expose] def lexicographicPermutations (n : ℕ) : List (List (Fin n)) :=
  ((List.finRange n).permutations).mergeSort

/-- The lexicographically sorted list of permutations, RL-2.03. -/
theorem lexicographicPermutations_def (n : ℕ) : lexicographicPermutations n =
    ((List.finRange n).permutations).mergeSort := rfl

/-- The lexicographic permutation list consists exactly of the rearrangements of
`0,…,n-1`. -/
theorem mem_lexicographicPermutations_iff {n : ℕ} {l : List (Fin n)} :
    l ∈ lexicographicPermutations n ↔ l ~ finRange n := by
  simp [lexicographicPermutations, mem_permutations]

/-- The lexicographic permutation list is strictly increasing. -/
theorem sortedLT_lexicographicPermutations (n : ℕ) :
    (lexicographicPermutations n).SortedLT := by
  refine SortedLE.sortedLT_of_nodup ?_ ?_
  · exact sortedLE_mergeSort
  · exact (mergeSort_perm _ _).nodup_iff.mpr (nodup_permutations _ (nodup_finRange n))

/-- Complementing every entry reverses the lexicographic order of two lists of equal length
in `Fin n`. -/
theorem map_rev_lt_map_rev {n : ℕ} : ∀ (l₁ l₂ : List (Fin n)), l₁.length = l₂.length →
    l₁ < l₂ → l₂.map Fin.rev < l₁.map Fin.rev
  | [], [], _, h => absurd h (List.not_lt_nil _)
  | a :: l₁, b :: l₂, hl, h => by
    rw [List.cons_lt_cons_iff] at h
    simp only [List.map_cons, List.cons_lt_cons_iff, Fin.rev_lt_rev, Fin.rev_inj]
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, map_rev_lt_map_rev l₁ l₂ (by simpa using hl) h⟩

/-- Complementing every permutation in the lexicographic list reverses the list. -/
theorem map_map_rev_lexicographicPermutations (n : ℕ) :
    (lexicographicPermutations n).map (map Fin.rev) =
      (lexicographicPermutations n).reverse := by
  set L := lexicographicPermutations n
  have hrev : (finRange n).map Fin.rev ~ finRange n := finRange_reverse ▸ reverse_perm _
  have hgt : (L.map (map Fin.rev)).SortedGT := by
    have h := (sortedLT_lexicographicPermutations n).pairwise
    refine (pairwise_map.mpr (h.imp_of_mem fun {a b} ha hb hab => ?_)).sortedGT
    refine map_rev_lt_map_rev a b ?_ hab
    rw [(mem_lexicographicPermutations_iff.mp ha).length_eq,
      (mem_lexicographicPermutations_iff.mp hb).length_eq]
  have hmem : ∀ a, a ∈ L ↔ a ∈ L.map (map Fin.rev) := by
    intro a
    simp only [mem_map, L, mem_lexicographicPermutations_iff]
    constructor
    · intro ha
      exact ⟨a.map Fin.rev, (ha.map _).trans hrev, by
        rw [map_map, Fin.rev_involutive.comp_self, map_id]⟩
    · rintro ⟨b, hb, rfl⟩
      exact (hb.map _).trans hrev
  have := (sortedLT_lexicographicPermutations n).eq_reverse_of_mem_iff_of_sortedGT hmem hgt
  rw [← reverse_inj, reverse_reverse]
  exact this.symm

/-- Every entry of the lexicographic permutation list has length `n`. -/
theorem length_getD_lexicographicPermutations {n k : ℕ} (hk : k < n.factorial) :
    ((lexicographicPermutations n).getD k []).length = n := by
  have hk' : k < (lexicographicPermutations n).length := by
    simpa [lexicographicPermutations, length_permutations] using hk
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem hk', Option.getD_some,
    (mem_lexicographicPermutations_iff.mp (getElem_mem hk')).length_eq, length_finRange]

/-- The list has `n!` elements, including the single empty permutation at `n=0`,
Rao–Lakshminarayanan (2.30)–(2.43). -/
theorem length_lexicographicPermutations (n : ℕ) :
    (lexicographicPermutations n).length = n.factorial := by
  simp [lexicographicPermutations, length_permutations]

/-- Complementation reverses lexicographic order on the full permutation list,
Rao–Lakshminarayanan (2.38)–(2.58).03/04. -/
theorem map_rev_lexicographicPermutations (n : ℕ) {k : ℕ} (hk : k < n.factorial) :
    ((lexicographicPermutations n).getD k []).map Fin.rev =
      (lexicographicPermutations n).getD (n.factorial - 1 - k) [] := by
  have hlen := length_lexicographicPermutations n
  have h := congrArg (fun L => L.getD k []) (map_map_rev_lexicographicPermutations n)
  simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_reverse (hlen ▸ hk), hlen] at h
  simpa [getD_eq_getElem?_getD, getElem?_eq_getElem (hlen ▸ hk)] using h

end List
namespace Nat

/-- Place value of the `k`th lexicographic permutation with digits `1,…,n`,
Rao–Lakshminarayanan (2.30)–(2.43). `k` is zero-based. -/
@[expose] def permutationPlaceValue (B n k : ℕ) : ℕ :=
  ofDigits B (((List.lexicographicPermutations n).getD k []).reverse.map (fun i => i.val + 1))

/-- The digit formula defining place values of permutations, RL-2.03. -/
theorem permutationPlaceValue_def (B n k : ℕ) : permutationPlaceValue B n k =
    ofDigits B (((List.lexicographicPermutations n).getD k []).reverse.map
      (fun i => i.val + 1)) := rfl

/-- Complementary digit strings `i + 1` and `n - i` add up to the constant string `n + 1`. -/
theorem ofDigits_map_rev_add_ofDigits_map {n : ℕ} (B : ℕ) : ∀ l : List (Fin n),
    ofDigits B (l.map fun i => i.rev.val + 1) + ofDigits B (l.map fun i => i.val + 1) =
      ofDigits B (List.replicate l.length (n + 1))
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, ofDigits_cons, List.length_cons, List.replicate_succ]
    rw [← ofDigits_map_rev_add_ofDigits_map B l, mul_add, Fin.val_rev]
    have := a.isLt
    omega

/-- The place values of complementary positions in the lexicographic list add up to the
place value of the constant digit string `n + 1`. -/
theorem permutationPlaceValue_factorial_sub_one_sub_add (B n : ℕ) {j : ℕ}
    (hj : j < n.factorial) :
    permutationPlaceValue B n (n.factorial - 1 - j) + permutationPlaceValue B n j =
      ofDigits B (List.replicate n (n + 1)) := by
  have h := ofDigits_map_rev_add_ofDigits_map B
    ((List.lexicographicPermutations n).getD j []).reverse
  rw [List.length_reverse, List.length_getD_lexicographicPermutations hj] at h
  rw [permutationPlaceValue_def, permutationPlaceValue_def,
    ← List.map_rev_lexicographicPermutations n hj, ← List.map_reverse, List.map_map]
  exact h

/-- Prepending a most significant digit to a big-endian digit string. -/
theorem ofDigits_reverse_map_cons {n : ℕ} (B : ℕ) (a : Fin n) (l : List (Fin n)) :
    ofDigits B ((a :: l).reverse.map fun i => i.val + 1) =
      ofDigits B (l.reverse.map fun i => i.val + 1) + B ^ l.length * (a.val + 1) := by
  simp [ofDigits_append, ofDigits_singleton]

/-- Two big-endian strings of equal length with digits in `1,…,n`, `n ≤ B`, differ by less
than one unit of the next higher place. -/
theorem ofDigits_reverse_map_lt_pow_add {n B : ℕ} (hn : n ≤ B) :
    ∀ s t : List (Fin n), s.length = t.length →
      ofDigits B (s.reverse.map fun i => i.val + 1) <
        B ^ s.length + ofDigits B (t.reverse.map fun i => i.val + 1)
  | [], [], _ => by simp
  | c :: s, d :: t, hl => by
    have hl' : s.length = t.length := by simpa using hl
    have ih := ofDigits_reverse_map_lt_pow_add hn s t hl'
    rw [ofDigits_reverse_map_cons, ofDigits_reverse_map_cons, List.length_cons, pow_succ,
      ← hl']
    have hc : c.val + 1 ≤ B := by have := c.isLt; omega
    have h1 : B ^ s.length * (c.val + 1) ≤ B ^ s.length * B := Nat.mul_le_mul_left _ hc
    have h2 : B ^ s.length * 1 ≤ B ^ s.length * (d.val + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- For digits `1,…,n` with `n ≤ B`, lexicographic order of equal-length strings agrees
with numerical order of their big-endian values. -/
theorem ofDigits_reverse_map_lt_of_lt {n B : ℕ} (hn : n ≤ B) :
    ∀ s t : List (Fin n), s.length = t.length → s < t →
      ofDigits B (s.reverse.map fun i => i.val + 1) <
        ofDigits B (t.reverse.map fun i => i.val + 1)
  | [], [], _, h => absurd h (List.not_lt_nil _)
  | a :: s, b :: t, hl, h => by
    have hl' : s.length = t.length := by simpa using hl
    rw [ofDigits_reverse_map_cons, ofDigits_reverse_map_cons, ← hl']
    rw [List.cons_lt_cons_iff] at h
    rcases h with h | ⟨rfl, h⟩
    · have ih := ofDigits_reverse_map_lt_pow_add hn s t hl'
      have h1 : B ^ s.length * (a.val + 1 + 1) ≤ B ^ s.length * (b.val + 1) :=
        Nat.mul_le_mul_left _ (by have := Fin.lt_def.mp h; omega)
      rw [mul_add, mul_one] at h1
      omega
    · have := ofDigits_reverse_map_lt_of_lt hn s t hl' h
      omega

/-- Lexicographic and numerical place-value order agree for `B≥n`,
Rao–Lakshminarayanan (2.30)–(2.43). -/
theorem permutationPlaceValue_lt {B n k l : ℕ} (hB : 2 ≤ B) (hn : n ≤ B)
    (hkl : k < l) (hl : l < n.factorial) :
    permutationPlaceValue B n k < permutationPlaceValue B n l := by
  have hlen := List.length_lexicographicPermutations n
  have hk' : k < (List.lexicographicPermutations n).length := by omega
  have hl' : l < (List.lexicographicPermutations n).length := by omega
  have hlt := (List.sortedLT_lexicographicPermutations n).pairwise.rel_get_of_lt
    (a := ⟨k, hk'⟩) (b := ⟨l, hl'⟩) hkl
  rw [permutationPlaceValue_def, permutationPlaceValue_def]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
    List.getElem?_eq_getElem hl', Option.getD_some]
  refine ofDigits_reverse_map_lt_of_lt hn _ _ ?_ hlt
  rw [(List.mem_lexicographicPermutations_iff.mp (List.getElem_mem hk')).length_eq,
    (List.mem_lexicographicPermutations_iff.mp (List.getElem_mem hl')).length_eq]

/-- Consecutive place-value differences form a palindrome, without a monotonicity
assumption on place values, Rao–Lakshminarayanan labelled Theorem, p. 2-11,
(2.38)–(2.58). Signed differences retain the small-base cases. -/
theorem permutationPlaceValue_sub_palindrome (B n : ℕ) {k : ℕ}
    (hk : k + 1 < n.factorial) :
    (permutationPlaceValue B n (k + 1) : ℤ) - permutationPlaceValue B n k =
      (permutationPlaceValue B n (n.factorial - 1 - k) : ℤ) -
        permutationPlaceValue B n (n.factorial - 2 - k) := by
  have h1 := permutationPlaceValue_factorial_sub_one_sub_add B n hk
  have h2 := permutationPlaceValue_factorial_sub_one_sub_add B n (j := k) (by omega)
  rw [show n.factorial - 1 - (k + 1) = n.factorial - 2 - k by omega] at h1
  omega

end Nat
