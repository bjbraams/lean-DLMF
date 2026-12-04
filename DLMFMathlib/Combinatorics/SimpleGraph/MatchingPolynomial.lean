/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Matching polynomials and perfect matching counts

The graph interpretation of Hermite polynomials in Andrews, Askey and Roy,
*Special Functions*, §6.9. A matching is a finite set of edges with pairwise
disjoint endpoint sets. Vertices and edges are labeled.
-/

public section

open Finset Polynomial
open scoped Classical

noncomputable section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- All edge matchings of a finite labeled graph. Andrews–Askey–Roy,
*Special Functions*, §6.9. -/
@[expose] def matchingEdgeFinsets (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter fun M =>
    (M : Set (Sym2 V)).Pairwise fun e f => Disjoint e.toFinset f.toFinset

/-- Membership is exactly containment among the edges and pairwise disjointness. -/
theorem mem_matchingEdgeFinsets_iff (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    M ∈ matchingEdgeFinsets G ↔ M ⊆ G.edgeFinset ∧
      (M : Set (Sym2 V)).Pairwise (fun e f => Disjoint e.toFinset f.toFinset) := by
  simp [matchingEdgeFinsets]

/-- The matching polynomial `∑_M (-1)^|M| X^(|V|-2|M|)`.
Andrews–Askey–Roy, *Special Functions*, §6.9. -/
@[expose] def matchingPolynomial (G : SimpleGraph V) : ℤ[X] :=
  ∑ M ∈ matchingEdgeFinsets G,
    C ((-1 : ℤ) ^ M.card) * X ^ (Fintype.card V - 2 * M.card)

/-- The finite matching expansion. -/
theorem matchingPolynomial_def (G : SimpleGraph V) :
    matchingPolynomial G = ∑ M ∈ matchingEdgeFinsets G,
      C ((-1 : ℤ) ^ M.card) * X ^ (Fintype.card V - 2 * M.card) := rfl

/-- The number of perfect matchings, including one empty matching on no vertices.
Andrews–Askey–Roy, *Special Functions*, §6.9. -/
@[expose] def perfectMatchingCount (G : SimpleGraph V) : ℕ :=
  ((matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ).card

/-- The endpoint-covering finite count. -/
theorem perfectMatchingCount_def (G : SimpleGraph V) :
    perfectMatchingCount G =
      ((matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ).card := rfl

/-- The matching polynomial of the complete graph is the probabilists' Hermite polynomial.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.1.
-/
theorem matchingPolynomial_top :
    matchingPolynomial (⊤ : SimpleGraph V) = Polynomial.hermite (Fintype.card V) := by
  sorry

/-- A matching uses at most half of the vertices. -/
theorem two_mul_card_le_of_mem_matchingEdgeFinsets {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : M ∈ matchingEdgeFinsets G) : 2 * M.card ≤ Fintype.card V := by
  rw [mem_matchingEdgeFinsets_iff] at hM
  have hcard : (M.biUnion Sym2.toFinset).card = ∑ e ∈ M, e.toFinset.card :=
    card_biUnion fun e he f hf hef => hM.2 he hf hef
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (hM.1 he)))
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm] at hcard
  rw [← hcard]
  exact card_le_univ _

/-- Disjointness of endpoint sets is preserved and reflected by an injective vertex map. -/
theorem disjoint_toFinset_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (e e' : Sym2 α) :
    Disjoint (e.map f).toFinset (e'.map f).toFinset ↔ Disjoint e.toFinset e'.toFinset := by
  simp only [Finset.disjoint_left, Sym2.mem_toFinset, Sym2.mem_map]
  constructor
  · intro h a ha ha'
    exact h ⟨a, ha, rfl⟩ ⟨a, ha', rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact h ha (hf hab ▸ hb)

omit [Fintype V] in
/-- Edges from different summands have disjoint endpoint sets. -/
theorem disjoint_toFinset_map_inl_inr {W : Type*} [DecidableEq (V ⊕ W)] (e : Sym2 V)
    (e' : Sym2 W) :
    Disjoint (e.map Sum.inl).toFinset (e'.map Sum.inr).toFinset := by
  simp only [Finset.disjoint_left, Sym2.mem_toFinset, Sym2.mem_map]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
  exact Sum.inr_ne_inl h


omit [Fintype V] in
/-- A left edge of a disjoint union is an edge of the left graph. -/
theorem map_inl_mem_edgeSet_sum {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (e : Sym2 V) :
    e.map Sum.inl ∈ (G.sum H).edgeSet ↔ e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk]

omit [Fintype V] in
/-- A right edge of a disjoint union is an edge of the right graph. -/
theorem map_inr_mem_edgeSet_sum {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (e : Sym2 W) :
    e.map Sum.inr ∈ (G.sum H).edgeSet ↔ e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk]

omit [Fintype V] in
/-- Every edge of a disjoint union comes from one of the two summands. -/
theorem eq_map_of_mem_edgeSet_sum {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    {e : Sym2 (V ⊕ W)} (he : e ∈ (G.sum H).edgeSet) :
    (∃ e', e' ∈ G.edgeSet ∧ e'.map Sum.inl = e) ∨ (∃ e', e' ∈ H.edgeSet ∧ e'.map Sum.inr = e) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases a with a | a <;> rcases b with b | b
    · exact Or.inl ⟨s(a, b), by simpa using he, rfl⟩
    · simp at he
    · simp at he
    · exact Or.inr ⟨s(a, b), by simpa using he, rfl⟩


omit [Fintype V] in
/-- Left and right edges of a disjoint union are different. -/
theorem map_inl_ne_map_inr {W : Type*} (e : Sym2 V) (f : Sym2 W) :
    e.map Sum.inl ≠ f.map Sum.inr := by
  induction e using Sym2.ind with
  | _ a b => induction f using Sym2.ind with
    | _ c d => simp [Sym2.map_mk]

/-- Matchings of the two summands combine to a matching of the disjoint union. -/
theorem union_map_mem_matchingEdgeFinsets_sum {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {M1 : Finset (Sym2 V)} {M2 : Finset (Sym2 W)}
    (h1 : M1 ∈ matchingEdgeFinsets G) (h2 : M2 ∈ matchingEdgeFinsets H) :
    M1.map ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩ ∪
      M2.map ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩ ∈
        matchingEdgeFinsets (G.sum H) := by
  rw [mem_matchingEdgeFinsets_iff] at h1 h2 ⊢
  constructor
  · intro e he
    simp only [mem_union, mem_map, Function.Embedding.coeFn_mk] at he
    rw [mem_edgeFinset]
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact (map_inl_mem_edgeSet_sum G H e').mpr (mem_edgeFinset.mp (h1.1 he'))
    · exact (map_inr_mem_edgeSet_sum G H e').mpr (mem_edgeFinset.mp (h2.1 he'))
  · intro e he f hf hef
    simp only [coe_union, coe_map, Set.mem_union, Set.mem_image, mem_coe,
      Function.Embedding.coeFn_mk] at he hf
    rcases he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hf with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (disjoint_toFinset_map_iff Sum.inl_injective a b).mpr
        (h1.2 ha hb fun h => hef (h ▸ rfl))
    · convert disjoint_toFinset_map_inl_inr a b
    · convert (disjoint_toFinset_map_inl_inr b a).symm
    · exact (disjoint_toFinset_map_iff Sum.inr_injective a b).mpr
        (h2.2 ha hb fun h => hef (h ▸ rfl))

/-- The left edges of a matching of a disjoint union form a matching of the left graph. -/
theorem filter_map_inl_mem_matchingEdgeFinsets {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Finset (Sym2 (V ⊕ W))}
    (hM : M ∈ matchingEdgeFinsets (G.sum H)) :
    G.edgeFinset.filter (fun e => e.map Sum.inl ∈ M) ∈ matchingEdgeFinsets G := by
  rw [mem_matchingEdgeFinsets_iff] at hM ⊢
  refine ⟨filter_subset _ _, fun a ha b hb hab => ?_⟩
  exact (disjoint_toFinset_map_iff Sum.inl_injective a b).mp
    (hM.2 (mem_filter.mp ha).2 (mem_filter.mp hb).2
      fun h => hab (Sym2.map.injective Sum.inl_injective h))

/-- The right edges of a matching of a disjoint union form a matching of the right graph. -/
theorem filter_map_inr_mem_matchingEdgeFinsets {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Finset (Sym2 (V ⊕ W))}
    (hM : M ∈ matchingEdgeFinsets (G.sum H)) :
    H.edgeFinset.filter (fun e => e.map Sum.inr ∈ M) ∈ matchingEdgeFinsets H := by
  rw [mem_matchingEdgeFinsets_iff] at hM ⊢
  refine ⟨filter_subset _ _, fun a ha b hb hab => ?_⟩
  exact (disjoint_toFinset_map_iff Sum.inr_injective a b).mp
    (hM.2 (mem_filter.mp ha).2 (mem_filter.mp hb).2
      fun h => hab (Sym2.map.injective Sum.inr_injective h))

/-- Matching polynomials multiply under disjoint union. Andrews–Askey–Roy,
*Special Functions*, Lemma 6.9.7. -/
theorem matchingPolynomial_sum {W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    matchingPolynomial (G.sum H) = matchingPolynomial G * matchingPolynomial H := by
  have injl : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ W)) :=
    Sym2.map.injective Sum.inl_injective
  have injr : Function.Injective (Sym2.map (Sum.inr : W → V ⊕ W)) :=
    Sym2.map.injective Sum.inr_injective
  set join : Finset (Sym2 V) × Finset (Sym2 W) → Finset (Sym2 (V ⊕ W)) :=
    fun p => p.1.map ⟨_, injl⟩ ∪ p.2.map ⟨_, injr⟩
  set split : Finset (Sym2 (V ⊕ W)) → Finset (Sym2 V) × Finset (Sym2 W) :=
    fun M => (G.edgeFinset.filter fun e => e.map Sum.inl ∈ M,
      H.edgeFinset.filter fun e => e.map Sum.inr ∈ M)
  have hdisj : ∀ p : Finset (Sym2 V) × Finset (Sym2 W),
      Disjoint (p.1.map ⟨_, injl⟩) (p.2.map ⟨_, injr⟩) := fun p => by
    rw [Finset.disjoint_left]
    simp only [mem_map, Function.Embedding.coeFn_mk]
    rintro _ ⟨e, -, rfl⟩ ⟨f, -, hf⟩
    exact map_inl_ne_map_inr e f hf.symm
  have hmemL : ∀ (p : Finset (Sym2 V) × Finset (Sym2 W)) (e : Sym2 V),
      e.map Sum.inl ∈ join p ↔ e ∈ p.1 := fun p e => by
    simp only [join, mem_union, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨e', he', h⟩ | ⟨f, -, h⟩)
      · exact injl h ▸ he'
      · exact absurd h.symm (map_inl_ne_map_inr e f)
    · exact fun he => Or.inl ⟨e, he, rfl⟩
  have hmemR : ∀ (p : Finset (Sym2 V) × Finset (Sym2 W)) (e : Sym2 W),
      e.map Sum.inr ∈ join p ↔ e ∈ p.2 := fun p e => by
    simp only [join, mem_union, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨f, -, h⟩ | ⟨e', he', h⟩)
      · exact absurd h (map_inl_ne_map_inr f e)
      · exact injr h ▸ he'
    · exact fun he => Or.inr ⟨e, he, rfl⟩
  rw [matchingPolynomial, matchingPolynomial, matchingPolynomial, sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' join split ?_ ?_ ?_ ?_ ?_
  · rintro ⟨M1, M2⟩ hp
    exact union_map_mem_matchingEdgeFinsets_sum (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro M hM
    exact mem_product.mpr ⟨filter_map_inl_mem_matchingEdgeFinsets hM,
      filter_map_inr_mem_matchingEdgeFinsets hM⟩
  · rintro ⟨M1, M2⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_matchingEdgeFinsets_iff] at h1 h2
    refine Prod.ext (Finset.ext fun e => ?_) (Finset.ext fun e => ?_)
    · simp only [split, mem_filter, hmemL]
      exact ⟨fun h => h.2, fun h => ⟨h1.1 h, h⟩⟩
    · simp only [split, mem_filter, hmemR]
      exact ⟨fun h => h.2, fun h => ⟨h2.1 h, h⟩⟩
  · intro M hM
    rw [mem_matchingEdgeFinsets_iff] at hM
    ext e
    simp only [join, split, mem_union, mem_map, mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨a, ⟨-, ha⟩, rfl⟩) <;> exact ha
    · intro he
      rcases eq_map_of_mem_edgeSet_sum G H (mem_edgeFinset.mp (hM.1 he)) with
        ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact Or.inl ⟨a, ⟨mem_edgeFinset.mpr ha, he⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨mem_edgeFinset.mpr ha, he⟩, rfl⟩
  · rintro ⟨M1, M2⟩ hp
    obtain ⟨h1, h2⟩ : M1 ∈ _ ∧ M2 ∈ _ := mem_product.mp hp
    have hc : (join (M1, M2)).card = M1.card + M2.card := by
      rw [card_union_of_disjoint (hdisj _), card_map, card_map]
    have hv := two_mul_card_le_of_mem_matchingEdgeFinsets h1
    have hw := two_mul_card_le_of_mem_matchingEdgeFinsets h2
    rw [hc, Fintype.card_sum, pow_add, C_mul, show Fintype.card V + Fintype.card W -
      2 * (M1.card + M2.card) = (Fintype.card V - 2 * M1.card) +
        (Fintype.card W - 2 * M2.card) by omega, pow_add]
    ring

/-- Cancellation of internal matching edges counts perfect matchings in the complement.
Andrews–Askey–Roy, *Special Functions*, Lemmas 6.9.8–6.9.9.
Odd Gaussian moments are zero and the empty moment is one. -/
theorem perfectMatchingCount_compl_eq_sum (G : SimpleGraph V) :
    (perfectMatchingCount Gᶜ : ℤ) =
      ∑ M ∈ matchingEdgeFinsets G,
        (-1 : ℤ) ^ M.card *
          if Even (Fintype.card V - 2 * M.card) then
            (Nat.doubleFactorial (Fintype.card V - 2 * M.card - 1) : ℤ)
          else 0 := by
  sorry

/-- Perfect matchings of a complete multipartite graph with labeled blocks.
Andrews–Askey–Roy, *Special Functions*, §6.9. -/
@[expose] def completeMultipartitePerfectMatchingCount {r : ℕ} (blocks : Fin r → ℕ) : ℕ :=
  perfectMatchingCount (completeMultipartiteGraph fun i => Fin (blocks i))

/-- The graph-count definition of multipartite matching numbers. -/
theorem completeMultipartitePerfectMatchingCount_def {r : ℕ} (blocks : Fin r → ℕ) :
    completeMultipartitePerfectMatchingCount blocks =
      perfectMatchingCount (completeMultipartiteGraph fun i => Fin (blocks i)) := rfl

/-- Pairing a fixed vertex in the first block gives the multipartite recurrence.
Andrews–Askey–Roy, *Special Functions*, Lemma 6.9.2.
-/
theorem completeMultipartitePerfectMatchingCount_recurrence {r : ℕ}
    (blocks : Fin (r + 1) → ℕ) (hfirst : 0 < blocks 0) :
    completeMultipartitePerfectMatchingCount blocks =
      ∑ j : Fin r, blocks j.succ * completeMultipartitePerfectMatchingCount
        (Function.update (Function.update blocks 0 (blocks 0 - 1)) j.succ
          (blocks j.succ - 1)) := by
  sorry

/-- The bipartite count is a factorial on equal block sizes and zero otherwise.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.5.
-/
theorem completeMultipartitePerfectMatchingCount_two (m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![m, n] = if m = n then m.factorial else 0 := by
  sorry

/-- The tripartite factorial formula. Andrews–Askey–Roy, *Special Functions*,
Theorem 6.9.6. -/
theorem completeMultipartitePerfectMatchingCount_three (l m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![l, m, n] =
      if Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m then
        l.factorial * m.factorial * n.factorial /
          (((l + m + n) / 2 - l).factorial * ((l + m + n) / 2 - m).factorial *
            ((l + m + n) / 2 - n).factorial)
      else 0 := by
  sorry

end SimpleGraph
