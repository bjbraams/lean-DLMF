/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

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

/-- An adjacency-preserving equivalence maps matchings to matchings. -/
theorem map_mem_matchingEdgeFinsets_of_equiv {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ≃ W) (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {M : Finset (Sym2 V)} (hM : M ∈ matchingEdgeFinsets G) :
    M.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ ∈ matchingEdgeFinsets H := by
  rw [mem_matchingEdgeFinsets_iff] at hM ⊢
  obtain ⟨hsub, hpw⟩ := hM
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
    have := mem_edgeFinset.1 (hsub hf')
    induction f' using Sym2.ind with
    | h a b => simpa [he] using this
  · rw [coe_map, Function.Embedding.coeFn_mk,
      (Sym2.map.injective e.injective).injOn.pairwise_image]
    intro f' hf' g' hg' hfg
    change Disjoint (Sym2.map e f').toFinset (Sym2.map e g').toFinset
    rw [disjoint_toFinset_map_iff e.injective]
    exact hpw hf' hg' hfg

/-- The matching polynomial is invariant under graph isomorphism. -/
theorem matchingPolynomial_eq_of_equiv {W : Type*} [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (e : V ≃ W) (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) :
    matchingPolynomial H = matchingPolynomial G := by
  have he' : ∀ a b, G.Adj (e.symm a) (e.symm b) ↔ H.Adj a b := fun a b => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  rw [matchingPolynomial_def, matchingPolynomial_def, Fintype.card_congr e]
  refine sum_nbij' (fun M => M.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩)
    (fun M => M.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩)
    (fun M hM => map_mem_matchingEdgeFinsets_of_equiv e.symm he' hM)
    (fun M hM => map_mem_matchingEdgeFinsets_of_equiv e he hM) (fun M _ => ?_) (fun M _ => ?_)
    (fun M _ => by simp)
  · convert map_refl (s := M) using 2
    ext f : 1
    simp [Sym2.map_map]
  · convert map_refl (s := M) using 2
    ext f : 1
    simp [Sym2.map_map]

/-- A matching covers exactly twice as many vertices as it has edges. -/
theorem card_biUnion_toFinset_of_mem_matchingEdgeFinsets {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : M ∈ matchingEdgeFinsets G) :
    (M.biUnion Sym2.toFinset).card = 2 * M.card := by
  rw [mem_matchingEdgeFinsets_iff] at hM
  rw [card_biUnion fun e he f hf hef => hM.2 he hf hef,
    sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hM.1 he))), sum_const, smul_eq_mul,
    mul_comm]

omit [Fintype V] in
/-- An edge of `Option V` avoiding `none` is the image of an edge of `V`. -/
theorem exists_map_some_eq {f : Sym2 (Option V)} (hf : none ∉ f) :
    ∃ f' : Sym2 V, Sym2.map some f' = f := by
  induction f using Sym2.ind with
  | h x y =>
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hf (h ▸ Sym2.mem_mk_left x y)
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hf (h ▸ Sym2.mem_mk_right _ y)
    exact ⟨s(a, b), by simp⟩

omit [Fintype V] in
/-- The image of an edge of `V` in `Option V` avoids `none`. -/
theorem none_notMem_map_some (f : Sym2 V) : none ∉ Sym2.map some f := by
  rw [Sym2.mem_map]
  rintro ⟨a, -, h⟩
  exact Option.some_ne_none a h

/-- A matching of `V` maps to a matching of `Option V` in the complete graphs. -/
theorem map_some_mem_matchingEdgeFinsets_top {M : Finset (Sym2 V)}
    (hM : M ∈ matchingEdgeFinsets (⊤ : SimpleGraph V)) :
    M.map ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩ ∈
      matchingEdgeFinsets (⊤ : SimpleGraph (Option V)) := by
  rw [mem_matchingEdgeFinsets_iff] at hM ⊢
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
    have := hM.1 hf'
    simp only [mem_edgeFinset, edgeSet_top, Set.mem_compl_iff] at this ⊢
    simpa [Sym2.isDiag_map (Option.some_injective V)] using this
  · rw [coe_map, Function.Embedding.coeFn_mk,
      (Sym2.map.injective (Option.some_injective V)).injOn.pairwise_image]
    intro f' hf' g' hg' hfg
    simp only [Function.onFun]
    rw [disjoint_toFinset_map_iff (Option.some_injective V)]
    exact hM.2 hf' hg' hfg

/-- The preimage of a matching of `Option V` is a matching of `V`. -/
theorem preimage_some_mem_matchingEdgeFinsets_top {M : Finset (Sym2 (Option V))}
    (hM : M ∈ matchingEdgeFinsets (⊤ : SimpleGraph (Option V))) :
    M.preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn ∈
      matchingEdgeFinsets (⊤ : SimpleGraph V) := by
  rw [mem_matchingEdgeFinsets_iff] at hM ⊢
  refine ⟨fun f' hf' => ?_, fun f' hf' g' hg' hfg => ?_⟩
  · have := hM.1 (mem_preimage.1 hf')
    simp only [mem_edgeFinset, edgeSet_top, Set.mem_compl_iff] at this ⊢
    simpa [Sym2.isDiag_map (Option.some_injective V)] using this
  · have := hM.2 (mem_preimage.1 hf') (mem_preimage.1 hg')
      ((Sym2.map.injective (Option.some_injective V)).ne hfg)
    dsimp only at this ⊢
    rwa [disjoint_toFinset_map_iff (Option.some_injective V)] at this

omit [Fintype V] in
/-- A non-diagonal edge of `Option V` through `none` is `s(none, some w)`. -/
theorem exists_eq_none_some_of_mem {f : Sym2 (Option V)} (hf : ¬f.IsDiag)
    (hn : none ∈ f) : ∃ w : V, f = s(none, some w) := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hn
  have hy : y ≠ none := by rintro rfl; simp at hf
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 hy
  exact ⟨w, rfl⟩

/-- Matchings of the complete graph on `Option V` that miss `none` are the images of the
matchings of the complete graph on `V`. -/
theorem sum_filter_forall_notMem_none {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∑ M ∈ (matchingEdgeFinsets (⊤ : SimpleGraph (Option V))).filter
        (fun M => ¬∃ w : V, s(none, some w) ∈ M), g M.card =
      ∑ M ∈ matchingEdgeFinsets (⊤ : SimpleGraph V), g M.card := by
  have hinj := Sym2.map.injective (Option.some_injective V)
  have hleft {M : Finset (Sym2 (Option V))} (hM : M ∈ (matchingEdgeFinsets
      (⊤ : SimpleGraph (Option V))).filter (fun M => ¬∃ w : V, s(none, some w) ∈ M)) :
      (M.preimage (Sym2.map some) hinj.injOn).map ⟨Sym2.map some, hinj⟩ = M := by
    obtain ⟨hM, hw⟩ := mem_filter.1 hM
    ext f
    simp only [mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, hf', h⟩ => h ▸ hf', fun hf => ?_⟩
    have hn : none ∉ f := fun hn => by
      have hd := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hf
      simp only [mem_edgeFinset, edgeSet_top, Set.mem_compl_iff] at hd
      obtain ⟨w, rfl⟩ := exists_eq_none_some_of_mem hd hn
      exact hw ⟨w, hf⟩
    obtain ⟨f', rfl⟩ := exists_map_some_eq hn
    exact ⟨f', hf, rfl⟩
  refine sum_nbij' (fun M => M.preimage (Sym2.map some) hinj.injOn)
    (fun M' => M'.map ⟨Sym2.map some, hinj⟩) (fun M hM => ?_) (fun M' hM' => ?_)
    (fun M hM => hleft hM) (fun M' _ => ?_) (fun M hM => ?_)
  · exact preimage_some_mem_matchingEdgeFinsets_top (mem_filter.1 hM).1
  · refine mem_filter.2 ⟨map_some_mem_matchingEdgeFinsets_top hM', fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨f', -, hf'⟩ := mem_map.1 hw
    have : none ∈ Sym2.map some f' := by
      rw [show Sym2.map some f' = s(none, some w) from hf']
      exact Sym2.mem_mk_left _ _
    exact none_notMem_map_some f' this
  · ext f'
    simp [mem_preimage]
  · conv_lhs => rw [← hleft hM]
    rw [card_map]

/-- Matchings of the complete graph on `Option V` through the edge `s(none, some w)`
correspond to the matchings of the complete graph on `V` that miss `w`. -/
theorem sum_filter_mem_none_some {R : Type*} [AddCommMonoid R] (w : V) (g : ℕ → R) :
    ∑ M ∈ (matchingEdgeFinsets (⊤ : SimpleGraph (Option V))).filter
        (fun M => s(none, some w) ∈ M), g M.card =
      ∑ M ∈ (matchingEdgeFinsets (⊤ : SimpleGraph V)).filter (fun M => ∀ f ∈ M, w ∉ f),
        g (M.card + 1) := by
  have hinj := Sym2.map.injective (Option.some_injective V)
  set e : Sym2 (Option V) := s(none, some w)
  set ιs : Sym2 V ↪ Sym2 (Option V) := ⟨Sym2.map some, hinj⟩
  have heι (M' : Finset (Sym2 V)) : e ∉ M'.map ιs := fun h => by
    obtain ⟨f', -, hf'⟩ := mem_map.1 h
    have : none ∈ Sym2.map some f' := by
      rw [show Sym2.map some f' = e from hf']
      exact Sym2.mem_mk_left _ _
    exact none_notMem_map_some f' this
  have hdisj {M : Finset (Sym2 (Option V))}
      (hM : M ∈ matchingEdgeFinsets (⊤ : SimpleGraph (Option V))) (he : e ∈ M)
      {f : Sym2 (Option V)} (hf : f ∈ M) (hfe : f ≠ e) {x : Option V} (hx : x ∈ f)
      (hxe : x ∈ e) : False :=
    Finset.disjoint_left.1 (((mem_matchingEdgeFinsets_iff _ M).1 hM).2 hf he hfe)
      (by simpa using hx) (by simpa using hxe)
  have hleft {M : Finset (Sym2 (Option V))} (hM : M ∈ (matchingEdgeFinsets
      (⊤ : SimpleGraph (Option V))).filter (fun M => e ∈ M)) :
      insert e (((M.erase e).preimage (Sym2.map some) hinj.injOn).map ιs) = M := by
    obtain ⟨hM, he⟩ := mem_filter.1 hM
    ext f
    simp only [mem_insert, mem_map, mem_preimage, mem_erase]
    constructor
    · rintro (rfl | ⟨f', ⟨-, hf'⟩, rfl⟩)
      exacts [he, hf']
    · intro hf
      by_cases hfe : f = e
      · exact Or.inl hfe
      have hn : none ∉ f := fun hn => hdisj hM he hf hfe hn (Sym2.mem_mk_left _ _)
      obtain ⟨f', rfl⟩ := exists_map_some_eq hn
      exact Or.inr ⟨f', ⟨hfe, hf⟩, rfl⟩
  refine sum_nbij' (fun M => (M.erase e).preimage (Sym2.map some) hinj.injOn)
    (fun M' => insert e (M'.map ιs)) (fun M hM => ?_) (fun M' hM' => ?_)
    (fun M hM => hleft hM) (fun M' _ => ?_) (fun M hM => ?_)
  · obtain ⟨hM, he⟩ := mem_filter.1 hM
    have hM' : M.erase e ∈ matchingEdgeFinsets (⊤ : SimpleGraph (Option V)) := by
      rw [mem_matchingEdgeFinsets_iff] at hM ⊢
      exact ⟨(erase_subset _ _).trans hM.1, hM.2.mono (by simp)⟩
    refine mem_filter.2 ⟨preimage_some_mem_matchingEdgeFinsets_top hM', fun f' hf' hw => ?_⟩
    obtain ⟨hfe, hf⟩ := mem_erase.1 (mem_preimage.1 hf')
    exact hdisj hM he hf hfe (Sym2.mem_map.2 ⟨w, hw, rfl⟩) (Sym2.mem_mk_right _ _)
  · obtain ⟨hM', hw⟩ := mem_filter.1 hM'
    have hmap := map_some_mem_matchingEdgeFinsets_top hM'
    refine mem_filter.2 ⟨?_, mem_insert_self _ _⟩
    rw [mem_matchingEdgeFinsets_iff] at hmap ⊢
    refine ⟨insert_subset_iff.2 ⟨by simp [e], hmap.1⟩, ?_⟩
    rw [coe_insert, Set.pairwise_insert]
    refine ⟨hmap.2, fun f hf _ => ?_⟩
    obtain ⟨f', hf', rfl⟩ := mem_map.1 (mem_coe.1 hf)
    have hc (x : Option V) (hx : x ∈ e) (hx' : x ∈ Sym2.map some f') : False := by
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx'
      rcases Sym2.mem_iff.1 hx with h | h
      · exact Option.some_ne_none a h
      · exact hw f' hf' (Option.some_injective V h ▸ ha)
    refine ⟨?_, ?_⟩
    · exact Finset.disjoint_left.2 fun x hx hx' =>
        hc x (by simpa using hx) (by simpa [ιs] using hx')
    · exact Finset.disjoint_left.2 fun x hx' hx =>
        hc x (by simpa using hx) (by simpa [ιs] using hx')
  · rw [erase_insert (heι M')]
    ext f'
    simp [mem_preimage, ιs]
  · conv_lhs => rw [← hleft hM]
    rw [card_insert_of_notMem (heι _), card_map]

/-- Adding a vertex to a complete graph: `μ(K_{n+1}) = X μ(K_n) - μ(K_n)'`. -/
theorem matchingPolynomial_top_option :
    matchingPolynomial (⊤ : SimpleGraph (Option V)) =
      X * matchingPolynomial (⊤ : SimpleGraph V) -
        derivative (matchingPolynomial (⊤ : SimpleGraph V)) := by
  set n := Fintype.card V
  rw [matchingPolynomial_def (⊤ : SimpleGraph (Option V)), Fintype.card_option,
    ← sum_filter_not_add_sum_filter _ (fun M => ∃ w : V, s(none, some w) ∈ M),
    sum_filter_forall_notMem_none (fun k => C ((-1 : ℤ) ^ k) * X ^ (n + 1 - 2 * k)),
    sub_eq_add_neg]
  congr 1
  · rw [matchingPolynomial_def, mul_sum]
    refine sum_congr rfl fun M hM => ?_
    have := two_mul_card_le_of_mem_matchingEdgeFinsets hM
    rw [show n + 1 - 2 * M.card = n - 2 * M.card + 1 by omega, pow_succ]
    ring
  · have hsplit : ∑ M ∈ (matchingEdgeFinsets (⊤ : SimpleGraph (Option V))).filter
        (fun M => ∃ w : V, s(none, some w) ∈ M), C ((-1 : ℤ) ^ M.card) * X ^ (n + 1 - 2 * M.card) =
        ∑ w : V, ∑ M ∈ (matchingEdgeFinsets (⊤ : SimpleGraph (Option V))).filter
          (fun M => s(none, some w) ∈ M), C ((-1 : ℤ) ^ M.card) * X ^ (n + 1 - 2 * M.card) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun M hM => ?_
      split_ifs with hp
      · obtain ⟨w, hw⟩ := hp
        rw [sum_eq_single w (fun w' _ hw' => ?_) (by simp)]
        · simp [hw]
        have hw'' : s(none, some w') ∉ M := fun hw'' => by
          have hne : s(none, some w') ≠ s(none, some w) := fun h => hw' (by simpa using h)
          have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).2 hw'' hw hne
          refine Finset.disjoint_left.1 this (?_ : none ∈ _) (by simp)
          simp
        simp [hw'']
      · exact (sum_eq_zero fun w _ => by simp [show s(none, some w) ∉ M from
          fun h => hp ⟨w, h⟩]).symm
    rw [hsplit]
    rw [sum_congr rfl fun w _ =>
      sum_filter_mem_none_some w (fun k => C ((-1 : ℤ) ^ k) * X ^ (n + 1 - 2 * k))]
    rw [matchingPolynomial_def, derivative_sum, ← sum_neg_distrib]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M hM => ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const]
    have hcard : (univ.filter fun w : V => ∀ f ∈ M, w ∉ f).card = n - 2 * M.card := by
      rw [← card_biUnion_toFinset_of_mem_matchingEdgeFinsets hM, ← card_univ_sdiff]
      congr 1
      ext w
      simp
    rw [hcard, derivative_C_mul_X_pow, show n + 1 - 2 * (M.card + 1) = n - 2 * M.card - 1 by
      omega, nsmul_eq_mul, pow_succ, C_mul, C_mul]
    simp only [map_neg, map_one, map_natCast]
    ring

/-- The matching polynomial of the complete graph is the probabilists' Hermite polynomial.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.1.
-/
theorem matchingPolynomial_top :
    matchingPolynomial (⊤ : SimpleGraph V) = Polynomial.hermite (Fintype.card V) := by
  refine Fintype.induction_empty_option (P := fun α _ =>
    matchingPolynomial (⊤ : SimpleGraph α) = Polynomial.hermite (Fintype.card α))
    (fun α β _ e h => ?_) ?_ (fun α _ ih => ?_) V
  · let := Fintype.ofEquiv β e.symm
    rw [matchingPolynomial_eq_of_equiv ⊤ ⊤ e (by simp), h, Fintype.card_congr e]
  · rw [matchingPolynomial_def, sum_eq_single ∅
      (fun M _ hM => absurd (Finset.eq_empty_of_isEmpty M) hM) (fun h => absurd ?_ h)]
    · simp
    · rw [mem_matchingEdgeFinsets_iff]
      simp
  · rw [matchingPolynomial_top_option, ih, Fintype.card_option, hermite_succ]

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

/-- Perfect matchings of a complete multipartite graph with labeled blocks.
Andrews–Askey–Roy, *Special Functions*, §6.9. -/
@[expose] def completeMultipartitePerfectMatchingCount {r : ℕ} (blocks : Fin r → ℕ) : ℕ :=
  perfectMatchingCount (completeMultipartiteGraph fun i => Fin (blocks i))

/-- The graph-count definition of multipartite matching numbers. -/
theorem completeMultipartitePerfectMatchingCount_def {r : ℕ} (blocks : Fin r → ℕ) :
    completeMultipartitePerfectMatchingCount blocks =
      perfectMatchingCount (completeMultipartiteGraph fun i => Fin (blocks i)) := rfl

/-- In a perfect matching every vertex lies on exactly one edge. -/
theorem existsUnique_mem_of_perfect {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : M ∈ matchingEdgeFinsets G) (hcov : M.biUnion Sym2.toFinset = univ) (v : V) :
    ∃! w, s(v, w) ∈ M := by
  have hv : v ∈ M.biUnion Sym2.toFinset := hcov ▸ mem_univ v
  obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 (Sym2.mem_toFinset.1 hve)
  refine ⟨w, he, fun w' hw' => ?_⟩
  by_contra hne
  have hne' : s(v, w') ≠ s(v, w) := fun h => hne (Sym2.congr_right.1 h)
  have := ((mem_matchingEdgeFinsets_iff G M).1 hM).2 hw' he hne'
  exact Finset.disjoint_left.1 this (show v ∈ s(v, w').toFinset by simp) (by simp)

/-- Counting perfect matchings by the partner of a fixed vertex. -/
theorem perfectMatchingCount_eq_sum_card_filter_mem (G : SimpleGraph V) (v : V) :
    perfectMatchingCount G = ∑ w : V,
      (((matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ).filter
        fun M => s(v, w) ∈ M).card := by
  rw [perfectMatchingCount_def, card_eq_sum_ones]
  simp only [card_eq_sum_ones, sum_filter (s := (matchingEdgeFinsets G).filter _)]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  obtain ⟨hM, hcov⟩ := mem_filter.1 hM
  obtain ⟨w, hw, huniq⟩ := existsUnique_mem_of_perfect hM hcov v
  rw [sum_eq_single w (fun w' _ hw' => by simp [show s(v, w') ∉ M from
    fun h => hw' (huniq w' h)]) (by simp)]
  simp [hw]

omit [Fintype V] in
/-- A vertex lies on the image of an edge under an embedding exactly when its preimage
lies on the edge. -/
theorem apply_mem_map_iff {V' : Type*} (ι : V' ↪ V) (a : V') (f : Sym2 V') :
    ι a ∈ Sym2.map ι f ↔ a ∈ f := by
  rw [Sym2.mem_map]
  exact ⟨fun ⟨b, hb, hba⟩ => ι.injective hba ▸ hb, fun h => ⟨a, h, rfl⟩⟩

omit [Fintype V] in
/-- An edge whose endpoints lie in the range of an embedding is the image of an edge. -/
theorem exists_map_eq_of_forall_mem {V' : Type*} (ι : V' ↪ V) (f : Sym2 V)
    (h : ∀ x ∈ f, ∃ a, ι a = x) : ∃ f', Sym2.map ι f' = f := by
  induction f using Sym2.ind with
  | h x y =>
    obtain ⟨a, rfl⟩ := h x (Sym2.mem_mk_left x y)
    obtain ⟨b, rfl⟩ := h y (Sym2.mem_mk_right _ y)
    exact ⟨s(a, b), by simp⟩

/-- Perfect matchings containing a fixed edge `s(v, w)` correspond to perfect matchings of
a graph embedded onto the remaining vertices. -/
theorem card_filter_mem_perfect_eq {V' : Type*} [Fintype V'] (G : SimpleGraph V)
    (G' : SimpleGraph V') (ι : V' ↪ V) {v w : V} (hvw : G.Adj v w)
    (hadj : ∀ a b, G'.Adj a b ↔ G.Adj (ι a) (ι b))
    (hrange : ∀ x, x ≠ v → x ≠ w → ∃ a, ι a = x) (hv : ∀ a, ι a ≠ v) (hw : ∀ a, ι a ≠ w) :
    (((matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ).filter
        fun M => s(v, w) ∈ M).card = perfectMatchingCount G' := by
  set e := s(v, w)
  set ιs : Sym2 V' ↪ Sym2 V := ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
  have hιs (f : Sym2 V') : ιs f = Sym2.map ι f := rfl
  have hedge (f : Sym2 V') : ιs f ∈ G.edgeSet ↔ f ∈ G'.edgeSet := by
    induction f using Sym2.ind with
    | h a b => simp [hιs, hadj]
  have hne (f : Sym2 V') : ιs f ≠ e := fun h => by
    have : v ∈ ιs f := h ▸ Sym2.mem_mk_left v w
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 this
    exact hv a ha
  have hdisj_e (f : Sym2 V') : Disjoint e.toFinset (ιs f).toFinset := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 (Sym2.mem_toFinset.1 hx')
    rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hx) with h | h
    exacts [hv a h, hw a h]
  -- the edges of a matching through `e` other than `e` come from `V'`
  have hfrom {M : Finset (Sym2 V)} (hM : M ∈ matchingEdgeFinsets G) (he : e ∈ M)
      {f : Sym2 V} (hf : f ∈ M) (hfe : f ≠ e) : ∃ f', ιs f' = f := by
    have hd := ((mem_matchingEdgeFinsets_iff G M).1 hM).2 hf he hfe
    refine exists_map_eq_of_forall_mem ι f fun x hx => hrange x ?_ ?_
    · rintro rfl
      exact Finset.disjoint_left.1 hd (Sym2.mem_toFinset.2 hx) (by simp [e])
    · rintro rfl
      exact Finset.disjoint_left.1 hd (Sym2.mem_toFinset.2 hx) (by simp [e])
  have heM' (M' : Finset (Sym2 V')) : e ∉ M'.map ιs := fun h => by
    obtain ⟨f', -, hf'⟩ := mem_map.1 h
    exact hne f' hf'
  rw [perfectMatchingCount_def]
  refine card_nbij' (fun M => (M.erase e).preimage ιs ιs.injective.injOn)
    (fun M' => insert e (M'.map ιs)) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [mem_coe, mem_filter] at hM
    obtain ⟨⟨hM, hcov⟩, he⟩ := hM
    have hM2 := (mem_matchingEdgeFinsets_iff G M).1 hM
    simp only [mem_coe, mem_filter, mem_matchingEdgeFinsets_iff]
    refine ⟨⟨fun f' hf' => ?_, fun f' hf' g' hg' hfg => ?_⟩, ?_⟩
    · rw [mem_preimage, mem_erase] at hf'
      exact mem_edgeFinset.2 ((hedge f').1 (mem_edgeFinset.1 (hM2.1 hf'.2)))
    · have := hM2.2 (mem_erase.1 (mem_preimage.1 hf')).2 (mem_erase.1 (mem_preimage.1 hg')).2
        (ιs.injective.ne hfg)
      rwa [hιs, hιs, disjoint_toFinset_map_iff ι.injective] at this
    · refine eq_univ_of_forall fun a => mem_biUnion.2 ?_
      obtain ⟨f, hf, haf⟩ := mem_biUnion.1 (hcov ▸ mem_univ (ι a))
      have hfe : f ≠ e := by
        rintro rfl
        rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 haf) with h | h
        exacts [hv a h, hw a h]
      obtain ⟨f', rfl⟩ := hfrom hM he hf hfe
      exact ⟨f', mem_preimage.2 (mem_erase.2 ⟨hfe, hf⟩),
        Sym2.mem_toFinset.2 ((apply_mem_map_iff ι a f').1 (Sym2.mem_toFinset.1 haf))⟩
  · intro M' hM'
    simp only [mem_coe, mem_filter] at hM'
    obtain ⟨hM', hcov'⟩ := hM'
    have hM2 := (mem_matchingEdgeFinsets_iff G' M').1 hM'
    simp only [mem_coe, mem_filter, mem_matchingEdgeFinsets_iff]
    refine ⟨⟨⟨insert_subset_iff.2 ⟨mem_edgeFinset.2 hvw, fun f hf => ?_⟩, ?_⟩, ?_⟩,
      mem_insert_self _ _⟩
    · obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
      exact mem_edgeFinset.2 ((hedge f').2 (mem_edgeFinset.1 (hM2.1 hf')))
    · rw [coe_insert, Set.pairwise_insert]
      refine ⟨?_, fun f hf _ => ?_⟩
      · rw [coe_map, ιs.injective.injOn.pairwise_image]
        intro f' hf' g' hg' hfg
        change Disjoint (ιs f').toFinset (ιs g').toFinset
        rw [hιs, hιs, disjoint_toFinset_map_iff ι.injective]
        exact hM2.2 hf' hg' hfg
      · obtain ⟨f', -, rfl⟩ := mem_map.1 (mem_coe.1 hf)
        exact ⟨hdisj_e f', (hdisj_e f').symm⟩
    · refine eq_univ_of_forall fun x => mem_biUnion.2 ?_
      by_cases hxv : x = v
      · exact ⟨e, mem_insert_self _ _, by simp [e, hxv]⟩
      by_cases hxw : x = w
      · exact ⟨e, mem_insert_self _ _, by simp [e, hxw]⟩
      obtain ⟨a, rfl⟩ := hrange x hxv hxw
      obtain ⟨f', hf', haf'⟩ := mem_biUnion.1 (hcov' ▸ mem_univ a)
      exact ⟨ιs f', mem_insert_of_mem (mem_map_of_mem _ hf'),
        Sym2.mem_toFinset.2 ((apply_mem_map_iff ι a f').2 (Sym2.mem_toFinset.1 haf'))⟩
  · intro M hM
    simp only [mem_coe, mem_filter] at hM
    obtain ⟨⟨hM, -⟩, he⟩ := hM
    ext f
    simp only [mem_insert, mem_map, mem_preimage, mem_erase]
    constructor
    · rintro (rfl | ⟨f', ⟨-, hf'⟩, rfl⟩)
      exacts [he, hf']
    · intro hf
      by_cases hfe : f = e
      · exact Or.inl hfe
      obtain ⟨f', rfl⟩ := hfrom hM he hf hfe
      exact Or.inr ⟨f', ⟨hfe, hf⟩, rfl⟩
  · intro M' _
    dsimp only
    rw [erase_insert (heM' M')]
    ext f'
    simp only [mem_preimage, mem_map' ιs]

/-- Pairing a fixed vertex in the first block gives the multipartite recurrence.
Andrews–Askey–Roy, *Special Functions*, Lemma 6.9.2.
-/
theorem completeMultipartitePerfectMatchingCount_recurrence {r : ℕ}
    (blocks : Fin (r + 1) → ℕ) (hfirst : 0 < blocks 0) :
    completeMultipartitePerfectMatchingCount blocks =
      ∑ j : Fin r, blocks j.succ * completeMultipartitePerfectMatchingCount
        (Function.update (Function.update blocks 0 (blocks 0 - 1)) j.succ
          (blocks j.succ - 1)) := by
  set v0 : (Σ i, Fin (blocks i)) := ⟨0, ⟨0, hfirst⟩⟩
  rw [completeMultipartitePerfectMatchingCount_def,
    perfectMatchingCount_eq_sum_card_filter_mem _ v0, Fintype.sum_sigma, Fin.sum_univ_succ]
  rw [sum_eq_zero (s := (univ : Finset (Fin (blocks 0)))) fun x _ => ?_, zero_add]
  swap
  · simp only [card_eq_zero, filter_eq_empty_iff, mem_filter, and_imp]
    intro M hM _ hmem
    have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hmem
    simp [v0] at this
  refine sum_congr rfl fun j _ => ?_
  rw [completeMultipartitePerfectMatchingCount_def]
  rw [show ∀ c : ℕ, blocks j.succ * c = ∑ _y : Fin (blocks j.succ), c by simp]
  refine sum_congr rfl fun y _ => ?_
  set b' := Function.update (Function.update blocks 0 (blocks 0 - 1)) j.succ
    (blocks j.succ - 1)
  have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
  have hb'0 : b' 0 = blocks 0 - 1 := by simp [b', hj0.symm]
  have hb'j : b' j.succ = blocks j.succ - 1 := by simp [b']
  have hb'i (i : Fin (r + 1)) (hi0 : i ≠ 0) (hij : i ≠ j.succ) : b' i = blocks i := by
    simp [b', hi0, hij]
  set g : Fin (r + 1) → ℕ → ℕ := fun i k =>
    if i = 0 then k + 1 else if i = j.succ then (if k < y then k else k + 1) else k
  have hg_lt (i : Fin (r + 1)) (k : ℕ) (hk : k < b' i) : g i k < blocks i := by
    have hy := y.2
    by_cases hi0 : i = 0
    · subst hi0; rw [hb'0] at hk; simp only [g, ↓reduceIte]; omega
    by_cases hij : i = j.succ
    · subst hij; rw [hb'j] at hk; simp only [g, hi0, ↓reduceIte]; split_ifs <;> omega
    · rw [hb'i i hi0 hij] at hk; simp only [g, hi0, hij, ↓reduceIte]; exact hk
  have hg_inj (i : Fin (r + 1)) : Function.Injective (g i) := by
    intro k k' h
    simp only [g] at h
    split_ifs at h <;> omega
  obtain ⟨emb, hemb⟩ : ∃ emb : ∀ i, Fin (b' i) ↪ Fin (blocks i),
      ∀ i k, ((emb i k : Fin (blocks i)) : ℕ) = g i k :=
    ⟨fun i => ⟨fun k => ⟨g i k, hg_lt i k k.2⟩,
      fun k k' h => Fin.ext (hg_inj i (congrArg Fin.val h))⟩, fun _ _ => rfl⟩
  have hsig {i : Fin (r + 1)} {x x' : Fin (blocks i)} :
      (⟨i, x⟩ : Σ i, Fin (blocks i)) = ⟨i, x'⟩ ↔ (x : ℕ) = x' := by
    rw [Sigma.mk.inj_iff]; simp [Fin.ext_iff]
  refine card_filter_mem_perfect_eq _ _
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) emb) ?_ ?_ ?_ ?_ ?_
  · simpa [v0] using hj0.symm
  · intro a b
    exact Iff.rfl
  · rintro ⟨i, z⟩ hv hw
    have hz := z.2
    have key : ∃ k : Fin (b' i), g i k = z := by
      by_cases hi0 : i = 0
      · subst hi0
        have : (z : ℕ) ≠ 0 := fun h => hv (by rw [hsig]; simpa using h)
        exact ⟨⟨z - 1, by rw [hb'0]; omega⟩, by simp only [g, ↓reduceIte]; omega⟩
      by_cases hij : i = j.succ
      · subst hij
        have : (z : ℕ) ≠ y := fun h => hw (by rw [hsig]; exact h)
        rcases lt_or_gt_of_ne this with h | h
        · exact ⟨⟨z, by rw [hb'j]; omega⟩, by simp [g, hi0, h]⟩
        · refine ⟨⟨z - 1, by rw [hb'j]; omega⟩, ?_⟩
          simp only [g, hi0, ↓reduceIte]
          split_ifs <;> omega
      · exact ⟨⟨z, by rw [hb'i i hi0 hij]; exact hz⟩, by simp [g, hi0, hij]⟩
    obtain ⟨k, hk⟩ := key
    exact ⟨⟨i, k⟩, by
      change (⟨i, emb i k⟩ : Σ i, Fin (blocks i)) = ⟨i, z⟩
      rw [hsig, hemb, hk]⟩
  · rintro ⟨i, k⟩ h
    change (⟨i, emb i k⟩ : Σ i, Fin (blocks i)) = ⟨0, ⟨0, hfirst⟩⟩ at h
    obtain rfl : i = 0 := congrArg Sigma.fst h
    rw [hsig, hemb] at h
    simp [g] at h
  · rintro ⟨i, k⟩ h
    change (⟨i, emb i k⟩ : Σ i, Fin (blocks i)) = ⟨j.succ, y⟩ at h
    obtain rfl : i = j.succ := congrArg Sigma.fst h
    rw [hsig, hemb] at h
    simp only [g, hj0, ↓reduceIte] at h
    split_ifs at h <;> omega

/-- The complete multipartite graph with an empty first block and one further block has a
perfect matching only when it has no vertices. -/
theorem completeMultipartitePerfectMatchingCount_zero_left (n : ℕ) :
    completeMultipartitePerfectMatchingCount ![0, n] = if n = 0 then 1 else 0 := by
  rw [completeMultipartitePerfectMatchingCount_def]
  split_ifs with hn
  · subst hn
    have : IsEmpty (Σ i, Fin (![0, 0] i)) :=
      ⟨fun ⟨i, x⟩ => by fin_cases i <;> exact x.elim0⟩
    rw [perfectMatchingCount_def, card_eq_one]
    refine ⟨∅, ?_⟩
    ext M
    simp [Finset.eq_empty_of_isEmpty M, mem_matchingEdgeFinsets_iff]
  · have hpos : 0 < ![0, n] 1 := by simpa using Nat.pos_of_ne_zero hn
    rw [perfectMatchingCount_eq_sum_card_filter_mem _ ⟨1, ⟨0, hpos⟩⟩]
    refine sum_eq_zero fun x _ => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_filter, and_imp]
    intro M hM _ hmem
    have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hmem
    obtain ⟨i, x⟩ := x
    fin_cases i
    · exact x.elim0
    · simp at this

/-- The bipartite count is a factorial on equal block sizes and zero otherwise.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.9.5.
-/
theorem completeMultipartitePerfectMatchingCount_two (m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![m, n] = if m = n then m.factorial else 0 := by
  induction m generalizing n with
  | zero =>
    rw [completeMultipartitePerfectMatchingCount_zero_left]
    simp [eq_comm]
  | succ m ih =>
    rw [completeMultipartitePerfectMatchingCount_recurrence _ (by simp), Fin.sum_univ_one]
    have hb : Function.update (Function.update ![m + 1, n] 0 (![m + 1, n] 0 - 1))
        (0 : Fin 1).succ (![m + 1, n] (0 : Fin 1).succ - 1) = ![m, n - 1] := by
      funext i
      fin_cases i <;> simp
    rw [hb, ih]
    rcases n with _ | n
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one,
        add_tsub_cancel_right, add_left_inj]
      split_ifs with h
      · subst h; rw [Nat.factorial_succ]
      · rfl

/-- An adjacency-preserving equivalence maps perfect matchings to perfect matchings. -/
theorem map_mem_perfect_of_equiv {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ≃ W) (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {M : Finset (Sym2 V)}
    (hM : M ∈ (matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ) :
    M.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ ∈
      (matchingEdgeFinsets H).filter fun M => M.biUnion Sym2.toFinset = univ := by
  simp only [mem_filter, mem_matchingEdgeFinsets_iff] at hM ⊢
  obtain ⟨⟨hsub, hpw⟩, hcov⟩ := hM
  refine ⟨⟨fun f hf => ?_, ?_⟩, eq_univ_of_forall fun x => mem_biUnion.2 ?_⟩
  · obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
    have := mem_edgeFinset.1 (hsub hf')
    induction f' using Sym2.ind with
    | h a b => simpa [he] using this
  · rw [coe_map, Function.Embedding.coeFn_mk,
      (Sym2.map.injective e.injective).injOn.pairwise_image]
    intro f' hf' g' hg' hfg
    change Disjoint (Sym2.map e f').toFinset (Sym2.map e g').toFinset
    rw [disjoint_toFinset_map_iff e.injective]
    exact hpw hf' hg' hfg
  · obtain ⟨f', hf', hx⟩ := mem_biUnion.1 (hcov ▸ mem_univ (e.symm x))
    refine ⟨Sym2.map e f', mem_map_of_mem _ hf', Sym2.mem_toFinset.2 ?_⟩
    exact Sym2.mem_map.2 ⟨e.symm x, Sym2.mem_toFinset.1 hx, by simp⟩

/-- The perfect matching count is invariant under graph isomorphism. -/
theorem perfectMatchingCount_eq_of_equiv {W : Type*} [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (e : V ≃ W) (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) :
    perfectMatchingCount H = perfectMatchingCount G := by
  have he' : ∀ a b, G.Adj (e.symm a) (e.symm b) ↔ H.Adj a b := fun a b => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  rw [perfectMatchingCount_def, perfectMatchingCount_def]
  refine card_nbij' (fun M => M.map ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩)
    (fun M => M.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩)
    (fun M hM => map_mem_perfect_of_equiv e.symm he' hM)
    (fun M hM => map_mem_perfect_of_equiv e he hM) (fun M _ => ?_) (fun M _ => ?_)
  · convert map_refl (s := M) using 2
    ext f : 1
    simp [Sym2.map_map]
  · convert map_refl (s := M) using 2
    ext f : 1
    simp [Sym2.map_map]

/-- Permuting the blocks does not change the multipartite perfect matching count. -/
theorem completeMultipartitePerfectMatchingCount_comp_perm {r : ℕ} (blocks : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    completeMultipartitePerfectMatchingCount (blocks ∘ σ) =
      completeMultipartitePerfectMatchingCount blocks := by
  rw [completeMultipartitePerfectMatchingCount_def, completeMultipartitePerfectMatchingCount_def]
  refine perfectMatchingCount_eq_of_equiv _ _ (Equiv.sigmaCongrLeft σ).symm fun a b => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := (Equiv.sigmaCongrLeft σ).surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := (Equiv.sigmaCongrLeft σ).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [Equiv.sigmaCongrLeft_apply, σ.injective.ne_iff]

/-- Swapping the first two of three blocks. -/
theorem completeMultipartitePerfectMatchingCount_swap_01 (l m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![l, m, n] =
      completeMultipartitePerfectMatchingCount ![m, l, n] := by
  have h : ![l, m, n] = ![m, l, n] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rw [h, completeMultipartitePerfectMatchingCount_comp_perm]

/-- Swapping the first and the last of three blocks. -/
theorem completeMultipartitePerfectMatchingCount_swap_02 (l m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![l, m, n] =
      completeMultipartitePerfectMatchingCount ![n, m, l] := by
  have h : ![l, m, n] = ![n, m, l] ∘ Equiv.swap 0 2 := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rw [h, completeMultipartitePerfectMatchingCount_comp_perm]

/-- The tripartite recurrence obtained by pairing a vertex of the first block. -/
theorem completeMultipartitePerfectMatchingCount_three_succ (l m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![l + 1, m, n] =
      m * completeMultipartitePerfectMatchingCount ![l, m - 1, n] +
        n * completeMultipartitePerfectMatchingCount ![l, m, n - 1] := by
  rw [completeMultipartitePerfectMatchingCount_recurrence _ (by simp), Fin.sum_univ_two]
  have h1 : Function.update (Function.update ![l + 1, m, n] 0 (![l + 1, m, n] 0 - 1))
      (0 : Fin 2).succ (![l + 1, m, n] (0 : Fin 2).succ - 1) = ![l, m - 1, n] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update (Function.update ![l + 1, m, n] 0 (![l + 1, m, n] 0 - 1))
      (1 : Fin 2).succ (![l + 1, m, n] (1 : Fin 2).succ - 1) = ![l, m, n - 1] := by
    funext i; fin_cases i <;> simp
  rw [h1, h2]
  simp

/-- Three blocks of which the first two are empty. -/
theorem completeMultipartitePerfectMatchingCount_zero_zero (n : ℕ) :
    completeMultipartitePerfectMatchingCount ![0, 0, n] = if n = 0 then 1 else 0 := by
  rw [completeMultipartitePerfectMatchingCount_def]
  split_ifs with hn
  · subst hn
    have : IsEmpty (Σ i, Fin (![0, 0, 0] i)) :=
      ⟨fun ⟨i, x⟩ => by fin_cases i <;> exact x.elim0⟩
    rw [perfectMatchingCount_def, card_eq_one]
    refine ⟨∅, ?_⟩
    ext M
    simp [Finset.eq_empty_of_isEmpty M, mem_matchingEdgeFinsets_iff]
  · have hpos : 0 < ![0, 0, n] 2 := by simpa using Nat.pos_of_ne_zero hn
    rw [perfectMatchingCount_eq_sum_card_filter_mem _ ⟨2, ⟨0, hpos⟩⟩]
    refine sum_eq_zero fun x _ => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_filter, and_imp]
    intro M hM _ hmem
    have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hmem
    obtain ⟨i, x⟩ := x
    fin_cases i
    · exact x.elim0
    · exact x.elim0
    · simp at this

/-- The tripartite count vanishes unless the block sizes have even sum and satisfy the
triangle inequalities. -/
theorem completeMultipartitePerfectMatchingCount_three_eq_zero {l m n : ℕ}
    (h : ¬(Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m)) :
    completeMultipartitePerfectMatchingCount ![l, m, n] = 0 := by
  suffices H : ∀ N l m n, l + m + n = N →
      ¬(Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m) →
      completeMultipartitePerfectMatchingCount ![l, m, n] = 0 from H _ l m n rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l m n hN h
  simp only [Nat.even_iff] at h
  have key : ∀ l m n, l + m + n = N →
      ¬((l + m + n) % 2 = 0 ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m) → 0 < l →
      completeMultipartitePerfectMatchingCount ![l, m, n] = 0 := by
    intro l m n hN h hl
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [completeMultipartitePerfectMatchingCount_three_succ]
    have t1 : m * completeMultipartitePerfectMatchingCount ![l, m - 1, n] = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      rw [ih (l + (m - 1) + n) (by omega) l (m - 1) n rfl ?_, mul_zero]
      simp only [Nat.even_iff]
      omega
    have t2 : n * completeMultipartitePerfectMatchingCount ![l, m, n - 1] = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [ih (l + m + (n - 1)) (by omega) l m (n - 1) rfl ?_, mul_zero]
      simp only [Nat.even_iff]
      omega
    rw [t1, t2]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · rw [completeMultipartitePerfectMatchingCount_swap_02]
        exact key n 0 0 (by omega) (by omega) hn
    · rw [completeMultipartitePerfectMatchingCount_swap_01]
      exact key m 0 n (by omega) (by omega) hm
  · exact key l m n hN h hl

/-- The tripartite count in the parametrization `l = b + c`, `m = a + c`, `n = a + b`,
with the denominators cleared. -/
theorem completeMultipartitePerfectMatchingCount_three_mul (a b c : ℕ) :
    completeMultipartitePerfectMatchingCount ![b + c, a + c, a + b] *
        (a.factorial * b.factorial * c.factorial) =
      (b + c).factorial * (a + c).factorial * (a + b).factorial := by
  suffices H : ∀ N a b c, a + b + c = N →
      completeMultipartitePerfectMatchingCount ![b + c, a + c, a + b] *
          (a.factorial * b.factorial * c.factorial) =
        (b + c).factorial * (a + c).factorial * (a + b).factorial from H _ a b c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have main : ∀ a b c, a + b + c = N → 0 < b + c →
      completeMultipartitePerfectMatchingCount ![b + c, a + c, a + b] *
          (a.factorial * b.factorial * c.factorial) =
        (b + c).factorial * (a + c).factorial * (a + b).factorial := by
    intro a b c hN hbc
    obtain ⟨l, hl⟩ : ∃ l, b + c = l + 1 := ⟨b + c - 1, by omega⟩
    rw [hl, completeMultipartitePerfectMatchingCount_three_succ, add_mul]
    have T1 : (a + c) * completeMultipartitePerfectMatchingCount ![l, a + c - 1, a + b] *
        (a.factorial * b.factorial * c.factorial) =
          c * (l.factorial * (a + c).factorial * (a + b).factorial) := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp
        rw [completeMultipartitePerfectMatchingCount_three_eq_zero (by
          simp only [Nat.even_iff]; omega)]
        simp
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have IH := ih (a + b + c) (by omega) a b c rfl
      rw [show l = b + c by omega, show a + (c + 1) - 1 = a + c by omega]
      calc (a + (c + 1)) * completeMultipartitePerfectMatchingCount ![b + c, a + c, a + b] *
            (a.factorial * b.factorial * (c + 1).factorial)
          = (a + c + 1) * (c + 1) * (completeMultipartitePerfectMatchingCount
              ![b + c, a + c, a + b] * (a.factorial * b.factorial * c.factorial)) := by
            rw [Nat.factorial_succ]; ring
        _ = (a + c + 1) * (c + 1) * ((b + c).factorial * (a + c).factorial *
              (a + b).factorial) := by rw [IH]
        _ = _ := by rw [show a + (c + 1) = a + c + 1 by ring, Nat.factorial_succ (a + c)]; ring
    have T2 : (a + b) * completeMultipartitePerfectMatchingCount ![l, a + c, a + b - 1] *
        (a.factorial * b.factorial * c.factorial) =
          b * (l.factorial * (a + c).factorial * (a + b).factorial) := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp
        rw [completeMultipartitePerfectMatchingCount_three_eq_zero (by
          simp only [Nat.even_iff]; omega)]
        simp
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have IH := ih (a + b + c) (by omega) a b c rfl
      rw [show l = b + c by omega, show a + (b + 1) - 1 = a + b by omega]
      calc (a + (b + 1)) * completeMultipartitePerfectMatchingCount ![b + c, a + c, a + b] *
            (a.factorial * (b + 1).factorial * c.factorial)
          = (a + b + 1) * (b + 1) * (completeMultipartitePerfectMatchingCount
              ![b + c, a + c, a + b] * (a.factorial * b.factorial * c.factorial)) := by
            rw [Nat.factorial_succ]; ring
        _ = (a + b + 1) * (b + 1) * ((b + c).factorial * (a + c).factorial *
              (a + b).factorial) := by rw [IH]
        _ = _ := by rw [show a + (b + 1) = a + b + 1 by ring, Nat.factorial_succ (a + b)]; ring
    rw [T1, T2, Nat.factorial_succ, ← hl]
    ring
  intro a b c hN
  rcases Nat.eq_zero_or_pos (b + c) with hbc | hbc
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by omega
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [completeMultipartitePerfectMatchingCount_zero_zero]
    have := main 0 a 0 (by omega) (by omega)
    simp only [add_zero, zero_add, Nat.factorial_zero, mul_one, one_mul] at this ⊢
    rw [completeMultipartitePerfectMatchingCount_swap_01, ← this]
  · exact main a b c hN hbc

/-- The tripartite factorial formula. Andrews–Askey–Roy, *Special Functions*,
Theorem 6.9.6. -/
theorem completeMultipartitePerfectMatchingCount_three (l m n : ℕ) :
    completeMultipartitePerfectMatchingCount ![l, m, n] =
      if Even (l + m + n) ∧ l ≤ m + n ∧ m ≤ l + n ∧ n ≤ l + m then
        l.factorial * m.factorial * n.factorial /
          (((l + m + n) / 2 - l).factorial * ((l + m + n) / 2 - m).factorial *
            ((l + m + n) / 2 - n).factorial)
      else 0 := by
  split_ifs with h
  · obtain ⟨he, h1, h2, h3⟩ := h
    rw [Nat.even_iff] at he
    obtain ⟨a, b, c, rfl, rfl, rfl⟩ : ∃ a b c, l = b + c ∧ m = a + c ∧ n = a + b :=
      ⟨(l + m + n) / 2 - l, (l + m + n) / 2 - m, (l + m + n) / 2 - n, by omega, by omega,
        by omega⟩
    have hs : (b + c + (a + c) + (a + b)) / 2 = a + b + c := by omega
    rw [hs, show a + b + c - (b + c) = a by omega, show a + b + c - (a + c) = b by omega,
      show a + b + c - (a + b) = c by omega]
    symm
    exact Nat.div_eq_of_eq_mul_left (by positivity)
      (completeMultipartitePerfectMatchingCount_three_mul a b c).symm
  · exact completeMultipartitePerfectMatchingCount_three_eq_zero h

/-- Perfect matchings containing a fixed matching `N` correspond to perfect matchings of a
graph embedded onto the vertices not covered by `N`. -/
theorem card_filter_subset_perfect_eq {V' : Type*} [Fintype V'] (G : SimpleGraph V)
    (G' : SimpleGraph V') (ι : V' ↪ V) {N : Finset (Sym2 V)}
    (hN : N ∈ matchingEdgeFinsets G) (hadj : ∀ a b, G'.Adj a b ↔ G.Adj (ι a) (ι b))
    (hrange : ∀ x, (∀ g ∈ N, x ∉ g) → ∃ a, ι a = x) (hout : ∀ a, ∀ g ∈ N, ι a ∉ g) :
    (((matchingEdgeFinsets G).filter fun M => M.biUnion Sym2.toFinset = univ).filter
        fun M => N ⊆ M).card = perfectMatchingCount G' := by
  set ιs : Sym2 V' ↪ Sym2 V := ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
  have hιs (f : Sym2 V') : ιs f = Sym2.map ι f := rfl
  have hN2 := (mem_matchingEdgeFinsets_iff G N).1 hN
  have hedge (f : Sym2 V') : ιs f ∈ G.edgeSet ↔ f ∈ G'.edgeSet := by
    induction f using Sym2.ind with
    | h a b => simp [hιs, hadj]
  have hne (f : Sym2 V') : ιs f ∉ N := fun h => by
    induction f using Sym2.ind with
    | h a b => exact hout a _ h (by simp [hιs])
  have hdisjN (f : Sym2 V') {g : Sym2 V} (hg : g ∈ N) :
      Disjoint g.toFinset (ιs f).toFinset := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 (Sym2.mem_toFinset.1 hx')
    exact hout a g hg (Sym2.mem_toFinset.1 hx)
  have hfrom {M : Finset (Sym2 V)} (hM : M ∈ matchingEdgeFinsets G) (hNM : N ⊆ M)
      {f : Sym2 V} (hf : f ∈ M) (hfN : f ∉ N) : ∃ f', ιs f' = f := by
    refine exists_map_eq_of_forall_mem ι f fun x hx => hrange x fun g hg hxg => ?_
    have hd := ((mem_matchingEdgeFinsets_iff G M).1 hM).2 hf (hNM hg)
      (fun h => hfN (h ▸ hg))
    exact Finset.disjoint_left.1 hd (Sym2.mem_toFinset.2 hx) (Sym2.mem_toFinset.2 hxg)
  have hdisj (M' : Finset (Sym2 V')) : Disjoint N (M'.map ιs) :=
    Finset.disjoint_left.2 fun f hf hf' => by
      obtain ⟨f', -, rfl⟩ := mem_map.1 hf'
      exact hne f' hf
  rw [perfectMatchingCount_def]
  refine card_nbij' (fun M => (M \ N).preimage ιs ιs.injective.injOn)
    (fun M' => N ∪ M'.map ιs) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [mem_coe, mem_filter] at hM
    obtain ⟨⟨hM, hcov⟩, hNM⟩ := hM
    have hM2 := (mem_matchingEdgeFinsets_iff G M).1 hM
    simp only [mem_coe, mem_filter, mem_matchingEdgeFinsets_iff]
    refine ⟨⟨fun f' hf' => ?_, fun f' hf' g' hg' hfg => ?_⟩, ?_⟩
    · rw [mem_preimage, mem_sdiff] at hf'
      exact mem_edgeFinset.2 ((hedge f').1 (mem_edgeFinset.1 (hM2.1 hf'.1)))
    · have := hM2.2 (mem_sdiff.1 (mem_preimage.1 hf')).1 (mem_sdiff.1 (mem_preimage.1 hg')).1
        (ιs.injective.ne hfg)
      rwa [hιs, hιs, disjoint_toFinset_map_iff ι.injective] at this
    · refine eq_univ_of_forall fun a => mem_biUnion.2 ?_
      obtain ⟨f, hf, haf⟩ := mem_biUnion.1 (hcov ▸ mem_univ (ι a))
      have hfN : f ∉ N := fun h => hout a f h (Sym2.mem_toFinset.1 haf)
      obtain ⟨f', rfl⟩ := hfrom hM hNM hf hfN
      exact ⟨f', mem_preimage.2 (mem_sdiff.2 ⟨hf, hfN⟩),
        Sym2.mem_toFinset.2 ((apply_mem_map_iff ι a f').1 (Sym2.mem_toFinset.1 haf))⟩
  · intro M' hM'
    simp only [mem_coe, mem_filter] at hM'
    obtain ⟨hM', hcov'⟩ := hM'
    have hM2 := (mem_matchingEdgeFinsets_iff G' M').1 hM'
    simp only [mem_coe, mem_filter, mem_matchingEdgeFinsets_iff]
    refine ⟨⟨⟨union_subset hN2.1 fun f hf => ?_, ?_⟩, ?_⟩, subset_union_left⟩
    · obtain ⟨f', hf', rfl⟩ := mem_map.1 hf
      exact mem_edgeFinset.2 ((hedge f').2 (mem_edgeFinset.1 (hM2.1 hf')))
    · rw [coe_union, Set.pairwise_union]
      refine ⟨hN2.2, ?_, fun g hg f hf _ => ?_⟩
      · rw [coe_map, ιs.injective.injOn.pairwise_image]
        intro f' hf' g' hg' hfg
        change Disjoint (ιs f').toFinset (ιs g').toFinset
        rw [hιs, hιs, disjoint_toFinset_map_iff ι.injective]
        exact hM2.2 hf' hg' hfg
      · obtain ⟨f', -, rfl⟩ := mem_map.1 (mem_coe.1 hf)
        exact ⟨hdisjN f' hg, (hdisjN f' hg).symm⟩
    · refine eq_univ_of_forall fun x => mem_biUnion.2 ?_
      by_cases hx : ∃ g ∈ N, x ∈ g
      · obtain ⟨g, hg, hxg⟩ := hx
        exact ⟨g, mem_union_left _ hg, Sym2.mem_toFinset.2 hxg⟩
      simp only [not_exists, not_and] at hx
      obtain ⟨a, rfl⟩ := hrange x hx
      obtain ⟨f', hf', haf'⟩ := mem_biUnion.1 (hcov' ▸ mem_univ a)
      exact ⟨ιs f', mem_union_right _ (mem_map_of_mem _ hf'),
        Sym2.mem_toFinset.2 ((apply_mem_map_iff ι a f').2 (Sym2.mem_toFinset.1 haf'))⟩
  · intro M hM
    simp only [mem_coe, mem_filter] at hM
    obtain ⟨⟨hM, -⟩, hNM⟩ := hM
    ext f
    simp only [mem_union, mem_map, mem_preimage, mem_sdiff]
    constructor
    · rintro (hf | ⟨f', ⟨hf', -⟩, rfl⟩)
      exacts [hNM hf, hf']
    · intro hf
      by_cases hfN : f ∈ N
      · exact Or.inl hfN
      obtain ⟨f', rfl⟩ := hfrom hM hNM hf hfN
      exact Or.inr ⟨f', ⟨hf, hfN⟩, rfl⟩
  · intro M' _
    dsimp only
    rw [union_sdiff_cancel_left (hdisj M')]
    ext f'
    simp only [mem_preimage, mem_map' ιs]

/-- Perfect matchings of the complete graph on `Fin m`: `(m - 1)!!` for even `m`. -/
theorem perfectMatchingCount_top_fin (m : ℕ) :
    perfectMatchingCount (⊤ : SimpleGraph (Fin m)) =
      if Even m then (m - 1).doubleFactorial else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 =>
    split_ifs with h
    swap
    · exact absurd (by decide) h
    rw [show (0 - 1 : ℕ).doubleFactorial = 1 from rfl, perfectMatchingCount_def, card_eq_one]
    refine ⟨∅, ?_⟩
    ext M
    simp [Finset.eq_empty_of_isEmpty M, mem_matchingEdgeFinsets_iff]
  | 1 =>
    split_ifs with h
    · exact absurd h (by decide)
    rw [perfectMatchingCount_eq_sum_card_filter_mem _ 0]
    refine sum_eq_zero fun w _ => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_filter, and_imp]
    intro M hM _ hmem
    have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hmem
    simp [Fin.fin_one_eq_zero w] at this
  | m + 2 =>
    rw [perfectMatchingCount_eq_sum_card_filter_mem _ 0, Fin.sum_univ_succ]
    rw [show ∑ j : Fin (m + 1), _ = ∑ _j : Fin (m + 1), perfectMatchingCount
      (⊤ : SimpleGraph (Fin m)) from sum_congr rfl fun j _ => ?_]
    · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ih m (by omega)]
      rw [card_eq_zero.2 ?_, zero_add]
      swap
      · simp only [filter_eq_empty_iff, mem_filter, and_imp]
        intro M hM _ hmem
        have := ((mem_matchingEdgeFinsets_iff _ M).1 hM).1 hmem
        simp at this
      split_ifs with h1 h2 h2
      · rcases m with _ | m
        · rfl
        · rw [show m + 1 + 2 - 1 = m + 2 by omega, Nat.doubleFactorial_add_two,
            show m + 1 - 1 = m by omega]
      · rw [Nat.even_iff] at h1 h2; omega
      · rw [Nat.even_iff] at h1 h2; omega
      · simp
    · refine card_filter_mem_perfect_eq _ _ ⟨fun k => (j.succAbove k).succ,
        (Fin.succ_injective _).comp Fin.succAbove_right_injective⟩
        (by simpa using (Fin.succ_ne_zero j).symm) (fun a b => ?_)
        (fun x hx0 hxj => ?_) (fun a => Fin.succ_ne_zero _) (fun a => ?_)
      · simp
      · obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 hx0
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := j)
          (fun h => hxj (by rw [h]))
        exact ⟨k, rfl⟩
      · simp

/-- Perfect matchings of a complete graph: `(n - 1)!!` for an even number `n` of
vertices. -/
theorem perfectMatchingCount_top :
    perfectMatchingCount (⊤ : SimpleGraph V) =
      if Even (Fintype.card V) then (Fintype.card V - 1).doubleFactorial else 0 := by
  rw [← perfectMatchingCount_top_fin,
    perfectMatchingCount_eq_of_equiv (⊤ : SimpleGraph V) ⊤ (Fintype.equivFin V) (by simp)]

/-- Perfect matchings of the complete graph containing a matching `N` of `G`. -/
theorem card_filter_subset_perfect_top {G : SimpleGraph V} {N : Finset (Sym2 V)}
    (hN : N ∈ matchingEdgeFinsets G) :
    (((matchingEdgeFinsets (⊤ : SimpleGraph V)).filter
        fun M => M.biUnion Sym2.toFinset = univ).filter fun M => N ⊆ M).card =
      if Even (Fintype.card V - 2 * N.card) then
        (Fintype.card V - 2 * N.card - 1).doubleFactorial else 0 := by
  have hN2 := (mem_matchingEdgeFinsets_iff G N).1 hN
  have hNtop : N ∈ matchingEdgeFinsets (⊤ : SimpleGraph V) := by
    rw [mem_matchingEdgeFinsets_iff]
    refine ⟨fun f hf => ?_, hN2.2⟩
    have := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hN2.1 hf))
    simpa using this
  have hcard : Fintype.card {x : V // ∀ g ∈ N, x ∉ g} = Fintype.card V - 2 * N.card := by
    rw [Fintype.card_subtype, ← card_biUnion_toFinset_of_mem_matchingEdgeFinsets hN,
      ← card_univ_sdiff]
    congr 1
    ext x
    simp
  rw [card_filter_subset_perfect_eq ⊤ (⊤ : SimpleGraph {x : V // ∀ g ∈ N, x ∉ g})
    (Function.Embedding.subtype _) hNtop (by simp [Subtype.ext_iff])
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun a => a.2), perfectMatchingCount_top, hcard]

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
  obtain ⟨P, hP⟩ : ∃ P, P = (matchingEdgeFinsets (⊤ : SimpleGraph V)).filter
    fun M => M.biUnion Sym2.toFinset = univ := ⟨_, rfl⟩
  have h1 : ∀ M ∈ matchingEdgeFinsets G, ((-1 : ℤ) ^ M.card *
      if Even (Fintype.card V - 2 * M.card) then
        (Nat.doubleFactorial (Fintype.card V - 2 * M.card - 1) : ℤ) else 0) =
      ∑ Q ∈ P, if M ⊆ Q then (-1 : ℤ) ^ M.card else 0 := by
    intro M hM
    have hc := card_filter_subset_perfect_top hM
    rw [← hP] at hc
    rw [← sum_filter, sum_const, hc]
    split_ifs <;> simp [mul_comm]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ Q ∈ P, (∑ M ∈ matchingEdgeFinsets G, if M ⊆ Q then (-1 : ℤ) ^ M.card else 0) =
      if Q.filter (· ∈ G.edgeSet) = ∅ then 1 else 0 := by
    intro Q hQ
    rw [← sum_powerset_neg_one_pow_card, ← sum_filter]
    congr 1
    ext M
    have hQ2 := (mem_matchingEdgeFinsets_iff _ Q).1 (mem_filter.1 (hP ▸ hQ)).1
    simp only [mem_filter, mem_powerset, mem_matchingEdgeFinsets_iff, subset_iff]
    constructor
    · rintro ⟨⟨hsub, -⟩, hMQ⟩ f hf
      exact ⟨hMQ hf, mem_edgeFinset.1 (hsub hf)⟩
    · intro h
      refine ⟨⟨fun f hf => mem_edgeFinset.2 (h hf).2, ?_⟩, fun f hf => (h hf).1⟩
      exact hQ2.2.mono fun f hf => (h hf).1
  rw [sum_congr rfl h2, sum_boole]
  have hedge (f : Sym2 V) : f ∈ Gᶜ.edgeSet ↔ ¬f.IsDiag ∧ f ∉ G.edgeSet := by
    induction f using Sym2.ind with
    | h a b => simp [compl_adj]
  have hEq : (matchingEdgeFinsets Gᶜ).filter (fun M => M.biUnion Sym2.toFinset = univ) =
      P.filter (fun Q => Q.filter (· ∈ G.edgeSet) = ∅) := by
    rw [hP]
    ext Q
    simp only [mem_filter, mem_matchingEdgeFinsets_iff, subset_iff, filter_eq_empty_iff,
      mem_edgeFinset, edgeSet_top, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨hsub, hpw⟩, hcov⟩
      exact ⟨⟨⟨fun f hf => ((hedge f).1 (hsub hf)).1, hpw⟩, hcov⟩,
        fun f hf => ((hedge f).1 (hsub hf)).2⟩
    · rintro ⟨⟨⟨hsub, hpw⟩, hcov⟩, hG⟩
      exact ⟨⟨fun f hf => (hedge f).2 ⟨hsub hf, hG hf⟩, hpw⟩, hcov⟩
  rw [perfectMatchingCount_def, hEq]

end SimpleGraph
