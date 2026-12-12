/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Thomae

/-!
# Finite permutation invariants of hypergeometric transformations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapters
3, 4 and 6. Polynomial scaling records the identities at singular parameters
without assigning arbitrary values to quotients of Gamma poles.

## Main results

* `scaledThreeF2_def`: The defining finite polynomial for Rao–Lakshminarayanan §4
* `weberMap_def`: The defining parameter map for Rao–Lakshminarayanan §4
* `weberMap_involutive`: The first parameter generator is an involution, Rao–Lakshminarayanan
  (4.57)–(4.69)
* `scaledThreeF2_weber`: Polynomial Weber–Erdélyi transformation, Rao–Lakshminarayanan
  (4.18)–(4.35)
* `scaledThreeF2_eq`: The polynomial scaling agrees with ordinary finite evaluation on its regular
  locus, Rao–Lakshminarayanan (4.93)
* `finite_reversal`: Reversal of an arbitrary terminating `ₚ₊₁Fₚ(1)`, Rao–Lakshminarayanan (4.28),
  (6.57)–(6.60)
* `balancedPolynomial_def`: The finite formula defining the balanced polynomial of
  Rao–Lakshminarayanan §6
* `balancedPolynomial_perm`: Full `S₆` invariance including singular finite parameters,
  Rao–Lakshminarayanan (6.76)–(6.99)
* `parameters_def`: The defining five-coordinate map of Rao–Lakshminarayanan §4
* `normalized_threeF2_perm`: Full `S₅` invariance of the Gamma-normalized `₃F₂(1)`,
  Rao–Lakshminarayanan (4.107)–(4.122)
-/

public noncomputable section
open Complex Finset
open scoped Nat
namespace DLMF.Hypergeometric

namespace TerminatingTransformations

/-- The denominator-cleared terminating `₃F₂`, Rao–Lakshminarayanan
(4.18)–(4.35). Coordinates are `(a,b,t,d,e)`;
`t=1-N` is used in the transformation theorem. -/
@[expose]
def scaledThreeF2 (N : ℕ) (v : Fin 5 → ℂ) : ℂ :=
  ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k *
    pochhammer (v 0) k * pochhammer (v 1) k / k.factorial *
    pochhammer (v 3 + k) (N - k) * pochhammer (v 4 + k) (N - k)

/-- The Weber–Erdélyi parameter involution, Rao–Lakshminarayanan (4.57). -/
@[expose]
def weberMap (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![v 0, v 4 - v 1, v 2, v 0 + v 2 - v 3, v 4]

/-- The defining finite polynomial for Rao–Lakshminarayanan §4. -/
theorem scaledThreeF2_def (N : ℕ) (v : Fin 5 → ℂ) :
    scaledThreeF2 N v =
      ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k *
        pochhammer (v 0) k * pochhammer (v 1) k / k.factorial *
        pochhammer (v 3 + k) (N - k) * pochhammer (v 4 + k) (N - k) := rfl

/-- The defining parameter map for Rao–Lakshminarayanan §4. -/
theorem weberMap_def (v : Fin 5 → ℂ) :
    weberMap v = ![v 0, v 4 - v 1, v 2, v 0 + v 2 - v 3, v 4] := rfl

/-- The first parameter generator is an involution, Rao–Lakshminarayanan
(4.57)–(4.69). -/
theorem weberMap_involutive : Function.Involutive weberMap := by
  intro v
  funext i
  fin_cases i <;> norm_num [weberMap]

/-- The scaled polynomial is the denominator-cleared `₃F₂` with these parameters. -/
private theorem scaledThreeF2_eq_cleared (N : ℕ) (v : Fin 5 → ℂ) :
    scaledThreeF2 N v = generalizedClearedFiniteHG N {-(N : ℂ), v 0, v 1} {v 3, v 4} := by
  simp only [scaledThreeF2, generalizedClearedFiniteHG, pochhammerProduct, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    mul_assoc]

/-- Polynomial Weber–Erdélyi transformation, Rao–Lakshminarayanan
(4.18)–(4.35). -/
theorem scaledThreeF2_weber (N : ℕ) (v : Fin 5 → ℂ) (ht : v 2 = 1 - N) :
    scaledThreeF2 N v = (-1 : ℂ) ^ N * scaledThreeF2 N (weberMap v) := by
  rw [scaledThreeF2_eq_cleared, scaledThreeF2_eq_cleared]
  have h := generalizedClearedFiniteHG_sheppard N (v 0) (v 1) (v 4) (v 3)
  have ht' : v 0 + v 2 - v 3 = 1 + v 0 - v 3 - N := by rw [ht]; ring
  norm_num [weberMap, ht']
  rw [Multiset.pair_comm (v 1) (v 0), Multiset.pair_comm (v 4) (v 3),
    Multiset.pair_comm (v 4) (1 + v 0 - v 3 - N)] at h
  simpa only [Multiset.insert_eq_cons] using h

/-- The polynomial scaling agrees with ordinary finite evaluation on its
regular locus, Rao–Lakshminarayanan (4.93). -/
theorem scaledThreeF2_eq (N : ℕ) (v : Fin 5 → ℂ)
    (hreg : ∀ k ≤ N, pochhammer (v 3) k * pochhammer (v 4) k ≠ 0) :
    scaledThreeF2 N v = pochhammer (v 3) N * pochhammer (v 4) N *
      generalizedHypergeometricTruncated N {v 0, v 1, -(N : ℂ)} {v 3, v 4} 1 := by
  have hn := hreg N le_rfl
  have hb : ∀ y ∈ ({v 3, v 4} : Multiset ℂ), pochhammer y N ≠ 0 := by
    intro y hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact fun h => hn (by rw [h, zero_mul])
    · exact fun h => hn (by rw [h, mul_zero])
  rw [scaledThreeF2_eq_cleared, generalizedClearedFiniteHG_eq_mul _ _ hb]
  have ha : ({-(N : ℂ), v 0, v 1} : Multiset ℂ) = {v 0, v 1, -(N : ℂ)} := by
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.cons_swap]
    congr 1
    exact Multiset.pair_comm (-(N : ℂ)) (v 1)
  rw [ha]
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

/-- Reversal of an arbitrary terminating `ₚ₊₁Fₚ(1)`, Rao–Lakshminarayanan
(4.28), (6.57)–(6.60). -/
theorem finite_reversal (N : ℕ) (A B : Multiset ℂ) (hcard : A.card = B.card)
    (hreg : ∀ k ≤ N, pochhammerProduct B k ≠ 0)
    (hreg' : ∀ k ≤ N, pochhammerProduct (A.map (fun a => 1 - a - N)) k ≠ 0) :
    generalizedHypergeometricTruncated N (-(N : ℂ) ::ₘ A) B 1 =
      (-1 : ℂ) ^ N * pochhammerProduct A N / pochhammerProduct B N *
        generalizedHypergeometricTruncated N
          (-(N : ℂ) ::ₘ B.map (fun b => 1 - b - N))
          (A.map (fun a => 1 - a - N)) 1 := by
  have hreflect : (fun x : ℂ => 1 - (N : ℂ) - x) = fun x : ℂ => 1 - x - N := by
    funext x
    ring
  have ha : pochhammerProduct A N ≠ 0 := by
    intro h
    have he := pochhammerProduct_reflect_mul A (m := N) (j := 0) (Nat.zero_le N)
    rw [hreflect, Nat.sub_zero, h, mul_zero] at he
    have hp : pochhammerProduct A 0 = 1 := by simp [pochhammerProduct, pochhammer_zero]
    exact hreg' N le_rfl (by simpa only [hp, one_mul] using he)
  have h := generalizedHypergeometricTruncated_inversion A B N
    (show (1 : ℂ) ≠ 0 by norm_num) ha (hreg N le_rfl)
  have hsign : (-1 : ℂ) ^ (A.card + B.card) = 1 := by
    rw [hcard, pow_add, ← sq]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simpa only [hreflect, hsign, div_one, mul_comm (pochhammerProduct A N)] using h

/-- The balanced denominator-cleared polynomial, Rao–Lakshminarayanan
(6.76)–(6.99). -/
@[expose]
def balancedPolynomial (N : ℕ) (x : Fin 6 → ℂ) : ℂ :=
  ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k / k.factorial *
    pochhammer (x 0 + x 1) k * pochhammer (x 1 + x 2) k *
    pochhammer (x 0 + x 2) k *
    ∏ i : Fin 3, pochhammer (x 0 + x 1 + x 2 + x ⟨i.val + 3, by omega⟩ + k) (N - k)

/-- The finite formula defining the balanced polynomial of Rao–Lakshminarayanan §6. -/
theorem balancedPolynomial_def (N : ℕ) (x : Fin 6 → ℂ) :
    balancedPolynomial N x =
      ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k / k.factorial *
        pochhammer (x 0 + x 1) k * pochhammer (x 1 + x 2) k *
        pochhammer (x 0 + x 2) k *
        ∏ i : Fin 3, pochhammer (x 0 + x 1 + x 2 + x ⟨i.val + 3, by omega⟩ + k) (N - k) := rfl

/-- The balanced polynomial is the cleared `₄F₃` of its upper and lower coordinates. -/
private theorem balancedPolynomial_eq_cleared (N : ℕ) (x : Fin 6 → ℂ) :
    balancedPolynomial N x = generalizedClearedFiniteHG N
      {-(N : ℂ), x 0 + x 1, x 1 + x 2, x 0 + x 2}
      {x 0 + x 1 + x 2 + x 3, x 0 + x 1 + x 2 + x 4, x 0 + x 1 + x 2 + x 5} := by
  unfold balancedPolynomial generalizedClearedFiniteHG
  apply sum_congr rfl
  intro k _
  rw [Fin.prod_univ_three]
  norm_num [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- Whipple's transformation exchanges the middle coordinates across the two triples. -/
private theorem balancedPolynomial_swap_middle (N : ℕ) (x : Fin 6 → ℂ)
    (hx : ∑ i, x i = 1 - N) :
    balancedPolynomial N x = balancedPolynomial N (x ∘ Equiv.swap 2 3) := by
  norm_num [Fin.sum_univ_succ] at hx
  have h := generalizedClearedFiniteHG_whipple N (x 0 + x 1) (x 1 + x 2) (x 0 + x 2)
    (x 0 + x 1 + x 2 + x 3) (x 0 + x 1 + x 2 + x 4) (x 0 + x 1 + x 2 + x 5)
    (by linear_combination -hx)
  have e1 : x 0 + x 1 + x 2 + x 3 - (x 1 + x 2) = x 0 + x 3 := by ring
  have e2 : x 0 + x 1 + x 2 + x 3 - (x 0 + x 2) = x 1 + x 3 := by ring
  have e3 : x 0 + x 1 - (x 0 + x 1 + x 2 + x 4) - N + 1 = x 0 + x 1 + x 3 + x 5 := by
    linear_combination -hx
  have e4 : x 0 + x 1 - (x 0 + x 1 + x 2 + x 5) - N + 1 = x 0 + x 1 + x 3 + x 4 := by
    linear_combination -hx
  rw [e1, e2, e3, e4] at h
  rw [balancedPolynomial_eq_cleared, h, balancedPolynomial_eq_cleared]
  norm_num [Function.comp_def, Equiv.swap_apply_def]
  congr 1 <;> simp only [← Multiset.singleton_add, add_assoc, add_left_comm, add_comm]

/-- The other adjacent transpositions permute either the upper or lower multiset. -/
private theorem balancedPolynomial_swap_within (N : ℕ) (x : Fin 6 → ℂ)
    (i : Fin 5) (hi : i ≠ 2) :
    balancedPolynomial N x = balancedPolynomial N (x ∘ Equiv.swap i.castSucc i.succ) := by
  rw [balancedPolynomial_eq_cleared, balancedPolynomial_eq_cleared]
  fin_cases i <;> norm_num [Fin.castSucc, Fin.succ] at hi
  all_goals
    norm_num [Fin.castSucc, Fin.succ, Function.comp_def, Equiv.swap_apply_def]
    congr 1 <;> simp only [← Multiset.singleton_add, add_assoc, add_left_comm, add_comm]
  · rw [add_comm (x 1) (x 0)]
    abel
  · simp only [add_left_comm (x 1) (x 0)]

/-- Full `S₆` invariance including singular finite parameters,
Rao–Lakshminarayanan (6.76)–(6.99). -/
theorem balancedPolynomial_perm (N : ℕ) (x : Fin 6 → ℂ)
    (hx : ∑ i, x i = 1 - N) (π : Equiv.Perm (Fin 6)) :
    balancedPolynomial N x = balancedPolynomial N (x ∘ π) := by
  let M : Submonoid (Equiv.Perm (Fin 6)) :=
    { carrier := {ρ | ∀ y : Fin 6 → ℂ, (∑ i, y i = 1 - N) →
        balancedPolynomial N y = balancedPolynomial N (y ∘ ρ)}
      one_mem' := by intro y _; rfl
      mul_mem' := by
        intro ρ σ hρ hσ y hy
        have hyρ : ∑ i, (y ∘ ρ) i = 1 - N :=
          (Equiv.sum_comp ρ y).trans hy
        exact (hρ y hy).trans (hσ (y ∘ ρ) hyρ) }
  have hM : Submonoid.closure (Set.range fun i : Fin 5 => Equiv.swap i.castSucc i.succ) ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro - ⟨i, rfl⟩ y hy
    by_cases hi : i = 2
    · subst i
      exact balancedPolynomial_swap_middle N y hy
    · exact balancedPolynomial_swap_within N y i hi
  have hπ : π ∈ M := by
    apply hM
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  exact hπ x hx

end TerminatingTransformations

namespace ThomaeCoordinates

/-- The affine five-coordinate Gauss parameters of the `S₅` invariant,
Rao–Lakshminarayanan (4.107)–(4.122). -/
@[expose]
def parameters (x : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![1 / 2 + x 0 + x 3 + x 4, 1 / 2 + x 1 + x 3 + x 4,
    1 / 2 + x 2 + x 3 + x 4, 1 + (∑ i, x i) + x 3, 1 + (∑ i, x i) + x 4]

/-- The defining five-coordinate map of Rao–Lakshminarayanan §4. -/
theorem parameters_def (x : Fin 5 → ℂ) : parameters x =
    ![1 / 2 + x 0 + x 3 + x 4, 1 / 2 + x 1 + x 3 + x 4,
      1 / 2 + x 2 + x 3 + x 4, 1 + (∑ i, x i) + x 3, 1 + (∑ i, x i) + x 4] := rfl

/-- The lower parameter `1 + ∑ x + x i` attached to the coordinate `i`. -/
def pairLower (x : Fin 5 → ℂ) (i : Fin 5) : ℂ := 1 + (∑ t, x t) + x i

/-- The parameter excess `1/2 + ∑ x - x i - x j` attached to the pair `{i, j}`. -/
def pairExcess (x : Fin 5 → ℂ) (i j : Fin 5) : ℂ := 1 / 2 + (∑ t, x t) - x i - x j

/-- The Gamma-normalized `₃F₂(1)` attached to the pair `{i, j}`: its lower parameters are
`pairLower x i`, `pairLower x j`, and its upper parameters are `1/2 + x k + x i + x j` for the
three remaining coordinates `k`. -/
def pairValue (x : Fin 5 → ℂ) (i j : Fin 5) : ℂ :=
  generalizedHypergeometric
      ((univ.filter fun t => t ≠ i ∧ t ≠ j).val.map fun k => 1 / 2 + x k + x i + x j)
      {pairLower x i, pairLower x j} 1 /
    (Gamma (pairLower x i) * Gamma (pairLower x j) * Gamma (pairExcess x i j))

/-- The pair excess is symmetric. -/
theorem pairExcess_comm (x : Fin 5 → ℂ) (i j : Fin 5) :
    pairExcess x i j = pairExcess x j i := by
  simp only [pairExcess]; ring

/-- The normalized pair value is symmetric. -/
theorem pairValue_comm (x : Fin 5 → ℂ) (i j : Fin 5) :
    pairValue x i j = pairValue x j i := by
  unfold pairValue
  have hf : (univ.filter fun t => t ≠ i ∧ t ≠ j) = univ.filter fun t => t ≠ j ∧ t ≠ i :=
    Finset.filter_congr fun _ _ => and_comm
  have hg : (fun k => 1 / 2 + x k + x i + x j) = fun k => 1 / 2 + x k + x j + x i := by
    funext k; ring
  rw [hf, hg, pairExcess_comm x i j, Multiset.pair_comm (pairLower x i),
    mul_comm (Gamma (pairLower x i))]

/-- Five distinct coordinates exhausting `Fin 5`: the filter of the complement of `{i, j}`. -/
theorem filter_ne_ne_val {i j k l m : Fin 5}
    (hcov : ∀ t : Fin 5, t = i ∨ t = j ∨ t = k ∨ t = l ∨ t = m)
    (hnd : [i, j, k, l, m].Nodup) :
    (univ.filter fun t => t ≠ i ∧ t ≠ j).val = {k, l, m} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or] at hnd
  obtain ⟨⟨hij, hik, hil, him⟩, ⟨hjk, hjl, hjm⟩, ⟨hkl, hkm⟩, hlm, -⟩ := hnd
  refine (Multiset.Nodup.ext (univ.filter _).nodup ?_).mpr ?_
  · simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, not_or]
    exact ⟨⟨hkl, hkm⟩, hlm, trivial⟩
  · intro t
    simp only [Finset.mem_val, mem_filter, mem_univ, true_and, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hcov t with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · rintro (rfl | rfl | rfl) <;> exact ⟨by grind, by grind⟩

/-- One Thomae step, DLMF 16.4.11: the normalized value of the pair `{i, j}` equals that of
`{i, k}` when the three lower parameters are regular and both excesses have positive real
part. -/
theorem pairValue_step (x : Fin 5 → ℂ) {i j k l m : Fin 5}
    (hcov : ∀ t : Fin 5, t = i ∨ t = j ∨ t = k ∨ t = l ∨ t = m) (hnd : [i, j, k, l, m].Nodup)
    (hi : ∀ n : ℕ, pairLower x i ≠ -n) (hj : ∀ n : ℕ, pairLower x j ≠ -n)
    (hk : ∀ n : ℕ, pairLower x k ≠ -n) (hs : 0 < (pairExcess x i j).re)
    (hs' : 0 < (pairExcess x i k).re) : pairValue x i j = pairValue x i k := by
  have hT : ∑ t, x t = x i + x j + x k + x l + x m := by
    have hu : (univ : Finset (Fin 5)) = [i, j, k, l, m].toFinset := by
      ext t; simpa using hcov t
    rw [hu, List.sum_toFinset _ hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hcov' : ∀ t : Fin 5, t = i ∨ t = k ∨ t = j ∨ t = l ∨ t = m := by
    intro t; rcases hcov t with h | h | h | h | h <;> simp [h]
  have hnd' : [i, k, j, l, m].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or] at hnd ⊢
    tauto
  unfold pairValue
  rw [filter_ne_ne_val hcov hnd, filter_ne_ne_val hcov' hnd']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have e₁ : pairLower x i + pairLower x j - (1 / 2 + x l + x i + x j) -
      (1 / 2 + x m + x i + x j) = pairLower x k := by simp only [pairLower]; rw [hT]; ring
  have e₂ : pairLower x i + pairLower x j - (1 / 2 + x k + x i + x j) -
      (1 / 2 + x l + x i + x j) - (1 / 2 + x m + x i + x j) = pairExcess x i j := by
    simp only [pairLower, pairExcess]; rw [hT]; ring
  have e₃ : pairLower x j - (1 / 2 + x k + x i + x j) = pairExcess x i k := by
    simp only [pairLower, pairExcess]; ring
  have e₄ : pairLower x i - (1 / 2 + x l + x i + x j) = 1 / 2 + x m + x i + x k := by
    simp only [pairLower]; rw [hT]; ring
  have e₅ : pairLower x i - (1 / 2 + x m + x i + x j) = 1 / 2 + x l + x i + x k := by
    simp only [pairLower]; rw [hT]; ring
  have e₆ : (1 / 2 + x k + x i + x j) = 1 / 2 + x j + x i + x k := by ring
  have hb : LowerParametersRegular {pairLower x i, pairLower x j, pairLower x i + pairLower x j -
      (1 / 2 + x l + x i + x j) - (1 / 2 + x m + x i + x j)} := by
    rw [e₁]
    intro y hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hi, hj, hk]
  have h := ThomaeTransformation.generalizedHypergeometric_eq hb (by rw [e₂]; exact hs)
    (by rw [e₃]; exact hs')
  rw [e₁, e₂, e₃, e₄, e₅] at h
  simp only [Multiset.insert_eq_cons] at h
  have hm : ((1 / 2 + x m + x i + x k) ::ₘ {1 / 2 + x l + x i + x k} : Multiset ℂ) =
      (1 / 2 + x l + x i + x k) ::ₘ {1 / 2 + x m + x i + x k} := Multiset.pair_comm _ _
  rw [h, e₆, hm]
  have hΓj : Gamma (pairLower x j) ≠ 0 := Gamma_ne_zero hj
  have hΓs : Gamma (pairExcess x i j) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hΓi : Gamma (pairLower x i) ≠ 0 := Gamma_ne_zero hi
  have hΓk : Gamma (pairLower x k) ≠ 0 := Gamma_ne_zero hk
  have hΓs' : Gamma (pairExcess x i k) ≠ 0 := Gamma_ne_zero_of_re_pos hs'
  field_simp

/-- Two further coordinates complete three distinct ones to an enumeration of `Fin 5`. -/
theorem exists_complement {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ l m : Fin 5, (∀ t : Fin 5, t = i ∨ t = j ∨ t = k ∨ t = l ∨ t = m) ∧
      [i, j, k, l, m].Nodup := by
  revert i j k
  decide +kernel

/-- One Thomae step between two pairs sharing the coordinate `i`. -/
theorem pairValue_step_of_ne (x : Fin 5 → ℂ) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : ∀ n : ℕ, pairLower x i ≠ -n) (hj : ∀ n : ℕ, pairLower x j ≠ -n)
    (hk : ∀ n : ℕ, pairLower x k ≠ -n) (hs : 0 < (pairExcess x i j).re)
    (hs' : 0 < (pairExcess x i k).re) : pairValue x i j = pairValue x i k := by
  obtain ⟨l, m, hcov, hnd⟩ := exists_complement hij hik hjk
  exact pairValue_step x hcov hnd hi hj hk hs hs'

/-- Two pairs sharing a coordinate, with regular lower parameters and positive excesses, have
the same normalized value. -/
theorem pairValue_eq_of_mem (x : Fin 5 → ℂ) {i j q : Fin 5} (hij : i ≠ j) (hiq : i ≠ q)
    (hi : ∀ n : ℕ, pairLower x i ≠ -n) (hj : ∀ n : ℕ, pairLower x j ≠ -n)
    (hq : ∀ n : ℕ, pairLower x q ≠ -n) (hs : 0 < (pairExcess x i j).re)
    (hs' : 0 < (pairExcess x i q).re) : pairValue x i j = pairValue x i q := by
  rcases eq_or_ne j q with rfl | hjq
  · rfl
  · exact pairValue_step_of_ne x hij hiq hjq hi hj hq hs hs'

/-- Any two pairs with regular lower parameters and positive excesses have the same normalized
value: at most two Thomae steps, routed through a pair of positive excess. -/
theorem pairValue_eq (x : Fin 5 → ℂ) {i j p q : Fin 5} (hij : i ≠ j) (hpq : p ≠ q)
    (hi : ∀ n : ℕ, pairLower x i ≠ -n) (hj : ∀ n : ℕ, pairLower x j ≠ -n)
    (hp : ∀ n : ℕ, pairLower x p ≠ -n) (hq : ∀ n : ℕ, pairLower x q ≠ -n)
    (hs : 0 < (pairExcess x i j).re) (hs' : 0 < (pairExcess x p q).re) :
    pairValue x i j = pairValue x p q := by
  have hc : ∀ {u v : Fin 5}, 0 < (pairExcess x u v).re → 0 < (pairExcess x v u).re :=
    fun h => by rwa [pairExcess_comm]
  rcases eq_or_ne p i with rfl | hpi
  · exact pairValue_eq_of_mem x hij hpq hp hj hq hs hs'
  rcases eq_or_ne p j with rfl | hpj
  · rw [pairValue_comm x i]
    exact pairValue_eq_of_mem x hij.symm hpq hp hi hq (hc hs) hs'
  rcases eq_or_ne q i with rfl | hqi
  · rw [pairValue_comm x p]
    exact pairValue_eq_of_mem x hij hpq.symm hq hj hp hs (hc hs')
  rcases eq_or_ne q j with rfl | hqj
  · rw [pairValue_comm x i, pairValue_comm x p]
    exact pairValue_eq_of_mem x hij.symm hpq.symm hq hi hp (hc hs) (hc hs')
  have e := congrArg Complex.re (show pairExcess x i p + pairExcess x j q =
    pairExcess x i j + pairExcess x p q by simp only [pairExcess]; ring)
  simp only [Complex.add_re] at e
  by_cases h : 0 < (pairExcess x i p).re
  · rw [pairValue_step_of_ne x hij hpi.symm (Ne.symm hpj) hi hj hp hs h, pairValue_comm]
    exact pairValue_step_of_ne x hpi hpq hqi.symm hp hi hq (hc h) hs'
  · have h' : 0 < (pairExcess x j q).re := by linarith
    rw [pairValue_comm, pairValue_step_of_ne x hij.symm hqj.symm hqi.symm hj hi hq (hc hs) h',
      pairValue_comm, pairValue_comm x p]
    exact pairValue_step_of_ne x hqj hpq.symm hpj.symm hq hj hp (hc h') (hc hs')

/-- The lower parameter of `parameters (x ∘ π)` in position `3`. -/
theorem parameters_comp_three (x : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5)) :
    parameters (x ∘ π) 3 = pairLower x (π 3) := by
  have hsum : ∑ i, x (π i) = ∑ i, x i := Equiv.sum_comp π x
  simp [parameters, pairLower, hsum]

/-- The lower parameter of `parameters (x ∘ π)` in position `4`. -/
theorem parameters_comp_four (x : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5)) :
    parameters (x ∘ π) 4 = pairLower x (π 4) := by
  have hsum : ∑ i, x (π i) = ∑ i, x i := Equiv.sum_comp π x
  simp [parameters, pairLower, hsum]

/-- The parameter excess of `parameters (x ∘ π)`. -/
theorem parameters_comp_excess (x : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5)) :
    parameters (x ∘ π) 3 + parameters (x ∘ π) 4 - parameters (x ∘ π) 0 -
      parameters (x ∘ π) 1 - parameters (x ∘ π) 2 = pairExcess x (π 3) (π 4) := by
  have hsum : ∑ i, x (π i) = ∑ i, x i := Equiv.sum_comp π x
  simp [parameters, pairExcess, hsum]
  rw [← hsum, Fin.sum_univ_five]
  ring

/-- The Gamma-normalized `₃F₂(1)` of `parameters (x ∘ π)` is the normalized value of the pair
`{π 3, π 4}`. -/
theorem normalized_eq_pairValue (x : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5)) :
    generalizedHypergeometric {(parameters (x ∘ π)) 0, (parameters (x ∘ π)) 1,
        (parameters (x ∘ π)) 2} {(parameters (x ∘ π)) 3, (parameters (x ∘ π)) 4} 1 /
      (Gamma ((parameters (x ∘ π)) 3) * Gamma ((parameters (x ∘ π)) 4) *
        Gamma ((parameters (x ∘ π)) 3 + (parameters (x ∘ π)) 4 -
          (parameters (x ∘ π)) 0 - (parameters (x ∘ π)) 1 - (parameters (x ∘ π)) 2)) =
      pairValue x (π 3) (π 4) := by
  have hcov : ∀ t : Fin 5, t = π 3 ∨ t = π 4 ∨ t = π 0 ∨ t = π 1 ∨ t = π 2 := by
    intro t
    obtain ⟨u, rfl⟩ := π.surjective t
    fin_cases u <;> simp
  have hnd : [π 3, π 4, π 0, π 1, π 2].Nodup := by
    have h : [π 3, π 4, π 0, π 1, π 2] = [3, 4, 0, 1, 2].map π := rfl
    rw [h]
    exact (List.nodup_map_iff π.injective).mpr (by decide)
  unfold pairValue
  rw [filter_ne_ne_val hcov hnd, parameters_comp_excess, parameters_comp_three,
    parameters_comp_four]
  rfl

/-- Full `S₅` invariance of the Gamma-normalized `₃F₂(1)`,
Rao–Lakshminarayanan (4.107)–(4.122). Both ordinary
series converge on the stated common excess domain. -/
theorem normalized_threeF2_perm (x : Fin 5 → ℂ) (π : Equiv.Perm (Fin 5))
    (hreg : LowerParametersRegular {(parameters x) 3, (parameters x) 4})
    (hreg' : LowerParametersRegular {(parameters (x ∘ π)) 3, (parameters (x ∘ π)) 4})
    (hex : 0 < ((parameters x) 3 + (parameters x) 4 -
      (parameters x) 0 - (parameters x) 1 - (parameters x) 2).re)
    (hex' : 0 < ((parameters (x ∘ π)) 3 + (parameters (x ∘ π)) 4 -
      (parameters (x ∘ π)) 0 - (parameters (x ∘ π)) 1 - (parameters (x ∘ π)) 2).re) :
    generalizedHypergeometric {(parameters x) 0, (parameters x) 1, (parameters x) 2}
      {(parameters x) 3, (parameters x) 4} 1 /
      (Gamma ((parameters x) 3) * Gamma ((parameters x) 4) *
        Gamma ((parameters x) 3 + (parameters x) 4 -
          (parameters x) 0 - (parameters x) 1 - (parameters x) 2)) =
    generalizedHypergeometric {(parameters (x ∘ π)) 0, (parameters (x ∘ π)) 1,
        (parameters (x ∘ π)) 2} {(parameters (x ∘ π)) 3, (parameters (x ∘ π)) 4} 1 /
      (Gamma ((parameters (x ∘ π)) 3) * Gamma ((parameters (x ∘ π)) 4) *
        Gamma ((parameters (x ∘ π)) 3 + (parameters (x ∘ π)) 4 -
          (parameters (x ∘ π)) 0 - (parameters (x ∘ π)) 1 - (parameters (x ∘ π)) 2)) := by
  refine Eq.trans (b := pairValue x 3 4) (normalized_eq_pairValue x (Equiv.refl _)) ?_
  rw [normalized_eq_pairValue x π]
  have m3 : ∀ u v : ℂ, u ∈ ({u, v} : Multiset ℂ) := fun u v => Multiset.mem_cons_self _ _
  have m4 : ∀ u v : ℂ, v ∈ ({u, v} : Multiset ℂ) :=
    fun u v => Multiset.mem_cons.mpr (Or.inr (Multiset.mem_singleton_self _))
  have h3 : ∀ n : ℕ, pairLower x 3 ≠ -n := hreg _ (m3 _ _)
  have h4 : ∀ n : ℕ, pairLower x 4 ≠ -n := hreg _ (m4 _ _)
  have hp : ∀ n : ℕ, pairLower x (π 3) ≠ -n := by
    rw [← parameters_comp_three]; exact hreg' _ (m3 _ _)
  have hq : ∀ n : ℕ, pairLower x (π 4) ≠ -n := by
    rw [← parameters_comp_four]; exact hreg' _ (m4 _ _)
  have hs : 0 < (pairExcess x 3 4).re := by
    have h := parameters_comp_excess x (Equiv.refl _)
    simp only [Equiv.refl_apply] at h
    rw [← h]; exact hex
  have hs' : 0 < (pairExcess x (π 3) (π 4)).re := by
    rw [← parameters_comp_excess]; exact hex'
  exact pairValue_eq x (by decide) (π.injective.ne (by decide)) h3 h4 hp hq hs hs'

end ThomaeCoordinates
end DLMF.Hypergeometric
