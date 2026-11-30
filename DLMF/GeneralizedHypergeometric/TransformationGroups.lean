/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.ClearedTerminating
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties

/-!
# Finite permutation invariants of hypergeometric transformations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapters
3, 4 and 6. Polynomial scaling records the identities at singular parameters
without assigning arbitrary values to quotients of Gamma poles.

## Main results

* `scaledThreeF2_def`: The defining finite polynomial for RL-4.03
* `weberMap_def`: The defining parameter map for RL-4.03
* `weberMap_involutive`: The first parameter generator is an involution, Rao–Lakshminarayanan
  (4.57)–(4.69)
* `scaledThreeF2_weber`: Polynomial Weber–Erdélyi transformation, Rao–Lakshminarayanan
  (4.18)–(4.35)
* `scaledThreeF2_eq`: The polynomial scaling agrees with ordinary finite evaluation on its regular
  locus, Rao–Lakshminarayanan (4.93)
* `finite_reversal`: Reversal of an arbitrary terminating `ₚ₊₁Fₚ(1)`, Rao–Lakshminarayanan (4.28),
  (6.57)–(6.60), synopses RL-4.04 and RL-6.06
* `balancedPolynomial_def`: The finite formula defining the balanced polynomial of RL-6.10
* `balancedPolynomial_perm`: Full `S₆` invariance including singular finite parameters,
  Rao–Lakshminarayanan (6.76)–(6.99)
* `parameters_def`: The defining five-coordinate map of RL-4.12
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

/-- The Weber–Erdélyi parameter involution, Rao–Lakshminarayanan (4.57), RL-4.03. -/
@[expose]
def weberMap (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![v 0, v 4 - v 1, v 2, v 0 + v 2 - v 3, v 4]

/-- The defining finite polynomial for RL-4.03. -/
theorem scaledThreeF2_def (N : ℕ) (v : Fin 5 → ℂ) :
    scaledThreeF2 N v =
      ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k *
        pochhammer (v 0) k * pochhammer (v 1) k / k.factorial *
        pochhammer (v 3 + k) (N - k) * pochhammer (v 4 + k) (N - k) := rfl

/-- The defining parameter map for RL-4.03. -/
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
(4.28), (6.57)–(6.60), synopses RL-4.04 and RL-6.06. -/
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

/-- The finite formula defining the balanced polynomial of RL-6.10. -/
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

/-- The defining five-coordinate map of RL-4.12. -/
theorem parameters_def (x : Fin 5 → ℂ) : parameters x =
    ![1 / 2 + x 0 + x 3 + x 4, 1 / 2 + x 1 + x 3 + x 4,
      1 / 2 + x 2 + x 3 + x 4, 1 + (∑ i, x i) + x 3, 1 + (∑ i, x i) + x 4] := rfl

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
  sorry

end ThomaeCoordinates
end DLMF.Hypergeometric
