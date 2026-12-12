/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.TransformationGroups
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The actual linear group of Thomae parameter transformations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
(4.107)–(4.122), pp. 4-18–4-20. The generators act on
`(a,b,c,d,e)` itself; their generated group is identified with the five-coordinate
permutation group of the normalized Thomae invariant.

## Main results

* `thomaeEquiv_apply`: The forward Thomae transformation
* `thomaeEquiv_symm_apply`: The inverse linear Thomae parameter map
* `thomaeEquiv_parameters`: The Thomae generator is a five-cycle in the invariant coordinates,
  Rao–Lakshminarayanan (4.107)–(4.122)
* `linearGenerator_def`: The defining four linear generators
* `linearGroup_def`: The generating description of the Thomae linear group
* `exists_linearGroup_mulEquiv_perm_five`: Conjugating the parameter action by the affine coordinate
  map gives the full five-coordinate permutation group, Rao–Lakshminarayanan RL-4.12
* `card_linearGroup`: The Thomae group has order 120, Rao–Lakshminarayanan RL-4.12
-/

public noncomputable section
namespace DLMF.Hypergeometric.ThomaeCoordinates

/-- The Thomae parameter permutation with its explicit linear inverse,
Rao–Lakshminarayanan (4.107)–(4.122). -/
@[expose]
def thomaeEquiv : Equiv.Perm (Fin 5 → ℂ) where
  toFun v :=
    let s := v 3 + v 4 - v 0 - v 1 - v 2
    ![v 3 - v 0, v 4 - v 0, s, s + v 1, s + v 2]
  invFun v := ![v 3 + v 4 - v 0 - v 1 - v 2, v 3 - v 2, v 4 - v 2,
    v 3 + v 4 - v 1 - v 2, v 3 + v 4 - v 0 - v 2]
  left_inv v := by ext i; fin_cases i <;> norm_num <;> ring
  right_inv v := by ext i; fin_cases i <;> norm_num <;> ring

/-- The forward Thomae transformation. -/
theorem thomaeEquiv_apply (v : Fin 5 → ℂ) :
    thomaeEquiv v =
      let s := v 3 + v 4 - v 0 - v 1 - v 2
      ![v 3 - v 0, v 4 - v 0, s, s + v 1, s + v 2] := rfl

/-- The inverse linear Thomae parameter map. -/
theorem thomaeEquiv_symm_apply (v : Fin 5 → ℂ) :
    thomaeEquiv.symm v =
      ![v 3 + v 4 - v 0 - v 1 - v 2, v 3 - v 2, v 4 - v 2,
        v 3 + v 4 - v 1 - v 2, v 3 + v 4 - v 0 - v 2] := rfl

/-- The Thomae generator is a five-cycle in the invariant coordinates,
Rao–Lakshminarayanan (4.107)–(4.122). -/
theorem thomaeEquiv_parameters (x : Fin 5 → ℂ) :
    thomaeEquiv (parameters x) = parameters ![x 3, x 4, x 0, x 1, x 2] := by
  ext i
  fin_cases i <;> norm_num [thomaeEquiv, parameters, Fin.sum_univ_succ] <;> ring

/-- The three upper/lower swaps and the Thomae map,
Rao–Lakshminarayanan (4.107)–(4.122). -/
@[expose]
def linearGenerator : Fin 4 → Equiv.Perm (Fin 5 → ℂ) :=
  ![Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl ℂ),
    Equiv.arrowCongr (Equiv.swap 1 2) (Equiv.refl ℂ),
    Equiv.arrowCongr (Equiv.swap 3 4) (Equiv.refl ℂ), thomaeEquiv]

/-- The defining four linear generators. -/
theorem linearGenerator_def : linearGenerator =
    ![Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl ℂ),
      Equiv.arrowCongr (Equiv.swap 1 2) (Equiv.refl ℂ),
      Equiv.arrowCongr (Equiv.swap 3 4) (Equiv.refl ℂ), thomaeEquiv] := rfl

/-- The subgroup of actual parameter transformations,
Rao–Lakshminarayanan RL-4.12. -/
@[expose]
def linearGroup : Subgroup (Equiv.Perm (Fin 5 → ℂ)) :=
  Subgroup.closure (Set.range linearGenerator)

/-- The generating description of the Thomae linear group. -/
theorem linearGroup_def : linearGroup = Subgroup.closure (Set.range linearGenerator) := rfl

/-- Equivalence between Thomae parameters and permutation coordinates. -/
private def parameterCoordinateEquiv : (Fin 5 → ℂ) ≃ (Fin 5 → ℂ) where
  toFun := parameters
  invFun v :=
    let u := v 0 + v 1 + v 2
    let s := (2 * u - 1 - v 3 - v 4) / 3
    let t := u - 3 / 2 - 2 * s
    ![v 0 - 1 / 2 - s, v 1 - 1 / 2 - s, v 2 - 1 / 2 - s, v 3 - 1 - t, v 4 - 1 - t]
  left_inv x := by ext i; fin_cases i <;> norm_num [parameters, Fin.sum_univ_succ] <;> ring
  right_inv x := by ext i; fin_cases i <;> norm_num [parameters, Fin.sum_univ_succ] <;> ring

/-- Transport a coordinate permutation to Thomae parameters. -/
private def thomaeConjugatePerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5 → ℂ) :=
  parameterCoordinateEquiv.symm.trans
    ((Equiv.arrowCongr σ (Equiv.refl ℂ)).trans parameterCoordinateEquiv)

/-- Action of the transported permutation on a parameter vector. -/
private theorem thomaeConjugatePerm_apply (σ : Equiv.Perm (Fin 5)) (x : Fin 5 → ℂ) :
    thomaeConjugatePerm σ (parameters x) = parameters (x ∘ σ.symm) := by
  change parameterCoordinateEquiv ((Equiv.arrowCongr σ (Equiv.refl ℂ))
    (parameterCoordinateEquiv.symm (parameterCoordinateEquiv x))) = _
  rw [parameterCoordinateEquiv.symm_apply_apply]
  rfl

/-- Transport respects permutation multiplication. -/
private theorem thomaeConjugatePerm_mul (σ τ : Equiv.Perm (Fin 5)) :
    thomaeConjugatePerm (σ * τ) = thomaeConjugatePerm σ * thomaeConjugatePerm τ := by
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := parameterCoordinateEquiv.surjective v
  rw [show parameterCoordinateEquiv x = parameters x from rfl, Equiv.Perm.mul_apply,
    thomaeConjugatePerm_apply, thomaeConjugatePerm_apply, thomaeConjugatePerm_apply]
  rfl

/-- Permutation representation on the Thomae parameter space. -/
private def thomaeConjugate : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin 5 → ℂ) where
  toFun := thomaeConjugatePerm
  map_one' := by
    apply Equiv.ext
    intro v
    obtain ⟨x, rfl⟩ := parameterCoordinateEquiv.surjective v
    exact thomaeConjugatePerm_apply 1 x
  map_mul' := thomaeConjugatePerm_mul

/-- Faithfulness of the transported permutation representation. -/
private theorem injective_thomaeConjugate : Function.Injective thomaeConjugate := by
  intro σ τ h
  let x (i : Fin 5) := (i.val : ℂ)
  have he : thomaeConjugatePerm σ (parameters x) = thomaeConjugatePerm τ (parameters x) :=
    congrArg (fun e : Equiv.Perm (Fin 5 → ℂ) => e (parameters x)) h
  rw [thomaeConjugatePerm_apply, thomaeConjugatePerm_apply] at he
  have hx : x ∘ σ.symm = x ∘ τ.symm := parameterCoordinateEquiv.injective he
  suffices hh : σ.symm = τ.symm by
    simpa only [Equiv.symm_symm] using congrArg Equiv.symm hh
  apply Equiv.ext
  intro i
  have H : ((σ.symm i).val : ℂ) = (τ.symm i).val := congrFun hx i
  exact Fin.ext (by exact_mod_cast H)

/-- Five cycle generating the Thomae action with coordinate swaps. -/
private def thomaeCycle : Equiv.Perm (Fin 5) := ([0, 2, 4, 1, 3] : List (Fin 5)).formPerm


/-- Three transpositions and a five cycle in Thomae coordinates. -/
private def thomaeCoordinateGenerator : Fin 4 → Equiv.Perm (Fin 5) :=
  ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 3 4, thomaeCycle]

/-- Identify the transported coordinate generators. -/
private theorem thomaeCoordinateGenerator_conjugate (i : Fin 4) :
    thomaeConjugate (thomaeCoordinateGenerator i) = linearGenerator i := by
  apply Equiv.ext
  intro v
  obtain ⟨x, rfl⟩ := parameterCoordinateEquiv.surjective v
  change thomaeConjugatePerm (thomaeCoordinateGenerator i) (parameters x) =
    linearGenerator i (parameters x)
  rw [thomaeConjugatePerm_apply]
  fin_cases i
  · funext j
    fin_cases j <;> norm_num [thomaeCoordinateGenerator, linearGenerator, parameters,
      Equiv.arrowCongr, Equiv.swap_apply_def, Fin.sum_univ_succ] <;> ring
  · funext j
    fin_cases j <;> norm_num [thomaeCoordinateGenerator, linearGenerator, parameters,
      Equiv.arrowCongr, Equiv.swap_apply_def, Fin.sum_univ_succ] <;> ring
  · funext j
    fin_cases j <;> norm_num [thomaeCoordinateGenerator, linearGenerator, parameters,
      Equiv.arrowCongr, Equiv.swap_apply_def, Fin.sum_univ_succ] <;> ring
  · change parameters (x ∘ thomaeCycle.symm) = thomaeEquiv (parameters x)
    rw [thomaeEquiv_parameters]
    congr 1
    funext j
    fin_cases j <;> rfl

/-- Transported permutations belong to the Thomae linear group. -/
private theorem thomaeConjugate_mem_linearGroup (σ : Equiv.Perm (Fin 5)) :
    thomaeConjugate σ ∈ linearGroup := by
  let H := linearGroup.comap thomaeConjugate
  have hc : thomaeCycle.IsCycle := List.isCycle_formPerm (by decide) (by decide)
  have hs : thomaeCycle.support = Finset.univ := by decide
  have hswap : (Equiv.swap (0 : Fin 5) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
  have htop := Equiv.Perm.closure_prime_cycle_swap (by decide : (Fintype.card (Fin 5)).Prime)
    hc hs hswap
  have hgen : ∀ i : Fin 4, thomaeCoordinateGenerator i ∈ H := by
    intro i
    change thomaeConjugate (thomaeCoordinateGenerator i) ∈ linearGroup
    rw [thomaeCoordinateGenerator_conjugate]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have hLe : Subgroup.closure {thomaeCycle, Equiv.swap (0 : Fin 5) 1} ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hgen 3
    · exact hgen 0
  rw [htop] at hLe
  exact hLe (Subgroup.mem_top σ)

/-- Conjugating the parameter action by the affine coordinate map gives the full
five-coordinate permutation group, Rao–Lakshminarayanan RL-4.12. -/
theorem exists_linearGroup_mulEquiv_perm_five :
    ∃ e : linearGroup ≃* Equiv.Perm (Fin 5),
      ∀ g x, g.val (parameters x) = parameters (x ∘ (e g).symm) := by
  let ψ := thomaeConjugate.codRestrict linearGroup thomaeConjugate_mem_linearGroup
  have hi : Function.Injective ψ := fun _ _ he =>
    injective_thomaeConjugate (congrArg Subtype.val he)
  have hLe : linearGroup ≤ thomaeConjugate.range := by
    rw [linearGroup_def, Subgroup.closure_le]
    rintro g ⟨i, rfl⟩
    exact ⟨thomaeCoordinateGenerator i, thomaeCoordinateGenerator_conjugate i⟩
  have hs : Function.Surjective ψ := by
    intro g
    obtain ⟨σ, hσ⟩ := hLe g.property
    exact ⟨σ, Subtype.ext hσ⟩
  let e := (MulEquiv.ofBijective ψ ⟨hi, hs⟩).symm
  refine ⟨e, fun g x => ?_⟩
  have he : ψ (e g) = g := e.symm_apply_apply g
  have he' : g.val = thomaeConjugatePerm (e g) := congrArg Subtype.val he.symm
  rw [he', thomaeConjugatePerm_apply]

/-- The Thomae group has order 120, Rao–Lakshminarayanan RL-4.12. -/
theorem card_linearGroup : Nat.card linearGroup = 120 := by
  obtain ⟨e, -⟩ := exists_linearGroup_mulEquiv_perm_five
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end DLMF.Hypergeometric.ThomaeCoordinates
