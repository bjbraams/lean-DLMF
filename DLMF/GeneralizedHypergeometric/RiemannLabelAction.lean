/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Riemann
public import DLMF.GeneralizedHypergeometric.FiniteTransformationGroups
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The order-48 action on labelled Riemann exponent pairs

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 3,
(3.14)–(3.18), pp. 3-6–3-7. The existing full cube group
acts faithfully on six exponent labels, preserving their three unordered pairs.
The induced point permutation and within-pair swaps give the stated group of order 48.

## Main results

* `riemannLabelAction_def`: The defining conjugate permutation on exponent labels
* `riemannPointAction_def`: The defining induced action on singular-point labels
* `riemannLabelAction_mul`: Multiplication of cube symmetries is composition of their exponent-label
  actions
* `injective_riemannLabelAction`: The action on all six exponent labels is faithful
* `card_range_riemannLabelAction`: The actual exponent-label action contains exactly 48
  transformations
* `exists_riemannPointAction_perm`: Exponents at a single singular point remain paired, and the
  induced point map is a permutation
* `riemannOperator_labelAction`: Relabelling the three singular points and independently swapping
  their exponent pairs leaves the actual Papperitz differential operator unchanged
-/

public noncomputable section

open Equiv

namespace DLMF.Hypergeometric.TransformationGroups

/-- Identify the two exponents at each of three singular points with the opposite-face
pairs `(0,5)`, `(1,4)`, `(2,3)` of the canonical cube group.
Rao–Lakshminarayanan (3.14)–(3.18). -/
@[expose]
def riemannFaceLabelEquiv : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun p := ⟨if p.2 = 0 then p.1.val else 5 - p.1.val, by split_ifs <;> omega⟩
  invFun k := if h : k.val < 3 then (⟨k.val, h⟩, 0)
    else (⟨5 - k.val, by omega⟩, 1)
  left_inv := by decide
  right_inv := by decide

/-- The actual permutation of Riemann exponent labels induced by a cube symmetry.
Rao–Lakshminarayanan (3.14)–(3.18). -/
@[expose]
def riemannLabelAction (g : cubeSymmetries) : Perm (Fin 3 × Fin 2) :=
  Equiv.permCongr riemannFaceLabelEquiv.symm g.val

/-- The induced singular-point permutation, read from either exponent of the pair.
Rao–Lakshminarayanan (3.14)–(3.18). -/
@[expose]
def riemannPointAction (g : cubeSymmetries) (i : Fin 3) : Fin 3 :=
  (riemannLabelAction g (i, 0)).1

/-- The defining conjugate permutation on exponent labels. -/
theorem riemannLabelAction_def (g : cubeSymmetries) :
    riemannLabelAction g = Equiv.permCongr riemannFaceLabelEquiv.symm g.val := rfl

/-- The defining induced action on singular-point labels. -/
theorem riemannPointAction_def (g : cubeSymmetries) (i : Fin 3) :
    riemannPointAction g i = (riemannLabelAction g (i, 0)).1 := rfl

/-- The identity cube symmetry acts trivially on exponent labels. -/
@[simp] theorem riemannLabelAction_one : riemannLabelAction 1 = 1 := by
  apply Equiv.ext
  intro p
  simp [riemannLabelAction]

/-- Multiplication of cube symmetries is composition of their exponent-label actions. -/
theorem riemannLabelAction_mul (g h : cubeSymmetries) :
    riemannLabelAction (g * h) = riemannLabelAction g * riemannLabelAction h := by
  apply Equiv.ext
  intro p
  simp [riemannLabelAction]

/-- The action on all six exponent labels is faithful.
Rao–Lakshminarayanan (3.14)–(3.18). -/
theorem injective_riemannLabelAction : Function.Injective riemannLabelAction := by
  intro g h hgh
  apply Subtype.ext
  exact (Equiv.permCongr riemannFaceLabelEquiv.symm).injective hgh

/-- The actual exponent-label action contains exactly 48 transformations.
Rao–Lakshminarayanan (3.14)–(3.18). -/
theorem card_range_riemannLabelAction : Nat.card (Set.range riemannLabelAction) = 48 := by
  calc
    _ = Nat.card cubeSymmetries :=
      (Nat.card_congr (Equiv.ofInjective riemannLabelAction injective_riemannLabelAction)).symm
    _ = 48 := card_cubeSymmetries

/-- Exchanging the two exponent labels at every singular point. -/
private def riemannPairSwap : Perm (Fin 3 × Fin 2) :=
  Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.swap 0 1)

/-- Involution exchanging opposite faces of the Riemann labeling. -/
private def oppositeFaces : Perm (Fin 6) :=
  (Equiv.permCongr riemannFaceLabelEquiv) riemannPairSwap

/-- The label action commutes with the opposite face involution. -/
private theorem commute_oppositeFaces (g : cubeSymmetries) : Commute g.val oppositeFaces := by
  apply Subgroup.mem_centralizer_singleton_iff.mp
  apply (show cubeSymmetries ≤ Subgroup.centralizer {oppositeFaces} from ?_) g.property
  rw [cubeSymmetries_def, Subgroup.closure_le]
  rintro p (⟨j, rfl⟩ | hp)
  · apply Subgroup.mem_centralizer_singleton_iff.mpr
    change cubeGenerator j * oppositeFaces = oppositeFaces * cubeGenerator j
    fin_cases j <;> decide +kernel
  · rw [Set.mem_singleton_iff] at hp
    subst p
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change Equiv.swap 2 3 * oppositeFaces = oppositeFaces * Equiv.swap 2 3
    decide +kernel

/-- First component of the action on Riemann labels. -/
private theorem riemannLabelAction_fst (g : cubeSymmetries) (i : Fin 3) (j : Fin 2) :
    (riemannLabelAction g (i, j)).1 = riemannPointAction g i := by
  fin_cases j
  · rfl
  · have hc := congrArg
      (fun p : Perm (Fin 6) => riemannFaceLabelEquiv.symm (p (riemannFaceLabelEquiv (i, 0))))
      (commute_oppositeFaces g).eq
    simpa [Perm.mul_apply, oppositeFaces, riemannPairSwap, Prod.map,
      riemannLabelAction, riemannPointAction] using congrArg Prod.fst hc

/-- Formula for the inverse action on Riemann points. -/
private theorem riemannPointAction_inv_apply (g : cubeSymmetries) (i : Fin 3) :
    riemannPointAction g⁻¹ (riemannPointAction g i) = i := by
  let p := riemannLabelAction g (i, 0)
  have hp : riemannLabelAction g⁻¹ p = (i, 0) := by
    change (riemannLabelAction g⁻¹ * riemannLabelAction g) (i, 0) = _
    rw [← riemannLabelAction_mul, inv_mul_cancel, riemannLabelAction_one]
    rfl
  have he := (riemannLabelAction_fst g⁻¹ p.1 p.2).symm
  change riemannPointAction g⁻¹ (riemannPointAction g i) =
    (riemannLabelAction g⁻¹ (p.1, p.2)).1 at he
  rw [Prod.eta, hp] at he
  exact he

/-- Exponents at a single singular point remain paired, and the induced point map is a
permutation. Rao–Lakshminarayanan (3.14)–(3.18). -/
theorem exists_riemannPointAction_perm (g : cubeSymmetries) :
    ∃ σ : Perm (Fin 3), ∀ i j, (riemannLabelAction g (i, j)).1 = σ i := by
  refine ⟨{ toFun := riemannPointAction g
            invFun := riemannPointAction g⁻¹
            left_inv := riemannPointAction_inv_apply g
            right_inv := fun i => by simpa using riemannPointAction_inv_apply g⁻¹ i }, ?_⟩
  exact riemannLabelAction_fst g

/-- Relabelling the three singular points and independently swapping their exponent pairs
leaves the actual Papperitz differential operator unchanged.
Rao–Lakshminarayanan (3.14)–(3.18). -/
theorem riemannOperator_labelAction (g : cubeSymmetries) (s : Fin 3 → ℂ)
    (e : Fin 3 × Fin 2 → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    let s' := fun i => s (riemannPointAction g⁻¹ i)
    let e' := fun p => e (riemannLabelAction g⁻¹ p)
    riemannOperator (s' 0) (s' 1) (s' 2)
      (e' (0, 0)) (e' (0, 1)) (e' (1, 0)) (e' (1, 1)) (e' (2, 0)) (e' (2, 1)) f z =
      riemannOperator (s 0) (s 1) (s 2)
        (e (0, 0)) (e (0, 1)) (e (1, 0)) (e (1, 1)) (e (2, 0)) (e (2, 1)) f z := by
  obtain ⟨σ, hσ⟩ := exists_riemannPointAction_perm g⁻¹
  let ρ := riemannLabelAction g⁻¹
  have hpoint (i : Fin 3) : riemannPointAction g⁻¹ i = σ i := hσ i 0
  have hpair (i : Fin 3) :
      e (ρ (i, 0)) + e (ρ (i, 1)) = e (σ i, 0) + e (σ i, 1) ∧
        e (ρ (i, 0)) * e (ρ (i, 1)) = e (σ i, 0) * e (σ i, 1) := by
    let j₀ := (ρ (i, 0)).2
    let j₁ := (ρ (i, 1)).2
    have h₀ : ρ (i, 0) = (σ i, j₀) := Prod.ext (hσ i 0) rfl
    have h₁ : ρ (i, 1) = (σ i, j₁) := Prod.ext (hσ i 1) rfl
    have hj : j₀ ≠ j₁ := by
      intro h
      have hh := ρ.injective (h₀.trans ((congrArg (fun j => (σ i, j)) h).trans h₁.symm))
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hh)
    rw [h₀, h₁]
    generalize j₀ = u at hj ⊢
    generalize j₁ = v at hj ⊢
    fin_cases u <;> fin_cases v <;> try contradiction
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  change riemannOperator (s (riemannPointAction g⁻¹ 0)) (s (riemannPointAction g⁻¹ 1))
    (s (riemannPointAction g⁻¹ 2)) (e (ρ (0, 0))) (e (ρ (0, 1)))
    (e (ρ (1, 0))) (e (ρ (1, 1))) (e (ρ (2, 0))) (e (ρ (2, 1))) f z = _
  simp only [riemannOperator, sub_sub, mul_assoc, hpoint,
    (hpair 0).1, (hpair 1).1, (hpair 2).1, (hpair 0).2, (hpair 1).2, (hpair 2).2]
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; contradiction
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; contradiction
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; contradiction
  generalize σ 0 = i at h01 h02 ⊢
  generalize σ 1 = j at h01 h12 ⊢
  generalize σ 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  all_goals ac_rfl

end DLMF.Hypergeometric.TransformationGroups
