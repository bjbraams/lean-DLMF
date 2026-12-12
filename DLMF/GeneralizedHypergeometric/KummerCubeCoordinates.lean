/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.FiniteTransformationGroups
public import Mathlib.Tactic.Continuity
import DLMF.GeneralizedHypergeometric.CubeDiagonalAction

/-!
# Six-coordinate cube parametrization of Kummer solutions

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§3.2, (3.8)–(3.11). The cube rotations produce
only the six anharmonic argument transformations.

## Main results

* `kummerCubeParameters_def`: The six-coordinate parameter map, Rao–Lakshminarayanan (3.8)–(3.11)
* `kummerCubeParameters_mirror`: The opposite-face reflection interchanges the two upper parameters,
  Rao–Lakshminarayanan (3.8)–(3.11)
* `kummerCubeParameters_argument_mem`: The argument orbit is contained in the six anharmonic
  transforms, Rao–Lakshminarayanan (3.8)–(3.11)
-/

public noncomputable section
open Complex Finset
namespace DLMF.Hypergeometric.TransformationGroups

/-- The Gauss parameters and argument obtained from the six zero-sum coordinates,
Rao–Lakshminarayanan (3.8)–(3.11). -/
@[expose]
def kummerCubeParameters (x : Fin 6 → ℂ) : Fin 4 → ℂ :=
  ![1 / 2 + x 0 + x 1 + x 2, 1 / 2 + x 0 + x 1 + x 3,
    1 + x 0 - x 5, -(x 0 + x 5) / (x 2 + x 3)]

/-- The six-coordinate parameter map, Rao–Lakshminarayanan (3.8)–(3.11). -/
theorem kummerCubeParameters_def (x : Fin 6 → ℂ) : kummerCubeParameters x =
    ![1 / 2 + x 0 + x 1 + x 2, 1 / 2 + x 0 + x 1 + x 3,
      1 + x 0 - x 5, -(x 0 + x 5) / (x 2 + x 3)] := rfl

/-- The opposite-face reflection interchanges the two upper parameters,
Rao–Lakshminarayanan (3.8)–(3.11). -/
theorem kummerCubeParameters_mirror (x : Fin 6 → ℂ) :
    kummerCubeParameters (x ∘ Equiv.swap 2 3) =
      ![kummerCubeParameters x 1, kummerCubeParameters x 0,
        kummerCubeParameters x 2, kummerCubeParameters x 3] := by
  funext i
  fin_cases i <;> simp [kummerCubeParameters, Equiv.swap_apply_def, add_comm]

/-- Cube rotations commute with the involution exchanging opposite faces. -/
private theorem cubeRotation_commutes_opposites (p : cubeRotations) :
    Commute p.val cubeOppositeFace := by
  refine Subgroup.closure_induction (p := fun g _ => Commute g cubeOppositeFace)
    ?_ (Commute.one_left _) ?_ ?_ p.property
  · rintro g ⟨i, rfl⟩
    change cubeGenerator i * cubeOppositeFace = cubeOppositeFace * cubeGenerator i
    fin_cases i <;> decide
  · intro g h _ _ hg hh
    exact hg.mul_left hh
  · intro g _ hg
    exact hg.inv_left

/-- The axis label of each of the six cube faces. -/
private def cubeAxis : Fin 6 → Fin 3 := ![0, 1, 2, 2, 1, 0]

/-- Two faces have the same axis precisely when equal or opposite. -/
private theorem cubeAxis_eq_iff : ∀ i j : Fin 6,
    cubeAxis i = cubeAxis j ↔ i = j ∨ i = cubeOppositeFace j := by decide

/-- Opposite faces contribute to the same axis sum. -/
private theorem cubeAxis_pairSum (x : Fin 6 → ℂ) (i : Fin 6) :
    x i + x (cubeOppositeFace i) =
      ![x 0 + x 5, x 1 + x 4, x 2 + x 3] (cubeAxis i) := by
  fin_cases i <;>
    norm_num [cubeAxis, cubeOppositeFace_apply, add_comm]

/-- The negated quotient lies in the anharmonic orbit. -/
private theorem neg_div_mem_anharmonic (A B C : ℂ) (hABC : A + B + C = 0)
    (hC : C ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    let z := -A / C;
    -(![A, B, C] i) / (![A, B, C] j) ∈
      ({z, 1 - z, 1 / z, 1 / (1 - z), z / (z - 1), (z - 1) / z} : Finset ℂ) := by
  intro z
  have hp : 1 - z = -B / C := by
    dsimp only [z]
    field_simp [hC]
    linear_combination hABC
  have hm : z - 1 = B / C := by
    dsimp only [z]
    field_simp [hC]
    linear_combination -hABC
  have h₀₁ : -A / B = z / (z - 1) := by
    rw [hm, show z = -A / C from rfl, div_div_div_cancel_right₀ hC]
  have h₁₀ : -B / A = (z - 1) / z := by
    rw [hm, show z = -A / C from rfl, div_div_div_cancel_right₀ hC, div_neg_eq_neg_div, neg_div]
  have h₂₀ : -C / A = 1 / z := by
    rw [one_div, show z = -A / C from rfl, inv_div, div_neg_eq_neg_div, neg_div]
  have h₂₁ : -C / B = 1 / (1 - z) := by
    rw [hp, one_div, inv_div, div_neg_eq_neg_div, neg_div]
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | simp [h₀₁, h₁₀, h₂₀, h₂₁, ← hp, z]

/-- The argument orbit is contained in the six anharmonic transforms,
Rao–Lakshminarayanan (3.8)–(3.11). Only the initial denominator must be nonzero.
The transformed argument uses totalized division. -/
theorem kummerCubeParameters_argument_mem (x : Fin 6 → ℂ) (hx : ∑ i, x i = 0)
    (hden : x 2 + x 3 ≠ 0) (g : cubeRotations) :
    let z := kummerCubeParameters x 3
    kummerCubeParameters (x ∘ g.val.symm) 3 ∈
      ({z, 1 - z, 1 / z, 1 / (1 - z), z / (z - 1), (z - 1) / z} : Finset ℂ) := by
  let σ := g.val.symm
  let A := x 0 + x 5
  let B := x 1 + x 4
  let C := x 2 + x 3
  have hABC : A + B + C = 0 := by
    simp only [Fin.sum_univ_succ] at hx
    change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + 0))))) = 0 at hx
    dsimp only [A, B, C]
    linear_combination hx
  have hcomm (i : Fin 6) : σ (cubeOppositeFace i) = cubeOppositeFace (σ i) := by
    have H := (cubeRotation_commutes_opposites g).inv_left
    exact congrArg (fun p : Equiv.Perm (Fin 6) => p i) H.eq
  have hneq : cubeAxis (σ 0) ≠ cubeAxis (σ 2) := by
    intro he
    rcases (cubeAxis_eq_iff _ _).mp he with he | he
    · exact (by decide : (0 : Fin 6) ≠ 2) (σ.injective he)
    · rw [← hcomm] at he
      exact (by decide : (0 : Fin 6) ≠ cubeOppositeFace 2) (σ.injective he)
  have hnum : x (σ 0) + x (σ 5) = ![A, B, C] (cubeAxis (σ 0)) := by
    rw [show (5 : Fin 6) = cubeOppositeFace 0 from rfl, hcomm]
    exact cubeAxis_pairSum x (σ 0)
  have hden' : x (σ 2) + x (σ 3) = ![A, B, C] (cubeAxis (σ 2)) := by
    rw [show (3 : Fin 6) = cubeOppositeFace 2 from rfl, hcomm]
    exact cubeAxis_pairSum x (σ 2)
  change -(x (σ 0) + x (σ 5)) / (x (σ 2) + x (σ 3)) ∈
    ({-A / C, 1 - (-A / C), 1 / (-A / C), 1 / (1 - (-A / C)),
      (-A / C) / ((-A / C) - 1), ((-A / C) - 1) / (-A / C)} : Finset ℂ)
  rw [hnum, hden']
  exact neg_div_mem_anharmonic A B C hABC hden hneq

end DLMF.Hypergeometric.TransformationGroups
