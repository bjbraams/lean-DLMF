/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.FiniteTransformationGroups

/-!
# The actual body-diagonal action of the cube group

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 3,
(3.6)–(3.7), p. 3-3. Faces are numbered `0,…,5`, with
opposite pairs `(0,5)`, `(1,4)`, `(2,3)`. A vertex is its incident-face triple;
an unoriented body diagonal is the pair of its antipodal vertices.

## Main results

* `cubeOppositeFace_apply`: The explicit opposite-face permutation
* `cubeBodyDiagonal_def`: The defining antipodal-vertex representation of each body diagonal
* `exists_cubeBodyDiagonal_mulEquiv`: The isomorphism with `S₄` is induced by the actual action on
  the four unoriented body diagonals, rather than merely an abstract isomorphism
* `nonempty_cubeRotations_mulEquiv_perm_four`
* `card_cubeRotations`: The cube rotation group has order 24, Rao–Lakshminarayanan (3.6)–(3.7),
  RL-3.01: it is isomorphic to `S₄`
-/

public noncomputable section

open Equiv Finset

namespace DLMF.Hypergeometric.TransformationGroups

/-- Opposite faces in the book's six-face labelling.
Rao–Lakshminarayanan (3.6)–(3.7). -/
@[expose]
def cubeOppositeFace : Perm (Fin 6) :=
  { toFun := fun i => ⟨5 - i.val, by omega⟩
    invFun := fun i => ⟨5 - i.val, by omega⟩
    left_inv := by decide
    right_inv := by decide }

/-- The four actual unoriented body diagonals, represented by antipodal incident-face
triples. Rao–Lakshminarayanan (3.6)–(3.7). -/
@[expose]
def cubeBodyDiagonal (i : Fin 4) : Finset (Finset (Fin 6)) :=
  let v : Finset (Fin 6) :=
    {0, if i.val % 2 = 0 then 1 else 4, if i.val / 2 = 0 then 2 else 3}
  {v, v.image cubeOppositeFace}

/-- The explicit opposite-face permutation. -/
theorem cubeOppositeFace_apply (i : Fin 6) :
    cubeOppositeFace i = (⟨5 - i.val, by omega⟩ : Fin 6) := rfl

/-- The defining antipodal-vertex representation of each body diagonal. -/
theorem cubeBodyDiagonal_def (i : Fin 4) : cubeBodyDiagonal i =
    let v : Finset (Fin 6) :=
      {0, if i.val % 2 = 0 then 1 else 4, if i.val / 2 = 0 then 2 else 3}
    {v, v.image cubeOppositeFace} := rfl

/-- The isomorphism with `S₄` is induced by the actual action on the four unoriented
body diagonals, rather than merely an abstract isomorphism.
Rao–Lakshminarayanan (3.6)–(3.7), p. 3-3. -/
theorem exists_cubeBodyDiagonal_mulEquiv :
    ∃ ρ : cubeRotations ≃* Perm (Fin 4), ∀ g i,
      cubeBodyDiagonal (ρ g i) =
        (cubeBodyDiagonal i).image (fun v => v.image g.val) := by
  sorry

/-- The diagonal action identifies cube rotations with `S₄`,
Rao–Lakshminarayanan (3.6)–(3.7); it follows from
`exists_cubeBodyDiagonal_mulEquiv`. -/
theorem nonempty_cubeRotations_mulEquiv_perm_four :
    Nonempty (cubeRotations ≃* Perm (Fin 4)) :=
  ⟨exists_cubeBodyDiagonal_mulEquiv.choose⟩

/-- The cube rotation group has order 24, Rao–Lakshminarayanan (3.6)–(3.7), RL-3.01: it is
isomorphic to `S₄`. -/
theorem card_cubeRotations : Nat.card cubeRotations = 24 := by
  obtain ⟨ρ⟩ := nonempty_cubeRotations_mulEquiv_perm_four
  rw [Nat.card_congr ρ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end DLMF.Hypergeometric.TransformationGroups
