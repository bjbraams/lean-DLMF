/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.FiniteTransformationGroups
import Mathlib.Data.Fintype.EquivFin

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
  Rao–Lakshminarayanan §3: it is isomorphic to `S₄`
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


/-- The twenty-four representative words in the two generating cube rotations. -/
private def rotationWords : Fin 24 → List (Fin 2) :=
  ![[], [0], [1], [0, 0], [1, 0], [0, 1],
  [1, 1], [0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1],
  [0, 1, 1], [1, 1, 1], [1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0],
  [1, 1, 1, 0], [0, 0, 0, 1], [0, 1, 1, 1], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 1, 1, 1, 0]]

/-- The transition table for adjoining a signed rotation generator. -/
private def nextRotationWord : Fin 4 → Fin 24 → Fin 24 :=
  ![![1, 3, 5, 7, 9, 11, 12, 0, 15, 17, 6, 19, 16, 20, 21, 13, 10, 22, 23, 2, 8, 18, 4, 14],
  ![2, 4, 6, 8, 10, 9, 13, 14, 16, 15, 18, 3, 17, 0, 12, 21, 11, 7, 1, 23, 22, 5, 19, 20],
  ![7, 0, 19, 1, 22, 2, 10, 3, 20, 4, 16, 5, 6, 15, 23, 8, 12, 9, 21, 11, 13, 14, 17, 18],
  ![13, 18, 0, 11, 1, 21, 2, 17, 3, 5, 4, 16, 14, 6, 7, 9, 8, 12, 10, 22, 23, 15, 20, 19]]

/-- The two face generators and their inverses. -/
private def signedGenerator (i : Fin 4) : Perm (Fin 6) :=
  ![cubeGenerator 0, cubeGenerator 1, (cubeGenerator 0)⁻¹, (cubeGenerator 1)⁻¹] i

/-- The face permutation represented by a rotation word. -/
private def faceWord (w : List (Fin 2)) : Perm (Fin 6) := (w.map cubeGenerator).prod

/-- The transition table realizes generator multiplication on face permutations. -/
private theorem nextRotationWord_apply : ∀ (i : Fin 4) (k : Fin 24) (j : Fin 6),
    faceWord (rotationWords (nextRotationWord i k)) j =
      (signedGenerator i * faceWord (rotationWords k)) j := by decide

/-- Each face word represents an element of the rotation group. -/
private theorem faceWord_mem (w : List (Fin 2)) : faceWord w ∈ cubeRotations := by
  induction w with
  | nil => exact cubeRotations.one_mem
  | cons i w ih =>
    exact cubeRotations.mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih

/-- Every cube rotation has a representative in the word table. -/
private theorem exists_rotationWord {p : Perm (Fin 6)} (hp : p ∈ cubeRotations) :
    ∃ k : Fin 24, faceWord (rotationWords k) = p := by
  refine Subgroup.closure_induction_left
    (p := fun g _ => ∃ k : Fin 24, faceWord (rotationWords k) = g) ?_ ?_ ?_ hp
  · exact ⟨0, rfl⟩
  · rintro p ⟨i, rfl⟩ y _ ⟨k, rfl⟩
    fin_cases i
    · exact ⟨nextRotationWord 0 k, Equiv.ext (nextRotationWord_apply 0 k)⟩
    · exact ⟨nextRotationWord 1 k, Equiv.ext (nextRotationWord_apply 1 k)⟩
  · rintro p ⟨i, rfl⟩ y _ ⟨k, rfl⟩
    fin_cases i
    · exact ⟨nextRotationWord 2 k, Equiv.ext (nextRotationWord_apply 2 k)⟩
    · exact ⟨nextRotationWord 3 k, Equiv.ext (nextRotationWord_apply 3 k)⟩

/-- The permutations induced by the two rotations on the four body diagonals. -/
private def diagonalGenerator (i : Fin 2) : Perm (Fin 4) :=
  ![([0, 2, 3, 1] : List (Fin 4)).formPerm, ([0, 3, 2, 1] : List (Fin 4)).formPerm] i

/-- The generator permutations agree with the geometric action on opposite vertices. -/
private theorem diagonalGenerator_action : ∀ (i : Fin 2) (j : Fin 4),
    cubeBodyDiagonal (diagonalGenerator i j) =
      (cubeBodyDiagonal j).image (fun v => v.image (cubeGenerator i)) := by decide

/-- The body-diagonal permutation represented by a rotation word. -/
private def diagonalWord (w : List (Fin 2)) : Perm (Fin 4) := (w.map diagonalGenerator).prod

/-- The action on face sets respects composition. -/
private theorem image_faces_mul (g h : Perm (Fin 6)) (s : Finset (Finset (Fin 6))) :
    (s.image (fun v => v.image h)).image (fun v => v.image g) =
      s.image (fun v => v.image (g * h)) := by
  rw [Finset.image_image]
  congr 1
  funext v
  change (v.image h).image g = v.image (g * h)
  rw [Finset.image_image]
  rfl

/-- The word permutation agrees with the geometric action on diagonals. -/
private theorem diagonalWord_action (w : List (Fin 2)) (i : Fin 4) :
    cubeBodyDiagonal (diagonalWord w i) =
      (cubeBodyDiagonal i).image (fun v => v.image (faceWord w)) := by
  induction w with
  | nil => simp [diagonalWord, faceWord, Equiv.Perm.coe_one]
  | cons j w ih =>
    change cubeBodyDiagonal (diagonalGenerator j (diagonalWord w i)) =
      (cubeBodyDiagonal i).image (fun v => v.image (cubeGenerator j * faceWord w))
    rw [diagonalGenerator_action, ih, image_faces_mul]


/-- Base-four encoding of the images of the four diagonal labels. -/
private def diagonalCode (p : Perm (Fin 4)) : ℕ :=
  (p 0).val + 4 * (p 1).val + 16 * (p 2).val + 64 * (p 3).val

/-- Codes for the twenty-four induced diagonal permutations. -/
private def diagonalCodes : Fin 24 → ℕ :=
  ![228, 114, 147, 27, 45, 201, 78, 141,
    198, 180, 216, 108, 39, 57, 120, 99,
    177, 210, 135, 54, 156, 30, 75, 225]

/-- The tabulated codes agree with the computed word actions. -/
private theorem diagonalCodes_eq : ∀ i : Fin 24,
    diagonalCode (diagonalWord (rotationWords i)) = diagonalCodes i := by decide

/-- Distinct listed words give distinct diagonal permutations. -/
private theorem injective_diagonalWord :
    Function.Injective (fun i : Fin 24 => diagonalWord (rotationWords i)) := by
  have h : Function.Injective diagonalCodes := by decide
  intro i j he
  change diagonalWord (rotationWords i) = diagonalWord (rotationWords j) at he
  apply h
  rw [← diagonalCodes_eq i, ← diagonalCodes_eq j, he]

/-- The opposite vertex pairs distinguish the four body diagonals. -/
private theorem injective_cubeBodyDiagonal : Function.Injective cubeBodyDiagonal := by decide

/-- The selected word index for a cube rotation. -/
private def cubeRotationIndex (g : cubeRotations) : Fin 24 :=
  (exists_rotationWord g.property).choose

/-- The selected word reproduces the original face action. -/
private theorem cubeRotationIndex_spec (g : cubeRotations) :
    faceWord (rotationWords (cubeRotationIndex g)) = g.val :=
  (exists_rotationWord g.property).choose_spec

/-- The induced permutation of body diagonals. -/
private def cubeDiagonalAction (g : cubeRotations) : Perm (Fin 4) :=
  diagonalWord (rotationWords (cubeRotationIndex g))

/-- The induced permutation carries each diagonal to its geometric image. -/
private theorem cubeDiagonalAction_spec (g : cubeRotations) (i : Fin 4) :
    cubeBodyDiagonal (cubeDiagonalAction g i) =
      (cubeBodyDiagonal i).image (fun v => v.image g.val) := by
  rw [cubeDiagonalAction, diagonalWord_action, cubeRotationIndex_spec]

/-- The homomorphism from cube rotations to permutations of body diagonals. -/
private def cubeDiagonalHom : cubeRotations →* Perm (Fin 4) where
  toFun := cubeDiagonalAction
  map_one' := by
    apply Equiv.ext
    intro i
    apply injective_cubeBodyDiagonal
    rw [cubeDiagonalAction_spec]
    simp [Equiv.Perm.coe_one]
  map_mul' g h := by
    apply Equiv.ext
    intro i
    apply injective_cubeBodyDiagonal
    rw [Equiv.Perm.mul_apply, cubeDiagonalAction_spec (g * h) i,
      cubeDiagonalAction_spec g, cubeDiagonalAction_spec h, image_faces_mul]
    rfl

/-- The action on body diagonals is faithful. -/
private theorem injective_cubeDiagonalHom : Function.Injective cubeDiagonalHom := by
  intro g h he
  have he' : cubeDiagonalAction g = cubeDiagonalAction h := he
  have hk : cubeRotationIndex g = cubeRotationIndex h := injective_diagonalWord he'
  apply Subtype.ext
  rw [← cubeRotationIndex_spec g, ← cubeRotationIndex_spec h, hk]

/-- Every permutation of the body diagonals comes from a rotation. -/
private theorem surjective_cubeDiagonalHom : Function.Surjective cubeDiagonalHom := by
  have hcard : Fintype.card (Fin 24) = Fintype.card (Perm (Fin 4)) := by
    rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hs := injective_diagonalWord.surjective_of_finite (Fintype.equivOfCardEq hcard)
  intro π
  obtain ⟨k, rfl⟩ := hs π
  let g : cubeRotations := ⟨faceWord (rotationWords k), faceWord_mem _⟩
  refine ⟨g, ?_⟩
  apply Equiv.ext
  intro i
  apply injective_cubeBodyDiagonal
  change cubeBodyDiagonal (cubeDiagonalAction g i) =
    cubeBodyDiagonal (diagonalWord (rotationWords k) i)
  rw [cubeDiagonalAction_spec, diagonalWord_action]

/-- The isomorphism with `S₄` is induced by the actual action on the four unoriented
body diagonals, rather than merely an abstract isomorphism.
Rao–Lakshminarayanan (3.6)–(3.7), p. 3-3. -/
theorem exists_cubeBodyDiagonal_mulEquiv :
    ∃ ρ : cubeRotations ≃* Perm (Fin 4), ∀ g i,
      cubeBodyDiagonal (ρ g i) =
        (cubeBodyDiagonal i).image (fun v => v.image g.val) := by
  exact ⟨MulEquiv.ofBijective cubeDiagonalHom
    ⟨injective_cubeDiagonalHom, surjective_cubeDiagonalHom⟩, cubeDiagonalAction_spec⟩

/-- The diagonal action identifies cube rotations with `S₄`,
Rao–Lakshminarayanan (3.6)–(3.7); it follows from
`exists_cubeBodyDiagonal_mulEquiv`. -/
theorem nonempty_cubeRotations_mulEquiv_perm_four :
    Nonempty (cubeRotations ≃* Perm (Fin 4)) :=
  ⟨exists_cubeBodyDiagonal_mulEquiv.choose⟩

/-- The cube rotation group has order 24, Rao–Lakshminarayanan (3.6)–(3.7): it is
isomorphic to `S₄`. -/
theorem card_cubeRotations : Nat.card cubeRotations = 24 := by
  obtain ⟨ρ⟩ := nonempty_cubeRotations_mulEquiv_perm_four
  rw [Nat.card_congr ρ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end DLMF.Hypergeometric.TransformationGroups
