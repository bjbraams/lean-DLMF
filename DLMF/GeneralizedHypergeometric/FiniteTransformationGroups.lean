/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group

/-!
# Finite groups of hypergeometric parameter transformations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 3
and §4.2. Cube symmetries act on six faces; the terminating `₃F₂` group is
realized by the book's signed permutations on six Whipple coordinates.

## Main results

* `cubeGenerator_def`: The face generator formula, Rao–Lakshminarayanan (3.6)–(3.7)
* `cubeRotations_def`: The generating subgroup for cube rotations, Rao–Lakshminarayanan (3.6)–(3.7)
* `cubeSymmetries_def`: The generating subgroup for all cube symmetries, Rao–Lakshminarayanan
  (3.6)–(3.7)
* `card_cubeSymmetries`: Full cube symmetries have order 48, Rao–Lakshminarayanan (3.6)–(3.7),
  Rao–Lakshminarayanan §3
* `terminatingGenerator_def`: The explicit signed generators of Rao–Lakshminarayanan §4
* `terminatingGroup_def`: The generated subgroup in Rao–Lakshminarayanan §4
* `terminatingGenerator_sq`: Each terminating generator has square one, Rao–Lakshminarayanan
  (4.57)–(4.69)
* `card_terminatingGroup`: Order 72 of the signed transformation group, Rao–Lakshminarayanan
  (4.57)–(4.69)
* `exists_terminating_conjugacy_classes`: The nine specified representatives exhaust conjugacy
  classes with the printed sizes and orders
* `exists_terminating_irreducible_characters`: All nine character rows are realized by irreducible
  complex representations; the four four-dimensional ones are faithful
* `terminatingParameterPermutations_def`: The defining two-swap subgroup, Rao–Lakshminarayanan
  Rao–Lakshminarayanan §4
* `card_terminatingParameterPermutations`: The two independent parameter permutations form a
  subgroup of order four, Rao–Lakshminarayanan (4.18)–(4.35)
-/

public noncomputable section
open Equiv
namespace DLMF.Hypergeometric.TransformationGroups

/-- The two face permutations generating cube rotations, Rao–Lakshminarayanan
(3.6)–(3.7). Faces `1,…,6` are encoded by `0,…,5`. -/
@[expose]
def cubeGenerator (i : Fin 2) : Perm (Fin 6) :=
  if i = 0 then ([1, 3, 4, 2] : List (Fin 6)).formPerm
  else ([0, 1, 5, 4] : List (Fin 6)).formPerm

/-- The orientation-preserving cube group in Rao–Lakshminarayanan §3. -/
@[expose]
def cubeRotations : Subgroup (Perm (Fin 6)) :=
  Subgroup.closure (Set.range cubeGenerator)

/-- The full cube group, adding reflection in the third coordinate, Rao–Lakshminarayanan §3. -/
@[expose]
def cubeSymmetries : Subgroup (Perm (Fin 6)) :=
  Subgroup.closure (Set.range cubeGenerator ∪ {Equiv.swap 2 3})

/-- The face generator formula, Rao–Lakshminarayanan (3.6)–(3.7). -/
theorem cubeGenerator_def (i : Fin 2) : cubeGenerator i =
    if i = 0 then ([1, 3, 4, 2] : List (Fin 6)).formPerm
    else ([0, 1, 5, 4] : List (Fin 6)).formPerm := rfl

/-- The generating subgroup for cube rotations, Rao–Lakshminarayanan (3.6)–(3.7). -/
theorem cubeRotations_def : cubeRotations = Subgroup.closure (Set.range cubeGenerator) := rfl

/-- The generating subgroup for all cube symmetries, Rao–Lakshminarayanan (3.6)–(3.7). -/
theorem cubeSymmetries_def : cubeSymmetries =
    Subgroup.closure (Set.range cubeGenerator ∪ {Equiv.swap 2 3}) := rfl

/-- Close a finite set under one further generator or its inverse. -/
private def generatorStep {G : Type*} [Group G] [DecidableEq G] (S F : Finset G) : Finset G :=
  F ∪ S.biUnion (fun g => (F.image (g * ·)) ∪ (F.image (g⁻¹ * ·)))

/-- Products of at most `n` generators or their inverses. -/
private def generatedUpTo {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    ℕ → Finset G
  | 0 => {1}
  | n + 1 => generatorStep S (generatedUpTo S n)

/-- Bounded generator words belong to the generated subgroup. -/
private theorem generatedUpTo_mem_closure {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (n : ℕ) {x : G} (hx : x ∈ generatedUpTo S n) :
    x ∈ Subgroup.closure (S : Set G) := by
  induction n generalizing x with
  | zero =>
    rw [generatedUpTo, Finset.mem_singleton] at hx
    rw [hx]
    exact one_mem _
  | succ n ih =>
    rw [generatedUpTo, generatorStep, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih hx
    obtain ⟨g, hg, hx⟩ := Finset.mem_biUnion.mp hx
    have hg' := Subgroup.subset_closure (show g ∈ (S : Set G) by exact hg)
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact mul_mem hg' (ih hy)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact mul_mem (inv_mem hg') (ih hy)

/-- A fixed point of the generator step contains the resulting products. -/
private theorem mem_of_generatorStep_eq {G : Type*} [Group G] [DecidableEq G]
    {S F : Finset G} (h : generatorStep S F = F) (h₁ : 1 ∈ F)
    {x : G} (hx : x ∈ Subgroup.closure (S : Set G)) : x ∈ F := by
  refine Subgroup.closure_induction_left (p := fun y _ => y ∈ F) h₁ ?_ ?_ hx
  · intro g hg y _ hy
    rw [← h, generatorStep]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨g, hg, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)⟩)
  · intro g hg y _ hy
    rw [← h, generatorStep]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨g, hg, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)⟩)

/-- Stabilization absorbs every further generator step. -/
private theorem generatedUpTo_mem_of_stable {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {n : ℕ} (h : generatedUpTo S (n + 1) = generatedUpTo S n)
    {x : G} (hx : x ∈ Subgroup.closure (S : Set G)) : x ∈ generatedUpTo S n := by
  apply mem_of_generatorStep_eq h ?_ hx
  clear h
  induction n with
  | zero => simp [generatedUpTo]
  | succ k ih => exact Finset.mem_union_left _ ih

/-- After stabilization the bounded words exhaust the generated subgroup. -/
private theorem mem_closure_iff_mem_generatedUpTo {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {n : ℕ} (h : generatedUpTo S (n + 1) = generatedUpTo S n) {x : G} :
    x ∈ Subgroup.closure (S : Set G) ↔ x ∈ generatedUpTo S n :=
  ⟨generatedUpTo_mem_of_stable S h, generatedUpTo_mem_closure S n⟩

/-- The stabilized word enumeration gives the subgroup order. -/
private theorem card_closure_eq_generatedUpTo_card {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {n : ℕ} (h : generatedUpTo S (n + 1) = generatedUpTo S n) :
    Nat.card (Subgroup.closure (S : Set G)) = (generatedUpTo S n).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (fun _ => mem_closure_iff_mem_generatedUpTo S h)), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The six images of the faces, encoded as base-six digits. -/
private def faceCode (p : Perm (Fin 6)) : ℕ :=
  (p 0).val + 6 * (p 1).val + 36 * (p 2).val + 216 * (p 3).val +
    1296 * (p 4).val + 7776 * (p 5).val

/-- The base-six face code is below 6⁶. -/
private theorem faceCode_lt (p : Perm (Fin 6)) : faceCode p < 46656 := by
  have h₀ := (p 0).isLt
  have h₁ := (p 1).isLt
  have h₂ := (p 2).isLt
  have h₃ := (p 3).isLt
  have h₄ := (p 4).isLt
  have h₅ := (p 5).isLt
  unfold faceCode
  omega

/-- The face code determines the permutation. -/
private theorem injective_faceCode : Function.Injective faceCode := by
  intro p q h
  have h0 := (p 0).isLt
  have h1 := (p 1).isLt
  have h2 := (p 2).isLt
  have h3 := (p 3).isLt
  have h4 := (p 4).isLt
  have h5 := (p 5).isLt
  have h0' := (q 0).isLt
  have h1' := (q 1).isLt
  have h2' := (q 2).isLt
  have h3' := (q 3).isLt
  have h4' := (q 4).isLt
  have h5' := (q 5).isLt
  unfold faceCode at h
  apply Equiv.ext
  intro i
  apply Fin.ext
  fin_cases i
  · change (p 0).val = (q 0).val
    omega
  · change (p 1).val = (q 1).val
    omega
  · change (p 2).val = (q 2).val
    omega
  · change (p 3).val = (q 3).val
    omega
  · change (p 4).val = (q 4).val
    omega
  · change (p 5).val = (q 5).val
    omega

/-- Both generating rotations belong to the full cube group. -/
private theorem cubeGenerator_mem (i : Fin 2) : cubeGenerator i ∈ cubeSymmetries :=
  Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)

/-- The cube group contains the swap of faces 2 and 3. -/
private theorem cubeSwap23_mem : Equiv.swap (2 : Fin 6) 3 ∈ cubeSymmetries :=
  Subgroup.subset_closure (Or.inr rfl)

/-- The cube group contains the swap of faces 1 and 4. -/
private theorem cubeSwap14_mem : Equiv.swap (1 : Fin 6) 4 ∈ cubeSymmetries := by
  have h : Equiv.swap 1 4 = cubeGenerator 0 * Equiv.swap 2 3 * (cubeGenerator 0)⁻¹ := by
    decide +kernel
  rw [h]
  exact mul_mem (mul_mem (cubeGenerator_mem _) cubeSwap23_mem) (inv_mem (cubeGenerator_mem _))

/-- The cube group contains the swap of faces 0 and 5. -/
private theorem cubeSwap05_mem : Equiv.swap (0 : Fin 6) 5 ∈ cubeSymmetries := by
  have h : Equiv.swap 0 5 = cubeGenerator 1 * Equiv.swap 1 4 * (cubeGenerator 1)⁻¹ := by
    decide +kernel
  rw [h]
  exact mul_mem (mul_mem (cubeGenerator_mem _) cubeSwap14_mem) (inv_mem (cubeGenerator_mem _))

/-- Six rotations that induce the six permutations of the three opposite-face pairs. -/
private def cubeRotation (i : Fin 6) : Perm (Fin 6) :=
  ![1, cubeGenerator 0, cubeGenerator 1, cubeGenerator 0 * cubeGenerator 1,
    cubeGenerator 1 * cubeGenerator 0, cubeGenerator 0 * cubeGenerator 1 * cubeGenerator 0] i

/-- All listed rotations belong to the cube group. -/
private theorem cubeRotation_mem (i : Fin 6) : cubeRotation i ∈ cubeSymmetries := by
  fin_cases i
  · exact one_mem _
  · exact cubeGenerator_mem 0
  · exact cubeGenerator_mem 1
  · exact mul_mem (cubeGenerator_mem _) (cubeGenerator_mem _)
  · exact mul_mem (cubeGenerator_mem _) (cubeGenerator_mem _)
  · exact mul_mem (mul_mem (cubeGenerator_mem _) (cubeGenerator_mem _)) (cubeGenerator_mem _)

/-- A face permutation index and three independent binary exchanges. -/
private abbrev CubeWord := Fin 6 × Fin 2 × Fin 2 × Fin 2

/-- After choosing a rotation, the three opposite-face pairs can each be flipped. -/
private def cubeWordValue (w : CubeWord) : Perm (Fin 6) :=
  cubeRotation w.1 * Equiv.swap 0 5 ^ w.2.1.val *
    Equiv.swap 1 4 ^ w.2.2.1.val * Equiv.swap 2 3 ^ w.2.2.2.val

/-- The generating symmetries together with their inverses. -/
private def cubeGeneratorsWithInverses (i : Fin 5) : Perm (Fin 6) :=
  ![cubeGenerator 0, cubeGenerator 1, Equiv.swap 2 3,
    (cubeGenerator 0)⁻¹, (cubeGenerator 1)⁻¹] i

/-- For each generator and each of the six rotations, record the new rotation
and the three changes of flip bits. -/
private def cubeGeneratorAction (i : Fin 5) (k : Fin 6) : CubeWord :=
  ![![(1, 0, 0, 0), (0, 0, 1, 1), (3, 0, 0, 0), (2, 1, 0, 1), (5, 0, 0, 0), (4, 1, 1, 0)],
    ![(2, 0, 0, 0), (4, 0, 0, 0), (0, 1, 1, 0), (5, 0, 0, 0), (1, 1, 0, 1), (3, 0, 1, 1)],
    ![(0, 0, 0, 1), (1, 0, 1, 0), (2, 0, 0, 1), (3, 1, 0, 0), (4, 0, 1, 0), (5, 1, 0, 0)],
    ![(1, 0, 1, 1), (0, 0, 0, 0), (3, 1, 0, 1), (2, 0, 0, 0), (5, 1, 1, 0), (4, 0, 0, 0)],
    ![(2, 1, 1, 0), (4, 1, 0, 1), (0, 0, 0, 0), (5, 0, 1, 1), (1, 0, 0, 0), (3, 0, 0, 0)]]
      i k

/-- Left multiplication expressed in cube word coordinates. -/
private def cubeWordNext (i : Fin 5) (w : CubeWord) : CubeWord :=
  let (r, a, b, c) := cubeGeneratorAction i w.1
  (r, a + w.2.1, b + w.2.2.1, c + w.2.2.2)

/-- The word update realizes left multiplication by the selected generator. -/
private theorem cubeWordNext_eq :
    ∀ i w, cubeWordValue (cubeWordNext i w) = cubeGeneratorsWithInverses i * cubeWordValue w := by
  decide +kernel

/-- The finite set of symmetries represented by cube words. -/
private def cubeElements : Finset (Perm (Fin 6)) := Finset.univ.image cubeWordValue

/-- Left multiplication by each listed generator preserves the word image. -/
private theorem cubeWord_left_mul_mem (i : Fin 5) {g : Perm (Fin 6)}
    (hg : g ∈ cubeElements) : cubeGeneratorsWithInverses i * g ∈ cubeElements := by
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image.mpr ⟨cubeWordNext i w, Finset.mem_univ _, cubeWordNext_eq i w⟩

/-- The cube word image equals the full cube symmetry group. -/
private theorem mem_cubeElements {g : Perm (Fin 6)} :
    g ∈ cubeElements ↔ g ∈ cubeSymmetries := by
  constructor
  · intro hg
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg
    exact mul_mem (mul_mem (mul_mem (cubeRotation_mem _) (pow_mem cubeSwap05_mem _))
      (pow_mem cubeSwap14_mem _)) (pow_mem cubeSwap23_mem _)
  · intro hg
    refine Subgroup.closure_induction_left (p := fun h _ => h ∈ cubeElements) ?_ ?_ ?_ hg
    · exact Finset.mem_image.mpr ⟨(0, 0, 0, 0), Finset.mem_univ _, by
        simp [cubeWordValue, cubeRotation]⟩
    · rintro p (⟨j, rfl⟩ | he) y _ hy
      · fin_cases j
        · exact cubeWord_left_mul_mem 0 hy
        · exact cubeWord_left_mul_mem 1 hy
      · rw [Set.mem_singleton_iff] at he
        subst p
        exact cubeWord_left_mul_mem 2 hy
    · rintro p (⟨j, rfl⟩ | he) y _ hy
      · fin_cases j
        · exact cubeWord_left_mul_mem 3 hy
        · exact cubeWord_left_mul_mem 4 hy
      · rw [Set.mem_singleton_iff] at he
        subst p
        simpa [cubeGeneratorsWithInverses] using cubeWord_left_mul_mem 2 hy

/-- Full cube symmetries have order 48, Rao–Lakshminarayanan (3.6)–(3.7). -/
theorem card_cubeSymmetries : Nat.card cubeSymmetries = 48 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_cubeElements.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    ← Finset.card_image_of_injective _ injective_faceCode]
  simp only [cubeElements, Finset.image_image, Function.comp_def]
  decide +kernel

/-- The three signed generators on Whipple's six coordinates,
Rao–Lakshminarayanan (4.57)–(4.69). The second component
is the additive sign exponent modulo two, regarded multiplicatively. -/
@[expose]
def terminatingGenerator (i : Fin 3) : Perm (Fin 6) × Multiplicative (ZMod 2) :=
  if i = 0 then
    (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4, Multiplicative.ofAdd 1)
  else if i = 1 then (Equiv.swap 1 2, 1) else (Equiv.swap 4 5, 1)

/-- The signed-permutation group of terminating `₃F₂` transformations,
Rao–Lakshminarayanan (4.57)–(4.69). -/
@[expose]
def terminatingGroup : Subgroup (Perm (Fin 6) × Multiplicative (ZMod 2)) :=
  Subgroup.closure (Set.range terminatingGenerator)

/-- The explicit signed generators of Rao–Lakshminarayanan §4. -/
theorem terminatingGenerator_def (i : Fin 3) : terminatingGenerator i =
    if i = 0 then
      (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4, Multiplicative.ofAdd 1)
    else if i = 1 then (Equiv.swap 1 2, 1) else (Equiv.swap 4 5, 1) := rfl

/-- The generated subgroup in Rao–Lakshminarayanan §4. -/
theorem terminatingGroup_def : terminatingGroup =
    Subgroup.closure (Set.range terminatingGenerator) := rfl

/-- Each terminating generator has square one, Rao–Lakshminarayanan
(4.57)–(4.69). -/
theorem terminatingGenerator_sq (i : Fin 3) : terminatingGenerator i ^ 2 = 1 := by
  fin_cases i <;> decide +kernel

/-- Append the sign digit to the permutation code. -/
private def signedPermutationCode (p : Perm (Fin 6) × Multiplicative (ZMod 2)) : ℕ :=
  faceCode p.1 + 46656 * p.2.toAdd.val

/-- The signed permutation code determines both the permutation and sign. -/
private theorem injective_signedPermutationCode : Function.Injective signedPermutationCode := by
  intro p q h
  have hp := faceCode_lt p.1
  have hq := faceCode_lt q.1
  unfold signedPermutationCode at h
  apply Prod.ext
  · exact injective_faceCode (by omega)
  · apply Multiplicative.toAdd.injective
    apply ZMod.val_injective 2
    omega

/-- A three-cycle in each three-coordinate block. -/
private def terminatingBlockCycle (i : Fin 2) :
    Perm (Fin 6) × Multiplicative (ZMod 2) :=
  if i = 0 then (([0, 1, 2] : List (Fin 6)).formPerm, 1)
  else (([3, 4, 5] : List (Fin 6)).formPerm, 1)

/-- Each terminating transformation generator belongs to the generated group. -/
private theorem terminatingGenerator_mem (i : Fin 3) : terminatingGenerator i ∈ terminatingGroup :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- The block cycles belong to the terminating transformation group. -/
private theorem terminatingBlockCycle_mem (i : Fin 2) :
    terminatingBlockCycle i ∈ terminatingGroup := by
  have h₀ : terminatingBlockCycle 0 =
      terminatingGenerator 1 * terminatingGenerator 0 *
        terminatingGenerator 2 * terminatingGenerator 0 := by decide +kernel
  have h₁ : terminatingBlockCycle 1 =
      terminatingGenerator 0 * terminatingBlockCycle 0 * terminatingGenerator 0 := by decide +kernel
  have hm₀ : terminatingBlockCycle 0 ∈ terminatingGroup := by
    rw [h₀]
    exact mul_mem (mul_mem (mul_mem (terminatingGenerator_mem _) (terminatingGenerator_mem _))
      (terminatingGenerator_mem _)) (terminatingGenerator_mem _)
  fin_cases i
  · exact hm₀
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h₁]
    exact mul_mem (mul_mem (terminatingGenerator_mem _) hm₀) (terminatingGenerator_mem _)

/-- The positive-sign permutation interchanging positions 3 and 4. -/
private def terminatingSecondTransposition : Perm (Fin 6) × Multiplicative (ZMod 2) :=
  (Equiv.swap 3 4, 1)

/-- The terminating group contains the second block transposition. -/
private theorem terminatingSecondTransposition_mem :
    terminatingSecondTransposition ∈ terminatingGroup := by
  have h : terminatingSecondTransposition =
      terminatingGenerator 0 * terminatingGenerator 1 * terminatingGenerator 0 := by decide +kernel
  rw [h]
  exact mul_mem (mul_mem (terminatingGenerator_mem _) (terminatingGenerator_mem _))
    (terminatingGenerator_mem _)

/-- The five finite indices encoding a terminating transformation. -/
private abbrev TerminatingWord := Fin 3 × Fin 2 × Fin 3 × Fin 2 × Fin 2

/-- Each permutation of a three-coordinate block is a power of its three-cycle
followed by an optional transposition. The final generator optionally swaps the blocks. -/
private def terminatingWordValue (w : TerminatingWord) :
    Perm (Fin 6) × Multiplicative (ZMod 2) :=
  terminatingBlockCycle 0 ^ w.1.val * terminatingGenerator 1 ^ w.2.1.val *
    terminatingBlockCycle 1 ^ w.2.2.1.val * terminatingSecondTransposition ^ w.2.2.2.1.val *
    terminatingGenerator 0 ^ w.2.2.2.2.val

/-- The action of a generator on the five exponents in the block normal form. -/
private def terminatingWordNext (i : Fin 3) (w : TerminatingWord) : TerminatingWord :=
  let (a, b, c, d, e) := w
  if i = 0 then (c, d, a, b, e + 1)
  else if i = 1 then (-a, b + 1, c, d, e)
  else (a, b, -1 - c, d + 1, e)

/-- Updating a terminating word realizes generator multiplication. -/
private theorem terminatingWordNext_eq :
    ∀ i w, terminatingWordValue (terminatingWordNext i w) =
      terminatingGenerator i * terminatingWordValue w := by decide +kernel

/-- The image of all terminating transformation words. -/
private def terminatingElements : Finset (Perm (Fin 6) × Multiplicative (ZMod 2)) :=
  Finset.univ.image terminatingWordValue

/-- Generator multiplication preserves the terminating word image. -/
private theorem terminatingWord_left_mul_mem (i : Fin 3)
    {x : Perm (Fin 6) × Multiplicative (ZMod 2)} (hx : x ∈ terminatingElements) :
    terminatingGenerator i * x ∈ terminatingElements := by
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨terminatingWordNext i w, Finset.mem_univ _,
    terminatingWordNext_eq i w⟩

/-- The terminating words exhaust the generated group. -/
private theorem mem_terminatingElements {x : Perm (Fin 6) × Multiplicative (ZMod 2)} :
    x ∈ terminatingElements ↔ x ∈ terminatingGroup := by
  constructor
  · intro hg
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hg
    exact mul_mem (mul_mem (mul_mem (mul_mem
      (pow_mem (terminatingBlockCycle_mem _) _) (pow_mem (terminatingGenerator_mem _) _))
      (pow_mem (terminatingBlockCycle_mem _) _)) (pow_mem terminatingSecondTransposition_mem _))
      (pow_mem (terminatingGenerator_mem _) _)
  · intro hx
    refine Subgroup.closure_induction_left (p := fun g _ => g ∈ terminatingElements) ?_ ?_ ?_ hx
    · exact Finset.mem_image.mpr ⟨(0, 0, 0, 0, 0), Finset.mem_univ _, by
        simp [terminatingWordValue]⟩
    · rintro _ ⟨i, rfl⟩ y _ hy
      exact terminatingWord_left_mul_mem i hy
    · rintro _ ⟨i, rfl⟩ y _ hy
      have h := terminatingGenerator_sq i
      rw [pow_two] at h
      rw [inv_eq_of_mul_eq_one_right h]
      exact terminatingWord_left_mul_mem i hy

/-- Order 72 of the signed transformation group, Rao–Lakshminarayanan
(4.57)–(4.69). -/
theorem card_terminatingGroup : Nat.card terminatingGroup = 72 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_terminatingElements.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe,
    ← Finset.card_image_of_injective _ injective_signedPermutationCode]
  simp only [terminatingElements, Finset.image_image, Function.comp_def]
  decide +kernel

/-- The nine printed conjugacy representatives, Rao–Lakshminarayanan p. 4-12. The signs are encoded
by the second coordinate. -/
@[expose]
def terminatingClassRepresentative : Fin 9 → Perm (Fin 6) × Multiplicative (ZMod 2) :=
  ![(1, 1), (([3, 4, 5] : List (Fin 6)).formPerm, 1),
    (([0, 1, 2] : List (Fin 6)).formPerm * ([3, 4, 5] : List (Fin 6)).formPerm, 1),
    (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4, Multiplicative.ofAdd 1),
    (Equiv.swap 1 2, 1), (Equiv.swap 1 2 * Equiv.swap 4 5, 1),
    (([0, 5, 1, 3, 2, 4] : List (Fin 6)).formPerm, Multiplicative.ofAdd 1),
    (([0, 2, 1] : List (Fin 6)).formPerm * Equiv.swap 3 4, 1),
    (Equiv.swap 0 5 * ([1, 4, 2, 3] : List (Fin 6)).formPerm, Multiplicative.ofAdd 1)]

/-- The nine class sizes, Rao–Lakshminarayanan p. 4-12. -/
@[expose]
def terminatingClassSize : Fin 9 → ℕ := ![1, 4, 4, 6, 6, 9, 12, 12, 18]

/-- The element orders in the same class order, Rao–Lakshminarayanan p. 4-12. -/
@[expose]
def terminatingClassOrder : Fin 9 → ℕ := ![1, 3, 3, 2, 2, 2, 6, 6, 4]

/-- The irreducible dimensions, Rao–Lakshminarayanan p. 4-12. -/
@[expose]
def terminatingIrreducibleDimension : Fin 9 → ℕ := ![1, 1, 1, 1, 2, 4, 4, 4, 4]

/-- The full irreducible character table in the printed class order,
Rao–Lakshminarayanan p. 4-12. -/
@[expose]
def terminatingCharacterTable : Fin 9 → Fin 9 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, 1, 1, -1, 1, -1],
    ![1, 1, 1, 1, -1, 1, 1, -1, -1], ![1, 1, 1, -1, -1, 1, -1, -1, 1],
    ![2, 2, 2, 0, 0, -2, 0, 0, 0], ![4, 1, -2, 0, 2, 0, 0, -1, 0],
    ![4, 1, -2, 0, -2, 0, 0, 1, 0], ![4, -2, 1, 2, 0, 0, -1, 0, 0],
    ![4, -2, 1, -2, 0, 0, 1, 0, 0]]

/-- All conjugates of the indicated representative inside the terminating group. -/
private def terminatingConjugates (i : Fin 9) :
    Finset (Perm (Fin 6) × Multiplicative (ZMod 2)) :=
  terminatingElements.image fun g => g * terminatingClassRepresentative i * g⁻¹

/-- The chosen class representatives belong to the terminating group. -/
private theorem terminatingRepresentative_mem (i : Fin 9) :
    terminatingClassRepresentative i ∈ terminatingGroup :=
  by
    have h : ∀ j,
        signedPermutationCode (terminatingClassRepresentative j) ∈
          Finset.univ.image (fun w : TerminatingWord =>
            signedPermutationCode (terminatingWordValue w)) := by decide +kernel
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (h i)
    exact mem_terminatingElements.mp
      (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, injective_signedPermutationCode hw⟩)

/-- The indexed representative as an element of the terminating group. -/
private def terminatingRepresentative (i : Fin 9) : terminatingGroup :=
  ⟨terminatingClassRepresentative i, terminatingRepresentative_mem i⟩

/-- Every enumerated conjugate lies in the terminating group. -/
private theorem mem_group_of_mem_terminatingConjugates {i : Fin 9}
    {x : Perm (Fin 6) × Multiplicative (ZMod 2)} (hx : x ∈ terminatingConjugates i) :
    x ∈ terminatingGroup := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
  have hg' := mem_terminatingElements.mp hg
  exact mul_mem (mul_mem hg' (terminatingRepresentative_mem i)) (inv_mem hg')

/-- The enumerated conjugates are exactly the subgroup conjugates of the representative. -/
private theorem mem_terminatingConjugates_iff {i : Fin 9} {x : terminatingGroup} :
    x.val ∈ terminatingConjugates i ↔ IsConj (terminatingRepresentative i) x := by
  rw [isConj_iff]
  constructor
  · intro hx
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hx
    exact ⟨⟨g, mem_terminatingElements.mp hg⟩, Subtype.ext he⟩
  · rintro ⟨g, he⟩
    exact Finset.mem_image.mpr ⟨g.val, mem_terminatingElements.mpr g.property,
      congrArg Subtype.val he⟩

/-- For the nine classes, the counts of fixed points of the first three powers
distinguish their underlying permutations even in the ambient group. -/
private def classFingerprint (g : Perm (Fin 6) × Multiplicative (ZMod 2)) : ℕ × ℕ × ℕ :=
  let fixed (p : Perm (Fin 6)) := (Finset.univ.filter fun i => p i = i).card
  (fixed g.1, fixed (g.1 ^ 2), fixed (g.1 ^ 3))

/-- Conjugating a permutation preserves its number of fixed points. -/
private theorem fixedPoints_card_conj (p g : Perm (Fin 6)) :
    (Finset.univ.filter fun i => (g * p * g⁻¹) i = i).card =
      (Finset.univ.filter fun i => p i = i).card := by
  let F : Perm (Fin 6) → Finset (Fin 6) := fun q => Finset.univ.filter fun i => q i = i
  have he : (F p).map g.toEmbedding = F (g * p * g⁻¹) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_map]
    change (∃ y, y ∈ Finset.univ.filter (fun i => p i = i) ∧ g y = x) ↔
      x ∈ Finset.univ.filter (fun i => (g * p * g⁻¹) i = i)
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change g (p (g.symm (g y))) = g y
      rw [g.symm_apply_apply, (Finset.mem_filter.mp hy).2]
    · intro hx
      refine ⟨g.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, g.apply_symm_apply x⟩
      have h : g (p (g.symm x)) = x := (Finset.mem_filter.mp hx).2
      exact g.injective (h.trans (g.apply_symm_apply x).symm)
  change (F (g * p * g⁻¹)).card = (F p).card
  rw [← he, Finset.card_map]

/-- Conjugacy preserves the class fingerprint. -/
private theorem classFingerprint_eq_of_isConj {a b : Perm (Fin 6) × Multiplicative (ZMod 2)}
    (h : IsConj a b) : classFingerprint a = classFingerprint b := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have hp (n : ℕ) : (g.1 * a.1 * g.1⁻¹) ^ n = g.1 * a.1 ^ n * g.1⁻¹ := by
    simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj g.1) a.1 n).symm
  simp only [classFingerprint, Prod.fst_mul, Prod.fst_inv, hp, fixedPoints_card_conj]

/-- The nine representatives have distinct fingerprints. -/
private theorem injective_fingerprint :
    Function.Injective (fun i => classFingerprint (terminatingClassRepresentative i)) := by
  have h : ∀ i j, classFingerprint (terminatingClassRepresentative i) =
      classFingerprint (terminatingClassRepresentative j) → i = j := by decide +kernel
  exact fun _ _ => h _ _

/-- An enumerated conjugate shares its representative’s fingerprint. -/
private theorem fingerprint_of_mem_terminatingConjugates {i : Fin 9}
    {x : Perm (Fin 6) × Multiplicative (ZMod 2)} (hx : x ∈ terminatingConjugates i) :
    classFingerprint x = classFingerprint (terminatingClassRepresentative i) := by
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
  exact (classFingerprint_eq_of_isConj (isConj_iff.mpr ⟨g, rfl⟩)).symm

/-- Distinct lists of conjugates are disjoint. -/
private theorem terminatingConjugates_pairwiseDisjoint (T : Finset (Fin 9)) :
    (T : Set (Fin 9)).PairwiseDisjoint terminatingConjugates := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun x hxi hxj => hij ?_
  exact injective_fingerprint
    ((fingerprint_of_mem_terminatingConjugates hxi).symm.trans
      (fingerprint_of_mem_terminatingConjugates hxj))

/-- Each enumerated class has the prescribed size. -/
private theorem terminatingConjugates_card :
    ∀ i, (terminatingConjugates i).card = terminatingClassSize i := by
  intro i
  rw [← Finset.card_image_of_injective _ injective_signedPermutationCode]
  simp only [terminatingConjugates, terminatingElements, Finset.image_image, Function.comp_def]
  fin_cases i <;> decide +kernel

/-- The union of the nine classes contains exactly the terminating elements. -/
private theorem terminatingConjugates_cover :
    Finset.univ.biUnion terminatingConjugates = terminatingElements := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.mp hx
    exact mem_terminatingElements.mpr (mem_group_of_mem_terminatingConjugates hx)
  · have hcard : Nat.card terminatingGroup = terminatingElements.card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_terminatingElements.symm)),
        Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← hcard, card_terminatingGroup,
      Finset.card_biUnion (terminatingConjugates_pairwiseDisjoint _)]
    simp only [terminatingConjugates_card]
    decide +kernel

/-- A common conjugate determines a unique class index. -/
private theorem terminatingConjugates_separate (i j : Fin 9)
    (h : terminatingClassRepresentative j ∈ terminatingConjugates i) : i = j :=
  injective_fingerprint (fingerprint_of_mem_terminatingConjugates h).symm

/-- Each representative has the prescribed group order. -/
private theorem terminatingRepresentative_orderOf (i : Fin 9) :
    orderOf (terminatingRepresentative i) = terminatingClassOrder i := by
  have h : ∀ j, 0 < terminatingClassOrder j ∧
      terminatingClassRepresentative j ^ terminatingClassOrder j = 1 ∧
      ∀ m : Fin (terminatingClassOrder j),
        0 < m.val → terminatingClassRepresentative j ^ m.val ≠ 1 := by decide +kernel
  obtain ⟨hn, hn₁, hn₂⟩ := h i
  refine (orderOf_eq_iff hn).mpr ⟨Subtype.ext hn₁, ?_⟩
  intro m hm hm₀ he
  exact hn₂ ⟨m, hm⟩ hm₀ (congrArg Subtype.val he)

/-- The subgroup conjugacy classes have the prescribed cardinalities. -/
private theorem terminatingRepresentative_conjugacyClass_card (i : Fin 9) :
    Nat.card (ConjClasses.carrier (ConjClasses.mk (terminatingRepresentative i))) =
      terminatingClassSize i := by
  have hmem {x : terminatingGroup} :
      x ∈ ConjClasses.carrier (ConjClasses.mk (terminatingRepresentative i)) ↔
        x.val ∈ terminatingConjugates i := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
      mem_terminatingConjugates_iff]
  let e : ConjClasses.carrier (ConjClasses.mk (terminatingRepresentative i)) ≃
      terminatingConjugates i := {
    toFun := fun x => ⟨x.val.val, hmem.mp x.property⟩
    invFun := fun x => ⟨⟨x.val, mem_group_of_mem_terminatingConjugates x.property⟩,
      hmem.mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    terminatingConjugates_card]

/-- The nine specified representatives exhaust conjugacy classes with the printed
sizes and orders, Rao–Lakshminarayanan p. 4-12. -/
theorem exists_terminating_conjugacy_classes :
    ∃ r : Fin 9 → terminatingGroup,
      (∀ i, (r i).val = terminatingClassRepresentative i) ∧
      Function.Bijective (fun i => ConjClasses.mk (r i)) ∧
      (∀ i, Nat.card (ConjClasses.carrier (ConjClasses.mk (r i))) = terminatingClassSize i) ∧
      ∀ i, orderOf (r i) = terminatingClassOrder i := by
  refine ⟨terminatingRepresentative, fun _ => rfl, ⟨?_, ?_⟩,
    terminatingRepresentative_conjugacyClass_card, terminatingRepresentative_orderOf⟩
  · intro i j h
    exact terminatingConjugates_separate i j (mem_terminatingConjugates_iff.mpr
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · intro C
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
    have hx : x.val ∈ Finset.univ.biUnion terminatingConjugates := by
      rw [terminatingConjugates_cover]
      exact mem_terminatingElements.mpr x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr (mem_terminatingConjugates_iff.mp hi)⟩

/-- All nine character rows are realized by irreducible complex representations;
the four four-dimensional ones are faithful, Rao–Lakshminarayanan p. 4-12. -/
theorem exists_terminating_irreducible_characters :
    ∃ r : Fin 9 → terminatingGroup,
      (∀ j, (r j).val = terminatingClassRepresentative j) ∧
      ∃ ρ : (i : Fin 9) → Representation ℂ terminatingGroup
          (Fin (terminatingIrreducibleDimension i) → ℂ),
        (∀ i, Representation.IsIrreducible (ρ i)) ∧
        (∀ i j, (ρ i).character (r j) = (terminatingCharacterTable i j : ℂ)) ∧
        ∀ i, 5 ≤ i.val → Function.Injective (ρ i) := by
  sorry

/-- The subgroup generated by the two independent upper/lower parameter swaps,
Rao–Lakshminarayanan (4.18)–(4.35). -/
@[expose]
def terminatingParameterPermutations : Subgroup terminatingGroup :=
  Subgroup.closure {g | g.val = terminatingGenerator 1 ∨ g.val = terminatingGenerator 2}

/-- The defining two-swap subgroup, Rao–Lakshminarayanan. -/
theorem terminatingParameterPermutations_def : terminatingParameterPermutations =
    Subgroup.closure {g | g.val = terminatingGenerator 1 ∨ g.val = terminatingGenerator 2} := rfl

/-- A signed generator bundled with its subgroup membership. -/
private def terminatingGeneratorInGroup (i : Fin 3) : terminatingGroup :=
  ⟨terminatingGenerator i, Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- The two generators permuting the terminating parameters. -/
private def parameterPermutationGenerators : Finset terminatingGroup :=
  {terminatingGeneratorInGroup 1, terminatingGeneratorInGroup 2}

/-- Forgetting subgroup membership gives the two signed permutation generators. -/
private theorem coe_parameterPermutationGenerators :
    (parameterPermutationGenerators : Set terminatingGroup) =
      {g | g.val = terminatingGenerator 1 ∨ g.val = terminatingGenerator 2} := by
  ext g
  simp only [parameterPermutationGenerators, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← Subtype.coe_inj]
  rfl

/-- The two independent parameter permutations form a subgroup of order four,
Rao–Lakshminarayanan (4.18)–(4.35). -/
theorem card_terminatingParameterPermutations :
    Nat.card terminatingParameterPermutations = 4 := by
  rw [terminatingParameterPermutations, ← coe_parameterPermutationGenerators,
    card_closure_eq_generatedUpTo_card parameterPermutationGenerators (n := 2)
      (by decide +kernel)]
  decide +kernel

/-- The eighteen transformation forms are the cosets modulo the two parameter swaps,
Rao–Lakshminarayanan (4.18)–(4.35). The quotient is a coset type;
normality of the parameter-swap subgroup is not required. -/
theorem card_terminating_parameter_forms :
    Nat.card (terminatingGroup ⧸ terminatingParameterPermutations) = 18 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup terminatingParameterPermutations
  rw [card_terminatingGroup, card_terminatingParameterPermutations] at h
  omega

/-- The five nontrivial proper normal subgroups as unions of the numbered classes,
Rao–Lakshminarayanan (4.72)–(4.89). Class labels use zero-based indexing. -/
@[expose]
def terminatingNormalClasses : Fin 5 → Finset (Fin 9) :=
  ![{0, 1, 2}, {0, 1, 2, 5}, {0, 1, 2, 5, 8}, {0, 1, 2, 5, 3, 6}, {0, 1, 2, 5, 4, 7}]

/-- The explicit normal-subgroup class unions, Rao–Lakshminarayanan. -/
theorem terminatingNormalClasses_def : terminatingNormalClasses =
    ![{0, 1, 2}, {0, 1, 2, 5}, {0, 1, 2, 5, 8}, {0, 1, 2, 5, 3, 6}, {0, 1, 2, 5, 4, 7}] := rfl

/-- Each terminating element is conjugate to a chosen representative. -/
private theorem terminatingConjugates_exists (x : terminatingGroup) :
    ∃ i, IsConj (terminatingRepresentative i) x := by
  have hx : x.val ∈ Finset.univ.biUnion terminatingConjugates := by
    rw [terminatingConjugates_cover]
    exact mem_terminatingElements.mpr x.property
  obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.mp hx
  exact ⟨i, mem_terminatingConjugates_iff.mp hx⟩

/-- Subgroup conjugacy implies conjugacy in the ambient group. -/
private theorem isConj_val {x y : terminatingGroup} (h : IsConj x y) : IsConj x.val y.val := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g.val, congrArg Subtype.val hg⟩

/-- Fingerprint comparison characterizes class membership among terminating elements. -/
private theorem mem_terminatingConjugates_iff_fingerprint (i : Fin 9) (x : terminatingGroup) :
    x.val ∈ terminatingConjugates i ↔
      classFingerprint x.val = classFingerprint (terminatingClassRepresentative i) := by
  refine ⟨fingerprint_of_mem_terminatingConjugates, ?_⟩
  intro hi
  obtain ⟨j, hj⟩ := terminatingConjugates_exists x
  have hj' := classFingerprint_eq_of_isConj (isConj_val hj)
  have he : j = i := injective_fingerprint (hj'.trans hi)
  subst j
  exact mem_terminatingConjugates_iff.mpr hj

/-- Ambient conjugacy detects class membership inside the terminating group. -/
private theorem mem_terminatingConjugates_iff_ambient (i : Fin 9) (x : terminatingGroup) :
    x.val ∈ terminatingConjugates i ↔ IsConj x.val (terminatingClassRepresentative i) := by
  refine ⟨fun h => isConj_val (mem_terminatingConjugates_iff.mp h).symm, ?_⟩
  exact (mem_terminatingConjugates_iff_fingerprint i x).mpr ∘ classFingerprint_eq_of_isConj

/-- Class membership determines the size of the conjugacy class. -/
private theorem card_of_class_membership (K : Subgroup terminatingGroup) (T : Finset (Fin 9))
    (h : ∀ x : terminatingGroup, x ∈ K ↔ x.val ∈ T.biUnion terminatingConjugates) :
    Nat.card K = ∑ j ∈ T, terminatingClassSize j := by
  let e : K ≃ T.biUnion terminatingConjugates := {
    toFun := fun x => ⟨x.val.val, (h x.val).mp x.property⟩
    invFun := fun x => by
      have hx : x.val ∈ terminatingGroup := by
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp x.property
        exact mem_group_of_mem_terminatingConjugates hi
      let y : terminatingGroup := ⟨x.val, hx⟩
      exact ⟨y, (h y).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_biUnion (terminatingConjugates_pairwiseDisjoint T)]
  simp only [terminatingConjugates_card]

/-- Fingerprints of representatives selected by a finite set of class indices. -/
private def classFingerprints (C : Finset (Fin 9)) : Finset (ℕ × ℕ × ℕ) :=
  C.image (fun i => classFingerprint (terminatingClassRepresentative i))

/-- Fingerprint membership detects membership in a union of classes. -/
private theorem mem_class_union_iff_fingerprint (C : Finset (Fin 9)) (x : terminatingGroup) :
    x.val ∈ C.biUnion terminatingConjugates ↔ classFingerprint x.val ∈ classFingerprints C := by
  rw [Finset.mem_biUnion, classFingerprints, Finset.mem_image]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, (mem_terminatingConjugates_iff_fingerprint i x).mp hx |>.symm⟩,
    fun ⟨i, hi, hx⟩ => ⟨i, hi, (mem_terminatingConjugates_iff_fingerprint i x).mpr hx.symm⟩⟩

/-- A union of conjugacy classes is closed under conjugation. -/
private theorem mem_class_union_of_isConj (C : Finset (Fin 9)) {x y : terminatingGroup}
    (hx : x.val ∈ C.biUnion terminatingConjugates) (hy : IsConj x y) :
    y.val ∈ C.biUnion terminatingConjugates := by
  rw [mem_class_union_iff_fingerprint] at hx ⊢
  rwa [← classFingerprint_eq_of_isConj (isConj_val hy)]

/-- A representative belongs to a class union exactly when its index is selected. -/
private theorem rep_mem_class_union_iff (C : Finset (Fin 9)) (i : Fin 9) :
    (terminatingRepresentative i).val ∈ C.biUnion terminatingConjugates ↔ i ∈ C := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hj'⟩
    rwa [terminatingConjugates_separate j i hj'] at hj
  · intro hi
    exact ⟨i, hi, mem_terminatingConjugates_iff.mpr (IsConj.refl _)⟩

/-- Multiplication by a selected representative preserves the designated normal class
fingerprints. -/
private theorem normalClasses_rep_mul_fingerprint :
    ∀ (i : Fin 5) (j : terminatingNormalClasses i) (w : TerminatingWord),
      let C := classFingerprints (terminatingNormalClasses i)
      classFingerprint (terminatingWordValue w) ∈ C →
        classFingerprint (terminatingClassRepresentative j.val * terminatingWordValue w) ∈ C := by
  decide +kernel

/-- The inverse of a selected representative has a selected fingerprint. -/
private theorem normalClasses_rep_inv_fingerprint :
    ∀ (i : Fin 5) (j : terminatingNormalClasses i),
      classFingerprint ((terminatingClassRepresentative j.val)⁻¹) ∈
        classFingerprints (terminatingNormalClasses i) := by
  decide +kernel

/-- The subgroup assembled from the designated union of conjugacy classes. -/
private def terminatingNormalSubgroup (i : Fin 5) : Subgroup terminatingGroup where
  carrier := {x | x.val ∈ (terminatingNormalClasses i).biUnion terminatingConjugates}
  one_mem' := by
    have h₀ : terminatingRepresentative 0 = 1 := Subtype.ext (by decide +kernel)
    rw [← h₀]
    exact (rep_mem_class_union_iff _ _).mpr ((by decide +kernel :
      ∀ j, (0 : Fin 9) ∈ terminatingNormalClasses j) i)
  mul_mem' {x y} hx hy := by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨g, hg⟩ := isConj_iff.mp (mem_terminatingConjugates_iff.mp hxj)
    let y' := g⁻¹ * y * (g⁻¹)⁻¹
    have hy' : y'.val ∈ (terminatingNormalClasses i).biUnion terminatingConjugates :=
      mem_class_union_of_isConj _ hy (isConj_iff.mpr ⟨g⁻¹, rfl⟩)
    have hmem : (terminatingRepresentative j * y').val ∈
        (terminatingNormalClasses i).biUnion terminatingConjugates := by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (mem_terminatingElements.mpr y'.property)
      rw [mem_class_union_iff_fingerprint] at hy' ⊢
      change classFingerprint (terminatingClassRepresentative j * y'.val) ∈ _
      rw [← hw] at hy' ⊢
      exact normalClasses_rep_mul_fingerprint i ⟨j, hj⟩ w hy'
    apply mem_class_union_of_isConj _ hmem
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [← hg]
    dsimp only [y']
    group
  inv_mem' {x} hx := by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨g, hg⟩ := isConj_iff.mp (mem_terminatingConjugates_iff.mp hxj)
    have hmem : ((terminatingRepresentative j)⁻¹).val ∈
        (terminatingNormalClasses i).biUnion terminatingConjugates :=
      (mem_class_union_iff_fingerprint _ _).mpr (normalClasses_rep_inv_fingerprint i ⟨j, hj⟩)
    apply mem_class_union_of_isConj _ hmem
    refine isConj_iff.mpr ⟨g, ?_⟩
    rw [← hg]
    group

/-- Each designated class union defines a normal subgroup. -/
private theorem terminatingNormalSubgroup_normal (i : Fin 5) :
    (terminatingNormalSubgroup i).Normal :=
  ⟨fun _ hx g => mem_class_union_of_isConj _ hx (isConj_iff.mpr ⟨g, rfl⟩)⟩

/-- The five designated subgroups have their respective prescribed orders. -/
private theorem terminatingNormalSubgroup_card (i : Fin 5) :
    Nat.card (terminatingNormalSubgroup i) = (![9, 18, 36, 36, 36] : Fin 5 → ℕ) i := by
  rw [card_of_class_membership (terminatingNormalSubgroup i) (terminatingNormalClasses i)
    (fun _ => Iff.rfl)]
  fin_cases i <;> decide +kernel

/-- The zeroth conjugacy class representative is the identity. -/
private theorem terminatingRepresentative_zero : terminatingRepresentative 0 = 1 :=
  Subtype.ext (by decide +kernel)

/-- The selected index set detects representative membership in the normal subgroup. -/
private theorem rep_mem_terminatingNormalSubgroup_iff (i : Fin 5) (j : Fin 9) :
    terminatingRepresentative j ∈ terminatingNormalSubgroup i ↔
      j ∈ terminatingNormalClasses i :=
  rep_mem_class_union_iff _ _

/-- The five normal subgroup constructions are pairwise distinct. -/
private theorem injective_terminatingNormalSubgroup :
    Function.Injective terminatingNormalSubgroup := by
  intro i j h
  have ht : ∀ i j, terminatingNormalClasses i = terminatingNormalClasses j → i = j :=
    by decide +kernel
  apply ht
  ext k
  rw [← rep_mem_terminatingNormalSubgroup_iff i, ← rep_mem_terminatingNormalSubgroup_iff j, h]

/-- The two block cycles raised to independent powers modulo three. -/
private def orderNineWordValue (x : Multiplicative (ZMod 3 × ZMod 3)) :
    Perm (Fin 6) × Multiplicative (ZMod 2) :=
  terminatingBlockCycle 0 ^ x.toAdd.1.val * terminatingBlockCycle 1 ^ x.toAdd.2.val

/-- The first normal subgroup is a product of two cyclic groups of order three. -/
private theorem terminatingNormalSubgroup_zero_iso :
    Nonempty (terminatingNormalSubgroup 0 ≃* Multiplicative (ZMod 3 × ZMod 3)) := by
  have hcycle (i : Fin 2) :
      (⟨terminatingBlockCycle i, terminatingBlockCycle_mem i⟩ : terminatingGroup) ∈
        terminatingNormalSubgroup 0 := by
    let x : terminatingGroup := ⟨terminatingBlockCycle i, terminatingBlockCycle_mem i⟩
    change x.val ∈ (terminatingNormalClasses 0).biUnion terminatingConjugates
    apply (mem_class_union_iff_fingerprint _ x).mpr
    change classFingerprint (terminatingBlockCycle i) ∈ _
    fin_cases i <;> decide +kernel
  let u : terminatingNormalSubgroup 0 := ⟨⟨_, terminatingBlockCycle_mem 0⟩, hcycle 0⟩
  let v : terminatingNormalSubgroup 0 := ⟨⟨_, terminatingBlockCycle_mem 1⟩, hcycle 1⟩
  have hmul :
      ∀ x y, orderNineWordValue (x * y) = orderNineWordValue x * orderNineWordValue y := by
    decide +kernel
  let φ : Multiplicative (ZMod 3 × ZMod 3) →* terminatingNormalSubgroup 0 :=
    { toFun := fun x => u ^ x.toAdd.1.val * v ^ x.toAdd.2.val
      map_one' := Subtype.ext (Subtype.ext (show orderNineWordValue 1 = 1 by decide +kernel))
      map_mul' := fun x y => Subtype.ext (Subtype.ext (hmul x y)) }
  have hinj : ∀ x y, orderNineWordValue x = orderNineWordValue y → x = y := by decide +kernel
  have hφ : Function.Injective φ := fun x y h =>
    hinj x y (congrArg (fun g : terminatingNormalSubgroup 0 => g.val.val) h)
  have hc : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) =
      Nat.card (terminatingNormalSubgroup 0) := by
    rw [terminatingNormalSubgroup_card]
    change Nat.card (ZMod 3 × ZMod 3) = 9
    simp [Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨(MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ, hc⟩)).symm⟩

/-- Candidate class unions satisfying the identity and subgroup size constraints. -/
private def eligibleClassSets : Finset (Finset (Fin 9)) :=
  Finset.univ.powerset.filter fun T =>
    (0 : Fin 9) ∈ T ∧ T ≠ {0} ∧ T ≠ Finset.univ ∧ (∑ j ∈ T, terminatingClassSize j) ∣ 72

/-- Exceptional candidate class unions excluded by subgroup closure. -/
private def excludedClassSets : Finset (Finset (Fin 9)) :=
  {{0, 1, 2, 3, 5}, {0, 1, 2, 4, 5}, {0, 1, 2, 3, 5, 7}, {0, 1, 2, 4, 5, 6}}

/-- The candidate sets consist of the designated normal classes and the exceptional sets. -/
private theorem eligibleClassSets_eq :
    eligibleClassSets = Finset.univ.image terminatingNormalClasses ∪ excludedClassSets := by
  decide +kernel

/-- Each excluded class union fails to contain a product of two of its representatives. -/
private theorem not_mul_closed_of_mem_excluded {T : Finset (Fin 9)} (hT : T ∈ excludedClassSets)
    (hclosed : ∀ i ∈ T, ∀ j ∈ T, ∀ k,
      classFingerprint (terminatingClassRepresentative i * terminatingClassRepresentative j) =
        classFingerprint (terminatingClassRepresentative k) → k ∈ T) : False := by
  have h₃ : classFingerprint (terminatingClassRepresentative 1 * terminatingClassRepresentative 3) =
      classFingerprint (terminatingClassRepresentative 6) := by decide +kernel
  have h₄ : classFingerprint (terminatingClassRepresentative 1 * terminatingClassRepresentative 4) =
      classFingerprint (terminatingClassRepresentative 7) := by decide +kernel
  simp only [excludedClassSets, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact (by decide : (6 : Fin 9) ∉ ({0, 1, 2, 3, 5} : Finset (Fin 9)))
      (hclosed 1 (by decide) 3 (by decide) 6 h₃)
  · exact (by decide : (7 : Fin 9) ∉ ({0, 1, 2, 4, 5} : Finset (Fin 9)))
      (hclosed 1 (by decide) 4 (by decide) 7 h₄)
  · exact (by decide : (6 : Fin 9) ∉ ({0, 1, 2, 3, 5, 7} : Finset (Fin 9)))
      (hclosed 1 (by decide) 3 (by decide) 6 h₃)
  · exact (by decide : (7 : Fin 9) ∉ ({0, 1, 2, 4, 5, 6} : Finset (Fin 9)))
      (hclosed 1 (by decide) 4 (by decide) 7 h₄)

/-- The five normal subgroups exhaust all nontrivial proper normal subgroups. -/
private theorem normalSubgroup_eq_terminatingNormalSubgroup (K : Subgroup terminatingGroup)
    (hK : K.Normal) (hbot : K ≠ ⊥) (htop : K ≠ ⊤) :
    ∃ i, K = terminatingNormalSubgroup i := by
  classical
  have hconj {a b : terminatingGroup} (ha : a ∈ K) (hab : IsConj a b) : b ∈ K := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hab
    exact hK.conj_mem a ha g
  let T := Finset.univ.filter fun i => terminatingRepresentative i ∈ K
  have ht (i : Fin 9) : i ∈ T ↔ terminatingRepresentative i ∈ K := by simp [T]
  have hmem (x : terminatingGroup) : x ∈ K ↔ x.val ∈ T.biUnion terminatingConjugates := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := terminatingConjugates_exists x
      exact Finset.mem_biUnion.mpr ⟨i, (ht _).mpr (hconj hx hi.symm),
        mem_terminatingConjugates_iff.mpr hi⟩
    · intro hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact hconj ((ht _).mp hi) (mem_terminatingConjugates_iff.mp hx)
  have h0 : (0 : Fin 9) ∈ T := (ht _).mpr (terminatingRepresentative_zero ▸ one_mem K)
  have hne0 : T ≠ {0} := by
    intro hT
    apply hbot
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp ((hmem x).mp hx)
    have h : j = 0 := Finset.mem_singleton.mp (hT ▸ hj)
    subst j
    rw [mem_terminatingConjugates_iff, terminatingRepresentative_zero, isConj_iff] at hxj
    obtain ⟨g, hg⟩ := hxj
    exact Subgroup.mem_bot.mpr (by simpa using hg.symm)
  have hneAll : T ≠ Finset.univ := by
    intro hT
    apply htop
    apply top_unique
    intro x _
    apply (hmem x).mpr
    rw [hT, terminatingConjugates_cover]
    exact mem_terminatingElements.mpr x.property
  have hdiv := Subgroup.card_subgroup_dvd_card K
  rw [card_terminatingGroup, card_of_class_membership K T hmem] at hdiv
  have hT : T ∈ eligibleClassSets := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h0, hne0, hneAll, hdiv⟩
  rw [eligibleClassSets_eq, Finset.mem_union] at hT
  rcases hT with hT | hT
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hT
    refine ⟨i, Subgroup.ext fun x => (hmem x).trans ?_⟩
    rw [← hi]
    rfl
  · exfalso
    refine not_mul_closed_of_mem_excluded hT fun i hi j hj k hk => ?_
    let x := terminatingRepresentative i * terminatingRepresentative j
    have hx : x ∈ K := mul_mem ((ht _).mp hi) ((ht _).mp hj)
    have he : x.val ∈ terminatingConjugates k :=
      (mem_terminatingConjugates_iff_fingerprint _ _).mpr hk
    exact (ht _).mpr (hconj hx
      (mem_terminatingConjugates_iff.mp he).symm)

/-- Exactly five proper nontrivial normal subgroups occur, with orders
`9,18,36,36,36`, Rao–Lakshminarayanan (4.72)–(4.89). -/
theorem exists_terminating_normal_subgroups :
    ∃ H : Fin 5 → Subgroup terminatingGroup,
      Function.Injective H ∧
      (∀ i g, g ∈ H i ↔ ∃ j ∈ terminatingNormalClasses i,
        IsConj g.val (terminatingClassRepresentative j)) ∧
      (∀ i, (H i).Normal ∧ Nat.card (H i) = (![9, 18, 36, 36, 36] : Fin 5 → ℕ) i) ∧
      Nonempty (H 0 ≃* Multiplicative (ZMod 3 × ZMod 3)) ∧
      ∀ K : Subgroup terminatingGroup, K.Normal → K ≠ ⊥ → K ≠ ⊤ → ∃ i, K = H i := by
  refine ⟨terminatingNormalSubgroup, injective_terminatingNormalSubgroup, ?_,
    fun i => ⟨terminatingNormalSubgroup_normal i, terminatingNormalSubgroup_card i⟩,
    terminatingNormalSubgroup_zero_iso, normalSubgroup_eq_terminatingNormalSubgroup⟩
  intro i g
  change g.val ∈ (terminatingNormalClasses i).biUnion terminatingConjugates ↔ _
  simp only [Finset.mem_biUnion, mem_terminatingConjugates_iff_ambient]

/-- The explicit finite data for the terminating group,
Rao–Lakshminarayanan p. 4-12. -/
theorem terminatingClassRepresentative_def : terminatingClassRepresentative =
  ![(1, 1), (([3, 4, 5] : List (Fin 6)).formPerm, 1),
    (([0, 1, 2] : List (Fin 6)).formPerm * ([3, 4, 5] : List (Fin 6)).formPerm, 1),
    (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4, Multiplicative.ofAdd 1),
    (Equiv.swap 1 2, 1), (Equiv.swap 1 2 * Equiv.swap 4 5, 1),
    (([0, 5, 1, 3, 2, 4] : List (Fin 6)).formPerm, Multiplicative.ofAdd 1),
    (([0, 2, 1] : List (Fin 6)).formPerm * Equiv.swap 3 4, 1),
    (Equiv.swap 0 5 * ([1, 4, 2, 3] : List (Fin 6)).formPerm, Multiplicative.ofAdd 1)] := rfl

/-- The explicit finite data for the terminating group,
Rao–Lakshminarayanan p. 4-12. -/
theorem terminatingClassSize_def : terminatingClassSize =
  ![1, 4, 4, 6, 6, 9, 12, 12, 18] := rfl

/-- The explicit finite data for the terminating group,
Rao–Lakshminarayanan p. 4-12. -/
theorem terminatingClassOrder_def : terminatingClassOrder =
  ![1, 3, 3, 2, 2, 2, 6, 6, 4] := rfl

/-- The explicit finite data for the terminating group,
Rao–Lakshminarayanan p. 4-12. -/
theorem terminatingIrreducibleDimension_def : terminatingIrreducibleDimension =
  ![1, 1, 1, 1, 2, 4, 4, 4, 4] := rfl

/-- The explicit finite data for the terminating group,
Rao–Lakshminarayanan p. 4-12. -/
theorem terminatingCharacterTable_def : terminatingCharacterTable =
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, 1, 1, -1, 1, -1],
    ![1, 1, 1, 1, -1, 1, 1, -1, -1], ![1, 1, 1, -1, -1, 1, -1, -1, 1],
    ![2, 2, 2, 0, 0, -2, 0, 0, 0], ![4, 1, -2, 0, 2, 0, 0, -1, 0],
    ![4, 1, -2, 0, -2, 0, 0, 1, 0], ![4, -2, 1, 2, 0, 0, -1, 0, 0],
    ![4, -2, 1, -2, 0, 0, 1, 0, 0]] := rfl

end DLMF.Hypergeometric.TransformationGroups
