/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.KummerCubeCoordinates
public import DLMF.Hypergeometric.KummerPermutations

/-!
# The full parameter content of the six-coordinate cube action

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 3,
(3.8)–(3.11), pp. 3-5–3-6. Opposite-face differences are
the three exponent differences. The full transformed parameter triple, not only
its argument, lies in the explicit twenty-four-form Kummer algorithm.

## Main results

* `kummerCubeParameters_exponent_differences`: The opposite-face coordinate differences are exactly
  `c-1,a+b-c,a-b`
* `kummerCubeParameters_mem_kummer_orbit`
-/

public noncomputable section

open Complex Finset

namespace DLMF.Hypergeometric.TransformationGroups

/-- The opposite-face coordinate differences are exactly `c-1,a+b-c,a-b`.
Rao–Lakshminarayanan (3.8)–(3.11). -/
theorem kummerCubeParameters_exponent_differences (x : Fin 6 → ℂ)
    (hx : ∑ i, x i = 0) :
    let p := kummerCubeParameters x
    ![p 2 - 1, p 0 + p 1 - p 2, p 0 - p 1] =
      ![x 0 - x 5, x 1 - x 4, x 2 - x 3] := by
  have hs := hx
  simp only [Fin.sum_univ_succ] at hs
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + 0))))) = 0 at hs
  funext i
  fin_cases i
  · simp [kummerCubeParameters]
    ring
  · norm_num [kummerCubeParameters]
    linear_combination hs
  · simp [kummerCubeParameters]

/-- The inverses of the twenty-four cube rotations, listed as face maps. -/
@[expose]
def cubeRotationInverseTable : Fin 24 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 3, 1, 4, 2, 5], ![0, 2, 4, 1, 3, 5], ![0, 4, 3, 2, 1, 5],
    ![1, 0, 3, 2, 5, 4], ![2, 0, 1, 4, 5, 3], ![3, 0, 4, 1, 5, 2], ![4, 0, 2, 3, 5, 1],
    ![1, 2, 0, 5, 3, 4], ![3, 1, 0, 5, 4, 2], ![2, 4, 0, 5, 1, 3], ![4, 3, 0, 5, 2, 1],
    ![1, 3, 5, 0, 2, 4], ![2, 1, 5, 0, 4, 3], ![3, 4, 5, 0, 1, 2], ![4, 2, 5, 0, 3, 1],
    ![1, 5, 2, 3, 0, 4], ![3, 5, 1, 4, 0, 2], ![2, 5, 4, 1, 0, 3], ![4, 5, 3, 2, 0, 1],
    ![5, 1, 3, 2, 4, 0], ![5, 2, 1, 4, 3, 0], ![5, 3, 4, 1, 2, 0], ![5, 4, 2, 3, 1, 0]]

/-- The table of inverse cube rotations is closed under right composition with the inverse
of a face generator. -/
theorem cubeRotationInverseTable_comp_symm : ∀ (i : Fin 2) (k : Fin 24), ∃ k' : Fin 24,
    ∀ j, cubeRotationInverseTable k ((cubeGenerator i).symm j) =
      cubeRotationInverseTable k' j := by
  decide

/-- The table of inverse cube rotations is closed under right composition with a face
generator. -/
theorem cubeRotationInverseTable_comp : ∀ (i : Fin 2) (k : Fin 24), ∃ k' : Fin 24,
    ∀ j, cubeRotationInverseTable k (cubeGenerator i j) = cubeRotationInverseTable k' j := by
  decide

/-- The inverse of every cube rotation occurs in `cubeRotationInverseTable`. -/
theorem exists_cubeRotationInverseTable (g : cubeRotations) :
    ∃ k : Fin 24, ∀ j, g.val.symm j = cubeRotationInverseTable k j := by
  obtain ⟨g, hg⟩ := g
  refine Subgroup.closure_induction_left
    (p := fun g _ => ∃ k : Fin 24, ∀ j, g.symm j = cubeRotationInverseTable k j) ?_ ?_ ?_ hg
  · exact ⟨0, by decide⟩
  · rintro p ⟨i, rfl⟩ y _ ⟨k, hk⟩
    obtain ⟨k', hk'⟩ := cubeRotationInverseTable_comp_symm i k
    exact ⟨k', fun j => by rw [← hk', ← hk]; rfl⟩
  · rintro p ⟨i, rfl⟩ y _ ⟨k, hk⟩
    obtain ⟨k', hk'⟩ := cubeRotationInverseTable_comp i k
    exact ⟨k', fun j => by rw [← hk', ← hk]; rfl⟩

/-- For `A + B + C = 0` and `C ≠ 0`, each of the six anharmonic coordinates of `z = -A/C` is
the quotient `-P(σ 0)/P(σ 2)` of the pair sums `P = (A, B, C)`. In Lean's convention
`x / 0 = 0` this holds even when `A` or `B` vanishes. -/
theorem coordinate_neg_div (A B C : ℂ) (h : A + B + C = 0) (hC : C ≠ 0)
    (σ : Equiv.Perm (Fin 3)) :
    KummerPermutations.coordinate σ (-A / C) = -(![A, B, C] (σ 0)) / ![A, B, C] (σ 2) := by
  have h1 : 1 - -A / C = -B / C := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hC]; linear_combination h
  have h2 : -A / C - 1 = B / C := by
    rw [sub_eq_iff_eq_add, div_add_one hC, div_left_inj₀ hC]; linear_combination -h
  obtain ⟨i, hi⟩ : ∃ i, σ 0 = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, σ 1 = j := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, σ 2 = k := ⟨_, rfl⟩
  have hij : i ≠ j := by rw [← hi, ← hj]; exact fun e => by simpa using σ.injective e
  have hjk : j ≠ k := by rw [← hk, ← hj]; exact fun e => by simpa using σ.injective e
  have hik : i ≠ k := by rw [← hi, ← hk]; exact fun e => by simpa using σ.injective e
  rw [KummerPermutations.coordinate, hi, hj, hk, h1, h2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik ⊢ <;>
    field_simp

/-- The Kummer permutation matching the `k`-th entry of `cubeRotationInverseTable`. -/
@[expose]
def kummerCubeWitnessPerm : Fin 24 → Equiv.Perm (Fin 3) :=
  let c₁ : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  let c₂ : Equiv.Perm (Fin 3) := ([0, 2, 1] : List (Fin 3)).formPerm
  ![1, Equiv.swap 1 2, Equiv.swap 1 2, 1, Equiv.swap 0 1, c₂, c₂, Equiv.swap 0 1, c₁,
    Equiv.swap 0 2, Equiv.swap 0 2, c₁, c₁, Equiv.swap 0 2, Equiv.swap 0 2, c₁,
    Equiv.swap 0 1, c₂, c₂, Equiv.swap 0 1, 1, Equiv.swap 1 2, Equiv.swap 1 2, 1]

/-- The values of `kummerCubeWitnessPerm`, as a table. -/
@[expose]
def kummerCubeWitnessPermTable : Fin 24 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![2, 0, 1], ![2, 0, 1],
    ![1, 0, 2], ![1, 2, 0], ![2, 1, 0], ![2, 1, 0], ![1, 2, 0], ![1, 2, 0], ![2, 1, 0],
    ![2, 1, 0], ![1, 2, 0], ![1, 0, 2], ![2, 0, 1], ![2, 0, 1], ![1, 0, 2], ![0, 1, 2],
    ![0, 2, 1], ![0, 2, 1], ![0, 1, 2]]

/-- `kummerCubeWitnessPerm` agrees with its value table. -/
theorem kummerCubeWitnessPerm_apply :
    ∀ k j, kummerCubeWitnessPerm k j = kummerCubeWitnessPermTable k j := by
  decide

/-- The first exponent choice matching the `k`-th entry of `cubeRotationInverseTable`. -/
@[expose]
def kummerCubeWitnessFirst : Fin 24 → Bool :=
  ![false, false, false, false, false, false, true, true, false, true, false, true,
    false, false, true, true, false, true, false, true, true, true, true, true]

/-- The second exponent choice matching the `k`-th entry of `cubeRotationInverseTable`. -/
@[expose]
def kummerCubeWitnessSecond : Fin 24 → Bool :=
  ![false, true, false, true, false, false, false, false, false, false, true, true,
    true, false, true, false, true, true, true, true, false, false, true, true]

/-- Every cube-rotated triple and its actual argument belong to the explicit Kummer
parameter algorithm, up to the harmless interchange of the two upper parameters.
Both six-coordinate denominators are retained explicitly.
Rao–Lakshminarayanan (3.8)–(3.11). -/
theorem kummerCubeParameters_mem_kummer_orbit (x : Fin 6 → ℂ)
    (hx : ∑ i, x i = 0) (hden : x 2 + x 3 ≠ 0) (g : cubeRotations)
    (hgden : x (g.val.symm 2) + x (g.val.symm 3) ≠ 0) :
    let p := kummerCubeParameters x
    let q := kummerCubeParameters (x ∘ g.val.symm)
    ∃ σ : Equiv.Perm (Fin 3), ∃ first second : Bool,
      let r := KummerPermutations.parameters (p 0) (p 1) (p 2) σ first second
      q 3 = KummerPermutations.coordinate σ (p 3) ∧ q 2 = r.2.2 ∧
        ((q 0 = r.1 ∧ q 1 = r.2.1) ∨ (q 0 = r.2.1 ∧ q 1 = r.1)) := by
  intro p q
  obtain ⟨k, hk⟩ := exists_cubeRotationInverseTable g
  have hq : q = kummerCubeParameters (x ∘ cubeRotationInverseTable k) := by
    simp only [q]; congr 1; funext j; simp [hk]
  have h5 : x 5 = -(x 0 + x 1 + x 2 + x 3 + x 4) := by
    rw [Fin.sum_univ_six] at hx
    linear_combination hx
  have hABC : (x 0 + x 5) + (x 1 + x 4) + (x 2 + x 3) = 0 := by rw [h5]; ring
  refine ⟨kummerCubeWitnessPerm k, kummerCubeWitnessFirst k, kummerCubeWitnessSecond k, ?_⟩
  rw [show p 3 = -(x 0 + x 5) / (x 2 + x 3) from rfl, coordinate_neg_div _ _ _ hABC hden, hq]
  simp only [KummerPermutations.parameters, kummerCubeWitnessPerm_apply]
  fin_cases k <;> simp only [kummerCubeParameters, KummerPermutations.exponents,
    KummerPermutations.selectedExponent, kummerCubeWitnessPermTable, kummerCubeWitnessFirst,
    kummerCubeWitnessSecond, Function.comp_apply, cubeRotationInverseTable, p, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false]
  all_goals
    rw [h5]
    refine ⟨?_, by ring, ?_⟩
    · first | trivial | ring1
    · first | exact Or.inl ⟨by ring1, by ring1⟩ | exact Or.inr ⟨by ring1, by ring1⟩

end DLMF.Hypergeometric.TransformationGroups
