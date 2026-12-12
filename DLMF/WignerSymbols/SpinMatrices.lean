/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.SpinMatrices
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Module
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Angular-momentum algebra and the finite-dimensional spin classification

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), §5.2,
(5.36)–(5.95). Matrix products act on column vectors.

## Main results

* `spinZ_mul_spinRaising_sub`: the standard raising commutator, Rao–Lakshminarayanan (5.36)–(5.72).
* `spinRaising_mul_spinLowering_sub`: the normalized ladder commutator, Rao–Lakshminarayanan
  (5.36)–(5.72).
* `sum_spinComponent_sq`: the spin Casimir scalar, Rao–Lakshminarayanan (5.36)–(5.72).
* `isHermitian_spinComponent`: hermiticity of the Cartesian spin matrices, Rao–Lakshminarayanan
  §5.2.
* `spinZ_one`: spin one-half has the standard diagonal matrix, Rao–Lakshminarayanan (5.77)–(5.95).
* `spinRaising_one`: the spin one-half raising matrix, Rao–Lakshminarayanan (5.77)–(5.95).
* `spinRaising_two`: the spin-one raising matrix with its positive `√2` normalization,
  Rao–Lakshminarayanan (5.77)–(5.95).
* `pauli_product_cyclic`: the Pauli product in cyclic order, Rao–Lakshminarayanan (5.77)–(5.95).
* `pauli_sq`: the Pauli squares, Rao–Lakshminarayanan (5.77)–(5.95).
* `eq_bot_or_eq_top_of_spinComponent_invariant`: the canonical normalized spin representation is
  irreducible, completing the converse classification in Rao–Lakshminarayanan (5.36)–(5.72).
* `exists_unitary_spin_basis`: an irreducible nonzero Hermitian angular-momentum triple is unitarily
  equivalent to one of the spin matrices.
-/

public noncomputable section
open Complex Matrix
open scoped ComplexConjugate
namespace DLMF.WignerSymbols

/-- The standard raising commutator, Rao–Lakshminarayanan (5.36)–(5.72). -/
theorem spinZ_mul_spinRaising_sub (N : ℕ) :
    spinZ N * spinRaising N - spinRaising N * spinZ N = spinRaising N := by
  ext i j
  simp only [spinZ, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i.val + 1 = j.val
  · have hj : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast h.symm
    simp only [spinRaising, ite_eq_left h]
    rw [hj]
    ring
  · simp [spinRaising, h]

/-- The adjoint lowering matrix has the transposed real entries of raising. -/
private theorem spinLowering_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinLowering N i j = spinRaising N j i := by
  rw [spinLowering_def, conjTranspose_apply, spinRaising_def]
  split <;> simp

/-- The raising–lowering product is diagonal with the upper ladder coefficient. -/
private theorem spinRaising_mul_spinLowering_diagonal (N : ℕ) :
    spinRaising N * spinLowering N =
      Matrix.diagonal (fun i : Fin (N + 1) => ((i.val : ℂ) + 1) * (N - i.val)) := by
  ext i j
  simp only [Matrix.mul_apply, spinLowering_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : i.val < N
    · let k : Fin (N + 1) := ⟨i.val + 1, by omega⟩
      have hk : i.val + 1 = k.val := rfl
      rw [Finset.sum_eq_single k (fun a _ ha => ?_) (by simp)]
      · rw [spinRaising_def, ite_eq_left hk, ← sq, ← ofReal_pow, Real.sq_sqrt]
        · have hs : (k.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast hk.symm
          push_cast
          rw [hs]
          ring
        · have hkn : (k.val : ℝ) ≤ N + 1 := by exact_mod_cast k.isLt.le
          positivity
      · have h : ¬ i.val + 1 = a.val := by
          intro h
          apply ha
          apply Fin.ext
          exact h.symm.trans hk
        simp [spinRaising_def, h]
    · have hEq : i.val = N := by omega
      have hvan (k : Fin (N + 1)) : ¬ i.val + 1 = k.val := by omega
      simp only [hEq, sub_self, mul_zero]
      exact Finset.sum_eq_zero fun k _ => by simp [spinRaising_def, hvan k]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i.val + 1 = k.val
    · have hjk : ¬ j.val + 1 = k.val := by
        intro h
        exact hij (Fin.ext (by omega))
      simp [spinRaising_def, hjk]
    · simp [spinRaising_def, hik]

/-- The lowering–raising product is diagonal with the lower ladder coefficient. -/
private theorem spinLowering_mul_spinRaising_diagonal (N : ℕ) :
    spinLowering N * spinRaising N =
      Matrix.diagonal (fun i : Fin (N + 1) => (i.val : ℂ) * (N + 1 - i.val)) := by
  ext i j
  simp only [Matrix.mul_apply, spinLowering_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    by_cases hi : 0 < i.val
    · let k : Fin (N + 1) := ⟨i.val - 1, by omega⟩
      have hk : k.val + 1 = i.val := by dsimp only [k]; omega
      rw [Finset.sum_eq_single k (fun a _ ha => ?_) (by simp)]
      · rw [spinRaising_def, ite_eq_left hk, ← sq, ← ofReal_pow, Real.sq_sqrt]
        · push_cast
          rfl
        · have hiN : (i.val : ℝ) ≤ N + 1 := by exact_mod_cast i.isLt.le
          exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hiN)
      · have h : ¬ a.val + 1 = i.val := by
          intro h
          exact ha (Fin.ext (by omega))
        simp [spinRaising_def, h]
    · have hEq : i.val = 0 := by omega
      simp [spinRaising_def, hEq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : k.val + 1 = i.val
    · have hjk : ¬ k.val + 1 = j.val := by
        intro h
        exact hij (Fin.ext (by omega))
      simp [spinRaising_def, hjk]
    · simp [spinRaising_def, hik]

/-- The normalized ladder commutator, Rao–Lakshminarayanan (5.36)–(5.72). -/
theorem spinRaising_mul_spinLowering_sub (N : ℕ) :
    spinRaising N * spinLowering N - spinLowering N * spinRaising N = (2 : ℂ) • spinZ N := by
  rw [spinRaising_mul_spinLowering_diagonal, spinLowering_mul_spinRaising_diagonal, spinZ_def]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    ring
  · simp [Matrix.diagonal_apply_ne _ h]

/-- The two transverse squares are one half of the sum of the ladder products. -/
private theorem spinXY_sq (N : ℕ) :
    spinX N * spinX N + spinY N * spinY N =
      (2 : ℂ)⁻¹ • (spinRaising N * spinLowering N + spinLowering N * spinRaising N) := by
  have hI : (-(I / 2)) * (-(I / 2)) = -((2 : ℂ)⁻¹ * 2⁻¹) := by
    linear_combination (1 / 4 : ℂ) * I_sq
  rw [spinX_def, spinY_def, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    smul_smul, smul_smul, hI, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
  module

/-- The spin Casimir scalar, Rao–Lakshminarayanan (5.36)–(5.72). -/
theorem sum_spinComponent_sq (N : ℕ) :
    (∑ k : Fin 3, spinComponent N k * spinComponent N k) =
      ((N : ℂ) / 2 * ((N : ℂ) / 2 + 1)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
  rw [Fin.sum_univ_three]
  change spinX N * spinX N + spinY N * spinY N + spinZ N * spinZ N = _
  rw [spinXY_sq, spinRaising_mul_spinLowering_diagonal, spinLowering_mul_spinRaising_diagonal,
    spinZ_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      Matrix.one_apply_eq, mul_one]
    ring
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Hermiticity of the Cartesian spin matrices, Rao–Lakshminarayanan §5.2. -/
theorem isHermitian_spinComponent (N : ℕ) (k : Fin 3) :
    (spinComponent N k).IsHermitian := by
  fin_cases k
  · change (spinX N).IsHermitian
    unfold Matrix.IsHermitian
    rw [spinX_def, conjTranspose_smul, conjTranspose_add, spinLowering_def,
      conjTranspose_conjTranspose,
      add_comm (spinRaising N).conjTranspose (spinRaising N)]
    simp
  · change (spinY N).IsHermitian
    unfold Matrix.IsHermitian
    rw [spinY_def, conjTranspose_smul, conjTranspose_sub, spinLowering_def,
      conjTranspose_conjTranspose]
    have hstar : star (-(I / 2)) = I / 2 := by
      change conj (-(I / 2)) = I / 2
      simp only [map_neg, map_div₀, conj_I, map_ofNat, neg_div, neg_neg]
    rw [hstar, show (spinRaising N).conjTranspose - spinRaising N =
      -(spinRaising N - (spinRaising N).conjTranspose) by abel, smul_neg, ← neg_smul]
  · change (spinZ N).IsHermitian
    unfold Matrix.IsHermitian
    rw [spinZ_def]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- Spin one-half has the standard diagonal matrix, Rao–Lakshminarayanan
(5.77)–(5.95). -/
theorem spinZ_one : spinZ 1 = !![(1 / 2 : ℂ), 0; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinZ, Matrix.diagonal]

/-- The spin one-half raising matrix, Rao–Lakshminarayanan (5.77)–(5.95). -/
theorem spinRaising_one : spinRaising 1 = !![(0 : ℂ), 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinRaising]

/-- The spin-one raising matrix with its positive `√2` normalization,
Rao–Lakshminarayanan (5.77)–(5.95). -/
theorem spinRaising_two : spinRaising 2 =
    !![(0 : ℂ), Real.sqrt 2, 0; 0, 0, Real.sqrt 2; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinRaising]

/-- The Pauli product in cyclic order, Rao–Lakshminarayanan (5.77)–(5.95). -/
theorem pauli_product_cyclic :
    ((2 : ℂ) • spinX 1) * ((2 : ℂ) • spinY 1) = I • ((2 : ℂ) • spinZ 1) ∧
    ((2 : ℂ) • spinY 1) * ((2 : ℂ) • spinZ 1) = I • ((2 : ℂ) • spinX 1) ∧
    ((2 : ℂ) • spinZ 1) * ((2 : ℂ) • spinX 1) = I • ((2 : ℂ) • spinY 1) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spinX, spinY, spinZ, spinLowering, spinRaising, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.diagonal] <;> ring_nf
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [spinX, spinY, spinZ, spinLowering, spinRaising, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.diagonal] <;> ring_nf <;> norm_num

/-- The Pauli squares, Rao–Lakshminarayanan (5.77)–(5.95). -/
theorem pauli_sq (k : Fin 3) : ((2 : ℂ) • spinComponent 1 k) ^ 2 = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinComponent, spinX, spinY, spinZ, spinLowering, spinRaising,
      pow_two, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> ring_nf <;> norm_num

/-- The raising operator is recovered from the transverse matrices. -/
private theorem spinRaising_eq_spinX_add_spinY (N : ℕ) :
    spinRaising N = spinX N + I • spinY N := by
  have hI : I * -(I / 2) = (2 : ℂ)⁻¹ := by linear_combination -(1 / 2 : ℂ) * I_sq
  rw [spinX_def, spinY_def, smul_smul, hI]
  module

/-- The lowering operator is recovered from the transverse matrices. -/
private theorem spinLowering_eq_spinX_sub_spinY (N : ℕ) :
    spinLowering N = spinX N - I • spinY N := by
  have hI : I * -(I / 2) = (2 : ℂ)⁻¹ := by linear_combination -(1 / 2 : ℂ) * I_sq
  rw [spinX_def, spinY_def, smul_smul, hI]
  module

/-- The spin Z action multiplies each coordinate by its magnetic number. -/
private theorem spinZ_mulVec_apply (N : ℕ) (v : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    (spinZ N).mulVec v i = ((N : ℂ) / 2 - i.val) * v i := by
  simp [spinZ_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- Spin Z invariance isolates a nonzero coordinate by cancelling the others. -/
private theorem coordinate_single_mem_of_spinZ_invariant {N : ℕ}
    (W : Submodule ℂ (Fin (N + 1) → ℂ))
    (hZ : ∀ v ∈ W, (spinZ N).mulVec v ∈ W)
    {v : Fin (N + 1) → ℂ} (hv : v ∈ W) {i : Fin (N + 1)} (hi : v i ≠ 0) :
    Pi.single i (1 : ℂ) ∈ W := by
  classical
  let eigen (j : Fin (N + 1)) : ℂ := (N : ℂ) / 2 - j.val
  have hdistinct (j : Fin (N + 1)) (h : i ≠ j) : eigen i - eigen j ≠ 0 := by
    intro he
    have H : (i.val : ℂ) = j.val := by
      unfold eigen at he
      linear_combination -he
    exact h (Fin.ext (Nat.cast_inj.mp H))
  have hone (s : Finset (Fin (N + 1))) (his : i ∉ s) :
      ∃ w ∈ W, w i = v i ∧ ∀ j ∈ s, w j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, rfl, by simp⟩
    | insert j s hjs ih =>
      have hij : i ≠ j := by
        intro he
        exact his (he ▸ Finset.mem_insert_self _ _)
      obtain ⟨w, hw, hwi, hws⟩ := ih (fun h => his (Finset.mem_insert_of_mem h))
      let w' := (eigen i - eigen j)⁻¹ • ((spinZ N).mulVec w - eigen j • w)
      have hw' (k : Fin (N + 1)) :
          w' k = (eigen i - eigen j)⁻¹ * ((eigen k - eigen j) * w k) := by
        simp only [w', Pi.smul_apply, smul_eq_mul, Pi.sub_apply, spinZ_mulVec_apply]
        unfold eigen
        ring
      refine ⟨w', W.smul_mem _ (W.sub_mem (hZ w hw) (W.smul_mem _ hw)), ?_, ?_⟩
      · rw [hw', ← mul_assoc, inv_mul_cancel₀ (hdistinct j hij), one_mul, hwi]
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [hw', sub_self, zero_mul, mul_zero]
        · rw [hw', hws k hk, mul_zero, mul_zero]
  obtain ⟨w, hw, hwi, hws⟩ := hone (Finset.univ.erase i) (by simp)
  have he : (v i)⁻¹ • w = Pi.single i (1 : ℂ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.smul_apply, smul_eq_mul, hwi, inv_mul_cancel₀ hi, Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hj, hws j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)]
  exact he ▸ W.smul_mem _ hw

/-- The raising operator moves a coordinate vector to the preceding position. -/
private theorem spinRaising_mulVec_single {N : ℕ} (i j : Fin (N + 1)) (h : i.val + 1 = j.val) :
    (spinRaising N).mulVec (Pi.single j (1 : ℂ)) =
      (Real.sqrt ((j.val : ℝ) * (N + 1 - (j.val : ℝ))) : ℂ) • Pi.single i 1 := by
  rw [Matrix.mulVec_single_one]
  funext k
  by_cases hk : k = i
  · subst k
    simp [Matrix.col, spinRaising_def, h]
  · have hn : ¬ k.val + 1 = j.val := by intro he; exact hk (Fin.ext (by omega))
    simp [Matrix.col, spinRaising_def, hn, Pi.single_eq_of_ne hk]

/-- The lowering operator moves a coordinate vector to the following position. -/
private theorem spinLowering_mulVec_single {N : ℕ} (i j : Fin (N + 1)) (h : i.val + 1 = j.val) :
    (spinLowering N).mulVec (Pi.single i (1 : ℂ)) =
      (Real.sqrt ((j.val : ℝ) * (N + 1 - (j.val : ℝ))) : ℂ) • Pi.single j 1 := by
  rw [Matrix.mulVec_single_one]
  funext k
  by_cases hk : k = j
  · subst k
    simp [Matrix.col, spinLowering_apply, spinRaising_def, h]
  · have hn : ¬ i.val + 1 = k.val := by intro he; exact hk (Fin.ext (by omega))
    simp [Matrix.col, spinLowering_apply, spinRaising_def, hn, Pi.single_eq_of_ne hk]

/-- Interior ladder coefficients are positive real square roots. -/
private theorem spinLadderCoefficient_ne_zero {N : ℕ} (i j : Fin (N + 1))
    (h : i.val + 1 = j.val) : (Real.sqrt ((j.val : ℝ) * (N + 1 - (j.val : ℝ))) : ℂ) ≠ 0 := by
  have hj : 0 < j.val := by omega
  have hj' : (j.val : ℝ) < N + 1 := by exact_mod_cast j.isLt
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (by exact_mod_cast hj) (sub_pos.mpr hj'))).ne'

/-- The ladder operators reach every coordinate vector from any one of them. -/
private theorem all_coordinates_mem_of_spinLadder_invariant {N : ℕ}
    (W : Submodule ℂ (Fin (N + 1) → ℂ))
    (hR : ∀ v ∈ W, (spinRaising N).mulVec v ∈ W)
    (hL : ∀ v ∈ W, (spinLowering N).mulVec v ∈ W)
    {i₀ : Fin (N + 1)} (hi₀ : Pi.single i₀ (1 : ℂ) ∈ W) :
    ∀ i : Fin (N + 1), Pi.single i (1 : ℂ) ∈ W := by
  let e (i : Fin (N + 1)) : Fin (N + 1) → ℂ := Pi.single i (1 : ℂ)
  have hget (c : ℂ) {u : Fin (N + 1) → ℂ} (hc : c ≠ 0) (hu : c • u ∈ W) : u ∈ W := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using W.smul_mem c⁻¹ hu
  have hRstep (i : Fin N) (hi : e i.succ ∈ W) : e i.castSucc ∈ W := by
    have H := hR _ hi
    rw [spinRaising_mulVec_single i.castSucc i.succ (by rfl)] at H
    exact hget _ (spinLadderCoefficient_ne_zero i.castSucc i.succ (by rfl)) H
  have hLstep (i : Fin N) (hi : e i.castSucc ∈ W) : e i.succ ∈ W := by
    have H := hL _ hi
    rw [spinLowering_mulVec_single i.castSucc i.succ (by rfl)] at H
    exact hget _ (spinLadderCoefficient_ne_zero i.castSucc i.succ (by rfl)) H
  have hzero (i : Fin (N + 1)) : e i ∈ W → e 0 ∈ W :=
    Fin.induction id (fun i ih hi => ih (hRstep i hi)) i
  exact Fin.induction (hzero i₀ hi₀) hLstep

/-- The canonical normalized spin representation is irreducible, completing the
converse classification in Rao–Lakshminarayanan (5.36)–(5.72). -/
theorem eq_bot_or_eq_top_of_spinComponent_invariant (N : ℕ)
    (W : Submodule ℂ (Fin (N + 1) → ℂ))
    (hW : ∀ k, ∀ v ∈ W, (spinComponent N k).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hX (v) (hv : v ∈ W) : (spinX N).mulVec v ∈ W := hW 0 v hv
  have hY (v) (hv : v ∈ W) : (spinY N).mulVec v ∈ W := hW 1 v hv
  have hZ (v) (hv : v ∈ W) : (spinZ N).mulVec v ∈ W := hW 2 v hv
  have hR (v) (hv : v ∈ W) : (spinRaising N).mulVec v ∈ W := by
    rw [spinRaising_eq_spinX_add_spinY, Matrix.add_mulVec, Matrix.smul_mulVec]
    exact W.add_mem (hX v hv) (W.smul_mem I (hY v hv))
  have hL (v) (hv : v ∈ W) : (spinLowering N).mulVec v ∈ W := by
    rw [spinLowering_eq_spinX_sub_spinY, Matrix.sub_mulVec, Matrix.smul_mulVec]
    exact W.sub_mem (hX v hv) (W.smul_mem I (hY v hv))
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ W, v ≠ 0 := by
    by_contra! h
    exact hbot (eq_bot_iff.mpr fun v hv => h v hv)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have hall := all_coordinates_mem_of_spinLadder_invariant W hR hL
    (coordinate_single_mem_of_spinZ_invariant W hZ hv hi)
  apply Submodule.eq_top_iff'.mpr
  intro u
  have hsum : (∑ i : Fin (N + 1), u i • Pi.single i (1 : ℂ)) = u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [← hsum]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall i)

open Matrix
open scoped Matrix InnerProductSpace

/-- Complex coordinate vectors for a spin representation. -/
private abbrev SpinVec (d : ℕ) := Fin d → ℂ
/-- Square complex matrices acting on spin vectors. -/
private abbrev SpinMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The Hermitian inner product in product coordinates. -/
private def spinInner {d : ℕ} (u v : SpinVec d) : ℂ := star u ⬝ᵥ v

/-- The Euclidean norm of a vector in product coordinates. -/
private def spinNorm {d : ℕ} (u : SpinVec d) : ℝ :=
  ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d))‖

/-- Self-pairing equals the squared spin norm. -/
private theorem spinInner_self {d : ℕ} (u : SpinVec d) :
    spinInner u u = ((spinNorm u ^ 2 : ℝ) : ℂ) := by
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 u
  calc
    spinInner u u = ⟪v, v⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, spinInner, dotProduct_comm]
    _ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
    _ = _ := (ofReal_pow ‖v‖ 2).symm

/-- The spin pairing is conjugate linear in scalars on the left. -/
private theorem spinInner_smul_left {d : ℕ} (a : ℂ) (u v : SpinVec d) :
    spinInner (a • u) v = star a * spinInner u v := by
  simp [spinInner, star_smul, smul_dotProduct, smul_eq_mul]

/-- The spin pairing is linear in scalars on the right. -/
private theorem spinInner_smul_right {d : ℕ} (a : ℂ) (u v : SpinVec d) :
    spinInner u (a • v) = a * spinInner u v := by
  simp [spinInner, dotProduct_smul, smul_eq_mul]

/-- The conjugate transpose is adjoint for the spin pairing. -/
private theorem spinInner_adjoint {d : ℕ} (A : SpinMat d) (u v : SpinVec d) :
    spinInner (A.conjTranspose.mulVec u) v = spinInner u (A.mulVec v) := by
  unfold spinInner
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

/-- A nonzero spin vector has positive norm. -/
private theorem spinNorm_pos {d : ℕ} {u : SpinVec d} (hu : u ≠ 0) : 0 < spinNorm u := by
  apply norm_pos_iff.mpr
  intro h
  apply hu
  exact congrArg WithLp.ofLp h

/-- Action of the matrix commutator on a spin vector. -/
private theorem spin_comm_apply {d : ℕ} {A B C : SpinMat d} (h : A * B - B * A = C)
    (v : SpinVec d) : A.mulVec (B.mulVec v) - B.mulVec (A.mulVec v) = C.mulVec v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, h]

/-- The Cartesian commutators rewritten for the two ladders and the diagonal operator. -/
private theorem spin_ladder_commutators {d : ℕ} (X Y Z : SpinMat d)
    (hXY : X * Y - Y * X = I • Z) (hYZ : Y * Z - Z * Y = I • X)
    (hZX : Z * X - X * Z = I • Y) :
    let R := X + I • Y
    let L := X - I • Y
    Z * R - R * Z = R ∧ Z * L - L * Z = -L ∧ R * L - L * R = (2 : ℂ) • Z := by
  let R := X + I • Y
  let L := X - I • Y
  change Z * R - R * Z = R ∧ Z * L - L * Z = -L ∧ R * L - L * R = (2 : ℂ) • Z
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (Z * X - X * Z) - I • (Y * Z - Z * Y) := by
        simp only [R, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      _ = R := by rw [hZX, hYZ, smul_smul, I_mul_I, neg_one_smul]; dsimp [R]; abel
  · calc
      _ = (Z * X - X * Z) + I • (Y * Z - Z * Y) := by
        simp only [L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      _ = -L := by rw [hZX, hYZ, smul_smul, I_mul_I, neg_one_smul]; dsimp [L]; abel
  · calc
      _ = (-(2 * I)) • (X * Y - Y * X) := by
        simp only [R, L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_smul]
        module
      _ = _ := by
        rw [hXY, smul_smul, show -(2 * I) * I = (2 : ℂ) by linear_combination -2 * I_mul_I]

/-- An eigenvalue exhibited by a nonzero vector occurs in the Hermitian spectrum. -/
private theorem eigenvalues_of_mulVec {d : ℕ} {A : SpinMat d} (hA : A.IsHermitian)
    {μ : ℝ} {v : SpinVec d} (hv : v ≠ 0) (hev : A.mulVec v = (μ : ℂ) • v) :
    ∃ i : Fin d, hA.eigenvalues i = μ := by
  let v' : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  have hvec : Module.End.HasEigenvector (Matrix.toEuclideanLin A) (μ : ℂ) v' := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change (WithLp.toLp 2 (A.mulVec v) : EuclideanSpace ℂ (Fin d)) = (μ : ℂ) • v'
      rw [hev, WithLp.toLp_smul]
    · intro h
      exact hv (congrArg WithLp.ofLp h)
  have he : (μ : ℂ) ∈ spectrum ℂ A := by
    rw [← Matrix.spectrum_toLpLin 2]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hvec).mem_spectrum
  rw [hA.spectrum_eq_image_range] at he
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := he
  exact ⟨i, by simpa using congrArg Complex.re h⟩

/-- A vector of maximal diagonal weight is killed by the raising operator. -/
private theorem exists_highest_spin_weight {d : ℕ} (hd : 0 < d) {Z R : SpinMat d}
    (hZ : Z.IsHermitian) (hZR : Z * R - R * Z = R) :
    ∃ (μ : ℝ) (v : SpinVec d), v ≠ 0 ∧ Z.mulVec v = (μ : ℂ) • v ∧ R.mulVec v = 0 := by
  have hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hZ.eigenvalues hn
  let μ := hZ.eigenvalues i
  let v : SpinVec d := ⇑(hZ.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro h
    have he : hZ.eigenvectorBasis i = 0 := PiLp.ext fun j => congrFun h j
    have hnorm := hZ.eigenvectorBasis.orthonormal.1 i
    rw [he, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hz : Z.mulVec v = (μ : ℂ) • v := by
    calc
      _ = μ • v := hZ.mulVec_eigenvectorBasis i
      _ = _ := by funext j; rfl
  refine ⟨μ, v, hv, hz, ?_⟩
  by_contra hne
  have h := spin_comm_apply hZR v
  rw [hz, Matrix.mulVec_smul, sub_eq_iff_eq_add] at h
  have he : Z.mulVec (R.mulVec v) = (ofReal (μ + 1)) • R.mulVec v := by
    rw [ofReal_add, ofReal_one, add_smul, one_smul, add_comm]
    exact h
  obtain ⟨j, hj⟩ := eigenvalues_of_mulVec hZ hne he
  have hj' := hi j (Finset.mem_univ j)
  change hZ.eigenvalues j ≤ μ at hj'
  linarith


/-- The lowering chain terminates. Its terminal index determines the highest weight
and the squared norm ratios of its consecutive vectors. -/
private theorem exists_finite_spin_ladder {d : ℕ} (hd : 0 < d) {R L Z : SpinMat d}
    (hZ : Z.IsHermitian) (hL : L = R.conjTranspose) (hZR : Z * R - R * Z = R)
    (hZL : Z * L - L * Z = -L) (hRL : R * L - L * R = (2 : ℂ) • Z) :
    ∃ (N : ℕ) (w : ℕ → SpinVec d),
      (∀ n, L.mulVec (w n) = w (n + 1)) ∧ (∀ n ≤ N, w n ≠ 0) ∧ w (N + 1) = 0 ∧
      R.mulVec (w 0) = 0 ∧
      (∀ n : ℕ, R.mulVec (w (n + 1)) = (((n : ℂ) + 1) * ((N : ℂ) - n)) • w n) ∧
      (∀ n : ℕ, Z.mulVec (w n) = ((N : ℂ) / 2 - n) • w n) ∧
      (∀ n : ℕ, spinNorm (w (n + 1)) ^ 2 =
        (((n : ℝ) + 1) * ((N : ℝ) - n)) * spinNorm (w n) ^ 2) := by
  classical
  obtain ⟨μ, v, hv, hvZ, hvR⟩ := exists_highest_spin_weight hd hZ hZR
  let w : ℕ → SpinVec d := Nat.rec v (fun _ x => L.mulVec x)
  have hs (n : ℕ) : w (n + 1) = L.mulVec (w n) := rfl
  have hw0 : w 0 = v := rfl
  have hZ' (n : ℕ) : Z.mulVec (w n) = ((μ : ℂ) - (n : ℂ)) • w n := by
    induction n with
    | zero => simpa only [hw0, Nat.cast_zero, sub_zero] using hvZ
    | succ n ih =>
      have h := spin_comm_apply hZL (w n)
      rw [ih, Matrix.mulVec_smul, Matrix.neg_mulVec, ← hs n, sub_eq_iff_eq_add] at h
      rw [h, Nat.cast_succ]
      module
  have hR' (n : ℕ) :
      R.mulVec (w (n + 1)) = (((n : ℂ) + 1) * (2 * (μ : ℂ) - (n : ℂ))) • w n := by
    induction n with
    | zero =>
      have h := spin_comm_apply hRL (w 0)
      rw [← hs 0, hw0, hvR, Matrix.mulVec_zero, sub_zero, Matrix.smul_mulVec, hvZ, smul_smul] at h
      simpa only [hw0, Nat.cast_zero, zero_add, sub_zero, one_mul] using h
    | succ n ih =>
      have h := spin_comm_apply hRL (w (n + 1))
      rw [← hs (n + 1), ih, Matrix.mulVec_smul, ← hs n, Matrix.smul_mulVec,
        hZ' (n + 1), smul_smul, sub_eq_iff_eq_add, ← add_smul] at h
      rw [h]
      congr 1
      push_cast
      ring
  have hNorm (n : ℕ) : spinNorm (w (n + 1)) ^ 2 =
      (((n : ℝ) + 1) * (2 * μ - (n : ℝ))) * spinNorm (w n) ^ 2 := by
    have h := spinInner_adjoint R (w n) (w (n + 1))
    rw [← hL, ← hs n, hR', spinInner_smul_right, spinInner_self, spinInner_self] at h
    apply ofReal_injective
    push_cast
    simpa only [ofReal_pow] using h
  have hTerm : ∃ n : ℕ, w (n + 1) = 0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * μ)
    have he : w n = 0 := by
      by_contra! hne
      have hp := spinNorm_pos hne
      have hc : ((n : ℝ) + 1) * (2 * μ - (n : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hn)
      have hn' := mul_neg_of_neg_of_pos hc (pow_pos hp 2)
      rw [← hNorm n] at hn'
      exact (not_lt_of_ge (sq_nonneg _)) hn'
    exact ⟨n, by rw [hs, he, Matrix.mulVec_zero]⟩
  let N := Nat.find hTerm
  have hZero : w (N + 1) = 0 := Nat.find_spec hTerm
  have hNonzero (n : ℕ) (hn : n ≤ N) : w n ≠ 0 := by
    rcases n with _ | n
    · simpa only [hw0] using hv
    · intro he
      have hn' : N ≤ n := Nat.find_min' hTerm he
      omega
  have hC := hR' N
  rw [hZero, Matrix.mulVec_zero] at hC
  have hProd := (smul_eq_zero.mp hC.symm).resolve_right (hNonzero N le_rfl)
  have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
  have hμ : 2 * (μ : ℂ) = (N : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hN)
  have hμ' : (μ : ℂ) = (N : ℂ) / 2 := by linear_combination hμ / 2
  have hμR : 2 * μ = (N : ℝ) := by exact_mod_cast hμ
  refine ⟨N, w, fun n => (hs n).symm, hNonzero, hZero, hvR, ?_, ?_, ?_⟩
  · intro n
    rw [hR', hμ]
  · intro n
    rw [hZ', hμ']
  · intro n
    rw [hNorm, hμR]


/-- Vectors with distinct eigenweights are orthogonal. -/
private theorem spinInner_eq_zero_of_eigenweights {d : ℕ} {Z : SpinMat d}
    (hZ : Z.IsHermitian) {u v : SpinVec d} {a b : ℂ} (ha : star a = a) (hne : a ≠ b)
    (hu : Z.mulVec u = a • u) (hv : Z.mulVec v = b • v) : spinInner u v = 0 := by
  have h := spinInner_adjoint Z u v
  rw [hZ.eq, hu, hv, spinInner_smul_left, spinInner_smul_right, ha] at h
  have h' : (a - b) * spinInner u v = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)

/-- Normalize a nonzero vector using its Euclidean norm. -/
private def normalizedSpinVector {d : ℕ} (u : SpinVec d) : SpinVec d :=
  ofReal (spinNorm u)⁻¹ • u

/-- A normalized nonzero spin vector has self-pairing one. -/
private theorem spinInner_normalized_self {d : ℕ} {u : SpinVec d} (hu : u ≠ 0) :
    spinInner (normalizedSpinVector u) (normalizedSpinVector u) = 1 := by
  rw [normalizedSpinVector, spinInner_smul_left, spinInner_smul_right, spinInner_self,
    Complex.star_def, Complex.conj_ofReal, ofReal_inv, ofReal_pow]
  field_simp [ofReal_ne_zero.mpr (spinNorm_pos hu).ne']

/-- Multiplying by the norm recovers the original spin vector. -/
private theorem normalizedSpinVector_mul_norm {d : ℕ} {u : SpinVec d} (hu : u ≠ 0) :
    (spinNorm u : ℂ) • normalizedSpinVector u = u := by
  rw [normalizedSpinVector, smul_smul, ofReal_inv,
    mul_inv_cancel₀ (ofReal_ne_zero.mpr (spinNorm_pos hu).ne'), one_smul]

/-- Normalization replaces the raising coefficient by its positive square root. -/
private theorem spinRaising_normalized {d : ℕ} {R : SpinMat d} {u v : SpinVec d} {a : ℝ}
    (ha : 0 < a) (hu : u ≠ 0) (hN : spinNorm v ^ 2 = a * spinNorm u ^ 2)
    (hR : R.mulVec v = (a : ℂ) • u) :
    R.mulVec (normalizedSpinVector v) = (Real.sqrt a : ℂ) • normalizedSpinVector u := by
  have he : spinNorm v = Real.sqrt a * spinNorm u := by
    calc
      _ = Real.sqrt (spinNorm v ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [hN, Real.sqrt_mul ha.le,
        Real.sqrt_sq (show 0 ≤ spinNorm u from norm_nonneg _)]
  have hc : (spinNorm v)⁻¹ * a = Real.sqrt a * (spinNorm u)⁻¹ := by
    rw [he]
    field_simp [(spinNorm_pos hu).ne', (Real.sqrt_pos.mpr ha).ne']
    nlinarith [Real.sq_sqrt ha.le]
  simp only [normalizedSpinVector, Matrix.mulVec_smul, hR, smul_smul, ← ofReal_mul, hc]

/-- Recovery of Cartesian spin matrices from the two ladder matrices. -/
private theorem spin_cartesian_of_ladders {d : ℕ} {X Y R L : SpinMat d}
    (hR : R = X + I • Y) (hL : L = X - I • Y) :
    X = (2 : ℂ)⁻¹ • (R + L) ∧ Y = (-(I / 2)) • (R - L) := by
  have hsum : R + L = (2 : ℂ) • X := by rw [hR, hL, two_smul]; abel
  have hsub : R - L = (2 * I) • Y := by rw [hR, hL]; module
  constructor
  · rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  · rw [hsub, smul_smul, show -(I / 2) * (2 * I) = 1 by linear_combination -I_mul_I, one_smul]

/-- The span of the nonzero ladder is invariant, and irreducibility makes it full. -/
private theorem spinLadder_span_eq_top {d N : ℕ} (A : Fin 3 → SpinMat d)
    (hirr : ∀ W : Submodule ℂ (SpinVec d),
      (∀ k, ∀ v ∈ W, (A k).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    {R L : SpinMat d} (hR : R = A 0 + I • A 1) (hL : L = A 0 - I • A 1)
    (w : ℕ → SpinVec d) (h0 : w 0 ≠ 0) (hEnd : w (N + 1) = 0)
    (hR0 : R.mulVec (w 0) = 0)
    (hRs : ∀ n : ℕ, R.mulVec (w (n + 1)) = (((n : ℂ) + 1) * ((N : ℂ) - n)) • w n)
    (hLs : ∀ n, L.mulVec (w n) = w (n + 1))
    (hZs : ∀ n : ℕ, (A 2).mulVec (w n) = ((N : ℂ) / 2 - n) • w n) :
    Submodule.span ℂ (Set.range fun i : Fin (N + 1) => w i.val) = ⊤ := by
  let W := Submodule.span ℂ (Set.range fun i : Fin (N + 1) => w i.val)
  have hw (n : ℕ) (hn : n ≤ N) : w n ∈ W :=
    Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩
  have hF (K : SpinMat d) (hK : ∀ i : Fin (N + 1), K.mulVec (w i.val) ∈ W) :
      ∀ v ∈ W, K.mulVec v ∈ W := by
    have H : W ≤ Submodule.comap K.mulVecLin W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hK i
    exact fun v hv => H hv
  have hR' : ∀ v ∈ W, R.mulVec v ∈ W := by
    apply hF
    rintro ⟨i, hi⟩
    rcases i with _ | i
    · rw [hR0]
      exact W.zero_mem
    · rw [hRs i]
      exact W.smul_mem _ (hw i (by omega))
  have hL' : ∀ v ∈ W, L.mulVec v ∈ W := by
    apply hF
    intro i
    rw [hLs]
    by_cases h : i.val = N
    · rw [h, hEnd]
      exact W.zero_mem
    · exact hw _ (by have := i.isLt; omega)
  have hZ' : ∀ v ∈ W, (A 2).mulVec v ∈ W := by
    apply hF
    intro i
    rw [hZs]
    exact W.smul_mem _ (hw _ (Nat.le_of_lt_succ i.isLt))
  obtain ⟨hX, hY⟩ := spin_cartesian_of_ladders hR hL
  have hAll (i : Fin 3) (v : SpinVec d) (hv : v ∈ W) : (A i).mulVec v ∈ W := by
    fin_cases i
    · change (A 0).mulVec v ∈ W
      rw [hX, Matrix.smul_mulVec, Matrix.add_mulVec]
      exact W.smul_mem _ (W.add_mem (hR' v hv) (hL' v hv))
    · change (A 1).mulVec v ∈ W
      rw [hY, Matrix.smul_mulVec, Matrix.sub_mulVec]
      exact W.smul_mem _ (W.sub_mem (hR' v hv) (hL' v hv))
    · exact hZ' v hv
  rcases hirr W hAll with h | h
  · have hh := hw 0 (Nat.zero_le _)
    rw [h, Submodule.mem_bot] at hh
    exact (h0 hh).elim
  · exact h

/-- The normalized weight vectors have the Kronecker delta pairing. -/
private theorem normalized_spin_pairing {d N : ℕ} {Z : SpinMat d} (hZ : Z.IsHermitian)
    {w : ℕ → SpinVec d} (hn : ∀ n ≤ N, w n ≠ 0)
    (hz : ∀ n : ℕ, Z.mulVec (w n) = ((N : ℂ) / 2 - n) • w n) (i j : Fin (N + 1)) :
    spinInner (normalizedSpinVector (w i.val)) (normalizedSpinVector (w j.val)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simpa using spinInner_normalized_self (hn i.val (Nat.le_of_lt_succ i.isLt))
  · rw [ite_eq_right h]
    have he : (N : ℂ) / 2 - (i.val : ℂ) ≠ (N : ℂ) / 2 - (j.val : ℂ) := by
      intro he
      apply h
      apply Fin.ext
      have he' : (i.val : ℂ) = (j.val : ℂ) := by linear_combination -he
      exact_mod_cast he'
    have hs : star ((N : ℂ) / 2 - (i.val : ℂ)) = (N : ℂ) / 2 - (i.val : ℂ) := by
      simp
    have hz0 := spinInner_eq_zero_of_eigenweights hZ hs he (hz i.val) (hz j.val)
    rw [normalizedSpinVector, normalizedSpinVector, spinInner_smul_left, spinInner_smul_right,
      hz0, mul_zero, mul_zero]

/-- The matrix with the specified magnetic basis vectors as columns. -/
private def spinColumns {d n : ℕ} (u : Fin n → SpinVec d) : Matrix (Fin d) (Fin n) ℂ :=
  Matrix.of fun i j => u j i

/-- Gram matrix entries of the column matrix are spin pairings. -/
private theorem spinColumns_gram_apply {d n : ℕ} (u : Fin n → SpinVec d) (i j : Fin n) :
    ((spinColumns u).conjTranspose * spinColumns u) i j = spinInner (u i) (u j) := rfl

/-- Entries after conjugation by the column matrix are pairings with the matrix action. -/
private theorem spinColumns_conj_apply {d n : ℕ} (u : Fin n → SpinVec d) (M : SpinMat d)
    (i j : Fin n) :
    ((spinColumns u).conjTranspose * M * spinColumns u) i j =
      spinInner (u i) (M.mulVec (u j)) := by
  rw [Matrix.mul_assoc]
  rfl

/-- The spin column matrix realizes the prescribed raising operator. -/
private theorem spinColumns_represents_raising {d N : ℕ} {R : SpinMat d} (w : ℕ → SpinVec d)
    (hW : ∀ n ≤ N, w n ≠ 0) (hR0 : R.mulVec (w 0) = 0)
    (hRs : ∀ n : ℕ, R.mulVec (w (n + 1)) = (((n : ℂ) + 1) * ((N : ℂ) - n)) • w n)
    (hNorm : ∀ n : ℕ, spinNorm (w (n + 1)) ^ 2 =
      (((n : ℝ) + 1) * ((N : ℝ) - n)) * spinNorm (w n) ^ 2)
    (hp : ∀ i j : Fin (N + 1),
      spinInner (normalizedSpinVector (w i.val)) (normalizedSpinVector (w j.val)) =
        if i = j then 1 else 0) :
    let V := spinColumns (fun i : Fin (N + 1) => normalizedSpinVector (w i.val))
    V.conjTranspose * R * V = spinRaising N := by
  dsimp only
  ext i j
  rw [spinColumns_conj_apply, spinRaising_def]
  by_cases hjz : j.val = 0
  · have hh : R.mulVec (normalizedSpinVector (w j.val)) = 0 := by
      rw [hjz, normalizedSpinVector, Matrix.mulVec_smul, hR0, smul_zero]
    rw [hh, hjz]
    simp [spinInner]
  · let n := j.val - 1
    let k : Fin (N + 1) := ⟨n, by have := j.isLt; dsimp [n]; omega⟩
    have he : n + 1 = j.val := by dsimp [n]; omega
    have hn : n < N := by have := j.isLt; omega
    let a := ((n : ℝ) + 1) * ((N : ℝ) - n)
    have ha : 0 < a := mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hn))
    have hR : R.mulVec (w (n + 1)) = (a : ℂ) • w n := by
      simpa only [a, ofReal_mul, ofReal_add, ofReal_sub, ofReal_natCast, ofReal_one] using hRs n
    have hStep := spinRaising_normalized ha (hW n hn.le) (hNorm n) hR
    rw [he] at hStep
    have hStep' : R.mulVec (normalizedSpinVector (w j.val)) =
        (Real.sqrt a : ℂ) • normalizedSpinVector (w k.val) := hStep
    rw [hStep', spinInner_smul_right, hp]
    have ha' : a = (j.val : ℝ) * ((N : ℝ) + 1 - (j.val : ℝ)) := by
      dsimp only [a, n]
      rw [Nat.cast_sub (show 1 ≤ j.val by omega), Nat.cast_one]
      ring
    rw [ha']
    by_cases h : i = k
    · have h' : k.val + 1 = j.val := he
      simp [h, h']
    · have h' : i.val + 1 ≠ j.val := fun h' => h (Fin.ext (by change i.val = n; omega))
      simp [h, h']

/-- The spin column matrix realizes the prescribed axial spin operator. -/
private theorem spinColumns_represents_Z {d N : ℕ} {Z : SpinMat d} (w : ℕ → SpinVec d)
    (hz : ∀ n : ℕ, Z.mulVec (w n) = ((N : ℂ) / 2 - n) • w n)
    (hp : ∀ i j : Fin (N + 1),
      spinInner (normalizedSpinVector (w i.val)) (normalizedSpinVector (w j.val)) =
        if i = j then 1 else 0) :
    let V := spinColumns (fun i : Fin (N + 1) => normalizedSpinVector (w i.val))
    V.conjTranspose * Z * V = spinZ N := by
  dsimp only
  ext i j
  rw [spinColumns_conj_apply, spinZ_def]
  have hZ : Z.mulVec (normalizedSpinVector (w j.val)) =
      ((N : ℂ) / 2 - (j.val : ℂ)) • normalizedSpinVector (w j.val) := by
    simp only [normalizedSpinVector, Matrix.mulVec_smul, hz, smul_smul]
    rw [mul_comm]
  rw [hZ, spinInner_smul_right, hp]
  by_cases he : i = j <;> simp [he]

/-- An irreducible nonzero Hermitian angular-momentum triple is unitarily equivalent
to one of the spin matrices. Invariance is required for all three components,
Rao–Lakshminarayanan (5.36)–(5.72). -/
theorem exists_unitary_spin_basis (d : ℕ) (hd : 0 < d)
    (A : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ k, (A k).IsHermitian)
    (hcomm : A 0 * A 1 - A 1 * A 0 = I • A 2 ∧
      A 1 * A 2 - A 2 * A 1 = I • A 0 ∧ A 2 * A 0 - A 0 * A 2 = I • A 1)
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ k, ∀ v ∈ W, (A k).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ N : ℕ, ∃ e : Fin d ≃ Fin (N + 1), ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U.conjTranspose * U = 1 ∧ ∀ k,
        Matrix.reindex e e (U.conjTranspose * A k * U) = spinComponent N k := by
  classical
  let R := A 0 + I • A 1
  let L := A 0 - I • A 1
  let Z := A 2
  obtain ⟨hZR, hZL, hRL⟩ := spin_ladder_commutators (A 0) (A 1) (A 2) hcomm.1 hcomm.2.1 hcomm.2.2
  have hAdj : L = R.conjTranspose := by
    simp [L, R, Matrix.conjTranspose_smul, (hA 0).eq, (hA 1).eq, sub_eq_add_neg]
  obtain ⟨N, w, hLs, hW, hEnd, hR0, hRs, hZs, hNorm⟩ :=
    exists_finite_spin_ladder hd (hA 2) hAdj hZR hZL hRL
  let u := fun i : Fin (N + 1) => normalizedSpinVector (w i.val)
  have hp (i j : Fin (N + 1)) : spinInner (u i) (u j) = if i = j then 1 else 0 :=
    normalized_spin_pairing (hA 2) hW hZs i j
  have hSpan := spinLadder_span_eq_top A hirr (R := R) (L := L) rfl rfl w (hW 0 (Nat.zero_le _))
    hEnd hR0 hRs hLs hZs
  have hSpanU : Submodule.span ℂ (Set.range u) = ⊤ := by
    have hl : Submodule.span ℂ (Set.range fun i : Fin (N + 1) => w i.val) ≤
        Submodule.span ℂ (Set.range u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : u i ∈ Submodule.span ℂ (Set.range u) := Submodule.subset_span ⟨i, rfl⟩
      have he : (spinNorm (w i.val) : ℂ) • u i = w i.val :=
        normalizedSpinVector_mul_norm (hW i.val (Nat.le_of_lt_succ i.isLt))
      change w i.val ∈ Submodule.span ℂ (Set.range u)
      rw [← he]
      exact Submodule.smul_mem _ _ hi
    rw [hSpan] at hl
    exact top_unique hl
  have hOrtho : Orthonormal ℂ (fun i : Fin (N + 1) =>
      (WithLp.toLp 2 (u i) : EuclideanSpace ℂ (Fin d))) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact hp i j
  let C := EuclideanSpace.equiv (Fin d) ℂ
  have hLI : LinearIndependent ℂ u :=
    hOrtho.linearIndependent.map' C.toLinearMap (LinearMap.ker_eq_bot.mpr C.injective)
  let b : Module.Basis (Fin (N + 1)) ℂ (SpinVec d) := Module.Basis.mk hLI (by rw [hSpanU])
  have hCard : Fintype.card (Fin d) = Fintype.card (Fin (N + 1)) := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℂ)]
    exact Module.finrank_eq_card_basis b
  let e := Fintype.equivOfCardEq hCard
  let V := spinColumns u
  have hV : V.conjTranspose * V = 1 := by
    ext i j
    rw [spinColumns_gram_apply, Matrix.one_apply]
    exact hp i j
  have hVR : V.conjTranspose * R * V = spinRaising N :=
    spinColumns_represents_raising w hW hR0 hRs hNorm hp
  have hVL : V.conjTranspose * L * V = spinLowering N := by
    have he := congrArg Matrix.conjTranspose hVR
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hAdj,
      ← spinLowering_def, Matrix.mul_assoc] using he
  have hVZ : V.conjTranspose * Z * V = spinZ N := spinColumns_represents_Z w hZs hp
  obtain ⟨hX, hY⟩ := spin_cartesian_of_ladders (R := R) (L := L) rfl rfl
  have hVA (i : Fin 3) : V.conjTranspose * A i * V = spinComponent N i := by
    fin_cases i
    · change V.conjTranspose * A 0 * V = spinX N
      rw [hX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hVR, hVL, spinX_def]
    · change V.conjTranspose * A 1 * V = spinY N
      rw [hY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hVR, hVL, spinY_def]
    · exact hVZ
  let U := V.submatrix id e
  have hU (M : SpinMat d) : U.conjTranspose * M * U = (V.conjTranspose * M * V).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, U, id_eq]
  refine ⟨N, e, U, ?_, ?_⟩
  · have h := hU (1 : SpinMat d)
    rw [Matrix.mul_one, Matrix.mul_one, hV, Matrix.submatrix_one_equiv] at h
    exact h
  · intro i
    rw [hU, hVA, Matrix.reindex_apply, Matrix.submatrix_submatrix]
    simp

end DLMF.WignerSymbols
