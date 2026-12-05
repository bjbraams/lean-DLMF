/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Determinant identities for Wronskian and Hankel determinants

General determinant identities used for the Wronskian forms of the rational and Airy solutions
of `PII` (DLMF 32.8.9, 32.10.8).

## Main results

* `sum_det_updateCol_eq_sum_det_updateRow`: summing the column replacements of a determinant
  equals summing the row replacements (both are `tr (adj M · N)`).
* `derivation_prod`, `derivation_det`: the Leibniz rule for a derivation of a finite product
  and of a determinant.
* `det_mul_det_toBlocks₂₂_adjugate`, `det_toBlocks₂₂_adjugate`: Jacobi's identity for a corner
  block of the adjugate and the Desnanot–Jacobi identity.
* `succAbove_natAdd_one_val`, `succAbove_natAdd_zero_val`: the indices left after removing one
  of the last two indices of `Fin (n + 2)`.
-/

public section

namespace DLMF.Painleve

open Matrix

/-- The sum over `j` of the determinants with column `j` replaced by column `j` of `N` equals the
sum over `i` of the determinants with row `i` replaced by row `i` of `N` (both are
`tr (adj M · N)`). -/
theorem sum_det_updateCol_eq_sum_det_updateRow {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M N : Matrix ι ι R) :
    ∑ j, (M.updateCol j fun i => N i j).det = ∑ i, (M.updateRow i (N i)).det := by
  simp_rw [← cramer_apply, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, mulVec,
    dotProduct, ← adjugate_transpose, transpose_apply]
  exact Finset.sum_comm

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Leibniz rule for a finite product: `D (∏ᵢ fᵢ)` is the sum over `k` of the products in
which the factor `f k` is replaced by `D (f k)`. -/
theorem derivation_prod (D : Derivation R A A) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ k ∈ s, ∏ i ∈ s, Function.update f k (D (f k)) i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, Finset.prod_insert ha,
      Finset.smul_sum, Finset.prod_congr rfl fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ f]
    simp only [Function.update_self, smul_eq_mul]
    rw [add_comm, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.prod_insert ha, Function.update_of_ne (ne_of_mem_of_not_mem hk ha).symm]

/-- A derivation of a determinant is the sum of the determinants with one column
differentiated. -/
theorem derivation_det (D : Derivation R A A) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n A) :
    D M.det = ∑ k, (M.updateCol k fun i => D (M i k)).det := by
  simp only [det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Units.smul_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.update_apply, updateCol_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- Jacobi's identity for the adjugate, multiplied by `det M`:
`det M · det (adj M)₂₂ = (det M)^{|p|} · det M₁₁`. -/
theorem det_mul_det_toBlocks₂₂_adjugate (M : Matrix (m ⊕ p) (m ⊕ p) R) :
    M.det * (adjugate M).toBlocks₂₂.det = M.det ^ Fintype.card p * M.toBlocks₁₁.det := by
  set N := adjugate M
  have hMN : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ =
      fromBlocks (M.det • 1) 0 0 (M.det • 1) := by
    rw [fromBlocks_toBlocks, fromBlocks_toBlocks, mul_adjugate, ← fromBlocks_one, fromBlocks_smul]
    simp only [smul_zero]
  rw [fromBlocks_multiply] at hMN
  obtain ⟨-, h12, -, h22⟩ := fromBlocks_inj.mp hMN
  have hX : M * fromBlocks 1 N.toBlocks₁₂ 0 N.toBlocks₂₂ =
      fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ (M.det • 1) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_multiply, h12, h22]
    simp
  have := congrArg det hX
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂, det_smul,
    det_one, mul_one] at this
  rw [this, mul_comm]

/-- The Desnanot–Jacobi identity: for a `2 × 2` corner block of the adjugate,
`det (adj M)₂₂ = det M · det M₁₁`. It is proved for the generic matrix, whose determinant is
not a zero divisor, and specialised. -/
theorem det_toBlocks₂₂_adjugate (M : Matrix (m ⊕ p) (m ⊕ p) R) (hp : Fintype.card p = 2) :
    (adjugate M).toBlocks₂₂.det = M.det * M.toBlocks₁₁.det := by
  let A' := mvPolynomialX (m ⊕ p) (m ⊕ p) ℤ
  let f := MvPolynomial.aeval (R := ℤ) fun q : (m ⊕ p) × (m ⊕ p) => M q.1 q.2
  have hb : ∀ N : Matrix (m ⊕ p) (m ⊕ p) (MvPolynomial ((m ⊕ p) × (m ⊕ p)) ℤ),
      (f.mapMatrix N).toBlocks₂₂ = f.mapMatrix N.toBlocks₂₂ := fun N => rfl
  have hb1 : ∀ N : Matrix (m ⊕ p) (m ⊕ p) (MvPolynomial ((m ⊕ p) × (m ⊕ p)) ℤ),
      (f.mapMatrix N).toBlocks₁₁ = f.mapMatrix N.toBlocks₁₁ := fun N => rfl
  suffices h : (adjugate A').toBlocks₂₂.det = A'.det * A'.toBlocks₁₁.det by
    rw [← mvPolynomialX_mapMatrix_aeval ℤ M, ← AlgHom.map_adjugate, hb, hb1, ← AlgHom.map_det,
      ← AlgHom.map_det, ← AlgHom.map_det, h, map_mul]
  apply mul_left_cancel₀ (det_mvPolynomialX_ne_zero (m ⊕ p) ℤ)
  rw [det_mul_det_toBlocks₂₂_adjugate, hp]
  ring

/-- Removing the last index `n + 1` of `Fin (n + 2)` leaves the values `0, …, n`. -/
theorem succAbove_natAdd_one_val {n : ℕ} (a : Fin (n + 1)) :
    ((Fin.natAdd n (1 : Fin 2)).succAbove a : ℕ) = a := by
  have : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := Fin.ext (by simp)
  rw [this, Fin.succAbove_last, Fin.val_castSucc]

/-- Removing the index `n` of `Fin (n + 2)` leaves the values `0, …, n - 1, n + 1`. -/
theorem succAbove_natAdd_zero_val {n : ℕ} (a : Fin (n + 1)) :
    ((Fin.natAdd n (0 : Fin 2)).succAbove a : ℕ) =
      Function.update (fun j : Fin (n + 1) => (j : ℕ)) (Fin.last n) (n + 1) a := by
  rw [Function.update_apply]
  rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)]
    simp [(Fin.castSucc_lt_last b).ne]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)]
    simp

end DLMF.Painleve
