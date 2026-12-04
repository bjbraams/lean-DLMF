/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Formal matrix resolvents and vertex deletion

Andrews, Askey and Roy, *Special Functions*, §5.8, pp. 266–269.
A finite weighted adjacency matrix may have arbitrary commutative-ring entries.
The statements are formal: every coefficient is a finite walk sum.
-/

public noncomputable section

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The formal sum of matrix powers, entry by entry. Andrews–Askey–Roy,
*Special Functions*, §5.8. -/
@[expose] def powerSeriesResolvent (A : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  fun i j => PowerSeries.mk fun k => (A ^ k) i j

/-- Every resolvent coefficient is the corresponding matrix-power entry. -/
@[simp] theorem coeff_powerSeriesResolvent (A : Matrix ι ι R) (i j : ι) (k : ℕ) :
    (powerSeriesResolvent A i j).coeff k = (A ^ k) i j := by
  simp [powerSeriesResolvent]

/-- The generating series of weighted walks is the two-sided inverse of `I - tA`.
Andrews–Askey–Roy, *Special Functions*, §5.8, pp. 266–269.
-/
theorem mul_powerSeriesResolvent (A : Matrix ι ι R) :
    (1 - (PowerSeries.X : PowerSeries R) • A.map (fun r => PowerSeries.C r)) *
        powerSeriesResolvent A = 1 ∧
      powerSeriesResolvent A *
        (1 - (PowerSeries.X : PowerSeries R) • A.map (fun r => PowerSeries.C r)) = 1 := by
  constructor
  · ext i j k
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, Matrix.mul_apply]
    rcases k with _ | k
    · simp [Matrix.one_apply]
    · simp [PowerSeries.coeff_succ_X_mul, map_sum, PowerSeries.coeff_C_mul, pow_succ',
        Matrix.mul_apply, Matrix.one_apply, apply_ite (PowerSeries.coeff (k + 1)),
        PowerSeries.coeff_one]
  · ext i j k
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, Matrix.mul_apply]
    rcases k with _ | k
    · simp [Matrix.one_apply]
    · simp [PowerSeries.coeff_succ_X_mul, map_sum, PowerSeries.coeff_mul_C, pow_succ,
        Matrix.mul_apply, Matrix.one_apply, apply_ite (PowerSeries.coeff (k + 1)),
        PowerSeries.coeff_one]

/-- A diagonal entry of the adjugate is the principal minor obtained by deleting that row and
column. -/
theorem adjugate_apply_self_eq_det_submatrix {S : Type*} [CommRing S] (M : Matrix ι ι S)
    (i : ι) :
    M.adjugate i i = (M.submatrix (fun j : {j : ι // j ≠ i} => j.val)
      (fun j : {j : ι // j ≠ i} => j.val)).det := by
  let e := Equiv.sumCompl (· = i)
  have hblk : (M.updateRow i (Pi.single i 1)).submatrix e e =
      fromBlocks 1 0 (M.submatrix (↑) (↑)) (M.submatrix (fun j : {j : ι // j ≠ i} => j.val)
        (fun j : {j : ι // j ≠ i} => j.val)) := by
    ext (⟨x, rfl⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
    · simp [e, updateRow_apply, hy.symm]
    · simp [e, updateRow_apply, hy]
    · simp [e, updateRow_apply, hx]
    · simp [e, updateRow_apply, hx]
  rw [adjugate_apply, ← det_submatrix_equiv_self e, hblk, det_fromBlocks_zero₁₂, det_one,
    one_mul]

/-- Deleting a vertex gives the diagonal formal resolvent as a determinant quotient,
written without division. Andrews–Askey–Roy, *Special Functions*, §5.8, pp. 266–269.
The denominator has constant coefficient one. -/
theorem powerSeriesResolvent_diagonal_mul_det (A : Matrix ι ι R) (i : ι) :
    powerSeriesResolvent A i i *
        (1 - (PowerSeries.X : PowerSeries R) • A.map (fun r => PowerSeries.C r)).det =
      ((1 - (PowerSeries.X : PowerSeries R) • A.map (fun r => PowerSeries.C r)).submatrix
        (fun j : {j : ι // j ≠ i} => j.val) (fun j : {j : ι // j ≠ i} => j.val)).det := by
  set M := 1 - (PowerSeries.X : PowerSeries R) • A.map (fun r => PowerSeries.C r)
  have hadj : M.adjugate = M.det • powerSeriesResolvent A := by
    calc M.adjugate = (powerSeriesResolvent A * M) * M.adjugate := by
          rw [(mul_powerSeriesResolvent A).2, Matrix.one_mul]
      _ = M.det • powerSeriesResolvent A := by
          rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h := congrFun (congrFun hadj i) i
  rw [adjugate_apply_self_eq_det_submatrix, Matrix.smul_apply, smul_eq_mul] at h
  rw [h, mul_comm]

end Matrix
