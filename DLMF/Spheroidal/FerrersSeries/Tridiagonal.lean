/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import Mathlib.Data.Matrix.Mul
import DLMF.Spheroidal.FerrersSeries.Recurrences
import DLMF.Spheroidal.FerrersSeries.RecurrencesAndConvergence

/-!
# Tridiagonal truncations of the spheroidal recurrence

DLMF §§30.8(i), 30.16(i) and Falloon–Abbott–Wang, §3.1.2, equation (32), p. 5484, express
the Legendre coefficient recurrence as a tridiagonal eigenvalue equation. Starting at the
lowest Ferrers degree gives one matrix for each parity of `n - m`.

* `spheroidalTridiagonal`: the finite section of the recurrence matrix.
* `spheroidalTridiagonal_mulVec_coeff`: its residual on truncating the exact Ferrers
  coefficient vector is supported on the final row.
* `tendsto_spheroidalTridiagonal_last_residual`: that residual tends to zero as the
  section grows.
-/

public noncomputable section

open Filter
open scoped Topology

namespace DLMF.Spheroidal

/-- The `d × d` section of the Ferrers coefficient recurrence, starting at
`k = -⌊(n-m)/2⌋`. For `m ≤ n`, the parity of `n-m` specifies the section in DLMF §30.16(i). -/
@[expose]
def spheroidalTridiagonal (n m : ℕ) (γ2 : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    let k : ℤ := (i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)
    (if (j : ℕ) + 1 = i then spheroidalRecurrenceA n m γ2 k else 0) +
    (if (j : ℕ) = i then spheroidalRecurrenceB n m γ2 k else 0) +
    (if (j : ℕ) = (i : ℕ) + 1 then spheroidalRecurrenceC n m γ2 k else 0)

/-- The subdiagonal, diagonal and superdiagonal of the finite recurrence matrix. -/
theorem spheroidalTridiagonal_apply (n m : ℕ) (γ2 : ℝ) {d : ℕ} (i j : Fin d) :
    spheroidalTridiagonal n m γ2 d i j =
      let k : ℤ := (i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)
      (if (j : ℕ) + 1 = i then spheroidalRecurrenceA n m γ2 k else 0) +
      (if (j : ℕ) = i then spheroidalRecurrenceB n m γ2 k else 0) +
      (if (j : ℕ) = (i : ℕ) + 1 then spheroidalRecurrenceC n m γ2 k else 0) := rfl

/-- Degrees of the same parity use the same matrix at a fixed order and section size. -/
theorem spheroidalTridiagonal_eq_of_parity {n n' m : ℕ} (hmn : m ≤ n) (hmn' : m ≤ n')
    (hpar : (n - m) % 2 = (n' - m) % 2) (γ2 : ℝ) (d : ℕ) :
    spheroidalTridiagonal n m γ2 d = spheroidalTridiagonal n' m γ2 d := by
  ext i j
  let k : ℤ := (i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)
  let k' : ℤ := (i : ℕ) - (((n' - m) / 2 : ℕ) : ℤ)
  have hdegree : (n' : ℤ) = n + 2 * k - 2 * k' := by
    simp only [k, k']
    omega
  have hdegree' : (n' : ℝ) = n + 2 * (k : ℝ) - 2 * (k' : ℝ) := by
    exact_mod_cast hdegree
  have hA : spheroidalRecurrenceA n' m γ2 k' = spheroidalRecurrenceA n m γ2 k := by
    rw [spheroidalRecurrenceA_def, spheroidalRecurrenceA_def, hdegree']
    ring
  have hB : spheroidalRecurrenceB n' m γ2 k' = spheroidalRecurrenceB n m γ2 k := by
    rw [spheroidalRecurrenceB_def, spheroidalRecurrenceB_def, hdegree']
    ring
  have hC : spheroidalRecurrenceC n' m γ2 k' = spheroidalRecurrenceC n m γ2 k := by
    rw [spheroidalRecurrenceC_def, spheroidalRecurrenceC_def, hdegree']
    ring
  simp only [k, k'] at hA hB hC
  simp only [spheroidalTridiagonal_apply, hA, hB, hC]

/-- A row of the truncated recurrence acts on three consecutive entries, with the
predecessor of the first row and successor of the last row omitted. -/
theorem spheroidalTridiagonal_mulVec (n m : ℕ) (γ2 : ℝ) {d : ℕ} (u : ℕ → ℝ)
    (i : Fin d) :
    (spheroidalTridiagonal n m γ2 d).mulVec (fun j => u j) i =
      let k : ℤ := (i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)
      (if 0 < (i : ℕ) then spheroidalRecurrenceA n m γ2 k * u ((i : ℕ) - 1) else 0) +
      spheroidalRecurrenceB n m γ2 k * u i +
      (if (i : ℕ) + 1 < d then spheroidalRecurrenceC n m γ2 k * u ((i : ℕ) + 1) else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, spheroidalTridiagonal_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  have select (p : ℕ) (c : ℝ) :
      (∑ j : Fin d, if (j : ℕ) = p then c else 0) = if p < d then c else 0 := by
    by_cases hp : p < d
    · let j : Fin d := ⟨p, hp⟩
      have h (k : Fin d) : (k : ℕ) = p ↔ k = j := Fin.val_inj (a := k) (b := j)
      simp [h, hp]
    · have hne (j : Fin d) : (j : ℕ) ≠ p := by omega
      simp [hp, hne]
  have select_mul (p : ℕ) (c : ℝ) :
      (∑ j : Fin d, if (j : ℕ) = p then c * u j else 0) =
        if p < d then c * u p else 0 := by
    rw [← select p (c * u p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j : ℕ) = p <;> simp [h]
  have hd : (i : ℕ) < d := i.isLt
  by_cases hi : 0 < (i : ℕ)
  · have hprev (j : Fin d) : (j : ℕ) + 1 = i ↔ (j : ℕ) = (i : ℕ) - 1 := by omega
    rw [ite_eq_left hi]
    simp only [hprev, select_mul, hd, ite_true,
      show (i : ℕ) - 1 < d by omega]
  · have hprev (j : Fin d) : (j : ℕ) + 1 ≠ i := by omega
    simp only [hi, hprev, select_mul, hd, ite_false, ite_true, Finset.sum_const_zero]

/-- For the exact Ferrers coefficient vector, the finite matrix equation holds in all
rows except the final one. Its residual there is the negative of the omitted superdiagonal
term. This is the truncation in DLMF §30.16(i) and Falloon–Abbott–Wang (32), p. 5484. -/
@[dlmf 30.16.i]
theorem spheroidalTridiagonal_mulVec_coeff {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ)
    {d : ℕ} (i : Fin d) :
    let a (j : ℕ) := spheroidalCoeff n m γ2 ((j : ℤ) - (((n - m) / 2 : ℕ) : ℤ))
    (spheroidalTridiagonal n m γ2 d).mulVec (fun j => a j) i -
        spheroidalEigenvalue n m γ2 * a i =
      if (i : ℕ) + 1 = d then
        -spheroidalRecurrenceC n m γ2 ((i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)) * a d
      else 0 := by
  dsimp only
  rw [spheroidalTridiagonal_mulVec n m γ2
    (fun j => spheroidalCoeff n m γ2 ((j : ℤ) - (((n - m) / 2 : ℕ) : ℤ))) i]
  dsimp only
  let k : ℤ := (i : ℕ) - (((n - m) / 2 : ℕ) : ℤ)
  have hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k := by dsimp [k]; omega
  have h := spheroidalCoeff_recurrence_of_le hmn γ2 hk
  have hup : k + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) - (((n - m) / 2 : ℕ) : ℤ) := by
    dsimp [k]; omega
  have hd := i.isLt
  have lower :
      spheroidalRecurrenceA n m γ2 k *
        (if -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1 then spheroidalCoeff n m γ2 (k - 1) else 0) =
      if 0 < (i : ℕ) then spheroidalRecurrenceA n m γ2 k *
        spheroidalCoeff n m γ2 ((((i : ℕ) - 1 : ℕ) : ℤ) - (((n - m) / 2 : ℕ) : ℤ))
      else 0 := by
    by_cases hi : 0 < (i : ℕ)
    · have hp : -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1 := by dsimp [k]; omega
      have he : k - 1 = ((((i : ℕ) - 1 : ℕ) : ℤ) - (((n - m) / 2 : ℕ) : ℤ)) := by
        dsimp [k]; omega
      rw [ite_eq_left hp, ite_eq_left hi, he]
    · have hp : ¬ -(((n - m) / 2 : ℕ) : ℤ) ≤ k - 1 := by dsimp [k]; omega
      rw [ite_eq_right hp, ite_eq_right hi, mul_zero]
  rw [lower, hup] at h
  by_cases ht : (i : ℕ) + 1 < d
  · rw [ite_eq_left ht, ite_eq_right (by omega : (i : ℕ) + 1 ≠ d)]
    simp only [k] at h
    linear_combination h
  · have he : (i : ℕ) + 1 = d := by omega
    rw [ite_eq_right ht, ite_eq_left he]
    rw [he] at h
    simp only [k] at h
    linear_combination h

/-- The last-row residual of the section of size `d + 1` tends to zero as `d → ∞`,
by absolute summability of the exact Ferrers coefficients and boundedness of the
superdiagonal. -/
theorem tendsto_spheroidalTridiagonal_last_residual {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    Tendsto (fun d : ℕ =>
      let a (j : ℕ) := spheroidalCoeff n m γ2 ((j : ℤ) - (((n - m) / 2 : ℕ) : ℤ))
      (spheroidalTridiagonal n m γ2 (d + 1)).mulVec (fun j => a j) (Fin.last d) -
        spheroidalEigenvalue n m γ2 * a d) atTop (𝓝 0) := by
  have hlim := (summable_abs_spheroidalCoeff hmn γ2).tendsto_atTop_zero
  have hsucc := hlim.comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hsucc.const_mul |γ2|)
  filter_upwards [eventually_ge_atTop ((n - m) / 2 + 1)] with d hd
  have h := spheroidalTridiagonal_mulVec_coeff hmn γ2 (Fin.last d)
  simp only [Fin.val_last, ite_true] at h
  rw [Real.norm_eq_abs, h, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (spheroidalRec_bounds hmn γ2 (by omega)).2.1 (abs_nonneg _)

end DLMF.Spheroidal
