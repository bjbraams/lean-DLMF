module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.TraceSum.ModeFamily
import all DLMF.Mathieu.TraceSum.ModeOverlap
import all DLMF.Mathieu.TraceSum.ModeRecurrence
import all DLMF.Mathieu.TraceSum.Summability
import all DLMF.Mathieu.TraceSum.TridiagonalTrace

/-!
# Trace sums of the Mathieu characteristic values

For each parity and sine or cosine family we sum the differences between characteristic values
and squared frequencies. The tridiagonal trace estimate makes the residual partial sums tend to
zero. The resulting trace is zero for even frequencies, `q` for odd cosines and `-q` for odd
sines.
-/

noncomputable section

open Filter Finset
open scoped Topology Real

namespace DLMF.Mathieu

/-- The absolute signed mode index equals its nonnegative frequency. -/
private theorem abs_cast_traceModeIndex (sine odd : Bool) (k : ℕ) :
    |(traceModeIndex sine odd k : ℝ)| = (traceFrequency sine odd k : ℝ) := by
  cases sine <;> simp [traceModeIndex]

/-- The differences between characteristic values and squared frequencies are summable. -/
private theorem summable_traceEigenvalue_sub_square (sine odd : Bool) (q : ℝ) :
    Summable (fun k => traceEigenvalue sine odd q k - traceSquare sine odd k) := by
  let C := |q| ^ 2 * (80 * |q| + 48)
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have H := (Real.summable_nat_pow_inv (p := 2).mpr (by decide)).mul_left C
  have H' : Summable (fun k : ℕ => C / (k : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv] using H
  apply H'.of_norm_bounded_eventually_nat
  have hev : ∀ᶠ k : ℕ in atTop, max 5 (8 * |q| + 2) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev] with k hk
  have hkf : (k : ℝ) ≤ (traceFrequency sine odd k : ℝ) := by
    exact_mod_cast (show k ≤ traceFrequency sine odd k by unfold traceFrequency; omega)
  rw [Real.norm_eq_abs, traceSquare_eq]
  have H := abs_sub_sq_periodicMathieuEigenvalue_le (q := q) (n := traceModeIndex sine odd k)
    (by rw [abs_cast_traceModeIndex]; exact hk.trans_le hkf)
  apply H.trans
  rw [abs_cast_traceModeIndex]
  have hk₀ : 0 < (k : ℝ) := by linarith [le_max_left (5 : ℝ) (8 * |q| + 2)]
  exact div_le_div_of_nonneg_left hc (sq_pos_of_pos hk₀)
    (pow_le_pow_left₀ hk₀.le hkf 2)

/-- The diagonal bias sums to zero for even frequencies and to the parity sign for odd ones. -/
private theorem hasSum_traceBias (sine odd : Bool) :
    HasSum (traceBias sine odd) (if odd then if sine then -1 else 1 else 0) := by
  cases odd
  · exact hasSum_zero.congr_fun (fun k => by simp [traceBias])
  · exact (hasSum_ite_eq (0 : ℕ) (if sine then (-1 : ℝ) else 1)).congr_fun
      (fun k => by simp [traceBias])

/-- The adjusted gap between successive squared frequencies tends to infinity. -/
private theorem traceGap_tendsto_atTop (sine odd : Bool) (q : ℝ) :
    Tendsto (fun n => traceSquare sine odd (n + 1) - traceSquare sine odd n - 10 * |q|) atTop
      atTop := by
  let s := if odd then (1 : ℕ) else if sine then 2 else 0
  have he (n : ℕ) : traceSquare sine odd (n + 1) - traceSquare sine odd n - 10 * |q| =
      8 * (n : ℝ) + (4 * (s : ℝ) + 4 - 10 * |q|) := by
    change (↑(2 * (n + 1) + s) : ℝ) ^ 2 - (↑(2 * n + s) : ℝ) ^ 2 - 10 * |q| = _
    push_cast
    ring
  simp_rw [he]
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 8))

/-- The difference of the partial diagonal and eigenvalue sums tends to zero. -/
private theorem tendsto_sum_traceEigenvalue_sub_diagonal (sine odd : Bool) (q : ℝ) :
    Tendsto (fun N => ∑ j ∈ range (N + 1),
      ((traceSquare sine odd j + q * traceBias sine odd j) - traceEigenvalue sine odd q j))
      atTop (𝓝 0) := by
  let D := traceSquare sine odd
  let d (j : ℕ) := D j + q * traceBias sine odd j
  let b (j : ℕ) := q * traceLink sine odd j
  let a := traceEigenvalue sine odd q
  let x := traceOverlap sine odd q
  let g (N : ℕ) := D (N + 1) - D N - 10 * |q|
  have h : TridiagonalSpectralData D d b a x :=
    ⟨monotone_traceSquare sine odd, (strictMono_traceEigenvalue sine odd q).monotone,
      hasSum_traceOverlap_row_sq sine odd q, hasSum_traceOverlap_column_mul sine odd q,
      traceOverlap_recurrence sine odd q⟩
  have hd (j : ℕ) : |d j - D j| ≤ |q| := by
    change |D j + q * traceBias sine odd j - D j| ≤ |q|
    rw [add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_traceBias_le sine odd j)
  have hb (j : ℕ) : |b j| ≤ 2 * |q| := by
    change |q * traceLink sine odd j| ≤ 2 * |q|
    rw [abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_traceLink_le sine odd j) (abs_nonneg _)
  have hg : Tendsto g atTop atTop := traceGap_tendsto_atTop sine odd q
  change Tendsto (fun N => ∑ j ∈ range (N + 1), (d j - a j)) atTop (𝓝 0)
  simp_rw [sum_sub_distrib]
  have hZ : Tendsto (fun n => (2 * |q|) ^ 2 / g n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  refine squeeze_zero' (Eventually.of_forall (tridiagonalTrace_difference_nonneg h)) ?_ hZ
  filter_upwards [hg.eventually_gt_atTop 0] with N hN
  have he : D (N + 1) - D N - 2 * |q| - 4 * (2 * |q|) = g N := by
    dsimp only [g]; ring
  have H := tridiagonalTrace_difference_le h (C := |q|) (M := 2 * |q|) (by positivity)
    hd hb N (he.symm ▸ hN)
  rwa [he] at H

/-- The trace shift is zero for even frequencies, `q` for odd cosines and `-q` for odd sines. -/
private theorem hasSum_traceEigenvalue_sub_square (sine odd : Bool) (q : ℝ) :
    HasSum (fun j => traceEigenvalue sine odd q j - traceSquare sine odd j)
      (q * (if odd then if sine then -1 else 1 else 0)) := by
  let a := traceEigenvalue sine odd q
  let d (j : ℕ) := traceSquare sine odd j + q * traceBias sine odd j
  have hB := (hasSum_traceBias sine odd).mul_left q
  have H : Summable (fun j => d j - a j) := by
    refine (hB.summable.sub (summable_traceEigenvalue_sub_square sine odd q)).congr ?_
    intro j
    dsimp only [d, a]
    ring
  have hT := H.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hs : (∑' j, (d j - a j)) = 0 := tendsto_nhds_unique hT
    (tendsto_sum_traceEigenvalue_sub_diagonal sine odd q)
  have he := hs ▸ H.hasSum
  rw [← sub_zero (q * _)]
  refine (hB.sub he).congr_fun fun j => ?_
  dsimp only [d, a]
  ring

end DLMF.Mathieu
