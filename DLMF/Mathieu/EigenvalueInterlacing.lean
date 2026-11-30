/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.SmallQJacobi
public import DLMF.Mathieu.Basic.Spectral
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.SmallQFourierCoefficients
import DLMF.Mathieu.SpectralContinuity
import DLMF.Mathieu.SmallQSpectrum
import DLMF.Mathieu.SecondSolutions.PeriodicParts
import DLMF.Mathieu.SecondSolutions.Ince
import DLMF.Mathieu.Properties.Spectra

/-!
# Distribution of the Mathieu eigenvalues

The ordering of the characteristic values `a_n(q)`, `b_n(q)` for real `q ≠ 0` (DLMF 28.2.25).
The inequalities `a_m(q) < a_{m+1}(q)` and `b_m(q) < b_{m+1}(q)` hold for all real `q` (Sturm
interlacing, `DLMF.Mathieu.SmallQSpectrum`). For `m ≥ 1` and `q ≠ 0`, `a_m(q) ≠ b_m(q)` by Ince's
theorem (no two independent solutions of period `2π`); since `a_m`, `b_m` are continuous and
`b_m(q) < a_m(q)` for small `q > 0`, `b_m(q) < a_m(q)` for every `q > 0`. The small-`q` sign
comes from a Green identity for the Fourier recurrences of `ce_m` and `se_m`, which differ only
in row `0`: `(a_m - b_m) ∑ A_j B_j = 2q A_* B_*` with `A_*`, `B_*` the lowest coefficients, whose
leading behaviour `c (q/4)^s A_m`, `c > 0`, is DLMF 28.4.23. The relations
28.2.26–28.2.28 between `q` and `-q` give the remaining inequalities.

The leading term of `a_m(q) - b_m(q)` (DLMF 28.6.15) is in `DLMF.Mathieu.EigenvalueSplitting`.

## Main results

* `eventually_mathieuB_lt_mathieuA`: `b_m(q) < a_m(q)` for small `q > 0`.
* `mathieuA_ne_mathieuB`: `a_m(q) ≠ b_m(q)` for `m ≥ 1`, `q ≠ 0`.
* `mathieuB_lt_mathieuA`: `b_m(q) < a_m(q)` for `m ≥ 1`, `q > 0`.
* `mathieu_eigenvalues_interlace_pos`, `mathieu_eigenvalues_interlace_neg`: DLMF 28.2.25.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### The sign of `a_m(q) - b_m(q)` for small `q > 0`

The Fourier coefficients of `ce_m` and `se_m` solve two recurrences that differ only in row `0`.
A Green identity gives `(a_m - b_m) ∑ A_j B_j = 2q A_* B_*`, where `A_*`, `B_*` are the lowest
coefficients; by 28.4.23 these are `c (q/4)^s A_m (1 + O(q))` with `c > 0`, so `a_m(q) > b_m(q)`
for small `q > 0`. -/

namespace SmallQFourier

/-- `recurrenceLower 1 x (N + 1) = x N`. -/
theorem recurrenceLower_one_succ (x : ℕ → ℂ) (N : ℕ) :
    recurrenceLower 1 x (N + 1) = x N := by
  cases N <;> simp [recurrenceLower]

/-- Finite Green identity for two three-term recurrences with the same diagonal, one with a
source term `g` in row `0`. -/
private lemma green_sum {a b q g : ℂ} {D x y : ℕ → ℂ}
    (hx : ∀ j, (a - D j) * x j = q * (recurrenceLower 1 x j + x (j + 1)) +
      if j = 0 then g else 0)
    (hy : ∀ j, (b - D j) * y j = q * (recurrenceLower 1 y j + y (j + 1))) (N : ℕ) :
    (a - b) * ∑ j ∈ Finset.range (N + 1), x j * y j =
      g * y 0 + q * (x (N + 1) * y N - x N * y (N + 1)) := by
  induction N with
  | zero =>
    have h1 := hx 0
    have h2 := hy 0
    simp only [recurrenceLower, zero_add, ↓reduceIte] at h1 h2
    simp only [zero_add, Finset.sum_range_one]
    linear_combination y 0 * h1 - x 0 * h2
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := hx (N + 1)
    have h2 := hy (N + 1)
    rw [recurrenceLower_one_succ] at h1 h2
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero] at h1
    linear_combination y (N + 1) * h1 - x (N + 1) * h2

/-- Green identity in the limit. -/
theorem mul_tsum_eq {a b q g : ℂ} {D x y : ℕ → ℂ}
    (hx : ∀ j, (a - D j) * x j = q * (recurrenceLower 1 x j + x (j + 1)) +
      if j = 0 then g else 0)
    (hy : ∀ j, (b - D j) * y j = q * (recurrenceLower 1 y j + y (j + 1)))
    (hxl : Tendsto x atTop (𝓝 0)) (hyl : Tendsto y atTop (𝓝 0))
    (hs : Summable (fun j => x j * y j)) :
    (a - b) * ∑' j, x j * y j = g * y 0 := by
  have h1 : Tendsto (fun N => (a - b) * ∑ j ∈ Finset.range (N + 1), x j * y j) atTop
      (𝓝 ((a - b) * ∑' j, x j * y j)) :=
    ((hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul _
  have h2 : Tendsto (fun N => g * y 0 + q * (x (N + 1) * y N - x N * y (N + 1))) atTop
      (𝓝 (g * y 0)) := by
    have := ((hxl.comp (tendsto_add_atTop_nat 1)).mul hyl).sub
      (hxl.mul (hyl.comp (tendsto_add_atTop_nat 1)))
    simpa using (this.const_mul q).const_add (g * y 0)
  simp_rw [green_sum hx hy] at h1
  exact tendsto_nhds_unique h1 h2

/-- `j ↦ (1/2)^{|j - n|}` is summable. -/
private lemma summable_half_pow_dist (n : ℕ) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ Nat.dist j n) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    (summable_geometric_two.mul_left (2 ^ n))
  have hj : j ≤ Nat.dist j n + n := by unfold Nat.dist; omega
  calc (1 / 2 : ℝ) ^ Nat.dist j n = 2 ^ n * (1 / 2) ^ (Nat.dist j n + n) := by
        rw [pow_add, ← mul_assoc, mul_comm (2 ^ n : ℝ), mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ n * (1 / 2) ^ j := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj) (by positivity)

/-- The sum `∑ x_j y_j` of two sequences decaying geometrically from the index `n` is close to
its `n`-th term. -/
theorem summable_and_norm_tsum_sub_le {x y : ℕ → ℂ} {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ^ 2 ≤ 1 / 2)
    (hxd : ∀ j, ‖x j‖ ≤ r ^ Nat.dist j n * ‖x n‖) (hyd : ∀ j, ‖y j‖ ≤ r ^ Nat.dist j n * ‖y n‖) :
    Summable (fun j => x j * y j) ∧
      ‖∑' j, x j * y j - x n * y n‖ ≤
        2 * r ^ 2 * (∑' j, (1 / 2 : ℝ) ^ Nat.dist j n) * ‖x n * y n‖ := by
  have hb : ∀ j, ‖x j * y j‖ ≤ (r ^ 2) ^ Nat.dist j n * ‖x n * y n‖ := by
    intro j
    rw [norm_mul, norm_mul, ← pow_mul, mul_comm 2, pow_mul, sq]
    calc ‖x j‖ * ‖y j‖ ≤ (r ^ Nat.dist j n * ‖x n‖) * (r ^ Nat.dist j n * ‖y n‖) :=
          mul_le_mul (hxd j) (hyd j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb2 : ∀ j, (r ^ 2) ^ Nat.dist j n ≤ (1 / 2 : ℝ) ^ Nat.dist j n := fun j =>
    pow_le_pow_left₀ (by positivity) hr _
  have hs : Summable (fun j => x j * y j) := by
    refine Summable.of_norm_bounded ((summable_half_pow_dist n).mul_right ‖x n * y n‖)
      (fun j => (hb j).trans ?_)
    gcongr
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_add_tsum_ite n, add_sub_cancel_left]
  have hg : HasSum (fun j => 2 * r ^ 2 * ‖x n * y n‖ * (1 / 2 : ℝ) ^ Nat.dist j n)
      (2 * r ^ 2 * ‖x n * y n‖ * ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n) :=
    (summable_half_pow_dist n).hasSum.mul_left _
  calc _ ≤ 2 * r ^ 2 * ‖x n * y n‖ * ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n :=
        tsum_of_norm_bounded hg (fun j => ?_)
    _ = _ := by ring
  split_ifs with hj
  · rw [norm_zero]; positivity
  · have hd : 1 ≤ Nat.dist j n := by
      rcases Nat.lt_or_gt_of_ne hj with h | h <;> unfold Nat.dist <;> omega
    refine (hb j).trans ?_
    obtain ⟨k, hk⟩ : ∃ k, Nat.dist j n = k + 1 := ⟨Nat.dist j n - 1, by omega⟩
    rw [hk, pow_succ, pow_succ]
    have := pow_le_pow_left₀ (by positivity) hr k
    have h0 : 0 ≤ ‖x n * y n‖ := norm_nonneg _
    have h1 : 0 ≤ r ^ 2 := by positivity
    calc (r ^ 2) ^ k * r ^ 2 * ‖x n * y n‖ ≤ (1 / 2) ^ k * r ^ 2 * ‖x n * y n‖ := by gcongr
      _ = 2 * r ^ 2 * ‖x n * y n‖ * ((1 / 2) ^ k * (1 / 2)) := by ring

/-- If `r (1 + ρ) = P (1 + η)` with `r`, `P` real, `P > 0` and `‖ρ‖, ‖η‖ < 1`, then `r > 0`. -/
private lemma pos_of_mul_one_add_eq {r P : ℝ} {ρ η : ℂ} (hρ : ‖ρ‖ < 1) (hη : ‖η‖ < 1)
    (hP : 0 < P) (h : (r : ℂ) * (1 + ρ) = P * (1 + η)) : 0 < r := by
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.one_re, Complex.add_im, Complex.one_im, zero_mul, sub_zero] at hre
  have h1 := (abs_le.mp (Complex.abs_re_le_norm ρ)).1
  have h2 := (abs_le.mp (Complex.abs_re_le_norm η)).1
  have hpos : 0 < r * (1 + ρ.re) := by rw [hre]; exact mul_pos hP (by linarith)
  exact (pos_iff_pos_of_mul_pos hpos).2 (by linarith)

/-- The sign argument: from the Green identity `(a - b) ∑ x_j y_j = 2q X₀ Y₀`, with
`∑ x_j y_j ≈ x_n y_n`, `X₀ ≈ α x_n`, `Y₀ ≈ β y_n`, `α, β > 0`, `q > 0`, follows `b < a`. -/
private lemma lt_of_green {a b q α β : ℝ} {x y : ℕ → ℂ} {n : ℕ} {X0 Y0 εA εB : ℂ}
    (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β)
    (hgreen : ((a : ℂ) - b) * ∑' j, x j * y j = 2 * q * X0 * Y0)
    (hS : ‖∑' j, x j * y j - x n * y n‖ ≤ 1 / 2 * ‖x n * y n‖)
    (hX0 : X0 = (α + εA) * x n) (hY0 : Y0 = (β + εB) * y n)
    (hεA : ‖εA‖ ≤ α / 4) (hεB : ‖εB‖ ≤ β / 4) (hxn : x n ≠ 0) (hyn : y n ≠ 0) : b < a := by
  have hP : x n * y n ≠ 0 := mul_ne_zero hxn hyn
  have hPn := norm_pos_iff.2 hP
  set S := ∑' j, x j * y j with hSdef
  have hρ : ‖(S - x n * y n) / (x n * y n)‖ < 1 := by
    rw [norm_div, div_lt_one hPn]; linarith
  have hu : ‖εA / α‖ ≤ 1 / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, div_le_iff₀ hα]; linarith
  have hv : ‖εB / β‖ ≤ 1 / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ.le, div_le_iff₀ hβ]; linarith
  have hη : ‖εA / α + εB / β + εA / α * (εB / β)‖ < 1 := by
    calc _ ≤ ‖εA / α‖ + ‖εB / β‖ + ‖εA / α‖ * ‖εB / β‖ := by
          rw [← norm_mul]; exact norm_add₃_le
      _ < 1 := by nlinarith [norm_nonneg (εA / α), norm_nonneg (εB / β)]
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  refine sub_pos.1 (pos_of_mul_one_add_eq (r := a - b) (P := 2 * q * α * β) hρ hη
    (by positivity) ?_)
  apply mul_right_cancel₀ hP
  rw [hX0, hY0] at hgreen
  have e1 : (1 + (S - x n * y n) / (x n * y n)) * (x n * y n) = S := by field_simp; ring
  have e2 : (α : ℂ) * β * (1 + (εA / α + εB / β + εA / α * (εB / β))) = (α + εA) * (β + εB) := by
    field_simp; ring
  push_cast
  linear_combination ((a : ℂ) - b) * e1 + hgreen - 2 * (q : ℂ) * (x n * y n) * e2


/-- Smallness of `r = 3|q|` for the sum estimate. -/
theorem eventually_three_mul_abs_small (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ q : ℝ in 𝓝 0, (3 * |q|) ^ 2 ≤ 1 / 2 ∧ 2 * (3 * |q|) ^ 2 * T ≤ 1 / 2 := by
  have h : Tendsto (fun q : ℝ => (3 * |q|) ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ => (3 * |q|) ^ 2) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * (T + 1))))] with q h1 h2
  refine ⟨h1, ?_⟩
  have h3 : (3 * |q|) ^ 2 * (4 * (T + 1)) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at h2
  nlinarith [sq_nonneg (3 * |q|)]

/-- A coefficient that is `o(q^s)` is eventually at most `α/4` with `α = c (q/4)^s`. -/
private lemma eventually_norm_le_quarter {ε : ℝ → ℂ} {s : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ε =O[𝓝 0] (fun q : ℝ => q ^ (s + 1))) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ‖ε q‖ ≤ c * (q / 4) ^ s / 4 := by
  have ho : ε =o[𝓝 0] (fun q : ℝ => q ^ s) := h.trans_isLittleO (isLittleO_pow_pow (by omega))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ho.def (c := c / 4 ^ s / 4) (by positivity))]
    with q hq h1
  rw [norm_pow, Real.norm_of_nonneg (le_of_lt hq)] at h1
  calc ‖ε q‖ ≤ c / 4 ^ s / 4 * q ^ s := h1
    _ = c * (q / 4) ^ s / 4 := by rw [div_pow]; ring

/-- From the decay estimate, the `n`-th coefficient is nonzero. -/
theorem ne_zero_of_decay {x : ℕ → ℂ} {n : ℕ} {r : ℝ}
    (hd : ∀ j, ‖x j‖ ≤ r ^ Nat.dist j n * ‖x n‖)
    (hne : ∃ j, x j ≠ 0) : x n ≠ 0 := by
  intro h
  obtain ⟨j, hj⟩ := hne
  have := hd j
  rw [h, norm_zero, mul_zero] at this
  exact hj (norm_le_zero_iff.mp this)

/-- **Sign of `a_m - b_m` for small `q > 0`**, odd `m`. -/
private lemma eventually_mathieuB_lt_mathieuA_odd (n : ℕ) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), mathieuB (2 * n + 1) q < mathieuA (2 * n + 1) q := by
  obtain ⟨εA, hA1, hA2⟩ := mathieuFourierA_down_small_q' (m := 2 * n + 1) (s := n) (by omega)
  obtain ⟨εB, hB1, hB2⟩ := mathieuFourierB_down_small_q' (m := 2 * n + 1) (s := n) (by omega)
  set c : ℝ := ((2 * n + 1 - n - 1).factorial : ℝ) /
    ((n.factorial : ℝ) * ((2 * n + 1 - 1).factorial : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  have hcC : (((2 * n + 1 - n - 1).factorial : ℂ) /
      ((n.factorial : ℂ) * ((2 * n + 1 - 1).factorial : ℂ))) = (c : ℂ) := by
    simp only [hc]; push_cast; rfl
  set T := ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have gA := eventually_one_le_norm_sub_diagonal (δ := 1) (n := n) (m := 2 * n + 1)
    (a := fun q => (mathieuA (2 * n + 1) q : ℂ)) rfl norm_odd_sq_add_ite_sub_sq_le
    (eventually_norm_mathieuA_sub_sq_le (2 * n + 1))
  have gB := eventually_one_le_norm_sub_diagonal (δ := 1) (n := n) (m := 2 * n + 1)
    (a := fun q => (mathieuB (2 * n + 1) q : ℂ)) rfl norm_odd_sq_sub_ite_sub_sq_le
    (eventually_norm_mathieuB_sub_sq_le (by omega))
  filter_upwards [self_mem_nhdsWithin, eventually_norm_le_quarter hc0 hA1,
    eventually_norm_le_quarter hc0 hB1,
    eventually_nhdsWithin_of_eventually_nhds (hA2.and (hB2.and (gA.and (gB.and
      (eventually_three_mul_abs_small T hT)))))]
    with q hq eA eB hall
  obtain ⟨hA, hB, ⟨h8, -, gapA⟩, ⟨-, -, gapB⟩, hr1, hr2⟩ := hall
  have hq0 : 0 < q := hq
  set x : ℕ → ℂ := fun j => mathieuFourierA (2 * n + 1) (2 * j + 1) q with hxdef
  set y : ℕ → ℂ := fun j => mathieuFourierB (2 * n + 1) (2 * j + 1) q with hydef
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdx := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierA_odd n q) (tendsto_mathieuFourierA_odd n q) hq4 gapA
  have hdy := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierB_odd n q) (tendsto_mathieuFourierB_odd n q) hq4 gapB
  rw [hqn] at hdx hdy
  obtain ⟨hs, hS⟩ := summable_and_norm_tsum_sub_le (x := x) (y := y) (by positivity) hr1 hdx hdy
  have hS' : ‖∑' j, x j * y j - x n * y n‖ ≤ 1 / 2 * ‖x n * y n‖ :=
    hS.trans (by gcongr)
  have hgreen := mul_tsum_eq (a := (mathieuA (2 * n + 1) q : ℂ))
    (b := (mathieuB (2 * n + 1) q : ℂ)) (q := q) (g := 2 * q * x 0)
    (D := fun j => (2 * (j : ℂ) + 1) ^ 2 - if j = 0 then (q : ℂ) else 0) (x := x) (y := y)
    (fun j => by
      have := solvesRecurrence_mathieuFourierA_odd n q j
      simp only [recurrenceOperator] at this
      rcases j with _ | j
      · simp only [↓reduceIte] at this ⊢; linear_combination -this
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, sub_zero] at this ⊢
        linear_combination -this)
    (fun j => by
      have := solvesRecurrence_mathieuFourierB_odd n q j
      simp only [recurrenceOperator] at this
      linear_combination -this)
    (tendsto_mathieuFourierA_odd n q) (tendsto_mathieuFourierB_odd n q) hs
  refine lt_of_green (α := c * (q / 4) ^ n) (β := c * (q / 4) ^ n) (εA := εA q) (εB := εB q)
    (X0 := x 0) (Y0 := y 0) (n := n) hq0 (by positivity) (by positivity)
    (hgreen.trans (by ring)) hS' ?_ ?_ eA eB
    (ne_zero_of_decay hdx (exists_mathieuFourierA_odd_ne_zero n q))
    (ne_zero_of_decay hdy (exists_mathieuFourierB_odd_ne_zero n q))
  · show mathieuFourierA (2 * n + 1) (2 * 0 + 1) q = _
    rw [show 2 * 0 + 1 = 2 * n + 1 - 2 * n by omega, hA, hcC]; push_cast; ring
  · show mathieuFourierB (2 * n + 1) (2 * 0 + 1) q = _
    rw [show 2 * 0 + 1 = 2 * n + 1 - 2 * n by omega, hB, hcC]; push_cast; ring


/-- **Sign of `a_m - b_m` for small `q > 0`**, even `m ≥ 2`. -/
private lemma eventually_mathieuB_lt_mathieuA_even (n : ℕ) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), mathieuB (2 * n + 2) q < mathieuA (2 * n + 2) q := by
  obtain ⟨εA, hA1, hA2⟩ := mathieuFourierA_down_small_q' (m := 2 * n + 2) (s := n + 1) (by omega)
  obtain ⟨εB, hB1, hB2⟩ := mathieuFourierB_down_small_q' (m := 2 * n + 2) (s := n) (by omega)
  set cA : ℝ := ((2 * n + 2 - (n + 1) - 1).factorial : ℝ) /
    (((n + 1).factorial : ℝ) * ((2 * n + 2 - 1).factorial : ℝ)) with hcA
  set cB : ℝ := ((2 * n + 2 - n - 1).factorial : ℝ) /
    ((n.factorial : ℝ) * ((2 * n + 2 - 1).factorial : ℝ)) with hcB
  have hcA0 : 0 < cA := by positivity
  have hcB0 : 0 < cB := by positivity
  have hcAC : (((2 * n + 2 - (n + 1) - 1).factorial : ℂ) /
      (((n + 1).factorial : ℂ) * ((2 * n + 2 - 1).factorial : ℂ))) = (cA : ℂ) := by
    simp only [hcA]; push_cast; rfl
  have hcBC : (((2 * n + 2 - n - 1).factorial : ℂ) /
      ((n.factorial : ℂ) * ((2 * n + 2 - 1).factorial : ℂ))) = (cB : ℂ) := by
    simp only [hcB]; push_cast; rfl
  set T := ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have hAs : ∀ q : ℝ, SolvesRecurrence (fun i => 4 * (i : ℂ) ^ 2) 2 q (mathieuA (2 * n + 2) q)
      (fun i => mathieuFourierA (2 * n + 2) (2 * i) q) := fun q => by
    have := solvesRecurrence_mathieuFourierA_even (n + 1) q
    rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
  have hAl : ∀ q : ℝ, Tendsto (fun i => mathieuFourierA (2 * n + 2) (2 * i) q) atTop (𝓝 0) :=
    fun q => by
      have := tendsto_mathieuFourierA_even (n + 1) q
      rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
  have gA := eventually_one_le_norm_sub_diagonal (δ := 0) (n := n + 1) (m := 2 * n + 2)
    (a := fun q => (mathieuA (2 * n + 2) q : ℂ)) (by ring) norm_four_mul_sq_sub_sq_le
    (eventually_norm_mathieuA_sub_sq_le (2 * n + 2))
  have gB := eventually_one_le_norm_sub_diagonal (δ := 2) (n := n) (m := 2 * n + 2)
    (a := fun q => (mathieuB (2 * n + 2) q : ℂ)) rfl norm_two_mul_add_two_sq_sub_sq_le
    (eventually_norm_mathieuB_sub_sq_le (by omega))
  filter_upwards [self_mem_nhdsWithin, eventually_norm_le_quarter hcA0 hA1,
    eventually_norm_le_quarter hcB0 hB1,
    eventually_nhdsWithin_of_eventually_nhds (hA2.and (hB2.and (gA.and (gB.and
      (eventually_three_mul_abs_small T hT)))))]
    with q hq eA eB hall
  obtain ⟨hA, hB, ⟨h8, -, gapA⟩, ⟨-, -, gapB⟩, hr1, hr2⟩ := hall
  have hq0 : 0 < q := hq
  set z : ℕ → ℂ := fun i => mathieuFourierA (2 * n + 2) (2 * i) q with hzdef
  set x : ℕ → ℂ := fun j => z (j + 1) with hxdef
  set y : ℕ → ℂ := fun j => mathieuFourierB (2 * n + 2) (2 * j + 2) q with hydef
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdz := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num) (hAs q) (hAl q) hq4 gapA
  have hdy := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierB_even n q) (tendsto_mathieuFourierB_even n q) hq4 gapB
  rw [hqn] at hdz hdy
  have hdx : ∀ j, ‖x j‖ ≤ (3 * |q|) ^ Nat.dist j n * ‖x n‖ := fun j => by
    have := hdz (j + 1)
    rwa [show Nat.dist (j + 1) (n + 1) = Nat.dist j n by unfold Nat.dist; omega] at this
  obtain ⟨hs, hS⟩ := summable_and_norm_tsum_sub_le (x := x) (y := y) (by positivity) hr1 hdx hdy
  have hS' : ‖∑' j, x j * y j - x n * y n‖ ≤ 1 / 2 * ‖x n * y n‖ :=
    hS.trans (by gcongr)
  have hxl : Tendsto x atTop (𝓝 0) := (hAl q).comp (tendsto_add_atTop_nat 1)
  have hgreen := mul_tsum_eq (a := (mathieuA (2 * n + 2) q : ℂ))
    (b := (mathieuB (2 * n + 2) q : ℂ)) (q := q) (g := 2 * q * z 0)
    (D := fun j => (2 * (j : ℂ) + 2) ^ 2) (x := x) (y := y)
    (fun j => by
      have := hAs q (j + 1)
      simp only [recurrenceOperator] at this
      rcases j with _ | j
      · simp only [recurrenceLower, ↓reduceIte] at this ⊢
        push_cast at this ⊢
        linear_combination -this
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, recurrenceLower_one_succ] at this ⊢
        simp only [recurrenceLower] at this
        push_cast at this ⊢
        linear_combination -this)
    (fun j => by
      have := solvesRecurrence_mathieuFourierB_even n q j
      simp only [recurrenceOperator] at this
      linear_combination -this)
    hxl (tendsto_mathieuFourierB_even n q) hs
  refine lt_of_green (α := cA * (q / 4) ^ (n + 1)) (β := cB * (q / 4) ^ n) (εA := εA q)
    (εB := εB q) (X0 := z 0) (Y0 := y 0) (n := n) hq0 (by positivity) (by positivity)
    (hgreen.trans (by ring)) hS' ?_ ?_ eA eB
    (ne_zero_of_decay hdx ?_) (ne_zero_of_decay hdy (exists_mathieuFourierB_even_ne_zero n q))
  · show mathieuFourierA (2 * n + 2) (2 * 0) q = _
    rw [show 2 * 0 = 2 * n + 2 - 2 * (n + 1) by omega, hA, hcAC]
    show _ = _ * mathieuFourierA (2 * n + 2) (2 * (n + 1)) q
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]; push_cast; ring
  · show mathieuFourierB (2 * n + 2) (2 * 0 + 2) q = _
    rw [show 2 * 0 + 2 = 2 * n + 2 - 2 * n by omega, hB, hcBC]; push_cast; ring
  · obtain ⟨i, hi⟩ := exists_mathieuFourierA_even_ne_zero (n + 1) q
    rw [show 2 * (n + 1) = 2 * n + 2 by ring] at hi
    rcases i with _ | i
    · -- `A_0 ≠ 0` forces `A_{2n+2} ≠ 0` by the decay of `z`
      refine ⟨n, fun h => hi ?_⟩
      have := hdz 0
      have h' : mathieuFourierA (2 * n + 2) (2 * (n + 1)) q = 0 := h
      rw [h', norm_zero, mul_zero] at this
      exact norm_le_zero_iff.mp (by simpa using this)
    · exact ⟨i, hi⟩

end SmallQFourier

open SmallQFourier in
/-- **Sign of `a_m(q) - b_m(q)` for small `q > 0`**: `b_m(q) < a_m(q)`, `m ≥ 1`. -/
theorem eventually_mathieuB_lt_mathieuA {m : ℕ} (hm : m ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), mathieuB m q < mathieuA m q := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    exact eventually_mathieuB_lt_mathieuA_even n
  · exact eventually_mathieuB_lt_mathieuA_odd k

/-- **No coexistence** (Ince, DLMF §28.2(v)): for `q ≠ 0` and `m ≥ 1`, `a_m(q) ≠ b_m(q)`. -/
theorem mathieuA_ne_mathieuB {m : ℕ} (hm : m ≠ 0) {q : ℝ} (hq : q ≠ 0) :
    mathieuA m q ≠ mathieuB m q := by
  intro h
  have hsq : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  refine not_mathieuWI_mathieuWII_two_pi_periodic (a := (mathieuA m q : ℂ)) (q := q)
    (by exact_mod_cast hq) (fun z => ?_) (fun z => ?_)
  · rw [show z + 2 * (π : ℂ) = z + π + π by ring, mathieuWI_mathieuA_add_pi,
      mathieuWI_mathieuA_add_pi, ← mul_assoc, hsq, one_mul]
  · rw [h, show z + 2 * (π : ℂ) = z + π + π by ring, mathieuWII_mathieuB_add_pi hm,
      mathieuWII_mathieuB_add_pi hm, ← mul_assoc, hsq, one_mul]

/-- `b_m(q) < a_m(q)` for `q > 0` and `m ≥ 1` (DLMF 28.2.25). -/
theorem mathieuB_lt_mathieuA {m : ℕ} (hm : m ≠ 0) {q : ℝ} (hq : 0 < q) :
    mathieuB m q < mathieuA m q := by
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨q₀, hq₀, hq₀'⟩ :=
    ((eventually_mathieuB_lt_mathieuA hm).and (Ioo_mem_nhdsGT hq)).exists
  have hcont : ContinuousOn (fun p => mathieuA m p - mathieuB m p) (Icc q₀ q) :=
    ((continuous_mathieuA m).sub (continuous_mathieuB m)).continuousOn
  have h0 : (0 : ℝ) ∈ Icc (mathieuA m q - mathieuB m q) (mathieuA m q₀ - mathieuB m q₀) :=
    ⟨by linarith, by linarith [hq₀]⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hq₀'.2.le hcont h0
  exact mathieuA_ne_mathieuB hm (q := c) (by linarith [hc.1, hq₀'.1]) (sub_eq_zero.1 hc0)

/-- **Distribution of the eigenvalues** (DLMF 28.2.25), `q > 0`:
`a_0 < b_1 < a_1 < b_2 < a_2 < b_3 < ⋯`. -/
@[dlmf 28.2.E25]
theorem mathieu_eigenvalues_interlace_pos {q : ℝ} (hq : 0 < q) (n : ℕ) :
    mathieuA n q < mathieuB (n + 1) q ∧ mathieuB (n + 1) q < mathieuA (n + 1) q := by
  refine ⟨?_, mathieuB_lt_mathieuA (by omega) hq⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have := mathieuA_lt_mathieuA_succ (2 * k) (-q)
    rwa [mathieuA_even_neg, mathieuA_odd_neg] at this
  · have := mathieuB_lt_mathieuB_succ (m := 2 * k + 1) (by omega) (-q)
    rwa [← mathieuA_odd_neg k (-q), neg_neg, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
      mathieuB_even_neg] at this

/-- **Distribution of the eigenvalues** (DLMF 28.2.25), `q < 0`:
`a_0 < a_1 < b_1 < b_2 < a_2 < a_3 < b_3 < b_4 < ⋯`. -/
@[dlmf 28.2.E25]
theorem mathieu_eigenvalues_interlace_neg {q : ℝ} (hq : q < 0) (n : ℕ) :
    mathieuA (2 * n) q < mathieuA (2 * n + 1) q ∧
      mathieuA (2 * n + 1) q < mathieuB (2 * n + 1) q ∧
      mathieuB (2 * n + 1) q < mathieuB (2 * n + 2) q ∧
      mathieuB (2 * n + 2) q < mathieuA (2 * n + 2) q := by
  have hq' : 0 < -q := by linarith
  refine ⟨mathieuA_lt_mathieuA_succ _ q, ?_, mathieuB_lt_mathieuB_succ (by omega) q, ?_⟩
  · have := mathieuB_lt_mathieuA (m := 2 * n + 1) (by omega) hq'
    rwa [← mathieuA_odd_neg n (-q), neg_neg, mathieuA_odd_neg] at this
  · have := mathieuB_lt_mathieuA (m := 2 * n + 2) (by omega) hq'
    rwa [mathieuB_even_neg, show 2 * n + 2 = 2 * (n + 1) by ring, mathieuA_even_neg] at this

end DLMF.Mathieu
