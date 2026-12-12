/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Summability.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.Analysis.Polynomial.Integral
import TauCeti.Analysis.Polynomial.OneSidedApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Summability of series: regularity and Tauberian theorems (DLMF §1.15(ii), §1.15(viii))

DLMF §1.15(ii) states that the Abel, Cesàro, general Cesàro and Borel methods of §1.15(i) are
regular: a convergent series is summable by each of them to its sum. Convergence of a series is
convergence of its partial sums (`seriesPartialSum`), not Mathlib's unconditional `HasSum`.

## Main results

* `hasAbelSum_of_tendsto`: regularity of the Abel method (DLMF 1.15.10–1.15.11), from Mathlib's
  Abel limit theorem `Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`.
* `hasCesaroSum_of_tendsto`: regularity of the (C,1) method, from Mathlib's
  `Filter.Tendsto.cesaro_smul`.
* `hasCesaroSumOfOrder_of_tendsto`, `hasBorelSum_of_tendsto`: regularity of the (C,α) and
  Borel methods.
* `tendsto_of_hasAbelSum_of_lower_bound`: Littlewood's Tauberian theorem
  (DLMF 1.15.54–1.15.55).
* `tendsto_cesaro_of_abel_mean`: the Hardy–Littlewood Tauberian theorem (DLMF 1.15.56–1.15.57).

The proof of the Hardy–Littlewood theorem samples the Abel means at exponential rates.
TauCeti's one-sided polynomial approximation to a step function recovers the truncated
sums from their exponential moments.

Littlewood's theorem is proved after the Hardy–Littlewood theorem, which it uses. The coefficients
`n a_n + K` are nonnegative, so `f'(x) + K/(1 - x)` increases (for `f(x) = ∑ a_n xⁿ`); with
`f(y) - f(x) → 0` this gives `(1 - x) ∑ (n a_n + K) xⁿ → K`, and the Hardy–Littlewood theorem gives
that the Cesàro means `u_N` of `n a_n` tend to `0`. Then `s_N = ∑_{n ≤ N} e_n + u_N` with
`e_n = u_n / n` for `n ≥ 1`, `n e_n → 0` and `∑ e_n = s (A)`, and Tauber's theorem concludes.
-/

public noncomputable section

open Complex Set Filter Topology Finset

namespace DLMF.AlgebraicAnalytic

/-- DLMF 1.15.10–1.15.11 (regularity of Abel summation, Abel's theorem): if `∑ a_n = s`
(convergent partial sums), then `∑ a_n = s (A)`. Proved from Mathlib's
`Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`. -/
@[dlmf 1.15.E10, dlmf 1.15.E11]
theorem hasAbelSum_of_tendsto {a : ℕ → ℂ} {s : ℂ}
    (h : Tendsto (seriesPartialSum a) atTop (𝓝 s)) : HasAbelSum a s := by
  rw [hasAbelSum_iff_complex]
  have h' : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact h
  refine ⟨fun x hx => ?_, ?_⟩
  · -- the terms are bounded, so `∑ a_n xⁿ` converges absolutely for `0 < x < 1`
    have hlim : Tendsto a atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).mpr h'
      have hd := this.sub h'
      rw [sub_self] at hd
      refine hd.congr fun n => ?_
      simp [sum_range_succ]
    obtain ⟨C, hC⟩ := (hlim.norm).bddAbove_range
    have hx0 : 0 ≤ x := hx.1.le
    have hg : Summable fun n : ℕ => C * x ^ n :=
      (summable_geometric_of_lt_one hx0 hx.2).mul_left C
    refine Summable.of_norm_bounded hg fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg hx0 n)
  · have := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt h'
    rw [tendsto_map'_iff] at this
    exact this

/-- DLMF §1.15(ii) (regularity of Cesàro summation): if `∑ a_n = s`, then `∑ a_n = s (C,1)`.
Proved from Mathlib's `Filter.Tendsto.cesaro_smul`. -/
@[dlmf 1.15.ii]
theorem hasCesaroSum_of_tendsto {a : ℕ → ℂ} {s : ℂ}
    (h : Tendsto (seriesPartialSum a) atTop (𝓝 s)) : HasCesaroSum a s := by
  have hc := h.cesaro_smul
  have hc' := (tendsto_add_atTop_iff_nat 1).mpr hc
  refine hc'.congr fun n => ?_
  rw [cesaroMean_def, Nat.cast_add, Nat.cast_one]

/-- Abel summation for the Cesàro means: `∑ A_k a_{n-k} = ∑ B_k s_{n-k}` when
`∑_{k ≤ m} B_k = A_m` for every `m`. -/
private theorem sum_mul_sub_eq_sum_mul_partialSum {A B : ℕ → ℂ} (a : ℕ → ℂ)
    (hB : ∀ m, ∑ k ∈ range (m + 1), B k = A m) (n : ℕ) :
    ∑ k ∈ range (n + 1), A k * a (n - k) =
      ∑ k ∈ range (n + 1), B k * seriesPartialSum a (n - k) := by
  have hA : PowerSeries.mk A = PowerSeries.mk B * PowerSeries.mk (fun _ => (1 : ℂ)) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk B) * PowerSeries.coeff j
          (PowerSeries.mk (fun _ => (1 : ℂ))))]
    simp [hB]
  have hs : PowerSeries.mk (seriesPartialSum a) =
      PowerSeries.mk a * PowerSeries.mk (fun _ => (1 : ℂ)) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk a) * PowerSeries.coeff j
          (PowerSeries.mk (fun _ => (1 : ℂ))))]
    simp [seriesPartialSum]
  have key : PowerSeries.coeff n (PowerSeries.mk A * PowerSeries.mk a) =
      PowerSeries.coeff n (PowerSeries.mk B * PowerSeries.mk (seriesPartialSum a)) := by
    rw [hA, hs]; ring_nf
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk A) * PowerSeries.coeff j (PowerSeries.mk a)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk B) * PowerSeries.coeff j
        (PowerSeries.mk (seriesPartialSum a)))] at key
  simpa only [PowerSeries.coeff_mk, Nat.succ_eq_add_one] using key

/-- DLMF §1.15(ii) (regularity of general Cesàro summation): for `α ≥ 0`,
a series with convergent partial sums is `(C,α)`-summable to the same sum. Negative orders
are not regular, despite the larger range in which the means are defined. -/
@[dlmf 1.15.ii]
theorem hasCesaroSumOfOrder_of_tendsto {α : ℝ} (hα : 0 ≤ α) {a : ℕ → ℂ} {s : ℂ}
    (h : Tendsto (seriesPartialSum a) atTop (𝓝 s)) : HasCesaroSumOfOrder α a s := by
  rcases hα.eq_or_lt with rfl | hα
  · unfold HasCesaroSumOfOrder
    rwa [show cesaroMeanOfOrder 0 a = seriesPartialSum a from funext (cesaroMeanOfOrder_zero a)]
  set A : ℕ → ℝ := fun k => (ascPochhammer ℝ k).eval (α + 1) / (k.factorial : ℝ) with hAdef
  have hApos : ∀ k, 0 < A k := fun k =>
    div_pos (ascPochhammer_pos k _ (by linarith)) (by positivity)
  have hAsucc : ∀ k, A (k + 1) = A k * ((α + 1 + k) / (k + 1)) := by
    intro k
    simp only [hAdef, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
  have hAmono : Monotone A := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hAsucc]
    refine le_mul_of_one_le_right (hApos k).le ?_
    rw [one_le_div (by positivity)]
    linarith
  set B : ℕ → ℝ := fun k => A k * (α / (α + k)) with hBdef
  have hBnn : ∀ k, 0 ≤ B k := fun k => mul_nonneg (hApos k).le (by positivity)
  have hBsum : ∀ m, ∑ k ∈ range (m + 1), B k = A m := by
    intro m
    induction m with
    | zero => simp [hBdef, hα.ne']
    | succ m ih =>
      rw [sum_range_succ, ih, hBdef]
      simp only
      rw [hAsucc]
      push_cast
      field_simp
      ring
  have hmean : ∀ n, cesaroMeanOfOrder α a n - s =
      ((A n)⁻¹ : ℂ) * ∑ k ∈ range (n + 1), (B k : ℂ) * (seriesPartialSum a (n - k) - s) := by
    intro n
    have hconv := sum_mul_sub_eq_sum_mul_partialSum (A := fun k => (A k : ℂ))
      (B := fun k => (B k : ℂ)) a (fun m => by exact_mod_cast hBsum m) n
    have hc : (((n.factorial : ℝ) / (ascPochhammer ℝ n).eval (α + 1) : ℝ) : ℂ) =
        ((A n)⁻¹ : ℂ) := by
      simp only [hAdef]; rw [← Complex.ofReal_inv, inv_div]
    have hsumB : ∑ k ∈ range (n + 1), (B k : ℂ) = A n := by exact_mod_cast hBsum n
    unfold cesaroMeanOfOrder
    rw [hc]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsumB]
    rw [← hconv]
    have : (A n : ℂ) ≠ 0 := by exact_mod_cast (hApos n).ne'
    field_simp
    simp [hAdef]
  rw [HasCesaroSumOfOrder, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ := (h.sub_const s).norm.bddAbove_range
  have hC' : ∀ j, ‖seriesPartialSum a j - s‖ ≤ C := fun j => hC ⟨j, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * K * C * α / ε)
  have hbad : K * (C * (α / (α + M))) < ε / 2 := by
    have hpos : 0 < α + M := by positivity
    rw [show K * (C * (α / (α + M))) = K * C * α / (α + M) by ring, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  refine ⟨K + M, fun n hn => ?_⟩
  rw [dist_eq_norm, hmean n]
  have hterm : ∀ k ∈ range (n + 1), (A n)⁻¹ * (B k * ‖seriesPartialSum a (n - k) - s‖) ≤
      (A n)⁻¹ * B k * (ε / 2) + (if n - k < K then C * (α / (α + M)) else 0) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    split_ifs with hnk
    · -- a bad index: `k` is large, so `B_k / A_n` is small
      have hkM : M ≤ k := by omega
      have hBA : (A n)⁻¹ * B k ≤ α / (α + M) := by
        rw [hBdef]
        simp only
        rw [← mul_assoc]
        calc (A n)⁻¹ * A k * (α / (α + k)) ≤ 1 * (α / (α + M)) := by
              refine mul_le_mul ?_ ?_ (by positivity) zero_le_one
              · rw [inv_mul_le_one₀ (hApos n)]; exact hAmono hkn
              · exact div_le_div_of_nonneg_left hα.le (by positivity)
                  (by exact_mod_cast (by linarith [(Nat.cast_le (α := ℝ)).mpr hkM]))
          _ = α / (α + M) := one_mul _
      have := hC' (n - k)
      calc (A n)⁻¹ * (B k * ‖seriesPartialSum a (n - k) - s‖)
          = ((A n)⁻¹ * B k) * ‖seriesPartialSum a (n - k) - s‖ := by ring
        _ ≤ (α / (α + M)) * C := mul_le_mul hBA this (norm_nonneg _) (by positivity)
        _ ≤ (A n)⁻¹ * B k * (ε / 2) + C * (α / (α + M)) := by
          have : 0 ≤ (A n)⁻¹ * B k * (ε / 2) :=
            mul_nonneg (mul_nonneg (inv_nonneg.mpr (hApos n).le) (hBnn k)) (by positivity)
          linarith
    · have := hK (n - k) (by omega)
      rw [dist_eq_norm] at this
      rw [add_zero, mul_assoc ((A n)⁻¹) (B k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this.le (hBnn k))
        (inv_nonneg.mpr (hApos n).le)
  have hcard : ((range (n + 1)).filter fun k => n - k < K).card ≤ K := by
    calc ((range (n + 1)).filter fun k => n - k < K).card
        ≤ (Finset.Ico (n + 1 - K) (n + 1)).card := by
          refine card_le_card fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ = K := by simp; omega
  calc ‖((A n)⁻¹ : ℂ) * ∑ k ∈ range (n + 1), (B k : ℂ) * (seriesPartialSum a (n - k) - s)‖
      ≤ (A n)⁻¹ * ∑ k ∈ range (n + 1), B k * ‖seriesPartialSum a (n - k) - s‖ := by
        rw [norm_mul]
        have h1 : ‖((A n)⁻¹ : ℂ)‖ = (A n)⁻¹ := by
          rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg
            (inv_nonneg.mpr (hApos n).le)]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_))
          (inv_nonneg.mpr (hApos n).le)
        refine sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hBnn k)]
    _ = ∑ k ∈ range (n + 1), (A n)⁻¹ * (B k * ‖seriesPartialSum a (n - k) - s‖) := by
        rw [mul_sum]
    _ ≤ ∑ k ∈ range (n + 1), ((A n)⁻¹ * B k * (ε / 2) +
          (if n - k < K then C * (α / (α + M)) else 0)) := sum_le_sum hterm
    _ = ε / 2 + ((range (n + 1)).filter fun k => n - k < K).card * (C * (α / (α + M))) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, hBsum n, inv_mul_cancel₀ (hApos n).ne',
          one_mul, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ ε / 2 + K * (C * (α / (α + M))) := by
        gcongr
    _ < ε := by linarith

/-- DLMF §1.15(ii) (regularity of Borel summation): if `∑ a_n = s` then `∑ a_n = s (B)`. -/
@[dlmf 1.15.ii]
theorem hasBorelSum_of_tendsto {a : ℕ → ℂ} {s : ℂ}
    (h : Tendsto (seriesPartialSum a) atTop (𝓝 s)) : HasBorelSum a s := by
  set c := seriesPartialSum a
  have hexpR : ∀ t : ℝ, HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := fun t => by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hexpC : ∀ t : ℝ, HasSum (fun n : ℕ => (t : ℂ) ^ n / (n.factorial : ℂ)) (Real.exp t : ℂ) :=
    fun t => by
      have := (hexpR t).mapL Complex.ofRealCLM
      simpa using this
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  -- summability for every `t`, with a geometric-type majorant
  have hsumm : ∀ (b : ℕ → ℂ) (B : ℝ), (∀ n, ‖b n‖ ≤ B) → ∀ t : ℝ, 0 ≤ t →
      Summable fun n => b n * (t : ℂ) ^ n / (n.factorial : ℂ) := by
    intro b B hB t ht
    refine Summable.of_norm_bounded ((hexpR t).summable.mul_left B) fun n => ?_
    rw [mul_div_assoc, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
  refine ⟨fun t ht => hsumm c C (fun n => hC ⟨n, rfl⟩) t ht, ?_⟩
  set b : ℕ → ℂ := fun n => c n - s
  have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using h.sub_const s
  obtain ⟨B, hB⟩ := hb.norm.bddAbove_range
  have hB' : ∀ n, ‖b n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  -- the main estimate
  have hmain : Tendsto (fun t : ℝ =>
      (Real.exp (-t) : ℂ) * ∑' n, b n * (t : ℂ) ^ n / (n.factorial : ℂ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) (ε / 2) (by positivity)
    have hpoly : Tendsto (fun t : ℝ => Real.exp (-t) *
        ∑ n ∈ range N, ‖b n‖ * (t ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => ∑ n ∈ range N, ‖b n‖ / (n.factorial : ℝ) *
          (t ^ n * Real.exp (-t))) atTop (𝓝 (∑ n ∈ range N, ‖b n‖ / (n.factorial : ℝ) * 0)) :=
        tendsto_finsetSum _ fun n _ =>
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul _
      simp only [mul_zero, sum_const_zero] at this
      refine this.congr fun t => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      ring
    filter_upwards [hpoly.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 0]
      with t ht ht0
    rw [dist_zero_right]
    set g : ℕ → ℝ := fun n => (if n < N then ‖b n‖ else 0) * (t ^ n / (n.factorial : ℝ)) +
      ε / 2 * (t ^ n / (n.factorial : ℝ))
    have hgle : ∀ n, ‖b n * (t : ℂ) ^ n / (n.factorial : ℂ)‖ ≤ g n := by
      intro n
      rw [mul_div_assoc, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg ht0]
      have hw : 0 ≤ t ^ n / (n.factorial : ℝ) := by positivity
      by_cases hn : n < N
      · simp only [g, ite_eq_left_of_eq_true _ _ (eq_true hn)]; nlinarith
      · simp only [g, ite_eq_right_of_eq_false _ _ (eq_false hn), zero_mul, zero_add]
        have := hN n (not_lt.mp hn)
        rw [dist_zero_right] at this
        exact mul_le_mul_of_nonneg_right this.le hw
    have hgs : HasSum g
        (∑ n ∈ range N, ‖b n‖ * (t ^ n / (n.factorial : ℝ)) + ε / 2 * Real.exp t) := by
      refine HasSum.add ?_ ((hexpR t).mul_left _)
      have : HasSum (fun n => (if n < N then ‖b n‖ else 0) * (t ^ n / (n.factorial : ℝ)))
          (∑ n ∈ range N, (if n < N then ‖b n‖ else 0) * (t ^ n / (n.factorial : ℝ))) :=
        hasSum_sum_of_ne_finset_zero (s := range N)
        (f := fun n => (if n < N then ‖b n‖ else 0) * (t ^ n / (n.factorial : ℝ)))
        (fun n hn => by simp only [Finset.mem_range] at hn; simp [hn])
      convert this using 1
      refine sum_congr rfl fun n hn => ?_
      simp [Finset.mem_range.mp hn]
    have hsb := hsumm b B hB' t ht0
    calc ‖(Real.exp (-t) : ℂ) * ∑' n, b n * (t : ℂ) ^ n / (n.factorial : ℂ)‖
        = Real.exp (-t) * ‖∑' n, b n * (t : ℂ) ^ n / (n.factorial : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-t) * (∑ n ∈ range N, ‖b n‖ * (t ^ n / (n.factorial : ℝ)) +
            ε / 2 * Real.exp t) := by
          gcongr
          exact tsum_of_norm_bounded hgs hgle
      _ = Real.exp (-t) * ∑ n ∈ range N, ‖b n‖ * (t ^ n / (n.factorial : ℝ)) + ε / 2 := by
          rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ < ε := by linarith
  refine (hmain.add_const s).congr' ?_ |>.trans (by rw [zero_add])
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs1 := (hsumm b B hB' t ht).hasSum
  have hs2 := (hexpC t).mul_left s
  have hsum : ∑' n, c n * (t : ℂ) ^ n / (n.factorial : ℂ) =
      ∑' n, b n * (t : ℂ) ^ n / (n.factorial : ℂ) + s * (Real.exp t : ℂ) := by
    refine (((hs1.add hs2).congr_fun fun n => ?_).tsum_eq).symm.symm
    simp only [b]; ring
  rw [hsum, mul_add, ← mul_assoc, mul_comm _ s, mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]

namespace AbelMean

open Polynomial

/-- The exponential sampling mesh tends to the endpoint of Abel summation. -/
private theorem tendsto_exp_neg_natCast_inv {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.exp (-t * (n : ℝ)⁻¹)) atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have ht0 : Tendsto (fun n : ℕ => -t * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto
          (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul (-t)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp ht0
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht)
      (inv_pos.mpr (Nat.cast_pos.mpr hn)))

/-- Abel convergence gives exponential moments sampled at a positive scale. -/
private theorem tendsto_tsum_exp_weight {a : ℕ → ℝ} {s : ℝ}
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 s))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑' k, a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k)
      atTop (𝓝 (s / t)) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hquot : Tendsto (fun n : ℕ => (1 - Real.exp (-t * (n : ℝ)⁻¹)) / (n : ℝ)⁻¹)
      atTop (𝓝 t) := by
    simpa only [Function.comp_def, ← neg_div, neg_sub, neg_neg] using
      ((Real.tendsto_exp_mul_sub_one_div (-t)).comp hr).neg
  refine ((hA.comp (tendsto_exp_neg_natCast_inv ht)).div hquot ht.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (inv_pos.mpr h0)))
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_div_eq_mul_div]
  have heq :
      (1 - Real.exp (-t * (n : ℝ)⁻¹)) *
            (∑' k, a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k) * (n : ℝ)⁻¹ =
        ((n : ℝ)⁻¹ * ∑' k, a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k) *
          (1 - Real.exp (-t * (n : ℝ)⁻¹)) := by ring
  rw [heq, mul_div_cancel_right₀ _ he.ne']

/-- A polynomial test of the sampled weights is a finite sum of exponential moments. -/
private theorem summable_polynomial_weight {a : ℕ → ℝ}
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun k => a k * x ^ k)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (Q : ℝ[X]) :
    Summable (fun k => a k * x ^ k * Q.eval (x ^ k)) ∧
      (∑' k, a k * x ^ k * Q.eval (x ^ k)) =
        ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * ∑' k, a k * (x ^ (j + 1)) ^ k := by
  have hterm (j : ℕ) : Summable (fun k => Q.coeff j * (a k * (x ^ (j + 1)) ^ k)) :=
    (hsum _ ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero j)⟩).mul_left _
  have hEq (k : ℕ) : a k * x ^ k * Q.eval (x ^ k) =
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (a k * (x ^ (j + 1)) ^ k) := by
    rw [Polynomial.eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_mul, show (j + 1) * k = k + k * j by ring, pow_add]
    ring
  simp_rw [hEq]
  refine ⟨summable_sum fun j _ => hterm j, ?_⟩
  rw [Summable.tsum_finsetSum fun j _ => hterm j]
  simp_rw [tsum_mul_left]

/-- Polynomial tests converge to their integral on the unit interval. -/
private theorem tendsto_tsum_polynomial_weight {a : ℕ → ℝ} {s : ℝ}
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun k => a k * x ^ k)
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 s))
    {t : ℝ} (ht : 0 < t) (Q : ℝ[X]) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑' k,
      a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k * Q.eval (Real.exp (-t * (n : ℝ)⁻¹) ^ k))
      atTop (𝓝 (s / t * ∫ u in (0 : ℝ)..1, Q.eval u)) := by
  have hval : s / t * (∫ u in (0 : ℝ)..1, Q.eval u) =
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (s / (t * ((j : ℝ) + 1))) := by
    rw [Q.integral_eval_eq_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ht.ne', hj]
  rw [hval]
  refine (tendsto_finsetSum (range (Q.natDegree + 1)) fun j _ =>
    (tendsto_tsum_exp_weight hA (t := t * ((j : ℝ) + 1)) (by positivity)).const_mul
      (Q.coeff j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let x := Real.exp (-t * (n : ℝ)⁻¹)
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (inv_pos.mpr (Nat.cast_pos.mpr hn)))⟩
  change _ = (n : ℝ)⁻¹ * ∑' k, a k * x ^ k * Q.eval (x ^ k)
  rw [(summable_polynomial_weight hsum hx Q).2, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hp : x ^ (j + 1) = Real.exp (-(t * ((j : ℝ) + 1)) * (n : ℝ)⁻¹) := by
    dsimp only [x]
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [hp]
  ring

/-- The polynomial estimates imply convergence of the samples truncated at a fixed cutoff. -/
private theorem tendsto_tsum_indicator_weight {a : ℕ → ℝ} {s : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun k => a k * x ^ k)
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 s))
    {t b : ℝ} (ht : 0 < t) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑' k, a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k *
        (if b ≤ Real.exp (-t * (n : ℝ)⁻¹) ^ k then (1 : ℝ) else 0))
      atTop (𝓝 (s / t * (1 - b))) := by
  let L := s / t
  have hL : 0 ≤ L := ge_of_tendsto' (tendsto_tsum_exp_weight hA ht) fun n =>
    mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity [ha k])
  have hmem {n : ℕ} (hn : 0 < n) :
      Real.exp (-t * (n : ℝ)⁻¹) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht)
      (inv_pos.mpr (Nat.cast_pos.mpr hn)))⟩
  have hind {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      Summable fun k => a k * x ^ k * (if b ≤ x ^ k then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (by positivity [ha k, hx.1]) (by split_ifs <;> norm_num))
      (fun k => mul_le_of_le_one_right (by positivity [ha k, hx.1]) (by split_ifs <;> norm_num))
      (hsum x hx)
  change Tendsto _ _ (𝓝 (L * (1 - b)))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun d hd => ?_⟩
  · let η := (L * (1 - b) - c) / (L + 1)
    have hη : 0 < η := div_pos (sub_pos.mpr hc) (by positivity)
    have hLη : L * η < L * (1 - b) - c := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨Q, hQ, hQi⟩ := TauCeti.exists_polynomial_le_indicator hb0 hb1 hη
    have hi : c < L * ∫ u in (0 : ℝ)..1, Q.eval u := by nlinarith
    filter_upwards [(tendsto_tsum_polynomial_weight hsum hA ht Q).eventually (lt_mem_nhds hi),
      eventually_gt_atTop (0 : ℕ)] with n hnP hn
    let x := Real.exp (-t * (n : ℝ)⁻¹)
    have hx : x ∈ Ioo (0 : ℝ) 1 := hmem hn
    refine hnP.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (summable_polynomial_weight hsum hx Q).1.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left
        (hQ _ ⟨pow_nonneg hx.1.le _, pow_le_one₀ hx.1.le hx.2.le⟩) (by positivity [ha k, hx.1]))
      (hind hx)
  · let η := (d - L * (1 - b)) / (L + 1)
    have hη : 0 < η := div_pos (sub_pos.mpr hd) (by positivity)
    have hLη : L * η < d - L * (1 - b) := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨Q, hQ, hQi⟩ := TauCeti.exists_polynomial_ge_indicator hb1.le hη
    have hi : L * ∫ u in (0 : ℝ)..1, Q.eval u < d := by nlinarith
    filter_upwards [(tendsto_tsum_polynomial_weight hsum hA ht Q).eventually (gt_mem_nhds hi),
      eventually_gt_atTop (0 : ℕ)] with n hnP hn
    let x := Real.exp (-t * (n : ℝ)⁻¹)
    have hx : x ∈ Ioo (0 : ℝ) 1 := hmem hn
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_lt hnP
    exact (hind hx).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left
        (hQ _ ⟨pow_nonneg hx.1.le _, pow_le_one₀ hx.1.le hx.2.le⟩) (by positivity [ha k, hx.1]))
      (summable_polynomial_weight hsum hx Q).1

/-- The cutoff at exp(-t) selects exactly the terms through n of the sampled series. -/
private theorem tendsto_sum_exp_weight {a : ℕ → ℝ} {s : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun k => a k * x ^ k)
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 s))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range (n + 1),
        a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k)
      atTop (𝓝 (s / t * (1 - Real.exp (-t)))) := by
  refine (tendsto_tsum_indicator_weight ha hsum hA ht (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htiff (k : ℕ) : Real.exp (-t) ≤ Real.exp (-t * (n : ℝ)⁻¹) ^ k ↔ k ≤ n := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, show
      (k : ℝ) * (-t * (n : ℝ)⁻¹) = -(t * (k / (n : ℝ))) by ring, neg_le_neg_iff,
      mul_le_iff_le_one_right ht, div_le_one hn0]
    exact Nat.cast_le
  simp only [htiff]
  rw [tsum_eq_sum (s := range (n + 1)) (fun k hk => by
    have : ¬ k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    rw [ite_eq_right this, mul_zero])]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_one]

/-- The sampled exponential means bound the Cesàro means of a nonnegative sequence. -/
private theorem tendsto_cesaro_nonneg {a : ℕ → ℝ} {s : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun k => a k * x ^ k)
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' k, a k * x ^ k) (𝓝[<] 1) (𝓝 s)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range (n + 1), a k) / (n + 1)) atTop (𝓝 s) := by
  let A (n : ℕ) := (n : ℝ)⁻¹ * ∑ k ∈ range (n + 1), a k
  let W (t : ℝ) (n : ℕ) := (n : ℝ)⁻¹ * ∑ k ∈ range (n + 1),
    a k * Real.exp (-t * (n : ℝ)⁻¹) ^ k
  let L (t : ℝ) := s / t * (1 - Real.exp (-t))
  have hW {t : ℝ} (ht : 0 < t) : Tendsto (W t) atTop (𝓝 (L t)) :=
    tendsto_sum_exp_weight ha hsum hA ht
  have hbound {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop,
      W t n ≤ A n ∧ A n ≤ Real.exp t * W t n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let q := Real.exp (-t * (n : ℝ)⁻¹)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (inv_nonneg.mpr hn0.le))
    have hqk {k : ℕ} (hk : k ∈ range (n + 1)) : Real.exp (-t) ≤ q ^ k := by
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
      dsimp only [q]
      rw [← Real.exp_nat_mul, Real.exp_le_exp, show
        (k : ℝ) * (-t * (n : ℝ)⁻¹) = -(t * (k / (n : ℝ))) by ring, neg_le_neg_iff]
      exact mul_le_of_le_one_right ht.le ((div_le_one hn0).2 hk')
    constructor
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun k _ => mul_le_of_le_one_right (ha k) (pow_le_one₀ hq0 hq1))
        (by positivity)
    · dsimp only [A, W]
      rw [mul_left_comm (Real.exp t) ((n : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk => ?_
      calc a k = Real.exp t * (a k * Real.exp (-t)) := by
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hqk hk) (ha k))
          (Real.exp_nonneg _)
  have hlimit : Tendsto L (𝓝[>] 0) (𝓝 s) := by
    have h := (Real.tendsto_exp_mul_sub_one_div (-1)).neg.mono_left (nhdsGT_le_nhdsNE 0)
    have h' : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
      simpa only [neg_one_mul, ← neg_div, neg_sub, neg_neg] using h
    refine ((h'.const_mul s).congr fun t => ?_).trans (by rw [mul_one])
    dsimp only [L]
    ring
  have hlimit' : Tendsto (fun t => Real.exp t * L t) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa only [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).mul hlimit
  have hces : Tendsto A atTop (𝓝 s) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun d hd => ?_⟩
    · obtain ⟨t, htc, (ht : 0 < t)⟩ :=
        ((hlimit.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
      filter_upwards [(hW ht).eventually (lt_mem_nhds htc), hbound ht] with n h1 h2
      exact h1.trans_le h2.1
    · obtain ⟨t, htd, (ht : 0 < t)⟩ :=
        ((hlimit'.eventually (gt_mem_nhds hd)).and self_mem_nhdsWithin).exists
      filter_upwards [((hW ht).const_mul (Real.exp t)).eventually (gt_mem_nhds htd), hbound ht]
        with n h1 h2
      exact h2.2.trans_lt h1
  have h := hces.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp only [A]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

end AbelMean

/-- DLMF 1.15.56–1.15.57 (Hardy–Littlewood Tauberian theorem): if
`lim_{x→1-} (1 - x) ∑ a_n xⁿ = s` for real `a_n` (the series converging for `0 < x < 1`) and
either `|a_n| ≤ K` for all `n` or `a_n ≥ 0` for all `n`, then
`lim_{n→∞} (a_0 + ⋯ + a_n)/(n + 1) = s`. -/
@[dlmf 1.15.E56, dlmf 1.15.E57]
theorem tendsto_cesaro_of_abel_mean {a : ℕ → ℝ} {s : ℝ}
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hA : Tendsto (fun x : ℝ => (1 - x) * ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hb : (∃ K : ℝ, ∀ n, |a n| ≤ K) ∨ ∀ n, 0 ≤ a n) :
    Tendsto (fun n : ℕ => (∑ k ∈ range (n + 1), a k) / (n + 1)) atTop (𝓝 s) := by
  rcases hb with ⟨K, hK⟩ | ha
  · let b (k : ℕ) := a k + K
    have hb (k : ℕ) : 0 ≤ b k := by
      dsimp only [b]
      linarith [(abs_le.mp (hK k)).1]
    have hg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
        HasSum (fun k => K * x ^ k) (K * (1 - x)⁻¹) :=
      (hasSum_geometric_of_lt_one hx.1.le hx.2).mul_left K
    have hbs (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
        HasSum (fun k => b k * x ^ k) ((∑' k, a k * x ^ k) + K * (1 - x)⁻¹) := by
      simpa only [b, add_mul] using (hsum x hx).hasSum.add (hg hx)
    have hB : Tendsto (fun x : ℝ => (1 - x) * ∑' k, b k * x ^ k) (𝓝[<] 1) (𝓝 (s + K)) := by
      refine (hA.add_const K).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      rw [(hbs x hx).tsum_eq]
      have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      field_simp
    have h := (AbelMean.tendsto_cesaro_nonneg hb (fun x hx => (hbs x hx).summable) hB).sub_const K
    rw [add_sub_cancel_right] at h
    refine h.congr fun n => ?_
    simp only [b, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · exact AbelMean.tendsto_cesaro_nonneg ha hsum hA

namespace Littlewood

/-- `(m + 1) x^m (y - x) ≤ y^{m+1} - x^{m+1} ≤ (m + 1) y^m (y - x)` for `0 ≤ x ≤ y`. -/
theorem pow_succ_sub_pow_succ_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    (m + 1) * x ^ m * (y - x) ≤ y ^ (m + 1) - x ^ (m + 1) ∧
      y ^ (m + 1) - x ^ (m + 1) ≤ (m + 1) * y ^ m * (y - x) := by
  rw [← geom_sum₂_mul y x (m + 1)]
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hy : 0 ≤ y := hx.trans hxy
  have hlo : ∀ i ∈ range (m + 1), x ^ m ≤ y ^ i * x ^ (m + 1 - 1 - i) := fun i hi => by
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc x ^ m = x ^ i * x ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      _ ≤ _ := by
        rw [show m + 1 - 1 - i = m - i by omega]
        gcongr
  have hhi : ∀ i ∈ range (m + 1), y ^ i * x ^ (m + 1 - 1 - i) ≤ y ^ m := fun i hi => by
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc _ ≤ y ^ i * y ^ (m - i) := by
          rw [show m + 1 - 1 - i = m - i by omega]
          gcongr
      _ = y ^ m := by rw [← pow_add, Nat.add_sub_cancel' hi']
  constructor
  · have := sum_le_sum hlo
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    exact mul_le_mul_of_nonneg_right this hyx
  · have := sum_le_sum hhi
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    exact mul_le_mul_of_nonneg_right this hyx

/-- If `∑ a_n y^n` converges for `y ∈ (0, 1)`, so does `∑ ((m + 1) a_{m+1} + K) x^m`. -/
theorem summable_deriv_coeff {a : ℕ → ℝ} (K : ℝ)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Summable fun m : ℕ => (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m := by
  set y := (1 + x) / 2
  have hy0 : 0 < y := by simp only [y]; linarith [hx.1]
  have hy1 : y < 1 := by simp only [y]; linarith [hx.2]
  have hxy : x / y < 1 := by rw [div_lt_one hy0]; simp only [y]; linarith [hx.2]
  have hxy0 : 0 ≤ x / y := div_nonneg hx.1.le hy0.le
  have hev : ∀ᶠ m : ℕ in atTop, ‖a (m + 1) * y ^ (m + 1)‖ ≤ 1 :=
    ((hsum y ⟨hy0, hy1⟩).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).norm.eventually
      (ge_mem_nhds (by rw [norm_zero]; exact zero_lt_one))
  have hg : Summable fun m : ℕ => (((m : ℝ) + 1) * (x / y) ^ m) / y := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hxy0] : ‖x / y‖ < 1)
    have h2 := summable_geometric_of_lt_one hxy0 hxy
    simpa only [pow_one, add_mul, one_mul] using (h1.add h2).div_const y
  have hA : Summable fun m : ℕ => ((m : ℝ) + 1) * a (m + 1) * x ^ m := by
    refine hg.of_norm_bounded_eventually_nat ?_
    filter_upwards [hev] with m hm
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hy0.le] at hm
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hx.1.le,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), div_pow, mul_div_assoc',
      div_div, ← pow_succ, le_div_iff₀ (by positivity)]
    calc ((m : ℝ) + 1) * ‖a (m + 1)‖ * x ^ m * y ^ (m + 1)
        = ((m : ℝ) + 1) * x ^ m * (‖a (m + 1)‖ * y ^ (m + 1)) := by ring
      _ ≤ ((m : ℝ) + 1) * x ^ m * 1 := by have := hx.1.le; gcongr
      _ = _ := by ring
  simpa only [add_mul] using hA.add ((summable_geometric_of_lt_one hx.1.le hx.2).mul_left K)

/-- With `c_m = (m + 1) a_{m+1} + K ≥ 0`, `f(t) = ∑ a_n tⁿ` and `ψ(t) = ∑ c_m t^m`, for
`0 < x < y < 1`: `(y - x) ψ(x) ≤ f(y) - f(x) + K log ((1 - x)/(1 - y)) ≤ (y - x) ψ(y)`. -/
theorem sub_mul_tsum_bounds {a : ℕ → ℝ} {K : ℝ}
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) :
    (y - x) * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m ≤
        (∑' n, a n * y ^ n) - (∑' n, a n * x ^ n) + K * (Real.log (1 - x) - Real.log (1 - y)) ∧
      (∑' n, a n * y ^ n) - (∑' n, a n * x ^ n) + K * (Real.log (1 - x) - Real.log (1 - y)) ≤
        (y - x) * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * y ^ m := by
  set c : ℕ → ℝ := fun m => ((m : ℝ) + 1) * a (m + 1) + K
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
  have hshift (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasSum (fun m : ℕ => a (m + 1) * t ^ (m + 1)) ((∑' n, a n * t ^ n) - a 0) := by
    have := (hasSum_nat_add_iff' 1).mpr (hsum t ht).hasSum
    simpa using this
  have hlog (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos ht.1]; exact ht.2)
  have hI : HasSum (fun m : ℕ => c m * (y ^ (m + 1) - x ^ (m + 1)) / ((m : ℝ) + 1))
      ((∑' n, a n * y ^ n) - (∑' n, a n * x ^ n) +
        K * (Real.log (1 - x) - Real.log (1 - y))) := by
    have h := ((hshift y hyI).sub (hshift x hxI)).add
      (((hlog y hyI).sub (hlog x hxI)).mul_left K)
    convert h using 1
    · funext m
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [c]
      field_simp
    · ring
  have hxy' := hxy.le
  constructor
  · refine hasSum_le (fun m => ?_) ((summable_deriv_coeff K hsum hxI).hasSum.mul_left (y - x)) hI
    have hb := (pow_succ_sub_pow_succ_bounds hx.le hxy' m).1
    rw [le_div_iff₀ (by positivity)]
    calc (y - x) * (c m * x ^ m) * ((m : ℝ) + 1) = c m * ((m + 1) * x ^ m * (y - x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (hc m)
  · refine hasSum_le (fun m => ?_) hI ((summable_deriv_coeff K hsum hyI).hasSum.mul_left (y - x))
    have hb := (pow_succ_sub_pow_succ_bounds hx.le hxy' m).2
    rw [div_le_iff₀ (by positivity)]
    calc c m * (y ^ (m + 1) - x ^ (m + 1)) ≤ c m * ((m + 1) * y ^ m * (y - x)) :=
          mul_le_mul_of_nonneg_left hb (hc m)
      _ = _ := by ring

/-- `x ↦ x + δ (1 - x)` tends to `1` from the left as `x → 1⁻`, for `δ < 1`. -/
theorem tendsto_add_mul_one_sub {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun x : ℝ => x + δ * (1 - x)) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun x : ℝ => x + δ * (1 - x)) (𝓝 1) (𝓝 (1 + δ * (1 - 1))) :=
      (continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))).tendsto 1
    rw [sub_self, mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    show x + δ * (1 - x) < 1
    nlinarith

/-- The lower half of `tendsto_one_sub_mul_tsum_deriv`, from the upper inequality of
`sub_mul_tsum_bounds` on `[x - δ(1 - x), x]`. -/
theorem eventually_lt_one_sub_mul_tsum_deriv {a : ℕ → ℝ} {s K : ℝ} (hK : 0 ≤ K)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K)
    {K'' : ℝ} (hK'' : K'' < K) :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), K'' < (1 - x) * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m := by
  set f : ℝ → ℝ := fun x => ∑' n, a n * x ^ n
  set ψ : ℝ → ℝ := fun x => ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 := Ioo_mem_nhdsLT (by norm_num)
  have hcont : Tendsto (fun δ : ℝ => K / (1 + δ)) (𝓝[>] 0) (𝓝 K) := by
    have h : Tendsto (fun δ : ℝ => K / (1 + δ)) (𝓝 0) (𝓝 (K / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
    rw [add_zero, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδK, hδ0, hδ1⟩ := ((hcont.eventually (lt_mem_nhds (show (K + K'') / 2 < K by
    linarith))).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have ht := tendsto_add_mul_one_sub (δ := -δ) (by linarith)
  have hdiff : Tendsto (fun x => (f x - f (x + -δ * (1 - x))) / δ) (𝓝[<] 1) (𝓝 0) := by
    have := (hf.sub (hf.comp ht)).div_const δ
    rwa [sub_self, zero_div] at this
  filter_upwards [hpos, hdiff.eventually (lt_mem_nhds (show -((K - K'') / 2) < 0 by linarith)),
    ht.eventually hpos] with x hx hd hx'
  obtain ⟨-, h2⟩ := sub_mul_tsum_bounds hsum hc hx'.1 (by nlinarith) hx.2
  change f x - f (x + -δ * (1 - x)) +
    K * (Real.log (1 - (x + -δ * (1 - x))) - Real.log (1 - x)) ≤
      (x - (x + -δ * (1 - x))) * ψ x at h2
  have hl : Real.log (1 - (x + -δ * (1 - x))) - Real.log (1 - x) = Real.log (1 + δ) := by
    rw [show 1 - (x + -δ * (1 - x)) = (1 + δ) * (1 - x) by ring,
      Real.log_mul (by linarith) (by linarith [hx.2]), add_sub_cancel_right]
  have hlog : δ / (1 + δ) ≤ Real.log (1 + δ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr (show (0 : ℝ) < 1 + δ by linarith))
    rw [Real.log_inv] at this
    have : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by field_simp; ring
    linarith
  rw [hl, show x - (x + -δ * (1 - x)) = δ * (1 - x) by ring] at h2
  have hK1 : K * (δ / (1 + δ)) ≤ K * Real.log (1 + δ) := mul_le_mul_of_nonneg_left hlog hK
  have h5 : (f x - f (x + -δ * (1 - x))) / δ + K / (1 + δ) ≤ (1 - x) * ψ x := by
    rw [← sub_nonneg]
    have e : (1 - x) * ψ x - ((f x - f (x + -δ * (1 - x))) / δ + K / (1 + δ)) =
        (δ * ((1 - x) * ψ x) - ((f x - f (x + -δ * (1 - x))) + K * (δ / (1 + δ)))) / δ := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) hδ0.le
  linarith

/-- The upper half of `tendsto_one_sub_mul_tsum_deriv`, from the lower inequality of
`sub_mul_tsum_bounds` on `[x, x + δ(1 - x)]`. -/
theorem eventually_one_sub_mul_tsum_deriv_lt {a : ℕ → ℝ} {s K : ℝ} (hK : 0 ≤ K)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K)
    {K' : ℝ} (hK' : K < K') :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), (1 - x) * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m < K' := by
  set f : ℝ → ℝ := fun x => ∑' n, a n * x ^ n
  set ψ : ℝ → ℝ := fun x => ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 := Ioo_mem_nhdsLT (by norm_num)
  have hcont : Tendsto (fun δ : ℝ => K / (1 - δ)) (𝓝[>] 0) (𝓝 K) := by
    have h : Tendsto (fun δ : ℝ => K / (1 - δ)) (𝓝 0) (𝓝 (K / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    rw [sub_zero, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδK, hδ0, hδ1⟩ := ((hcont.eventually (gt_mem_nhds (show K < (K + K') / 2 by
    linarith))).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have ht := tendsto_add_mul_one_sub hδ1
  have hdiff : Tendsto (fun x => (f (x + δ * (1 - x)) - f x) / δ) (𝓝[<] 1) (𝓝 0) := by
    have := ((hf.comp ht).sub hf).div_const δ
    rwa [sub_self, zero_div] at this
  filter_upwards [hpos, hdiff.eventually (gt_mem_nhds (show (0 : ℝ) < (K' - K) / 2 by
    linarith))] with x hx hd
  have hy1 : x + δ * (1 - x) < 1 := by nlinarith
  obtain ⟨h1, -⟩ := sub_mul_tsum_bounds hsum hc hx.1 (by nlinarith) hy1
  change (x + δ * (1 - x) - x) * ψ x ≤ f (x + δ * (1 - x)) - f x +
    K * (Real.log (1 - x) - Real.log (1 - (x + δ * (1 - x)))) at h1
  have hl : Real.log (1 - x) - Real.log (1 - (x + δ * (1 - x))) = -Real.log (1 - δ) := by
    rw [show 1 - (x + δ * (1 - x)) = (1 - δ) * (1 - x) by ring,
      Real.log_mul (by linarith) (by linarith [hx.2])]
    ring
  have hlog : -Real.log (1 - δ) ≤ δ / (1 - δ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr (show (0 : ℝ) < 1 - δ by linarith))
    rw [Real.log_inv] at this
    have : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp; ring
    linarith
  rw [hl, show x + δ * (1 - x) - x = δ * (1 - x) by ring] at h1
  have hK1 : K * -Real.log (1 - δ) ≤ K * (δ / (1 - δ)) := mul_le_mul_of_nonneg_left hlog hK
  have h5 : (1 - x) * ψ x ≤ (f (x + δ * (1 - x)) - f x) / δ + K / (1 - δ) := by
    rw [← sub_nonneg]
    have e : (f (x + δ * (1 - x)) - f x) / δ + K / (1 - δ) - (1 - x) * ψ x =
        ((f (x + δ * (1 - x)) - f x) + K * (δ / (1 - δ)) - δ * ((1 - x) * ψ x)) / δ := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) hδ0.le
  linarith

/-- The Tauberian derivative estimate: with `c_m = (m + 1) a_{m+1} + K ≥ 0`, if
`∑ a_n xⁿ → s` as `x → 1⁻`, then `(1 - x) ∑ c_m x^m → K`. (The coefficients of
`f'(x) + K/(1 - x)` are nonnegative, so it increases, and `f(y) - f(x) → 0`.) -/
theorem tendsto_one_sub_mul_tsum_deriv {a : ℕ → ℝ} {s K : ℝ} (hK : 0 ≤ K)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m)
      (𝓝[<] 1) (𝓝 K) :=
  tendsto_order.2 ⟨fun _ h => eventually_lt_one_sub_mul_tsum_deriv hK hsum hf hc h,
    fun _ h => eventually_one_sub_mul_tsum_deriv_lt hK hsum hf hc h⟩

/-- Under the hypotheses of `tendsto_one_sub_mul_tsum_deriv`, the Cesàro means of `n a_n` tend to
`0` (Karamata's theorem applied to the nonnegative sequence `n a_n + K`). -/
theorem tendsto_cesaro_mul_self {a : ℕ → ℝ} {s K : ℝ} (hK : 0 ≤ K)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K) :
    Tendsto (fun N : ℕ => (∑ k ∈ range (N + 1), (k : ℝ) * a k) / (N + 1)) atTop (𝓝 0) := by
  set c : ℕ → ℝ := fun n => n * a n + K
  have hc0 (n : ℕ) : 0 ≤ c n := by
    rcases n with _ | m
    · simpa [c] using hK
    · simpa [c] using hc m
  have hsplit (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasSum (fun n => c n * x ^ n)
      (K + x * ∑' m : ℕ, (((m : ℝ) + 1) * a (m + 1) + K) * x ^ m) := by
    have h := ((summable_deriv_coeff K hsum hx).hasSum.mul_left x)
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [range_one, sum_singleton, c, CharP.cast_eq_zero, zero_mul, zero_add, pow_zero,
      mul_one, add_sub_cancel_left]
    convert h using 1
    funext m
    push_cast
    ring
  have hA : Tendsto (fun x : ℝ => (1 - x) * ∑' n, c n * x ^ n) (𝓝[<] 1) (𝓝 K) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (a := 1)))).mul (tendsto_const_nhds (x := K)) |>.add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)) (a := 1))).mul
        (tendsto_one_sub_mul_tsum_deriv hK hsum hf hc))
    rw [sub_self, zero_mul, zero_add, one_mul] at h
    refine h.congr' ?_
    filter_upwards [(Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      x ∈ Ioo (0 : ℝ) 1)] with x hx
    rw [(hsplit x hx).tsum_eq]
    simp only [id]
    ring
  have h := tendsto_cesaro_of_abel_mean (fun x hx => (hsplit x hx).summable) hA (Or.inr hc0)
  have h2 := h.sub_const K
  rw [sub_self] at h2
  refine h2.congr fun N => ?_
  simp only [c, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The tail estimate in Tauber's theorem: if `|n e_n| ≤ ε` for `n ≥ N ≥ 1` and
`x = N/(N + 1)`, then `|∑_{n ≥ N} e_n xⁿ| ≤ 2ε`. -/
theorem abs_tsum_tail_le {e : ℕ → ℝ} {ε : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (he : ∀ n, N ≤ n → |(n : ℝ) * e n| ≤ ε) :
    |∑' n, e (n + N) * ((N : ℝ) / (N + 1)) ^ (n + N)| ≤ 2 * ε := by
  set x : ℝ := (N : ℝ) / (N + 1)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans (he N le_rfl)
  have hb (n : ℕ) : ‖e (n + N) * x ^ (n + N)‖ ≤ ε / N * x ^ n := by
    have h1 := he (n + N) (by omega)
    have hnN : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + N)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + N : ℕ) : ℝ))] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _), pow_add]
    have hen : |e (n + N)| ≤ ε / N := by
      rw [le_div_iff₀ (by positivity)]
      calc |e (n + N)| * N ≤ |e (n + N)| * ((n + N : ℕ) : ℝ) := by gcongr
        _ ≤ ε := by linarith
    calc |e (n + N)| * (x ^ n * x ^ N) ≤ ε / N * (x ^ n * 1) := by
          gcongr
          exact pow_le_one₀ hx0 hx1.le
      _ = _ := by ring
  have hgs := (summable_geometric_of_lt_one hx0 hx1).mul_left (ε / N)
  have hs : Summable fun n => ‖e (n + N) * x ^ (n + N)‖ :=
    hgs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs).trans ?_
  refine (Summable.tsum_le_tsum hb hs hgs).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  have : (1 - x)⁻¹ = N + 1 := by
    simp only [x]
    field_simp
    ring
  rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The head estimate in Tauber's theorem: for `x = N/(N + 1)`,
`|∑_{n < N} e_n (1 - xⁿ)| ≤ N⁻¹ ∑_{n < N} |n e_n|`. -/
theorem abs_sum_head_le (e : ℕ → ℝ) (N : ℕ) :
    |∑ n ∈ range N, e n * (1 - ((N : ℝ) / (N + 1)) ^ n)| ≤
      (N : ℝ)⁻¹ * ∑ n ∈ range N, |(n : ℝ) * e n| := by
  set x : ℝ := (N : ℝ) / (N + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1x : 1 - x = (N + 1 : ℝ)⁻¹ := by simp only [x]; field_simp; ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hb : 1 - x ^ n ≤ n * (1 - x) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) n
    rw [add_sub_cancel] at this
    linarith
  have hb0 : 0 ≤ 1 - x ^ n := sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
  rw [abs_mul, abs_of_nonneg hb0, abs_mul, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hn
  have : (1 - x) ≤ (N : ℝ)⁻¹ := by
    rw [h1x]; exact inv_anti₀ (by exact_mod_cast hN) (by linarith)
  calc |e n| * (1 - x ^ n) ≤ |e n| * (n * (N : ℝ)⁻¹) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
    _ = _ := by ring

/-- Tauber's theorem: if `∑ e_n xⁿ → s` as `x → 1⁻` and `n e_n → 0`, then `∑ e_n = s`. -/
theorem tendsto_of_abel_of_mul_tendsto_zero {e : ℕ → ℝ} {s : ℝ}
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => e n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, e n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (he : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ range N, e n) atTop (𝓝 s) := by
  set x : ℕ → ℝ := fun N => (N : ℝ) / (N + 1)
  have hxI : ∀ᶠ N in atTop, x N ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨by positivity, by simp only [x]; rw [div_lt_one (by positivity)]; linarith [hN']⟩
  have hx : Tendsto x atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_natCast_div_add_atTop 1)
      (hxI.mono fun N h => h.2)
  set tail : ℕ → ℝ := fun N => ∑' n, e (n + N) * x N ^ (n + N)
  have htail : Tendsto tail atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp he (ε / 3) (by positivity)
    refine ⟨max N0 1, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    refine (abs_tsum_tail_le (ε := ε / 3) (le_of_max_le_right hN) fun n hn => ?_).trans_lt
      (by linarith)
    have := hN0 n ((le_of_max_le_left hN).trans hn)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hhead : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, |(n : ℝ) * e n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using he.abs.cesaro
  have hD : Tendsto (fun N => ∑ n ∈ range N, e n - ∑' n, e n * x N ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero, add_zero] using hhead.add htail.abs)
    filter_upwards [hxI] with N hN
    rw [← (hsum (x N) hN).sum_add_tsum_nat_add N, Real.norm_eq_abs]
    have h := abs_sum_head_le e N
    have e1 : ∑ n ∈ range N, e n - (∑ n ∈ range N, e n * x N ^ n + tail N) =
        ∑ n ∈ range N, e n * (1 - ((N : ℝ) / (N + 1)) ^ n) - tail N := by
      simp only [x, mul_sub, mul_one, sum_sub_distrib]
      ring
    rw [e1]
    exact (abs_sub _ _).trans (add_le_add h le_rfl)
  simpa using hD.add (hf.comp hx)

/-- `∑ b_n xⁿ = (1 - x) ∑ S_n xⁿ` for the partial sums `S_n = b_0 + ⋯ + b_n`. -/
theorem hasSum_mul_pow_of_partialSum {b : ℕ → ℝ} {x T : ℝ}
    (h : HasSum (fun n => (∑ k ∈ range (n + 1), b k) * x ^ n) T) :
    HasSum (fun n => b n * x ^ n) ((1 - x) * T) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  convert h1.sub (h.mul_left x) using 1
  · funext n
    simp only [sum_range_succ (n := n + 1), pow_succ]
    ring
  · simp only [range_one, sum_singleton, zero_add, pow_zero, mul_one]
    ring

/-- The Abel means `(1 - x) ∑ u_n xⁿ` of a null sequence tend to `0` as `x → 1⁻`. -/
theorem tendsto_one_sub_mul_tsum_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' n, u n * x ^ n) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  set b : ℕ → ℝ := fun n => u n - if n = 0 then 0 else u (n - 1)
  have hS (n : ℕ) : ∑ k ∈ range (n + 1), b k = u n := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [sum_range_succ, ih]; simp [b]
  have hb : Tendsto (fun n => ∑ k ∈ range n, b k) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [hS] using hu
  refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb).congr' ?_
  filter_upwards [(Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝[<] (1 : ℝ),
    x ∈ Ioo (0 : ℝ) 1)] with x hx
  have hsu : Summable fun n => u n * x ^ n := by
    refine ((summable_geometric_of_lt_one hx.1.le hx.2).mul_left C).of_norm_bounded fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx.1.le]
    exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (pow_nonneg hx.1.le _)
  refine (hasSum_mul_pow_of_partialSum ?_).tsum_eq
  simpa only [hS] using hsu.hasSum

/-- The power-series form of `s_N = ∑_{n ≤ N} e_n + u_N`: for bounded `e`, `u` and
`|e_0 + ⋯ + e_N| ≤ D (N + 1)`, `∑ e_n xⁿ = ∑ a_n xⁿ - (1 - x) ∑ u_n xⁿ` on `(0, 1)`. -/
theorem tsum_mul_pow_eq_of_partialSum_eq {a e u : ℕ → ℝ} {C D : ℝ}
    (hsplit : ∀ N, ∑ k ∈ range (N + 1), a k = ∑ k ∈ range (N + 1), e k + u N)
    (heb : ∀ n, |e n| ≤ D) (hEb : ∀ N : ℕ, |∑ k ∈ range (N + 1), e k| ≤ D * (N + 1))
    (hC : ∀ n, ‖u n‖ ≤ C) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Summable (fun n => e n * x ^ n) ∧
      ∑' n, e n * x ^ n = ∑' n, a n * x ^ n - (1 - x) * ∑' n, u n * x ^ n := by
  have hx0 := hx.1.le
  have hg := summable_geometric_of_lt_one hx0 hx.2
  have hng := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_of_nonneg hx0]; exact hx.2 : ‖x‖ < 1)
  have hse : Summable fun n => e n * x ^ n := by
    refine (hg.mul_left D).of_norm_bounded fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx0, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (heb n) (pow_nonneg hx0 _)
  have hsE : Summable fun n => (∑ k ∈ range (n + 1), e k) * x ^ n := by
    refine ((hng.add hg).mul_left D).of_norm_bounded fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx0, Real.norm_eq_abs, pow_one]
    calc |∑ k ∈ range (n + 1), e k| * x ^ n ≤ D * (n + 1) * x ^ n :=
          mul_le_mul_of_nonneg_right (hEb n) (pow_nonneg hx0 _)
      _ = _ := by ring
  have hsu : Summable fun n => u n * x ^ n := by
    refine (hg.mul_left C).of_norm_bounded fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hx0 _)
  have ha := hasSum_mul_pow_of_partialSum (b := a)
    (by simpa only [hsplit, add_mul] using hsE.hasSum.add hsu.hasSum)
  have he' := hasSum_mul_pow_of_partialSum hsE.hasSum
  refine ⟨hse, ?_⟩
  rw [ha.tsum_eq, he'.tsum_eq]
  ring

/-- Littlewood's theorem in real form, from Tauber's second theorem: the Cesàro means `u_N` of
`n a_n` tend to `0`, and `s_N = ∑_{n ≤ N} e_n + u_N` with `e_n = u_n / n` for `n ≥ 1`. -/
theorem tendsto_partialSum_of_abel_real {a : ℕ → ℝ} {s K : ℝ} (hK : 0 ≤ K)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n)
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s))
    (hc : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * a (m + 1) + K) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), a k) atTop (𝓝 s) := by
  set u : ℕ → ℝ := fun N => (∑ k ∈ range (N + 1), (k : ℝ) * a k) / (N + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_cesaro_mul_self hK hsum hf hc
  set e : ℕ → ℝ := fun n => if n = 0 then a 0 else u n / n
  have hsplit (N : ℕ) : ∑ k ∈ range (N + 1), a k = ∑ k ∈ range (N + 1), e k + u N := by
    induction N with
    | zero => simp [e, u]
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ (n := N + 1)]
      have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((N : ℝ) + 1 + 1) ≠ 0 := by positivity
      simp only [e, u, Nat.add_one_ne_zero, ↓reduceIte, sum_range_succ (n := N + 1)]
      push_cast
      field_simp
      ring
  have hne : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn0 : n ≠ 0 := by omega
    simp only [e, hn0, ↓reduceIte]
    field_simp
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨0, rfl⟩)
  have heb (n : ℕ) : |e n| ≤ |a 0| + C := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [e, hC0]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [e, hn.ne', ↓reduceIte, abs_div, Nat.abs_cast]
    rw [div_le_iff₀ (by positivity)]
    have := hC _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (a 0)]
  have hEb (N : ℕ) : |∑ k ∈ range (N + 1), e k| ≤ (|a 0| + C) * (N + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun k _ => heb k).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring_nf
    rfl
  have hident (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
    tsum_mul_pow_eq_of_partialSum_eq hsplit heb hEb (fun n => hC _ ⟨n, rfl⟩) hx
  have hfe : Tendsto (fun x : ℝ => ∑' n, e n * x ^ n) (𝓝[<] 1) (𝓝 s) := by
    have h := hf.sub (tendsto_one_sub_mul_tsum_of_tendsto_zero hu)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [(Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      x ∈ Ioo (0 : ℝ) 1)] with x hx
    exact ((hident x hx).2).symm
  have hT := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_of_abel_of_mul_tendsto_zero (fun x hx => (hident x hx).1) hfe hne)
  simpa only [hsplit, add_zero] using hT.add hu

end Littlewood

/-- DLMF 1.15.54–1.15.55 (Littlewood's Tauberian theorem): if `∑ a_n = s (A)` for real `a_n`
and `a_n > -K/n` for `n > 0` with a constant `K > 0`, then `∑ a_n = s`. -/
@[dlmf 1.15.E54, dlmf 1.15.E55]
theorem tendsto_of_hasAbelSum_of_lower_bound {a : ℕ → ℝ} {s : ℝ} {K : ℝ} (hK : 0 < K)
    (hA : HasAbelSum (fun n => (a n : ℂ)) s) (hb : ∀ n : ℕ, 0 < n → -K / n < a n) :
    Tendsto (fun n => ∑ k ∈ range (n + 1), a k) atTop (𝓝 s) := by
  rw [hasAbelSum_iff_complex] at hA
  have hcast (x : ℝ) : (fun n => (a n : ℂ) * (x : ℂ) ^ n) = fun n => ((a n * x ^ n : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  have hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n => a n * x ^ n := fun x hx =>
    Complex.summable_ofReal.mp (hcast x ▸ hA.1 x hx)
  have hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s) := by
    have h := (Complex.continuous_re.tendsto _).comp hA.2
    rw [Complex.ofReal_re] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, hcast x, ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine Littlewood.tendsto_partialSum_of_abel_real hK.le hsum hf fun m => ?_
  have h := hb (m + 1) m.succ_pos
  push_cast at h
  rw [div_lt_iff₀' (by positivity)] at h
  linarith

end DLMF.AlgebraicAnalytic
