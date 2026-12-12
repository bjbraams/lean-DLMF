/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Bell.GeneratingFunctions
import DLMF.Combinatorics.BellSaddle.SharpError
import DLMF.Gamma.Asymptotics.Stirling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bell numbers

The Bell numbers of DLMF §26.7. DLMF's Bell number `B(n)` (the number of partitions of
`{1, …, n}`) is Mathlib's `Nat.bell n`, defined there by the recurrence 26.7.6
(`Nat.bell_succ`); no new definition is made.

## Main results

* `card_finpartition_eq_bell`: `B(n)` is the number of partitions of `{1, …, n}` (DLMF §26.7(i)).
* `bell_eq_sum_stirlingSecond`: `B(n) = ∑_k S(n, k)` (DLMF 26.7.2).
* `bell_eq_sum_mul_sum`: the finite sum 26.7.3, for `n ≥ 1`.
* `hasSum_pow_div_factorial`, `bell_eq_exp_neg_one_mul_tsum`, `bell_eq_one_add_floor`:
  Dobiński's formula and its floor form (DLMF 26.7.4).
* `hasSum_bell_div_factorial`: the exponential generating function `exp(eˣ - 1)` (DLMF 26.7.5).
* `bell_succ_eq_sum`: `B(n+1) = ∑_k C(n, k) B(k)` (DLMF 26.7.6).
* `bell_isBigO`, `existsUnique_mul_log_eq`: the asymptotic form of `B(n)` with `N ln N = n`
  (DLMF 26.7.7, 26.7.8).

## Implementation notes

**Source corrections (implicit conditions).** 26.7.3 (`B(n) = ∑_{k=1}^m kⁿ/k! ∑_{j=0}^{m-k}
(-1)^j/j!`, `m ≥ n`) and the first form of 26.7.4 (Dobiński, `B(n) = e⁻¹ ∑_{k=1}^∞ kⁿ/k!`)
fail for `n = 0` (e.g. `m = 2` gives `1/2`, Dobiński gives `1 - e⁻¹`): the omitted `k = 0`
term `0⁰/0! = 1` matters only there. Both are stated for `n ≥ 1`, together with the `k = 0`
forms valid for all `n`. The floor form of 26.7.4 holds for all `n ≥ 0`.
-/

public noncomputable section

open Filter Asymptotics
open scoped Real Topology

namespace DLMF.Combinatorics

open BellSaddle

/-- Logarithmic remainder in Stirling’s formula. -/
private def stirlingLogError (n : ℕ) : ℝ :=
  Real.log n.factorial -
    (((n : ℝ) + 1 / 2) * Real.log n - n + Real.log (2 * π) / 2)

/-- Stirling’s logarithmic error is of reciprocal order. -/
private theorem stirlingLogError_isBigO :
    stirlingLogError =O[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) - 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).congr
      fun n => by ring
  have H := (DLMF.Gamma.log_Gamma_stirling 0 (x := 2) (by norm_num)).comp_tendsto ht
  have hF : (fun n : ℕ => Real.log (Real.Gamma ((n : ℝ) - 2 + 2)) -
      ((((n : ℝ) - 2 + 2) - 1 / 2) * Real.log ((n : ℝ) - 2 + 2) -
        ((n : ℝ) - 2 + 2) + 1 / 2 * Real.log (2 * π) +
        ∑ k ∈ Finset.Icc 1 (0 : ℕ), (bernoulli (2 * k) : ℝ) /
          ((2 * k) * (2 * k - 1) * ((n : ℝ) - 2 + 2) ^ (2 * k - 1)))) =ᶠ[atTop]
      stirlingLogError := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hfac : Real.log ((1 + m).factorial : ℝ) =
        Real.log (1 + (m : ℝ)) + Real.log m.factorial := by
      rw [Nat.add_comm 1 m, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul (by positivity) (by positivity), add_comm (m : ℝ) 1]
    have hgamma : Real.Gamma (1 + (m : ℝ)) = m.factorial := by
      rw [add_comm, Real.Gamma_nat_eq_factorial]
    dsimp only [stirlingLogError]
    simp only [sub_add_cancel, Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0),
      Finset.sum_empty, add_zero, hfac, Nat.cast_add, Nat.cast_one, hgamma]
    ring
  have hH : stirlingLogError =O[atTop] (fun n : ℕ => ((n : ℝ) - 2)⁻¹) := by
    simpa [Real.rpow_neg_one, Function.comp_def] using H.congr' hF (EventuallyEq.refl _ _)
  refine hH.trans (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 2 := by linarith
  have hp' : 0 < (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hp'.le)]
  simp only [← one_div, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ hp hp']
  linarith

/-- The saddle parameter eventually exceeds or equals one. -/
private theorem saddle_r_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (value n) :=
  tendsto_log_value_atTop.eventually (eventually_ge_atTop 1)

/-- The reciprocal index is controlled by the reciprocal saddle. -/
private theorem inv_natCast_isBigO_inv_saddle :
    (fun n : ℕ => (n : ℝ)⁻¹) =O[atTop] fun n : ℕ => (value n)⁻¹ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [saddle_r_ge_one] with n hn
  have hv := value_spec n
  have hV : 0 < value n := by linarith
  have hN : value n ≤ n := by nlinarith [mul_nonneg hV.le (sub_nonneg.mpr hn)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    Real.norm_of_nonneg (inv_nonneg.mpr hV.le), one_mul]
  exact (inv_le_inv₀ (hV.trans_le hN) hV).mpr hN

/-- The reciprocal saddle fits the classical error scale. -/
private theorem inv_saddle_isBigO_mainError :
    (fun n : ℕ => (value n)⁻¹) =O[atTop]
      fun n : ℕ => Real.sqrt (Real.log n) / Real.sqrt n := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [saddle_r_ge_one] with n hn
  let r := Real.log (value n)
  have hv := value_spec n
  have hV : 0 < value n := by linarith
  have hr : 1 ≤ r := hn
  have hEq : value n * r = n := hv.2
  have hN : value n ≤ n := by nlinarith [mul_nonneg hV.le (sub_nonneg.mpr hr)]
  have hn0 := hV.trans_le hN
  have hlog : r ≤ Real.log n := Real.log_le_log hV hN
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (hv.1.trans hN)
  have hr0 : 0 ≤ r := by linarith
  have hrl : r ≤ n := hlog.trans ((Real.log_le_sub_one_of_pos hn0).trans (sub_le_self _ one_pos.le))
  have hp : r ^ 2 ≤ Real.log n * n := by
    rw [pow_two]
    exact mul_le_mul hlog hrl hr0 hl0
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hr0, Real.sqrt_mul hl0] at hs
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hV.le),
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt (Real.log n) / Real.sqrt n), one_mul]
  rw [← one_div, div_le_div_iff₀ hV (Real.sqrt_pos.mpr hn0), one_mul]
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hr)).mp
  calc r * Real.sqrt n ≤ (Real.sqrt (Real.log n) * Real.sqrt n) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)
    _ = r * (Real.sqrt (Real.log n) * value n) := by
         rw [mul_assoc, ← pow_two, Real.sq_sqrt hn0.le, ← hEq]
         ring

/-- Exponential correction relating the classical and sharp Bell ratios. -/
private theorem classicalRatio_eq_sharpRatio_mul_exp {n : ℕ} (hr : 1 ≤ Real.log (value n)) :
    (Nat.bell n : ℝ) /
        (value n ^ n * Real.exp (value n - n - 1) / Real.sqrt (1 + Real.log (value n))) =
      (coefficient n / (Real.exp (value n) /
        (Real.sqrt (2 * π * (n + value n)) * Real.log (value n) ^ ((n : ℝ) + 1 / 2)))) *
          Real.exp (stirlingLogError n) := by
  let N := value n
  let r := Real.log N
  let x : ℝ := n
  have hN : 0 < N := zero_lt_one.trans_le (value_spec n).1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hxEq : N * r = x := (value_spec n).2
  have hx : 0 < x := hxEq ▸ mul_pos hN hr0
  have hroot : Real.sqrt (2 * π * (x + N)) * Real.sqrt r =
      Real.sqrt (2 * π) * Real.sqrt x * Real.sqrt (1 + r) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * π * (x + N)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * π), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [← hxEq]
    ring
  have hfactorial : (n.factorial : ℝ) =
      Real.exp (stirlingLogError n) *
        (x ^ n * Real.sqrt x * Real.sqrt (2 * π) * Real.exp (-x)) := by
    have H := Real.exp_log (by positivity : 0 < (n.factorial : ℝ))
    rw [← H]
    symm
    rw [show (x ^ n : ℝ) = Real.exp (Real.log x * x) by
        rw [← Real.rpow_def_of_pos hx, Real.rpow_natCast],
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by positivity : 0 < 2 * π),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold stirlingLogError x
    ring
  have hpow : r ^ ((n : ℝ) + 1 / 2) = r ^ n * Real.sqrt r := by
    rw [Real.rpow_add hr0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hxn : x ^ n = N ^ n * r ^ n := by rw [← hxEq, mul_pow]
  change (Nat.bell n : ℝ) / (N ^ n * Real.exp (N - x - 1) / Real.sqrt (1 + r)) =
      (coefficient n /
        (Real.exp N / (Real.sqrt (2 * π * (x + N)) * r ^ ((n : ℝ) + 1 / 2)))) *
          Real.exp (stirlingLogError n)
  rw [coefficient_def, hfactorial, hpow, hxn, Real.exp_sub, Real.exp_sub, Real.exp_neg]
  have hR : Real.sqrt (2 * π * (x + N)) * (r ^ n * Real.sqrt r) =
      r ^ n * (Real.sqrt (2 * π) * Real.sqrt x * Real.sqrt (1 + r)) := by
    rw [← hroot]
    ring
  rw [hR]
  field_simp

/-- DLMF 26.7.7: `B(n) = Nⁿ e^{N-n-1} (1 + ln N)^{-1/2} (1 + O((ln n)^{1/2} n^{-1/2}))` as
`n → ∞`, where `N = N(n) ≥ 1` solves `N ln N = n` (26.7.8). -/
@[dlmf 26.7.E7]
theorem bell_isBigO (N : ℕ → ℝ) (hN : ∀ n : ℕ, 1 ≤ N n ∧ N n * Real.log (N n) = n) :
    (fun n : ℕ => (Nat.bell n : ℝ) /
        (N n ^ n * Real.exp (N n - n - 1) / Real.sqrt (1 + Real.log (N n))) - 1) =O[atTop]
      fun n : ℕ => Real.sqrt (Real.log n) / Real.sqrt n := by
  have hNV (n : ℕ) : N n = value n :=
    (existsUnique_mul_log_eq (Nat.cast_nonneg n)).choose_spec.2 (N n) (hN n)
  simp_rw [hNV]
  let A (n : ℕ) := coefficient n / (Real.exp (value n) /
    (Real.sqrt (2 * π * (n + value n)) * Real.log (value n) ^ ((n : ℝ) + 1 / 2)))
  let E (n : ℕ) := Real.exp (stirlingLogError n)
  have hA : (A · - 1) =O[atTop] (fun n => (value n)⁻¹) :=
    isBigO_coefficient_div_main_sub_one
  have he : Tendsto stirlingLogError atTop (𝓝 0) :=
    stirlingLogError_isBigO.trans_tendsto
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hExp : (fun x : ℝ => Real.exp x - 1) =O[𝓝 (0 : ℝ)] (fun x : ℝ => x) := by
    simpa only [Real.exp_zero, sub_zero] using (Real.hasDerivAt_exp 0).isBigO_sub
  have hE : (E · - 1) =O[atTop] (fun n => (value n)⁻¹) :=
    ((hExp.comp_tendsto he).trans stirlingLogError_isBigO).trans inv_natCast_isBigO_inv_saddle
  have hET : Tendsto E atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ stirlingLogError) atTop (𝓝 1)
    simpa only [Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp he)
  have hE1 : E =O[atTop] (fun _ => (1 : ℝ)) := isBigO_const_of_tendsto hET one_ne_zero
  have hAE : (fun n => (A n - 1) * E n) =O[atTop] (fun n => (value n)⁻¹) := by
    simpa only [mul_one] using hA.mul hE1
  have H := (hAE.add hE).trans inv_saddle_isBigO_mainError
  apply H.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [saddle_r_ge_one] with n hr
  change (A n - 1) * E n + (E n - 1) = _
  rw [classicalRatio_eq_sharpRatio_mul_exp hr]
  unfold A E
  ring

end DLMF.Combinatorics
