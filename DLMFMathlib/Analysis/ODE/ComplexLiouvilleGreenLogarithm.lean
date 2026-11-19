/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ComplexLiouvilleGreenExpansion
public import Mathlib.RingTheory.PowerSeries.Log
import DLMFMathlib.Analysis.Analytic.PowerSeriesCoefficients
import DLMFMathlib.Algebra.BigOperators

/-!
# Logarithmic and derivative Liouville–Green coefficients

The exponential coefficients are extracted from Mathlib's actual formal
`PowerSeries.logOf`, so their integration constants are tied to the selected
linear coefficient series. No analytic convergence of the formal series is
assumed. Coefficientwise logarithmic differentiation gives the exact formal Riccati
equation, and its coefficients give the differential recurrence.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10,
§2, pp. 364–366.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology
open scoped Real BigOperators

namespace Complex

/-- Every formal-log coefficient is analytic in the phase variable on its
coefficient domain. Olver, Chapter 10, §2, pp. 365–366. -/
theorem analyticOnNhd_liouvilleGreen_logarithmic_coefficient
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z => PowerSeries.coeff n
      (PowerSeries.logOf (PowerSeries.mk fun k => A k z))) D := by
  intro z hz
  have hzero : ∀ᶠ w in 𝓝 z,
      PowerSeries.constantCoeff (PowerSeries.mk fun k => A k w) = 1 :=
    eventually_of_mem (hD.mem_nhds hz) fun w hw => by
      simpa only [PowerSeries.constantCoeff_mk] using hA.2.2.1 w hw
  exact AnalyticAt.powerSeries_coeff_logOf
    (fun k => by simpa only [PowerSeries.coeff_mk] using hA.2.1 k z hz) hzero n

/-- The coefficientwise logarithmic derivative of a Liouville–Green coefficient series
satisfies its exact formal Riccati equation; no convergence of the series is assumed. -/
theorem liouvilleGreen_logarithmic_derivative_riccati
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D) {z : ℂ} (hz : z ∈ D) :
    let E := fun n w => PowerSeries.coeff n
      (PowerSeries.logOf (PowerSeries.mk fun k => A k w))
    let M := PowerSeries.mk (fun n => deriv (E n) z)
    2 * M = PowerSeries.X * (PowerSeries.C (ψ z) -
      PowerSeries.mk (fun n => deriv (deriv (E n)) z) - M ^ 2) := by
  intro E M
  let S := fun w => PowerSeries.mk (fun n => A n w)
  let Q := fun w => PowerSeries.mk (fun n => deriv (A n) w)
  let T := fun w => PowerSeries.mk (fun n => deriv (deriv (A n)) w)
  let H := fun w => PowerSeries.mk (fun n => deriv (E n) w)
  let R := fun w => PowerSeries.mk (fun n => deriv (deriv (E n)) w)
  have hS0 (w : ℂ) (hw : w ∈ D) : PowerSeries.constantCoeff (S w) = 1 := by
    simpa only [S, PowerSeries.constantCoeff_mk] using hA.2.2.1 w hw
  have hSev (w : ℂ) (hw : w ∈ D) :
      ∀ᶠ t in 𝓝 w, PowerSeries.constantCoeff (S t) = 1 :=
    eventually_of_mem (hD.mem_nhds hw) fun t ht => hS0 t ht
  have hSa (n : ℕ) (w : ℂ) (hw : w ∈ D) :
      AnalyticAt ℂ (fun t => PowerSeries.coeff n (S t)) w := by
    simpa only [S, PowerSeries.coeff_mk] using hA.2.1 n w hw
  have hEa (n : ℕ) : AnalyticOnNhd ℂ (E n) D :=
    analyticOnNhd_liouvilleGreen_logarithmic_coefficient hD hA n
  have hlog (w : ℂ) (hw : w ∈ D) : H w * S w = Q w := by
    have he := AnalyticAt.powerSeries_mk_deriv_logOf_mul
      (fun n => hSa n w hw) (hSev w hw)
    simpa only [H, Q, E, S, PowerSeries.coeff_mk] using he
  have hSd (w : ℂ) (hw : w ∈ D) (n : ℕ) :
      HasDerivAt (fun t => PowerSeries.coeff n (S t)) (PowerSeries.coeff n (Q w)) w := by
    simpa only [S, Q, PowerSeries.coeff_mk] using (hA.2.1 n w hw).differentiableAt.hasDerivAt
  have hQd (w : ℂ) (hw : w ∈ D) (n : ℕ) :
      HasDerivAt (fun t => PowerSeries.coeff n (Q t)) (PowerSeries.coeff n (T w)) w := by
    simpa only [Q, T, PowerSeries.coeff_mk] using
      ((hA.2.1 n).deriv w hw).differentiableAt.hasDerivAt
  have hHd (w : ℂ) (hw : w ∈ D) (n : ℕ) :
      HasDerivAt (fun t => PowerSeries.coeff n (H t)) (PowerSeries.coeff n (R w)) w := by
    simpa only [H, R, PowerSeries.coeff_mk] using
      ((hEa n).deriv w hw).differentiableAt.hasDerivAt
  have hsecond : R z * S z + H z * Q z = T z := by
    ext n
    have hl := HasDerivAt.powerSeries_coeff_mul (hHd z hz) (hSd z hz) n
    have hr := hQd z hz n
    have he : (fun w => PowerSeries.coeff n (H w * S w)) =ᶠ[𝓝 z]
        (fun w => PowerSeries.coeff n (Q w)) :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => congrArg (PowerSeries.coeff n) (hlog w hw)
    exact (hl.congr_of_eventuallyEq he.symm).unique hr
  have ha0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hA.2.2.1 w hw
    rw [he.deriv_eq, deriv_const]
  have hlinear : PowerSeries.C (2 : ℂ) * Q z =
      PowerSeries.X * (PowerSeries.C (ψ z) * S z - T z) := by
    ext n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_C_mul, Q, PowerSeries.coeff_mk, ha0,
        mul_zero, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sub,
        Q, S, T, PowerSeries.coeff_mk]
      exact hA.2.2.2 n z hz
  have hunit : IsUnit (S z) := PowerSeries.isUnit_iff_constantCoeff.mpr
    ((hS0 z hz) ▸ isUnit_one)
  have hgoal : 2 * H z = PowerSeries.X * (PowerSeries.C (ψ z) - R z - H z ^ 2) := by
    apply hunit.mul_right_cancel
    have hh : Q z = H z * S z := (hlog z hz).symm
    rw [hh] at hsecond hlinear
    simp only [map_ofNat] at hlinear
    linear_combination hlinear + PowerSeries.X * hsecond
  exact hgoal

/-- The exact differential recurrence for the exponential coefficients,
with constants fixed by the formal logarithm of the selected A-series.
Olver, Chapter 10, §2, pp. 365–366. -/
theorem liouvilleGreen_logarithmic_coefficient_recurrence
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D) :
    let E := fun n z => PowerSeries.coeff n
      (PowerSeries.logOf (PowerSeries.mk fun k => A k z))
    (∀ z ∈ D, E 0 z = 0 ∧ deriv (E 1) z = ψ z / 2) ∧
      ∀ n z, z ∈ D → deriv (E (n + 2)) z =
        -(deriv (deriv (E (n + 1))) z +
          ∑ j ∈ Finset.Icc 1 n, deriv (E j) z * deriv (E (n + 1 - j)) z) / 2 := by
  intro E
  let F := fun z => PowerSeries.mk (fun n => deriv (E n) z)
  let G := fun z => PowerSeries.mk (fun n => deriv (deriv (E n)) z)
  have hzero (z : ℂ) (hz : z ∈ D) : E 0 z = 0 := by
    dsimp only [E]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    apply PowerSeries.constantCoeff_logOf
    simpa only [PowerSeries.constantCoeff_mk] using hA.2.2.1 z hz
  have hd0 (z : ℂ) (hz : z ∈ D) : deriv (E 0) z = 0 := by
    have he : E 0 =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hzero w hw
    rw [he.deriv_eq, deriv_const]
  have hdd0 (z : ℂ) (hz : z ∈ D) : deriv (deriv (E 0)) z = 0 := by
    have he : deriv (E 0) =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hd0 w hw
    rw [he.deriv_eq, deriv_const]
  have hric (z : ℂ) (hz : z ∈ D) :
      2 * F z = PowerSeries.X * (PowerSeries.C (ψ z) - G z - F z ^ 2) :=
    liouvilleGreen_logarithmic_derivative_riccati hD hA hz
  have hprod (n : ℕ) (z : ℂ) (hz : z ∈ D) : PowerSeries.coeff (n + 1) (F z ^ 2) =
      ∑ j ∈ Finset.Icc 1 n, deriv (E j) z * deriv (E (n + 1 - j)) z := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    simp only [F, PowerSeries.coeff_mk, Nat.sub_self, hd0 z hz, mul_zero, add_zero]
    exact Finset.sum_range_succ_eq_sum_Icc_of_zero n (by rw [hd0 z hz, zero_mul])
  constructor
  · intro z hz
    refine ⟨hzero z hz, ?_⟩
    have he := congrArg (PowerSeries.coeff 1) (hric z hz)
    have hp0 : PowerSeries.coeff 0 (F z ^ 2) = 0 := by
      simp only [pow_two, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        F, PowerSeries.constantCoeff_mk, hd0 z hz, mul_zero]
    simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, map_sub,
      PowerSeries.coeff_C, ite_true, hp0, G, F, PowerSeries.coeff_mk,
      hdd0 z hz, sub_zero] at he
    linear_combination he / 2
  · intro n z hz
    have he := congrArg (PowerSeries.coeff (n + 2)) (hric z hz)
    simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, map_sub,
      PowerSeries.coeff_C, Nat.add_one_ne_zero, ite_false, hprod n z hz,
      F, G, PowerSeries.coeff_mk, zero_sub] at he
    linear_combination he / 2

-- Retain the original open-domain hypothesis of this public finite-sum identity.
set_option linter.unusedVariables false in
/-- The derivative coefficients are `B_0=1` and `B_s=A_s+A_(s-1)'`.
The explicit final term makes this an exact finite-sum identity, rather than a
formal claim with a dropped highest derivative. Olver, Chapter 10, §2,
pp. 364–365. -/
theorem deriv_liouvilleGreenPartialSum
    {ψ : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hA : IsComplexLiouvilleGreenCoefficientSequence ψ A D) {u : ℂ} (hu : u ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ D) :
    deriv (liouvilleGreenPartialSum A u N) z / u = exp (u * z) *
      ((∑ n ∈ Finset.range N, (if n = 0 then 1 else A n z + deriv (A (n - 1)) z) / u ^ n) +
        deriv (A (N - 1)) z / u ^ N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let S := fun w => ∑ n ∈ Finset.range (m + 1), A n w / u ^ n
  let T := fun n => deriv (A n) z / u ^ (n + 1)
  have hdS : HasDerivAt S (∑ n ∈ Finset.range (m + 1), deriv (A n) z / u ^ n) z :=
    HasDerivAt.fun_sum fun n _ => ((hA.2.1 n z hz).differentiableAt.hasDerivAt).div_const _
  have hdE : HasDerivAt (fun w : ℂ => exp (u * w)) (u * exp (u * z)) z := by
    apply (((hasDerivAt_id z).const_mul u).cexp).congr_deriv
    simp only [id_eq]
    ring
  have hd : deriv (liouvilleGreenPartialSum A u (m + 1)) z =
      u * exp (u * z) * S z + exp (u * z) *
        (∑ n ∈ Finset.range (m + 1), deriv (A n) z / u ^ n) := (hdE.mul hdS).deriv
  have hterm (n : ℕ) :
      (if n = 0 then 1 else A n z + deriv (A (n - 1)) z) / u ^ n =
        A n z / u ^ n + if n = 0 then 0 else deriv (A (n - 1)) z / u ^ n := by
    by_cases hn : n = 0
    · subst n
      simp only [ite_true, pow_zero, div_one, add_zero, hA.2.2.1 z hz]
    · rw [ite_eq_right hn, ite_eq_right hn, add_div]
  have hsum : (∑ n ∈ Finset.range (m + 1),
      (if n = 0 then 1 else A n z + deriv (A (n - 1)) z) / u ^ n) =
        S z + ∑ n ∈ Finset.range m, T n := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, add_zero]
    rfl
  have hshift : (∑ n ∈ Finset.range (m + 1), deriv (A n) z / u ^ n) / u =
      (∑ n ∈ Finset.range m, T n) + T m := by
    rw [Finset.sum_div]
    calc
      _ = ∑ n ∈ Finset.range (m + 1), T n := by
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [T]
        rw [div_div, pow_succ]
      _ = _ := Finset.sum_range_succ _ _
  rw [hd, hsum, add_div,
    mul_div_assoc (exp (u * z)) (∑ n ∈ Finset.range (m + 1), deriv (A n) z / u ^ n) u,
    hshift]
  rw [show u * exp (u * z) * S z / u = exp (u * z) * S z by field_simp [hu]]
  rw [show deriv (A (m.succ - 1)) z / u ^ m.succ = T m by
    simp only [Nat.succ_sub_one]
    rfl]
  ring
end Complex
