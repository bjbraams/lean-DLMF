/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.AsymptoticApproximations.ODE.Frobenius
import DLMFMathlib.Analysis.Complex.LogarithmicPair
public import DLMFMathlib.Analysis.ODE.ResonantCoefficients
public import DLMF.AsymptoticApproximations.ODE.Basic
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The obstruction to a logarithm-free resonant Frobenius solution

Andrews, Askey and Roy, *Special Functions*, Appendix F, §F.2, pp. 638–640. The smaller-root factor
is normalized at the singularity.
Every chosen analytic logarithm on a punctured subdomain is allowed.
The proof uses the normalized resonant recursion and full-disc majorant in
`ODE.ResonantCoefficients`, Mathlib's analytic identity principle, and the scalar
coefficient uniqueness theorem in `Complex.TrigSeriesExtension`.
-/

public noncomputable section
open Complex Metric Set
open scoped NNReal ENNReal Topology
namespace DLMF.AsymptoticApproximations

/-- The canonical totalized recurrence agrees with the normalized resonant coefficients. -/
theorem frobeniusCoeff_eq_resonantCoefficient {p q : ℕ → ℂ} {β : ℂ} {N : ℕ}
    (hN : N ≠ 0)
    (hfactor : ∀ n : ℕ, indicialPoly (p 0) (q 0) (β + n) =
      (n : ℂ) * ((n : ℂ) - N)) (S : ℕ → ℂ) :
    frobeniusCoeff p q β = ODE.ResonantCoefficients.coefficient p q S β N 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [frobeniusCoeff, ODE.ResonantCoefficients.coefficient, hN]
    | succ n =>
      rw [frobeniusCoeff, ODE.ResonantCoefficients.coefficient]
      rw [← Nat.cast_add_one, hfactor]
      by_cases hn : n + 1 = N
      · simp [hn]
      · rw [ite_eq_right hn]
        simp only [zero_mul, sub_zero]
        congr 2
        apply Finset.sum_congr rfl
        intro j _
        rw [ih j j.isLt]
        ring

/-- The finite source-order obstruction is the resonant recursion obstruction. -/
theorem frobenius_obstruction_eq_resonant_obstruction {p q : ℕ → ℂ} {β : ℂ} {N : ℕ}
    (hN : N ≠ 0)
    (hfactor : ∀ n : ℕ, indicialPoly (p 0) (q 0) (β + n) =
      (n : ℂ) * ((n : ℂ) - N)) (S : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 N,
      (p j * (β + N - j) + q j) * frobeniusCoeff p q β (N - j)) =
      ODE.ResonantCoefficients.obstruction p q S β N := by
  rw [ODE.ResonantCoefficients.obstruction]
  apply Finset.sum_bij (fun j _ => N - j)
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj k hk he
    simp only [Finset.mem_Icc] at hj hk
    omega
  · intro j hj
    have hjN := Finset.mem_range.mp hj
    exact ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have hjN := (Finset.mem_Icc.mp hj).2
    rw [frobeniusCoeff_eq_resonantCoefficient hN hfactor S, Nat.sub_sub_self hjN]
    rw [Nat.cast_sub hjN]
    ring

/-- At a resonance `r₁ - r₂ = N > 0` the two indicial roots sum to `1 - fs 0`. -/
private lemma frobenius_resonance_root_sum {fs gs : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hr₁ : indicialPoly (fs 0) (gs 0) r₁ = 0) (hr₂ : indicialPoly (fs 0) (gs 0) r₂ = 0)
    {N : ℕ} (hN : 0 < N) (hresonance : r₁ - r₂ = N) : r₁ + r₂ = 1 - fs 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have he : (r₁ - r₂) * (r₁ + r₂ + fs 0 - 1) = 0 := by
    dsimp only [indicialPoly] at hr₁ hr₂
    linear_combination hr₁ - hr₂
  have hh := (mul_eq_zero.mp he).resolve_left (hresonance ▸ hNC)
  linear_combination hh

/-- At a resonance the indicial polynomial factors as `n (n - N)` along the smaller root. -/
private lemma frobenius_resonance_factor {fs gs : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hr₁ : indicialPoly (fs 0) (gs 0) r₁ = 0) (hr₂ : indicialPoly (fs 0) (gs 0) r₂ = 0)
    {N : ℕ} (hN : 0 < N) (hresonance : r₁ - r₂ = N) (n : ℕ) :
    indicialPoly (fs 0) (gs 0) (r₂ + n) = (n : ℂ) * ((n : ℂ) - N) := by
  have hsum := frobenius_resonance_root_sum hr₁ hr₂ hN hresonance
  have hlin : 2 * r₂ + fs 0 - 1 = -(N : ℂ) := by
    linear_combination hsum - hresonance
  dsimp only [indicialPoly] at hr₂ ⊢
  linear_combination hr₂ + (n : ℂ) * hlin

/-- A vanishing resonant obstruction yields a convergent logarithm-free Frobenius solution
for the smaller root. -/
private theorem exists_logFree_of_frobenius_obstruction_eq_zero {P Q : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => fs n * z ^ n) (P z))
    (hQ : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => gs n * z ^ n) (Q z))
    {r₁ r₂ : ℂ} (hr₁ : indicialPoly (fs 0) (gs 0) r₁ = 0)
    (hr₂ : indicialPoly (fs 0) (gs 0) r₂ = 0)
    {N : ℕ} (hN : 0 < N) (hresonance : r₁ - r₂ = N)
    (hobstruction : (∑ j ∈ Finset.Icc 1 N,
      (fs j * (r₂ + N - j) + gs j) * frobeniusCoeff fs gs r₂ (N - j)) = 0) :
    ∃ (a : ℕ → ℂ) (A : ℂ → ℂ), a 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => a n * z ^ n) (A z)) ∧
      DifferentiableOn ℂ A (ball 0 R) ∧
      ∀ (U : Set ℂ) (L : ℂ → ℂ), IsOpen U →
        U ⊆ ball (0 : ℂ) R \ {0} → DifferentiableOn ℂ L U →
        (∀ z ∈ U, exp (L z) = z) →
        ∀ z ∈ U,
          z ^ 2 * iteratedDeriv 2 (fun w => exp (r₂ * L w) * A w) z +
            z * P z * deriv (fun w => exp (r₂ * L w) * A w) z +
            Q z * (exp (r₂ * L z) * A z) = 0 := by
  have hNne : N ≠ 0 := Nat.ne_of_gt hN
  have hsum := frobenius_resonance_root_sum hr₁ hr₂ hN hresonance
  have hsource : 2 * r₁ + fs 0 - 1 = (N : ℂ) := by
    linear_combination hsum + hresonance
  have hfactor := frobenius_resonance_factor hr₁ hr₂ hN hresonance
  have hfs (z : ℂ) (hz : ‖z‖ < R) : Summable (fun n => fs n * z ^ n) :=
    (hP z (by simpa only [mem_ball, dist_zero_right] using hz)).summable
  have hgs (z : ℂ) (hz : ‖z‖ < R) : Summable (fun n => gs n * z ^ n) :=
    (hQ z (by simpa only [mem_ball, dist_zero_right] using hz)).summable
  have hnonres (n : ℕ) (hn : 1 ≤ n) :
      indicialPoly (fs 0) (gs 0) (r₁ + n) ≠ 0 := by
    have he : indicialPoly (fs 0) (gs 0) (r₁ + n) = (n : ℂ) * ((n : ℂ) + N) := by
      dsimp only [indicialPoly] at hr₁ ⊢
      linear_combination hr₁ + (n : ℂ) * hsource
    rw [he]
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  let a := frobeniusCoeff fs gs r₁
  let Y := frobeniusAnalyticFactor fs gs r₁ 0
  let S := ODE.ResonantCoefficients.sourceCoefficient fs a r₁
  let c := ODE.ResonantCoefficients.logCoefficient fs gs S r₂ N
  let b := ODE.ResonantCoefficients.coefficient fs gs S r₂ N c
  let B := fun z : ℂ => ∑' n, b n * z ^ n
  have ha : a 0 = 1 := by simp only [a, frobeniusCoeff]
  have hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal R) :=
    hasFPowerSeriesOnBall_frobeniusAnalyticFactor hR hfs hgs hr₁ hnonres
  have hc : c = 0 := by
    have he := frobenius_obstruction_eq_resonant_obstruction hNne hfactor S
    dsimp only [c, ODE.ResonantCoefficients.logCoefficient]
    rw [ite_eq_right hNne, ← he, hobstruction, neg_zero, zero_div]
  have hnorm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖b n‖ * r ^ n) :=
    ODE.ResonantCoefficients.summable_norm_coefficient_mul_pow
      (α := r₁) (β := r₂) (N := N) hfs hgs hY ha hsource
  have hB : HasFPowerSeriesOnBall B (FormalMultilinearSeries.ofScalars ℂ b) 0
      (ENNReal.ofReal R) :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hR hnorm
  have hBa : AnalyticOnNhd ℂ B (ball 0 R) := by
    simpa only [Metric.eball_ofReal] using hB.analyticOnNhd
  have heq (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      z ^ 2 * deriv (deriv B) z + z * (2 * r₂ + P z) * deriv B z +
        (r₂ * (r₂ - 1) + r₂ * P z + Q z) * B z = 0 := by
    have h := ODE.ResonantCoefficients.normalized_equation hfs hgs hY ha hr₂ hsum
      hresonance (by simpa only [mem_ball, dist_zero_right] using hz)
    dsimp only at h
    rw [(hP z hz).tsum_eq, (hQ z hz).tsum_eq] at h
    have hc' := hc
    dsimp only [c, S] at hc'
    simpa only [B, b, c, S, hc', neg_zero, zero_mul] using h
  refine ⟨b, B, ?_, ?_, hBa.differentiableOn, ?_⟩
  · exact (ODE.ResonantCoefficients.coefficient_zero fs gs S r₂ N c).trans
      (ite_eq_right hNne)
  · intro z hz
    exact hB.hasSum_mul_pow (by simpa only [Metric.eball_ofReal] using hz)
  · intro U L hU hdisc hL hexp z hz
    have hform := Complex.exp_log_mul_residual (α := r₂) (P := P z) (Q := Q z)
      hU hz (hBa z (hdisc hz).1) (hL.analyticOnNhd hU) hexp
    dsimp only at hform
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, heq z (hdisc hz).1, mul_zero]
      using hform

/-- The Taylor coefficients of an analytic factor `A` for which `z ^ r₂ A(z)` solves the
equation on every logarithmic branch satisfy the Frobenius recurrence at the root `r₂`. -/
private theorem frobenius_recurrence_of_logFree_solution {P Q : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => fs n * z ^ n) (P z))
    (hQ : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => gs n * z ^ n) (Q z))
    {r₂ : ℂ} {a : ℕ → ℂ} {A : ℂ → ℂ}
    (hseries : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => a n * z ^ n) (A z))
    (hAd : DifferentiableOn ℂ A (ball 0 R))
    (hode : ∀ (U : Set ℂ) (L : ℂ → ℂ), IsOpen U →
        U ⊆ ball (0 : ℂ) R \ {0} → DifferentiableOn ℂ L U →
        (∀ z ∈ U, exp (L z) = z) →
        ∀ z ∈ U,
          z ^ 2 * iteratedDeriv 2 (fun w => exp (r₂ * L w) * A w) z +
            z * P z * deriv (fun w => exp (r₂ * L w) * A w) z +
            Q z * (exp (r₂ * L z) * A z) = 0) (n : ℕ) :
    indicialPoly (fs 0) (gs 0) (r₂ + n) * a n =
      -(∑ j ∈ Finset.range n, a j * ((r₂ + j) * fs (n - j) + gs (n - j))) := by
  let ρ : ℝ≥0 := ⟨R / 2, (half_pos hR).le⟩
  have hρ : 0 < ρ := by exact_mod_cast half_pos hR
  have hρreal : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hρR : (ρ : ℝ) < R := half_lt_self hR
  have hAf := Complex.hasFPowerSeriesOnBall_of_hasSum_ball hρ hρR
    (fun z hz => hseries z (by simpa only [mem_ball, dist_zero_right] using hz))
  have hPf := Complex.hasFPowerSeriesOnBall_of_hasSum_ball hρ hρR
    (fun z hz => hP z (by simpa only [mem_ball, dist_zero_right] using hz))
  have hQf := Complex.hasFPowerSeriesOnBall_of_hasSum_ball hρ hρR
    (fun z hz => hQ z (by simpa only [mem_ball, dist_zero_right] using hz))
  have hAa : AnalyticOnNhd ℂ A (ball 0 (ρ : ℝ)) :=
    (hAd.analyticOnNhd isOpen_ball).mono (ball_subset_ball hρR.le)
  have hPa : AnalyticOnNhd ℂ P (ball 0 (ρ : ℝ)) := by
    simpa only [Metric.eball_coe] using hPf.analyticOnNhd
  have hQa : AnalyticOnNhd ℂ Q (ball 0 (ρ : ℝ)) := by
    simpa only [Metric.eball_coe] using hQf.analyticOnNhd
  let H := fun z => z ^ 2 * deriv (deriv A) z + z * (2 * r₂ + P z) * deriv A z +
    (r₂ * (r₂ - 1) + r₂ * P z + Q z) * A z
  have hHa : AnalyticOnNhd ℂ H (ball 0 (ρ : ℝ)) := by
    intro z hz
    exact (((analyticAt_id.pow 2).mul (hAa z hz).deriv.deriv).add
      ((analyticAt_id.mul (analyticAt_const.add (hPa z hz))).mul (hAa z hz).deriv)).add
        (((analyticAt_const.add (analyticAt_const.mul (hPa z hz))).add (hQa z hz)).mul
          (hAa z hz))
  let U := ball (0 : ℂ) (ρ : ℝ) ∩ slitPlane
  have hU : IsOpen U := isOpen_ball.inter isOpen_slitPlane
  have hdisc : U ⊆ ball (0 : ℂ) R \ {0} := fun z hz =>
    ⟨by simpa using lt_trans (by simpa using hz.1) hρR,
      by simpa only [mem_singleton_iff] using slitPlane_ne_zero hz.2⟩
  have hlog : DifferentiableOn ℂ log U := fun z hz =>
    (analyticAt_clog hz.2).differentiableAt.differentiableWithinAt
  have hexp : ∀ z ∈ U, exp (log z) = z := fun z hz => exp_log (slitPlane_ne_zero hz.2)
  have hHzero (z : ℂ) (hz : z ∈ U) : H z = 0 := by
    have hform := Complex.exp_log_mul_residual (α := r₂) (P := P z) (Q := Q z)
      hU hz (hAa z hz.1) (hlog.analyticOnNhd hU) hexp
    have he := hode U log hU hdisc hlog hexp z hz
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
    dsimp only at hform
    rw [he] at hform
    exact (mul_eq_zero.mp hform.symm).resolve_left (exp_ne_zero _)
  let x : ℂ := ((ρ : ℝ) / 2 : ℝ)
  have hxball : x ∈ ball (0 : ℂ) (ρ : ℝ) := by
    dsimp only [x]
    simp only [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hρreal)]
    exact half_lt_self hρreal
  have hx : x ∈ U := ⟨hxball, ofReal_mem_slitPlane.mpr (half_pos hρreal)⟩
  have hHeq : EqOn H 0 (ball 0 (ρ : ℝ)) :=
    hHa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 (ρ : ℝ)).isPreconnected
      hxball (Filter.eventually_of_mem (hU.mem_nhds hx) hHzero)
  have hcoeff := HasFPowerSeriesOnBall.frobenius_coefficient_recurrence_of_equation
    (α := r₂) (R := (ρ : ℝ))
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hAf)
    (fun z hz => hP z (by simpa using hz.trans hρR))
    (fun z hz => hQ z (by simpa using hz.trans hρR))
    (fun z hz => hHeq (by simpa using hz))
  have he := hcoeff n
  rw [Finset.sum_range_succ] at he
  simp only [Nat.sub_self] at he
  dsimp only [indicialPoly]
  linear_combination he

/-- The resonant recurrence obstruction vanishes exactly when the smaller root has a
convergent logarithm-free Frobenius solution. Andrews–Askey–Roy, Appendix F, §F.2.
The coefficient at the resonant index is free; only its obstruction is prescribed. -/
theorem frobenius_obstruction_eq_zero_iff {P Q : ℂ → ℂ} {fs gs : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hP : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => fs n * z ^ n) (P z))
    (hQ : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => gs n * z ^ n) (Q z))
    {r₁ r₂ : ℂ} (hr₁ : indicialPoly (fs 0) (gs 0) r₁ = 0)
    (hr₂ : indicialPoly (fs 0) (gs 0) r₂ = 0)
    {N : ℕ} (hN : 0 < N) (hresonance : r₁ - r₂ = N) :
    (∑ j ∈ Finset.Icc 1 N,
      (fs j * (r₂ + N - j) + gs j) * frobeniusCoeff fs gs r₂ (N - j)) = 0 ↔
    ∃ (a : ℕ → ℂ) (A : ℂ → ℂ), a 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasSum (fun n => a n * z ^ n) (A z)) ∧
      DifferentiableOn ℂ A (ball 0 R) ∧
      ∀ (U : Set ℂ) (L : ℂ → ℂ), IsOpen U →
        U ⊆ ball (0 : ℂ) R \ {0} → DifferentiableOn ℂ L U →
        (∀ z ∈ U, exp (L z) = z) →
        ∀ z ∈ U,
          z ^ 2 * iteratedDeriv 2 (fun w => exp (r₂ * L w) * A w) z +
            z * P z * deriv (fun w => exp (r₂ * L w) * A w) z +
            Q z * (exp (r₂ * L z) * A z) = 0 := by
  have hNne : N ≠ 0 := Nat.ne_of_gt hN
  have hfactor := frobenius_resonance_factor hr₁ hr₂ hN hresonance
  constructor
  · exact exists_logFree_of_frobenius_obstruction_eq_zero hR hP hQ hr₁ hr₂ hN hresonance
  · rintro ⟨a, A, ha, hseries, hAd, hode⟩
    have hrec := frobenius_recurrence_of_logFree_solution hR hP hQ hseries hAd hode
    have hbefore : ∀ n : ℕ, n < N → a n = frobeniusCoeff fs gs r₂ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hnN
        cases n with
        | zero => simpa only [frobeniusCoeff] using ha
        | succ n =>
          have hden : indicialPoly (fs 0) (gs 0) (r₂ + (n + 1 : ℕ)) ≠ 0 := by
            rw [hfactor]
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
              (sub_ne_zero.mpr (by exact_mod_cast (show n + 1 ≠ N by omega)))
          have hcanon := frobeniusCoeff_recurrence (by omega : 1 ≤ n + 1) hden
          apply (mul_left_cancel₀ hden)
          rw [hrec, hcanon]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hnN)]
    have he := hrec N
    rw [hfactor, sub_self, mul_zero, zero_mul] at he
    have he' : (∑ j ∈ Finset.range N,
        frobeniusCoeff fs gs r₂ j * ((r₂ + j) * fs (N - j) + gs (N - j))) = 0 := by
      calc
        _ = ∑ j ∈ Finset.range N, a j * ((r₂ + j) * fs (N - j) + gs (N - j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hbefore j (Finset.mem_range.mp hj)]
        _ = 0 := neg_eq_zero.mp he.symm
    rw [frobenius_obstruction_eq_resonant_obstruction hNne hfactor (fun _ => 0)]
    dsimp only [ODE.ResonantCoefficients.obstruction]
    rw [← frobeniusCoeff_eq_resonantCoefficient hNne hfactor (fun _ => 0)]
    exact he'

end DLMF.AsymptoticApproximations