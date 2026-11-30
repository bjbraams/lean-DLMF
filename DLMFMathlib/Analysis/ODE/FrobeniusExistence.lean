/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
import DLMFMathlib.Analysis.ODE.ResonantCoefficients
import DLMFMathlib.Analysis.ODE.FrobeniusMajorants
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Existence and lifting of Frobenius factors

A root of the indicial polynomial whose positive integer shifts are not roots has a
normalized analytic Frobenius factor on the coefficient disc. The coefficients are
constructed existentially from the finite convolution recursion; a positive quadratic
bound on the shifted denominators and summable weighted coefficient kernels give
convergence. Scalar power-series multiplication gives the regularized equation.

## Main results

* `ODE.exists_frobenius_coefficients`: the normalized formal coefficient recursion.
* `ODE.exists_analytic_frobenius_factor`: existence on a scalar coefficient disc.
* `ODE.exists_local_analytic_frobenius_factor`: existence for analytic coefficient functions.
* `Complex.exp_mul_comp_residual`: the differential residual on the exponential cover.
* `Complex.wronskian_exp_mul_comp`: the Wronskian on the exponential cover.
* `ODE.exists_analytic_resonant_factor`: the convergent logarithmic source factor.
* `ODE.exists_local_analytic_resonant_pair`: a normalized local logarithmic pair.
* `Complex.exp_mul_comp_log_pair`: residual and Wronskian of the lifted logarithmic pair.
-/

public noncomputable section

open Set Filter Complex
open scoped Topology
namespace ODE

/-- Nonzero shifted denominators give normalized formal Frobenius coefficients. -/
theorem exists_frobenius_coefficients {K : Type*} [Field K] {p q : ℕ → K} {α : K}
    (hden : ∀ n : ℕ, 1 ≤ n → (α + n) * (α + n - 1) + p 0 * (α + n) + q 0 ≠ 0) :
    ∃ a : ℕ → K, a 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ((α + n) * (α + n - 1) + p 0 * (α + n) + q 0) * a n =
        -∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j)) := by
  let F : (n : ℕ) → ((m : ℕ) → m < n → K) → K := fun n prev =>
    if n = 0 then 1 else -(∑ j : Fin n, prev j j.isLt *
      ((α + (j : ℕ)) * p (n - j) + q (n - j))) /
        ((α + n) * (α + n - 1) + p 0 * (α + n) + q 0)
  let a : ℕ → K := fun n => Nat.strongRecOn n F
  have he (n : ℕ) : a n = F n (fun m _ => a m) := Nat.strongRecOn_eq F n
  refine ⟨a, ?_, fun n hn => ?_⟩
  · rw [he]
    simp only [F, ite_eq_left rfl]
  · rw [he]
    simp only [F, ite_eq_right (by omega : n ≠ 0), mul_div_cancel₀ _ (hden n hn)]
    exact congrArg Neg.neg (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => a j * ((α + j) * p (n - j) + q (n - j))) n)

/-- A nonresonant root has a normalized analytic factor on the coefficient disc. -/
theorem exists_analytic_frobenius_factor {p q : ℕ → ℂ} {P Q : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hp : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => p n * z ^ n) (P z))
    (hq : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => q n * z ^ n) (Q z)) {α : ℂ}
    (hroot : α * (α - 1) + p 0 * α + q 0 = 0)
    (hden : ∀ n : ℕ, 1 ≤ n → (α + n) * (α + n - 1) + p 0 * (α + n) + q 0 ≠ 0) :
    ∃ Y : ℂ → ℂ, AnalyticOnNhd ℂ Y (Metric.ball 0 R) ∧ Y 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv Y) z +
        z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0 := by
  obtain ⟨a, ha₀, harec⟩ := exists_frobenius_coefficients hden
  let δ := 1 - p 0 - 2 * α
  have hfactor (n : ℕ) : (α + n) * (α + n - 1) + p 0 * (α + n) + q 0 =
      (n : ℂ) * ((n : ℂ) - δ) := by
    dsimp only [δ]
    linear_combination hroot
  have hδ : ∀ n : ℕ, 1 ≤ n → δ ≠ (n : ℂ) := by
    intro n hn he
    have hf := hfactor n
    rw [he, sub_self, mul_zero] at hf
    exact hden n hn hf
  obtain ⟨c, hc, hdenbound⟩ :=
    RCLike.exists_pos_mul_natCast_sq_le_norm_natCast_mul_sub hδ
  have hbound (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ∃ C : ℝ, 0 < C ∧ ∀ n, ‖a n‖ ≤ C / r ^ n := by
    have hnorm : ‖(r : ℂ)‖ < R := by
      simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR
    have hp' : Summable (fun n => ‖p n‖ * r ^ n) := by
      simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] using
        (hp (r : ℂ) hnorm).summable.norm
    have hq' : Summable (fun n => ‖α * p n + q n‖ * r ^ n) := by
      have hs : HasSum (fun n => (α * p n + q n) * (r : ℂ) ^ n)
          (α * P (r : ℂ) + Q (r : ℂ)) := by
        convert ((hp (r : ℂ) hnorm).mul_left α).add (hq (r : ℂ) hnorm) using 1
        funext n
        ring
      simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] using
        hs.summable.norm
    exact exists_pos_norm_le_div_pow_of_convolution_recurrence hr hc hp' hq'
      (fun n hn => (hfactor n) ▸ hdenbound n hn) harec
  have hsum (r : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
      Summable (fun n => ‖a n‖ * r ^ n) := by
    obtain ⟨s, hrs, hsR⟩ := exists_between hrR
    have hs : 0 < s := hr.trans_lt hrs
    obtain ⟨C, _, hbound⟩ := hbound s hs hsR
    have hgeo := (summable_geometric_of_lt_one (div_nonneg hr hs.le)
      ((div_lt_one hs).mpr hrs)).mul_left C
    refine hgeo.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    calc
      ‖a n‖ * r ^ n ≤ (C / s ^ n) * r ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr _)
      _ = C * (r / s) ^ n := by rw [div_pow]; ring
  let Y := fun z : ℂ => ∑' n : ℕ, a n * z ^ n
  have hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal R) :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hR hsum
  refine ⟨Y, ?_, ?_, fun z hz => ?_⟩
  · simpa only [Metric.eball_ofReal] using hY.analyticOnNhd
  · dsimp only [Y]
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, ha₀]
    · intro n hn
      simp only [zero_pow hn, mul_zero]
  · have hball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      simpa only [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] using hz
    apply hY.frobenius_equation_of_coefficient_recurrence hball (hp z hz) (hq z hz)
      (b := fun _ => 0) (by simp)
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero,
        add_zero, ha₀, mul_one, one_mul]
      linear_combination hroot
    · rw [Finset.sum_range_succ, Nat.sub_self]
      linear_combination harec n hn

/-- Analytic regular-singular coefficients give a normalized local Frobenius factor. -/
theorem exists_local_analytic_frobenius_factor {P Q : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) {α : ℂ}
    (hroot : α * (α - 1) + P 0 * α + Q 0 = 0)
    (hden : ∀ n : ℕ, 1 ≤ n → (α + n) * (α + n - 1) + P 0 * (α + n) + Q 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ Y : ℂ → ℂ, AnalyticOnNhd ℂ Y (Metric.ball 0 R) ∧ Y 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv Y) z +
        z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0 := by
  obtain ⟨p, rp, hp⟩ := hP
  obtain ⟨q, rq, hq⟩ := hQ
  obtain ⟨R, _, hR, hRr⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (lt_min hp.r_pos hq.r_pos)
  have hpos : 0 < R := ENNReal.ofReal_pos.mp hR
  have hp' := hp.mono hR (hRr.trans_le (min_le_left rp rq)).le
  have hq' := hq.mono hR (hRr.trans_le (min_le_right rp rq)).le
  rw [p.eq_ofScalars_coeff] at hp'
  rw [q.eq_ofScalars_coeff] at hq'
  have hp₀ : p.coeff 0 = P 0 := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
      mul_one] using hp'.coeff_zero (fun _ => 1)
  have hq₀ : q.coeff 0 = Q 0 := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
      mul_one] using hq'.coeff_zero (fun _ => 1)
  have hmem {z : ℂ} (hz : ‖z‖ < R) : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa only [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨Y, hY⟩ := exists_analytic_frobenius_factor hpos
    (fun z hz => hp'.hasSum_mul_pow (hmem hz)) (fun z hz => hq'.hasSum_mul_pow (hmem hz))
    (by simpa only [hp₀, hq₀] using hroot) (by simpa only [hp₀, hq₀] using hden)
  exact ⟨R, hpos, Y, hY⟩
end ODE

namespace Complex
/-- The exponential covering converts a Frobenius factor to the lifted residual. -/
theorem exp_mul_comp_residual {Y : ℂ → ℂ} {α w P Q : ℂ}
    (hY : AnalyticAt ℂ Y (exp w)) :
    let f := fun v => exp (α * v) * Y (exp v)
    deriv (deriv f) w + (P - 1) * deriv f w + Q * f w = exp (α * w) *
      (exp w ^ 2 * deriv (deriv Y) (exp w) + exp w * (2 * α + P) * deriv Y (exp w) +
        (α * (α - 1) + α * P + Q) * Y (exp w)) := by
  intro f
  let A := fun v : ℂ => exp (α * v)
  have hA (v : ℂ) : AnalyticAt ℂ A v := (analyticAt_const.mul analyticAt_id).cexp
  have hAd : deriv A = fun v => α * A v := by
    funext v
    simpa only [A, id_eq, mul_one, mul_comm] using (((hasDerivAt_id v).const_mul α).cexp).deriv
  have hAdd : deriv (deriv A) w = α ^ 2 * A w := by
    rw [hAd, deriv_const_mul_field, hAd]
    ring
  have hd : deriv f w = deriv A w * Y (exp w) + A w * (deriv Y (exp w) * exp w) := by
    exact ((hA w).differentiableAt.hasDerivAt.mul
      (hY.differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w))).deriv
  have hdd := deriv_deriv_smul_scomp (A := A) (z := exp) (W := Y)
    (hA w).contDiffAt analyticAt_cexp.contDiffAt hY.contDiffAt
  simp only [smul_eq_mul, deriv_exp] at hdd
  rw [hdd, hd, hAdd, hAd]
  dsimp only [f, A]
  ring

/-- The Wronskian of two factors on the exponential cover. -/
theorem wronskian_exp_mul_comp {Y Z : ℂ → ℂ} {α β w : ℂ}
    (hY : AnalyticAt ℂ Y (exp w)) (hZ : AnalyticAt ℂ Z (exp w)) :
    ODE.wronskian (fun v => exp (α * v) * Y (exp v))
      (fun v => exp (β * v) * Z (exp v)) w = exp (α * w) * exp (β * w) *
        (exp w * (Y (exp w) * deriv Z (exp w) - Z (exp w) * deriv Y (exp w)) +
          (β - α) * Y (exp w) * Z (exp w)) := by
  have hd (γ : ℂ) (T : ℂ → ℂ) (hT : AnalyticAt ℂ T (exp w)) :
      deriv (fun v => exp (γ * v) * T (exp v)) w =
        exp (γ * w) * γ * T (exp w) + exp (γ * w) * (deriv T (exp w) * exp w) := by
    simpa only [id_eq, Function.comp_def, Pi.mul_def, mul_one] using
      ((((hasDerivAt_id w).const_mul γ).cexp).mul
        (hT.differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w))).deriv
  rw [ODE.wronskian, hd α Y hY, hd β Z hZ]
  ring

end Complex


namespace ODE
/-- The convergent resonant coefficient recursion supplies the logarithmic source factor. -/
theorem exists_analytic_resonant_factor {p q a : ℕ → ℂ} {Y P Q : ℂ → ℂ} {R : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => p n * z ^ n) (P z))
    (hq : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => q n * z ^ n) (Q z))
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    (ha : a 0 = 1) {α β : ℂ} {N : ℕ}
    (hβ : β * (β - 1) + p 0 * β + q 0 = 0)
    (hsum : α + β = 1 - p 0) (hN : α - β = N) :
    ∃ B : ℂ → ℂ, ∃ c : ℂ, AnalyticOnNhd ℂ B (Metric.ball 0 R) ∧
      B 0 = (if N = 0 then 0 else 1) ∧ (N = 0 → c = 1) ∧
      ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv B) z +
        z * (2 * β + P z) * deriv B z + (β * (β - 1) + β * P z + Q z) * B z =
          -c * z ^ N * (2 * z * deriv Y z + (2 * α + P z - 1) * Y z) := by
  let S := ResonantCoefficients.sourceCoefficient p a α
  let c := ResonantCoefficients.logCoefficient p q S β N
  let b := ResonantCoefficients.coefficient p q S β N c
  let B := fun z : ℂ => ∑' n : ℕ, b n * z ^ n
  have hlin : 2 * α + p 0 - 1 = N := by linear_combination hsum + hN
  have hs := ResonantCoefficients.summable_norm_coefficient_mul_pow (β := β)
    (fun z hz => (hp z hz).summable) (fun z hz => (hq z hz).summable) hY ha hlin
  have hR : 0 < R := ENNReal.ofReal_pos.mp hY.r_pos
  have hB : HasFPowerSeriesOnBall B (FormalMultilinearSeries.ofScalars ℂ b) 0
      (ENNReal.ofReal R) :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm hR hs
  refine ⟨B, c, ?_, ?_, ?_, fun z hz => ?_⟩
  · simpa only [Metric.eball_ofReal] using hB.analyticOnNhd
  · dsimp only [B]
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, b, ResonantCoefficients.coefficient_zero]
    · intro n hn
      simp only [zero_pow hn, mul_zero]
  · intro hzero
    simp only [c, ResonantCoefficients.logCoefficient_def, hzero, ite_true]
  · have he := ResonantCoefficients.normalized_equation
      (fun z hz => (hp z hz).summable) (fun z hz => (hq z hz).summable)
      hY ha hβ hsum hN hz
    dsimp only at he
    rw [(hp z hz).tsum_eq, (hq z hz).tsum_eq] at he
    exact he

/-- Analytic resonant coefficients give a local regularized logarithmic pair. -/
theorem exists_local_analytic_resonant_pair {P Q : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) {α β : ℂ} {N : ℕ}
    (hα : α * (α - 1) + P 0 * α + Q 0 = 0)
    (hβ : β * (β - 1) + P 0 * β + Q 0 = 0)
    (hsum : α + β = 1 - P 0) (hN : α - β = N) :
    ∃ R : ℝ, 0 < R ∧ ∃ Y B : ℂ → ℂ, ∃ c : ℂ,
      AnalyticOnNhd ℂ Y (Metric.ball 0 R) ∧ AnalyticOnNhd ℂ B (Metric.ball 0 R) ∧
      Y 0 = 1 ∧ B 0 = (if N = 0 then 0 else 1) ∧ (N = 0 → c = 1) ∧
      (∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv Y) z +
        z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0) ∧
      (∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv B) z +
        z * (2 * β + P z) * deriv B z + (β * (β - 1) + β * P z + Q z) * B z =
          -c * z ^ N * (2 * z * deriv Y z + (2 * α + P z - 1) * Y z)) := by
  have hlin : 2 * α + P 0 - 1 = N := by linear_combination hsum + hN
  have hden : ∀ n : ℕ, 1 ≤ n →
      (α + n) * (α + n - 1) + P 0 * (α + n) + Q 0 ≠ 0 := by
    intro n hn
    have he : (α + n) * (α + n - 1) + P 0 * (α + n) + Q 0 =
        (n : ℂ) * (n + N) := by linear_combination hα + (n : ℂ) * hlin
    rw [he]
    exact mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
      (by exact_mod_cast (by omega : n + N ≠ 0))
  obtain ⟨R₀, hR₀, Y, hY, hY₀, hEY⟩ := exists_local_analytic_frobenius_factor hP hQ hα hden
  obtain ⟨p, rp, hp⟩ := hP
  obtain ⟨q, rq, hq⟩ := hQ
  obtain ⟨a, ra, ha⟩ := hY 0 (Metric.mem_ball_self hR₀)
  let bound := min rp (min rq (min ra (ENNReal.ofReal R₀)))
  have hbpos : 0 < bound := lt_min hp.r_pos
    (lt_min hq.r_pos (lt_min ha.r_pos (ENNReal.ofReal_pos.mpr hR₀)))
  obtain ⟨R, _, hR, hRb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbpos
  have hpos : 0 < R := ENNReal.ofReal_pos.mp hR
  have hpbound : bound ≤ rp := min_le_left _ _
  have hqbound : bound ≤ rq := (min_le_right _ _).trans (min_le_left _ _)
  have habound : bound ≤ ra := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hRbound : bound ≤ ENNReal.ofReal R₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hRR₀ : R < R₀ := (ENNReal.ofReal_lt_ofReal_iff hR₀).mp (hRb.trans_le hRbound)
  have hp' := hp.mono hR (hRb.trans_le hpbound).le
  have hq' := hq.mono hR (hRb.trans_le hqbound).le
  have ha' := ha.mono hR (hRb.trans_le habound).le
  rw [p.eq_ofScalars_coeff] at hp'
  rw [q.eq_ofScalars_coeff] at hq'
  rw [a.eq_ofScalars_coeff] at ha'
  have hp₀ : p.coeff 0 = P 0 := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
      mul_one] using hp'.coeff_zero (fun _ => 1)
  have hq₀ : q.coeff 0 = Q 0 := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
      mul_one] using hq'.coeff_zero (fun _ => 1)
  have ha₀ : a.coeff 0 = 1 := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul,
      mul_one, hY₀] using ha'.coeff_zero (fun _ => 1)
  have hmem {z : ℂ} (hz : ‖z‖ < R) : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa only [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] using hz
  obtain ⟨B, c, hB, hB₀, hc, hEB⟩ := exists_analytic_resonant_factor
    (fun z hz => hp'.hasSum_mul_pow (hmem hz)) (fun z hz => hq'.hasSum_mul_pow (hmem hz))
    ha' ha₀ (by simpa only [hp₀, hq₀] using hβ)
    (by simpa only [hp₀] using hsum) hN
  exact ⟨R, hpos, Y, B, c, hY.mono (Metric.ball_subset_ball hRR₀.le), hB, hY₀, hB₀, hc,
    (fun z hz => hEY z (hz.trans hRR₀)), hEB⟩
end ODE

namespace Complex
/-- Differential residual and Wronskian of a logarithmic pair on the exponential cover. -/
theorem exp_mul_comp_log_pair {Y B : ℂ → ℂ} {α β c w P Q : ℂ}
    (hY : AnalyticAt ℂ Y (exp w)) (hB : AnalyticAt ℂ B (exp w)) :
    let A := fun v => exp (α * v) * Y (exp v)
    let G := fun v => exp (β * v) * B (exp v) + c * (v * A v)
    (deriv (deriv G) w + (P - 1) * deriv G w + Q * G w =
      exp (β * w) * (exp w ^ 2 * deriv (deriv B) (exp w) +
        exp w * (2 * β + P) * deriv B (exp w) +
        (β * (β - 1) + β * P + Q) * B (exp w)) +
      c * (w * exp (α * w) * (exp w ^ 2 * deriv (deriv Y) (exp w) +
        exp w * (2 * α + P) * deriv Y (exp w) +
        (α * (α - 1) + α * P + Q) * Y (exp w)) +
        exp (α * w) * (2 * exp w * deriv Y (exp w) +
          (2 * α + P - 1) * Y (exp w)))) ∧
    ODE.wronskian A G w = exp (α * w) * exp (β * w) *
      (exp w * (Y (exp w) * deriv B (exp w) - B (exp w) * deriv Y (exp w)) +
        (β - α) * Y (exp w) * B (exp w)) + c * (A w) ^ 2 := by
  intro A G
  let D := fun v => exp (β * v) * B (exp v)
  let T := fun v => v * A v
  have hA : AnalyticAt ℂ A w := (analyticAt_const.mul analyticAt_id).cexp.mul
    (hY.comp analyticAt_cexp)
  have hD : AnalyticAt ℂ D w := (analyticAt_const.mul analyticAt_id).cexp.mul
    (hB.comp analyticAt_cexp)
  have hT : AnalyticAt ℂ T w := analyticAt_id.mul hA
  have hdT : deriv T w = A w + w * deriv A w := by
    simpa only [T, Pi.mul_def, id_eq, one_mul] using
      ((hasDerivAt_id w).mul hA.differentiableAt.hasDerivAt).deriv
  have hddT := deriv_deriv_smul_scomp (A := id) (z := id) (W := A)
    contDiffAt_id contDiffAt_id hA.contDiffAt
  have hid : deriv (id : ℂ → ℂ) = fun _ => 1 := funext fun z => deriv_id z
  rw [hid] at hddT
  simp only [smul_eq_mul, id_eq, deriv_const, one_pow, mul_one,
    mul_zero, add_zero, zero_mul] at hddT
  have hdG : deriv G w = deriv D w + c * deriv T w :=
    (hD.differentiableAt.hasDerivAt.add (hT.differentiableAt.hasDerivAt.const_mul c)).deriv
  have hcT : AnalyticAt ℂ (fun v => c * T v) w := analyticAt_const.mul hT
  have hddG := iteratedDeriv_fun_add (n := 2) hD.contDiffAt hcT.contDiffAt
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_zero] at hddG
  have hdA : deriv A w = exp (α * w) * α * Y (exp w) +
      exp (α * w) * (deriv Y (exp w) * exp w) := by
    simpa only [id_eq, Function.comp_def, Pi.mul_def, mul_one] using
      ((((hasDerivAt_id w).const_mul α).cexp).mul
        (hY.differentiableAt.hasDerivAt.comp w (hasDerivAt_exp w))).deriv
  constructor
  · have hresA := exp_mul_comp_residual (α := α) (P := P) (Q := Q) hY
    have hresD := exp_mul_comp_residual (α := β) (P := P) (Q := Q) hB
    dsimp only at hresA hresD
    rw [hddG, hdG, hddT, hdT, hdA]
    rw [hdA] at hresA
    dsimp only [G, T, A, D]
    linear_combination hresD + c * w * hresA
  · have hW := wronskian_exp_mul_comp (α := α) (β := β) hY hB
    rw [ODE.wronskian, hdG, hdT]
    dsimp only [ODE.wronskian] at hW
    dsimp only [G, D, T, A] at *
    linear_combination hW
end Complex
