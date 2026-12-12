/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import DLMF.IncompleteGamma.Asymptotics.UniformCoordinates
import DLMF.IncompleteGamma.Asymptotics.DiagonalRayLaplace
import DLMF.Core.LogarithmicLaplace
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMFMathlib.Analysis.Asymptotics.Watson
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Watson expansion for the diagonal incomplete Gamma function

Expanding the analytic part of the density in the saddle coordinate gives
half-integer powers of the phase. The Laplace moments of these powers give
the corresponding Gamma factors. The rotation-dependent phases cancel
against the phases of the same powers of the Laplace parameter.
-/

public noncomputable section

open Asymptotics Complex DLMF.Core Filter MeasureTheory Set
open scoped Real Topology Interval

namespace DLMF.Confluent.IncompleteGammaAsymptotics

/-- Taylor coefficient of the derivative of the inverse logarithmic map. -/
private def diagonalTaylorCoeff (n : ℕ) : ℂ :=
  iteratedDeriv n (deriv gammaUniformInverseLog) 0 / n.factorial

/-- Half integer exponent (n + 1)/2 in Watson’s lemma. -/
private def diagonalPower (n : ℕ) : ℂ := ((n : ℂ) + 1) / 2

/-- Complex ray direction with modulus √2 and half angle. -/
private def diagonalRayUnit (y : ℝ) : ℂ := (Real.sqrt 2 : ℂ) * exp ((y / 2 : ℝ) * I)

/-- The diagonal ray direction is nonzero. -/
private theorem diagonalRayUnit_ne_zero (y : ℝ) : diagonalRayUnit y ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') (exp_ne_zero _)

/-- Taylor coefficient after parametrizing the diagonal ray. -/
private def diagonalRayCoeff (y : ℝ) (n : ℕ) : ℂ :=
  diagonalRayUnit y ^ n / diagonalRayUnit y * diagonalTaylorCoeff n

/-- Factor a diagonal ray point into radius and direction. -/
private theorem diagonalRayPoint_eq (y r : ℝ) :
    diagonalRayPoint y r = diagonalRayUnit y * (Real.sqrt r : ℂ) := by
  rw [diagonalRayPoint, diagonalRayUnit, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_mul]
  ring

/-- The Watson exponents have positive real part. -/
private theorem diagonalPower_pos (n : ℕ) : 0 < (diagonalPower n).re := by
  simp only [diagonalPower, div_ofNat_re, add_re, natCast_re, one_re]
  positivity

/-- Express the real Watson power using a square root. -/
private theorem rpow_diagonalPower {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ ((diagonalPower n).re - 1) = Real.sqrt r ^ n / Real.sqrt r := by
  have he : (diagonalPower n).re - 1 = (1 / 2) * (n : ℝ) - 1 / 2 := by
    simp only [diagonalPower, div_ofNat_re, add_re, natCast_re, one_re]
    ring
  rw [he, Real.rpow_sub hr, Real.rpow_mul hr.le, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Express the complex Watson power using a square root. -/
private theorem cpow_diagonalPower {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r : ℂ) ^ (diagonalPower n - 1) = (Real.sqrt r : ℂ) ^ n / (Real.sqrt r : ℂ) := by
  have he : diagonalPower n - 1 = (↑((diagonalPower n).re - 1) : ℂ) := by
    apply Complex.ext <;> simp [diagonalPower, div_ofNat_re, div_ofNat_im]
  rw [he, ← Complex.ofReal_cpow hr.le, rpow_diagonalPower hr, ofReal_div, ofReal_pow]

/-- Positive radii give nonzero diagonal ray points. -/
private theorem diagonalRayPoint_ne_zero (y : ℝ) {r : ℝ} (hr : 0 < r) :
    diagonalRayPoint y r ≠ 0 := by
  rw [diagonalRayPoint_eq y r]
  exact mul_ne_zero (diagonalRayUnit_ne_zero y)
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')

/-- Separate phase and radius in the diagonal ray power. -/
private theorem diagonalRayPower_eq {y r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r : ℂ) ^ (diagonalPower n - 1) * diagonalRayCoeff y n =
      diagonalTaylorCoeff n * diagonalRayPoint y r ^ n / diagonalRayPoint y r := by
  rw [diagonalRayCoeff, cpow_diagonalPower hr, diagonalRayPoint_eq y r, mul_pow]
  field_simp [diagonalRayUnit_ne_zero y, ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne']

/-- Taylor remainder bound for the diagonal ray density. -/
private theorem isBigO_diagonalRayDensity_sub_sum {y : ℝ} (hy : |y| < 3 * π / 2)
    (N : ℕ) :
    (fun r : ℝ => diagonalRayDensity y r - ∑ n ∈ Finset.range N,
      (r : ℂ) ^ (diagonalPower n - 1) * diagonalRayCoeff y n) =O[𝓝[>] 0]
        fun r => r ^ ((diagonalPower N).re - 1) := by
  have ha := (IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog 0
    (Metric.mem_ball_self (by positivity : 0 < 2 * Real.sqrt π))).deriv
  have ht : Tendsto (diagonalRayPoint y) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (diagonalRayPoint y) := by unfold diagonalRayPoint; fun_prop
    have h0 : diagonalRayPoint y 0 = 0 := by simp [diagonalRayPoint]
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := isBigO_iff.mp
    ((ha.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).comp_tendsto ht)
  refine isBigO_iff.mpr ⟨C * ((Real.sqrt 2) ^ N / Real.sqrt 2), ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin, ht.eventually diagonalSaddleDensity_mul_eventuallyEq]
    with r hCr hr hQ
  have hr' : 0 < r := hr
  let η := diagonalRayPoint y r
  have hη : η ≠ 0 := diagonalRayPoint_ne_zero y hr'
  have heq : diagonalRayDensity y r = deriv gammaUniformInverseLog η / η := by
    have h := hQ (diagonalRayPoint_mem hy hr')
    rw [eq_div_iff hη, diagonalRayDensity, mul_comm]
    exact h
  simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (norm_nonneg _)] at hCr
  have hpow : ‖η‖ ^ N / ‖η‖ =
      ((Real.sqrt 2) ^ N / Real.sqrt 2) * r ^ ((diagonalPower N).re - 1) := by
    rw [norm_diagonalRayPoint, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
      rpow_diagonalPower hr', div_mul_div_comm]
  simp only [diagonalRayPower_eq hr', heq, ← Finset.sum_div]
  change ‖deriv gammaUniformInverseLog η / η -
    (∑ n ∈ Finset.range N, diagonalTaylorCoeff n * η ^ n) / η‖ ≤ _
  rw [← sub_div, norm_div, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr'.le _)]
  calc
    _ ≤ C * ‖η‖ ^ N / ‖η‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact hCr
    _ = _ := by rw [mul_div_assoc, hpow, mul_assoc]

/-- Watson expansion of the diagonal integral. -/
private theorem hasAsymptoticExpansion_diagonalWatson {y δ : ℝ}
    (hy : |y| < 3 * π / 2) (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun n (z : ℂ) => z ^ (-diagonalPower n))
      (fun n => Gamma (diagonalPower n) * diagonalRayCoeff y n)
      (fun z : ℂ => ∫ r in Ioi (0 : ℝ), exp (-(z * r)) • diagonalRayDensity y r) := by
  intro N
  let G (r : ℝ) := diagonalRayDensity y r - ∑ n ∈ Finset.range N,
    (r : ℂ) ^ (diagonalPower n - 1) * diagonalRayCoeff y n
  have h0 := integrableOn_exp_neg_mul_diagonalRayDensity hy
  have hpow (n : ℕ) : IntegrableOn (fun r : ℝ => Real.exp (-1 * r) •
      ((r : ℂ) ^ (diagonalPower n - 1) * diagonalRayCoeff y n)) (Ioi 0) := by
    change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    simpa only [smul_mul_assoc] using
      (integrableOn_exp_neg_mul_smul_cpow_sub_one (diagonalPower_pos n)
        (by norm_num : (0 : ℝ) < 1)).mul_const (diagonalRayCoeff y n)
  have hintG : IntegrableOn (fun r : ℝ => Real.exp (-1 * r) • G r) (Ioi 0) := by
    refine (h0.sub (integrable_finsetSum (Finset.range N) fun n _ => hpow n)).congr_fun ?_
      measurableSet_Ioi
    intro r _
    simp only [G, Pi.sub_apply, smul_sub, Finset.smul_sum]
  have hb := isBigO_integral_cexp_smul_sector (diagonalPower_pos N) hδ hintG
    (isBigO_diagonalRayDensity_sub_sum hy N)
  refine (hb.trans (isBigO_norm_rpow_cpow_neg_sector δ (diagonalPower N))).congr'
    ?_ EventuallyEq.rfl
  refine eventually_sectorAtTop (R := 1 / δ) fun z hzR hzs => ?_
  have hz : 1 ≤ z.re := by
    rw [div_le_iff₀ hδ] at hzR
    linarith
  have hp (n : ℕ) : IntegrableOn (fun r : ℝ => exp (-(z * r)) •
      ((r : ℂ) ^ (diagonalPower n - 1) * diagonalRayCoeff y n)) (Ioi 0) :=
    integrableOn_cexp_neg_mul_smul_of_le (hpow n) hz
  simp only [G, smul_sub, Finset.smul_sum]
  rw [integral_sub (integrableOn_cexp_neg_mul_smul_of_le h0 hz)
      (integrable_finsetSum (Finset.range N) fun n _ => hp n),
    integral_finsetSum (Finset.range N) fun n _ => hp n]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [smul_eq_mul, ← mul_assoc, integral_mul_const]
  simp_rw [mul_comm (exp (_ : ℂ))]
  rw [integral_cpow_mul_cexp_neg_mul_Ioi (diagonalPower_pos n)
    (show 0 < z.re by linarith)]
  ring

/-- The diagonal asymptotic coefficients are the saddle Taylor coefficients multiplied
by their Laplace moments. -/
@[irreducible] def diagonalCoeff (n : ℕ) : ℂ :=
  Gamma (diagonalPower n) * diagonalRayCoeff 0 n

/-- Extract the angular phase of each ray coefficient. -/
private theorem diagonalRayCoeff_phase (y : ℝ) (n : ℕ) :
    exp ((1 - diagonalPower n) * y * I) * diagonalRayCoeff y n = diagonalRayCoeff 0 n := by
  let S : ℂ := Real.sqrt 2
  have he (t : ℝ) : diagonalRayUnit t = S * exp ((t / 2 : ℝ) * I) := rfl
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [diagonalRayCoeff, he, zero_div, ofReal_zero, zero_mul, exp_zero, mul_one, mul_pow]
  rw [← exp_nat_mul]
  have hφ : exp ((1 - diagonalPower n) * y * I) * exp (n * ((y / 2 : ℝ) * I)) =
      exp ((y / 2 : ℝ) * I) := by
    rw [← exp_add]
    congr 1
    unfold diagonalPower
    push_cast
    ring
  calc
    _ = S ^ n / S * diagonalTaylorCoeff n *
        (exp ((1 - diagonalPower n) * y * I) * exp (n * ((y / 2 : ℝ) * I)) /
          exp ((y / 2 : ℝ) * I)) := by field_simp [hS, exp_ne_zero]
    _ = _ := by rw [hφ, div_self (exp_ne_zero _), mul_one]

/-- Diagonal expansion on a strip in logarithmic coordinates. -/
private theorem hasAsymptoticExpansion_diagonal_logStrip {y d : ℝ}
    (hy : |y| < 3 * π / 2) (hd : 0 < d) :
    HasAsymptoticExpansion (logStripAtTop y d)
      (fun n (w : ℂ) => exp ((exp w - 1) * w - exp w + (1 - (n : ℂ)) * w / 2))
      diagonalCoeff (fun w => upperIncompleteGammaOnLog (exp w) w) := by
  have hs : 0 < Real.sin (min d (π / 2)) := by
    exact Real.sin_pos_of_pos_of_lt_pi (lt_min hd (by positivity))
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  have h := (hasAsymptoticExpansion_diagonalWatson hy hs).comp_tendsto
    (tendsto_cexp_mul_logStripAtTop y hd)
  have he := h.smul_left (fun w : ℂ => exp (exp w * w - exp w + y * I))
  refine ((he.smul_scale (κ := fun n => exp ((1 - diagonalPower n) * y * I))
    fun n => ?_).congr_coeff (fun n => ?_)).congr' ?_
  · refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hw' : |w.im + y| < π / 2 := lt_of_le_of_lt hw (by linarith)
    have hlog : log (exp (w + y * I)) = w + y * I := by
      apply log_exp <;> simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_one, mul_zero, add_zero] <;> linarith [(abs_lt.mp hw').1, (abs_lt.mp hw').2,
          Real.pi_pos]
    dsimp only
    rw [← exp_add w _, cpow_def_of_ne_zero (exp_ne_zero _), hlog, ← exp_add, ← exp_add]
    congr 1
    unfold diagonalPower
    ring
  · rw [smul_eq_mul, diagonalCoeff, mul_left_comm, diagonalRayCoeff_phase]
  · refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hw' : |w.im + y| < π / 2 := lt_of_le_of_lt hw (by linarith)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [upperIncompleteGammaOnLog_diagonal_eq_rayLaplace hy hw', diagonalRayLaplace,
      exp_add w _, exp_add (exp w * w - exp w), mul_assoc]

/-- Cover the logarithmic sector by diagonal strips. -/
private theorem logSector_le_sup_diagonal_strips {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π) :
    let d := min δ (2 * π - δ)
    let a := 3 * π / 2 - d / 2
    logSector (2 * π - δ) ≤ logStripAtTop a (d / 8) ⊔ logStripAtTop (a / 3) (d / 8) ⊔
      logStripAtTop (-(a / 3)) (d / 8) ⊔ logStripAtTop (-a) (d / 8) := by
  intro d a
  have hd : 0 < d := lt_min hδ (sub_pos.mpr hδ')
  have hdδ : d ≤ δ := min_le_left _ _
  have ha : a = 3 * π / 2 - d / 2 := rfl
  let A : Set ℂ := {w | |w.im| ≤ 2 * π - δ}
  let U₁ : Set ℂ := {w | |w.im + a| ≤ π / 2 - d / 8}
  let U₂ : Set ℂ := {w | |w.im + a / 3| ≤ π / 2 - d / 8}
  let U₃ : Set ℂ := {w | |w.im + -(a / 3)| ≤ π / 2 - d / 8}
  let U₄ : Set ℂ := {w | |w.im + -a| ≤ π / 2 - d / 8}
  have hsub : A ⊆ ((U₁ ∪ U₂) ∪ U₃) ∪ U₄ := by
    intro w hw
    have h := abs_le.mp (show |w.im| ≤ 2 * π - δ from hw)
    by_cases h₁ : w.im ≤ -(2 * a / 3)
    · refine Or.inl (Or.inl (Or.inl ?_))
      change |w.im + a| ≤ π / 2 - d / 8
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [h.1, hdδ, hd, ha]
      · linarith only [h₁, hd, ha]
    by_cases h₂ : w.im ≤ 0
    · refine Or.inl (Or.inl (Or.inr ?_))
      change |w.im + a / 3| ≤ π / 2 - d / 8
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [lt_of_not_ge h₁, hd, ha]
      · linarith only [h₂, hd, ha]
    by_cases h₃ : w.im ≤ 2 * a / 3
    · refine Or.inl (Or.inr ?_)
      change |w.im + -(a / 3)| ≤ π / 2 - d / 8
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [lt_of_not_ge h₂, hd, ha]
      · linarith only [h₃, hd, ha]
    · refine Or.inr ?_
      change |w.im + -a| ≤ π / 2 - d / 8
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [lt_of_not_ge h₃, hd, ha]
      · linarith only [h.2, hdδ, hd, ha]
  have hleft := inf_le_inf_left (comap (fun w : ℂ => Real.exp w.re) atTop) (principal_mono.mpr hsub)
  simpa only [← sup_principal, inf_sup_left, logSector, logStripAtTop, A, U₁, U₂, U₃, U₄]
    using hleft

/-- The expansion holds on each closed subsector of the continued diagonal function. -/
theorem hasAsymptoticExpansion_diagonal_logSector {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 2 * π) :
    HasAsymptoticExpansion (logSector (2 * π - δ))
      (fun n (w : ℂ) => exp ((exp w - 1) * w - exp w + (1 - (n : ℂ)) * w / 2))
      diagonalCoeff (fun w => upperIncompleteGammaOnLog (exp w) w) := by
  let d := min δ (2 * π - δ)
  let a := 3 * π / 2 - d / 2
  have hd : 0 < d := lt_min hδ (sub_pos.mpr hδ')
  have hdπ : d ≤ π := by linarith [min_le_left δ (2 * π - δ), min_le_right δ (2 * π - δ)]
  have hθ : |a| < 3 * π / 2 := by
    rw [abs_lt]
    dsimp [a]
    constructor <;> linarith [Real.pi_pos]
  have hθ' : |a / 3| < 3 * π / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.pi_pos]
  have hsmall : 0 < d / 8 := by positivity
  have h₁ := hasAsymptoticExpansion_diagonal_logStrip hθ hsmall
  have h₂ := hasAsymptoticExpansion_diagonal_logStrip hθ' hsmall
  have h₃ := hasAsymptoticExpansion_diagonal_logStrip (y := -(a / 3))
    (by simpa only [abs_neg] using hθ') hsmall
  have h₄ := hasAsymptoticExpansion_diagonal_logStrip (y := -a)
    (by simpa only [abs_neg] using hθ) hsmall
  exact (((h₁.sup h₂).sup h₃).sup h₄).mono (logSector_le_sup_diagonal_strips hδ hδ')

/-- Identify the Taylor coefficients of the diagonal density. -/
private theorem diagonalTaylorCoeff_eq (n : ℕ) :
    diagonalTaylorCoeff n = (n + 1 : ℂ) * gammaUniformAlpha (n + 1) -
      if n = 1 then 1 else 0 := by
  let F (z : ℂ) := exp (gammaUniformInverseLog z)
  let P (z : ℂ) := z ^ 2 / 2
  have ha := IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog 0
    (Metric.mem_ball_self (by positivity : 0 < 2 * Real.sqrt π))
  have hF : AnalyticAt ℂ F 0 := ha.cexp
  have hP : AnalyticAt ℂ P 0 := (analyticAt_id.fun_pow 2).div_const (c := 2)
  have he : gammaUniformInverseLog =ᶠ[𝓝 (0 : ℂ)] fun z => (F z - 1) - P z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < 2 * Real.sqrt π by positivity)]
      with z hz
    obtain ⟨_, hs, he⟩ := gammaUniformInverseLog_spec.2.2 z (by simpa using hz)
    have h := gammaUniformEta_equation hs
    rw [he] at h
    change z ^ 2 / 2 = F z - 1 - gammaUniformInverseLog z at h
    change gammaUniformInverseLog z = F z - 1 - z ^ 2 / 2
    linear_combination h
  have hd := he.iteratedDeriv_eq (n + 1)
  have hc : ContDiffAt ℂ (n + 1 : ℕ) (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
  rw [iteratedDeriv_fun_sub (hF.contDiffAt.sub hc) hP.contDiffAt,
    iteratedDeriv_fun_sub hF.contDiffAt hc] at hd
  have hC : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
    simp [iteratedDeriv_succ']
  rw [hC, sub_zero] at hd
  have hquad : iteratedDeriv (n + 1) P 0 = if n = 1 then 1 else 0 := by
    rw [show P = (fun z : ℂ => z ^ 2 / 2) from rfl, iteratedDeriv_div_const,
      iteratedDeriv_fun_pow_zero]
    by_cases hn : n = 1
    · norm_num [hn]
    · have hne : n + 1 ≠ 2 := by omega
      simp [hn, hne]
  rw [diagonalTaylorCoeff, ← iteratedDeriv_succ', hd, hquad, gammaUniformAlpha,
    Nat.factorial_succ]
  push_cast
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  change _ = _ * (iteratedDeriv (n + 1) F 0 / _) - _
  by_cases hn : n = 1
  · subst n
    norm_num
    ring
  · simp only [hn, ↓reduceIte, sub_zero]
    field_simp [hnf, hn1]

/-- The diagonal coefficient as a Laplace moment of the inverse saddle coordinate. -/
theorem diagonalCoeff_eq_moment (n : ℕ) :
    diagonalCoeff n = Gamma (((n : ℂ) + 1) / 2) * ((Real.sqrt 2 : ℂ) ^ n / Real.sqrt 2) *
      ((n + 1 : ℂ) * gammaUniformAlpha (n + 1) - if n = 1 then 1 else 0) := by
  unfold diagonalCoeff diagonalPower diagonalRayCoeff diagonalRayUnit
  rw [diagonalTaylorCoeff_eq]
  simp only [zero_div, ofReal_zero, zero_mul, exp_zero, mul_one, mul_assoc]

/-- The first six diagonal Taylor coefficients. -/
private theorem diagonalTaylorCoeff_lt_six {n : ℕ} (hn : n < 6) :
    diagonalTaylorCoeff n = ([1, -1 / 3, 1 / 12, -2 / 135, 1 / 864, 1 / 2835] : List ℂ)[n]! := by
  have h3 := gammaUniformAlpha_printed 0 (by decide)
  have h4 := gammaUniformAlpha_printed 1 (by decide)
  have h5 := gammaUniformAlpha_printed 2 (by decide)
  have h6 := gammaUniformAlpha_printed 3 (by decide)
  norm_num at h3 h4 h5 h6
  interval_cases n <;> norm_num [diagonalTaylorCoeff_eq, gammaUniformAlpha_one,
    gammaUniformAlpha_two, h3, h4, h5, h6]

/-- The first six diagonal coefficients have the printed values in DLMF 8.11.12. -/
theorem diagonalCoeff_lt_six {n : ℕ} (hn : n < 6) :
    diagonalCoeff n = ([Real.sqrt (π / 2), -1 / 3, Real.sqrt (2 * π) / 24,
      -4 / 135, Real.sqrt (2 * π) / 576, 8 / 2835] : List ℂ)[n]! := by
  let S : ℂ := Real.sqrt 2
  let P : ℂ := Real.sqrt π
  have hS : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hS2 : S ^ 2 = 2 := by
    change (↑(Real.sqrt 2) : ℂ) ^ 2 = 2
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hSP : S * P = (Real.sqrt (2 * π) : ℂ) := by
    change (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) = _
    rw [← ofReal_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hSP' : P / S = (Real.sqrt (π / 2) : ℂ) := by
    change (Real.sqrt π : ℂ) / (Real.sqrt 2 : ℂ) = _
    rw [← ofReal_div, Real.sqrt_div Real.pi_pos.le]
  have hG0 : Gamma (1 / 2) = P := by
    rw [Gamma_one_half_eq, ← show (↑((1 / 2 : ℝ)) : ℂ) = 1 / 2 by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hG2 : Gamma (3 / 2) = P / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), hG0]
    ring
  have hG3 : Gamma 2 = 1 := by
    norm_num
  have hG4 : Gamma (5 / 2) = 3 * P / 4 := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), hG2]
    ring
  have hG5 : Gamma 3 = 2 := by
    norm_num
  have hD (k : ℕ) : diagonalRayCoeff 0 k = S ^ k / S * diagonalTaylorCoeff k := by
    simp [diagonalRayCoeff, diagonalRayUnit, S]
  rw [diagonalCoeff, hD, diagonalTaylorCoeff_lt_six hn]
  interval_cases n
  · norm_num [diagonalPower, hG0]
    simpa [div_eq_mul_inv] using hSP'
  · norm_num [diagonalPower, hS, Gamma_one]
  · norm_num [diagonalPower, hG2, ← hSP]
    field_simp [hS]
    ring
  · norm_num [diagonalPower, hG3]
    rw [show S ^ 3 = S ^ 2 * S by ring, hS2, mul_div_cancel_right₀ _ hS]
    norm_num
  · norm_num [diagonalPower, hG4, ← hSP]
    rw [show S ^ 4 = S ^ 2 * S ^ 2 by ring, hS2]
    field_simp [hS]
    change 3 * P * (2 : ℂ) ^ 2 * 576 = 4 * S * 864 * S * P
    linear_combination (-3456 * P) * hS2
  · norm_num [diagonalPower, hG5]
    rw [show S ^ 5 = S ^ 2 * S ^ 2 * S by ring, hS2, mul_div_cancel_right₀ _ hS]
    norm_num

end DLMF.Confluent.IncompleteGammaAsymptotics
