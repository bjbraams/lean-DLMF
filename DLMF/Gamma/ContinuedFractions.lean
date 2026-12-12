/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Bernoulli

import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMFMathlib.Algebra.Polynomial.SymmetricMoments
import DLMFMathlib.Analysis.InnerProductSpace.WeightedPolynomialDensity
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.PSeries
import DLMFMathlib.Analysis.Integral.SeriesIntegrability

/-!
# Continued fraction for Binet's function (DLMF §5.10)

Stieltjes's continued fraction for Binet's function
`J(z) = ln Γ(z) - ((z - 1/2) ln z - z + (1/2) ln 2π)` (DLMF 5.10.1):
`J(z) = a₀/(z + a₁/(z + a₂/(z + ⋯)))` for `Re z > 0`.

The asymptotic series `J(z) ∼ ∑_{k ≥ 0} (-1)^k μ_k z^{-2k-1}` has the Stieltjes moments
`μ_k = |B_{2k+2}| / ((2k+2)(2k+1))`. With `x = z⁻²` the continued fraction is the S-fraction
`a₀/(1 + a₁x/(1 + a₂x/(1 + ⋯)))` of `∑ (-1)^k μ_k x^k`, so its partial numerators are the
classical ratios of Hankel determinants `H_n^{(k)} = det (μ_{i+j+k})_{0 ≤ i,j < n}`:
`a₀ = μ₀`, `a_{2m-1} = H_m^{(1)} H_{m-1}^{(0)} / (H_m^{(0)} H_{m-1}^{(1)})` and
`a_{2m} = H_{m+1}^{(0)} H_{m-1}^{(1)} / (H_m^{(0)} H_m^{(1)})`. DLMF prints `a₀, …, a₆`:
`1/12, 1/30, 53/210, 195/371, 22999/22737, 29944523/19733142, 109535241009/48264275462`.

## Main definitions

* `binetMoment`: the Stieltjes moments `μ_k`.
* `binetHankelDet`: the Hankel determinants `H_n^{(k)}` of the moments.
* `logGammaContFractCoeff`: the partial numerators `a_k` of DLMF 5.10.1.
* `logGammaContinuedFraction`: the continued fraction `a₀/(z + a₁/(z + ⋯))` of DLMF 5.10.1.
* `logGammaBinet`: Binet's function on the positive real axis, the left side of DLMF 5.10.1.

## Main results

* `logGammaContFractCoeff_zero`, `logGammaContFractCoeff_one`: `a₀ = 1/12`, `a₁ = 1/30`.
* `logGammaContFractCoeff_printed`: the printed values `a₂, …, a₆`.
* `tendsto_convs_logGammaContinuedFraction`: convergence to Binet's function for `x > 0`.
-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-- The Stieltjes moments `μ_k = |B_{2k+2}| / ((2k+2)(2k+1))` of Binet's function: its
asymptotic expansion is `∑_{k ≥ 0} (-1)^k μ_k z^{-2k-1}` (DLMF 5.11.1). -/
@[expose]
def binetMoment (k : ℕ) : ℚ :=
  |bernoulli (2 * k + 2)| / ((2 * k + 2) * (2 * k + 1))

/-- The Hankel determinant `H_n^{(k)} = det (μ_{i+j+k})_{0 ≤ i,j < n}` of the moments
`binetMoment`; `H_0^{(k)} = 1`. -/
@[expose]
def binetHankelDet (n k : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin n => binetMoment (i + j + k)).det

/-- The partial numerators `a_j` of Stieltjes's continued fraction DLMF 5.10.1 for Binet's
function: `a₀ = μ₀`, `a_{2m-1} = H_m^{(1)} H_{m-1}^{(0)} / (H_m^{(0)} H_{m-1}^{(1)})` and
`a_{2m} = H_{m+1}^{(0)} H_{m-1}^{(1)} / (H_m^{(0)} H_m^{(1)})` for `m ≥ 1`, where `μ_k` are the
moments `binetMoment` and `H_n^{(k)}` the Hankel determinants `binetHankelDet`. -/
@[expose,
  dlmf 5.10.E1]
def logGammaContFractCoeff (j : ℕ) : ℂ :=
  if j = 0 then (binetMoment 0 : ℂ)
  else if Odd j then
    ((binetHankelDet ((j + 1) / 2) 1 * binetHankelDet ((j + 1) / 2 - 1) 0 /
      (binetHankelDet ((j + 1) / 2) 0 * binetHankelDet ((j + 1) / 2 - 1) 1) : ℚ) : ℂ)
  else
    ((binetHankelDet (j / 2 + 1) 0 * binetHankelDet (j / 2 - 1) 1 /
      (binetHankelDet (j / 2) 0 * binetHankelDet (j / 2) 1) : ℚ) : ℂ)

/-- The generalized continued fraction `0 + a₀/(z + a₁/(z + ⋯))` with the coefficients
`logGammaContFractCoeff` of DLMF 5.10.1 (Stieltjes's continued fraction for Binet's function). -/
@[expose,
  dlmf 5.10.E1]
def logGammaContinuedFraction (z : ℂ) : GenContFract ℂ where
  h := 0
  s := Stream'.Seq.ofStream fun k => ⟨logGammaContFractCoeff k, z⟩

/-- Binet's function `ln Γ(x) - ((x - 1/2) ln x - x + (1/2) ln 2π)` on the real axis, the left
side of DLMF 5.10.1; it is meaningful for `x > 0`. -/
@[expose,
  dlmf 5.10.E1]
def logGammaBinet (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) + x - (x - 1 / 2) * Real.log x - (1 / 2) * Real.log (2 * π)

/-- Unfolding lemma for `binetMoment`. -/
theorem binetMoment_def (k : ℕ) :
    binetMoment k = |bernoulli (2 * k + 2)| / ((2 * k + 2) * (2 * k + 1)) :=
  rfl

/-- Unfolding lemma for `binetHankelDet`. -/
theorem binetHankelDet_def (n k : ℕ) :
    binetHankelDet n k = (Matrix.of fun i j : Fin n => binetMoment (i + j + k)).det :=
  rfl

/-- The empty Hankel determinant is `1`. -/
@[simp]
theorem binetHankelDet_zero (k : ℕ) : binetHankelDet 0 k = 1 := by
  simp [binetHankelDet]

/-- The `1 × 1` Hankel determinant `H_1^{(k)}` is the moment `μ_k`. -/
@[simp]
theorem binetHankelDet_one (k : ℕ) : binetHankelDet 1 k = binetMoment k := by
  simp [binetHankelDet]

/-- The first moment: `μ₀ = |B₂|/2 = 1/12`. -/
theorem binetMoment_zero : binetMoment 0 = 1 / 12 := by
  rw [binetMoment, bernoulli_two]
  norm_num

/-- The second moment: `μ₁ = |B₄|/12 = 1/360`. -/
theorem binetMoment_one : binetMoment 1 = 1 / 360 := by
  rw [binetMoment, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num

/-- Unfolding lemma for `logGammaContFractCoeff`. -/
theorem logGammaContFractCoeff_def (j : ℕ) :
    logGammaContFractCoeff j =
      if j = 0 then (binetMoment 0 : ℂ)
      else if Odd j then
        ((binetHankelDet ((j + 1) / 2) 1 * binetHankelDet ((j + 1) / 2 - 1) 0 /
          (binetHankelDet ((j + 1) / 2) 0 * binetHankelDet ((j + 1) / 2 - 1) 1) : ℚ) : ℂ)
      else
        ((binetHankelDet (j / 2 + 1) 0 * binetHankelDet (j / 2 - 1) 1 /
          (binetHankelDet (j / 2) 0 * binetHankelDet (j / 2) 1) : ℚ) : ℂ) :=
  rfl

/-- `a₀ = 1/12` in DLMF 5.10.1. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_zero : logGammaContFractCoeff 0 = 1 / 12 := by
  simp [logGammaContFractCoeff, binetMoment_zero]

/-- `a₁ = μ₁/μ₀ = 1/30` in DLMF 5.10.1. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_one : logGammaContFractCoeff 1 = 1 / 30 := by
  simp only [logGammaContFractCoeff, one_ne_zero, ite_false, odd_one, ite_true]
  norm_num [binetMoment_zero, binetMoment_one]

set_option maxHeartbeats 1500000 in
/-- The partial numerators `a₂, …, a₆` of DLMF 5.10.1 as printed there:
`53/210, 195/371, 22999/22737, 29944523/19733142, 109535241009/48264275462`. -/
@[dlmf 5.10.E1]
theorem logGammaContFractCoeff_printed :
    logGammaContFractCoeff 2 = 53 / 210 ∧ logGammaContFractCoeff 3 = 195 / 371 ∧
      logGammaContFractCoeff 4 = 22999 / 22737 ∧
      logGammaContFractCoeff 5 = 29944523 / 19733142 ∧
      logGammaContFractCoeff 6 = 109535241009 / 48264275462 := by
  have μ₂ : binetMoment 2 = 1 / 1260 := by decide +kernel
  have μ₃ : binetMoment 3 = 1 / 1680 := by decide +kernel
  have μ₄ : binetMoment 4 = 1 / 1188 := by decide +kernel
  have μ₅ : binetMoment 5 = 691 / 360360 := by decide +kernel
  have μ₆ : binetMoment 6 = 1 / 156 := by decide +kernel
  have H₂₀ : binetHankelDet 2 0 = 53 / 907200 := by
    norm_num [binetHankelDet, Matrix.det_fin_two, binetMoment_zero, binetMoment_one, μ₂]
  have H₂₁ : binetHankelDet 2 1 = 13 / 12700800 := by
    norm_num [binetHankelDet, Matrix.det_fin_two, binetMoment_one, μ₂, μ₃]
  have H₃₀ : binetHankelDet 3 0 = 22999 / 1056198528000 := by
    norm_num [binetHankelDet, Matrix.det_fin_three, binetMoment_zero, binetMoment_one, μ₂, μ₃, μ₄]
  have H₃₁ : binetHankelDet 3 1 = 80713 / 139418205696000 := by
    norm_num [binetHankelDet, Matrix.det_fin_three, binetMoment_one, μ₂, μ₃, μ₄, μ₅]
  have H₄₀ : binetHankelDet 4 0 = 36511747003 / 1306259359719874560000 := by
    unfold binetHankelDet
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.val_succ,
      show (1 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
      show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide,
      show (3 : Fin 4).succAbove (2 : Fin 3) = 2 by decide,
      binetMoment_zero, binetMoment_one, μ₂, μ₃, μ₄, μ₅, μ₆]
  norm_num [logGammaContFractCoeff, Nat.odd_iff, binetMoment_zero, binetMoment_one, μ₂,
    H₂₀, H₂₁, H₃₀, H₃₁, H₄₀]

/-! ### Moments of the Binet integral -/

open MeasureTheory Set Polynomial
open scoped Polynomial

/-- Logarithmic Binet density on the positive half-line. -/
private def binetHalfLineDensity (t : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (-2 * π * t)) / π

/-- Positivity of the logarithmic density at positive arguments. -/
private theorem binetHalfLineDensity_pos {t : ℝ} (ht : 0 < t) :
    0 < binetHalfLineDensity t := by
  have h := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos] : -2 * π * t < 0)
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith [Real.exp_pos (-2 * π * t)])))
    Real.pi_pos

/-- Measurability of the half-line density. -/
private theorem measurable_binetHalfLineDensity : Measurable binetHalfLineDensity := by
  unfold binetHalfLineDensity
  fun_prop

/-- Exponential series representation of the half-line density. -/
private theorem hasSum_binetHalfLineDensity (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => Real.exp (-(2 * π * (m + 1)) * t) * t ^ j / (π * (m + 1)))
      (binetHalfLineDensity t * t ^ j) := by
  have hq : |Real.exp (-2 * π * t)| < 1 := by
    rw [Real.abs_exp, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  convert ((Real.hasSum_pow_div_log_of_abs_lt_one hq).mul_right (t ^ j / π)) using 1
  · funext m
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show -(2 * π * ((m : ℝ) + 1)) * t = ((m : ℝ) + 1) * (-2 * π * t) by ring]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hm]
  · unfold binetHalfLineDensity
    ring

/-- Integrability of power moments of the half-line density. -/
private theorem binetHalfLineDensity_integrable_moment (j : ℕ) :
    IntegrableOn (fun t => binetHalfLineDensity t * t ^ j) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), binetHalfLineDensity t * t ^ j) =
        2 * (j.factorial : ℝ) * ∑' m : ℕ, 1 / (2 * π * (m + 1)) ^ (j + 2) := by
  let F (m : ℕ) (t : ℝ) := Real.exp (-(2 * π * (m + 1)) * t) * t ^ j / (π * (m + 1))
  have hp (m : ℕ) : 0 < 2 * π * (m + 1 : ℝ) := by positivity
  have hF (m : ℕ) : IntegrableOn (F m) (Ioi 0) := (integrableOn_exp_mul_pow (hp m) j).div_const _
  have hi (m : ℕ) : (∫ t in Ioi (0 : ℝ), F m t) =
      (2 * j.factorial) * (1 / (2 * π * (m + 1)) ^ (j + 2)) := by
    rw [show (F m) = (fun t : ℝ =>
      (Real.exp (-(2 * π * ((m : ℝ) + 1)) * t) * t ^ j) / (π * ((m : ℝ) + 1))) from rfl,
      integral_div, integral_exp_mul_pow (hp m), show j + 2 = (j + 1) + 1 by omega,
      pow_succ (2 * π * ((m : ℝ) + 1)) (j + 1)]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hp' : (2 * π * (m + 1 : ℝ)) ^ (j + 1) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hm, hp']
  have hg : Summable (fun m : ℕ => 1 / (2 * π * (m + 1)) ^ (j + 2)) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by omega : 1 < j + 2))
    simpa only [mul_pow, one_div_mul_one_div, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff (G := ℝ) (f := fun m : ℕ => 1 / (m : ℝ) ^ (j + 2)) 1).mpr h).mul_left
        (1 / (2 * π) ^ (j + 2))
  have hs : Summable (fun m : ℕ => ∫ t in Ioi (0 : ℝ), ‖F m t‖) := by
    have hn (m : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F m t‖) = ∫ t in Ioi (0 : ℝ), F m t :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
        have ht' : 0 < t := ht
        exact Real.norm_of_nonneg (by dsimp only [F]; positivity))
    simp_rw [hn, hi]
    exact hg.mul_left _
  have hts : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), HasSum (fun m => F m t)
      (binetHalfLineDensity t * t ^ j) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hasSum_binetHalfLineDensity j ht
  refine ⟨Integrable.of_ae_hasSum_of_summable_integral_norm
    (measurable_binetHalfLineDensity.mul (measurable_id.pow_const j)).aestronglyMeasurable
    hF hs hts, ?_⟩
  calc (∫ t in Ioi (0 : ℝ), binetHalfLineDensity t * t ^ j) =
      ∫ t in Ioi (0 : ℝ), ∑' m, F m t :=
        integral_congr_ae (hts.mono fun _ h => h.tsum_eq.symm)
    _ = ∑' m, ∫ t in Ioi (0 : ℝ), F m t := (integral_tsum_of_summable_integral_norm hF hs).symm
    _ = _ := by simp_rw [hi, tsum_mul_left]

/-- Even moments of the half-line density are the Binet moments. -/
private theorem integral_binetHalfLineDensity_even_moment (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), binetHalfLineDensity t * t ^ (2 * k)) = (binetMoment k : ℝ) := by
  have h := (binetHalfLineDensity_integrable_moment (2 * k)).2
  rw [h, show 2 * k + 2 = 2 * (k + 1) by omega, (hasSum_recip_two_pi_pow (by omega)).tsum_eq]
  have hp : 0 ≤ (-1 : ℝ) ^ (k + 1 + 1) * (bernoulli (2 * (k + 1)) : ℝ) := by
    have hsum := hasSum_recip_two_pi_pow (by omega : k + 1 ≠ 0)
    have hn : 0 ≤ (∑' m : ℕ, 1 / (2 * π * ((m : ℝ) + 1)) ^ (2 * (k + 1))) :=
      tsum_nonneg fun m => by positivity
    rw [hsum.tsum_eq] at hn
    simpa only [zero_mul] using (le_div_iff₀ (by positivity)).mp hn
  have habs : (-1 : ℝ) ^ (k + 1 + 1) * (bernoulli (2 * (k + 1)) : ℝ) =
      |(bernoulli (2 * (k + 1)) : ℝ)| := by
    conv_lhs => rw [← abs_of_nonneg hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs, binetMoment_def]
  push_cast
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ (2 * k)]
  push_cast
  field_simp
  ring

/-- Represent the Binet correction by the half-line density. -/
private theorem logGammaBinet_eq_integral_halfLineDensity {x : ℝ} (hx : 0 < x) :
    logGammaBinet x = ∫ t in Ioi (0 : ℝ), binetHalfLineDensity t * (x / (x ^ 2 + t ^ 2)) := by
  rw [logGammaBinet, log_Gamma_binet_log hx]
  have h : (∫ t in Ioi (0 : ℝ), binetHalfLineDensity t * (x / (x ^ 2 + t ^ 2))) =
      -(x / π) * ∫ t in Ioi (0 : ℝ), Real.log (1 - Real.exp (-2 * π * t)) / (t ^ 2 + x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold binetHalfLineDensity
    rw [add_comm (x ^ 2)]
    ring
  rw [h]
  ring

/-- Even extension of the half-line density with half its mass on each side. -/
private def binetDensity (t : ℝ) : ℝ := binetHalfLineDensity |t| / 2

/-- Reflection preserves the Binet density. -/
private theorem binetDensity_neg (t : ℝ) : binetDensity (-t) = binetDensity t := by
  simp [binetDensity]

/-- Positivity of the even density away from zero. -/
private theorem binetDensity_pos {t : ℝ} (ht : t ≠ 0) : 0 < binetDensity t :=
  half_pos (binetHalfLineDensity_pos (abs_pos.mpr ht))

/-- Nonnegativity of the Binet density. -/
private theorem binetDensity_nonneg (t : ℝ) : 0 ≤ binetDensity t := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [binetDensity, binetHalfLineDensity]
  · exact (binetDensity_pos ht).le

/-- Measurability of the even Binet density. -/
private theorem measurable_binetDensity : Measurable binetDensity :=
  (measurable_binetHalfLineDensity.comp continuous_abs.measurable).div_const _

/-- Strict positivity of the Binet density almost everywhere. -/
private theorem binetDensity_pos_ae : ∀ᵐ t : ℝ ∂volume, 0 < binetDensity t :=
  ((volume : Measure ℝ).ae_ne 0).mono fun _ ht => binetDensity_pos ht

/-- Integrability of the Binet density times each monomial. -/
private theorem integrable_binetDensity_mul_pow (j : ℕ) :
    Integrable (fun t => binetDensity t * t ^ j) := by
  have hpos : IntegrableOn (fun t => binetDensity t * t ^ j) (Ioi 0) := by
    have hi : IntegrableOn (fun t => binetHalfLineDensity t * t ^ j / 2) (Ioi 0) :=
      (binetHalfLineDensity_integrable_moment j).1.div_const _
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [binetDensity, abs_of_pos (show 0 < t from ht)]
    ring
  have hneg : IntegrableOn (fun t => binetDensity t * t ^ j) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let h : MeasurableEmbedding fun x : ℝ => -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [h.integrableOn_map_iff]
    simp only [Function.comp_def, binetDensity_neg, neg_preimage, neg_Iic, neg_zero]
    refine Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ?_
    have hi : IntegrableOn (fun t => (-1 : ℝ) ^ j * (binetDensity t * t ^ j)) (Ioi 0) :=
      hpos.const_mul _
    refine hi.congr_fun (fun t _ => ?_) measurableSet_Ioi
    rw [← neg_one_mul t, mul_pow]
    ring
  rw [← integrableOn_univ, ← @Iic_union_Ioi ℝ _ 0, integrableOn_union]
  exact ⟨hneg, hpos⟩

/-- Symmetrization preserves all even moments. -/
private theorem integral_binetDensity_mul_even_pow (k : ℕ) :
    (∫ t, binetDensity t * t ^ (2 * k)) = (binetMoment k : ℝ) := by
  have he (t : ℝ) : binetDensity t * t ^ (2 * k) =
      (binetHalfLineDensity |t| * |t| ^ (2 * k)) / 2 := by
    simp [binetDensity, pow_mul, sq_abs]
    ring
  simp_rw [he]
  rw [integral_div, integral_comp_abs (f := fun t => binetHalfLineDensity t * t ^ (2 * k)),
    integral_binetHalfLineDensity_even_moment]
  ring

/-- Integrability of a polynomial against the Binet density. -/
private theorem integrable_binetDensity_mul_eval (p : ℝ[X]) :
    Integrable (fun t => binetDensity t * p.eval t) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine integrable_finsetSum _ (fun j _ => ?_)
  exact ((integrable_binetDensity_mul_pow j).const_mul (p.coeff j)).congr
    (Eventually.of_forall fun _ => by ring)

/-- The moment functional of the even Binet density on the real line. -/
private def binetFunctional : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t : ℝ, binetDensity t * p.eval t
  map_add' p q := by
    simp only [eval_add, mul_add]
    exact integral_add (integrable_binetDensity_mul_eval p) (integrable_binetDensity_mul_eval q)
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul, eval_smul]
    rw [← integral_const_mul]
    congr 1
    funext t
    ring

/-- The moment functional is invariant under negating the polynomial variable. -/
private theorem binetFunctional_comp_neg_X (p : ℝ[X]) :
    binetFunctional (p.comp (-X)) = binetFunctional p := by
  have hn : MeasurableEmbedding fun t : ℝ => -t :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  change (∫ t : ℝ, binetDensity t * (p.comp (-X)).eval t) =
    ∫ t : ℝ, binetDensity t * p.eval t
  simp only [eval_comp, eval_neg, eval_X]
  nth_rw 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [hn.integral_map]
  simp only [binetDensity_neg]

/-- Strict positivity of the moment functional on squares of nonzero polynomials. -/
private theorem binetFunctional_sq_pos (p : ℝ[X]) (hp : p ≠ 0) :
    0 < binetFunctional (p ^ 2) := by
  have hnn : ∀ t : ℝ, 0 ≤ binetDensity t * p.eval t ^ 2 := fun _ =>
    mul_nonneg (binetDensity_nonneg _) (sq_nonneg _)
  have hi := integrable_binetDensity_mul_eval (p ^ 2)
  simp only [eval_pow] at hi
  have hq : (∫ t : ℝ, binetDensity t * p.eval t ^ 2) ≠ 0 := by
    intro hq
    have he := (integral_eq_zero_iff_of_nonneg hnn hi).mp hq
    have hzero : (fun t : ℝ => p.eval t) =ᵐ[volume] 0 := by
      filter_upwards [he, binetDensity_pos_ae] with t ht ht'
      exact eq_zero_of_pow_eq_zero (Or.resolve_left (mul_eq_zero.mp ht) ht'.ne')
    exact hp (Polynomial.funext fun t => by
      have h := Measure.eq_of_ae_eq hzero p.continuous continuous_const
      simpa only [eval_zero, Pi.zero_apply] using congrFun h t)
  change 0 < ∫ t : ℝ, binetDensity t * (p ^ 2).eval t
  simpa only [eval_pow] using (integral_nonneg hnn).lt_of_ne' hq

/-- Odd monomials have zero Binet moment. -/
private theorem binetFunctional_odd_monomial (j : ℕ) (hj : Odd j) :
    binetFunctional (X ^ j) = 0 := by
  have h := binetFunctional_comp_neg_X (X ^ j)
  rw [pow_comp, X_comp, hj.neg_pow, map_neg] at h
  linarith

/-- Evaluate the functional on an even monomial. -/
private theorem binetFunctional_even_monomial (k : ℕ) :
    binetFunctional (X ^ (2 * k)) = (binetMoment k : ℝ) := by
  simpa only [binetFunctional, LinearMap.coe_mk, AddHom.coe_mk, eval_pow, eval_X] using
    integral_binetDensity_mul_even_pow k

/-! ### Hankel determinants and continuants -/

open Polynomial.SymmetricMoments

open Matrix

/-- Reindex a finite family by the parity of the index. -/
private def parityIndexEquiv (n : ℕ) : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n := by
  let e : Fin ((n + 1) / 2) ⊕ Fin (n / 2) → Fin n := Sum.elim (fun i => ⟨2 * i.val, by omega⟩)
    (fun i => ⟨2 * i.val + 1, by omega⟩)
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro i j h
    have hv := congrArg Fin.val h
    rcases i with i | i <;> rcases j with j | j <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro j
    by_cases h : j.val % 2 = 0
    · use Sum.inl ⟨j.val / 2, by omega⟩
      apply Fin.ext
      change 2 * (j.val / 2) = j.val
      omega
    · use Sum.inr ⟨j.val / 2, by omega⟩
      apply Fin.ext
      change 2 * (j.val / 2) + 1 = j.val
      omega

/-- Factor the Hankel determinant into even and odd blocks. -/
private theorem det_binetHankel_blocks (n : ℕ) :
    (hankel binetFunctional n).det =
      (binetHankelDet ((n + 1) / 2) 0 : ℝ) * (binetHankelDet (n / 2) 1 : ℝ) := by
  let e := parityIndexEquiv n
  let A (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => (binetMoment (i.val + j.val + k) : ℝ)
  have hA (m k : ℕ) : (A m k).det = (binetHankelDet m k : ℝ) := by
    rw [binetHankelDet, Rat.cast_det]
    rfl
  have hblocks : (hankel binetFunctional n).submatrix e e =
      Matrix.fromBlocks (A ((n + 1) / 2) 0) 0 0 (A (n / 2) 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change binetFunctional (X ^ (2 * i.val + 2 * j.val)) = _
      rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val + 0) by omega,
        binetFunctional_even_monomial]
      rfl
    · change binetFunctional (X ^ (2 * i.val + (2 * j.val + 1))) = 0
      exact binetFunctional_odd_monomial _ ⟨i.val + j.val, by omega⟩
    · change binetFunctional (X ^ (2 * i.val + 1 + 2 * j.val)) = 0
      exact binetFunctional_odd_monomial _ ⟨i.val + j.val, by omega⟩
    · change binetFunctional (X ^ (2 * i.val + 1 + (2 * j.val + 1))) = _
      rw [show 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) by omega,
        binetFunctional_even_monomial]
      rfl
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₂₁, hA, hA]

/-- Orthogonal polynomial for the Binet moment functional. -/
private def binetPolynomial (n : ℕ) : ℝ[X] := polynomial binetFunctional n

/-- Initial mass and subsequent ratios of consecutive squared polynomial norms. -/
private def binetCoefficient (j : ℕ) : ℝ :=
  if j = 0 then binetFunctional 1 else
    binetFunctional (binetPolynomial j ^ 2) / binetFunctional (binetPolynomial (j - 1) ^ 2)

/-- Positivity of every Binet recurrence coefficient. -/
private theorem binetCoefficient_pos (j : ℕ) : 0 < binetCoefficient j := by
  unfold binetCoefficient
  split
  · simpa only [polynomial_zero, one_pow] using
      apply_sq_polynomial_pos binetFunctional binetFunctional_sq_pos 0
  · exact div_pos (apply_sq_polynomial_pos binetFunctional binetFunctional_sq_pos j)
      (apply_sq_polynomial_pos binetFunctional binetFunctional_sq_pos (j - 1))

/-- Identify the log Gamma continued fraction coefficients with the real recurrence. -/
private theorem logGammaContFractCoeff_eq_ofReal_binetCoefficient (j : ℕ) :
    logGammaContFractCoeff j = (binetCoefficient j : ℂ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h := binetFunctional_even_monomial 0
    simp only [mul_zero, pow_zero] at h
    simp [logGammaContFractCoeff_def, binetCoefficient, h]
  have hj0 : j ≠ 0 := hj.ne'
  have hsucc : j - 1 + 1 = j := by omega
  have hden := div_apply_sq_eq_det_hankel binetFunctional binetFunctional_comp_neg_X
    binetFunctional_sq_pos (j - 1)
  rw [hsucc, show j - 1 + 2 = j + 1 by omega] at hden
  have hpos : 0 < (hankel binetFunctional j).det :=
    det_hankel_pos binetFunctional binetFunctional_comp_neg_X binetFunctional_sq_pos j
  have hval : binetCoefficient j = (hankel binetFunctional (j + 1)).det *
      (hankel binetFunctional (j - 1)).det / (hankel binetFunctional j).det ^ 2 := by
    rw [binetCoefficient, ite_eq_right hj0]
    exact hden
  rw [hval]
  simp_rw [det_binetHankel_blocks] at hpos ⊢
  rw [logGammaContFractCoeff_def, ite_eq_right hj0]
  cases Nat.even_or_odd j with
  | inl heven =>
    obtain ⟨k, rfl⟩ := heven
    rw [ite_eq_right (by simp [Nat.odd_iff]; omega)]
    simp only [← Complex.ofReal_ratCast, Complex.ofReal_inj]
    push_cast
    have h₀ : (k + k + 1) / 2 = k := by omega
    have h₁ : (k + k) / 2 = k := by omega
    have h₂ : (k + k + 1 + 1) / 2 = k + 1 := by omega
    have h₃ : (k + k - 1 + 1) / 2 = k := by omega
    have h₄ : (k + k - 1) / 2 = k - 1 := by omega
    simp only [h₀, h₁, h₂, h₃, h₄] at hpos ⊢
    have hp := hpos.ne'
    apply (div_eq_div_iff hp (pow_ne_zero _ hp)).mpr
    ring
  | inr hodd =>
    obtain ⟨k, rfl⟩ := hodd
    rw [ite_eq_left (by exact ⟨k, rfl⟩)]
    simp only [← Complex.ofReal_ratCast, Complex.ofReal_inj]
    push_cast
    have h₀ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h₁ : (2 * k + 1) / 2 = k := by omega
    have h₂ : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    have h₃ : (2 * k) / 2 = k := by omega
    simp only [Nat.add_sub_cancel, h₀, h₁, h₂, h₃] at hpos ⊢
    have hp := hpos.ne'
    apply (div_eq_div_iff hp (pow_ne_zero _ hp)).mpr
    ring

/-! ### The divided-difference approximants -/

/-- Integrability of a complex polynomial against the Binet density. -/
private theorem integrable_binetDensity_mul_eval_complex (p : ℂ[X]) :
    Integrable (fun t : ℝ => (binetDensity t : ℂ) * p.eval (t : ℂ)) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine integrable_finsetSum _ (fun j _ => ?_)
  exact ((integrable_binetDensity_mul_pow j).ofReal.const_mul (p.coeff j)).congr
    (Eventually.of_forall fun t => by
      change p.coeff j * ((binetDensity t * t ^ j : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      ring)

/-- Complexification of the real Binet orthogonal polynomial. -/
private def binetPolynomialComplex (n : ℕ) : ℂ[X] :=
  (binetPolynomial n).map (algebraMap ℝ ℂ)

/-- The polynomial of degree zero is one. -/
private theorem binetPolynomialComplex_zero : binetPolynomialComplex 0 = 1 := by
  simp [binetPolynomialComplex, binetPolynomial, polynomial_zero]

/-- The polynomial of degree one is the variable. -/
private theorem binetPolynomialComplex_one : binetPolynomialComplex 1 = X := by
  simp [binetPolynomialComplex, binetPolynomial, polynomial_one]

/-- Three-term recurrence of the complexified orthogonal polynomials. -/
private theorem binetPolynomialComplex_succ_succ (n : ℕ) :
    binetPolynomialComplex (n + 2) = X * binetPolynomialComplex (n + 1) -
      C (binetCoefficient (n + 1) : ℂ) * binetPolynomialComplex n := by
  unfold binetPolynomialComplex
  unfold binetPolynomial
  rw [polynomial_succ_succ]
  simp [binetCoefficient, binetPolynomial]

/-- The complexified polynomial has degree equal to its index. -/
private theorem binetPolynomialComplex_natDegree (n : ℕ) :
    (binetPolynomialComplex n).natDegree = n := by
  rw [binetPolynomialComplex, natDegree_map_eq_of_injective Complex.ofReal_injective]
  exact natDegree_eq_of_degree_eq_some (degree_polynomial binetFunctional n)

/-- Positive-degree Binet polynomials integrate to zero. -/
private theorem integral_binetDensity_mul_eval_binetPolynomialComplex_succ (n : ℕ) :
    ∫ t : ℝ, (binetDensity t : ℂ) * (binetPolynomialComplex (n + 1)).eval (t : ℂ) = 0 := by
  have h := apply_polynomial_mul_monomial_eq_zero binetFunctional binetFunctional_comp_neg_X
    binetFunctional_sq_pos (n + 1) 0 (by omega)
  simp only [pow_zero, mul_one] at h
  simp only [binetPolynomialComplex, ← Complex.coe_algebraMap, eval_map_apply]
  change (∫ t : ℝ, (binetDensity t : ℂ) * (((binetPolynomial (n + 1)).eval t : ℝ) : ℂ)) = 0
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  exact_mod_cast h

/-- Polynomial divided difference at the complex point z. -/
private def binetDividedDifference (z : ℂ) (n : ℕ) : ℂ[X] :=
  binetPolynomialComplex n /ₘ (X - C z)

/-- Clear the linear denominator in the divided difference. -/
private theorem mul_eval_binetDividedDifference (z t : ℂ) (n : ℕ) :
    (z - t) * (binetDividedDifference z n).eval (t : ℂ) =
      (binetPolynomialComplex n).eval z - (binetPolynomialComplex n).eval (t : ℂ) := by
  have h := congrArg (Polynomial.eval t) ((binetPolynomialComplex n).modByMonic_add_div (X - C z))
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X] at h
  change (binetPolynomialComplex n).eval z + (t - z) * (binetDividedDifference z n).eval t =
    (binetPolynomialComplex n).eval (t : ℂ) at h
  linear_combination -h

/-- The divided difference of the constant polynomial vanishes. -/
private theorem binetDividedDifference_zero (z : ℂ) : binetDividedDifference z 0 = 0 := by
  unfold binetDividedDifference
  rw [binetPolynomialComplex_zero]
  apply (divByMonic_eq_zero_iff (monic_X_sub_C z)).mpr
  simp

/-- The divided difference of the linear polynomial is one. -/
private theorem binetDividedDifference_one (z : ℂ) : binetDividedDifference z 1 = 1 := by
  unfold binetDividedDifference
  rw [binetPolynomialComplex_one]
  refine (div_modByMonic_unique _ (C z) (monic_X_sub_C z) ⟨?_, ?_⟩).1
  · ring
  · exact degree_C_le.trans_lt (by simp)

/-- Degree bound for the polynomial divided difference. -/
private theorem binetDividedDifference_natDegree (z : ℂ) (n : ℕ) :
    (binetDividedDifference z n).natDegree = n - 1 := by
  rw [binetDividedDifference, natDegree_divByMonic _ (monic_X_sub_C _),
    binetPolynomialComplex_natDegree, natDegree_X_sub_C]

/-- Numerator obtained by integrating the divided difference against the Binet density. -/
private def binetNumerator (z : ℂ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (binetDensity t : ℂ) * (binetDividedDifference z n).eval (t : ℂ)

/-- The initial numerator vanishes. -/
private theorem binetNumerator_zero (z : ℂ) : binetNumerator z 0 = 0 := by
  simp [binetNumerator, binetDividedDifference_zero]

/-- Value of the first numerator from the total Binet mass. -/
private theorem binetNumerator_one (z : ℂ) : binetNumerator z 1 = (binetCoefficient 0 : ℂ) := by
  simp only [binetNumerator, binetDividedDifference_one, eval_one, mul_one, integral_complex_ofReal,
    binetCoefficient]
  simp [binetFunctional]

/-- Three-term recurrence for the numerator off the real axis. -/
private theorem binetNumerator_succ_succ {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    binetNumerator z (n + 2) = z * binetNumerator z (n + 1) -
      (binetCoefficient (n + 1) : ℂ) * binetNumerator z n := by
  have he (t : ℝ) : (binetDividedDifference z (n + 2)).eval (t : ℂ) =
      z * (binetDividedDifference z (n + 1)).eval (t : ℂ) -
        (binetCoefficient (n + 1) : ℂ) * (binetDividedDifference z n).eval (t : ℂ) +
          (binetPolynomialComplex (n + 1)).eval (t : ℂ) := by
    have hne : z - (t : ℂ) ≠ 0 := fun h =>
      hz (by simpa using congrArg Complex.im (sub_eq_zero.mp h))
    have h0 := mul_eval_binetDividedDifference z t n
    have h1 := mul_eval_binetDividedDifference z t (n + 1)
    have h2 := mul_eval_binetDividedDifference z t (n + 2)
    simp only [binetPolynomialComplex_succ_succ n, eval_sub, eval_mul, eval_C, eval_X] at h2
    apply (mul_left_injective₀ hne)
    linear_combination h2 - z * h1 + (binetCoefficient (n + 1) : ℂ) * h0
  unfold binetNumerator
  rw [integral_congr_ae (Eventually.of_forall fun t : ℝ => congrArg (fun c : ℂ =>
    (binetDensity t : ℂ) * c) (he t))]
  let U (k : ℕ) (t : ℝ) := (binetDensity t : ℂ) * (binetDividedDifference z k).eval (t : ℂ)
  let V (t : ℝ) := (binetDensity t : ℂ) * (binetPolynomialComplex (n + 1)).eval (t : ℂ)
  have hU (k : ℕ) : Integrable (U k) := integrable_binetDensity_mul_eval_complex _
  have hV : Integrable V := integrable_binetDensity_mul_eval_complex _
  have hnorm : (fun t : ℝ => (binetDensity t : ℂ) *
      (z * (binetDividedDifference z (n + 1)).eval (t : ℂ) -
        (binetCoefficient (n + 1) : ℂ) * (binetDividedDifference z n).eval (t : ℂ) +
          (binetPolynomialComplex (n + 1)).eval (t : ℂ))) =
      fun t => z * U (n + 1) t - (binetCoefficient (n + 1) : ℂ) * U n t + V t := by
    funext t
    dsimp [U, V]
    ring
  have h1 := (hU (n + 1)).const_mul z
  have h0 := (hU n).const_mul (binetCoefficient (n + 1) : ℂ)
  have hadd := integral_add (h1.sub h0) hV
  have hsub := integral_sub h1 h0
  simp only [Pi.sub_apply] at hadd hsub
  rw [hnorm, hadd, hsub, integral_const_mul, integral_const_mul,
    show ∫ t, V t = 0 from integral_binetDensity_mul_eval_binetPolynomialComplex_succ n, add_zero]

/-- Continued fraction denominators are positive real at positive arguments. -/
private theorem binetContinuedFraction_dens_pos_real {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < ((logGammaContinuedFraction x).dens n).re ∧
      ((logGammaContinuedFraction x).dens n).im = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [GenContFract.zeroth_den_eq_one]
  | one =>
    rw [GenContFract.first_den_eq (gp := ⟨logGammaContFractCoeff 0, (x : ℂ)⟩) rfl]
    simpa only [ofReal_re, ofReal_im, and_true] using hx
  | more n h0 h1 =>
    rw [GenContFract.dens_recurrence (gp := ⟨logGammaContFractCoeff (n + 1), (x : ℂ)⟩) rfl rfl rfl,
      logGammaContFractCoeff_eq_ofReal_binetCoefficient]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
      h0.2, h1.2, mul_zero, and_true]
    exact add_pos (mul_pos hx h1.1) (mul_pos (binetCoefficient_pos (n + 1)) h0.1)

/-- Identify the continuants via Binet polynomials and their integrated differences. -/
private theorem binetContinuedFraction_continuants {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (binetPolynomialComplex n).eval (I * x) = I ^ n * (logGammaContinuedFraction x).dens n ∧
      I * binetNumerator (I * x) n = I ^ n * (logGammaContinuedFraction x).nums n := by
  have hx' : (I * (x : ℂ)).im ≠ 0 := by simpa [mul_im] using hx.ne'
  let F := logGammaContinuedFraction x
  change (binetPolynomialComplex n).eval (I * x) = I ^ n * F.dens n ∧
    I * binetNumerator (I * x) n = I ^ n * F.nums n
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [F, binetPolynomialComplex_zero, binetNumerator_zero, GenContFract.zeroth_den_eq_one,
      GenContFract.zeroth_num_eq_h, logGammaContinuedFraction]
  | one =>
    rw [GenContFract.first_den_eq (gp := ⟨logGammaContFractCoeff 0, (x : ℂ)⟩) rfl,
      GenContFract.first_num_eq (gp := ⟨logGammaContFractCoeff 0, (x : ℂ)⟩) rfl,
      binetPolynomialComplex_one, binetNumerator_one,
      logGammaContFractCoeff_eq_ofReal_binetCoefficient]
    simp [F, logGammaContinuedFraction]
  | more n h0 h1 =>
    have hs : F.s.get? (n + 1) = some ⟨logGammaContFractCoeff (n + 1), (x : ℂ)⟩ := rfl
    constructor
    · rw [binetPolynomialComplex_succ_succ, eval_sub, eval_mul, eval_mul, eval_X, eval_C,
        GenContFract.dens_recurrence hs rfl rfl, logGammaContFractCoeff_eq_ofReal_binetCoefficient,
        h1.1, h0.1, pow_succ I (n + 1), pow_succ I n]
      linear_combination -(I ^ n * (binetCoefficient (n + 1) : ℂ) * F.dens n) * Complex.I_sq
    · rw [binetNumerator_succ_succ hx', GenContFract.nums_recurrence hs rfl rfl,
        logGammaContFractCoeff_eq_ofReal_binetCoefficient, mul_sub,
        show I * (I * (x : ℂ) * binetNumerator (I * x) (n + 1)) =
          I * x * (I * binetNumerator (I * x) (n + 1)) by ring,
        show I * ((binetCoefficient (n + 1) : ℂ) * binetNumerator (I * x) n) =
          (binetCoefficient (n + 1) : ℂ) * (I * binetNumerator (I * x) n) by ring,
        h1.2, h0.2, pow_succ I (n + 1), pow_succ I n]
      linear_combination -(I ^ n * (binetCoefficient (n + 1) : ℂ) * F.nums n) * Complex.I_sq

/-- Formula for the convergents as quotients of polynomial expressions. -/
private theorem binetContinuedFraction_convs_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (logGammaContinuedFraction x).convs n =
      I * (binetNumerator (I * x) n / (binetPolynomialComplex n).eval (I * x)) := by
  rw [← mul_div_assoc, (binetContinuedFraction_continuants hx n).1,
    (binetContinuedFraction_continuants hx n).2, mul_div_mul_left _ _ (pow_ne_zero _ I_ne_zero),
    GenContFract.conv_eq_num_div_den]

/-- Binet polynomials do not vanish on the positive imaginary axis. -/
private theorem binetPolynomialComplex_eval_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (binetPolynomialComplex n).eval (I * x) ≠ 0 := by
  rw [(binetContinuedFraction_continuants hx n).1]
  exact mul_ne_zero (pow_ne_zero _ I_ne_zero) fun h =>
    (binetContinuedFraction_dens_pos_real hx n).1.ne' (by simpa using congrArg Complex.re h)

/-! ### Convergence of the approximants -/

open scoped InnerProductSpace ENNReal Topology ComplexConjugate

/-- Nonnegative square root of the Binet density viewed as complex. -/
private def binetSquareRootDensity (t : ℝ) : ℂ := (Real.sqrt (binetDensity t) : ℝ)

/-- Squaring the weight recovers the Binet density. -/
private theorem binetSquareRootDensity_mul_self (t : ℝ) :
    binetSquareRootDensity t * binetSquareRootDensity t = (binetDensity t : ℂ) := by
  unfold binetSquareRootDensity
  rw [← ofReal_mul, Real.mul_self_sqrt (binetDensity_nonneg t)]

/-- Complex conjugation fixes the square-root weight. -/
private theorem conj_binetSquareRootDensity (t : ℝ) :
    conj (binetSquareRootDensity t) = binetSquareRootDensity t := by simp [binetSquareRootDensity]

/-- Measurability of the square-root weight. -/
private theorem measurable_binetSquareRootDensity : Measurable binetSquareRootDensity :=
  Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp measurable_binetDensity)

/-- Each monomial times the square-root weight belongs to L². -/
private theorem memLp_binetSquareRootDensity_mul_pow (j : ℕ) :
    MemLp (fun t : ℝ => binetSquareRootDensity t * (t : ℂ) ^ j) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_binetSquareRootDensity.mul
      (Complex.continuous_ofReal.pow j).measurable).aestronglyMeasurable).mpr
  refine (integrable_binetDensity_mul_pow (2 * j)).congr (Eventually.of_forall fun t => ?_)
  change binetDensity t * t ^ (2 * j) = ‖binetSquareRootDensity t * (t : ℂ) ^ j‖ ^ 2
  simp only [binetSquareRootDensity, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (binetDensity_nonneg t)]
  rw [pow_right_comm |t| j 2, sq_abs, pow_mul t 2 j]

/-- Square-root weight multiplied by the linear factor z minus the real variable. -/
private def binetGraphDensity (z : ℂ) (t : ℝ) : ℂ := (z - (t : ℂ)) * binetSquareRootDensity t

/-- Each monomial times the modified weight belongs to L². -/
private theorem memLp_binetGraphDensity_mul_pow (z : ℂ) (j : ℕ) :
    MemLp (fun t : ℝ => binetGraphDensity z t * (t : ℂ) ^ j) 2 volume := by
  refine (memLp_congr_ae (Eventually.of_forall fun t => ?_)).mp
    (((memLp_binetSquareRootDensity_mul_pow j).const_mul z).sub
      (memLp_binetSquareRootDensity_mul_pow (j + 1)))
  simp only [binetGraphDensity, Pi.sub_apply, pow_succ]
  ring

/-- Exponential tail estimate for the Binet density. -/
private theorem binetDensity_le_exp {t : ℝ} (ht : 1 ≤ |t|) :
    binetDensity t ≤ ((2 * π * (1 - Real.exp (-2 * π)))⁻¹) * Real.exp (-2 * π * |t|) := by
  let q := Real.exp (-2 * π * |t|)
  have hq : q ≤ Real.exp (-2 * π) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)])
  have hE : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h1 : 0 < 1 - q := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hfrac : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp; ring
  rw [hfrac] at hlog
  have hden : 0 < 2 * π := by positivity
  calc
    binetDensity t = -Real.log (1 - q) / (2 * π) := by
      dsimp only [binetDensity, binetHalfLineDensity, q]
      ring
    _ ≤ (q / (1 - q)) / (2 * π) := div_le_div_of_nonneg_right hlog hden.le
    _ ≤ (q / (1 - Real.exp (-2 * π))) / (2 * π) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (sub_pos.mpr hE) (by linarith)) hden.le
    _ = _ := by rw [div_div, mul_comm (1 - Real.exp (-2 * π)), div_eq_inv_mul]

/-- Density of polynomials multiplied by the modified weight. -/
private theorem denseRange_binetGraphEval {z : ℂ} (hz : z.im ≠ 0) :
    DenseRange (Lp.weightedEval (memLp_binetGraphDensity_mul_pow z)) := by
  let B : ℝ := (2 * π * (1 - Real.exp (-2 * π)))⁻¹
  have hB : 0 < B := by
    have h : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    dsimp only [B]
    positivity
  have hpos : 0 < π - 1 := by linarith [Real.pi_gt_three]
  refine Lp.denseRange_weightedEval (memLp_binetGraphDensity_mul_pow z)
    (c := π - 1) (C := (‖z‖ + 1) * Real.sqrt B) (R := 1) ?_ hpos (by positivity) zero_le_one ?_
  · filter_upwards [binetDensity_pos_ae] with t ht
    have ht' : z - (t : ℂ) ≠ 0 := fun h =>
      hz (by simpa using congrArg Complex.im (sub_eq_zero.mp h))
    exact mul_ne_zero ht' (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
  · intro t ht
    have hs : Real.sqrt (binetDensity t) ≤ Real.sqrt B * Real.exp (-π * |t|) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt hB.le, ← Real.exp_nat_mul]
      convert binetDensity_le_exp ht using 2
      norm_num
      ring
    have he : ‖z‖ + |t| ≤ (‖z‖ + 1) * Real.exp |t| := by
      have h := Real.add_one_le_exp |t|
      calc _ ≤ (‖z‖ + 1) * (|t| + 1) := by nlinarith [norm_nonneg z, abs_nonneg t]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    calc
      ‖binetGraphDensity z t‖ = ‖z - (t : ℂ)‖ * Real.sqrt (binetDensity t) := by
        simp [binetGraphDensity, binetSquareRootDensity, Real.sqrt_nonneg]
      _ ≤ (‖z‖ + |t|) * (Real.sqrt B * Real.exp (-π * |t|)) :=
        mul_le_mul (by simpa [Real.norm_eq_abs] using norm_sub_le z (t : ℂ)) hs
          (Real.sqrt_nonneg _) (by positivity)
      _ ≤ ((‖z‖ + 1) * Real.exp |t|) * (Real.sqrt B * Real.exp (-π * |t|)) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by
        rw [show -(π - 1) * |t| = |t| + -π * |t| by ring]
        rw [Real.exp_add]
        ring

/-- Polynomial evaluation in L² weighted by the square root of the Binet density. -/
private def binetBaseEval : ℂ[X] →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.weightedEval memLp_binetSquareRootDensity_mul_pow

/-- Weighted polynomial evaluation including the linear factor z minus the argument. -/
private def binetGraphEval (z : ℂ) : ℂ[X] →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.weightedEval (memLp_binetGraphDensity_mul_pow z)

/-- Almost everywhere formula for the base weighted evaluation. -/
private theorem coeFn_binetBaseEval (p : ℂ[X]) :
    (binetBaseEval p : ℝ → ℂ) =ᵐ[volume] fun t => binetSquareRootDensity t * p.eval (t : ℂ) :=
  Lp.coeFn_weightedEval memLp_binetSquareRootDensity_mul_pow p

/-- Almost everywhere formula for evaluation with the extra linear factor. -/
private theorem coeFn_binetGraphEval (z : ℂ) (p : ℂ[X]) :
    (binetGraphEval z p : ℝ → ℂ) =ᵐ[volume] fun t => (z - (t : ℂ)) *
      (binetSquareRootDensity t * p.eval (t : ℂ)) := by
  refine (Lp.coeFn_weightedEval (memLp_binetGraphDensity_mul_pow z) p).trans
    (Eventually.of_forall fun t => ?_)
  simp only [binetGraphDensity, mul_assoc]

/-- Norm estimate for the imaginary-axis Cauchy denominator. -/
private theorem binetCauchy_den_norm_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x ≤ ‖I * (x : ℂ) - (t : ℂ)‖ := by
  simpa [Complex.mul_im, abs_of_pos hx] using Complex.abs_im_le_norm (I * (x : ℂ) - (t : ℂ))

/-- The Cauchy denominator is nonzero for positive imaginary argument. -/
private theorem binetCauchy_den_ne {x : ℝ} (hx : 0 < x) (t : ℝ) :
    I * (x : ℂ) - (t : ℂ) ≠ 0 := norm_pos_iff.mp (hx.trans_le (binetCauchy_den_norm_le hx t))

/-- The weighted Cauchy kernel is square integrable. -/
private theorem memLp_binetCauchy {x : ℝ} (hx : 0 < x) :
    MemLp (fun t : ℝ => binetSquareRootDensity t / (I * (x : ℂ) - (t : ℂ))) 2 volume := by
  have hi := (memLp_binetSquareRootDensity_mul_pow 0).const_mul ((x⁻¹ : ℝ) : ℂ)
  refine hi.mono
    (measurable_binetSquareRootDensity.div
      (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [norm_div, pow_zero, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx)]
  rw [mul_comm (x⁻¹), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx (binetCauchy_den_norm_le hx t)

/-- Weighted Cauchy kernel as an element of L². -/
private def binetCauchyLp {x : ℝ} (hx : 0 < x) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_binetCauchy hx).toLp _

/-- Bound the error in the weighted Cauchy approximation. -/
private theorem binetCauchy_norm_sub_le {x : ℝ} (hx : 0 < x) (p : ℂ[X]) :
    ‖binetBaseEval p - binetCauchyLp hx‖ ≤ x⁻¹ * ‖binetGraphEval (I * x) p - binetBaseEval 1‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (binetBaseEval p) (binetCauchyLp hx),
    Lp.coeFn_sub (binetGraphEval (I * x) p) (binetBaseEval 1), coeFn_binetBaseEval p,
    coeFn_binetBaseEval 1, (memLp_binetCauchy hx).coeFn_toLp, coeFn_binetGraphEval (I * x) p]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  change (binetCauchyLp hx) t = _ at h₅
  simp only [Pi.sub_apply] at h₁ h₂
  let a := binetSquareRootDensity t * p.eval (t : ℂ)
  let b := binetSquareRootDensity t
  let d : ℂ := I * x - (t : ℂ)
  have he : a - b / d = (d * a - b) / d := by
    have hd : d ≠ 0 := binetCauchy_den_ne hx t
    field_simp
  rw [h₁, h₂, h₃, h₄, h₅, h₆, eval_one, mul_one]
  change ‖a - b / d‖ ≤ x⁻¹ * ‖d * a - b‖
  rw [he, norm_div, mul_comm (x⁻¹), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx (binetCauchy_den_norm_le hx t)

/-! ### Orthogonality estimate and identification of the limit -/

/-- Orthogonality of Binet polynomials to lower-degree weighted monomials. -/
private theorem inner_binetBaseEval_monomial_binetPolynomialComplex {n j : ℕ} (hj : j < n) :
    ⟪binetBaseEval (X ^ j), binetBaseEval (binetPolynomialComplex n)⟫_ℂ = 0 := by
  have hz := apply_polynomial_mul_monomial_eq_zero binetFunctional binetFunctional_comp_neg_X
    binetFunctional_sq_pos n j hj
  rw [L2.inner_def]
  calc ∫ t : ℝ, inner ℂ ((binetBaseEval (X ^ j)) t) ((binetBaseEval (binetPolynomialComplex n)) t) =
      ∫ t : ℝ, (((binetDensity t * (binetPolynomial n * X ^ j).eval t) : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_binetBaseEval (X ^ j), coeFn_binetBaseEval (binetPolynomialComplex n)]
          with t h₁ h₂
        rw [h₁, h₂, RCLike.inner_apply, eval_pow, eval_X, map_mul, map_pow, conj_ofReal,
          conj_binetSquareRootDensity, show binetSquareRootDensity t *
            (binetPolynomialComplex n).eval (t : ℂ) * (binetSquareRootDensity t * (t : ℂ) ^ j) =
            (binetSquareRootDensity t * binetSquareRootDensity t) * (t : ℂ) ^ j *
              (binetPolynomialComplex n).eval (t : ℂ) by ring,
          binetSquareRootDensity_mul_self]
        simp only [binetPolynomialComplex, ← Complex.coe_algebraMap, eval_map_apply, eval_mul,
          eval_pow, eval_X, map_mul, map_pow]
        ring
    _ = 0 := by
      rw [integral_complex_ofReal]
      change (binetFunctional (binetPolynomial n * X ^ j) : ℂ) = 0
      exact_mod_cast hz

/-- Orthogonality to weighted polynomials of lower degree. -/
private theorem inner_binetBaseEval_binetPolynomialComplex {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree < n) :
    ⟪binetBaseEval p, binetBaseEval (binetPolynomialComplex n)⟫_ℂ = 0 := by
  rw [p.as_sum_range_C_mul_X_pow' hp, map_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  rw [C_mul', map_smul, inner_smul_left,
    inner_binetBaseEval_monomial_binetPolynomialComplex (Finset.mem_range.mp hj), mul_zero]

/-- Divided difference normalized by the value of the orthogonal polynomial at z. -/
private def binetApproximant (z : ℂ) (n : ℕ) : ℂ[X] :=
  ((binetPolynomialComplex n).eval z)⁻¹ • binetDividedDifference z n

/-- The approximating polynomial has degree below the truncation index. -/
private theorem binetApproximant_natDegree_lt (z : ℂ) {n : ℕ} (hn : 0 < n) :
    (binetApproximant z n).natDegree < n := by
  unfold binetApproximant
  rw [smul_eq_C_mul]
  exact (natDegree_C_mul_le _ _).trans_lt (by rw [binetDividedDifference_natDegree]; omega)

/-- Weighted residual identity for the normalized divided difference. -/
private theorem binetGraphEval_approximant {x : ℝ} (hx : 0 < x) (n : ℕ) :
    binetGraphEval (I * x) (binetApproximant (I * x) n) = binetBaseEval 1 -
      ((binetPolynomialComplex n).eval (I * x))⁻¹ • binetBaseEval (binetPolynomialComplex n) := by
  apply Lp.ext
  let z : ℂ := I * x
  let c : ℂ := ((binetPolynomialComplex n).eval z)⁻¹
  filter_upwards [coeFn_binetGraphEval z (binetApproximant z n), coeFn_binetBaseEval (1 : ℂ[X]),
    coeFn_binetBaseEval (binetPolynomialComplex n),
    Lp.coeFn_smul c (binetBaseEval (binetPolynomialComplex n)),
    Lp.coeFn_sub (binetBaseEval 1) (c • binetBaseEval (binetPolynomialComplex n))]
    with t ht0 ht1 ht2 ht3 ht4
  change (binetGraphEval z (binetApproximant z n)) t = (binetBaseEval 1 -
    c • binetBaseEval (binetPolynomialComplex n)) t
  rw [ht0, ht4, Pi.sub_apply, ht1, eval_one, mul_one, ht3, Pi.smul_apply, ht2, smul_eq_mul]
  change (z - (t : ℂ)) *
    (binetSquareRootDensity t * (c • binetDividedDifference z n).eval (t : ℂ)) = _
  rw [eval_smul, smul_eq_mul, show (z - (t : ℂ)) * (binetSquareRootDensity t *
      (c * (binetDividedDifference z n).eval (t : ℂ))) =
      c * binetSquareRootDensity t * ((z - (t : ℂ)) * (binetDividedDifference z n).eval (t : ℂ)) by
        ring,
    mul_eval_binetDividedDifference, mul_sub,
    show c * binetSquareRootDensity t * (binetPolynomialComplex n).eval z =
        binetSquareRootDensity t by
      rw [mul_right_comm, show c * (binetPolynomialComplex n).eval z = 1 from
        inv_mul_cancel₀ (binetPolynomialComplex_eval_ne_zero hx n), one_mul]]
  ring

/-- Imaginary part of the inner product of the two weighted evaluations. -/
private theorem im_inner_binetBaseEval_graphEval (x : ℝ) (p : ℂ[X]) :
    (⟪binetBaseEval p, binetGraphEval (I * x) p⟫_ℂ).im = x * ‖binetBaseEval p‖ ^ 2 := by
  let f := binetBaseEval p
  let g := binetGraphEval (I * x) p
  calc
    (⟪f, g⟫_ℂ).im = (∫ t : ℝ, (inner ℂ (f t) (g t)).im) := by
      rw [L2.inner_def]
      exact (Complex.imCLM.integral_comp_comm (L2.integrable_inner f g)).symm
    _ = (∫ t : ℝ, x * (inner ℂ (f t) (f t)).re) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_binetBaseEval p, coeFn_binetGraphEval (I * x) p] with t hf hg
      change f t = _ at hf
      change g t = _ at hg
      rw [← hf] at hg
      have he : inner ℂ (f t) (f t) = (((inner ℂ (f t) (f t)).re : ℝ) : ℂ) :=
        (inner_self_ofReal_re (𝕜 := ℂ) (f t)).symm
      nth_rw 1 [hg, ← smul_eq_mul, inner_smul_right, he]
      simp [Complex.mul_im]
    _ = _ := by
      rw [integral_const_mul]
      have hr := Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)
      change (∫ t : ℝ, (inner ℂ (f t) (f t)).re) = (∫ t : ℝ, inner ℂ (f t) (f t)).re at hr
      rw [hr, ← L2.inner_def]
      exact congrArg (x * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) f)

/-- L² error estimate for the polynomial approximation to the Cauchy kernel. -/
private theorem norm_binetBaseEval_approximant_sub_le {x : ℝ} (hx : 0 < x) {n : ℕ}
    {q : ℂ[X]} (hq : q.natDegree < n) :
    ‖binetBaseEval (binetApproximant (I * x) n) - binetBaseEval q‖ ≤
      x⁻¹ * ‖binetBaseEval 1 - binetGraphEval (I * x) q‖ := by
  let z : ℂ := I * x
  let p := binetApproximant z n - q
  have hp : p.natDegree < n := (natDegree_sub_le _ _).trans_lt
    (max_lt (binetApproximant_natDegree_lt _ (Nat.zero_lt_of_lt hq)) hq)
  have he : ⟪binetBaseEval p, binetGraphEval z p⟫_ℂ =
      ⟪binetBaseEval p, binetBaseEval 1 - binetGraphEval z q⟫_ℂ := by
    rw [show binetGraphEval z p = binetGraphEval z (binetApproximant z n) - binetGraphEval z q from
        map_sub (binetGraphEval z) _ _,
      show binetGraphEval z (binetApproximant z n) = binetBaseEval 1 -
          ((binetPolynomialComplex n).eval z)⁻¹ • binetBaseEval (binetPolynomialComplex n) from
        binetGraphEval_approximant hx n]
    simp only [inner_sub_right, inner_smul_right, inner_binetBaseEval_binetPolynomialComplex hp,
      mul_zero, sub_zero]
  have hnorm := norm_inner_le_norm (𝕜 := ℂ) (binetBaseEval p)
    (binetBaseEval 1 - binetGraphEval z q)
  rw [← he] at hnorm
  have hi := le_trans (le_abs_self (⟪binetBaseEval p, binetGraphEval z p⟫_ℂ).im)
    ((Complex.abs_im_le_norm _).trans hnorm)
  rw [show z = I * (x : ℂ) from rfl, im_inner_binetBaseEval_graphEval] at hi
  rw [← map_sub]
  change ‖binetBaseEval p‖ ≤ _
  by_cases h0 : binetBaseEval p = 0
  · rw [h0, norm_zero]
    positivity
  · have hh : ‖binetBaseEval p‖ * (x * ‖binetBaseEval p‖) ≤
        ‖binetBaseEval p‖ * ‖binetBaseEval 1 - binetGraphEval z q‖ := by nlinarith only [hi]
    have hb := (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp hh
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hx).mpr (by simpa [mul_comm] using hb)

/-- The weighted polynomial approximants converge to the weighted Cauchy kernel. -/
private theorem tendsto_binetBaseEval_approximant {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => binetBaseEval (binetApproximant (I * x) n)) atTop (𝓝 (binetCauchyLp hx)) := by
  let z : ℂ := I * x
  have hz : z.im ≠ 0 := by simpa [z, Complex.mul_im] using hx.ne'
  have hd : DenseRange (binetGraphEval z) := denseRange_binetGraphEval hz
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  obtain ⟨q, hq⟩ := hd.exists_dist_lt (binetBaseEval 1) (show 0 < ε * x / 2 by positivity)
  refine ⟨q.natDegree + 1, fun n hn => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  calc
    ‖binetBaseEval (binetApproximant z n) - binetCauchyLp hx‖ ≤
      ‖binetBaseEval (binetApproximant z n) - binetBaseEval q‖ +
        ‖binetBaseEval q - binetCauchyLp hx‖ := by
      rw [← sub_add_sub_cancel _ (binetBaseEval q) (binetCauchyLp hx)]
      exact norm_add_le _ _
    _ ≤ x⁻¹ * ‖binetBaseEval 1 - binetGraphEval z q‖ +
        x⁻¹ * ‖binetBaseEval 1 - binetGraphEval z q‖ := by
      refine add_le_add (norm_binetBaseEval_approximant_sub_le hx (by omega)) ?_
      rw [norm_sub_rev (binetBaseEval 1)]
      exact binetCauchy_norm_sub_le hx q
    _ < ε := by
      have hh := mul_lt_mul_of_pos_left hq (inv_pos.mpr hx)
      have heq : x⁻¹ * (ε * x / 2) = ε / 2 := by field_simp
      linarith

/-- Pairing with the weighted constant polynomial computes a Binet integral. -/
private theorem inner_binetBaseEval_one (p : ℂ[X]) :
    ⟪binetBaseEval 1, binetBaseEval p⟫_ℂ = ∫ t : ℝ, (binetDensity t : ℂ) * p.eval (t : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_binetBaseEval 1, coeFn_binetBaseEval p] with t h1 hp
  rw [h1, hp, eval_one, mul_one, RCLike.inner_apply, conj_binetSquareRootDensity, mul_right_comm,
    binetSquareRootDensity_mul_self]

/-- Pairing the weighted constant with the Cauchy kernel gives the Binet transform. -/
private theorem inner_binetBaseEval_one_binetCauchyLp {x : ℝ} (hx : 0 < x) :
    ⟪binetBaseEval 1, binetCauchyLp hx⟫_ℂ = ∫ t : ℝ, (binetDensity t : ℂ) / (I * x - (t : ℂ)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_binetBaseEval 1, (memLp_binetCauchy hx).coeFn_toLp] with t h1 hp
  change (binetCauchyLp hx) t = _ at hp
  rw [h1, hp, eval_one, mul_one, RCLike.inner_apply, conj_binetSquareRootDensity,
    div_mul_eq_mul_div, binetSquareRootDensity_mul_self]

/-- Convergence of the numerator divided by the orthogonal polynomial. -/
private theorem tendsto_binetNumerator_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => binetNumerator (I * x) n / (binetPolynomialComplex n).eval (I * x)) atTop
      (𝓝 (∫ t : ℝ, (binetDensity t : ℂ) / (I * x - (t : ℂ)))) := by
  have h := Filter.Tendsto.inner (𝕜 := ℂ) (f := fun _ : ℕ => binetBaseEval (1 : ℂ[X]))
    tendsto_const_nhds (tendsto_binetBaseEval_approximant hx)
  rw [inner_binetBaseEval_one_binetCauchyLp] at h
  refine h.congr (fun n => ?_)
  rw [inner_binetBaseEval_one, binetApproximant, binetNumerator, div_eq_inv_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t : ℝ => ?_)
  simp only [eval_smul, smul_eq_mul]
  ring

/-! ### Binet’s function as a Cauchy transform -/

/-- Identify the Binet correction with the Cauchy transform expression. -/
private theorem logGammaBinet_eq_cauchy {x : ℝ} (hx : 0 < x) :
    (logGammaBinet x : ℂ) = I * ∫ t : ℝ, (binetDensity t : ℂ) / (I * x - (t : ℂ)) := by
  let g (t : ℝ) : ℂ := (binetDensity t : ℂ) / (I * x - (t : ℂ))
  have he : (fun t : ℝ => inner ℂ ((binetBaseEval 1) t) ((binetCauchyLp hx) t)) =ᵐ[volume] g := by
    filter_upwards [coeFn_binetBaseEval 1, (memLp_binetCauchy hx).coeFn_toLp] with t h1 hp
    change (binetCauchyLp hx) t = _ at hp
    rw [h1, hp, eval_one, mul_one, RCLike.inner_apply, conj_binetSquareRootDensity,
      div_mul_eq_mul_div,      binetSquareRootDensity_mul_self]
  have hg : Integrable g := (L2.integrable_inner (binetBaseEval 1) (binetCauchyLp hx)).congr he
  have hn : MeasurableEmbedding fun t : ℝ => -t :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hgn : Integrable (fun t => g (-t)) := by
    have hg' := hg
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at hg'
    exact hg'.comp_measurable hn.measurable
  have hig : (∫ t, g (-t)) = ∫ t, g t := by
    have hi := hn.integral_map (μ := (volume : Measure ℝ)) g
    rw [Measure.map_neg_eq_self] at hi
    exact hi.symm
  have havg : I * (∫ t, g t) = ∫ t : ℝ, (I / 2) * (g t + g (-t)) := by
    rw [integral_const_mul, integral_add hg hgn, hig]
    ring
  have hval (t : ℝ) : (I / 2) * (g t + g (-t)) =
      ((binetDensity t * (x / (x ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
    dsimp only [g]
    rw [binetDensity_neg, ofReal_neg, sub_neg_eq_add, ofReal_mul, ofReal_div, ofReal_add,
      ofReal_pow, ofReal_pow]
    have hn1 := binetCauchy_den_ne hx t
    have hn2 : I * (x : ℂ) + (t : ℂ) ≠ 0 := by simpa using binetCauchy_den_ne hx (-t)
    have he : (I * (x : ℂ) - (t : ℂ)) * (I * (x : ℂ) + (t : ℂ)) =
        -((x : ℂ) ^ 2 + (t : ℂ) ^ 2) := by linear_combination (x : ℂ) ^ 2 * Complex.I_sq
    calc (I / 2) * ((binetDensity t : ℂ) / (I * x - (t : ℂ)) +
          (binetDensity t : ℂ) / (I * x + (t : ℂ))) =
        (I ^ 2 * (binetDensity t : ℂ) * x) / ((I * x - (t : ℂ)) * (I * x + (t : ℂ))) := by
          field_simp [hn1, hn2]
          ring
      _ = _ := by rw [he, Complex.I_sq, div_neg]; ring
  change (logGammaBinet x : ℂ) = I * ∫ t, g t
  rw [havg, integral_congr_ae (Eventually.of_forall hval), integral_complex_ofReal, ofReal_inj]
  rw [logGammaBinet_eq_integral_halfLineDensity hx]
  have he' (t : ℝ) : binetDensity t * (x / (x ^ 2 + t ^ 2)) =
      (binetHalfLineDensity |t| * (x / (x ^ 2 + |t| ^ 2))) / 2 := by
    rw [binetDensity, sq_abs]
    ring
  simp_rw [he']
  rw [integral_div, integral_comp_abs (f := fun t =>
    binetHalfLineDensity t * (x / (x ^ 2 + t ^ 2)))]
  ring

/-- Stieltjes's continued fraction DLMF 5.10.1 on the positive real axis: for `x > 0` the
convergents of `a₀/(x + a₁/(x + ⋯))` tend to Binet's function `logGammaBinet x`. Weaker than
DLMF, which states the expansion for complex `z` with `Re z > 0`. -/
@[dlmf 5.10.E1 "weaker than DLMF: real x > 0 only"]
theorem tendsto_convs_logGammaContinuedFraction {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (logGammaContinuedFraction x).convs n) atTop
      (𝓝 (logGammaBinet x : ℂ)) := by
  rw [logGammaBinet_eq_cauchy hx]
  exact ((tendsto_binetNumerator_div hx).const_mul I).congr (fun n =>
    (binetContinuedFraction_convs_eq hx n).symm)

end DLMF.Gamma
