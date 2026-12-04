/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.BarnesContours
public import DLMF.Hypergeometric.Basic.Pochhammer

import DLMF.Gamma.RecipGammaDeriv
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterContinuity
import DLMF.Hypergeometric.LogConnectionsRecipGamma
import DLMF.Hypergeometric.PrincipalConnections
import DLMF.Hypergeometric.Saalschutz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.MetricSpace.Algebra
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Left Barnes residues and logarithmic coalescence

Olver, *Asymptotics and Special Functions*, Chapter 8, §6,
pp. 299–302. The residue series converges outside the
unit circle. At integral upper differences the two families must be combined
before a parameter limit; differentiating the cleared expression generates logs.

## Main results

* `leftResidueCoefficient_def`: The defining explicit left-pole coefficient
* `circleIntegral_barnesIntegrand_left`: A sufficiently small positively oriented circle isolates
  the normalized Barnes left residue, including possible zeros of reciprocal Gamma
* `hasSum_leftResidueCoefficient`: Closing the Barnes contour to the left gives both full convergent
  residue families
* `tendstoLocallyUniformlyOn_sum_leftResidueCoefficient`: Both left-pole series converge normally on
  compact subsets of their exterior principal-cut domain
* `connectionNumerator_def`: The explicit sine-cleared numerator
* `regularizedGaussHypergeometric_eq_connectionNumerator_deriv`
-/

public noncomputable section
open Complex Filter
open scoped Topology ENNReal
namespace DLMF.Hypergeometric.GaussBarnes

/-- The normalized coefficient from the pole s=-a-j. Olver, Chapter 8,
§6, pp. 299–302. The other family interchanges a and b. -/
@[expose]
def leftResidueCoefficient (a b c z : ℂ) (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * Gamma (b - a - j) * pochhammer a j * (-z) ^ (-a - j) /
    (j.factorial * Gamma (c - a - j) * Gamma b)

/-- The defining explicit left-pole coefficient. -/
theorem leftResidueCoefficient_def (a b c z : ℂ) (j : ℕ) :
    leftResidueCoefficient a b c z j =
      (-1 : ℂ) ^ j * Gamma (b - a - j) * pochhammer a j * (-z) ^ (-a - j) /
        (j.factorial * Gamma (c - a - j) * Gamma b) := rfl

/-- The factor left after removing the simple Gamma pole from a left Barnes integrand. -/
private theorem exists_left_gamma_regular_factor (a : ℂ) (j : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-a - j) ∧ G (-a - j) = (-1 : ℂ) ^ j / j.factorial ∧
      ∀ s ≠ -a - j, Gamma (a + s) = (s - (-a - j))⁻¹ * G s := by
  let p : ℂ := -a - j
  let g (s : ℂ) := (Gamma (a + s))⁻¹
  let G (s : ℂ) := (dslope g p s)⁻¹
  have hp : a + p = -(j : ℂ) := by dsimp only [p]; ring
  have hg0 : g p = 0 := by
    simp only [g, hp, (Gamma_eq_zero_iff _).2 ⟨j, rfl⟩, inv_zero]
  have hg' : HasDerivAt g ((-1 : ℂ) ^ j * j.factorial) p := by
    have H := hasDerivAt_inv_Gamma_neg_nat j
    rw [← hp] at H
    simpa only [g, Function.comp_def, mul_one, id_eq] using
      H.comp p ((hasDerivAt_id p).const_add a)
  have hpMap : AnalyticAt ℂ (fun s : ℂ => a + s) p := analyticAt_const.add analyticAt_id
  have hanal : AnalyticAt ℂ g p := by
    simpa only [g, Function.comp_def, one_div] using
      (differentiable_one_div_Gamma.analyticAt (a + p)).comp hpMap
  have hd : dslope g p p = (-1 : ℂ) ^ j * j.factorial := by
    rw [dslope_same, hg'.deriv]
  have hdn : dslope g p p ≠ 0 := by
    rw [hd]
    have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hj
  have hGp : G p = (-1 : ℂ) ^ j / j.factorial := by
    dsimp only [G]
    rw [hd, mul_inv_rev, ← inv_pow, inv_neg_one, div_eq_mul_inv, mul_comm]
  refine ⟨G, (hanal.dslope p).inv hdn, hGp, fun s hs => ?_⟩
  have hne : s ≠ p := hs
  have hGs : G s = (s - p) * Gamma (a + s) := by
    dsimp only [G]
    rw [dslope_of_ne _ hne, slope_def_field, hg0, sub_zero, inv_div]
    simp only [g, div_eq_mul_inv, inv_inv]
  rw [hGs, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]

/-- At the pole of `Gamma (a+s)`, both other numerator Gamma factors are regular. -/
private theorem analyticAt_left_barnes_regular_factors {a b c z : ℂ} (j : ℕ)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (hab : ∀ k : ℤ, a - b ≠ (k : ℂ))
    (hz : -z ∈ slitPlane) :
    AnalyticAt ℂ (fun s => Gamma (b + s) * Gamma (-s) * (Gamma (c + s))⁻¹ * (-z) ^ s)
      (-a - j) := by
  let p : ℂ := -a - j
  have hB (k : ℕ) : b + p ≠ -(k : ℂ) := by
    intro h
    apply hab ((k : ℤ) - j)
    push_cast
    dsimp only [p] at h
    linear_combination -h
  have hA (k : ℕ) : -p ≠ -(k : ℂ) := by
    intro h
    apply ha (k + j)
    push_cast
    dsimp only [p] at h
    linear_combination h
  have hbMap : AnalyticAt ℂ (fun s : ℂ => b + s) p := analyticAt_const.add analyticAt_id
  have hcMap : AnalyticAt ℂ (fun s : ℂ => c + s) p := analyticAt_const.add analyticAt_id
  have hneg : AnalyticAt ℂ (fun s : ℂ => -s) p := analyticAt_id.neg
  have hG := (Complex.analyticAt_Gamma hB).comp hbMap
  have hH := (Complex.analyticAt_Gamma hA).comp hneg
  have hC : AnalyticAt ℂ (fun s : ℂ => (Gamma (c + s))⁻¹) p := by
    simpa only [Function.comp_def, one_div] using
      (differentiable_one_div_Gamma.analyticAt (c + p)).comp hcMap
  exact ((hG.mul hH).mul hC).mul (analyticAt_const.cpow analyticAt_id hz)

/-- Normalizing the regular factor at a simple left Barnes pole gives its explicit coefficient. -/
private theorem left_barnes_normalized_value {a b c z : ℂ} (j : ℕ)
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) :
    (2 * Real.pi * I * ((-1 : ℂ) ^ j / j.factorial *
      (Gamma (b + (-a - j)) * Gamma (-(-a - j : ℂ)) *
        (Gamma (c + (-a - j)))⁻¹ * (-z) ^ (-a - j)))) /
      (2 * Real.pi * I * Gamma a * Gamma b) = leftResidueCoefficient a b c z j := by
  have haJ : Gamma (a + j) ≠ 0 := Gamma_ne_zero fun k hk => by
    apply ha (k + j)
    push_cast
    linear_combination hk
  have hG := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat a j
  have hpoch : Gamma (a + j) = pochhammer a j * Gamma a := by
    calc
      _ = ((Gamma a)⁻¹ * Gamma a) * Gamma (a + j) := by
        rw [inv_mul_cancel₀ (Gamma_ne_zero ha), one_mul]
      _ = ((Gamma a)⁻¹ * Gamma (a + j)) * Gamma a := by ring
      _ = ((pochhammer a j * (Gamma (a + j))⁻¹) * Gamma (a + j)) * Gamma a := by
        rw [hG]
      _ = _ := by rw [mul_assoc (pochhammer a j), inv_mul_cancel₀ haJ, mul_one]
  rw [show -(-a - (j : ℂ)) = a + j by ring, hpoch,
    show b + (-a - (j : ℂ)) = b - a - j by ring,
    show c + (-a - (j : ℂ)) = c - a - j by ring,
    leftResidueCoefficient_def]
  have hfactorial : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hC : Gamma (c - a - j) = 0
  · simp only [hC, inv_zero, mul_zero, zero_mul, zero_div, div_zero]
  · field_simp [Gamma_ne_zero ha, Gamma_ne_zero hb, I_ne_zero, hπ, hfactorial, hC]

/-- A sufficiently small positively oriented circle isolates the normalized
Barnes left residue, including possible zeros of reciprocal Gamma.
Olver, Chapter 8, §6, pp. 299–302. -/
theorem circleIntegral_barnesIntegrand_left {a b c z : ℂ}
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (hb : ∀ n : ℕ, b ≠ -(n : ℂ))
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) (hz : -z ∈ slitPlane) (j : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo 0 r₀,
      (∮ s in C(-a - j, r), barnesIntegrand a b c z s) /
        (2 * Real.pi * I * Gamma a * Gamma b) = leftResidueCoefficient a b c z j := by
  let p : ℂ := -a - j
  let f (s : ℂ) := Gamma (b + s) * Gamma (-s) * (Gamma (c + s))⁻¹ * (-z) ^ s
  obtain ⟨G, hG, hGp, hGoff⟩ := exists_left_gamma_regular_factor a j
  have hF : AnalyticAt ℂ (fun s => G s * f s) p :=
    hG.mul (analyticAt_left_barnes_regular_factors j ha hab hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  refine ⟨ε, hε, fun r hr => ?_⟩
  have hd : DifferentiableOn ℂ (fun s => G s * f s) (Metric.closedBall p r) := by
    intro s hs
    have H : AnalyticAt ℂ (fun t => G t * f t) s :=
      hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt hr.2))
    exact H.differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (barnesIntegrand a b c z)
      (fun s => (1 / (s - p) ^ (0 + 1 : ℕ)) • (G s * f s)) (Metric.sphere p r) := by
    intro s hs
    have hne : s ≠ p := fun h => hr.1.ne' (by simpa only [h, dist_self] using
      (Metric.mem_sphere.mp hs).symm)
    simp only [barnesIntegrand_def, f, zero_add, pow_one, smul_eq_mul, div_eq_mul_inv]
    rw [hGoff s hne]
    ring
  rw [circleIntegral.integral_congr hr.1.le heq,
    hd.circleIntegral_one_div_sub_center_pow_smul hr.1 0, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, smul_eq_mul, hGp]
  exact left_barnes_normalized_value j ha hb

/-- The reflected Gamma factor at a nonresonant left Barnes pole. -/
private theorem gamma_sub_nat_reflection {u : ℂ} (hu : ∀ k : ℤ, u ≠ (k : ℂ)) (j : ℕ) :
    Gamma (u - j) = (-1 : ℂ) ^ j * (Real.pi / sin (Real.pi * u)) *
      (Gamma (1 - u + j))⁻¹ := by
  have hΓ : Gamma (1 - u + j) ≠ 0 := Gamma_ne_zero fun k hk => by
    apply hu (1 + (j : ℤ) + (k : ℤ))
    push_cast
    linear_combination -hk
  have hcos : cos ((j : ℂ) * Real.pi) = (-1 : ℂ) ^ j := by
    rw [show (j : ℂ) * ↑Real.pi = ((j * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  have hsine : sin (Real.pi * (u - j)) = (-1 : ℂ) ^ j * sin (Real.pi * u) := by
    rw [mul_sub, mul_comm (Real.pi : ℂ) (j : ℂ), Complex.sin_sub, hcos,
      Complex.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]
  have H := Gamma_mul_Gamma_one_sub (u - j)
  rw [show 1 - (u - (j : ℂ)) = 1 - u + j by ring, hsine] at H
  calc
    _ = (Gamma (u - j) * Gamma (1 - u + j)) * (Gamma (1 - u + j))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hΓ, mul_one]
    _ = _ := by
      rw [H]
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_neg_one]
      ring

/-- The analytic coefficient multiplying one reflected Gauss function. -/
private def left_barnes_amplitude (a b c z : ℂ) : ℂ :=
  (Real.pi / sin (Real.pi * (b - a))) * (-z) ^ (-a) / (Gamma b * Gamma (c - a))

/-- Each left residue is the corresponding coefficient in the reflected Gauss series. -/
private theorem leftResidueCoefficient_eq_reflected {a b c z : ℂ}
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) (hz : z ≠ 0) (j : ℕ) :
    leftResidueCoefficient a b c z j = left_barnes_amplitude a b c z *
      (pochhammer a j * pochhammer (1 + a - c) j /
        (j.factorial * Gamma (1 + a - b + j)) * z⁻¹ ^ j) := by
  have hba (k : ℤ) : b - a ≠ (k : ℂ) := by
    intro h
    apply hab (-k)
    push_cast
    linear_combination -h
  have hG := gamma_sub_nat_reflection hba j
  rw [show 1 - (b - a) + (j : ℂ) = 1 + a - b + j by ring] at hG
  have hs : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hRe := recip_Gamma_mul_pochhammer_one_sub (c - a) j
  rw [show 1 - (c - a) = 1 + a - c by ring, sub_sub] at hRe
  have hInv : (Gamma (c - a - j))⁻¹ =
      (-1 : ℂ) ^ j * ((Gamma (c - a))⁻¹ * pochhammer (1 + a - c) j) := by
    rw [hRe, ← mul_assoc, hs, one_mul]
    ring_nf
  have hp : (-z) ^ (-a - (j : ℂ)) = (-z) ^ (-a) * ((-1 : ℂ) ^ j * z⁻¹ ^ j) := by
    rw [sub_eq_add_neg, cpow_add _ _ (neg_ne_zero.mpr hz), cpow_neg (-z) (j : ℂ),
      cpow_natCast, ← inv_pow, ← neg_inv, neg_eq_neg_one_mul z⁻¹, mul_pow]
  have h4 : (((-1 : ℂ) ^ j) ^ 4) = 1 := by
    have hsq : ((-1 : ℂ) ^ j) ^ 2 = 1 := by simpa only [pow_two] using hs
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, one_pow]
  unfold leftResidueCoefficient left_barnes_amplitude
  simp only [div_eq_mul_inv, mul_inv_rev, hG, hInv, hp]
  linear_combination
    ((Real.pi * (sin (Real.pi * (b - a)))⁻¹ : ℂ) * (-z) ^ (-a) *
      (Gamma b)⁻¹ * (Gamma (c - a))⁻¹ * pochhammer a j *
      pochhammer (1 + a - c) j * (j.factorial : ℂ)⁻¹ *
      (Gamma (1 + a - b + j))⁻¹ * z⁻¹ ^ j) * h4

/-- The left family sums to the corresponding reflected regularized Gauss function. -/
private theorem hasSum_leftResidueCoefficient_family {a b c z : ℂ}
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) (hz : 1 < ‖z‖) :
    HasSum (leftResidueCoefficient a b c z)
      (left_barnes_amplitude a b c z *
        regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹) := by
  have hnorm : ‖z⁻¹‖ < 1 := by
    rw [norm_inv, ← one_div]
    exact (div_lt_one (zero_lt_one.trans hz)).2 hz
  have hne : z ≠ 0 := ne_zero_of_norm_ne_zero (ne_of_gt (zero_lt_one.trans hz))
  have H := (hasSum_regularizedGaussHypergeometricFun_coeff a (1 + a - c)
    (1 + a - b) hnorm).mul_left (left_barnes_amplitude a b c z)
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hnorm]
  exact H.congr_fun fun j => leftResidueCoefficient_eq_reflected hab hne j

/-- The sign change in the sine factor exchanges the two left pole families. -/
private theorem left_barnes_amplitude_add_eq {a b c z : ℂ}
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) (hz : -z ∈ slitPlane) :
    left_barnes_amplitude a b c z *
        regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ +
      left_barnes_amplitude b a c z *
        regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ =
      regularizedGaussHypergeometric a b c z := by
  have hba (k : ℤ) : b - a ≠ (k : ℂ) := by
    intro h
    apply hab (-k)
    push_cast
    linear_combination -h
  rw [regularizedGaussHypergeometric_eq_connection_inv a b c hba hz]
  unfold left_barnes_amplitude GaussConnection.atInfinity
  rw [show (Real.pi : ℂ) * (a - b) = -(Real.pi * (b - a)) by ring, Complex.sin_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  ring

/-- Closing the Barnes contour to the left gives both full convergent residue
families. Olver, Chapter 8, §6, pp. 299–302. -/
theorem hasSum_leftResidueCoefficient {a b c z : ℂ}
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (hb : ∀ n : ℕ, b ≠ -(n : ℂ))
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) (hz : -z ∈ slitPlane) (hz₁ : 1 < ‖z‖) :
    HasSum (fun j : ℕ => leftResidueCoefficient a b c z j +
      leftResidueCoefficient b a c z j) (regularizedGaussHypergeometric a b c z) := by
  -- Olver's contour statement supplies both upper-parameter regularity assumptions.
  clear ha hb
  have hba (k : ℤ) : b - a ≠ (k : ℂ) := by
    intro h
    apply hab (-k)
    push_cast
    linear_combination -h
  have H := (hasSum_leftResidueCoefficient_family (c := c) hab hz₁).add
    (hasSum_leftResidueCoefficient_family (c := c) hba hz₁)
  simpa only [left_barnes_amplitude_add_eq hab hz] using H

/-- The reflected regularized Gauss series converges locally uniformly on the unit disk. -/
private theorem tendstoLocallyUniformlyOn_reflected_gauss_series (a b c : ℂ) :
    TendstoLocallyUniformlyOn (fun N : ℕ => fun z : ℂ => ∑ j ∈ Finset.range N,
      pochhammer a j * pochhammer b j / (j.factorial * Gamma (c + j)) * z ^ j)
      (regularizedGaussHGFun a b c) atTop (Metric.eball (0 : ℂ) 1) := by
  have hr := radius_regularizedGaussHGFunSeries_ge_one (a := a) (b := b) (c := c)
  have hp := ((regularizedGaussHGFunSeries a b c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num) hr)).mono (by norm_num : (0 : ℝ≥0∞) < 1) hr
  have H := hp.tendstoLocallyUniformlyOn
  simp only [zero_add] at H
  refine H.congr fun N z _ => ?_
  unfold FormalMultilinearSeries.partialSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have H := coeff_regularizedGaussHGFunSeries (a := a) (b := b) (c := c) (n := j)
  simp only [regularizedGaussHGFunSeries, regularizedHGFunSeries,
    FormalMultilinearSeries.coeff_ofScalars] at H
  simp only [regularizedGaussHGFunSeries, regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, H, pochhammer]
  ring

/-- Inversion and multiplication by the analytic residue prefactor preserve local uniformity. -/
private theorem tendstoLocallyUniformlyOn_leftResidueCoefficient_family {a b c : ℂ}
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) :
    TendstoLocallyUniformlyOn (fun N : ℕ => fun z : ℂ =>
      ∑ j ∈ Finset.range N, leftResidueCoefficient a b c z j)
      (fun z => left_barnes_amplitude a b c z *
        regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹)
      atTop {z | -z ∈ slitPlane ∧ 1 < ‖z‖} := by
  let S : Set ℂ := {z | -z ∈ slitPlane ∧ 1 < ‖z‖}
  have hnorm {z : ℂ} (hz : z ∈ S) : ‖z⁻¹‖ < 1 := by
    rw [norm_inv, ← one_div]
    exact (div_lt_one (zero_lt_one.trans hz.2)).2 hz.2
  have hne {z : ℂ} (hz : z ∈ S) : z ≠ 0 :=
    ne_zero_of_norm_ne_zero (ne_of_gt (zero_lt_one.trans hz.2))
  have hcInv : ContinuousOn (fun z : ℂ => z⁻¹) S :=
    continuousOn_id.inv₀ (fun _ hz => hne hz)
  have hmap : Set.MapsTo (fun z : ℂ => z⁻¹) S (Metric.eball (0 : ℂ) 1) :=
    fun z hz => mem_eball_one_of_norm_lt_one (hnorm hz)
  have hSeries := tendstoLocallyUniformlyOn_reflected_gauss_series a (1 + a - c) (1 + a - b)
  have H := hSeries.comp _ hmap hcInv
  have hF := H.congr_right (g := fun z =>
    regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹) (fun z hz => by
      exact (regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _
        (hnorm hz)).symm)
  have hcF : ContinuousOn (fun z =>
      regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹) S := by
    intro z hz
    have hc : z⁻¹ ∈ cutPlane := mem_cutPlane_of_norm_lt_one (hnorm hz)
    exact ((analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp
      (analyticAt_id.inv (hne hz))).continuousAt.continuousWithinAt
  have hcA : ContinuousOn (left_barnes_amplitude a b c) S := by
    intro z hz
    have hpow : AnalyticAt ℂ (fun w : ℂ => (-w) ^ (-a)) z :=
      analyticAt_id.neg.cpow analyticAt_const hz.1
    have H : AnalyticAt ℂ (left_barnes_amplitude a b c) z :=
      (analyticAt_const.mul hpow).div_const
    exact H.continuousAt.continuousWithinAt
  have ha : TendstoLocallyUniformlyOn
      (fun _ : ℕ => left_barnes_amplitude a b c) (left_barnes_amplitude a b c) atTop S := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by rwa [dist_self]
  refine (ha.mul₀ hF hcA hcF).congr fun N z hz => ?_
  simp only [Pi.mul_apply, Function.comp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (leftResidueCoefficient_eq_reflected hab (hne hz) j).symm

/-- Both left-pole series converge normally on compact subsets of their
exterior principal-cut domain. Olver, Chapter 8, §6, pp. 299–302. -/
theorem tendstoLocallyUniformlyOn_sum_leftResidueCoefficient {a b c : ℂ}
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (hb : ∀ n : ℕ, b ≠ -(n : ℂ))
    (hab : ∀ k : ℤ, a - b ≠ (k : ℂ)) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∑ j ∈ Finset.range N,
        (leftResidueCoefficient a b c z j + leftResidueCoefficient b a c z j))
      (regularizedGaussHypergeometric a b c) atTop {z | -z ∈ slitPlane ∧ 1 < ‖z‖} := by
  -- The upper-parameter regularity assumptions are those of Olver's Barnes statement.
  clear ha hb
  have hba (k : ℤ) : b - a ≠ (k : ℂ) := by
    intro h
    apply hab (-k)
    push_cast
    linear_combination -h
  have H := (tendstoLocallyUniformlyOn_leftResidueCoefficient_family (c := c) hab).add
    (tendstoLocallyUniformlyOn_leftResidueCoefficient_family (c := c) hba)
  refine (H.congr fun N z _ => ?_).congr_right fun z hz => left_barnes_amplitude_add_eq hab hz.1
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- The sine-cleared connection numerator at infinity. Its derivative in b
contains the logarithm -log(-z) from the moving power (-z)^(-b).
Olver, Chapter 8, §6, pp. 299–302. -/
@[expose]
def connectionNumerator (a b c z : ℂ) : ℂ :=
  (-z) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ /
    (Gamma b * Gamma (c - a)) -
      (-z) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ /
        (Gamma a * Gamma (c - b))

/-- The explicit sine-cleared numerator. -/
theorem connectionNumerator_def (a b c z : ℂ) : connectionNumerator a b c z =
    (-z) ^ (-a) * regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ /
      (Gamma b * Gamma (c - a)) -
        (-z) ^ (-b) * regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ /
          (Gamma a * Gamma (c - b)) := rfl

/-- At every integral upper difference, the combined derivative gives the
logarithmic continuation value without separately totalizing either singular
residue family. Olver, Chapter 8, §6, pp. 299–302. -/
theorem regularizedGaussHypergeometric_eq_connectionNumerator_deriv
    (a c : ℂ) (m : ℤ) {z : ℂ} (hz : -z ∈ slitPlane) :
    regularizedGaussHypergeometric a (a + m) c z =
      (-1 : ℂ) ^ m * deriv (fun b : ℂ => connectionNumerator a b c z) (a + m) := by
  let b₀ : ℂ := a + m
  let f (b : ℂ) := regularizedGaussHypergeometric a b c z
  let s (b : ℂ) := sin (Real.pi * (b - a)) / Real.pi
  have hcut : z ∈ cutPlane := by
    apply mem_cutPlane.mpr
    rw [mem_slitPlane_iff] at hz ⊢
    simp only [neg_re, neg_im, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero] at hz ⊢
    rcases hz with h | h
    · left
      linarith
    · exact Or.inr h
  have hsineArg : (Real.pi : ℂ) * (b₀ - a) = (m : ℂ) * Real.pi := by
    dsimp only [b₀]
    ring
  have hzero : s b₀ = 0 := by
    simp only [s, hsineArg, Complex.sin_int_mul_pi, zero_div]
  have hcos : cos ((m : ℂ) * Real.pi) = (-1 : ℂ) ^ m := by
    rw [show (m : ℂ) * ↑Real.pi = ((m * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cos, Real.cos_int_mul_pi]
    push_cast
    rfl
  have hs : HasDerivAt s ((-1 : ℂ) ^ m) b₀ := by
    have H := (((hasDerivAt_id b₀).sub_const a).const_mul (Real.pi : ℂ)).csin.div_const
      (Real.pi : ℂ)
    simpa only [s, id_eq, hsineArg, hcos, mul_one,
      mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)] using H
  have hf : ContinuousAt f b₀ :=
    continuousAt_regularizedGaussHypergeometric_upper_parameter a b₀ c hcut
  have heq : (fun b => connectionNumerator a b c z) = fun b => s b * f b := by
    funext b
    exact (regularizedGaussHypergeometric_connection_inv a b c hz).symm
  have hprod : HasDerivAt (fun b => s b * f b) ((-1 : ℂ) ^ m * f b₀) b₀ := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have H := hs.tendsto_slope.mul (hf.tendsto.mono_left nhdsWithin_le_nhds)
    refine H.congr fun b => ?_
    simp only [slope, vsub_eq_sub, smul_eq_mul, hzero, zero_mul, sub_zero, mul_assoc]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [heq, hprod.deriv, ← mul_assoc, hsign, one_mul]

end DLMF.Hypergeometric.GaussBarnes
