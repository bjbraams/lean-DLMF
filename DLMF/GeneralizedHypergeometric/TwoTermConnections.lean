/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.Thomae
import DLMF.GeneralizedHypergeometric.UnitParameterAnalyticity
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Solutions.Connections
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# The two-term three-over-two connection at unity

Andrews, Askey and Roy, *Special Functions*, Theorem 2.4.4 and Corollary 2.4.5,
pp. 91–93. The hypotheses make all three unit series ordinarily convergent.
The displayed nonresonant form excludes gamma-factor poles; resonant values are limits.

## Main results

* `generalizedHypergeometric_threeFTwo_two_term`: The two-term three-over-two connection formula,
  with both transformed sums convergent
* `generalizedHypergeometric_threeFTwo_balanced_two_term`: The balanced specialization of the
  two-term connection, after Gauss summation of its first transformed series
-/

public noncomputable section

open Complex Filter Set MeasureTheory Finset
open scoped Real Topology Interval

namespace DLMF.Hypergeometric

/-- Euler beta weight on the real unit interval. -/
private def betaWeight (c v : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (v - 1)

/-- Gauss function multiplied by the Euler beta weight. -/
private def betaGauss (a b d c v : ℂ) (t : ℝ) : ℂ :=
  betaWeight c v t * ordinaryHypergeometric a b d (t : ℂ)

/-- Express the beta factor as a gamma quotient. -/
private theorem beta_eq_gamma {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    betaIntegral u v = Gamma u * Gamma v / Gamma (u + v) := by
  have h := Gamma_ne_zero_of_re_pos (show 0 < (u + v).re by simpa only [add_re] using add_pos hu hv)
  rw [Gamma_mul_Gamma_eq_betaIntegral hu hv, mul_div_cancel_left₀ _ h]

/-- Represent the beta factor by the Euler integral. -/
private theorem beta_eq_integral (u v : ℂ) :
    betaIntegral u v = ∫ t : ℝ in Ioo 0 1, betaWeight u v t := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

/-- Integrability of the Euler weight for positive real parts. -/
private theorem integrableOn_betaWeight {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (betaWeight u v) (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (betaIntegral_convergent hu hv)

/-- Evaluate the integral of the absolute beta weight. -/
private theorem integral_norm_betaWeight (u v : ℂ) :
    (∫ t in Ioo (0 : ℝ) 1, ‖betaWeight u v t‖) = ‖betaIntegral (u.re : ℂ) (v.re : ℂ)‖ := by
  have h (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      betaWeight (u.re : ℂ) (v.re : ℂ) t = ((‖betaWeight u v t‖ : ℝ) : ℂ) := by
    have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
    have he : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    simp only [betaWeight, he, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos h₁, sub_re, one_re]
    rw [ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow h₁.le]
    push_cast
    rfl
  rw [beta_eq_integral, setIntegral_congr_fun measurableSet_Ioo h, integral_complex_ofReal,
    norm_real, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)]

/-- Shift the first beta integral parameter by a natural number. -/
private theorem betaIntegral_add_nat_unit {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (n : ℕ) :
    betaIntegral (u + n) v = betaIntegral u v * (pochhammer u n / pochhammer (u + v) n) := by
  have huv : 0 < (u + v).re := by simp only [add_re]; linarith only [hu, hv]
  have hun : 0 < (u + n).re := by simp only [add_re, natCast_re]; positivity
  rw [beta_eq_gamma hun hv, beta_eq_gamma hu hv,
    show u + (n : ℂ) + v = u + v + n by ring,
    Gamma_add_nat_eq_pochhammer_mul_Gamma hu, Gamma_add_nat_eq_pochhammer_mul_Gamma huv]
  ring

/-- Integrability of the beta weighted Gauss function. -/
private theorem integrableOn_betaGauss {a b d c v : ℂ} (hd : ∀ j : ℕ, d ≠ -(j : ℂ))
    (hc : 0 < c.re) (hv : 0 < v.re) (hs : 0 < (d + v - a - b).re) :
    IntegrableOn (betaGauss a b d c v) (Ioo (0 : ℝ) 1) := by
  let g (n : ℕ) := gaussHypergeometricCoeff a b d n
  let A (n : ℕ) (u : ℝ) := g n * betaWeight (c + n) v u
  let c₀ : ℂ := c.re
  let v₀ : ℂ := v.re
  have hc₀ : 0 < c₀.re := by simpa only [c₀, ofReal_re] using hc
  have hv₀ : 0 < v₀.re := by simpa only [v₀, ofReal_re] using hv
  have hA (n : ℕ) : IntegrableOn (A n) (Ioo (0 : ℝ) 1) :=
    (integrableOn_betaWeight (by simp only [add_re, natCast_re]; positivity) hv).const_mul _
  have hpt (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
      A n u = betaWeight c v u * (g n * (u : ℂ) ^ n) := by
    have h0 := ofReal_ne_zero.mpr hu.1.ne'
    unfold A betaWeight
    rw [show c + (n : ℂ) - 1 = c - 1 + n by ring, cpow_add _ _ h0, cpow_natCast]
    ring
  have hreg : LowerParametersRegular {d, c₀ + v₀} := by
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hd
    · exact Complex.ne_neg_natCast_of_re_pos (by simp only [add_re]; positivity)
  have hH := generalizedHypergeometric_one_hasSum (a := {a, b, c₀}) (by simp) hreg <| by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      add_re, sub_re, c₀, v₀, ofReal_re] at hs ⊢
    linarith only [hs]
  have hInt (n : ℕ) :
      (∫ u in Ioo (0 : ℝ) 1, ‖A n u‖) =
        ‖betaIntegral c₀ v₀‖ * ‖generalizedHypergeometricCoeff {a, b, c₀} {d, c₀ + v₀} n‖ := by
    have hcoeff : generalizedHypergeometricCoeff {a, b, c₀} {d, c₀ + v₀} n =
        g n * (pochhammer c₀ n / pochhammer (c₀ + v₀) n) := by
      simp only [g, gaussHypergeometricCoeff, generalizedHypergeometricCoeff, pochhammerProduct,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton]
      ring
    simp only [A, norm_mul, integral_const_mul, integral_norm_betaWeight]
    rw [show (((c + (n : ℂ)).re : ℝ) : ℂ) = c₀ + n by simp [c₀, add_re],
      show (v.re : ℂ) = v₀ from rfl, betaIntegral_add_nat_unit hc₀ hv₀, hcoeff, norm_mul, norm_mul]
    ring
  have hSum : Summable (fun n => ∫ u in Ioo (0 : ℝ) 1, ‖A n u‖) := by
    simp only [hInt]
    exact hH.summable.norm.mul_left _
  have hM : IntegrableOn (fun u => ∑' n, ‖A n u‖) (Ioo (0 : ℝ) 1) := by
    refine Integrable.of_integral_ne_zero ?_
    have h := integral_tsum_of_summable_integral_norm (fun n => (hA n).norm) (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hSum)
    rw [← h]
    apply ne_of_gt
    have hPos : 0 < (∫ u in Ioo (0 : ℝ) 1, ‖A 0 u‖) := by
      rw [hInt, show generalizedHypergeometricCoeff {a, b, c₀} {d, c₀ + v₀} 0 = 1 by
        simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero], norm_one,
        mul_one, beta_eq_gamma hc₀ hv₀]
      apply norm_pos_iff.mpr
      exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos hc₀)
        (Gamma_ne_zero_of_re_pos hv₀)) (Gamma_ne_zero_of_re_pos (by simp only [add_re]; positivity))
    exact hPos.trans_le (hSum.le_tsum 0 fun n _ => integral_nonneg fun _ => norm_nonneg _)
  have hMβ : AEStronglyMeasurable (betaGauss a b d c v)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro u hu
    have hu₁ : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
    have hu₀ : 0 < 1 - u := sub_pos.mpr hu.2
    have ha := (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := d) hu₁).continuousAt.comp
      continuous_ofReal.continuousAt
    have h1 := (continuousAt_ofReal_cpow_const u (c - 1) (Or.inr hu.1.ne'))
    have h2 := (continuousAt_ofReal_cpow_const (1 - u) (v - 1) (Or.inr hu₀.ne')).comp
      (continuousAt_const.sub continuousAt_id)
    have h2' : ContinuousAt (fun t : ℝ => (1 - (t : ℂ)) ^ (v - 1)) u := by
      simpa only [Function.comp_def, ofReal_sub, ofReal_one, id_eq] using h2
    exact ((h1.mul h2').mul ha).continuousWithinAt
  refine hM.mono' hMβ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu₁ : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
  have hh := ((hasFPowerSeriesOnBall_ordinaryHypergeometric a b d).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hu₁)).mul_left (betaWeight c v u)
  have hA' : HasSum (fun n => A n u) (betaGauss a b d c v u) := by
    exact hh.congr_fun fun n => hpt n hu
  rw [← hA'.tsum_eq]
  exact norm_tsum_le_tsum_norm hA'.summable.norm

/-- Evaluate the weighted Gauss integral by a ₃F₂ series. -/
private theorem integral_betaGauss {a b d c v : ℂ} (hd : ∀ j : ℕ, d ≠ -(j : ℂ))
    (hc : 0 < c.re) (hv : 0 < v.re) (hs : 0 < (d + v - a - b).re) :
    (∫ t in Ioo (0 : ℝ) 1, betaGauss a b d c v t) =
      betaIntegral c v * generalizedHypergeometric {a, b, c} {d, c + v} 1 := by
  have he : 0 < (c + v).re := by simp only [add_re]; linarith only [hc, hv]
  have hcv : c + v - c = v := by ring
  have hs' : 0 < (d + (c + v) - a - b - c).re := by
    rwa [show d + (c + v) - a - b - c = d + v - a - b by ring]
  have h := Carlson.TwoVariable.betaIntegral_mul_threeFTwo (a := a) (b := b) (c := c)
    (d := d) (e := c + v) (x := 1) hd hc (by simpa only [hcv] using hv) hs' (by simp)
  rw [ThomaeTransformation.threeFTwo_eq_generalizedHypergeometric hd
    (Complex.ne_neg_natCast_of_re_pos he) hs', hcv] at h
  simpa only [betaGauss, betaWeight, mul_one] using h.symm

/-- Reflection preserves the integral over the unit interval. -/
private theorem integral_reflect_unit (F : ℝ → ℂ) :
    (∫ t in Ioo (0 : ℝ) 1, F (1 - t)) = ∫ t in Ioo (0 : ℝ) 1, F t := by
  simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- Reflection preserves integrability on the unit interval. -/
private theorem integrableOn_reflect_unit {F : ℝ → ℂ}
    (hF : IntegrableOn F (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun t => F (1 - t)) (Ioo (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hF ⊢
  simpa only [sub_zero, sub_self] using (hF.comp_sub_left 1).symm

/-- Apply the Gauss connection formula to the weighted integrand. -/
private theorem betaGauss_connect (a b c d e : ℂ) (hd : ∀ j : ℕ, d ≠ -(j : ℂ))
    (hτ : ∀ j : ℤ, d - a - b ≠ (j : ℂ)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    betaGauss a b d c (e - c) u =
      Gamma d * Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b)) *
        betaGauss a b (1 + a + b - d) (e - c) c (1 - u) +
      Gamma d * Gamma (a + b - d) / (Gamma a * Gamma b) *
        betaGauss (d - a) (d - b) (d + 1 - a - b) (d + e - a - b - c) c (1 - u) := by
  have h₁ : 0 < 1 - u := sub_pos.mpr hu.2
  have he : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
  have hzero : (1 - (u : ℂ)) ≠ 0 := by rw [he]; exact ofReal_ne_zero.mpr h₁.ne'
  have hu₁ : ‖(u : ℂ)‖ < 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
  have h1u : ‖1 - (u : ℂ)‖ < 1 := by
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos h₁]
    linarith only [hu.1]
  have h := zero_first_connection_one_of_not_neg_nat (a := a) (b := b) hd hτ hu₁ h1u
  rw [oneFirst, oneSecond,
    show a + b - d + 1 = 1 + a + b - d by ring,
    show d - a - b + 1 = d + 1 - a - b by ring] at h
  unfold betaGauss betaWeight
  rw [h, ← he, sub_sub_cancel,
    show d + e - a - b - c - 1 = (e - c - 1) + (d - a - b) by ring, cpow_add _ _ hzero]
  ring

/-- Beta integral form of the two term connection for ₃F₂. -/
private theorem threeFTwo_two_term_beta (a b c d e : ℂ)
    (hregular : LowerParametersRegular {d, e, 1 + a + b - d, d + e - a - b, d + 1 - a - b})
    (hs : 0 < (d + e - a - b - c).re) (hc : 0 < (1 + c - d).re)
    (hnonresonant : ∀ k : ℤ, d - a - b ≠ k)
    (hc₀ : 0 < c.re) (hv : 0 < (e - c).re) :
    generalizedHypergeometric {a, b, c} {d, e} 1 =
      Gamma d * Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b)) *
        generalizedHypergeometric {a, b, e - c} {e, 1 + a + b - d} 1 +
      Gamma d * Gamma e * Gamma (d + e - a - b - c) * Gamma (a + b - d) /
        (Gamma a * Gamma b * Gamma (d + e - a - b) * Gamma (e - c)) *
          generalizedHypergeometric {d - a, d - b, d + e - a - b - c}
            {d + e - a - b, d + 1 - a - b} 1 := by
  let v := e - c
  let s := d + e - a - b - c
  let r := 1 + a + b - d
  let R := d + 1 - a - b
  let A := Gamma d * Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b))
  let B := Gamma d * Gamma (a + b - d) / (Gamma a * Gamma b)
  have hd : ∀ j : ℕ, d ≠ -(j : ℂ) := hregular d (by simp)
  have hr : ∀ j : ℕ, r ≠ -(j : ℂ) := hregular r (by simp [r])
  have hR : ∀ j : ℕ, R ≠ -(j : ℂ) := hregular R (by simp [R])
  have hAex : 0 < (r + c - a - b).re := by
    simpa only [r, show 1 + a + b - d + c - a - b = 1 + c - d by ring] using hc
  have hBex : 0 < (R + c - (d - a) - (d - b)).re := by
    simpa only [R, show d + 1 - a - b + c - (d - a) - (d - b) = 1 + c - d by ring] using hc
  have hL := integral_betaGauss (a := a) (b := b) (c := c) (v := v) hd hc₀ hv (by
    simpa only [v, show d + (e - c) - a - b = d + e - a - b - c by ring] using hs)
  have hU := integral_betaGauss (a := a) (b := b) (c := v) (v := c) hr hv hc₀ hAex
  have hV := integral_betaGauss (a := d - a) (b := d - b) (c := s) (v := c) hR hs hc₀ hBex
  have hUi := (integrableOn_reflect_unit (integrableOn_betaGauss hr hv hc₀ hAex)).const_mul A
  have hVi := (integrableOn_reflect_unit (integrableOn_betaGauss hR hs hc₀ hBex)).const_mul B
  have hEq := setIntegral_congr_fun (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u hu => betaGauss_connect a b c d e hd hnonresonant hu)
  change (∫ t in Ioo (0 : ℝ) 1, betaGauss a b d c v t) =
    ∫ t in Ioo (0 : ℝ) 1, A * betaGauss a b r v c (1 - t) +
      B * betaGauss (d - a) (d - b) R s c (1 - t) at hEq
  rw [integral_add hUi hVi, integral_const_mul, integral_const_mul,
    integral_reflect_unit, integral_reflect_unit, hL, hU, hV,
    show c + v = e by unfold v; ring, show v + c = e by unfold v; ring,
    show s + c = d + e - a - b by unfold s; ring] at hEq
  have hPair (x y : ℂ) : ({x, y} : Multiset ℂ) = {y, x} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  rw [hPair r e, hPair R (d + e - a - b), betaIntegral_symm c v] at hEq
  have hΓc := Gamma_ne_zero_of_re_pos hc₀
  have hΓv := Gamma_ne_zero_of_re_pos hv
  have hΓe : Gamma (c + v) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp only [add_re]; positivity)
  have hNe : betaIntegral c v ≠ 0 := by
    rw [beta_eq_gamma hc₀ hv]
    exact div_ne_zero (mul_ne_zero hΓc hΓv) hΓe
  have hS : betaIntegral c v *
      (Gamma d * Gamma e * Gamma s * Gamma (a + b - d) /
        (Gamma a * Gamma b * Gamma (d + e - a - b) * Gamma v)) =
      B * betaIntegral s c := by
    rw [beta_eq_gamma hc₀ hv, beta_eq_gamma hs hc₀,
      show c + v = e by unfold v; ring, show s + c = d + e - a - b by unfold s; ring]
    have hΓe' : Gamma e ≠ 0 := by convert hΓe using 1; unfold v; ring
    dsimp only [B, v, s]
    field_simp [hΓc, hΓv, hΓe']
  apply mul_left_cancel₀ hNe
  change betaIntegral c v * _ = betaIntegral c v *
    (A * _ + (Gamma d * Gamma e * Gamma s * Gamma (a + b - d) /
      (Gamma a * Gamma b * Gamma (d + e - a - b) * Gamma v)) *
      generalizedHypergeometric {d - a, d - b, s} {d + e - a - b, R} 1)
  rw [mul_add, ← mul_assoc, ← mul_assoc, hS]
  linear_combination hEq

/-- Analytic dependence of ₃F₂ on regular parameters. -/
private theorem analyticAt_threeF2_parameters {A B C D E : ℂ → ℂ} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z)
    (hD : AnalyticAt ℂ D z) (hE : AnalyticAt ℂ E z)
    (hd : ∀ n : ℕ, D z ≠ -(n : ℂ)) (he : ∀ n : ℕ, E z ≠ -(n : ℂ))
    (hs : 0 < (D z + E z - A z - B z - C z).re) :
    AnalyticAt ℂ (fun w => generalizedHypergeometric {A w, B w, C w} {D w, E w} 1) z := by
  let P (w : ℂ) : Fin 5 → ℂ := ![A w, B w, C w, D w, E w]
  have hP : AnalyticAt ℂ P z := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i <;> first | exact hA | exact hB | exact hC | exact hD | exact hE
  have hr : P z ∈ UnitParameterSeries.convergenceRegion := by
    rw [UnitParameterSeries.convergenceRegion_def]
    refine ⟨?_, hs⟩
    change LowerParametersRegular {D z, E z}
    intro u hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  exact (UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hr).comp hP

/-- Analyticity of gamma composed with a function avoiding its poles. -/
private theorem analyticAt_Gamma_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hr : ∀ n : ℕ, f z ≠ -(n : ℂ)) :
    AnalyticAt ℂ (fun w => Gamma (f w)) z := (Complex.analyticAt_Gamma hr).comp hf

/-- Analyticity after composition with reciprocal gamma. -/
private theorem analyticAt_invGamma_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => (Gamma (f w))⁻¹) z :=
  (Complex.differentiable_one_div_Gamma.analyticAt (f z)).comp hf

/-- Analyticity after division by two gamma factors. -/
private theorem analyticAt_div_Gamma₂ {f u v : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => f w / (Gamma (u w) * Gamma (v w))) z := by
  have h := hf.mul ((analyticAt_invGamma_comp hu).mul (analyticAt_invGamma_comp hv))
  convert h using 1
  funext w
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]

/-- Analyticity after division by four gamma factors. -/
private theorem analyticAt_div_Gamma₄ {f u v p q : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hp : AnalyticAt ℂ p z) (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => f w / (Gamma (u w) * Gamma (v w) * Gamma (p w) * Gamma (q w))) z := by
  have h := hf.mul ((((analyticAt_invGamma_comp hu).mul (analyticAt_invGamma_comp hv)).mul
      (analyticAt_invGamma_comp hp)).mul (analyticAt_invGamma_comp hq))
  convert h using 1
  funext w
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]

/-- Characterize regularity of the five connection parameters. -/
private theorem regularity_quintet_iff (a b c d e : ℂ) :
    LowerParametersRegular {a, b, c, d, e} ↔
      (∀ j : ℕ, a ≠ -(j : ℂ)) ∧ (∀ j : ℕ, b ≠ -(j : ℂ)) ∧
        (∀ j : ℕ, c ≠ -(j : ℂ)) ∧ (∀ j : ℕ, d ≠ -(j : ℂ)) ∧ (∀ j : ℕ, e ≠ -(j : ℂ)) := by
  constructor
  · intro h
    exact ⟨h a (by simp), h b (by simp), h c (by simp), h d (by simp), h e (by simp)⟩
  · rintro ⟨ha, hb, hc, hd, he⟩ u hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- An exceptional parameter set is countable. -/
private theorem countable_parameter_exception {f : ℂ → ℂ} (hf : Function.Injective f) :
    {z | ∃ n : ℕ, f z = -(n : ℂ)}.Countable := by
  have h := (Set.countable_range (fun n : ℕ => -(n : ℂ))).preimage hf
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_range, eq_comm]

/-- The admissible shifts for the unit argument connection form an open set. -/
private theorem isOpen_unit_connection_shift (a b d e : ℂ) :
    IsOpen {z | LowerParametersRegular
      {d + z, e + 2 * z, 1 + (a + 2 * z) + b - (d + z),
        d + z + (e + 2 * z) - (a + 2 * z) - b, d + z + 1 - (a + 2 * z) - b} ∧
      ∀ k : ℤ, d + z - (a + 2 * z) - b ≠ (k : ℂ)} := by
  have hp := DLMF.Hypergeometric.isOpen_not_neg_nat
  have hi : IsOpen {z : ℂ | ∀ k : ℤ, z ≠ (k : ℂ)} := by
    convert Complex.isClosed_range_intCast.isOpen_compl using 1
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_range, not_exists, eq_comm]
  have h₀ := hp.preimage (f := fun z : ℂ => d + z) (by fun_prop)
  have h₁ := hp.preimage (f := fun z : ℂ => e + 2 * z) (by fun_prop)
  have h₂ := hp.preimage (f := fun z : ℂ => 1 + (a + 2 * z) + b - (d + z)) (by fun_prop)
  have h₃ := hp.preimage (f := fun z : ℂ => d + z + (e + 2 * z) - (a + 2 * z) - b)
    (by fun_prop)
  have h₄ := hp.preimage (f := fun z : ℂ => d + z + 1 - (a + 2 * z) - b) (by fun_prop)
  have h₅ := hi.preimage (f := fun z : ℂ => d + z - (a + 2 * z) - b) (by fun_prop)
  convert h₀.inter (h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))) using 1
  ext z
  simp only [mem_ofPred_eq, regularity_quintet_iff, mem_inter_iff, Set.mem_preimage]
  tauto

/-- Only countably many shifts are exceptional for the unit argument connection. -/
private theorem countable_unit_connection_exceptions (a b d e : ℂ) :
    {z | LowerParametersRegular
      {d + z, e + 2 * z, 1 + (a + 2 * z) + b - (d + z),
        d + z + (e + 2 * z) - (a + 2 * z) - b, d + z + 1 - (a + 2 * z) - b} ∧
      ∀ k : ℤ, d + z - (a + 2 * z) - b ≠ (k : ℂ)}ᶜ.Countable := by
  have hI : Function.Injective (fun z : ℂ => d + z - (a + 2 * z) - b) := by
    intro x y he
    linear_combination -he
  have h₀ := countable_parameter_exception (f := fun z : ℂ => d + z) (by
    intro x y he; linear_combination he)
  have h₁ := countable_parameter_exception (f := fun z : ℂ => e + 2 * z) (by
    intro x y he; linear_combination he / 2)
  have h₂ := countable_parameter_exception (f := fun z : ℂ => 1 + (a + 2 * z) + b - (d + z)) (by
    intro x y he; linear_combination he)
  have h₃ := countable_parameter_exception (f := fun z : ℂ =>
    d + z + (e + 2 * z) - (a + 2 * z) - b) (by intro x y he; linear_combination he)
  have h₄ := countable_parameter_exception (f := fun z : ℂ => d + z + 1 - (a + 2 * z) - b) (by
    intro x y he; linear_combination -he)
  have h₅ := (countable_range (fun k : ℤ => (k : ℂ))).preimage hI
  refine (h₀.union (h₁.union (h₂.union (h₃.union (h₄.union h₅))))).mono fun z hz => ?_
  simp only [mem_compl_iff, mem_ofPred_eq, regularity_quintet_iff, not_and_or, not_forall,
    not_not] at hz
  simp only [mem_union, mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
  tauto

/-- The two-term three-over-two connection formula, with both transformed sums convergent.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.4.4, pp. 91–92. The noninteger difference excludes
the two resonant
connection gamma factors without restricting individual upper parameters. -/
theorem generalizedHypergeometric_threeFTwo_two_term (a b c d e : ℂ)
    (hregular : LowerParametersRegular
      {d, e, 1 + a + b - d, d + e - a - b, d + 1 - a - b})
    (hs : 0 < (d + e - a - b - c).re) (hc : 0 < (1 + c - d).re)
    (hnonresonant : ∀ k : ℤ, d - a - b ≠ k) :
    generalizedHypergeometric {a, b, c} {d, e} 1 =
      Gamma d * Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b)) *
        generalizedHypergeometric {a, b, e - c} {e, 1 + a + b - d} 1 +
      Gamma d * Gamma e * Gamma (d + e - a - b - c) * Gamma (a + b - d) /
        (Gamma a * Gamma b * Gamma (d + e - a - b) * Gamma (e - c)) *
          generalizedHypergeometric {d - a, d - b, d + e - a - b - c}
            {d + e - a - b, d + 1 - a - b} 1 := by
  let A (z : ℂ) := a + 2 * z
  let C (z : ℂ) := c + z
  let D (z : ℂ) := d + z
  let E (z : ℂ) := e + 2 * z
  let P (z : ℂ) := 1 + A z + b - D z
  let Q (z : ℂ) := D z + E z - A z - b
  let R (z : ℂ) := D z + 1 - A z - b
  let S (z : ℂ) := D z + E z - A z - b - C z
  let T (z : ℂ) := D z - A z - b
  let U : Set ℂ := {z | LowerParametersRegular {D z, E z, P z, Q z, R z} ∧
    ∀ k : ℤ, T z ≠ (k : ℂ)}
  let F (z : ℂ) := generalizedHypergeometric {A z, b, C z} {D z, E z} 1
  let G (z : ℂ) :=
    Gamma (D z) * Gamma (T z) / (Gamma (D z - A z) * Gamma (D z - b)) *
      generalizedHypergeometric {A z, b, E z - C z} {E z, P z} 1 +
    Gamma (D z) * Gamma (E z) * Gamma (S z) * Gamma (A z + b - D z) /
      (Gamma (A z) * Gamma b * Gamma (Q z) * Gamma (E z - C z)) *
        generalizedHypergeometric {D z - A z, D z - b, S z} {Q z, R z} 1
  have hS (z : ℂ) : 0 < (S z).re := by
    rw [show S z = d + e - a - b - c by dsimp only [S, A, C, D, E]; ring]
    exact hs
  have hCc (z : ℂ) : 0 < (1 + C z - D z).re := by
    rw [show 1 + C z - D z = 1 + c - d by dsimp only [C, D]; ring]
    exact hc
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    rcases (regularity_quintet_iff ..).mp hz.1 with ⟨hDz, hEz, -, -, -⟩
    exact analyticAt_threeF2_parameters (A := A) (B := fun _ => b) (C := C) (D := D) (E := E)
      (by unfold A; fun_prop) analyticAt_const (by unfold C; fun_prop) (by unfold D; fun_prop)
      (by unfold E; fun_prop) hDz hEz (hS z)
  have hG : AnalyticOnNhd ℂ G U := by
    intro z hz
    rcases (regularity_quintet_iff ..).mp hz.1 with ⟨hDz, hEz, hPz, hQz, hRz⟩
    have hA : AnalyticAt ℂ A z := by unfold A; fun_prop
    have hC : AnalyticAt ℂ C z := by unfold C; fun_prop
    have hD : AnalyticAt ℂ D z := by unfold D; fun_prop
    have hE : AnalyticAt ℂ E z := by unfold E; fun_prop
    have hP : AnalyticAt ℂ P z := by unfold P; fun_prop
    have hQ : AnalyticAt ℂ Q z := by unfold Q; fun_prop
    have hR : AnalyticAt ℂ R z := by unfold R; fun_prop
    have hSa : AnalyticAt ℂ S z := by unfold S; fun_prop
    have hT : AnalyticAt ℂ T z := by unfold T; fun_prop
    have hτ' (k : ℤ) (h : A z + b - D z = (k : ℂ)) : False := by
      apply hz.2 (-k)
      push_cast
      dsimp only [T]
      linear_combination -h
    have hGD := analyticAt_Gamma_comp hD hDz
    have hGT := analyticAt_Gamma_comp hT (Complex.ne_neg_natCast_of_ne_intCast hz.2)
    have hGE := analyticAt_Gamma_comp hE hEz
    have hGS := analyticAt_Gamma_comp hSa (Complex.ne_neg_natCast_of_re_pos (hS z))
    have hTm : AnalyticAt ℂ (fun w => A w + b - D w) z := by fun_prop
    have hGT' := analyticAt_Gamma_comp hTm (Complex.ne_neg_natCast_of_ne_intCast hτ')
    have hDA : AnalyticAt ℂ (fun w => D w - A w) z := hD.sub hA
    have hDb : AnalyticAt ℂ (fun w => D w - b) z := hD.sub analyticAt_const
    have hEC : AnalyticAt ℂ (fun w => E w - C w) z := hE.sub hC
    have hΓ₁ := analyticAt_div_Gamma₂ (hGD.mul hGT) hDA hDb
    have hΓ₂ := analyticAt_div_Gamma₄ (((hGD.mul hGE).mul hGS).mul hGT')
      hA (analyticAt_const (v := b)) hQ hEC
    have h₁ : 0 < (E z + P z - A z - b - (E z - C z)).re := by
      rw [show E z + P z - A z - b - (E z - C z) = 1 + C z - D z by dsimp only [P]; ring]
      exact hCc z
    have h₂ : 0 < (Q z + R z - (D z - A z) - (D z - b) - S z).re := by
      rw [show Q z + R z - (D z - A z) - (D z - b) - S z = 1 + C z - D z by
        dsimp only [Q, R, S]; ring]
      exact hCc z
    have hF₁ := analyticAt_threeF2_parameters hA (analyticAt_const (v := b)) hEC hE hP hEz hPz h₁
    have hF₂ := analyticAt_threeF2_parameters hDA hDb hSa hQ hR hQz hRz h₂
    exact (hΓ₁.mul hF₁).add (hΓ₂.mul hF₂)
  have hUo : IsOpen U := isOpen_unit_connection_shift a b d e
  have hUc : Uᶜ.Countable := countable_unit_connection_exceptions a b d e
  have hUdense : Dense U := by
    simpa only [compl_compl] using hUc.dense_compl ℂ
  have hUpre : IsPreconnected U := by
    have h := hUc.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    simpa only [compl_compl] using h.isConnected.isPreconnected
  let W : Set ℂ := {z | 0 < (C z).re ∧ 0 < (E z - C z).re}
  have h1cont : Continuous (fun z => (C z).re) := by unfold C; fun_prop
  have h2cont : Continuous (fun z => (E z - C z).re) := by unfold E C; fun_prop
  have hWo : IsOpen W := (isOpen_lt continuous_const h1cont).inter
    (isOpen_lt continuous_const h2cont)
  have hWne : W.Nonempty := by
    let x := max (-c.re) (c.re - e.re) + 1
    refine ⟨(x : ℂ), ?_⟩
    change 0 < (C (x : ℂ)).re ∧ 0 < (E (x : ℂ) - C (x : ℂ)).re
    have h₁ := le_max_left (-c.re) (c.re - e.re)
    have h₂ := le_max_right (-c.re) (c.re - e.re)
    dsimp only [E, C]
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re]
    dsimp only [x]
    constructor <;> linarith only [h₁, h₂]
  obtain ⟨z, hzW, hzU⟩ := hUdense.inter_open_nonempty W hWo hWne
  have hNear : F =ᶠ[𝓝 z] G := by
    filter_upwards [hUo.mem_nhds hzU, hWo.mem_nhds hzW] with w hwU hwW
    exact threeFTwo_two_term_beta (A w) b (C w) (D w) (E w)
      hwU.1 (hS w) (hCc w) hwU.2 hwW.1 hwW.2
  have h0 : (0 : ℂ) ∈ U := by
    change LowerParametersRegular {D 0, E 0, P 0, Q 0, R 0} ∧ ∀ k : ℤ, T 0 ≠ (k : ℂ)
    simpa only [A, C, D, E, P, Q, R, T, mul_zero, add_zero] using ⟨hregular, hnonresonant⟩
  have h := hF.eqOn_of_preconnected_of_eventuallyEq hG hUpre hzU hNear h0
  simpa only [F, G, A, C, D, E, P, Q, R, S, T, add_zero, mul_zero] using h

/-- The balanced specialization of the two-term connection, after Gauss summation of
its first transformed series. Andrews–Askey–Roy, *Special Functions*,
Corollary 2.4.5, pp. 92–93. -/
theorem generalizedHypergeometric_threeFTwo_balanced_two_term (a b c d e : ℂ)
    (hbalance : d + e = a + b + c + 1)
    (hregular : LowerParametersRegular {d, e, c + 1, d + 1 - a - b})
    (hc : 0 < (1 + c - d).re) (hnonresonant : ∀ k : ℤ, d - a - b ≠ k) :
    generalizedHypergeometric {a, b, c} {d, e} 1 =
      Gamma d * Gamma (d - a - b) * Gamma e * Gamma (e - a - b) /
        (Gamma (d - a) * Gamma (d - b) * Gamma (e - a) * Gamma (e - b)) +
      Gamma d * Gamma e * Gamma (a + b - d) /
        (Gamma a * Gamma b * Gamma (c + 1) * Gamma (e - c)) *
          generalizedHypergeometric {d - a, d - b, 1} {c + 1, d + 1 - a - b} 1 := by
  let r : ℂ := 1 + a + b - d
  have hr (j : ℕ) (h : r = -(j : ℂ)) : False := by
    apply hnonresonant ((j : ℤ) + 1)
    push_cast
    dsimp only [r] at h
    linear_combination -h
  have hd : ∀ j : ℕ, d ≠ -(j : ℂ) := hregular d (by simp)
  have he : ∀ j : ℕ, e ≠ -(j : ℂ) := hregular e (by simp)
  have hec : e - c = r := by dsimp only [r]; linear_combination hbalance
  have hs : d + e - a - b - c = 1 := by linear_combination hbalance
  have hce : d + e - a - b = c + 1 := by linear_combination hbalance
  have hq : LowerParametersRegular {d, e, r, d + e - a - b, d + 1 - a - b} := by
    rw [hce, regularity_quintet_iff]
    exact ⟨hd, he, hr, hregular (c + 1) (by simp), hregular (d + 1 - a - b) (by simp)⟩
  have hE : 0 < (e - a - b).re := by
    rw [show e - a - b = 1 + c - d by linear_combination hbalance]
    exact hc
  have hreg : LowerParametersRegular {e, r} := by
    intro w hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hF := generalizedHypergeometric_one_hasSum (a := {a, b, r}) (by simp) hreg <| by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      add_re, sub_re] at hE ⊢
    linarith only [hE]
  have hCancel : generalizedHypergeometric {a, b, r} {e, r} 1 = ordinaryHypergeometric a b e 1 := by
    rw [← hF.tsum_eq, ordinaryHypergeometric_one_eq_tsum]
    refine tsum_congr fun n => ?_
    have hp := pochhammer_ne_zero_of_not_neg_nat hr n
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      gaussHypergeometricCoeff]
    field_simp [hp]
  have h := generalizedHypergeometric_threeFTwo_two_term a b c d e
    hq (by rw [hs]; norm_num) hc hnonresonant
  rw [hs, hec, hce, Gamma_one, mul_one, hCancel, gauss_summation he hE] at h
  rw [h, hec]
  ring

end DLMF.Hypergeometric
