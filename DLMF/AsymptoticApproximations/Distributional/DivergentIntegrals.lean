/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.Complex.SlitPlane

public import DLMF.AsymptoticApproximations.Distributional.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.Gamma.ComplexBinet
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMF.Gamma.BetaFunction.ParameterIntegrals
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Divergent integrals (DLMF §2.6(i))

Divergent integrals and the cube-root Stieltjes example.

## Main results

* `one_add_rpow_neg_third_hasSum`, `not_integrableOn_rpow_div_add`: the binomial expansion
  2.6.2 and the divergence of the termwise integrals 2.6.3.
* `integral_rpow_div_add_cpow`, `gamma_two_thirds_sub_mul_gamma`: the Beta integral 2.6.4 and
  its generalized value 2.6.5.
* `not_stieltjesCubeRootExample_naive`, `stieltjesCubeRootExample_expansion`: the failure of the
  naive expansion 2.6.6 and the correct expansion 2.6.7.

-/

public noncomputable section

open MeasureTheory Set Real Filter Asymptotics Finset
open scoped Topology Nat

namespace DLMF.AsymptoticApproximations

/-! ### §2.6(i) Divergent integrals -/

/-- DLMF 2.6.2: `(1+t)^{-1/3} = ∑_{s≥0} (-1/3 choose s) t^{-s-1/3}` for `t > 1`, with Mathlib's
generalized binomial coefficient `Ring.choose`. -/
@[dlmf 2.6.E2]
theorem one_add_rpow_neg_third_hasSum {t : ℝ} (ht : 1 < t) :
    HasSum (fun s : ℕ => Ring.choose (-(1 / 3) : ℝ) s * t ^ (-(s : ℝ) - 1 / 3))
      ((1 + t) ^ (-(1 / 3 : ℝ))) := by
  have ht0 : 0 < t := by linarith
  have hy : t⁻¹ ∈ Metric.eball (0 : ℝ) 1 := by
    have : ‖t⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]; exact inv_lt_one_of_one_lt₀ ht
    rw [Metric.mem_eball, edist_zero_right]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.2 this
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 3 : ℝ))).hasSum hy
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at h
  have h2 := h.mul_left (t ^ (-(1 / 3 : ℝ)))
  have e : t ^ (-(1 / 3 : ℝ)) * (1 + t⁻¹) ^ (-(1 / 3 : ℝ)) = (1 + t) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.mul_rpow ht0.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ ht0.ne',
      add_comm]
  rw [e] at h2
  refine h2.congr_fun fun s => ?_
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ht0.le,
    show -(s : ℝ) - 1 / 3 = -(1 / 3) + -(s : ℝ) by ring, Real.rpow_add ht0]
  ring

/-- DLMF 2.6.3: the termwise integrals `∫₀^∞ t^{-s-1/3}/(x+t) dt`, `s = 1, 2, …`, diverge
(here: the integrand is not integrable on `(0, ∞)`), for every `x > 0`. -/
@[dlmf 2.6.E3]
theorem not_integrableOn_rpow_div_add {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    ¬ IntegrableOn (fun t : ℝ => t ^ (-(s : ℝ) - 1 / 3) / (x + t)) (Ioi 0) := by
  intro h
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(s : ℝ) - 1 / 3) / (x + t))
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (h.mono_set Ioo_subset_Ioi_self)
  have hp := hi.mul_continuousOn
    ((continuous_const.add continuous_id : Continuous (fun t : ℝ => x + t)).continuousOn)
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-(s : ℝ) - 1 / 3)) volume 0 1 := by
    refine hp.congr_uIoo fun t ht => ?_
    rw [uIoo_of_le zero_le_one] at ht
    exact div_mul_cancel₀ _ (by linarith [ht.1] : x + t ≠ 0)
  have hcrit := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hpow)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  linarith

/-- DLMF 2.6.4: `∫₀^∞ t^{α-1}/(x+t)^{α+β} dt = Γ(α)Γ(β)/Γ(α+β) · x^{-β}` for `x > 0`,
`ℜα > 0`, `ℜβ > 0` (principal powers). -/
@[dlmf 2.6.E4]
theorem integral_rpow_div_add_cpow {x : ℝ} (hx : 0 < x) {α β : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α - 1) / ((x : ℂ) + t) ^ (α + β) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) / (x : ℂ) ^ β := by
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ => (t : ℂ) ^ (α - 1) / ((x : ℂ) + t) ^ (α + β)) 0 hx
  rw [mul_zero] at hsub
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      (((x * u : ℝ) : ℂ) ^ (α - 1) / ((x : ℂ) + ((x * u : ℝ) : ℂ)) ^ (α + β)) =
        ((x : ℂ) ^ (α - 1) / (x : ℂ) ^ (α + β)) *
          ((u : ℂ) ^ (α - 1) / (1 + (u : ℂ)) ^ (α + β)) := by
    intro u hu
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    rw [show (x : ℂ) + ((x * u : ℝ) : ℂ) = ((x : ℝ) : ℂ) * ((1 + u : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hu0,
      Complex.mul_cpow_ofReal_nonneg hx.le (by linarith)]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    DLMF.Gamma.beta_on_Ioi] at hsub
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ
  have hG : Complex.Gamma (α + β) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos; simp; linarith
  have e : (x : ℂ) ^ (α - 1) / (x : ℂ) ^ (α + β) = (x : ℂ)⁻¹ / (x : ℂ) ^ β := by
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have : (x : ℂ) ^ α ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx0]
    have : (x : ℂ) ^ β ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx0]
    field_simp
  rw [e] at hsub
  have hsub' : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (α - 1) / ((x : ℂ) + t) ^ (α + β) =
      (x : ℂ) * ((x : ℂ)⁻¹ / (x : ℂ) ^ β * Complex.betaIntegral α β) := by
    rw [hsub]; simp only [Complex.real_smul, Complex.ofReal_inv]; field_simp
  rw [hsub', hB]
  field_simp

/-- DLMF 2.6.5: the generalized value of `∫₀^∞ t^{-s-1/3}/(x+t) dt` obtained from the
right-hand side of 2.6.4 with `α = 2/3 - s`, `β = s + 1/3`:
`Γ(2/3 - s) Γ(s + 1/3)/Γ(1) · x^{-s-1/3} = (2π/√3) (-1)^s x^{-s-1/3}`, `s = 0, 1, 2, …`. -/
@[dlmf 2.6.E5]
theorem gamma_two_thirds_sub_mul_gamma (s : ℕ) {x : ℝ} :
    Real.Gamma (2 / 3 - s) * Real.Gamma (s + 1 / 3) / Real.Gamma 1 * x ^ (-(s : ℝ) - 1 / 3) =
      2 * π / √3 * (-1) ^ s * x ^ (-(s : ℝ) - 1 / 3) := by
  have h := Real.Gamma_mul_Gamma_one_sub ((s : ℝ) + 1 / 3)
  rw [show (1 : ℝ) - (s + 1 / 3) = 2 / 3 - s by ring] at h
  have hsin : Real.sin (π * (s + 1 / 3)) = (-1) ^ s * (√3 / 2) := by
    rw [show π * (s + 1 / 3) = π / 3 + s * π by ring, Real.sin_add_nat_mul_pi,
      Real.sin_pi_div_three]
  rw [mul_comm (Real.Gamma _), h, hsin, Real.Gamma_one, div_one]
  congr 1
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rcases neg_one_pow_eq_or ℝ s with h1 | h1 <;> rw [h1] <;> field_simp

/-- The value `∫₀^∞ t^{-1/3}/(t+x) dt = (2π/√3) x^{-1/3}` (2.6.4 with `α = 2/3`, `β = 1/3`). -/
private lemma integral_rpow_neg_third_div {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 3 : ℝ)) / (t + x) = 2 * π / √3 * x ^ (-(1 / 3 : ℝ)) := by
  have h := integral_rpow_div_add_cpow hx (α := (2 / 3 : ℝ)) (β := (1 / 3 : ℝ))
    (by norm_num) (by norm_num)
  have h5 := gamma_two_thirds_sub_mul_gamma 0 (x := x)
  simp only [CharP.cast_eq_zero, sub_zero, zero_add, neg_zero, zero_sub, pow_zero,
    mul_one] at h5
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hl : ∫ t in Ioi (0 : ℝ), (((t ^ (-(1 / 3 : ℝ)) / (t + x) : ℝ)) : ℂ) =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((2 / 3 : ℝ) : ℂ) - 1) /
        ((x : ℂ) + t) ^ (((2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [show ((2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num, Complex.cpow_one,
      show ((2 / 3 : ℝ) : ℂ) - 1 = ((-(1 / 3) : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow ht.le]
    push_cast; ring
  rw [hl, h, ← Complex.ofReal_cpow hx.le,
    show ((2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by push_cast; norm_num,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  have h' : 2 * π / √3 * x ^ (-(1 / 3 : ℝ)) =
      Real.Gamma (2 / 3) * Real.Gamma (1 / 3) / Real.Gamma 1 / x ^ (1 / 3 : ℝ) := by
    rw [← h5, Real.rpow_neg hx.le]; ring
  rw [h']; push_cast; ring

/-- The real form of `S(x)`. -/
private lemma stieltjesCubeRootExample_eq_ofReal (x : ℝ) :
    stieltjesCubeRootExample x =
      ((∫ t in Ioi (0 : ℝ), (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x) : ℝ) : ℂ) := by
  rw [stieltjesCubeRootExample, stieltjesTransform_eq, ← integral_complex_ofReal]
  push_cast; rfl

/-- `x (P(x) - S(x)) ≥ c/2` for `x ≥ 1`, where `P(x) = ∫ t^{-1/3}/(t+x)` and `c` is the
integral of `t^{-1/3} - (1+t)^{-1/3}` over `(0, 1)`. -/
private lemma half_le_mul_sub {x : ℝ} (hx : 1 ≤ x) :
    (1 / 2) * ∫ t in (0 : ℝ)..1, (t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ))) ≤
      x * ((∫ t in Ioi (0 : ℝ), t ^ (-(1 / 3 : ℝ)) / (t + x)) -
        ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x)) := by
  have hx0 : 0 < x := by linarith
  have hP := integral_rpow_neg_third_div hx0
  have hPi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 3 : ℝ)) / (t + x)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hP]; have := Real.rpow_pos_of_pos hx0 (-(1 / 3 : ℝ)); positivity
  have hle : ∀ t ∈ Ioi (0 : ℝ), (1 + t) ^ (-(1 / 3 : ℝ)) ≤ t ^ (-(1 / 3 : ℝ)) := fun t ht =>
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
  have hSi : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x)) (Ioi 0) := by
    refine Integrable.mono' hPi ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht' : (0 : ℝ) < t := ht
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.div ?_ (by fun_prop) (by linarith)
      exact (continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by simp only [Pi.add_apply, id]; linarith))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (hle t ht) (by linarith)
  set h : ℝ → ℝ := fun t => x * (t ^ (-(1 / 3 : ℝ)) / (t + x) - (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x))
  have hhi : IntegrableOn h (Ioi 0) := (hPi.sub hSi).const_mul x
  have hh0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ h t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have := hle t ht
    have : (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x) ≤ t ^ (-(1 / 3 : ℝ)) / (t + x) :=
      div_le_div_of_nonneg_right this (by linarith)
    exact mul_nonneg hx0.le (by linarith)
  have e1 : x * ((∫ t in Ioi (0 : ℝ), t ^ (-(1 / 3 : ℝ)) / (t + x)) -
        ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x)) = ∫ t in Ioi (0 : ℝ), h t := by
    rw [← integral_sub hPi hSi, ← integral_const_mul]
  rw [e1]
  have hgi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ)))
      volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub ?_
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by simp only [Pi.add_apply, id]; linarith [ht.1]))).continuousWithinAt
  have hgi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hgi
  calc (1 / 2) * ∫ t in (0 : ℝ)..1, (t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ)))
      = ∫ t in Ioc (0 : ℝ) 1, (1 / 2) * (t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ))) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, h t := by
        refine setIntegral_mono_on (hgi'.const_mul _) (hhi.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc fun t ht => ?_
        have hle' := hle t ht.1
        have hpos : 0 < t + x := by linarith [ht.1]
        simp only [h]
        rw [← sub_div, mul_div_assoc', le_div_iff₀ hpos]
        have : 0 ≤ t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ)) := by linarith
        nlinarith [ht.2]
    _ ≤ ∫ t in Ioi (0 : ℝ), h t :=
        setIntegral_mono_set hhi ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall hh0)) (Eventually.of_forall Ioc_subset_Ioi_self)

/-- The Beta moment of the shifted finite-interval part of the Stieltjes example. -/
private lemma integral_cubeRoot_moment (j : ℕ) :
    ∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) * (1 - t) ^ j =
      3 ^ (j + 1) * (j ! : ℝ) / prodThreeSubOne (j + 1) := by
  have h := Complex.betaIntegral_eval_nat_add_one_right (u := (2 / 3 : ℂ))
    (by norm_num [Complex.div_re]) j
  have he : Complex.betaIntegral (2 / 3) (j + 1) =
      ((∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) * (1 - t) ^ j : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h2 : (2 / 3 : ℂ) - 1 = ((-(1 / 3 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [add_sub_cancel_right, Complex.cpow_natCast, h2]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht.1.le, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [he] at h
  have hproducts : ∏ k ∈ range (j + 1), ((2 / 3 : ℂ) + k) =
      (prodThreeSubOne (j + 1) : ℂ) / 3 ^ (j + 1) := by
    have hprod : ∏ k ∈ range (j + 1), (3 * ((2 / 3 : ℂ) + k)) =
        (prodThreeSubOne (j + 1) : ℂ) := by
      rw [prodThreeSubOne, Complex.ofReal_prod]
      refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        push_cast
        ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
    rw [← hprod]
    apply eq_div_of_mul_eq (pow_ne_zero _ (by norm_num))
    ring
  rw [hproducts, div_div_eq_mul_div, mul_comm] at h
  exact_mod_cast h

/-- The infinite-interval contribution to the Stieltjes example has a binomial expansion. -/
private lemma isBigO_cubeRoot_infinite_sub (n : ℕ) :
    (fun x : ℝ => 2 * π / √3 * (x - 1) ^ (-(1 / 3 : ℝ)) -
        stieltjesCubeRootNaiveSum n x) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ) - 1 / 3)) := by
  have hs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := -(1 / 3 : ℝ))
  have ht : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have h := (hs.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n).comp_tendsto ht
  have h' := (h.mul (isBigO_refl (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) atTop)).const_mul_left
    (2 * π / √3)
  refine h'.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxInv : 0 < 1 + -x⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hx]
    have hxmul : (1 + -x⁻¹) * x = x - 1 := by
      rw [add_mul, one_mul, neg_mul, inv_mul_cancel₀ hx0.ne']
      ring
    have hsum : (binomialSeries ℝ (-(1 / 3 : ℝ))).partialSum n (-x⁻¹) *
        x ^ (-(1 / 3 : ℝ)) =
        ∑ k ∈ range n, (-1 : ℝ) ^ k * Ring.choose (-(1 / 3) : ℝ) k *
          x ^ (-(k : ℝ) - 1 / 3) := by
      simp only [FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
        List.prod_replicate, smul_eq_mul, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [neg_pow, inv_pow, ← Real.rpow_natCast x k, ← Real.rpow_neg hx0.le,
        show -(k : ℝ) - 1 / 3 = -(k : ℝ) + -(1 / 3) by ring, Real.rpow_add hx0]
      ring
    simp only [Function.comp_apply, zero_add, stieltjesCubeRootNaiveSum, sub_mul,
      ← Real.mul_rpow hxInv.le hx0.le, hxmul, hsum, mul_sub]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, norm_neg, norm_inv, Real.norm_of_nonneg hx.le]
    rw [inv_pow, ← Real.rpow_natCast x n, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    rw [show -(n : ℝ) + -(1 / 3) = -(n : ℝ) - 1 / 3 by ring]

/-- Translation by one splits off the finite-interval contribution. -/
private lemma stieltjesCubeRootExample_split {x : ℝ} (hx : 1 < x) :
    stieltjesCubeRootExample x =
      ((2 * π / √3 * (x - 1) ^ (-(1 / 3 : ℝ)) -
        ∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) / (t + (x - 1)) : ℝ) : ℂ) := by
  have hvalue := integral_rpow_neg_third_div (sub_pos.mpr hx)
  let F (t : ℝ) := t ^ (-(1 / 3 : ℝ)) / (t + (x - 1))
  have hF : IntegrableOn F (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hvalue]
    have := Real.rpow_pos_of_pos (sub_pos.mpr hx) (-(1 / 3 : ℝ))
    positivity
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ))
    (b := 1) hF (hF.mono_set (Ioi_subset_Ioi zero_le_one))
  have hsub := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ))
    |>.setIntegral_preimage_emb (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
      F (Ioi 1)
  have hset : (fun t : ℝ => t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hset] at hsub
  have heq : (fun t : ℝ => F (t + 1)) =
      fun t => (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x) := by
    funext t
    dsimp only [F]
    rw [add_comm t 1]
    congr 1
    ring
  rw [heq] at hsub
  rw [stieltjesCubeRootExample_eq_ofReal]
  apply congrArg Complex.ofReal
  rw [hsub]
  have he : ∫ t : ℝ in Ioi 0, F t = 2 * π / √3 * (x - 1) ^ (-(1 / 3 : ℝ)) := hvalue
  rw [← he, ← hsplit]
  dsimp only [F]
  ring

/-- The finite-interval contribution is the missing sum up to the geometric remainder. -/
private lemma cubeRoot_finite_sub_eq_integral {x : ℝ} (hx : 1 < x) (n : ℕ) :
    (∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) / (t + (x - 1))) -
        stieltjesCubeRootMissingSum n x =
      ∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) * (1 - t) ^ n / (x ^ n * (t + (x - 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  let w (t : ℝ) := t ^ (-(1 / 3 : ℝ))
  let a (j : ℕ) (t : ℝ) := w t * (1 - t) ^ j / x ^ (j + 1)
  let r (j : ℕ) (t : ℝ) := w t * (1 - t) ^ j / (x ^ j * (t + (x - 1)))
  have hw : IntervalIntegrable w volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have ha (j : ℕ) : IntervalIntegrable (a j) volume 0 1 := by
    simpa only [a, mul_div_assoc] using hw.mul_continuousOn
      (by fun_prop : ContinuousOn (fun t : ℝ => (1 - t) ^ j / x ^ (j + 1)) (Set.uIcc 0 1))
  have hr (j : ℕ) : IntervalIntegrable (r j) volume 0 1 := by
    simp only [r, mul_div_assoc]
    apply hw.mul_continuousOn
    have h₁ : Continuous (fun t : ℝ => (1 - t) ^ j) := by fun_prop
    have h₂ : Continuous (fun t : ℝ => x ^ j * (t + (x - 1))) := by fun_prop
    refine h₁.continuousOn.div h₂.continuousOn fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact mul_ne_zero (pow_ne_zero _ hx0.ne') (by linarith [ht.1])
  have step (j : ℕ) : (∫ t in 0..1, r j t) =
      (∫ t in 0..1, a j t) + ∫ t in 0..1, r (j + 1) t := by
    rw [← intervalIntegral.integral_add (ha j) (hr (j + 1))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hden : t + (x - 1) ≠ 0 := by linarith [ht.1]
    dsimp only [r, a]
    rw [pow_succ (1 - t), pow_succ x]
    field_simp [hx0.ne', hden]
    ring
  have hmoment (j : ℕ) : (∫ t in 0..1, a j t) =
      3 ^ (j + 1) * ((j + 1 - 1)! : ℝ) / prodThreeSubOne (j + 1) * x ^ (-((j + 1 : ℕ) : ℝ)) := by
    simp only [a, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_cubeRoot_moment, Real.rpow_neg hx0.le,
      Real.rpow_natCast, Nat.add_sub_cancel]
    rfl
  have hzero (t : ℝ) : r 0 t = w t / (t + (x - 1)) := by
    simp only [r, pow_zero, one_mul, mul_one]
  change (∫ t in 0..1, w t / (t + (x - 1))) - stieltjesCubeRootMissingSum n x =
    ∫ t in 0..1, r n t
  simp only [← hzero]
  induction n with
  | zero => simp [stieltjesCubeRootMissingSum]
  | succ j ih =>
    rw [stieltjesCubeRootMissingSum, sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
    rw [← stieltjesCubeRootMissingSum, ← sub_sub, ih, step j, hmoment, add_sub_cancel_left]

/-- The geometric remainder from the finite-interval integral decays at least as fast as
the binomial remainder. -/
private lemma isBigO_cubeRoot_finite_sub (n : ℕ) :
    (fun x : ℝ => (∫ t : ℝ in 0..1, t ^ (-(1 / 3 : ℝ)) / (t + (x - 1))) -
        stieltjesCubeRootMissingSum n x) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ) - 1 / 3)) := by
  let w (t : ℝ) := t ^ (-(1 / 3 : ℝ))
  have hw : IntervalIntegrable w volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine IsBigO.of_bound (2 * ∫ t : ℝ in 0..1, w t) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hC : 0 ≤ ∫ t : ℝ in 0..1, w t :=
    intervalIntegral.integral_nonneg zero_le_one fun _ ht => Real.rpow_nonneg ht.1 _
  rw [cubeRoot_finite_sub_eq_integral hx1]
  calc
    _ ≤ ∫ t : ℝ in 0..1, w t * (2 / x ^ (n + 1)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun t ht => ?_) (hw.mul_const _)
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hn : (1 - t) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht1) (by linarith)
      have hpos : 0 < t + (x - 1) := by linarith
      have hp : 0 < x ^ n := pow_pos hx0 _
      have hw0 : 0 ≤ w t := Real.rpow_nonneg ht0.le _
      rw [Real.norm_of_nonneg (div_nonneg
        (mul_nonneg hw0 (pow_nonneg (sub_nonneg.mpr ht1) _)) (by positivity)),
        mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hw0
      rw [div_le_div_iff₀ (mul_pos hp hpos) (pow_pos hx0 _), pow_succ x]
      have hh : x ^ n * x ≤ 2 * (x ^ n * (t + (x - 1))) := by
        have h := mul_le_mul_of_nonneg_left (show x ≤ 2 * (t + (x - 1)) by linarith) hp.le
        linarith
      exact (mul_le_of_le_one_left (mul_nonneg hp.le hx0.le) hn).trans hh
    _ = (2 * ∫ t : ℝ in 0..1, w t) * x ^ (-(n : ℝ) - 1) := by
      rw [intervalIntegral.integral_mul_const, show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_neg hx0.le, Real.rpow_natCast]
      ring
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)

/-- DLMF 2.6.7: the correct asymptotic expansion of `S(x)` as `x → +∞`,
`S(x) ∼ (2π/√3) ∑ (-1)^s (-1/3 choose s) x^{-s-1/3} - ∑_{s≥1} 3^s (s-1)!/(2·5⋯(3s-1)) x^{-s}`,
in the form: for every `n`, the remainder after the terms with `s < n` in the first sum and
`s ≤ n` in the second is `O(x^{-n-1/3})`. (DLMF also states validity for complex `x` with
`|ph x| ≤ π - δ`; the real case is formalized.) -/
@[dlmf 2.6.E7, dlmf 2.6.E1]
theorem stieltjesCubeRootExample_expansion (n : ℕ) :
    (fun x : ℝ => stieltjesCubeRootExample x -
        ((stieltjesCubeRootNaiveSum n x - stieltjesCubeRootMissingSum n x : ℝ) : ℂ))
      =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ) - 1 / 3)) := by
  obtain ⟨C, hC⟩ := ((isBigO_cubeRoot_infinite_sub n).sub
    (isBigO_cubeRoot_finite_sub n)).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with x hx h
  rw [stieltjesCubeRootExample_split hx, ← Complex.ofReal_sub, Complex.norm_real]
  convert h using 2
  ring

/-- DLMF 2.6.6 is incorrect: the formal termwise expansion
`S(x) ∼ (2π/√3) ∑ (-1)^s (-1/3 choose s) x^{-s-1/3}` does not hold; already with two terms
the remainder is not `O(x^{-4/3})` (the missing term `-(3/2) x^{-1}` of 2.6.7 dominates). -/
@[dlmf 2.6.E6]
theorem not_stieltjesCubeRootExample_naive :
    ¬ (fun x : ℝ => stieltjesCubeRootExample x - ((stieltjesCubeRootNaiveSum 2 x : ℝ) : ℂ))
      =O[atTop] (fun x : ℝ => x ^ (-(1 : ℝ) - 1 / 3)) := by
  intro hO
  set c : ℝ := ∫ t in (0 : ℝ)..1, (t ^ (-(1 / 3 : ℝ)) - (1 + t) ^ (-(1 / 3 : ℝ)))
  have hc : 0 < c := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
    · refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub ?_
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by simp only [Pi.add_apply, id]; linarith [ht.1]))).continuousWithinAt
    · have := Real.rpow_lt_rpow_of_neg ht.1 (by linarith : t < 1 + t)
        (by norm_num : (-(1 / 3 : ℝ)) < 0)
      linarith
  obtain ⟨C, hC⟩ := hO.bound
  have hlim : Tendsto (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  set K : ℝ := 2 * π / √3 * (1 / 3) + |C|
  have hev := (hlim.const_mul K).eventually (gt_mem_nhds (show K * 0 < c / 2 by
    rw [mul_zero]; positivity))
  obtain ⟨x, hx, hxK, hx1⟩ := (hC.and (hev.and (eventually_ge_atTop 1))).exists
  have hx0 : 0 < x := by linarith
  have hkey := half_le_mul_sub hx1
  rw [integral_rpow_neg_third_div hx0] at hkey
  set Sr := ∫ t in Ioi (0 : ℝ), (1 + t) ^ (-(1 / 3 : ℝ)) / (t + x)
  rw [stieltjesCubeRootExample_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hx
  have hN : stieltjesCubeRootNaiveSum 2 x =
      2 * π / √3 * (x ^ (-(1 / 3 : ℝ)) + 1 / 3 * x ^ (-(1 : ℝ) - 1 / 3)) := by
    simp [stieltjesCubeRootNaiveSum, Finset.sum_range_succ]
  have hpow : x * x ^ (-(1 : ℝ) - 1 / 3) = x ^ (-(1 / 3 : ℝ)) := by
    rw [show -(1 : ℝ) - 1 / 3 = -1 + -(1 / 3) by norm_num, Real.rpow_add hx0, Real.rpow_neg_one,
      ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
  rw [hN] at hx
  have hxp : 0 < x ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hb : x * |Sr - 2 * π / √3 * (x ^ (-(1 / 3 : ℝ)) + 1 / 3 * x ^ (-(1 : ℝ) - 1 / 3))| ≤
      |C| * x ^ (-(1 / 3 : ℝ)) := by
    have h1 := hx.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_pos_of_pos hx0 (-(1 : ℝ) - 1 / 3)).le)
    calc _ ≤ x * (|C| * x ^ (-(1 : ℝ) - 1 / 3)) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = |C| * x ^ (-(1 / 3 : ℝ)) := by rw [← hpow]; ring
  have hab := neg_abs_le (Sr - 2 * π / √3 * (x ^ (-(1 / 3 : ℝ)) + 1 / 3 * x ^ (-(1 : ℝ) - 1 / 3)))
  have : c / 2 ≤ K * x ^ (-(1 / 3 : ℝ)) := by
    have e : x * (2 * π / √3 * x ^ (-(1 / 3 : ℝ)) - Sr) =
        -(2 * π / √3 * (1 / 3) * (x * x ^ (-(1 : ℝ) - 1 / 3))) -
        x * (Sr - 2 * π / √3 * (x ^ (-(1 / 3 : ℝ)) + 1 / 3 * x ^ (-(1 : ℝ) - 1 / 3))) := by ring
    rw [hpow] at e
    have hm := mul_le_mul_of_nonneg_left hab hx0.le
    have hpi : 0 < 2 * π / √3 * (1 / 3) * x ^ (-(1 / 3 : ℝ)) := by positivity
    have hK : |C| * x ^ (-(1 / 3 : ℝ)) ≤ K * x ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by
        have : 0 < 2 * π / √3 * (1 / 3) := by positivity
        simp only [K]; linarith) hxp.le
    linarith
  linarith

end DLMF.AsymptoticApproximations
