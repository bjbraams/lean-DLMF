/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.TwoTermConnections
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Continuation
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.GeneralizedHypergeometric.Transformations
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.GeneralizedHypergeometric.GHATools
import DLMF.Hypergeometric.TerminatingSummations
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import DLMF.Gamma.Pochhammer
import DLMF.GeneralizedHypergeometric.BetaTransforms
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.Hypergeometric.QuadraticConnections

/-!
# Hypergeometric transformation generators and beta transforms

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), §8.5,
(8.32)–(8.45), synopses RL-8.16/18/19/21/23/24. Germ identities use
ordinary globally regular lower parameters. Singular simultaneous terminating
specializations require separate limits, not arbitrary finite truncation.

## Main results

* `eventuallyEq_quadratic_contiguous_threeF2`: Contiguous quadratic generator 9,
  Rao–Lakshminarayanan (8.32), RL-8.16
* `eventuallyEq_quadratic_veryWellPoised_fourF3`: Contiguous quadratic generator 11,
  Rao–Lakshminarayanan (8.36), RL-8.18
* `eventuallyEq_andrews_stanton_fourF3`: Andrews–Stanton generator 12, Rao–Lakshminarayanan (8.38),
  RL-8.19
* `eventuallyEq_cubic_threeF2_squared_argument`: Cubic generator 14, Rao–Lakshminarayanan second
  (8.40), RL-8.21
* `generalizedHypergeometric_threeF2_connection_sum`
* `generalizedHypergeometric_half_argument_even_odd`: Beta transform of the even–odd generator,
  Rao–Lakshminarayanan second (8.45), RL-8.24
-/

public noncomputable section
open Complex Filter
open scoped Topology Real Nat
namespace DLMF.Hypergeometric

/-- The coefficients of the `₃F₂` in RL (8.32) are the first differences of those of
`₂F₁(2a, 2a + 1 - b; b)`. -/
private theorem quadraticContiguous_coeff (a b : ℂ) (hreg : LowerParametersRegular {b, a - 1 / 2})
    (n : ℕ) :
    generalizedHypergeometricCoeff {2 * a - 1, a + 1 / 2, 2 * a - b} {a - 1 / 2, b} n =
      gaussHypergeometricCoeff (2 * a) (2 * a + 1 - b) b n -
        (if n = 0 then 0 else gaussHypergeometricCoeff (2 * a) (2 * a + 1 - b) b (n - 1)) := by
  have hb := pochhammerProduct_ne_zero hreg
  simp only [pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at hb
  rcases n with _ | m
  · simp [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct, pochhammer]
  · have h1 := hb (m + 1)
    have hbm : pochhammer b m ≠ 0 := by
      have := hb m; exact left_ne_zero_of_mul this
    have hbm1 : b + m ≠ 0 := by
      have := left_ne_zero_of_mul h1; rw [pochhammer_succ] at this; exact right_ne_zero_of_mul this
    have ha0 : a - 1 / 2 ≠ 0 := by
      have := right_ne_zero_of_mul h1; rw [pochhammer_succ_left] at this
      exact left_ne_zero_of_mul this
    have ham : pochhammer (a + 1 / 2) m ≠ 0 := by
      have := right_ne_zero_of_mul h1; rw [pochhammer_succ_left] at this
      rw [show a - 1 / 2 + 1 = a + 1 / 2 by ring] at this
      exact right_ne_zero_of_mul this
    simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [pochhammer_succ_left (2 * a - 1), pochhammer_succ_left (2 * a - b),
      pochhammer_succ_left (a - 1 / 2), pochhammer_succ (a + 1 / 2), pochhammer_succ (2 * a),
      pochhammer_succ (2 * a + 1 - b), pochhammer_succ b, Nat.factorial_succ,
      show 2 * a - 1 + 1 = 2 * a by ring, show 2 * a - b + 1 = 2 * a + 1 - b by ring,
      show a - 1 / 2 + 1 = a + 1 / 2 by ring]
    have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [Nat.cast_mul, Nat.cast_succ]
    generalize pochhammer (2 * a) m = P at *
    generalize pochhammer (2 * a + 1 - b) m = Q at *
    generalize pochhammer (a + 1 / 2) m = R at *
    generalize pochhammer b m = S at *
    generalize (m ! : ℂ) = F at *
    have ha1 : 2 * a - 1 ≠ 0 := fun h => ha0 (by linear_combination h / 2)
    field_simp
    ring

/-- The `₃F₂` of RL (8.32) is `(1 - u) ₂F₁(2a, 2a + 1 - b; b; u)` on the unit disk. -/
private theorem quadraticContiguous_threeF2_eq (a b : ℂ)
    (hreg : LowerParametersRegular {b, a - 1 / 2}) {u : ℂ}
    (hu : ‖u‖ < 1) :
    generalizedHypergeometric {2 * a - 1, a + 1 / 2, 2 * a - b} {a - 1 / 2, b} u =
      (1 - u) * ₂F₁ (2 * a) (2 * a + 1 - b) b u := by
  have h3 := generalizedHypergeometric_hasSum_disk (a := {2 * a - 1, a + 1 / 2, 2 * a - b})
    (b := {a - 1 / 2, b}) (by simp) (by rwa [Multiset.pair_comm]) hu
  have h2 := (hasFPowerSeriesOnBall_ordinaryHypergeometric (2 * a) (2 * a + 1 - b) b).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hu)
  set f := fun n => gaussHypergeometricCoeff (2 * a) (2 * a + 1 - b) b n
  have hshift : HasSum (fun n => if n = 0 then 0 else f (n - 1) * u ^ n)
      (u * ₂F₁ (2 * a) (2 * a + 1 - b) b u) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ite_true, sub_zero, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    convert h2.mul_left u using 2 with n
    rw [pow_succ]
    ring
  rw [show (1 - u) * ₂F₁ (2 * a) (2 * a + 1 - b) b u =
    ₂F₁ (2 * a) (2 * a + 1 - b) b u - u * ₂F₁ (2 * a) (2 * a + 1 - b) b u by ring]
  refine h3.unique ((h2.sub hshift).congr_fun fun n => ?_)
  rw [quadraticContiguous_coeff a b hreg n]
  split_ifs <;> ring

/-- A complex number within distance one of `1` has positive real part. -/
private theorem re_pos_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1) : 0 < z.re := by
  have h := abs_re_le_norm (z - 1)
  rw [sub_re, one_re] at h
  linarith [neg_abs_le (z.re - 1)]

/-- A complex number within distance one of `1` has argument in `(-π/2, π/2)`. -/
private theorem abs_arg_lt_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1) : |z.arg| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_pos_of_norm_sub_one_lt hz))

/-- The power factor of RL (8.32): `(1 + 4t/(1 - t)²)^(-a) = (1 - t)^(2a) (1 + t)^(-2a)` for
small `t`. -/
private theorem quadraticContiguous_cpow (a t : ℂ) (ht : ‖t‖ < 1 / 4) :
    (1 - -4 * t / (1 - t) ^ 2) ^ (-a) = (1 - t) ^ (2 * a) * (1 + t) ^ (-(2 * a)) := by
  have hn1 : ‖(1 - t) - 1‖ < 1 := by rw [sub_sub_cancel_left, norm_neg]; linarith
  have hp1 : ‖(1 + t) - 1‖ < 1 := by rw [add_sub_cancel_left]; linarith
  have hm : 1 - t ≠ 0 := fun h => by
    have := re_pos_of_norm_sub_one_lt hn1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hp : 1 + t ≠ 0 := fun h => by
    have := re_pos_of_norm_sub_one_lt hp1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hnorm1 : 3 / 4 < ‖1 - t‖ := by
    have := norm_sub_norm_le (1 : ℂ) t; rw [norm_one] at this; linarith
  have hinv : ‖(1 - t)⁻¹ - 1‖ < 1 := by
    rw [show (1 - t)⁻¹ - 1 = t / (1 - t) by field_simp; ring, norm_div,
      div_lt_one (by linarith)]
    linarith
  have hq : ‖(1 + t) * (1 - t)⁻¹ - 1‖ < 1 := by
    rw [show (1 + t) * (1 - t)⁻¹ - 1 = 2 * t / (1 - t) by field_simp; ring, norm_div,
      div_lt_one (by linarith), norm_mul, Complex.norm_two]
    linarith
  have hsum {x y : ℂ} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
      x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := abs_lt.mp (abs_arg_lt_of_norm_sub_one_lt hx)
    have h2 := abs_lt.mp (abs_arg_lt_of_norm_sub_one_lt hy)
    constructor <;> linarith
  have hargm : (1 - t).arg ≠ Real.pi := by
    have := abs_lt.mp (abs_arg_lt_of_norm_sub_one_lt hn1)
    linarith [Real.pi_pos]
  rw [show 1 - -4 * t / (1 - t) ^ 2 = ((1 + t) * (1 - t)⁻¹) * ((1 + t) * (1 - t)⁻¹) by
      field_simp; ring,
    mul_cpow (hsum hq hq), mul_cpow (hsum hp1 hinv), inv_cpow _ _ hargm, cpow_neg (1 - t) a,
    inv_inv, show 2 * a = a + a by ring, show -(a + a) = -a + -a by ring, cpow_add _ _ hm,
    cpow_add _ _ hp]
  ring

/-- Contiguous quadratic generator 9, Rao–Lakshminarayanan (8.32), RL-8.16. -/
theorem eventuallyEq_quadratic_contiguous_threeF2 (a b : ℂ)
    (hreg : LowerParametersRegular {b, a - 1 / 2}) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (1 + t) * ordinaryHypergeometric a (a + 1 / 2) b (-4 * t / (1 - t) ^ 2) =
        (1 - t) ^ (2 * a) * generalizedHypergeometric
          {2 * a - 1, a + 1 / 2, 2 * a - b} {a - 1 / 2, b} (-t) := by
  have hcont : ContinuousAt (fun t : ℂ => -4 * t / (1 - t) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  have hw : Tendsto (fun t : ℂ => ‖-4 * t / (1 - t) ^ 2‖) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero, one_pow, zero_div, norm_zero] using hcont.norm.tendsto
  have hv : Tendsto (fun t : ℂ => ‖-4 * -t / (1 - -t) ^ 2‖) (𝓝 0) (𝓝 0) := by
    exact hw.comp (continuous_neg.tendsto' 0 0 neg_zero)
  have hb : ∀ k : ℕ, b ≠ -(k : ℂ) := hreg b (by simp)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4),
    hw.eventually (gt_mem_nhds zero_lt_one), hv.eventually (gt_mem_nhds zero_lt_one)]
    with t ht hwt hvt
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hm : 1 - t ≠ 0 := fun h => by
    rw [show t = 1 by linear_combination -h, norm_one] at ht; norm_num at ht
  have hp : 1 + t ≠ 0 := fun h => by
    rw [show t = -1 by linear_combination h, norm_neg, norm_one] at ht; norm_num at ht
  have hwv : -4 * t / (1 - t) ^ 2 / (-4 * t / (1 - t) ^ 2 - 1) = -4 * -t / (1 - -t) ^ 2 := by
    have hm2 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 hm
    have hp2 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hp
    rw [show -4 * t / (1 - t) ^ 2 - 1 = -(1 + t) ^ 2 / (1 - t) ^ 2 by field_simp; ring,
      sub_neg_eq_add, div_div_div_cancel_right₀ hm2, div_eq_div_iff (neg_ne_zero.mpr hp2) hp2]
    ring
  have hpf := pfaff_transformation_of_ne_neg_nat (a := a) (b := a + 1 / 2) hb hwt
    (by rwa [hwv])
  have hwp := quadratic_well_poised_minus (a := 2 * a) (b := 2 * a + 1 - b) (z := -t)
    (by rw [show 2 * a - (2 * a + 1 - b) + 1 = b by ring]; exact hb)
    (by rw [norm_neg]; linarith) hvt
  rw [show 2 * a - (2 * a + 1 - b) + 1 = b by ring, show 2 * a / 2 = a by ring,
    show a - (2 * a + 1 - b) + 1 / 2 = b - (a + 1 / 2) by ring] at hwp
  rw [quadraticContiguous_threeF2_eq a b hreg (by rw [norm_neg]; linarith), hwp, hpf, hwv,
    quadraticContiguous_cpow a t ht, sub_neg_eq_add]
  ring

/-- For `p ≤ q + 1` and regular lower parameters, `pFq` is its series on the unit disk. -/
private theorem hasFPowerSeriesOnBall_generalizedHypergeometric (A L : Multiset ℂ)
    (h : A.card ≤ L.card + 1)
    (hL : LowerParametersRegular L) :
    HasFPowerSeriesOnBall (generalizedHypergeometric A L)
      (FormalMultilinearSeries.ofScalars ℂ (generalizedHypergeometricCoeff A L)) 0 1 := by
  have hr : (1 : ENNReal) ≤ (Complex.regularizedHGFunSeries A L).radius := by
    by_cases hc : A.card ≤ L.card
    · rw [Complex.radius_regularizedHGFunSeries_eq_top hc]; exact le_top
    · exact Complex.radius_regularizedHGFunSeries_ge_one (by omega)
  have hs := (((Complex.regularizedHGFunSeries A L).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos hr)).mono one_pos hr).const_smul (c := gammaProduct L)
  rw [generalizedScalarSeries_eq_gamma_smul hL]
  refine hs.congr fun z hz => ?_
  have hz' : ‖z‖ < 1 := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm] at hz
    exact_mod_cast ENNReal.coe_lt_coe.mp hz
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [generalizedHypergeometric, regularizedGeneralizedHypergeometric_eq_series hz']
  rfl

/-- Splitting one upper parameter off a series coefficient. -/
private theorem generalizedHypergeometricCoeff_cons (x : ℂ) (A L : Multiset ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff (x ::ₘ A) L n =
      pochhammer x n * generalizedHypergeometricCoeff A L n := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  ring

/-- Splitting one lower parameter off a series coefficient. -/
private theorem generalizedHypergeometricCoeff_cons_lower (x : ℂ) (A L : Multiset ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff A (x ::ₘ L) n =
      generalizedHypergeometricCoeff A L n / pochhammer x n := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  rw [div_div]
  ring

/-- Raising one upper parameter `u` by one: `F(u + 1) = F(u) + (z/u) F'(u)` on the unit disk. -/
private theorem generalizedHypergeometric_upper_shift (A L : Multiset ℂ)
    (h : A.card + 1 ≤ L.card + 1)
    (hL : LowerParametersRegular L) {u : ℂ} (hu : u ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedHypergeometric ((u + 1) ::ₘ A) L z =
      generalizedHypergeometric (u ::ₘ A) L z +
        z / u * deriv (generalizedHypergeometric (u ::ₘ A) L) z := by
  have hP := hasFPowerSeriesOnBall_generalizedHypergeometric (u ::ₘ A) L (by simpa using h) hL
  have h1 := hP.hasSum_mul_pow (mem_eball_one_of_norm_lt_one hz)
  have h2 := (hP.hasSum_z_mul_deriv (mem_eball_one_of_norm_lt_one hz)).div_const u
  have h3 := generalizedHypergeometric_hasSum_disk (a := (u + 1) ::ₘ A) (by simpa using h) hL hz
  rw [show z / u * deriv (generalizedHypergeometric (u ::ₘ A) L) z =
    z * deriv (generalizedHypergeometric (u ::ₘ A) L) z / u by ring]
  refine h3.unique ((h1.add h2).congr_fun fun n => ?_)
  rw [generalizedHypergeometricCoeff_cons, generalizedHypergeometricCoeff_cons]
  have hp := pochhammer_succ_left_mul u n
  field_simp
  linear_combination generalizedHypergeometricCoeff A L n * z ^ n * hp

/-- The very-well-poised factor `(u + 1)ₖ/(u)ₖ` acts as `1 + (z/u) d/dz` on the unit disk. -/
private theorem generalizedHypergeometric_veryWellPoised_shift (A L : Multiset ℂ)
    (h : A.card ≤ L.card + 1)
    (hL : LowerParametersRegular L) {u : ℂ} (hu : ∀ n : ℕ, u ≠ -n) {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedHypergeometric ((u + 1) ::ₘ A) (u ::ₘ L) z =
      generalizedHypergeometric A L z +
        z / u * deriv (generalizedHypergeometric A L) z := by
  have hu0 : u ≠ 0 := by simpa using hu 0
  have hL' : LowerParametersRegular (u ::ₘ L) := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact hL x hx
  have hP := hasFPowerSeriesOnBall_generalizedHypergeometric A L h hL
  have h1 := hP.hasSum_mul_pow (mem_eball_one_of_norm_lt_one hz)
  have h2 := (hP.hasSum_z_mul_deriv (mem_eball_one_of_norm_lt_one hz)).div_const u
  have h3 := generalizedHypergeometric_hasSum_disk (a := (u + 1) ::ₘ A) (b := u ::ₘ L)
    (by simpa using h) hL' hz
  rw [show z / u * deriv (generalizedHypergeometric A L) z =
    z * deriv (generalizedHypergeometric A L) z / u by ring]
  refine h3.unique ((h1.add h2).congr_fun fun n => ?_)
  rw [generalizedHypergeometricCoeff_cons, generalizedHypergeometricCoeff_cons_lower]
  have hp := pochhammer_succ_left_mul u n
  have hn := pochhammer_ne_zero_of_not_neg_nat hu n
  field_simp
  linear_combination generalizedHypergeometricCoeff A L n * z ^ n * hp

/-- The disk of radius `1/10` lies in the domain of the quadratic transformation 16.6.1. -/
private theorem mem_generalizedQuadraticDomain_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1 / 10) :
    z ∈ generalizedQuadraticDomain := by
  have hsub : Metric.ball (0 : ℂ) (1 / 10) ⊆ {z : ℂ | z ∈ cutPlane ∧ 1 - z ∈ Complex.slitPlane ∧
      -4 * z / (1 - z) ^ 2 ∈ cutPlane} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1 : 9 / 10 < ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
    refine ⟨mem_cutPlane_of_norm_lt_one (by linarith), ?_, mem_cutPlane_of_norm_lt_one ?_⟩
    · refine mem_slitPlane_iff.mpr (Or.inl ?_)
      have := abs_re_le_norm w
      rw [sub_re, one_re]
      linarith [le_abs_self w.re]
    · rw [norm_div, norm_mul, norm_pow, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num,
        div_lt_one (by positivity)]
      nlinarith
  exact (convex_ball (0 : ℂ) (1 / 10)).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self (by norm_num)) hsub (by simpa using hz)

/-- The derivative of the quadratic argument `-4t/(1 - t)²`. -/
private theorem hasDerivAt_quadraticArgument {t : ℂ} (hm : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℂ => -4 * s / (1 - s) ^ 2) (-4 * (1 + t) / (1 - t) ^ 3) t := by
  have h := ((hasDerivAt_id t).const_mul (-4)).div (((hasDerivAt_id t).const_sub 1).pow 2)
    (pow_ne_zero 2 hm)
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of `(1 - t)^(-a) H(-4t/(1 - t)²)` near zero. -/
private theorem deriv_quadraticArgument_mul (F H : ℂ → ℂ) (a t : ℂ) (ht : ‖t‖ < 1 / 10)
    (hQ : ∀ s : ℂ, ‖s‖ < 1 / 10 → F s = (1 - s) ^ (-a) * H (-4 * s / (1 - s) ^ 2))
    (hH : DifferentiableAt ℂ H (-4 * t / (1 - t) ^ 2)) :
    deriv F t = (-a) * (1 - t) ^ (-a - 1) * (-1) * H (-4 * t / (1 - t) ^ 2) +
      (1 - t) ^ (-a) * (deriv H (-4 * t / (1 - t) ^ 2) * (-4 * (1 + t) / (1 - t) ^ 3)) := by
  have hm : 1 - t ≠ 0 := fun h => by
    rw [show t = 1 by linear_combination -h, norm_one] at ht; norm_num at ht
  set w := -4 * t / (1 - t) ^ 2
  set W' := -4 * (1 + t) / (1 - t) ^ 3
  have hwd : HasDerivAt (fun s : ℂ => -4 * s / (1 - s) ^ 2) W' t := hasDerivAt_quadraticArgument hm
  have hHd : HasDerivAt H (deriv H w) w := hH.hasDerivAt
  have hslit : 1 - t ∈ Complex.slitPlane := by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := abs_re_le_norm t
    rw [sub_re, one_re]
    linarith [le_abs_self t.re]
  have hcd : HasDerivAt (fun s : ℂ => (1 - s) ^ (-a)) ((-a) * (1 - t) ^ (-a - 1) * (-1)) t :=
    ((hasDerivAt_id t).const_sub 1).cpow_const hslit
  have hGd := hcd.mul (hHd.comp t hwd)
  refine (hGd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Metric.isOpen_ball.mem_nhds (show t ∈ Metric.ball (0 : ℂ) (1 / 10) by
    rwa [Metric.mem_ball, dist_zero_right])] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  exact hQ s hs

/-- The final algebraic identity in RL (8.36). -/
private theorem quadraticVeryWellPoised_algebra (a t Hw Dw : ℂ) (ha : a ≠ 0) (hm : 1 - t ≠ 0) :
    (1 + t) * (Hw + -4 * t / (1 - t) ^ 2 / (a / 2) * Dw) =
      (1 - t) ^ (a + 1) * ((1 - t) ^ (-a) * Hw + t / (a / 2) *
        ((-a) * (1 - t) ^ (-a - 1) * (-1) * Hw +
          (1 - t) ^ (-a) * (Dw * (-4 * (1 + t) / (1 - t) ^ 3)))) := by
  have hZX : (1 - t) ^ (a + 1) * (1 - t) ^ (-a) = 1 - t := by
    rw [← cpow_add _ _ hm, show a + 1 + -a = 1 by ring, cpow_one]
  have hZY : (1 - t) ^ (a + 1) * (1 - t) ^ (-a - 1) = 1 := by
    rw [← cpow_add _ _ hm, show a + 1 + (-a - 1) = 0 by ring, cpow_zero]
  have hwW : (1 + t) * (-4 * t / (1 - t) ^ 2) = t * (1 - t) * (-4 * (1 + t) / (1 - t) ^ 3) := by
    field_simp
  have hda : t / (a / 2) * a = 2 * t := by field_simp
  linear_combination (-Hw - t / (a / 2) * Dw * (-4 * (1 + t) / (1 - t) ^ 3)) * hZX -
    t / (a / 2) * a * Hw * hZY + Dw / (a / 2) * hwW - Hw * hda

/-- Contiguous quadratic generator 11, Rao–Lakshminarayanan (8.36), RL-8.18. -/
theorem eventuallyEq_quadratic_veryWellPoised_fourF3 (a b c : ℂ)
    (hreg : LowerParametersRegular {a / 2, b, c}) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (1 + t) * generalizedHypergeometric {(a + 1) / 2, 1 + a / 2, -a + b + c - 1}
          {b, c} (-4 * t / (1 - t) ^ 2) =
        (1 - t) ^ (a + 1) * generalizedHypergeometric
          {a, 1 + a / 2, 1 + a - b, 1 + a - c} {a / 2, b, c} t := by
  have hbc : LowerParametersRegular {b, c} := fun x hx => hreg x (by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx ⊢
    tauto)
  have ha2 : ∀ n : ℕ, a / 2 ≠ -n := hreg (a / 2) (by simp)
  have ha0 : a ≠ 0 := fun h => ha2 0 (by simp [h])
  set e := -a + b + c - 1 with he
  set F := generalizedHypergeometric {a, 1 + a - b, 1 + a - c} {b, c} with hF
  set H := generalizedHypergeometric {e, a / 2, (a + 1) / 2} {b, c} with hH
  have hQ : ∀ z : ℂ, ‖z‖ < 1 / 10 → F z = (1 - z) ^ (-a) * H (-4 * z / (1 - z) ^ 2) := by
    intro z hz
    have q := generalizedHypergeometric_quadratic_transformation a (1 + a - b) (1 + a - c)
      (by rw [show a - (1 + a - b) + 1 = b by ring, show a - (1 + a - c) + 1 = c by ring]
          exact hbc) (mem_generalizedQuadraticDomain_of_norm_lt hz)
    rwa [show a - (1 + a - b) + 1 = b by ring, show a - (1 + a - c) + 1 = c by ring,
      show a - (1 + a - b) - (1 + a - c) + 1 = e by rw [he]; ring] at q
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hm : 1 - t ≠ 0 := fun h => by
    rw [show t = 1 by linear_combination -h, norm_one] at ht; norm_num at ht
  have hwn : ‖-4 * t / (1 - t) ^ 2‖ < 1 := by
    have h1t : 9 / 10 < ‖1 - t‖ := by
      have := norm_sub_norm_le (1 : ℂ) t; rw [norm_one] at this; linarith
    rw [norm_div, norm_mul, norm_pow, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num,
      div_lt_one (by positivity)]
    nlinarith
  have hHd : DifferentiableAt ℂ H (-4 * t / (1 - t) ^ 2) :=
    (hasFPowerSeriesOnBall_generalizedHypergeometric _ _ (by simp) hbc).differentiableOn
      |>.differentiableAt
      (Metric.isOpen_eball.mem_nhds (mem_eball_one_of_norm_lt_one hwn))
  have hV := generalizedHypergeometric_veryWellPoised_shift {a, 1 + a - b, 1 + a - c} {b, c}
    (by simp) hbc ha2
    (show ‖t‖ < 1 by linarith)
  have hK := generalizedHypergeometric_upper_shift {(a + 1) / 2, e} {b, c} (by simp) hbc
    (u := a / 2) (by
    intro h; exact ha0 (by linear_combination 2 * h)) hwn
  have hVm : ({a, 1 + a / 2, 1 + a - b, 1 + a - c} : Multiset ℂ) =
      (a / 2 + 1) ::ₘ {a, 1 + a - b, 1 + a - c} := by
    rw [show 1 + a / 2 = a / 2 + 1 by ring]
    exact Multiset.cons_swap _ _ _
  have hKm : ({(a + 1) / 2, 1 + a / 2, e} : Multiset ℂ) = (a / 2 + 1) ::ₘ {(a + 1) / 2, e} := by
    rw [show 1 + a / 2 = a / 2 + 1 by ring]
    exact Multiset.cons_swap _ _ _
  have hHm : ({e, a / 2, (a + 1) / 2} : Multiset ℂ) = (a / 2) ::ₘ {(a + 1) / 2, e} := by
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.cons_swap]
    congr 1
    exact Multiset.cons_swap _ _ _
  rw [hVm, Multiset.insert_eq_cons (a / 2) ({b, c} : Multiset ℂ), hV, hKm, hK, ← hHm,
    deriv_quadraticArgument_mul F H a t ht hQ hHd, ← hF, ← hH, hQ t ht]
  exact quadraticVeryWellPoised_algebra a t _ _ ha0 hm

/-- Andrews–Stanton generator 12, Rao–Lakshminarayanan (8.38), RL-8.19. -/
theorem eventuallyEq_andrews_stanton_fourF3 (a b : ℂ)
    (hreg : LowerParametersRegular {b + 3 / 2, 1 + a - b, (a + 1) / 3,
      2 + 2 * b, 1 + 2 * a - 2 * b, 2 * (1 + a) / 3}) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (1 - t / 2) * generalizedHypergeometric
          {1 + a, a - 2 * b, 1 - a + 2 * b, (a + 4) / 3}
          {b + 3 / 2, 1 + a - b, (a + 1) / 3} (-t ^ 2 / (4 * (1 - t))) =
        (1 - 2 * t) * (1 - t) ^ (1 + a) * generalizedHypergeometric
          {1 + a, 1 + b, a - b + 1 / 2, (5 + 2 * a) / 3}
          {2 + 2 * b, 1 + 2 * a - 2 * b, 2 * (1 + a) / 3} (4 * t * (1 - t)) := by
  sorry

/-- Uniform duplication: `(2x)_n = 2^n (x)_{n - ⌊n/2⌋} (x + 1/2)_{⌊n/2⌋}`. -/
private theorem CubicSquared.pochhammer_two_mul (x : ℂ) (n : ℕ) :
    pochhammer (2 * x) n = 2 ^ n * pochhammer x (n - n / 2) * pochhammer (x + 1 / 2) (n / 2) := by
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [pochhammer_two_mul_two_mul, show 2 * M - 2 * M / 2 = M by omega,
      show 2 * M / 2 = M by omega, pow_mul]
    norm_num
  · rw [show 2 * M + 1 - (2 * M + 1) / 2 = M + 1 by omega, show (2 * M + 1) / 2 = M by omega,
      pochhammer_succ, pochhammer_two_mul_two_mul, pochhammer_succ, pow_succ, pow_mul]
    push_cast; ring

/-- `4^k (-M)_k (V)_k (n - 2k)! = n!` for `2k ≤ n`, `M = ⌊n/2⌋`, `V = 1/2 + M - n`. -/
private theorem CubicSquared.four_pow_mul_pochhammer {n k : ℕ} (hk : 2 * k ≤ n) :
    4 ^ k * pochhammer (-((n / 2 : ℕ) : ℂ)) k * pochhammer (1 / 2 + ((n / 2 : ℕ) : ℂ) - n) k *
      ((n - 2 * k)! : ℂ) = n ! := by
  have hdup := pochhammer_two_mul_two_mul (-(n : ℂ) / 2) k
  rw [show 2 * (-(n : ℂ) / 2) = -(n : ℂ) by ring, DLMF.Gamma.pochhammer_neg_nat_eq,
    ite_eq_left hk, pow_mul] at hdup
  have hf : ((n - 2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * M / 2 = M by omega]
    push_cast at hdup ⊢
    rw [show (1 / 2 + (M : ℂ) - 2 * M) = -(M : ℂ) + 1 / 2 by ring]
    rw [div_eq_iff hf, show -(2 * (M : ℂ)) / 2 = -(M : ℂ) by ring] at hdup
    simp only [neg_one_sq, one_pow, one_mul] at hdup
    linear_combination -hdup
  · rw [show (2 * M + 1) / 2 = M by omega]
    push_cast at hdup ⊢
    rw [show -(2 * (M : ℂ) + 1) / 2 = 1 / 2 + M - (2 * M + 1) by ring,
      show 1 / 2 + (M : ℂ) - (2 * M + 1) + 1 / 2 = -(M : ℂ) by ring] at hdup
    rw [div_eq_iff hf] at hdup
    simp only [neg_one_sq, one_pow, one_mul] at hdup
    linear_combination -hdup


/-- Triplication for the rising factorial. -/
private theorem CubicSquared.pochhammer_three_mul_index (a : ℂ) (k : ℕ) :
    pochhammer (3 * a) (3 * k) = 27 ^ k * pochhammer a k *
      pochhammer (a + 1 / 3) k * pochhammer (a + 2 / 3) k := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
      pochhammer_succ, pochhammer_succ, pochhammer_succ, ih,
      pochhammer_succ a, pochhammer_succ (a + 1 / 3), pochhammer_succ (a + 2 / 3), pow_succ]
    push_cast
    ring

/-- The `k`-th term of the coefficient sum of the squared-argument cubic transformation is a
term of a balanced terminating `₃F₂(1)`. -/
private theorem CubicSquared.term_eq (a b : ℂ) {n k : ℕ} (hk : 2 * k ≤ n)
    (hb : pochhammer b k ≠ 0) (he : pochhammer (3 * a - b + 3 / 2) k ≠ 0) :
    generalizedHypergeometricCoeff {a, a + 1 / 3, a + 2 / 3} {b, 3 * a - b + 3 / 2} k *
        (27 / 4 : ℂ) ^ k * (pochhammer (3 * a + 3 * (k : ℂ)) (n - 2 * k) / (n - 2 * k)!) =
      pochhammer (3 * a) n / n ! * (pochhammer (3 * a + n) k *
        pochhammer (1 / 2 + ((n / 2 : ℕ) : ℂ) - n) k * pochhammer (-((n / 2 : ℕ) : ℂ)) k /
        (pochhammer b k * pochhammer (3 * a - b + 3 / 2) k * k !)) := by
  have h4 := CubicSquared.four_pow_mul_pochhammer hk
  have hprod : 27 ^ k * pochhammer a k * pochhammer (a + 1 / 3) k * pochhammer (a + 2 / 3) k *
      pochhammer (3 * a + 3 * (k : ℂ)) (n - 2 * k) = pochhammer (3 * a) n *
        pochhammer (3 * a + n) k := by
    rw [← CubicSquared.pochhammer_three_mul_index,
      show 3 * a + 3 * (k : ℂ) = 3 * a + ((3 * k : ℕ) : ℂ) by push_cast; ring,
      ← pochhammer_add, ← pochhammer_add, show 3 * k + (n - 2 * k) = n + k by omega]
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk : ((n - 2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hPV : pochhammer (-((n / 2 : ℕ) : ℂ)) k * pochhammer (1 / 2 + ((n / 2 : ℕ) : ℂ) - n) k ≠
      0 := by
    intro h0; apply hn; rw [← h4]; linear_combination (4 ^ k * ((n - 2 * k)! : ℂ)) * h0
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  rw [← h4, div_pow]
  generalize pochhammer (-((n / 2 : ℕ) : ℂ)) k = P at hPV ⊢
  generalize pochhammer (1 / 2 + ((n / 2 : ℕ) : ℂ) - n) k = Q at hPV ⊢
  generalize pochhammer a k = A₁ at hprod ⊢
  generalize pochhammer (a + 1 / 3) k = A₂ at hprod ⊢
  generalize pochhammer (a + 2 / 3) k = A₃ at hprod ⊢
  generalize pochhammer (3 * a + 3 * (k : ℂ)) (n - 2 * k) = A₄ at hprod ⊢
  generalize pochhammer (3 * a) n = A₅ at hprod ⊢
  generalize pochhammer (3 * a + n) k = A₆ at hprod ⊢
  generalize pochhammer b k = B₁ at hb ⊢
  generalize pochhammer (3 * a - b + 3 / 2) k = B₂ at he ⊢
  have hP := left_ne_zero_of_mul hPV
  have hQ := right_ne_zero_of_mul hPV
  field_simp
  linear_combination hprod


open Finset in
/-- The coefficient identity of the squared-argument cubic transformation: after triplication
and duplication it is the balanced Pfaff–Saalschütz sum. -/
private theorem CubicSquared.sum_coefficients (a b : ℂ)
    (hreg : LowerParametersRegular {b, 3 * a - b + 3 / 2, 2 * b - 1, 2 + 6 * a - 2 * b})
    (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1),
      generalizedHypergeometricCoeff {a, a + 1 / 3, a + 2 / 3} {b, 3 * a - b + 3 / 2} k *
        (27 / 4 : ℂ) ^ k * (pochhammer (3 * a + 3 * (k : ℂ)) (n - 2 * k) / (n - 2 * k)!) =
      generalizedHypergeometricCoeff {3 * a, b - 1 / 2, 1 + 3 * a - b}
        {2 * b - 1, 2 + 6 * a - 2 * b} n * 4 ^ n := by
  set M := n / 2
  set e := 3 * a - b + 3 / 2 with he_def
  have hMn : M ≤ n := Nat.div_le_self n 2
  have hb (k : ℕ) : pochhammer b k ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (hreg b (by simp)) k
  have he (k : ℕ) : pochhammer e k ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (hreg e (by simp [e])) k
  have hb2 : pochhammer (2 * b - 1) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (hreg (2 * b - 1) (by simp)) n
  have he2 : pochhammer (2 + 6 * a - 2 * b) n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (hreg (2 + 6 * a - 2 * b) (by simp)) n
  have hshift : 1 + (3 * a + n) + (1 / 2 + (M : ℂ) - n) - b - M = e := by
    rw [he_def]; ring
  have hps := pfaff_saalschutz_of_finite_regular M (3 * a + n) (1 / 2 + (M : ℂ) - n) b
    (fun k _ => hb k) (fun k _ => hshift ▸ he k)
  rw [hshift] at hps
  have hterm : ∀ k ∈ range (M + 1),
      generalizedHypergeometricCoeff {a, a + 1 / 3, a + 2 / 3} {b, 3 * a - b + 3 / 2} k *
        (27 / 4 : ℂ) ^ k * (pochhammer (3 * a + 3 * (k : ℂ)) (n - 2 * k) / (n - 2 * k)!) =
      pochhammer (3 * a) n / n ! * (pochhammer (3 * a + n) k *
        pochhammer (1 / 2 + (M : ℂ) - n) k * pochhammer (-(M : ℂ)) k /
        (pochhammer b k * pochhammer e k * k !)) := fun k hk =>
    CubicSquared.term_eq a b (by have := mem_range.mp hk; omega) (hb k) (he k)
  rw [sum_congr rfl hterm, ← mul_sum, hps]
  -- the Saalschütz value
  have hcast : ((n - M : ℕ) : ℂ) = n - M := Nat.cast_sub hMn
  have hR1 : pochhammer (b - (3 * a + n) - (1 / 2 + (M : ℂ) - n)) M =
      (-1) ^ M * pochhammer e M := by
    rw [← pochhammer_reflect]; congr 1; rw [he_def]; ring
  have hR2 : pochhammer (b - (3 * a + n)) M =
      (-1) ^ M * pochhammer (1 + 3 * a - b + ((n - M : ℕ) : ℂ)) M := by
    rw [← pochhammer_reflect]; congr 1; rw [hcast]; ring
  have hR3 : b - (1 / 2 + (M : ℂ) - n) = b - 1 / 2 + ((n - M : ℕ) : ℂ) := by rw [hcast]; ring
  have hD1 := CubicSquared.pochhammer_two_mul (b - 1 / 2) n
  rw [show 2 * (b - 1 / 2) = 2 * b - 1 by ring, show b - 1 / 2 + 1 / 2 = b by ring] at hD1
  have hD2 := CubicSquared.pochhammer_two_mul (1 + 3 * a - b) n
  rw [show 2 * (1 + 3 * a - b) = 2 + 6 * a - 2 * b by ring,
    show 1 + 3 * a - b + 1 / 2 = e by rw [he_def]; ring] at hD2
  have hS1 : pochhammer (b - 1 / 2) n = pochhammer (b - 1 / 2) (n - M) *
      pochhammer (b - 1 / 2 + ((n - M : ℕ) : ℂ)) M := by
    rw [← pochhammer_add, Nat.sub_add_cancel hMn]
  have hS2 : pochhammer (1 + 3 * a - b) n = pochhammer (1 + 3 * a - b) (n - M) *
      pochhammer (1 + 3 * a - b + ((n - M : ℕ) : ℂ)) M := by
    rw [← pochhammer_add, Nat.sub_add_cancel hMn]
  have hX1 : pochhammer (b - 1 / 2) (n - M) ≠ 0 := by
    intro h0; apply hb2; rw [hD1, h0]; ring
  have hX2 : pochhammer (1 + 3 * a - b) (n - M) ≠ 0 := by
    intro h0; apply he2; rw [hD2, h0]; ring
  rw [hR1, hR2, hR3]
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  rw [hD1, hD2, hS1, hS2]
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hbM := hb M
  have heM := he M
  generalize pochhammer (b - 1 / 2) (n - M) = X₁ at hX1 ⊢
  generalize pochhammer (1 + 3 * a - b) (n - M) = X₂ at hX2 ⊢
  generalize pochhammer b M = Y₁ at hbM ⊢
  generalize pochhammer e M = Y₂ at heM ⊢
  generalize pochhammer (b - 1 / 2 + ((n - M : ℕ) : ℂ)) M = Z₁
  generalize pochhammer (1 + 3 * a - b + ((n - M : ℕ) : ℂ)) M = Z₂
  generalize pochhammer (3 * a) n = W
  have hs : ((-1 : ℂ) ^ M) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (4 : ℂ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h4]
  field_simp


open Finset in
/-- Expanding a hypergeometric series after the argument change `κz²/(1-z)^m` and
multiplication by `(1-z)^(-a)` gives a double series grouped by total degree. -/
private theorem CubicSquared.hasSum_shifted (a κ : ℂ) (m : ℕ) (A B : Multiset ℂ)
    (hAB : A.card ≤ B.card + 1) (hB : LowerParametersRegular B) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) (hscale : ‖κ‖ * 2 ^ m * ‖z‖ ^ 2 < 1)
    (hbinomial : 2 * (1 + ‖a‖) * ‖z‖ < 1) :
    HasSum (fun n : ℕ => (∑ k ∈ range (n / 2 + 1),
      generalizedHypergeometricCoeff A B k * κ ^ k *
        (pochhammer (a + m * (k : ℂ)) (n - 2 * k) / (n - 2 * k)!)) * z ^ n)
      ((1 - z) ^ (-a) * generalizedHypergeometric A B (κ * z ^ 2 / (1 - z) ^ m)) := by
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hrs : ‖z‖ < 1 := hz.trans (by norm_num)
  have hd : (1 : ℝ) - r ≤ ‖1 - z‖ := by
    simpa only [r, norm_one] using norm_sub_norm_le (1 : ℂ) z
  have hs : 0 < ‖(1 : ℂ) - z‖ := by linarith
  have hs₀ : 1 - z ≠ 0 := norm_pos_iff.mp hs
  set t := κ * z ^ 2 / (1 - z) ^ m with ht_def
  have ht : ‖t‖ < 1 := by
    have hi : ‖(1 : ℂ) - z‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hs).2 (by linarith)
    rw [show ‖t‖ = ‖κ‖ * r ^ 2 * (‖(1 : ℂ) - z‖⁻¹) ^ m by
      rw [ht_def, norm_div, norm_mul, norm_pow, norm_pow, div_eq_mul_inv, inv_pow]]
    calc
      _ ≤ ‖κ‖ * r ^ 2 * 2 ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hi _) (by positivity)
      _ = ‖κ‖ * 2 ^ m * r ^ 2 := by ring
      _ < 1 := hscale
  set D := generalizedHypergeometricCoeff A B
  let F : ℕ × ℕ → ℂ := fun kj =>
    D kj.1 * κ ^ kj.1 *
      (pochhammer (a + m * (kj.1 : ℂ)) kj.2 / kj.2.factorial) * z ^ (2 * kj.1 + kj.2)
  have hD : Summable (fun k : ℕ => ‖D k‖ * (‖κ‖ * 2 ^ m * r ^ 2) ^ k) := by
    have hpos : 0 ≤ ‖κ‖ * 2 ^ m * r ^ 2 := by positivity
    have hh : ‖((‖κ‖ * 2 ^ m * r ^ 2 : ℝ) : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hpos]
    have h := (generalizedHypergeometric_hasSum_disk hAB hB hh).summable.norm
    simpa only [D, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos] using h
  have hgeom₀ : 0 ≤ 2 * (1 + ‖a‖) * r := by positivity
  have hmajor :=
    hD.mul_of_nonneg (summable_geometric_of_lt_one hgeom₀ hbinomial)
      (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) k))
      (fun j => pow_nonneg hgeom₀ j)
  have hF : Summable F := by
    refine hmajor.of_norm_bounded fun ⟨k, j⟩ => ?_
    have hP := norm_pochhammer_add_div_factorial_le a (m * k) j
    push_cast [Nat.cast_mul] at hP
    have hchoose : (((m * k + j).choose (m * k) : ℕ) : ℝ) ≤ 2 ^ (m * k + j) := by
      exact_mod_cast Nat.choose_le_two_pow (m * k + j) (m * k)
    calc
      _ = ‖D k‖ * ‖κ‖ ^ k *
          ‖pochhammer (a + m * (k : ℂ)) j / j.factorial‖ * r ^ (2 * k + j) := by
        simp [F, r, norm_pow]
      _ ≤ ‖D k‖ * ‖κ‖ ^ k * ((1 + ‖a‖) ^ j * 2 ^ (m * k + j)) * r ^ (2 * k + j) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hP.trans (mul_le_mul_of_nonneg_left hchoose (by positivity))) (by positivity))
          (pow_nonneg hr _)
      _ = _ := by
        simp only [pow_add, pow_mul, mul_pow]
        ring
  have hrow (k : ℕ) : HasSum (fun j => F (k, j))
      ((1 - z) ^ (-a) * (D k * t ^ k)) := by
    have h := (hasSum_pochhammer_div_factorial (β := a + m * (k : ℂ)) hrs).mul_left
      (D k * κ ^ k * z ^ (2 * k))
    convert h using 1
    · funext j
      simp only [F, pow_add]
      ring
    · have hpow : (1 - z) ^ ((m : ℂ) * (k : ℂ)) = ((1 - z) ^ m) ^ k := by
        rw [← Nat.cast_mul, cpow_natCast, pow_mul]
      rw [neg_add, cpow_add _ _ hs₀, cpow_neg _ ((m : ℂ) * (k : ℂ)), hpow]
      simp only [ht_def, mul_pow, div_eq_mul_inv, pow_mul]
      ring
  have hright := (generalizedHypergeometric_hasSum_disk hAB hB ht).mul_left ((1 - z) ^ (-a))
  have hR := hF.hasSum.prod_fiberwise hrow
  rw [← hR.unique hright]
  let G : ℕ × ℕ → ℂ := fun nk => if 2 * nk.2 ≤ nk.1 then F (nk.2, nk.1 - 2 * nk.2) else 0
  let e : ℕ × ℕ → ℕ × ℕ := fun kj => (2 * kj.1 + kj.2, kj.1)
  have he : Function.Injective e := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ h
    simp only [e, Prod.mk.injEq] at h
    ext <;> omega
  have hGe : G ∘ e = F := by
    funext ⟨k, j⟩
    simp only [Function.comp_apply, G, e]
    rw [ite_eq_left (by omega), show 2 * k + j - 2 * k = j by omega]
  have hG : HasSum G (∑' v, F v) := by
    refine (he.hasSum_iff fun ⟨n, k⟩ hnk => ?_).mp (hGe ▸ hF.hasSum)
    simp only [G]
    rw [ite_eq_right]
    intro h2
    exact hnk ⟨(k, n - 2 * k), by simp only [e]; ext <;> simp; omega⟩
  refine hG.prod_fiberwise fun n => ?_
  have hfin : HasSum (fun k => G (n, k)) (∑ k ∈ range (n / 2 + 1), G (n, k)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      simp only [G]
      rw [ite_eq_right]
      intro h2; exact hk (mem_range.mpr (by omega))
  convert hfin using 1
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkn : 2 * k ≤ n := by have := mem_range.mp hk; omega
  simp only [G, F, ite_eq_left hkn, show 2 * k + (n - 2 * k) = n by omega]

/-- Cubic generator 14, Rao–Lakshminarayanan second (8.40), RL-8.21. -/
theorem eventuallyEq_cubic_threeF2_squared_argument (a b : ℂ)
    (hreg : LowerParametersRegular {b, 3 * a - b + 3 / 2, 2 * b - 1, 2 + 6 * a - 2 * b}) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (1 - t) ^ (-3 * a) * generalizedHypergeometric {a, a + 1 / 3, a + 2 / 3}
          {b, 3 * a - b + 3 / 2} (27 * t ^ 2 / (4 * (1 - t) ^ 3)) =
        generalizedHypergeometric {3 * a, b - 1 / 2, 1 + 3 * a - b}
          {2 * b - 1, 2 + 6 * a - 2 * b} (4 * t) := by
  have hr : 0 < min (1 / 8 : ℝ) (2 * (1 + ‖3 * a‖))⁻¹ := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  have hB : LowerParametersRegular {b, 3 * a - b + 3 / 2} := fun x hx =>
    hreg x (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx ⊢; tauto)
  have hB' : LowerParametersRegular {2 * b - 1, 2 + 6 * a - 2 * b} := fun x hx =>
    hreg x (by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx ⊢; tauto)
  have hn0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hs : ‖(27 / 4 : ℂ)‖ * 2 ^ (3 : ℕ) * ‖t‖ ^ 2 < 1 := by
    norm_num [norm_div]
    nlinarith
  have hbin : 2 * (1 + ‖3 * a‖) * ‖t‖ < 1 := by
    have h : ‖t‖ < 1 / (2 * (1 + ‖3 * a‖)) := by simpa only [one_div] using h₂
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h
  have hR := CubicSquared.hasSum_shifted (3 * a) (27 / 4) 3 {a, a + 1 / 3, a + 2 / 3}
    {b, 3 * a - b + 3 / 2} (by simp) hB (h₁.trans (by norm_num)) hs hbin
  simp_rw [Nat.cast_ofNat, CubicSquared.sum_coefficients a b hreg] at hR
  have hL := generalizedHypergeometric_hasSum_disk (a := {3 * a, b - 1 / 2, 1 + 3 * a - b})
    (by simp) hB' (z := 4 * t) (by rw [norm_mul]; norm_num; linarith)
  have harg : (27 / 4 : ℂ) * t ^ 2 / (1 - t) ^ 3 = 27 * t ^ 2 / (4 * (1 - t) ^ 3) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [harg, show -(3 * a) = -3 * a by ring] at hR
  refine hR.unique (hL.congr_fun fun n => ?_)
  rw [mul_pow]; ring

/-- Beta transform of the connection generator, Rao–Lakshminarayanan first (8.45), RL-8.23:
for `d - a - b` not an integer, `0 < re (d + e - a - b - c)`, `0 < re (1 + c - d)` and regular
lower parameters,
`₃F₂(a, b, c; d, e; 1) = Γ(d) Γ(d - a - b)/(Γ(d - a) Γ(d - b)) ₃F₂(a, b, e - c; 1 + a + b - d, e; 1)
+ Γ(a + b - d) Γ(d) Γ(e) Γ(d + e - a - b - c)/(Γ(a) Γ(b) Γ(e - c) Γ(d + e - a - b))
₃F₂(d - a, d - b, d + e - a - b - c; 1 + d - a - b, d + e - a - b; 1)`.
All three unit-argument series have positive excess. It is the two-term connection
`generalizedHypergeometric_threeFTwo_two_term` (AAR Theorem 2.4.4) with the lower parameters
listed in another order. -/
theorem generalizedHypergeometric_threeF2_connection_sum (a b c d e : ℂ)
    (hreg : LowerParametersRegular {d, e, 1 + a + b - d, 1 + d - a - b,
      d + e - a - b})
    (hdiff : ∀ n : ℤ, d - a - b ≠ n)
    (hex : 0 < (d + e - a - b - c).re) (hex' : 0 < (1 + c - d).re) :
    generalizedHypergeometric {a, b, c} {d, e} 1 =
      Gamma d * Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b)) *
        generalizedHypergeometric {a, b, e - c} {1 + a + b - d, e} 1 +
      Gamma (a + b - d) * Gamma d * Gamma e * Gamma (d + e - a - b - c) /
        (Gamma a * Gamma b * Gamma (e - c) * Gamma (d + e - a - b)) *
        generalizedHypergeometric {d - a, d - b, d + e - a - b - c}
          {1 + d - a - b, d + e - a - b} 1 := by
  have e1 : d + 1 - a - b = 1 + d - a - b := by ring
  have h := generalizedHypergeometric_threeFTwo_two_term a b c d e
    (by rw [e1, Multiset.pair_comm (d + e - a - b)]; exact hreg) hex hex' hdiff
  rw [e1] at h
  rw [h, Multiset.pair_comm e, Multiset.pair_comm (d + e - a - b)]
  ring

section HalfArgument

open MeasureTheory Set

/-- The beta weight written as a set integral over `(0, 1)`. -/
private theorem HalfArgument.value_eq_integral (d e : ℂ) (f : ℝ → ℂ) :
    BetaTransform.value d e f = Gamma e / (Gamma d * Gamma (e - d)) *
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * f t := by
  rw [BetaTransform.value_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- On `(0, 1)` the norm of the complex beta weight times a monomial is the real beta weight
with the real parts of the exponents. -/
private theorem HalfArgument.norm_weight {d e : ℂ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (k l : ℕ) :
    ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) * ((t : ℂ) ^ k * (1 - t : ℂ) ^ l)‖ =
      (t : ℂ) ^ ((d.re : ℂ) - 1) * (1 - t : ℂ) ^ ((e.re : ℂ) - d.re - 1) *
        ((t : ℂ) ^ k * (1 - t : ℂ) ^ l) := by
  have h1 : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  rw [h1, show (d.re : ℂ) - 1 = ((d.re - 1 : ℝ) : ℂ) by push_cast; ring,
    show (e.re : ℂ) - d.re - 1 = ((e.re - d.re - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ht.1.le, ← ofReal_cpow ht1.le]
  simp only [norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos ht.1,
    norm_cpow_eq_rpow_re_of_pos ht1, norm_real, Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg ht1.le, sub_re, one_re]
  push_cast
  ring

/-- Termwise beta transform of a series of monomials `t^(k n) (1-t)^(l n)`, under summability of
the beta moments taken with the real parts of the parameters. -/
private theorem HalfArgument.hasSum_value_tsum {d e : ℂ} (hd : 0 < d.re)
    (hed : 0 < (e - d).re)
    (h : ℕ → ℂ) (k l : ℕ → ℕ)
    (hs : Summable fun n => ‖h n‖ * ‖pochhammer (d.re : ℂ) (k n) *
      pochhammer ((e.re : ℂ) - d.re) (l n) / pochhammer (e.re : ℂ) (k n + l n)‖) :
    HasSum (fun n => h n * (pochhammer d (k n) * pochhammer (e - d) (l n) /
        pochhammer e (k n + l n)))
      (BetaTransform.value d e fun t => ∑' n, h n * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℂ, F = fun (n : ℕ) (t : ℝ) => h n * ((t : ℂ) ^ (d - 1) *
      (1 - t : ℂ) ^ (e - d - 1) * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))) := ⟨_, rfl⟩
  have hdr : 0 < ((d.re : ℂ)).re := by simpa using hd
  have hedr : 0 < ((e.re : ℂ) - d.re).re := by simpa using hed
  have hK : Gamma e / (Gamma d * Gamma (e - d)) ≠ 0 := by
    have he : 0 < e.re := by rw [sub_re] at hed; linarith
    exact div_ne_zero (Gamma_ne_zero_of_re_pos he)
      (mul_ne_zero (Gamma_ne_zero_of_re_pos hd) (Gamma_ne_zero_of_re_pos hed))
  have hKr : Gamma (e.re : ℂ) / (Gamma (d.re : ℂ) * Gamma ((e.re : ℂ) - d.re)) ≠ 0 := by
    have he : 0 < ((e.re : ℂ)).re := by simp; rw [sub_re] at hed; linarith
    exact div_ne_zero (Gamma_ne_zero_of_re_pos he)
      (mul_ne_zero (Gamma_ne_zero_of_re_pos hdr) (Gamma_ne_zero_of_re_pos hedr))
  have hWi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1))
      (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent hd hed)
  have hFi (n : ℕ) : Integrable (F n) (volume.restrict (Ioo 0 1)) := by
    have hMc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n)) (Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    rw [hF]
    exact (hWi.mul_continuousOn_of_subset hMc measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self).const_mul (h n)
  have hint (n : ℕ) : ∫ t in Ioo (0 : ℝ) 1, F n t = h n * ((pochhammer d (k n) *
      pochhammer (e - d) (l n) / pochhammer e (k n + l n)) /
        (Gamma e / (Gamma d * Gamma (e - d)))) := by
    have hv := BetaTransform.value_monomial_mul_one_sub hd hed (k n) (l n)
    rw [HalfArgument.value_eq_integral] at hv
    rw [← hv, mul_div_cancel_left₀ _ hK, hF, integral_const_mul]
  have hintr (n : ℕ) : ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ = ‖h n‖ * ‖pochhammer (d.re : ℂ) (k n) *
      pochhammer ((e.re : ℂ) - d.re) (l n) / pochhammer (e.re : ℂ) (k n + l n)‖ /
        ‖Gamma (e.re : ℂ) / (Gamma (d.re : ℂ) * Gamma ((e.re : ℂ) - d.re))‖ := by
    have hv := BetaTransform.value_monomial_mul_one_sub hdr hedr (k n) (l n)
    rw [HalfArgument.value_eq_integral] at hv
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) ^ ((d.re : ℂ) - 1) *
        (1 - t : ℂ) ^ ((e.re : ℂ) - d.re - 1) * ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n)) =
        ((‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
          ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ : ℝ) : ℂ) := fun t ht => by
      rw [HalfArgument.norm_weight ht]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_complex_ofReal] at hv
    have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
        ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
    calc ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ = ‖h n‖ * ∫ t in Ioo (0 : ℝ) 1,
          ‖(t : ℂ) ^ (d - 1) * (1 - t : ℂ) ^ (e - d - 1) *
            ((t : ℂ) ^ (k n) * (1 - t : ℂ) ^ (l n))‖ := by
          rw [← integral_const_mul, hF]; simp only [norm_mul]
      _ = _ := by
          rw [← hv, norm_mul, norm_real, Real.norm_of_nonneg hnn]
          have := norm_ne_zero_iff.mpr hKr
          field_simp
  have hsum : Summable fun n => ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ := by
    simp only [hintr]
    exact hs.div_const _
  have hval : BetaTransform.value d e (fun t => ∑' n, h n * ((t : ℂ) ^ (k n) *
      (1 - t : ℂ) ^ (l n))) =
      Gamma e / (Gamma d * Gamma (e - d)) * ∑' n, ∫ t in Ioo (0 : ℝ) 1, F n t := by
    rw [HalfArgument.value_eq_integral, integral_tsum_of_summable_integral_norm hFi hsum]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [← tsum_mul_left, hF]
    refine tsum_congr fun n => ?_
    ring
  have hsI : Summable fun n => ∫ t in Ioo (0 : ℝ) 1, F n t :=
    Summable.of_norm_bounded hsum fun n => norm_integral_le_integral_norm _
  rw [hval]
  convert (hsI.hasSum.mul_left (Gamma e / (Gamma d * Gamma (e - d)))) using 1
  funext n
  rw [hint]
  generalize Gamma e / (Gamma d * Gamma (e - d)) = K at hK ⊢
  field_simp

/-- Two functions that agree on `(0, 1)` have the same beta transform. -/
private theorem HalfArgument.value_congr {d e : ℂ} {f g : ℝ → ℂ}
    (hfg : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) :
    BetaTransform.value d e f = BetaTransform.value d e g := by
  rw [HalfArgument.value_eq_integral, HalfArgument.value_eq_integral]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hfg t ht]

/-- Positive excess makes the unit-argument coefficient series absolutely summable, terminating
or not. -/
private theorem HalfArgument.summable_norm_coeff {A B : Multiset ℂ} (h : A.card = B.card + 1)
    (hB : LowerParametersRegular B) (hex : 0 < (parameterExcess A B).re) :
    Summable fun n => ‖generalizedHypergeometricCoeff A B n‖ := by
  by_cases ha : IsTerminating A
  · exact (generalizedHypergeometricCoeff_summable_of_terminates ha).norm
  · have := (generalizedHypergeometric_unit_absolute_iff h hB ha (z := 1) (by simp)).mpr hex
    simpa [HypergeometricSeriesAbsolutelyConverges] using this

/-- The coefficient series converges absolutely in the open unit disk. -/
private theorem HalfArgument.summable_norm_coeff_mul_pow {A B : Multiset ℂ}
    (h : A.card ≤ B.card + 1) (hB : LowerParametersRegular B) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => ‖generalizedHypergeometricCoeff A B n * w ^ n‖) :=
  (generalizedHypergeometric_hasSum_disk h hB
    (z := ((‖w‖ : ℝ) : ℂ)) (by simpa using hw)).summable.norm.congr fun n => by
      simp [norm_pow]

/-- Duplication `(x)_{2k} = 4^k (x/2)_k ((x+1)/2)_k`. -/
private theorem HalfArgument.pochhammer_two_mul (x : ℂ) (k : ℕ) :
    pochhammer x (2 * k) = 4 ^ k * pochhammer (x / 2) k * pochhammer ((x + 1) / 2) k := by
  have h := pochhammer_two_mul_two_mul (x / 2) k
  rwa [show 2 * (x / 2) = x by ring, show x / 2 + 1 / 2 = (x + 1) / 2 by ring] at h

/-- Duplication `(x)_{2k+1} = x 4^k ((x+1)/2)_k ((x+2)/2)_k`. -/
private theorem HalfArgument.pochhammer_two_mul_add_one (x : ℂ) (k : ℕ) :
    pochhammer x (2 * k + 1) =
      x * (4 ^ k * pochhammer ((x + 1) / 2) k * pochhammer ((x + 2) / 2) k) := by
  rw [show 2 * k + 1 = 1 + 2 * k by ring, pochhammer_add, HalfArgument.pochhammer_two_mul,
    pochhammer_one, show (x + ((1 : ℕ) : ℂ) + 1) / 2 = (x + 2) / 2 by push_cast; ring,
    show x + ((1 : ℕ) : ℂ) = x + 1 by push_cast; ring]


/-- The series of `₂F₁(a, b; c; t/2)` regrouped, through the quadratic connection DLMF 15.8.25,
into the even and odd powers of `1 - t`. -/
private theorem HalfArgument.tsum_eq_tsum (a b : ℂ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℂ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∑' n, gaussHypergeometricCoeff a b ((a + b + 1) / 2) n * (1 / 2) ^ n *
        ((t : ℂ) ^ n * (1 - t : ℂ) ^ (0 : ℕ)) =
      ∑' j, (if j % 2 = 0 then Gamma ((a + b + 1) / 2) * Gamma (1 / 2) /
          (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) *
            gaussHypergeometricCoeff (a / 2) (b / 2) (1 / 2) (j / 2)
        else Gamma ((a + b + 1) / 2) * Gamma (-1 / 2) / (Gamma (a / 2) * Gamma (b / 2)) *
            gaussHypergeometricCoeff ((a + 1) / 2) ((b + 1) / 2) (3 / 2) (j / 2)) *
        ((t : ℂ) ^ (0 : ℕ) * (1 - t : ℂ) ^ j) := by
  have hz : ‖(t : ℂ) / 2‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg ht.1.le]; norm_num; linarith [ht.2]
  have hw : ‖(1 - (t : ℂ)) ^ 2‖ < 1 := by
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, norm_pow, norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [ht.1, ht.2]
  have hq := quadratic_connection_half_sum hc hz
    (by rwa [show 1 - 2 * ((t : ℂ) / 2) = 1 - t by ring])
  rw [show 1 - 2 * ((t : ℂ) / 2) = 1 - t by ring] at hq
  have hL := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b ((a + b + 1) / 2)).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hz)
  have hE := ((hasFPowerSeriesOnBall_ordinaryHypergeometric (a / 2) (b / 2) (1 / 2)).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one hw)).mul_left
      (Gamma ((a + b + 1) / 2) * Gamma (1 / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)))
  have hO := ((hasFPowerSeriesOnBall_ordinaryHypergeometric ((a + 1) / 2) ((b + 1) / 2)
    (3 / 2)).hasSum_mul_pow (mem_eball_one_of_norm_lt_one hw)).mul_left
      ((1 - (t : ℂ)) * Gamma ((a + b + 1) / 2) * Gamma (-1 / 2) / (Gamma (a / 2) * Gamma (b / 2)))
  have hR := HasSum.even_add_odd (f := fun j => (if j % 2 = 0 then Gamma ((a + b + 1) / 2) *
      Gamma (1 / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) *
            gaussHypergeometricCoeff (a / 2) (b / 2) (1 / 2) (j / 2)
        else Gamma ((a + b + 1) / 2) * Gamma (-1 / 2) / (Gamma (a / 2) * Gamma (b / 2)) *
            gaussHypergeometricCoeff ((a + 1) / 2) ((b + 1) / 2) (3 / 2) (j / 2)) *
        ((t : ℂ) ^ (0 : ℕ) * (1 - t : ℂ) ^ j)) (hE.congr_fun fun k => ?_) (hO.congr_fun fun k => ?_)
  · rw [hR.tsum_eq, ← hq, hL.tsum_eq.symm.trans (tsum_congr fun n => ?_)]
    simp only [div_pow, one_div, inv_pow]; ring
  · simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k two_pos, pow_zero,
      one_mul, pow_mul]
    ring
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [h1, h2, one_ne_zero, ite_false, pow_zero, one_mul, pow_succ, pow_mul]
    ring


/-- Even beta moments turn a Gauss coefficient into a `₄F₃` coefficient. -/
private theorem HalfArgument.even_term (A x y u v w : ℂ) (k : ℕ) :
    A * gaussHypergeometricCoeff x y u k * (pochhammer v (2 * k) / pochhammer w (2 * k)) =
      A * generalizedHypergeometricCoeff {x, y, v / 2, (v + 1) / 2} {u, w / 2, (w + 1) / 2} k := by
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [HalfArgument.pochhammer_two_mul, HalfArgument.pochhammer_two_mul, mul_assoc (4 ^ k),
    mul_assoc (4 ^ k), mul_div_mul_left _ _ h4]
  simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  ring

/-- Odd beta moments turn a Gauss coefficient into a `₄F₃` coefficient. -/
private theorem HalfArgument.odd_term (B x y u v w : ℂ) (k : ℕ) :
    B * gaussHypergeometricCoeff x y u k *
        (pochhammer v (2 * k + 1) / pochhammer w (2 * k + 1)) =
      B * v / w * generalizedHypergeometricCoeff {x, y, (v + 1) / 2, (v + 2) / 2}
        {u, (w + 1) / 2, (w + 2) / 2} k := by
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [HalfArgument.pochhammer_two_mul_add_one, HalfArgument.pochhammer_two_mul_add_one,
    mul_div_mul_comm, mul_assoc (4 ^ k), mul_assoc (4 ^ k), mul_div_mul_left _ _ h4]
  simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  ring

/-- A parameter with positive real part is not a nonpositive integer. -/
private theorem HalfArgument.ne_neg_nat_of_re_pos {x : ℂ} (hx : 0 < x.re) : ∀ k : ℕ, x ≠ -(k : ℂ) :=
  fun k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The `₃F₂(1/2)` of the half-argument formula is the beta transform of `₂F₁(a, b; c; t/2)`. -/
private theorem HalfArgument.left_eq_value (a b d e : ℂ) (hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℂ))
    (he : 0 < e.re) (hed : 0 < (e - d).re) (hed' : 0 < (e - (e - d)).re)
    (hreg : LowerParametersRegular {(a + b + 1) / 2, e}) :
    generalizedHypergeometric {a, b, e - d} {(a + b + 1) / 2, e} (1 / 2) =
      BetaTransform.value (e - d) e fun t => ∑' n, gaussHypergeometricCoeff a b
        ((a + b + 1) / 2) n * (1 / 2) ^ n * ((t : ℂ) ^ n * (1 - t : ℂ) ^ (0 : ℕ)) := by
  have h1 := HalfArgument.hasSum_value_tsum hed hed'
    (fun n => gaussHypergeometricCoeff a b ((a + b + 1) / 2) n * (1 / 2) ^ n)
    (fun n => n) (fun _ => 0) (by
      refine (HalfArgument.summable_norm_coeff_mul_pow
        (A := {a, b, (((e - d).re : ℝ) : ℂ)}) (B := {(a + b + 1) / 2, ((e.re : ℝ) : ℂ)})
        (by simp) (fun x hx => by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hc
          · exact HalfArgument.ne_neg_nat_of_re_pos (by simpa using he))
        (w := 1 / 2) (by norm_num)).congr fun n => ?_
      simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, pochhammer_zero, add_zero, norm_mul, norm_div, mul_one,
        norm_pow]
      ring)
  have hL := generalizedHypergeometric_hasSum_disk (a := {a, b, e - d})
    (b := {(a + b + 1) / 2, e}) (by simp) hreg (z := 1 / 2) (by norm_num)
  refine hL.unique (h1.congr_fun fun n => ?_)
  simp only [generalizedHypergeometricCoeff, gaussHypergeometricCoeff, pochhammerProduct,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, pochhammer_zero, add_zero, mul_one]
  ring

/-- Regularity of the lower parameters of the even `₄F₃(1)`. -/
private theorem HalfArgument.regular_even {v w : ℂ} (hv : 0 < v.re) (hw : 0 < w.re) :
    LowerParametersRegular {v, w / 2, (w + 1) / 2} := fun x hx => by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact HalfArgument.ne_neg_nat_of_re_pos hv
  · exact HalfArgument.ne_neg_nat_of_re_pos (by simp; linarith)
  · exact HalfArgument.ne_neg_nat_of_re_pos (by simp; linarith)

/-- Regularity of the lower parameters of the odd `₄F₃(1)`. -/
private theorem HalfArgument.regular_odd {v w : ℂ} (hv : 0 < v.re) (hw : 0 < w.re) :
    LowerParametersRegular {v, (w + 1) / 2, (w + 2) / 2} := fun x hx => by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact HalfArgument.ne_neg_nat_of_re_pos hv
  · exact HalfArgument.ne_neg_nat_of_re_pos (by simp; linarith)
  · exact HalfArgument.ne_neg_nat_of_re_pos (by simp; linarith)

/-- The even `₄F₃(1)` has the excess of the half-argument `₃F₂`. -/
private theorem HalfArgument.excess_even {a b d e v w : ℂ}
    (hex : 0 < (e - d + (a + b + 1) / 2 - a - b).re)
    (hvw : (w - v).re = (e - d).re) :
    0 < (parameterExcess {a / 2, b / 2, v / 2, (v + 1) / 2} {1 / 2, w / 2, (w + 1) / 2}).re := by
  simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton]
  simp only [sub_re] at hvw hex
  simp only [add_re, sub_re, div_re] at hex ⊢
  norm_num at hex ⊢
  linarith

/-- The odd `₄F₃(1)` has the excess of the half-argument `₃F₂`. -/
private theorem HalfArgument.excess_odd {a b d e v w : ℂ}
    (hex : 0 < (e - d + (a + b + 1) / 2 - a - b).re)
    (hvw : (w - v).re = (e - d).re) :
    0 < (parameterExcess {(a + 1) / 2, (b + 1) / 2, (v + 1) / 2, (v + 2) / 2}
      {3 / 2, (w + 1) / 2, (w + 2) / 2}).re := by
  simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton]
  simp only [sub_re] at hvw hex
  simp only [add_re, sub_re, div_re] at hex ⊢
  norm_num at hex ⊢
  linarith

end HalfArgument

/-- Beta transform of the even–odd generator, Rao–Lakshminarayanan second (8.45), RL-8.24. -/
theorem generalizedHypergeometric_half_argument_even_odd (a b d e : ℂ)
    (hd : 0 < d.re) (hed : 0 < (e - d).re)
    (hex : 0 < (e - d + (1 + a + b) / 2 - a - b).re)
    (hreg : LowerParametersRegular {(1 + a + b) / 2, e}) :
    generalizedHypergeometric {a, b, e - d} {(1 + a + b) / 2, e} (1 / 2) =
      (Real.sqrt Real.pi : ℂ) * Gamma ((1 + a + b) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) *
        generalizedHypergeometric {a / 2, b / 2, d / 2, (d + 1) / 2}
          {1 / 2, e / 2, (e + 1) / 2} 1 +
      Gamma (-1 / 2) * Gamma ((1 + a + b) / 2) /
        (Gamma (a / 2) * Gamma (b / 2)) * d / e *
        generalizedHypergeometric {(a + 1) / 2, (b + 1) / 2, (d + 1) / 2, (d + 2) / 2}
          {3 / 2, (e + 1) / 2, (e + 2) / 2} 1 := by
  rw [show (1 + a + b) / 2 = (a + b + 1) / 2 by ring] at hreg hex ⊢
  have hc : ∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℂ) := hreg _ (by simp)
  have he : 0 < e.re := by rw [sub_re] at hed; linarith
  have hed' : 0 < (e - (e - d)).re := by rwa [sub_sub_cancel]
  have hLV := HalfArgument.left_eq_value a b d e hc he hed hed' hreg
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = Gamma ((a + b + 1) / 2) * Gamma (1 / 2) /
      (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = Gamma ((a + b + 1) / 2) * Gamma (-1 / 2) /
      (Gamma (a / 2) * Gamma (b / 2)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℂ, H = fun j => if j % 2 = 0 then
      A * gaussHypergeometricCoeff (a / 2) (b / 2) (1 / 2) (j / 2) else
      B * gaussHypergeometricCoeff ((a + 1) / 2) ((b + 1) / 2) (3 / 2) (j / 2) := ⟨_, rfl⟩
  have hHe (k : ℕ) : H (2 * k) = A * gaussHypergeometricCoeff (a / 2) (b / 2) (1 / 2) k := by
    rw [hH]; simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k two_pos]
  have hHo (k : ℕ) : H (2 * k + 1) =
      B * gaussHypergeometricCoeff ((a + 1) / 2) ((b + 1) / 2) (3 / 2) k := by
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [hH]; simp only [h1, h2, one_ne_zero, ite_false]
  have hG : (BetaTransform.value (e - d) e fun t => ∑' n, gaussHypergeometricCoeff a b
        ((a + b + 1) / 2) n * (1 / 2) ^ n * ((t : ℂ) ^ n * (1 - t : ℂ) ^ (0 : ℕ))) =
      BetaTransform.value (e - d) e fun t => ∑' j, H j * ((t : ℂ) ^ (0 : ℕ) * (1 - t : ℂ) ^ j) :=
    HalfArgument.value_congr fun t ht => by
      rw [HalfArgument.tsum_eq_tsum a b hc ht, hH, hA, hB]
  have heR : 0 < ((e.re : ℂ)).re := by simpa using he
  have hvwR : ((e.re : ℂ) - ((e.re : ℂ) - ((e - d).re : ℂ))).re = (e - d).re := by simp
  have h2 := HalfArgument.hasSum_value_tsum hed hed' H (fun _ => 0) (fun j => j) (by
    refine Summable.even_add_odd ?_ ?_
    · refine ((HalfArgument.summable_norm_coeff (by simp)
        (HalfArgument.regular_even (by norm_num) heR)
        (HalfArgument.excess_even hex hvwR)).mul_left ‖A‖).congr fun k => ?_
      rw [← norm_mul A, ← HalfArgument.even_term, hHe, pochhammer_zero, one_mul, zero_add,
        ← norm_mul]
    · refine ((HalfArgument.summable_norm_coeff (by simp)
        (HalfArgument.regular_odd (by norm_num) heR) (HalfArgument.excess_odd hex hvwR)).mul_left
        ‖B * ((e.re : ℂ) - ((e - d).re : ℂ)) / (e.re : ℂ)‖).congr
          fun k => ?_
      rw [← norm_mul, ← HalfArgument.odd_term, hHo, pochhammer_zero, one_mul, zero_add,
        ← norm_mul])
  have hvw : (e - d).re = (e - d).re := rfl
  have hE4 := (generalizedHypergeometric_one_hasSum (by simp)
    (HalfArgument.regular_even (by norm_num) he)
    (HalfArgument.excess_even hex hvw)).mul_left A
  have hO4 := (generalizedHypergeometric_one_hasSum (by simp)
    (HalfArgument.regular_odd (by norm_num) he)
    (HalfArgument.excess_odd hex hvw)).mul_left (B * d / e)
  have hsum := HasSum.even_add_odd (f := fun j => H j * (pochhammer (e - d) 0 *
      pochhammer (e - (e - d)) j / pochhammer e (0 + j)))
    (hE4.congr_fun fun k => by
      rw [hHe, sub_sub_cancel, pochhammer_zero, one_mul, zero_add, HalfArgument.even_term])
    (hO4.congr_fun fun k => by
      rw [hHo, sub_sub_cancel, pochhammer_zero, one_mul, zero_add, HalfArgument.odd_term])
  have hhalf : Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_nonneg]
    norm_num
  rw [hLV, hG, h2.unique hsum, hA, hB, hhalf]
  ring

end DLMF.Hypergeometric
