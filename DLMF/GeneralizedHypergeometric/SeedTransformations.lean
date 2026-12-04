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

/-- Cubic generator 14, Rao–Lakshminarayanan second (8.40), RL-8.21. -/
theorem eventuallyEq_cubic_threeF2_squared_argument (a b : ℂ)
    (hreg : LowerParametersRegular {b, 3 * a - b + 3 / 2, 2 * b - 1, 2 + 6 * a - 2 * b}) :
    ∀ᶠ t : ℂ in 𝓝 0,
      (1 - t) ^ (-3 * a) * generalizedHypergeometric {a, a + 1 / 3, a + 2 / 3}
          {b, 3 * a - b + 3 / 2} (27 * t ^ 2 / (4 * (1 - t) ^ 3)) =
        generalizedHypergeometric {3 * a, b - 1 / 2, 1 + 3 * a - b}
          {2 * b - 1, 2 + 6 * a - 2 * b} (4 * t) := by
  sorry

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
  sorry

end DLMF.Hypergeometric
