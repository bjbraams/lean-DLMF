/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WaveEquation.Helmholtz
public import DLMF.WaveEquation.RadialHeat.Measure
public import DLMF.Bessel.FourierBessel

import all DLMF.WaveEquation.RadialHeat.BesselEigenmodes
import all DLMF.WaveEquation.RadialHeat.HeatConvergence
import DLMF.Bessel.CanonicalProduct
import DLMF.Bessel.RealCylinderBounds
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Elementary
import DLMF.Bessel.HankelAndNormalConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.SturmZeros
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The cooled cylinder as a Fourier–Bessel heat expansion

Temme, *Special Functions* (1996), §10.3.1, (10.3)–(10.9), pp. 268–270. For initial data `Φ`
of finite radial `L²` norm on the unit cylinder, the series
`u(r, t) = ∑ₙ cₙ J₀(jₙ r) e^{-jₙ² t}` over the positive zeros `jₙ` of `J₀`, with the
Fourier–Bessel coefficients `cₙ` of `Φ`, solves the radial heat equation, vanishes on the
boundary and recovers `Φ` as `t → 0+`. Smoothness and termwise differentiation hold at
positive times.

## Main definitions

* `radialVolume`: the measure `r dr` on `[0, 1]`.
* `radialHeatSeries`: the series `u(r, t)`.

## Main results

* `summable_radialHeatSeries`, `radialHeatSeries_pde`, `radialHeatSeries_boundary`: convergence,
  the heat equation `u_rr + u_r/r = u_t` and the boundary condition `u(1, t) = 0`.
* `contDiffOn_radialHeatSeries`, `deriv_radialHeatSeries_zero`,
  `tendstoLocallyUniformlyOn_radialHeatSeries_derivatives`: smoothness at positive times,
  regularity on the axis and termwise differentiation.
* `tendsto_integral_norm_radialHeatSeries_sub_sq`: recovery
  of the initial data in mean square.
* `fourierBesselCoefficient_constant`: the coefficients `2u₀/(jₙ J₁(jₙ))` of constant data
  (Temme (10.9)).

-/

public noncomputable section
open Complex MeasureTheory Set Filter DLMF.Bessel
open scoped Real Nat Topology ContDiff ENNReal
namespace DLMF.WaveEquation

/-- The radial heat expansion with initial data `Φ`, Temme (10.3)–(10.9). Positive zeros are
indexed from zero. -/
@[expose]
def radialHeatSeries (j : ℕ → ℝ) (Φ : ℝ → ℂ) (r t : ℝ) : ℂ :=
  ∑' n : ℕ, fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t

/-- The defining cylinder heat series, Temme (10.3)–(10.9). -/
theorem radialHeatSeries_def (j : ℕ → ℝ) (Φ : ℝ → ℂ) (r t : ℝ) :
    radialHeatSeries j Φ r t =
      ∑' n : ℕ, fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t := rfl

/-- The Bessel product at `i` bounds the sum of the inverse squared zeros. -/
private theorem summable_inv_sq_besselJ_zero (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j) :
    Summable (fun n => (j n ^ 2)⁻¹) := by
  let u : ℕ → ℝ := fun n => (j n ^ 2)⁻¹
  have hu (n : ℕ) : 0 ≤ u n := inv_nonneg.mpr (sq_nonneg _)
  let P : ℂ := Gamma 1 * regularizedHGFun ∅ {(1 : ℂ)} (-(I / 2) ^ 2)
  have hp : HasProd (fun n => 1 - I ^ 2 / (j n : ℂ) ^ 2) P := by
    simpa only [P, ofReal_zero, zero_add] using
      hasProd_normalized_besselJ (nu := 0) (by norm_num) hj.1 hj.pos
        (fun n => by simpa using hj.eq_zero n)
        (fun x hx hz => (hj.2.2.2 x).mp ⟨hx, by simpa using hz⟩) I
  have hC := Complex.continuous_re.continuousAt.tendsto.comp hp.tendsto_prod_nat
  have hlim : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + u n)) atTop (𝓝 P.re) := by
    refine hC.congr' (Eventually.of_forall fun N => ?_)
    have he : (∏ n ∈ Finset.range N, (1 - I ^ 2 / (j n : ℂ) ^ 2)) =
        ((∏ n ∈ Finset.range N, (1 + u n) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun n _ => ?_
      simp [u, I_sq, div_eq_mul_inv]
    change (∏ n ∈ Finset.range N, (1 - I ^ 2 / (j n : ℂ) ^ 2)).re = _
    rw [he, ofReal_re]
  have hprod (N : ℕ) : (1 + ∑ n ∈ Finset.range N, u n) ≤ ∏ n ∈ Finset.range N, (1 + u n) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hn : 0 ≤ ∑ n ∈ Finset.range N, u n := Finset.sum_nonneg fun n _ => hu n
      calc
        1 + ((∑ n ∈ Finset.range N, u n) + u N) ≤
            (1 + ∑ n ∈ Finset.range N, u n) * (1 + u N) := by
          nlinarith [mul_nonneg hn (hu N)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith [hu N])
  have hra : ∀ᶠ N in atTop, ∑ n ∈ Finset.range N, u n ≤ P.re + 1 :=
    (hlim.eventually_le_const (lt_add_one _)).mono fun N hN =>
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans ((hprod N).trans hN)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hra
  apply summable_of_sum_range_le hu
  intro N
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N M))
    (fun n _ _ => hu n)).trans (hM (max N M) (le_max_right N M))

/-- Reciprocal squared derivatives at the zeros are at most linear in the zero. -/
private theorem exists_inv_norm_besselJ_one_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → besselJ 0 x = 0 → ‖besselJ 1 x‖⁻¹ ^ 2 ≤ C * x := by
  obtain ⟨C, hC, hY⟩ := exists_pos_sqrt_mul_norm_besselJ_besselY_zero_le
  refine ⟨(π * C / 2) ^ 2, by positivity, fun x hx hJ => ?_⟩
  have hprod : besselJ 1 x * besselY 0 x = 2 / (π * x) := by
    simpa only [hJ, zero_add, zero_mul, sub_zero] using
      besselJ_succ_mul_besselY_sub 0 (z := (x : ℂ)) (Or.inl hx)
  have hnorm := congrArg norm hprod
  have hxπ : 0 < π * x := mul_pos Real.pi_pos hx
  simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg Real.pi_pos.le] at hnorm
  have hJ₁ : ‖besselJ 1 x‖ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hnorm
    exact (div_pos (by norm_num : (0 : ℝ) < 2) hxπ).ne' hnorm.symm
  have he : ‖besselJ 1 x‖⁻¹ = π * x / 2 * ‖besselY 0 x‖ := by
    rw [inv_eq_one_div]
    apply (div_eq_iff hJ₁).2
    rw [mul_assoc, mul_comm ‖besselY 0 x‖, hnorm]
    field_simp [hxπ.ne']
  have hbound : ‖besselJ 1 x‖⁻¹ ≤ π * C / 2 * Real.sqrt x := by
    rw [he]
    calc
      π * x / 2 * ‖besselY 0 x‖ = π / 2 * Real.sqrt x * (Real.sqrt x * ‖besselY 0 x‖) := by
        rw [← mul_assoc, mul_assoc (π / 2), ← sq, Real.sq_sqrt hx.le]
        ring
      _ ≤ π / 2 * Real.sqrt x * C := mul_le_mul_of_nonneg_left (hY x hx.le).2 (by positivity)
      _ = π * C / 2 * Real.sqrt x := by ring
  calc
    ‖besselJ 1 x‖⁻¹ ^ 2 ≤ (π * C / 2 * Real.sqrt x) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt hx.le]

/-- A weighted Fourier–Bessel numerator is bounded by the radial `L¹` norm. -/
private theorem norm_radialBesselIntegral_le {Φ : ℝ → ℂ} (hΦ : MemLp Φ 2 radialVolume) (a : ℝ) :
    ‖∫ x in (0 : ℝ)..1, (x : ℂ) * Φ x * besselJ 0 (a * x : ℝ)‖ ≤
      ∫ x, ‖Φ x‖ ∂radialVolume := by
  let f : ℝ → ℂ := fun x => Φ x * besselJ 0 (a * x : ℝ)
  have he : (∫ x in (0 : ℝ)..1, (x : ℂ) * Φ x * besselJ 0 (a * x : ℝ)) =
      ∫ x, f x ∂radialVolume := by
    rw [radialVolume, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
      intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [ENNReal.toReal_ofReal hx.1]
    change (x : ℂ) * Φ x * besselJ 0 (a * x : ℝ) = (x : ℂ) * f x
    simp only [f, mul_assoc]
  rw [he]
  have : IsFiniteMeasure radialVolume := radialVolume_isFiniteMeasure
  have hL₁ := hΦ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hJc : Continuous (fun x : ℝ => besselJ 0 (a * x : ℝ)) :=
    differentiable_besselJ_zero.continuous.comp (by fun_prop)
  have hle (x : ℝ) : ‖f x‖ ≤ ‖Φ x‖ := by
    rw [show ‖f x‖ = ‖Φ x‖ * ‖besselJ 0 (a * x : ℝ)‖ from norm_mul _ _]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using norm_besselJ_int_le_one 0 (a * x))
  have hf : Integrable f radialVolume := hL₁.norm.mono'
    (hΦ.aestronglyMeasurable.mul hJc.aestronglyMeasurable) (Eventually.of_forall hle)
  exact (norm_integral_le_integral_norm f).trans (integral_mono hf.norm hL₁.norm hle)

/-- The Fourier–Bessel coefficients grow at most linearly in the zero. -/
private theorem exists_norm_fourierBesselCoefficient_le (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖fourierBesselCoefficient 0 j Φ n‖ ≤ C * j n := by
  obtain ⟨C, hC, hCbound⟩ := exists_inv_norm_besselJ_one_sq_le
  let M := ∫ x, ‖Φ x‖ ∂radialVolume
  have hM : 0 ≤ M := integral_nonneg fun x => norm_nonneg _
  refine ⟨2 * M * C, by positivity, fun n => ?_⟩
  simp only [fourierBesselCoefficient, ofReal_zero, zero_add, norm_mul, norm_pow,
    Complex.norm_ofNat, ← ofReal_mul, div_eq_mul_inv, ← inv_pow, norm_inv]
  calc
    _ ≤ 2 * M * (C * j n) := by
      gcongr
      · exact norm_radialBesselIntegral_le hΦ (j n)
      · exact hCbound (j n) (hj.pos n) (hj.eq_zero n)
    _ = _ := by ring

/-- Every Gaussian times a polynomial and an exponential is summable along the zeros. -/
private theorem summable_radialGaussian (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (k : ℕ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n => j n ^ k * Real.exp (R * j n - δ * j n ^ 2)) := by
  apply Summable.of_norm_bounded_eventually_nat (summable_inv_sq_besselJ_zero j hj)
  have hlarge := hj.2.1.eventually (eventually_ge_atTop (max 1 ((R + 1) / δ)))
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 2)).comp hj.2.1
  filter_upwards [hlarge, hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn hpow
  have hn' := hj.pos n
  have hR : R + 1 ≤ δ * j n := by
    have hl := (le_max_right 1 ((R + 1) / δ)).trans hn
    linarith [(div_le_iff₀ hδ).1 hl]
  have hExp : R * j n - δ * j n ^ 2 ≤ -(j n) := by
    nlinarith [mul_le_mul_of_nonneg_right hR hn'.le]
  rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hn')]
  calc
    j n ^ k * Real.exp (R * j n - δ * j n ^ 2) * j n ^ 2 ≤
        j n ^ (k + 2) * Real.exp (-(j n)) := by
      rw [pow_add, mul_right_comm (j n ^ k)]
      gcongr
    _ ≤ 1 := hpow

/-- The order-zero Bessel bound on every complex horizontal line. -/
private theorem norm_besselJ_zero_le_exp_im (z : ℂ) : ‖besselJ 0 z‖ ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz, Complex.besselJ_zero]
  · simpa only [Real.rpow_zero, zero_add, Real.Gamma_one, one_mul, div_one, ofReal_zero] using
      norm_besselJ_le_exp_abs_im (ν := 0) (by norm_num) hz

/-- The complex extension of a radial heat summand, with the factor for `l` time derivatives. -/
private def radialHeatSummand (j : ℕ → ℝ) (Φ : ℝ → ℂ) (l n : ℕ) (p : ℂ × ℂ) : ℂ :=
  (fourierBesselCoefficient 0 j Φ n * (-((j n : ℂ) ^ 2)) ^ l) *
    (besselJ 0 ((j n : ℂ) * p.1) * Complex.exp (-((j n : ℂ) ^ 2) * p.2))

/-- The initial heat summand is the Fourier–Bessel coefficient times its mode. -/
private theorem radialHeatSummand_real_zero (j : ℕ → ℝ) (Φ : ℝ → ℂ) (n : ℕ) (r t : ℝ) :
    radialHeatSummand j Φ 0 n ((r : ℂ), (t : ℂ)) =
      fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t := by
  simp only [radialHeatSummand, heatMode, pow_zero, mul_one]

/-- Each complex heat summand is differentiable. -/
private theorem differentiable_radialHeatSummand (j : ℕ → ℝ) (Φ : ℝ → ℂ) (l n : ℕ) :
    Differentiable ℂ (radialHeatSummand j Φ l n) := by
  have hJ : Differentiable ℂ (fun p : ℂ × ℂ => besselJ 0 ((j n : ℂ) * p.1)) :=
    differentiable_besselJ_zero.comp (by fun_prop)
  have he : Differentiable ℂ (fun p : ℂ × ℂ => Complex.exp (-((j n : ℂ) ^ 2) * p.2)) := by
    fun_prop
  exact (hJ.mul he).const_mul _

/-- A common summable majorant on bounded imaginary strips a positive distance from time zero. -/
private theorem exists_radialHeatSummand_dom (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (l : ℕ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n (p : ℂ × ℂ), |p.1.im| ≤ R → δ ≤ p.2.re →
      ‖radialHeatSummand j Φ l n p‖ ≤ u n := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fourierBesselCoefficient_le j hj Φ hΦ
  refine ⟨fun n => C * (j n ^ (2 * l + 1) * Real.exp (R * j n - δ * j n ^ 2)),
    (summable_radialGaussian j hj (2 * l + 1) R hδ).mul_left C, ?_⟩
  intro n p hp₁ hp₂
  let a := j n
  have ha : 0 < a := hj.pos n
  have hB := norm_besselJ_zero_le_exp_im ((a : ℂ) * p.1)
  simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos ha] at hB
  have hE : ‖Complex.exp (-((a : ℂ) ^ 2) * p.2)‖ = Real.exp (-(a ^ 2) * p.2.re) := by
    rw [norm_exp, ← ofReal_pow, ← ofReal_neg, Complex.re_ofReal_mul]
  change ‖fourierBesselCoefficient 0 j Φ n * (-((a : ℂ) ^ 2)) ^ l *
      (besselJ 0 ((a : ℂ) * p.1) * Complex.exp (-((a : ℂ) ^ 2) * p.2))‖ ≤ _
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg ha.le,
    norm_mul, hE]
  calc
    _ ≤ (C * a * (a ^ 2) ^ l) * (Real.exp (a * R) * Real.exp (-(a ^ 2) * δ)) := by
      have hB' := hB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp₁ ha.le))
      have hE' := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hp₂ (neg_nonpos.mpr (sq_nonneg a)))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hbound n) (by positivity))
        (mul_le_mul hB' hE' (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      change _ = C * (a ^ (2 * l + 1) * Real.exp (R * a - δ * a ^ 2))
      rw [← Real.exp_add, show a * R + -(a ^ 2) * δ = R * a - δ * a ^ 2 by ring]
      rw [show a ^ (2 * l + 1) = a * (a ^ 2) ^ l by rw [pow_succ, pow_mul]; ring]
      ring

/-- The complex heat series is holomorphic where time has positive real part. -/
private theorem differentiableOn_radialHeatSummand_tsum
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j) (Φ : ℝ → ℂ)
    (hΦ : MemLp Φ 2 radialVolume) (l : ℕ) :
    DifferentiableOn ℂ (fun p => ∑' n, radialHeatSummand j Φ l n p) {p | 0 < p.2.re} := by
  have hU : IsOpen {p : ℂ × ℂ | 0 < p.2.re} :=
    isOpen_lt continuous_const (continuous_re.comp continuous_snd)
  apply Complex.differentiableOn_tsum_of_locally_dominated hU
    (fun n => (differentiable_radialHeatSummand j Φ l n).differentiableOn)
  intro p hp
  let R := |p.1.im| + 1
  let δ := p.2.re / 2
  let V : Set (ℂ × ℂ) := {q | |q.1.im| < R ∧ δ < q.2.re}
  have hV : IsOpen V :=
    (isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  have hδ : 0 < δ := half_pos hp
  refine ⟨V, hV.mem_nhds ⟨lt_add_one _, half_lt_self hp⟩, ?_⟩
  obtain ⟨u, hu, hb⟩ := exists_radialHeatSummand_dom j hj Φ hΦ l R hδ
  exact ⟨u, hu, fun n q hq => hb n q hq.1.le hq.2.le⟩

/-- Time differentiation multiplies the heat summand by a power of its eigenvalue. -/
private theorem iteratedDeriv_radialHeatSummand_time (j : ℕ → ℝ) (Φ : ℝ → ℂ) (l n : ℕ) (z w : ℂ) :
    iteratedDeriv l (fun t : ℂ => radialHeatSummand j Φ 0 n (z, t)) w =
      radialHeatSummand j Φ l n (z, w) := by
  have he : (fun t : ℂ => radialHeatSummand j Φ 0 n (z, t)) =
      fun t => (fourierBesselCoefficient 0 j Φ n * besselJ 0 ((j n : ℂ) * z)) *
        cexp (-((j n : ℂ) ^ 2) * t) := by
    funext t
    simp only [radialHeatSummand, pow_zero, mul_one, mul_assoc]
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  simp only [radialHeatSummand]
  ring

/-- Real time differentiation introduces powers of the decay rate. -/
private theorem iteratedDeriv_radialHeatSummand_real_time (j : ℕ → ℝ) (Φ : ℝ → ℂ)
    (l n : ℕ) (r t : ℝ) :
    iteratedDeriv l (fun w : ℝ => fourierBesselCoefficient 0 j Φ n * heatMode (j n) r w) t =
      radialHeatSummand j Φ l n ((r : ℂ), (t : ℂ)) := by
  have hD : Differentiable ℂ (fun w : ℂ => radialHeatSummand j Φ 0 n ((r : ℂ), w)) :=
    (differentiable_radialHeatSummand j Φ 0 n).comp
      ((differentiable_const (r : ℂ)).prodMk differentiable_id)
  simp_rw [← radialHeatSummand_real_zero j Φ n r]
  rw [iteratedDeriv_comp_ofReal_of_differentiableOn isOpen_univ hD.differentiableOn l (mem_univ _),
    iteratedDeriv_radialHeatSummand_time]

/-- Time derivatives can be computed term by term at every positive time. -/
private theorem iteratedDeriv_radialHeatSeries_time (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (l : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv l (fun w : ℝ => radialHeatSeries j Φ r w) t =
      ∑' n, radialHeatSummand j Φ l n ((r : ℂ), (t : ℂ)) := by
  let U : Set ℂ := {w | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hD : DifferentiableOn ℂ (fun w : ℂ => ∑' n, radialHeatSummand j Φ 0 n ((r : ℂ), w)) U :=
    (differentiableOn_radialHeatSummand_tsum j hj Φ hΦ 0).comp
      ((differentiable_const (r : ℂ)).prodMk differentiable_id).differentiableOn (fun w hw => hw)
  have hterm (n : ℕ) : DifferentiableOn ℂ (fun w : ℂ => radialHeatSummand j Φ 0 n ((r : ℂ), w)) U :=
    ((differentiable_radialHeatSummand j Φ 0 n).comp
      ((differentiable_const (r : ℂ)).prodMk differentiable_id)).differentiableOn
  have hdom (w : ℂ) (hw : w ∈ U) : ∃ V ∈ 𝓝 w, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n z, z ∈ V → ‖radialHeatSummand j Φ 0 n ((r : ℂ), z)‖ ≤ u n := by
    let δ := w.re / 2
    have hw₀ : 0 < w.re := hw
    have hδ : 0 < δ := half_pos hw₀
    have hV : IsOpen {z : ℂ | δ < z.re} := isOpen_lt continuous_const continuous_re
    obtain ⟨u, hu, hb⟩ := exists_radialHeatSummand_dom j hj Φ hΦ 0 0 hδ
    exact ⟨{z | δ < z.re}, hV.mem_nhds (half_lt_self hw₀), u, hu,
      fun n z hz => hb n ((r : ℂ), z) (by simp) hz.le⟩
  have htU : (t : ℂ) ∈ U := by simpa [U] using ht
  simp_rw [radialHeatSeries_def, ← radialHeatSummand_real_zero j Φ]
  rw [iteratedDeriv_comp_ofReal_of_differentiableOn hU hD l htU,
    iteratedDeriv_tsum_of_locally_dominated hU hterm hdom l htU]
  simp only [iteratedDeriv_radialHeatSummand_time]

/-- The `(k,l)` spatial and temporal derivative of a summand on the real slice. -/
private def radialHeatMixedSummand (j : ℕ → ℝ) (Φ : ℝ → ℂ) (k l n : ℕ) (p : ℝ × ℝ) : ℂ :=
  iteratedDeriv k (fun z : ℂ => radialHeatSummand j Φ l n (z, (p.2 : ℂ))) (p.1 : ℂ)

/-- The mixed derivative summand agrees with the real-variable formula. -/
private theorem radialHeatMixedSummand_eq_real (j : ℕ → ℝ) (Φ : ℝ → ℂ) (k l n : ℕ) (p : ℝ × ℝ) :
    radialHeatMixedSummand j Φ k l n p =
      iteratedDeriv k (fun r => iteratedDeriv l
        (fun t => fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t) p.2) p.1 := by
  have hD : Differentiable ℂ (fun z : ℂ => radialHeatSummand j Φ l n (z, (p.2 : ℂ))) :=
    (differentiable_radialHeatSummand j Φ l n).comp
      (differentiable_id.prodMk (differentiable_const (p.2 : ℂ)))
  simp_rw [iteratedDeriv_radialHeatSummand_real_time]
  exact (iteratedDeriv_comp_ofReal_of_differentiableOn isOpen_univ hD.differentiableOn k
    (mem_univ (p.1 : ℂ))).symm

/-- The mixed derivatives are the series of the mixed derivatives of the modes. -/
private theorem iteratedDeriv_radialHeatSeries_mixed (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (k l : ℕ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    iteratedDeriv k (fun r => iteratedDeriv l (fun t => radialHeatSeries j Φ r t) p.2) p.1 =
      ∑' n, radialHeatMixedSummand j Φ k l n p := by
  let t : ℂ := p.2
  have hD : DifferentiableOn ℂ (fun z : ℂ => ∑' n, radialHeatSummand j Φ l n (z, t)) univ :=
    (differentiableOn_radialHeatSummand_tsum j hj Φ hΦ l).comp
      (differentiable_id.prodMk (differentiable_const t)).differentiableOn
      (fun z _ => by exact hp)
  have hterm (n : ℕ) : DifferentiableOn ℂ (fun z : ℂ => radialHeatSummand j Φ l n (z, t)) univ :=
    ((differentiable_radialHeatSummand j Φ l n).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableOn
  have hdom (z : ℂ) (_ : z ∈ (univ : Set ℂ)) : ∃ V ∈ 𝓝 z, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n w, w ∈ V → ‖radialHeatSummand j Φ l n (w, t)‖ ≤ u n := by
    let R := |z.im| + 1
    have hV : IsOpen {w : ℂ | |w.im| < R} :=
      isOpen_lt (continuous_abs.comp continuous_im) continuous_const
    obtain ⟨u, hu, hb⟩ := exists_radialHeatSummand_dom j hj Φ hΦ l R hp
    exact ⟨{w | |w.im| < R}, hV.mem_nhds (show |z.im| < R from lt_add_one _), u, hu,
      fun n w hw => hb n (w, t) hw.le (by simp [t])⟩
  simp_rw [iteratedDeriv_radialHeatSeries_time j hj Φ hΦ l _ hp]
  rw [iteratedDeriv_comp_ofReal_of_differentiableOn isOpen_univ hD k (mem_univ (p.1 : ℂ)),
    iteratedDeriv_tsum_of_locally_dominated isOpen_univ hterm hdom k (mem_univ (p.1 : ℂ))]
  rfl

/-- Cauchy's estimate for the spatial factor on the real axis. -/
private theorem norm_iteratedDeriv_besselJ_zero_mul (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    ‖iteratedDeriv k (fun z : ℂ => besselJ 0 ((a : ℂ) * z)) (r : ℂ)‖ ≤
      k.factorial * Real.exp a := by
  have hd : Differentiable ℂ (fun z : ℂ => besselJ 0 ((a : ℂ) * z)) :=
    differentiable_besselJ_zero.comp (differentiable_id.const_mul _)
  have he (z : ℂ) (hz : z ∈ Metric.sphere (r : ℂ) 1) : ‖besselJ 0 ((a : ℂ) * z)‖ ≤ Real.exp a := by
    have hzi := Complex.abs_im_le_norm (z - (r : ℂ))
    rw [sub_im, ofReal_im, sub_zero, ← dist_eq_norm, Metric.mem_sphere.mp hz] at hzi
    refine (norm_besselJ_zero_le_exp_im _).trans (Real.exp_le_exp.mpr ?_)
    simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ha]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hzi ha
  simpa only [one_pow, div_one] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hd.diffContOnCl he

/-- Mixed derivatives have a common summable majorant for `δ ≤ t`. -/
private theorem exists_radialHeatMixedSummand_dom (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (k l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n p, δ ≤ p.2 → ‖radialHeatMixedSummand j Φ k l n p‖ ≤ u n := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fourierBesselCoefficient_le j hj Φ hΦ
  refine ⟨fun n => (C * k.factorial) * (j n ^ (2 * l + 1) * Real.exp (j n - δ * j n ^ 2)),
    by
      simpa only [one_mul] using
        (summable_radialGaussian j hj (2 * l + 1) 1 hδ).mul_left (C * k.factorial), ?_⟩
  intro n p hp
  let a := j n
  have ha : 0 < a := hj.pos n
  have he : (fun z : ℂ => radialHeatSummand j Φ l n (z, (p.2 : ℂ))) =
      fun z => ((fourierBesselCoefficient 0 j Φ n * (-((a : ℂ) ^ 2)) ^ l) *
        cexp (-((a : ℂ) ^ 2) * (p.2 : ℂ))) * besselJ 0 ((a : ℂ) * z) := by
    funext z
    simp only [radialHeatSummand, a]
    ring
  have hE : ‖cexp (-((a : ℂ) ^ 2) * (p.2 : ℂ))‖ ≤ Real.exp (-(a ^ 2) * δ) := by
    rw [norm_exp, ← ofReal_pow, ← ofReal_neg, Complex.re_ofReal_mul, ofReal_re]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr (sq_nonneg _)))
  dsimp only [radialHeatMixedSummand]
  rw [he, iteratedDeriv_const_mul_field]
  simp only [norm_mul, norm_pow, norm_neg, norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ (C * a * (a ^ 2) ^ l * Real.exp (-(a ^ 2) * δ)) * (k.factorial * Real.exp a) := by
      gcongr
      · exact hbound n
      · exact norm_iteratedDeriv_besselJ_zero_mul k ha.le p.1
    _ = _ := by
      change _ = (C * k.factorial) * (a ^ (2 * l + 1) * Real.exp (a - δ * a ^ 2))
      rw [show Real.exp (a - δ * a ^ 2) = Real.exp (-(a ^ 2) * δ) * Real.exp a by
        rw [← Real.exp_add]; congr 1; ring]
      rw [show a ^ (2 * l + 1) = a * (a ^ 2) ^ l by rw [pow_succ, pow_mul]; ring]
      ring

/-- The mixed derivatives of a finite series of heat modes. -/
private theorem iteratedDeriv_radialHeatSeries_partial_mixed (j : ℕ → ℝ) (Φ : ℝ → ℂ)
    (k l N : ℕ) (p : ℝ × ℝ) :
    iteratedDeriv k (fun r => iteratedDeriv l (fun t => ∑ n ∈ Finset.range N,
      fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t) p.2) p.1 =
        ∑ n ∈ Finset.range N, radialHeatMixedSummand j Φ k l n p := by
  have htime (r : ℝ) : iteratedDeriv l (fun t => ∑ n ∈ Finset.range N,
      fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t) p.2 =
        ∑ n ∈ Finset.range N, radialHeatSummand j Φ l n ((r : ℂ), (p.2 : ℂ)) := by
    rw [iteratedDeriv_fun_sum (fun n _ => ?_)]
    · simp only [iteratedDeriv_radialHeatSummand_real_time]
    · simp_rw [← radialHeatSummand_real_zero j Φ n r]
      have hd : Differentiable ℂ (fun z : ℂ => radialHeatSummand j Φ 0 n ((r : ℂ), z)) :=
        (differentiable_radialHeatSummand j Φ 0 n).comp
          ((differentiable_const (r : ℂ)).prodMk differentiable_id)
      have hA : AnalyticAt ℝ (fun z : ℂ => radialHeatSummand j Φ 0 n ((r : ℂ), z)) (p.2 : ℂ) :=
        (hd.analyticAt _).restrictScalars
      exact (hA.comp (Complex.ofRealCLM.analyticAt p.2)).contDiffAt
  simp_rw [htime]
  rw [iteratedDeriv_fun_sum (fun n _ => ?_)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [radialHeatMixedSummand_eq_real]
    simp only [iteratedDeriv_radialHeatSummand_real_time]
  · have hd : Differentiable ℂ (fun z : ℂ => radialHeatSummand j Φ l n (z, (p.2 : ℂ))) :=
      (differentiable_radialHeatSummand j Φ l n).comp
        (differentiable_id.prodMk (differentiable_const (p.2 : ℂ)))
    have hA : AnalyticAt ℝ (fun z : ℂ => radialHeatSummand j Φ l n (z, (p.2 : ℂ))) (p.1 : ℂ) :=
      (hd.analyticAt _).restrictScalars
    exact (hA.comp (Complex.ofRealCLM.analyticAt p.1)).contDiffAt

/-- Absolute convergence at positive times, Temme §10.3.1. -/
theorem summable_radialHeatSeries (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t) := by
  obtain ⟨u, hu, hbound⟩ := exists_radialHeatSummand_dom j hj Φ hΦ 0 0 ht
  refine Summable.of_norm_bounded hu fun n => ?_
  rw [← radialHeatSummand_real_zero j Φ n r t]
  exact hbound n ((r : ℂ), (t : ℂ)) (by simp) (by simp)

/-- The radial cylinder heat equation, Temme (10.3)–(10.9). -/
theorem radialHeatSeries_pde (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    iteratedDeriv 2 (fun r => radialHeatSeries j Φ r t) r +
      ((1 / r : ℝ) : ℂ) * deriv (fun r => radialHeatSeries j Φ r t) r =
        deriv (fun t => radialHeatSeries j Φ r t) t := by
  let p : ℝ × ℝ := (r, t)
  have h₂ := iteratedDeriv_radialHeatSeries_mixed j hj Φ hΦ 2 0 p ht
  have h₁ := iteratedDeriv_radialHeatSeries_mixed j hj Φ hΦ 1 0 p ht
  have ht₁ := iteratedDeriv_radialHeatSeries_mixed j hj Φ hΦ 0 1 p ht
  simp only [p, iteratedDeriv_zero, iteratedDeriv_one] at h₂ h₁ ht₁
  have hs (k l : ℕ) : Summable (fun n => radialHeatMixedSummand j Φ k l n p) := by
    obtain ⟨u, hu, hb⟩ := exists_radialHeatMixedSummand_dom j hj Φ hΦ k l ht
    exact Summable.of_norm_bounded hu (fun n => hb n p le_rfl)
  let d := (((1 / r : ℝ) : ℂ))
  change iteratedDeriv 2 (fun r => radialHeatSeries j Φ r t) r +
      d * deriv (fun r => radialHeatSeries j Φ r t) r = deriv (radialHeatSeries j Φ r) t
  rw [h₂, h₁, ht₁]
  rw [← tsum_mul_left, ← (hs 2 0).tsum_add ((hs 1 0).mul_left d)]
  apply tsum_congr
  intro n
  simp only [radialHeatMixedSummand_eq_real, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_const_mul_field, p]
  have hm := heatMode_pde (j n) t hr.ne'
  dsimp only [d]
  push_cast
  linear_combination fourierBesselCoefficient 0 j Φ n * hm

/-- Every heat mode vanishes at the cylinder boundary, hence so does the sum,
Temme §10.3.1. -/
theorem radialHeatSeries_boundary (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (t : ℝ) : radialHeatSeries j Φ 1 t = 0 := by
  have hmode (n : ℕ) : heatMode (j n) 1 t = 0 := heatMode_boundary (hj.eq_zero n) t
  simp only [radialHeatSeries, hmode, mul_zero, tsum_zero]

/-- Smoothness at positive times, including the even radial extension through the axis,
Temme §10.3.1. -/
theorem contDiffOn_radialHeatSeries (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => radialHeatSeries j Φ p.1 p.2) {p | 0 < p.2} := by
  let D : Set (ℂ × ℂ) := {p | 0 < p.2.re}
  let F : ℂ × ℂ → ℂ := fun p => ∑' n, radialHeatSummand j Φ 0 n p
  have hD : IsOpen D := isOpen_lt continuous_const (continuous_re.comp continuous_snd)
  have hd := differentiableOn_radialHeatSummand_tsum j hj Φ hΦ 0
  have hA := hd.analyticOnNhd_of_finiteDimensional hD
  let A : ℝ × ℝ → ℂ × ℂ := fun p => ((p.1 : ℂ), (p.2 : ℂ))
  have hA' : ContDiff ℝ ∞ A :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hEq : (fun p : ℝ × ℝ => radialHeatSeries j Φ p.1 p.2) = F ∘ A := by
    funext p
    simp only [F, A, Function.comp_apply, radialHeatSeries, radialHeatSummand_real_zero]
  rw [hEq]
  intro p hp
  have hAp : A p ∈ D := by simpa [A, D] using hp
  have hF : AnalyticAt ℝ F (A p) := (hA _ hAp).restrictScalars
  exact (hF.contDiffAt.comp p hA'.contDiffAt).contDiffWithinAt

/-- Evenness gives a zero derivative at the axis for any data and time. -/
theorem deriv_radialHeatSeries_zero (j : ℕ → ℝ)
    (Φ : ℝ → ℂ) {t : ℝ} :
    deriv (fun r => radialHeatSeries j Φ r t) 0 = 0 := by
  have hJ (z : ℂ) : besselJ 0 (-z) = besselJ 0 z := by
    simpa using Complex.besselJ_int_neg 0 z
  have heven : (fun r : ℝ => radialHeatSeries j Φ (-r) t) =
      fun r : ℝ => radialHeatSeries j Φ r t := by
    funext r
    simp only [radialHeatSeries_def, heatMode_def, ofReal_neg, mul_neg, hJ]
  have hd := deriv_comp_neg (f := fun r : ℝ => radialHeatSeries j Φ r t) (x := 0)
  rw [heven, neg_zero] at hd
  linear_combination hd / 2

/-- Convergence of every fixed spatial/time derivative on compact positive-time sets,
Temme §10.3.1. -/
theorem tendstoLocallyUniformlyOn_radialHeatSeries_derivatives
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) (k l : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun p : ℝ × ℝ => iteratedDeriv k
        (fun r => iteratedDeriv l (fun t => ∑ n ∈ Finset.range N,
          fourierBesselCoefficient 0 j Φ n * heatMode (j n) r t) p.2) p.1)
      (fun p : ℝ × ℝ => iteratedDeriv k
        (fun r => iteratedDeriv l (fun t => radialHeatSeries j Φ r t) p.2) p.1)
      atTop {p | 0 < p.2} := by
  have hLoc : TendstoLocallyUniformlyOn
      (fun N p => ∑ n ∈ Finset.range N, radialHeatMixedSummand j Φ k l n p)
      (fun p => ∑' n, radialHeatMixedSummand j Φ k l n p) atTop {p | 0 < p.2} := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro p hp
    have ht : 0 < p.2 := hp
    let δ := p.2 / 2
    have hopen : IsOpen {q : ℝ × ℝ | δ < q.2} := isOpen_lt continuous_const continuous_snd
    obtain ⟨u, hu, hb⟩ := exists_radialHeatMixedSummand_dom j hj Φ hΦ k l (half_pos ht)
    refine ⟨{q | δ < q.2}, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (half_lt_self ht)), ?_⟩
    exact tendstoUniformlyOn_tsum_nat hu (fun n q (hq : δ < q.2) => hb n q hq.le)
  apply TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr hLoc ?_)
  · intro p hp
    exact (iteratedDeriv_radialHeatSeries_mixed j hj Φ hΦ k l p hp).symm
  · intro N p _
    exact (iteratedDeriv_radialHeatSeries_partial_mixed j Φ k l N p).symm

/-- Recovery of the initial condition in radial mean square,
Temme §10.3.1. -/
theorem tendsto_integral_norm_radialHeatSeries_sub_sq
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence 0 j)
    (Φ : ℝ → ℂ) (hΦ : MemLp Φ 2 radialVolume) :
    Tendsto (fun t : ℝ => ∫ r : ℝ, ‖radialHeatSeries j Φ r t - Φ r‖ ^ 2 ∂radialVolume)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_radialBesselHeat_mean_sq j hj hΦ
    (fun _ ht r => (summable_radialHeatSeries j hj Φ hΦ r ht).hasSum)

/-- The constant-temperature coefficients, Temme (10.9). -/
theorem fourierBesselCoefficient_constant (j : ℕ → ℝ)
    (hj : IsPositiveBesselZeroSequence 0 j) (u₀ : ℂ) (n : ℕ) :
    fourierBesselCoefficient 0 j (fun _ => u₀) n =
      2 * u₀ / (j n * besselJ 1 (j n)) := by
  let a := j n
  have ha : 0 < a := hj.pos n
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hJ (i : ℕ) : Continuous (besselJ (i : ℂ)) := by
    let c : ℂ := i + 1
    have hp : Continuous (fun z : ℂ => (c, z)) := continuous_const.prodMk continuous_id
    have hg := continuous_regularized0F1.comp hp
    have hform : besselJ (i : ℂ) = fun z : ℂ =>
        (z / 2) ^ i * regularizedHGFun (∅ : Multiset ℂ) {c} (-(z ^ 2 / 4)) := by
      funext z
      simp only [besselJ_eq_regularized, c, cpow_natCast]
    rw [hform]
    fun_prop
  let F := fun t : ℝ => u₀ / (a : ℂ) ^ 2 *
    (((a * t : ℝ) : ℂ) * besselJ 1 (a * t))
  have h₀ : Continuous (besselJ 0) := by simpa using hJ 0
  have h₁ : Continuous (besselJ 1) := by simpa using hJ 1
  have hFc : Continuous F := by unfold F; fun_prop
  have hf : Continuous (fun t : ℝ => (t : ℂ) * u₀ * besselJ 0 (a * t)) := by fun_prop
  have hF (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt F ((t : ℂ) * u₀ * besselJ 0 (a * t)) t := by
    have h := (hasDerivAt_cpow_mul_besselJ_succ 0 (mul_pos ha ht.1)).comp_ofReal
    have hlin := (hasDerivAt_id' t).const_mul a
    have hd := (h.scomp t hlin).const_mul (u₀ / (a : ℂ) ^ 2)
    simp only [zero_add, cpow_one, Function.comp_apply, Complex.real_smul, ofReal_mul,
      mul_one] at hd
    have he : u₀ / (a : ℂ) ^ 2 * ((a : ℂ) * ((a : ℂ) * (t : ℂ) *
        besselJ 0 ((a : ℂ) * t))) = (t : ℂ) * u₀ * besselJ 0 ((a : ℂ) * t) := by
      field_simp [haC]
    simpa only [he, F, ofReal_mul] using hd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hFc.continuousOn hF (hf.intervalIntegrable 0 1)
  have hn : besselJ 1 (a : ℂ) ≠ 0 := by
    simpa using besselJ_succ_ne_zero_of_eq_zero (ν := 0) (by norm_num) ha (hj.eq_zero n)
  rw [fourierBesselCoefficient_def]
  change 2 * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * u₀ * besselJ 0 (a * t)) /
    besselJ (0 + 1) (a : ℂ) ^ 2 = 2 * u₀ / ((a : ℂ) * besselJ 1 (a : ℂ))
  rw [hint]
  simp only [F, mul_one, mul_zero, ofReal_zero, ofReal_one, zero_mul, sub_zero, zero_add]
  field_simp [haC, hn]

end DLMF.WaveEquation
