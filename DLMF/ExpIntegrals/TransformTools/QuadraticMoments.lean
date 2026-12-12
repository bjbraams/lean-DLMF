/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Digamma
public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.ExpIntegrals.TransformTools.LaplaceAndFourier
import DLMF.ExpIntegrals.Representations
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import DLMF.ExpIntegrals.TransformTools.CosIntegralMoments

/-!
# Quadratic moments of exponential integrals

The squared integral of `E₁` over `(0, ∞)` (DLMF 6.14.4), by integration by parts and explicit
antiderivatives, and the auxiliary-function sums used for DLMF §6.15, evaluated through Binet's
formulas: the digamma kernel integral DLMF 5.9.15 (`DLMF.Gamma.digamma_coth`) and Binet's second
formula DLMF 5.9.10 (`DLMF.Gamma.log_Gamma_binet_arctan`). The squared and product integrals of `Ci`
and `Si - π/2` live in `DLMF.ExpIntegrals.TransformTools.CosIntegralMoments`.

## Main definitions

* `ExpIntegralTransforms.realSinIntegralAuxiliaryF`,
  `ExpIntegralTransforms.realSinIntegralAuxiliaryG`: the real auxiliary functions
  `f(x)`, `g(x)` as Laplace integrals.

## Main results

* `ExpIntegralTransforms.integral_realE1_sq`: `∫₀^∞ E₁(t)² dt = 2 log 2`.
* `ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryG`,
  `ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryF`: alternating sums
  of the auxiliary functions as Fermi-type integrals.
* `ExpIntegralTransforms.binetKernel_eq`, `ExpIntegralTransforms.arctanKernel_eq`,
  `ExpIntegralTransforms.integral_log_eq'`: evaluation of the resulting kernels through Binet's
  formulas.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

/-- `∫₀^∞ E₁(t)² dt = 2 log 2`. -/
theorem ExpIntegralTransforms.integral_realE1_sq : ∫ t in Ioi (0:ℝ),
    ExpIntegralTransforms.realE1 t ^ 2 = 2 * Real.log 2 := by
  have hF0 : ContinuousWithinAt (fun t => t * ExpIntegralTransforms.realE1 t ^ 2) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have := ExpIntegralTransforms.tendsto_mul_sq_add_log
        (c := fun t => Real.expIntegralEin t - Real.eulerMascheroniConstant)
      (ExpIntegralTransforms.continuous_expIntegralEin.sub continuous_const) (-1)
    simp only [zero_mul]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [ExpIntegralTransforms.realE1]; ring
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t => t * ExpIntegralTransforms.realE1 t ^ 2)
      (ExpIntegralTransforms.realE1 x ^ 2 - 2 *
          (Real.exp (-x) * ExpIntegralTransforms.realE1 x)) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    refine ((hasDerivAt_id x).mul
        ((ExpIntegralTransforms.hasDerivAt_realE1 hx0).pow 2)).congr_deriv ?_
    simp only [id, one_mul, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hl : Tendsto (fun t => t * ExpIntegralTransforms.realE1 t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0:ℝ) < t := by linarith
    have h := ExpIntegralTransforms.realE1_le_recip ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc t * |ExpIntegralTransforms.realE1 t| ^ 2 ≤ t * (1 / t) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) ht0.le
      _ = 1 / id t := by simp only [id]; field_simp
  have hint := ExpIntegralTransforms.integrableOn_realE1_sq.sub
      (ExpIntegralTransforms.integrableOn_exp_mul_realE1.const_mul 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hF0 hd hint hl
  rw [integral_sub ExpIntegralTransforms.integrableOn_realE1_sq
      (ExpIntegralTransforms.integrableOn_exp_mul_realE1.const_mul 2),
    integral_const_mul] at h
  simp only [zero_mul, sub_zero] at h
  have hL : ∫ t in Ioi (0:ℝ), Real.exp (-t) * ExpIntegralTransforms.realE1 t = Real.log 2 := by
    have h2 := (ExpIntegralTransforms.laplace_E1 (a := 1) (by simp)).2
    simp only [one_ne_zero, ite_false, div_one] at h2
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => ((Real.exp (-t) * ExpIntegralTransforms.realE1 t : ℝ) : ℂ)) (fun t ht => by
        rw [ExpIntegralTransforms.E1_ofReal (show (0:ℝ) < t from ht)]; push_cast; ring_nf),
      integral_complex_ofReal, show (1:ℂ) + 1 = ((2:ℝ):ℂ) by norm_num,
      ← ofReal_log (by norm_num), ofReal_inj] at h2
    exact h2
  linarith

/-- `e^y - 1 ≥ y e^{y/2}` for `y ≥ 0`. -/
theorem ExpIntegralTransforms.exp_sub_one_ge {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (y / 2) ≤
    Real.exp y - 1 := by
  have h := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ y / 2)
  rw [Real.sinh_eq] at h
  have e1 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (y / 2)
  nlinarith

/-- `e^y - 1 > 0` for `y > 0`. -/
theorem ExpIntegralTransforms.exp_sub_one_pos {y : ℝ} (hy : 0 < y) : 0 < Real.exp y - 1 :=
  sub_pos.2 (Real.one_lt_exp_iff.2 hy)

/-- Integrability of the Binet kernel `t/((t²+x²)(e^{ct} - 1))` on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_binetKernel {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    IntegrableOn (fun t => t / ((t ^ 2 + x ^ 2) * (Real.exp (c * t) - 1))) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => (1 / (c * x ^ 2)) * Real.exp (-(c / 2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < c / 2)).const_mul _
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have : Real.exp (c * t) - 1 ≠ 0 := (ExpIntegralTransforms.exp_sub_one_pos (by positivity)).ne'
    exact (ContinuousAt.div continuousAt_id (by fun_prop) (by positivity)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have h1 := ExpIntegralTransforms.exp_sub_one_ge (by positivity : 0 ≤ c * t)
    have hp := Real.exp_pos (c * t / 2)
    have hpos : 0 < Real.exp (c * t) - 1 := ExpIntegralTransforms.exp_sub_one_pos (by positivity)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he : Real.exp (-(c / 2) * t) = (Real.exp (c * t / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [he, div_le_iff₀ (by positivity)]
    calc t = (1 / (c * x ^ 2)) * (Real.exp (c * t / 2))⁻¹ *
           (x ^ 2 * (c * t * Real.exp (c * t / 2))) := by
          field_simp
      _ ≤ (1 / (c * x ^ 2)) * (Real.exp (c * t / 2))⁻¹ *
          ((t ^ 2 + x ^ 2) * (Real.exp (c * t) - 1)) := by
          gcongr
          · nlinarith

/-- Binet-kernel integral via the digamma function (DLMF 5.9.15, `DLMF.Gamma.digamma_coth`). -/
theorem ExpIntegralTransforms.binetKernel_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∫ t in Ioi (0:ℝ), t / ((t ^ 2 + x ^ 2) * (Real.exp (c * t) - 1)) =
      (Real.log (x * c / (2 * π)) - 1 / (2 * (x * c / (2 * π))) -
        Real.digamma (x * c / (2 * π))) / 2 := by
  set y := x * c / (2 * π) with hy
  have hy0 : 0 < y := by positivity
  have hd := DLMF.Gamma.digamma_coth hy0
  set lam := 2 * π / c with hlam
  have hlam0 : 0 < lam := by positivity
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ => t / ((t ^ 2 + x ^ 2) * (Real.exp (c * t) - 1))) 0 hlam0
  simp only [mul_zero, smul_eq_mul] at hsub
  have hJ : ∫ t in Ioi (0:ℝ), t / ((t ^ 2 + x ^ 2) * (Real.exp (c * t) - 1)) =
      ∫ s in Ioi (0:ℝ), s / ((s ^ 2 + y ^ 2) * (Real.exp (2 * π * s) - 1)) := by
    rw [← mul_inv_cancel_left₀ hlam0.ne' (∫ t in Ioi (0:ℝ), _), ← hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0:ℝ) < s := hs
    have hcl : c * (lam * s) = 2 * π * s := by rw [hlam]; field_simp
    have hne : Real.exp (2 * π * s) - 1 ≠ 0 :=
        (ExpIntegralTransforms.exp_sub_one_pos (by positivity)).ne'
    rw [hcl, hy, hlam]
    field_simp
  rw [hJ]
  linarith

/-- `ψ(2) = 1 - γ`. -/
theorem ExpIntegralTransforms.digamma_two : Real.digamma 2 = 1 -
    Real.eulerMascheroniConstant := by
  have := Real.digamma_apply_add_one (x := 1) (Gamma.Real.ne_neg_natCast_of_pos one_pos)
  norm_num at this
  rw [this, Real.digamma_one]; ring

/-- The real auxiliary function `g(x) = ∫₀^∞ u e^{-xu}/(u²+1) du`. -/
@[expose]
noncomputable def ExpIntegralTransforms.realSinIntegralAuxiliaryG (x : ℝ) : ℝ := ∫ u in Ioi (0:ℝ), u
    *
    Real.exp (-x * u) / (u ^ 2 + 1)

/-- The auxiliary function `g(x)` is real for `x > 0` and equals
`ExpIntegralTransforms.realSinIntegralAuxiliaryG x`.
-/
theorem ExpIntegralTransforms.sinIntegralAuxiliaryG_ofReal {x : ℝ} (hx : 0 < x) :
    sinIntegralAuxiliaryG x =
    (ExpIntegralTransforms.realSinIntegralAuxiliaryG x : ℂ) := by
  rw [(ExpIntegralAuxiliary.ofReal_laplace_Ioi hx).2,
      ExpIntegralTransforms.realSinIntegralAuxiliaryG,
      ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  push_cast; ring_nf

/-- `Ci(x) = -g(x) cos x` when `sin x = 0`, `x > 0`. -/
theorem ExpIntegralTransforms.cosIntegral_of_sin_eq_zero {x : ℝ} (hx : 0 < x)
    (hs : Real.sin x = 0) :
    Real.cosIntegral x = -ExpIntegralTransforms.realSinIntegralAuxiliaryG x * Real.cos x := by
  have h := cosIntegral_eq_auxiliary (x:ℂ)
  rw [cosIntegral_ofReal hx, ExpIntegralTransforms.sinIntegralAuxiliaryG_ofReal hx, ← ofReal_sin,
      hs,
      ← ofReal_cos] at h
  have : ((Real.cosIntegral x : ℝ) : ℂ) =
      ((-ExpIntegralTransforms.realSinIntegralAuxiliaryG x * Real.cos x : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact_mod_cast this

/-- `0 ≤ g(x) ≤ 1/x²` for `x > 0`. -/
theorem ExpIntegralTransforms.realSinIntegralAuxiliaryG_nonneg_le {x : ℝ} (hx : 0 < x) : 0 ≤
    ExpIntegralTransforms.realSinIntegralAuxiliaryG x ∧
        ExpIntegralTransforms.realSinIntegralAuxiliaryG x ≤ 1 / x ^ 2 := by
  have hb := DLMF.Gamma.integrableOn_mul_exp_neg_mul hx
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have : (0:ℝ) < u := hu
    positivity
  · rw [← DLMF.Gamma.integral_mul_exp_neg_mul hx, ExpIntegralTransforms.realSinIntegralAuxiliaryG]
    refine setIntegral_mono_on ?_ hb measurableSet_Ioi fun u hu => ?_
    · refine hb.mono' ((Continuous.div (by fun_prop) (by fun_prop)
        (fun u => by positivity)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0:ℝ) < u := hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (by nlinarith)
    · have hu0 : (0:ℝ) < u := hu
      exact div_le_self (by positivity) (by nlinarith)

/-- Alternating sum `Σ (-1)ⁿ g(c(n+1))` as a Fermi-type integral, via the Laplace representation
  of `g`. -/
theorem ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryG {c : ℝ} (hc : 0 < c) :
    HasSum (fun n : ℕ => (-1) ^ n * ExpIntegralTransforms.realSinIntegralAuxiliaryG (c * (n + 1)))
      (∫ u in Ioi (0:ℝ), u / ((u ^ 2 + 1) * (Real.exp (c * u) + 1))) := by
  set F : ℕ → ℝ → ℝ := fun n u => (-1) ^ n * (u * Real.exp (-(c * (n + 1)) * u) / (u ^ 2 + 1))
  have hx : ∀ n : ℕ, 0 < c * (n + 1) := fun n => by positivity
  have hgi : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u * Real.exp (-(c * (n + 1)) * u) / (u ^ 2 + 1))
      (Ioi 0) := fun n => by
    have hb := DLMF.Gamma.integrableOn_mul_exp_neg_mul (hx n)
    refine hb.mono' ((Continuous.div (by fun_prop) (by fun_prop)
        (fun u => by positivity)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith)
  have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hgi n).const_mul _
  have hFn : ∀ n, ∫ u in Ioi (0:ℝ), ‖F n u‖ =
      ExpIntegralTransforms.realSinIntegralAuxiliaryG (c * (n + 1)) := fun n => by
    rw [ExpIntegralTransforms.realSinIntegralAuxiliaryG]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0:ℝ) < u := hu
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hFv : ∀ n, ∫ u in Ioi (0:ℝ), F n u = (-1) ^ n *
      ExpIntegralTransforms.realSinIntegralAuxiliaryG (c * (n + 1)) := fun n => by
    simp only [F]; rw [integral_const_mul, ExpIntegralTransforms.realSinIntegralAuxiliaryG]
  have hsumN : Summable fun n => ∫ u in Ioi (0:ℝ), ‖F n u‖ := by
    simp_rw [hFn]
    have hs : Summable fun n : ℕ => 1 / (c * ((n:ℝ) + 1)) ^ 2 := by
      have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine (h1.mul_left (1 / c ^ 2)).congr fun n => ?_
      push_cast; field_simp
    exact hs.of_nonneg_of_le (fun n => (ExpIntegralTransforms.realSinIntegralAuxiliaryG_nonneg_le
        (hx n)).1)
      (fun n => (ExpIntegralTransforms.realSinIntegralAuxiliaryG_nonneg_le (hx n)).2)
  have key := integral_tsum_of_summable_integral_norm hFi hsumN
  have hsum : Summable fun n => ∫ u in Ioi (0:ℝ), F n u := by
    refine Summable.of_norm_bounded hsumN fun n => ?_
    exact norm_integral_le_integral_norm _
  simp_rw [← hFv]
  convert hsum.hasSum using 1
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  set q := Real.exp (-(c * u)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hg := (hasSum_geometric_of_abs_lt_one (r := -q)
      (by rw [abs_neg, abs_of_pos hq0]; exact hq1)).mul_left
    (u * q / (u ^ 2 + 1))
  have hterm : ∀ n : ℕ, F n u = u * q / (u ^ 2 + 1) * (-q) ^ n := fun n => by
    simp only [F]
    rw [show -(c * ((n:ℝ) + 1)) * u = ((n + 1 : ℕ) : ℝ) * (-(c * u)) by push_cast; ring,
      Real.exp_nat_mul, ← hq, neg_pow]
    ring
  simp_rw [hterm]
  rw [hg.tsum_eq]
  have he : Real.exp (c * u) = q⁻¹ := by rw [hq, Real.exp_neg, inv_inv]
  rw [he, show (1 - -q) = 1 + q by ring]
  field_simp

/-- Rewrite of the Fermi-type kernel in terms of two Bose-type (Binet) kernels. -/
theorem ExpIntegralTransforms.integral_fermi {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0:ℝ), u / ((u ^ 2 + 1) * (Real.exp (c * u) + 1)) =
      (∫ u in Ioi (0:ℝ), u / ((u ^ 2 + 1 ^ 2) * (Real.exp (c * u) - 1))) -
        2 * ∫ u in Ioi (0:ℝ), u / ((u ^ 2 + 1 ^ 2) * (Real.exp ((2 * c) * u) - 1)) := by
  rw [← integral_const_mul,
      ← integral_sub (ExpIntegralTransforms.integrableOn_binetKernel hc one_pos)
    ((ExpIntegralTransforms.integrableOn_binetKernel (by positivity : 0 < 2 * c)
        one_pos).const_mul 2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  have h1 := ExpIntegralTransforms.exp_sub_one_pos (by positivity : 0 < c * u)
  have h2 : Real.exp ((2 * c) * u) = Real.exp (c * u) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h3 : Real.exp (c * u) ^ 2 - 1 = (Real.exp (c * u) - 1) * (Real.exp (c * u) + 1) := by ring
  rw [h3]
  have h4 : Real.exp (c * u) + 1 ≠ 0 := by positivity
  have h5 : Real.exp (c * u) - 1 ≠ 0 := h1.ne'
  have h6 : u ^ 2 + 1 ^ 2 ≠ 0 := by positivity
  generalize Real.exp (c * u) = E at h4 h5 ⊢
  field_simp
  ring

/-- The real auxiliary function `f(x) = ∫₀^∞ e^{-xu}/(u²+1) du`. -/
@[expose]
noncomputable def ExpIntegralTransforms.realSinIntegralAuxiliaryF (x : ℝ) : ℝ := ∫ u in Ioi (0:ℝ),
    Real.exp (-x * u) / (u ^ 2 + 1)

/-- The auxiliary function `f(x)` is real for `x > 0` and equals
`ExpIntegralTransforms.realSinIntegralAuxiliaryF x`.
-/
theorem ExpIntegralTransforms.sinIntegralAuxiliaryF_ofReal {x : ℝ} (hx : 0 < x) :
    sinIntegralAuxiliaryF x =
    (ExpIntegralTransforms.realSinIntegralAuxiliaryF x : ℂ) := by
  rw [(ExpIntegralAuxiliary.ofReal_laplace_Ioi hx).1,
      ExpIntegralTransforms.realSinIntegralAuxiliaryF,
      ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  push_cast; ring_nf

/-- `Si(x) - π/2 = -f(x) cos x` when `sin x = 0`, `x > 0`. -/
theorem ExpIntegralTransforms.sinIntegralTail_of_sin_eq_zero {x : ℝ} (hx : 0 < x)
    (hs : Real.sin x = 0) :
    Real.sinIntegral x - π / 2 = -ExpIntegralTransforms.realSinIntegralAuxiliaryF x * Real.cos x :=
        by
  have h := sinIntegral_eq_auxiliary (x:ℂ)
  rw [sinIntegral_ofReal, ExpIntegralTransforms.sinIntegralAuxiliaryF_ofReal hx, ← ofReal_sin, hs,
      ofReal_zero,
      mul_zero, sub_zero] at h
  have : ((Real.sinIntegral x - π / 2 : ℝ) : ℂ) =
      ((-ExpIntegralTransforms.realSinIntegralAuxiliaryF x * Real.cos x : ℝ) : ℂ) := by
    push_cast; rw [h]; ring
  exact_mod_cast this

/-- Integrability of `e^{-xu}/(u²+1)` on `(0, ∞)` for `x > 0`. -/
theorem ExpIntegralTransforms.integrableOn_realSinIntegralAuxiliaryF_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => Real.exp (-x * u) / (u ^ 2 + 1)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hx).mono' ((Continuous.div (by fun_prop) (by fun_prop)
    (fun u => by positivity)).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg u])

/-- `0 ≤ f(x) ≤ 1/x` for `x > 0`. -/
theorem ExpIntegralTransforms.realSinIntegralAuxiliaryF_nonneg_le {x : ℝ} (hx : 0 < x) : 0 ≤
    ExpIntegralTransforms.realSinIntegralAuxiliaryF x ∧
        ExpIntegralTransforms.realSinIntegralAuxiliaryF x ≤ 1 / x := by
  have hb := exp_neg_integrableOn_Ioi 0 hx
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun u _ => by positivity
  · have hv : ∫ u in Ioi (0:ℝ), Real.exp (-x * u) = 1 / x := by
      have := integral_exp_mul_Ioi (a := -x) (by linarith) 0
      simp only [mul_zero, Real.exp_zero] at this
      rw [this]; field_simp
    rw [← hv, ExpIntegralTransforms.realSinIntegralAuxiliaryF]
    exact setIntegral_mono_on (ExpIntegralTransforms.integrableOn_realSinIntegralAuxiliaryF_kernel
        hx) hb
        measurableSet_Ioi fun u _ =>
      div_le_self (by positivity) (by nlinarith [sq_nonneg u])

/-- Alternating sum `Σ (-1)ⁿ f(c(n+1))/(n+1)` as an integral of `log(1 + e^{-cu})/(u²+1)`. -/
theorem ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryF {c : ℝ} (hc : 0 < c) :
    HasSum (fun n : ℕ => (-1) ^ n * ExpIntegralTransforms.realSinIntegralAuxiliaryF (c * (n + 1)) /
        (n + 1))
      (∫ u in Ioi (0:ℝ), Real.log (1 + Real.exp (-(c * u))) / (u ^ 2 + 1)) := by
  set F : ℕ → ℝ → ℝ := fun n u =>
    (-1) ^ n / (n + 1) * (Real.exp (-(c * (n + 1)) * u) / (u ^ 2 + 1))
  have hx : ∀ n : ℕ, 0 < c * (n + 1) := fun n => by positivity
  have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    (ExpIntegralTransforms.integrableOn_realSinIntegralAuxiliaryF_kernel (hx n)).const_mul _
  have hFn : ∀ n : ℕ, ∫ u in Ioi (0:ℝ), ‖F n u‖ = ExpIntegralTransforms.realSinIntegralAuxiliaryF (c
      * (n + 1)) /
      (n + 1) := fun n => by
    rw [ExpIntegralTransforms.realSinIntegralAuxiliaryF, div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_pos (by positivity : (0:ℝ) < (n:ℝ) + 1), abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : (0:ℝ) < u ^ 2 + 1)]
    ring
  have hFv : ∀ n : ℕ, ∫ u in Ioi (0:ℝ), F n u = (-1) ^ n *
      ExpIntegralTransforms.realSinIntegralAuxiliaryF (c * (n + 1)) / (n + 1) :=
    fun n => by
      simp only [F]
      rw [integral_const_mul, ExpIntegralTransforms.realSinIntegralAuxiliaryF]
      ring
  have hsumN : Summable fun n => ∫ u in Ioi (0:ℝ), ‖F n u‖ := by
    simp_rw [hFn]
    have hs : Summable fun n : ℕ => 1 / c * (1 / ((n:ℝ) + 1) ^ 2) := by
      have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine (h1.mul_left (1 / c)).congr fun n => ?_
      push_cast; ring
    refine hs.of_nonneg_of_le
        (fun n => div_nonneg (ExpIntegralTransforms.realSinIntegralAuxiliaryF_nonneg_le (hx n)).1
            (by positivity))
      (fun n => ?_)
    have := (ExpIntegralTransforms.realSinIntegralAuxiliaryF_nonneg_le (hx n)).2
    calc ExpIntegralTransforms.realSinIntegralAuxiliaryF (c * (n + 1)) / (n + 1) ≤ 1 / (c * (n + 1))
        / (n + 1) :=
          div_le_div_of_nonneg_right this (by positivity)
      _ = 1 / c * (1 / ((n:ℝ) + 1) ^ 2) := by field_simp
  have key := integral_tsum_of_summable_integral_norm hFi hsumN
  have hsum : Summable fun n => ∫ u in Ioi (0:ℝ), F n u :=
    Summable.of_norm_bounded hsumN fun n => norm_integral_le_integral_norm _
  simp_rw [← hFv]
  convert hsum.hasSum using 1
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  set q := Real.exp (-(c * u)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hg := ((Real.hasSum_pow_div_log_of_abs_lt_one (x := -q)
    (by rw [abs_neg, abs_of_pos hq0]; exact hq1)).neg).mul_left (1 / (u ^ 2 + 1))
  have hterm : ∀ n : ℕ, F n u = 1 / (u ^ 2 + 1) * -((-q) ^ (n + 1) / (n + 1)) := fun n => by
    simp only [F]
    rw [show -(c * ((n:ℝ) + 1)) * u = ((n + 1 : ℕ) : ℝ) * (-(c * u)) by push_cast; ring,
      Real.exp_nat_mul, ← hq, neg_pow (q) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  simp_rw [hterm]
  rw [hg.tsum_eq, neg_neg, sub_neg_eq_add]
  ring

/-- `0 ≤ log(1 + e^{-y}) ≤ e^{-y}`. -/
theorem ExpIntegralTransforms.log_one_add_exp_le (y : ℝ) :
    0 ≤ Real.log (1 + Real.exp (-y)) ∧ Real.log (1 + Real.exp (-y)) ≤ Real.exp (-y) := by
  have hp := Real.exp_pos (-y)
  exact ⟨Real.log_nonneg (by linarith), by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-y)); linarith⟩

/-- Integration by parts: `∫₀^∞ log(1+e^{-cu})/(u²+1) du = c ∫₀^∞ arctan u/(e^{cu}+1) du`. -/
theorem ExpIntegralTransforms.integral_log_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0:ℝ), Real.log (1 + Real.exp (-(c * u))) / (u ^ 2 + 1) =
      c * ∫ u in Ioi (0:ℝ), Real.arctan u / (Real.exp (c * u) + 1) := by
  have he := exp_neg_integrableOn_Ioi 0 hc
  have hi1 : IntegrableOn (fun u => Real.log (1 + Real.exp (-(c * u))) / (u ^ 2 + 1)) (Ioi 0) := by
    refine he.mono' ((Continuous.div (by
        exact Continuous.log (by fun_prop) (fun u => by positivity))
        (by fun_prop) (fun u => by positivity)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    obtain ⟨h1, h2⟩ := ExpIntegralTransforms.log_one_add_exp_le (c * u)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_mul]
    calc _ ≤ Real.log (1 + Real.exp (-(c * u))) := div_le_self h1 (by nlinarith)
      _ ≤ _ := h2
  have hi2 : IntegrableOn (fun u => Real.arctan u / (Real.exp (c * u) + 1)) (Ioi 0) := by
    refine (he.const_mul (π / 2)).mono' ((Continuous.div (by fun_prop) (by fun_prop)
        (fun u => by positivity)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    have ha0 : 0 ≤ Real.arctan u := Real.arctan_nonneg.2 hu0.le
    have ha1 := Real.arctan_lt_pi_div_two u
    have hp : Real.exp (-c * u) * Real.exp (c * u) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-c * u), Real.exp_pos (c * u)]
  have hd : ∀ x ∈ Ioi (0:ℝ),
      HasDerivAt (fun u => Real.arctan u * Real.log (1 + Real.exp (-(c * u))))
      (Real.log (1 + Real.exp (-(c * x))) / (x ^ 2 + 1) - c *
          (Real.arctan x / (Real.exp (c * x) + 1))) x := by
    intro x _
    have h1 := Real.hasDerivAt_arctan x
    have hin : HasDerivAt (fun u => -(c * u)) (-c) x := by
      have := ((hasDerivAt_id x).const_mul c).fun_neg
      simpa using this
    have h2 := ((hin.exp).const_add 1).log (by positivity)
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.exp_neg]
    have hq : 0 < Real.exp (c * x) := Real.exp_pos _
    generalize Real.exp (c * x) = E at hq ⊢
    have : E + 1 ≠ 0 := by positivity
    have : x ^ 2 + 1 ≠ 0 := by positivity
    have : 1 + x ^ 2 ≠ 0 := by positivity
    have : 1 + E⁻¹ ≠ 0 := by positivity
    field_simp
    ring
  have hl : Tendsto (fun u => Real.arctan u * Real.log (1 + Real.exp (-(c * u)))) atTop (𝓝 0) := by
    have hb : Tendsto (fun u : ℝ => π / 2 * Real.exp (-(c * u))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa [Function.comp_def] using this.const_mul (π / 2)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with u hu
    obtain ⟨h1, h2⟩ := ExpIntegralTransforms.log_one_add_exp_le (c * u)
    have ha0 : 0 ≤ Real.arctan u := Real.arctan_nonneg.2 hu.le
    have ha1 := Real.arctan_lt_pi_div_two u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul ha1.le h2 h1 (by positivity)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((Real.continuous_arctan.mul (Continuous.log (by fun_prop)
      (fun u => by positivity))).continuousAt.continuousWithinAt) hd
    (hi1.sub (hi2.const_mul c)) hl
  rw [integral_sub hi1 (hi2.const_mul c), integral_const_mul] at h
  simp at h
  linarith

/-- Integrability of `arctan u/(e^{cu} - 1)` on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_arctanKernel {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u => Real.arctan u / (Real.exp (c * u) - 1)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => (1 / c) * Real.exp (-(c / 2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < c / 2)).const_mul _
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have : Real.exp (c * t) - 1 ≠ 0 := (ExpIntegralTransforms.exp_sub_one_pos (by positivity)).ne'
    exact (Real.continuous_arctan.continuousAt.div
      (by fun_prop : ContinuousAt (fun u => Real.exp (c * u) - 1) t) this).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have h1 := ExpIntegralTransforms.exp_sub_one_ge (by positivity : 0 ≤ c * t)
    have hp := Real.exp_pos (c * t / 2)
    have hpos : 0 < Real.exp (c * t) - 1 := ExpIntegralTransforms.exp_sub_one_pos (by positivity)
    have ha0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 ht0.le
    have ha1 := Real.arctan_le_self ht0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : Real.exp (-(c / 2) * t) = (Real.exp (c * t / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [he, div_le_iff₀ hpos]
    calc Real.arctan t ≤ t := ha1
      _ = (1 / c) * (Real.exp (c * t / 2))⁻¹ * (c * t * Real.exp (c * t / 2)) := by field_simp
      _ ≤ (1 / c) * (Real.exp (c * t / 2))⁻¹ * (Real.exp (c * t) - 1) := by gcongr

/-- Binet's second formula (DLMF 5.9.10, `DLMF.Gamma.log_Gamma_binet_arctan`) in rescaled form. -/
theorem ExpIntegralTransforms.arctanKernel_eq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0:ℝ), Real.arctan u / (Real.exp (c * u) - 1) =
      2 * π / c * ((Real.log (Real.Gamma (c / (2 * π))) - (c / (2 * π) - 1 / 2) *
        Real.log (c / (2 * π)) + c / (2 * π) - 1 / 2 * Real.log (2 * π)) / 2) := by
  set y := c / (2 * π) with hy
  have hy0 : 0 < y := by positivity
  have hb := DLMF.Gamma.log_Gamma_binet_arctan hy0
  set lam := 2 * π / c with hlam
  have hlam0 : 0 < lam := by positivity
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.arctan u / (Real.exp (c * u) - 1)) 0 hlam0
  simp only [mul_zero, smul_eq_mul] at hsub
  have hJ : ∫ u in Ioi (0:ℝ), Real.arctan u / (Real.exp (c * u) - 1) =
      lam * ∫ s in Ioi (0:ℝ), Real.arctan (s / y) / (Real.exp (2 * π * s) - 1) := by
    rw [← mul_inv_cancel_left₀ hlam0.ne' (∫ t in Ioi (0:ℝ), _), ← hsub]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hcl : c * (lam * s) = 2 * π * s := by rw [hlam]; field_simp
    have hsl : lam * s = s / y := by rw [hlam, hy]; field_simp
    rw [hcl, hsl]
  rw [hJ]
  congr 1
  linarith

/-- `∫₀^∞ log(1+e^{-cu})/(u²+1) du` through Binet's second formula. -/
theorem ExpIntegralTransforms.integral_log_eq' {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0:ℝ), Real.log (1 + Real.exp (-(c * u))) / (u ^ 2 + 1) =
      c * ((∫ u in Ioi (0:ℝ), Real.arctan u / (Real.exp (c * u) - 1)) -
        2 * ∫ u in Ioi (0:ℝ), Real.arctan u / (Real.exp ((2 * c) * u) - 1)) := by
  rw [ExpIntegralTransforms.integral_log_eq hc]
  congr 1
  rw [← integral_const_mul, ← integral_sub (ExpIntegralTransforms.integrableOn_arctanKernel hc)
    ((ExpIntegralTransforms.integrableOn_arctanKernel (by positivity : 0 < 2 * c)).const_mul 2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  have h1 := ExpIntegralTransforms.exp_sub_one_pos (by positivity : 0 < c * u)
  have h2 : Real.exp ((2 * c) * u) = Real.exp (c * u) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h4 : Real.exp (c * u) + 1 ≠ 0 := by positivity
  have h5 : Real.exp (c * u) - 1 ≠ 0 := h1.ne'
  generalize Real.exp (c * u) = E at h4 h5 ⊢
  have h6 : E ^ 2 - 1 ≠ 0 := by
    rw [show E ^ 2 - 1 = (E - 1) * (E + 1) by ring]; exact mul_ne_zero h5 h4
  field_simp
  ring

end DLMF.Confluent

end
