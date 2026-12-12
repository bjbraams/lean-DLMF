/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.ErrorFunctions.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.ErrorFunctions.IntegralTools
import DLMF.ErrorFunctions.Relations
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Core.ImproperIntegrals
import DLMF.ErrorFunctions.AnalyticProperties
import Carlson.Elliptic.Addition
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import DLMF.ErrorFunctions.Integrals.GaussianTools

/-!
# Gaussian and Cauchy representations of error functions (DLMF §7.7)

Integral representations of `erf`, the Goodwin–Staton integral and the Fresnel auxiliary
functions: quadratic Gaussian integrals and their tails, and Laplace-type representations. The
rational Gaussian integral for `erfc` and the Cauchy transform of the Gaussian (DLMF 7.7.1,
7.7.2) live in `DLMF.ErrorFunctions.Integrals.GaussianTools`.

## Main results

* `gaussian_fourier_halfLine`, `gaussian_sqrt_laplace`: DLMF 7.7.3, 7.7.4.
* `erf_squared_integral`: DLMF 7.7.5.
* `gaussian_quadratic_tail`, `gaussian_reciprocal_tail`, `gaussian_reciprocal_integral`:
  Gaussian integrals with quadratic and reciprocal exponents (DLMF 7.7.6–7.7.8).
* `erf_primitive`: the primitive of `erf` (DLMF 7.7.9).
* `fresnelAuxiliaryFComplex_laplace_integral`, `fresnelAuxiliaryGComplex_laplace_integral`: Laplace
  forms of the Fresnel auxiliary functions (DLMF 7.7.10, 7.7.11).
* `FresnelAuxiliary.contour_tail`: the contour representation of `g + i f` (DLMF 7.7.12).
* `goodwinStatonG_dawson`: the Goodwin–Staton integral in terms of Dawson's function and the
  exponential integral (DLMF 7.5.13).

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- Dominated continuity of the defining integral along a vertical line in the right half-plane. -/
theorem tendsto_goodwinStatonG_vertical {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => goodwinStatonG ((x:ℂ)+I*ε)) (𝓝 0) (𝓝 (goodwinStatonG x)) := by
  unfold goodwinStatonG
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t^2)/x)
    (Eventually.of_forall fun ε => (integrable_goodwinStatonG (z := (x:ℂ)+I*ε)
      (Or.inl (by simpa using hx))).aestronglyMeasurable) ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t ht => ?_)
    have hb : x ≤ ‖(t:ℂ)+((x:ℂ)+I*ε)‖ := by
      have h := re_le_norm ((t:ℂ)+((x:ℂ)+I*ε))
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
        sub_zero, add_zero] at h
      have ht : 0 < t := ht
      linarith
    rw [norm_div, Complex.norm_exp]
    simp only [← ofReal_pow, neg_re, ofReal_re]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx hb
  · convert ((integrable_exp_neg_mul_sq one_pos).div_const x).integrableOn (s := Ioi (0:ℝ)) using 1;
        norm_num [IntegrableOn]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht : 0 < t := ht
    have hn : (t:ℂ)+(x:ℂ) ≠ 0 := by exact_mod_cast (show t+x ≠ 0 by linarith)
    have hc : ContinuousAt (fun ε : ℝ => exp (-(t:ℂ)^2)/((t:ℂ)+((x:ℂ)+I*ε))) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simpa using hn
    simpa using hc.tendsto

/-- The Goodwin–Staton integral in terms of Dawson's function and the exponential integral. -/
@[dlmf 7.5.E13]
theorem goodwinStatonG_dawson {x : ℝ} (hx : 0 < x) :
    goodwinStatonG x=Real.sqrt π*dawsonF x-Real.exp (-x^2)/2*Real.expIntegralEi (x^2) := by
  let p : ℝ → ℂ := fun ε => (x:ℂ)+I*ε
  let F : ℂ → ℂ := fun z => Real.sqrt π*dawsonF z - exp (-z^2)/2*
    (Real.eulerMascheroniConstant+2*log z-expIntegralEin (-z^2))
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hlog : ContinuousAt (fun ε => log (p ε)) 0 := by
    apply ContinuousAt.comp (g := log) ?_ hp.continuousAt
    apply continuousAt_clog
    left
    simpa [p] using hx
  have hc : ContinuousAt (fun ε => F (p ε)) 0 := by
    have hD : Continuous (fun ε => dawsonF (p ε)) := differentiable_dawsonF.continuous.comp hp
    have hE : Continuous (fun ε => expIntegralEin (-(p ε)^2)) :=
      differentiable_expIntegralEin.continuous.comp (by fun_prop)
    dsimp only [F]
    exact (continuousAt_const.mul hD.continuousAt).sub
      ((show ContinuousAt (fun ε => exp (-(p ε)^2)/2) 0 by fun_prop).mul
        ((continuousAt_const.add (continuousAt_const.mul hlog)).sub hE.continuousAt))
  have hR : Tendsto (fun ε => F (p ε)) (𝓝 0) (𝓝 (F x)) := by
    simpa [p] using hc.tendsto
  have he : (fun ε : ℝ => goodwinStatonG (p ε)) =ᶠ[𝓝[>] 0] fun ε => F (p ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply goodwinStatonG_eq_Ein_of_re_pos_of_im_pos
    · simpa [p] using hx
    · simpa [p] using hε
  have h := tendsto_nhds_unique ((tendsto_goodwinStatonG_vertical hx).mono_left nhdsWithin_le_nhds)
    ((hR.mono_left nhdsWithin_le_nhds).congr' he.symm)
  have hEi : (Real.expIntegralEi (x^2):ℂ) =
      Real.eulerMascheroniConstant+2*log (x:ℂ)-expIntegralEin (-(x:ℂ)^2) := by
    have he := Real.expIntegralEi_Ein (sq_pos_of_pos hx) (ε := 1) (Or.inl rfl)
    simp only [one_mul, neg_one_mul] at he
    rw [Real.log_pow] at he
    rw [← ofReal_log hx.le]
    rw [show -(x:ℂ)^2 = ((-x^2:ℝ):ℂ) by push_cast; rfl, expIntegralEin_ofReal]
    push_cast at he ⊢
    linear_combination he
  rw [h]
  dsimp only [F]
  rw [← hEi]
  push_cast
  rfl
/-- For `Re a > 0`: `∫₀^∞ e^{-at² + 2izt} dt = (1/2)(π/a)^{1/2} e^{-z²/a} + (i/√a) F(z/√a)`
(DLMF 7.7.3). -/
@[dlmf 7.7.E3]
theorem gaussian_fourier_halfLine {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    (∫ t : ℝ in Ioi 0, exp (-a*(t : ℂ)^2+2*I*z*t))=(π/a)^(1/2 : ℂ)/2*exp
        (-z^2/a)+I/a^(1/2 : ℂ)*dawsonF (z/a^(1/2 : ℂ)) := by
  have h := integral_Ioi_exp_neg_quadratic_eq_erfc ha (-I*z) 0 0
  have hi : (fun t : ℝ => exp (-a*(t : ℂ)^2+2*I*z*t)) =
      fun t : ℝ => exp (-(a*(t : ℂ)^2+2*(-I*z)*t+0)) := by
    funext t; congr 1; ring
  rw [hi, h, cpow_half_pi_div ha]
  set r := a^(1/2 : ℂ)
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hr2 : r^2 = a := cpow_half_sq ha0
  have hrre : 0 < r.re := re_cpow_half_pos ha
  have hr0 : r ≠ 0 := fun h => by simp [h] at hrre
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set w := z/r
  have hD := (dawsonF_faddeeva w).2
  have hw : ((-I*z)^2-a*0)/a = -w^2 := by
    simp only [w]; rw [← hr2]; field_simp; ring_nf; rw [I_sq]; ring
  have harg : r*((0:ℝ):ℂ)+(-I*z)/r = -(I*w) := by simp only [w]; push_cast; ring
  have hza : -z^2/a = -w^2 := by simp only [w]; rw [← hr2]; field_simp
  rw [hw, harg, hza, erfc_neg, hD]
  have he : exp (-w^2)*exp (w^2) = 1 := by rw [← Complex.exp_add]; simp
  simp only [erfc]
  field_simp
  linear_combination erf (w*I)*I_sq

/-- For `Re a > 0`, `Re z > 0`: `∫₀^∞ e^{-at}/√(t + z²) dt = (π/a)^{1/2} e^{az²} erfc(√a z)`
(DLMF 7.7.4). -/
@[dlmf 7.7.E4]
theorem gaussian_sqrt_laplace {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)/(t+z^2)^(1/2 : ℂ))=(π/a)^(1/2 : ℂ)*exp (a*z^2)*erfc
        (a^(1/2 : ℂ)*z) := by
  set w := z^2 with hw
  set q := a^(1/2 : ℂ) with hq
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hq2 : q^2 = a := cpow_half_sq ha0
  have hqre : 0 < q.re := re_cpow_half_pos ha
  have hq0 : q ≠ 0 := fun h => by simp [h] at hqre
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmem : ∀ s : ℝ, 0 ≤ s → (s:ℂ) + w ∈ slitPlane := by
    intro s hs
    rw [mem_slitPlane_iff]
    by_cases him : z.im = 0
    · left
      have : w = ((z.re^2:ℝ):ℂ) := by
        rw [hw]; apply Complex.ext <;> simp [sq, him]
      rw [this, ← ofReal_add, ofReal_re]; nlinarith [sq_pos_of_pos hz]
    · right
      simp only [hw, add_im, ofReal_im, zero_add, sq, mul_im]
      intro h
      have : z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact him h
  set R : ℝ → ℂ := fun s => -((π/a)^(1/2 : ℂ)*erfc (q*((s:ℂ)+w)^(1/2 : ℂ))) with hR
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt R (exp (-a*((s:ℂ)+w))/((s:ℂ)+w)^(1/2 : ℂ)) s := by
    intro s hs
    have hm := hmem s hs
    have h1 : HasDerivAt (fun s : ℝ => ((s:ℂ)+w)^(1/2 : ℂ))
        ((1/2:ℂ)*((s:ℂ)+w)^((1/2:ℂ)-1)*1) s := by
      have := ((hasDerivAt_id (s:ℂ)).add_const w).cpow_const (c := (1/2:ℂ)) hm
      simpa using this.comp_ofReal
    have h2 := (hasDerivAt_erf (q*((s:ℂ)+w)^(1/2 : ℂ))).comp s (h1.const_mul q)
    have h3 := ((h2.const_sub 1).const_mul ((π/a)^(1/2 : ℂ))).neg
    convert h3 using 1
    · funext r; simp [hR, erfc]
    · have hsq : (((s:ℂ)+w)^(1/2 : ℂ))^2 = (s:ℂ)+w := cpow_half_sq (slitPlane_ne_zero hm)
      have hne : ((s:ℂ)+w)^(1/2 : ℂ) ≠ 0 := fun h => by
        rw [h] at hsq; exact slitPlane_ne_zero hm (by rw [← hsq]; ring)
      have hm1 : ((s:ℂ)+w)^((1/2:ℂ)-1) = (((s:ℂ)+w)^(1/2 : ℂ))⁻¹ := by
        rw [show (1/2:ℂ)-1 = -(1/2) by norm_num, cpow_neg]
      rw [hm1, cpow_half_pi_div ha, ← hq, mul_pow, hsq, hq2]
      field_simp
  have hlim : Tendsto R atTop (𝓝 0) := by
    have he : Tendsto (fun s : ℝ => erfc (q*((s:ℂ)+w)^(1/2 : ℂ))) atTop (𝓝 0) := by
      refine tendsto_erfc_zero_of_re_sq ?_ ?_
      · filter_upwards [eventually_ge_atTop (max 0 (-w.re))] with s hs
        have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs
        have hm := hmem s hs0
        refine re_mul_pos_of_re_sq_pos hqre (by rw [hq2]; exact ha)
          (Carlson.re_cpow_half_pos hm) ?_
        rw [cpow_half_sq (slitPlane_ne_zero hm)]
        simp; linarith [le_max_right 0 (-w.re)]
      · have h0 : Tendsto (fun s : ℝ => a.re*s + (a*w).re) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop' ha)
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with s hs
        rw [mul_pow, cpow_half_sq (slitPlane_ne_zero (hmem s hs)), hq2, mul_add, add_re,
          re_mul_ofReal]
    have := he.const_mul ((π/a)^(1/2 : ℂ))
    simpa [hR] using this.neg
  obtain ⟨m, hm0, hmb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s : ℝ, 0 ≤ s → m ≤ ‖(s:ℂ)+w‖ := by
    rcases mem_slitPlane_iff.mp (by simpa using hmem 0 le_rfl) with h | h
    · refine ⟨w.re, h, fun s hs => ?_⟩
      have := Complex.re_le_norm ((s:ℂ)+w)
      simp only [add_re, ofReal_re] at this
      linarith
    · refine ⟨|w.im|, abs_pos.mpr h, fun s _ => ?_⟩
      have := Complex.abs_im_le_norm ((s:ℂ)+w)
      simpa using this
  have hint : IntegrableOn (fun s : ℝ => exp (-a*((s:ℂ)+w))/((s:ℂ)+w)^(1/2 : ℂ)) (Ioi 0) := by
    have hg : IntegrableOn (fun s : ℝ => Real.exp (-(a*w).re)/Real.sqrt m * Real.exp (-a.re*s))
        (Ioi 0) := (exp_neg_integrableOn_Ioi 0 ha).const_mul _
    refine hg.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      have hs : (0:ℝ) < s := hs
      have hm := hmem s hs.le
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.div (by fun_prop) ?_ ?_
      · have hc : ContinuousAt (fun y : ℂ => y^(1/2:ℂ)) ((s:ℂ)+w) := continuousAt_cpow_const hm
        exact hc.comp (f := fun s : ℝ => (s:ℂ)+w) (by fun_prop)
      · intro h
        have := cpow_half_sq (slitPlane_ne_zero hm)
        rw [h] at this; exact slitPlane_ne_zero hm (by rw [← this]; ring)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      have hs : (0:ℝ) < s := hs
      rw [norm_div, Complex.norm_exp, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,
        norm_cpow_real, ← Real.sqrt_eq_rpow]
      have hre : (-a*((s:ℂ)+w)).re = -(a*w).re + -a.re*s := by
        rw [neg_mul, neg_re, mul_add, add_re, mul_comm a (s:ℂ), re_ofReal_mul]; ring
      rw [hre, Real.exp_add]
      have hsq : Real.sqrt m ≤ Real.sqrt ‖(s:ℂ)+w‖ := Real.sqrt_le_sqrt (hmb s hs.le)
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
      calc Real.exp (-(a*w).re) * Real.exp (-a.re*s) / Real.sqrt ‖(s:ℂ)+w‖
          ≤ Real.exp (-(a*w).re) * Real.exp (-a.re*s) / Real.sqrt m := by gcongr
        _ = _ := by ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0 le_rfl).continuousAt.continuousWithinAt
    (fun s hs => hd s (le_of_lt hs)) hint hlim
  have hL : (∫ t : ℝ in Ioi 0, exp (-a*t)/(t+z^2)^(1/2 : ℂ)) =
      exp (a*w) * ∫ s : ℝ in Ioi 0, exp (-a*((s:ℂ)+w))/((s:ℂ)+w)^(1/2 : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← hw, mul_div_assoc', ← Complex.exp_add]; congr 2; ring
  rw [hL, hI]
  simp only [hR, ofReal_zero, zero_add, zero_sub, neg_neg, hw, sq_cpow_half hz]
  ring

/-- The parametric integral `∫₀¹ e^{-a(1+t²)}/(1+t²) dt` is entire, with derivative
`-∫₀¹ e^{-a(1+t²)} dt`. -/
theorem hasDerivAt_integral_exp_div_one_add_sq (a0 : ℂ) :
    HasDerivAt (fun a : ℂ => ∫ t : ℝ in (0:ℝ)..1, exp (-a*(1+(t:ℂ)^2))/(1+(t:ℂ)^2))
      (∫ t : ℝ in (0:ℝ)..1, -exp (-a0*(1+(t:ℂ)^2))) a0 := by
  have hpos (t : ℝ) : (1+(t:ℂ)^2) ≠ 0 := by
    have : (1+(t:ℂ)^2) = ((1+t^2:ℝ):ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (0:ℝ) < 1+t^2).ne'
  set C : ℝ := Real.exp (2*(‖a0‖+1))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun a (t : ℝ) => -exp (-a*(1+(t:ℂ)^2))) (Metric.ball_mem_nhds a0 one_pos)
    (Eventually.of_forall fun a => (by fun_prop : Continuous fun t : ℝ =>
      exp (-a*(1+(t:ℂ)^2))/(1+(t:ℂ)^2)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun t : ℝ =>
      exp (-a0*(1+(t:ℂ)^2))/(1+(t:ℂ)^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => -exp (-a0*(1+(t:ℂ)^2))).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_neg, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg]
    have h1 : ‖(1+(t:ℂ)^2)‖ ≤ 2 := by
      rw [show (1+(t:ℂ)^2) = ((1+t^2:ℝ):ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      nlinarith [ht.1, ht.2]
    have h2 : ‖x‖ ≤ ‖a0‖+1 := by
      have := Metric.mem_ball.mp hx
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le x a0]
    calc ‖x‖*‖(1+(t:ℂ)^2)‖ ≤ (‖a0‖+1)*2 := by gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun t _ x _ => ?_
    have h := ((hasDerivAt_id x).neg.mul_const (1+(t:ℂ)^2)).cexp.div_const (1+(t:ℂ)^2)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp [hpos t]

/-- `∫₀¹ e^{-a t²} dt = (√π/2) erf(√a)/√a` for `a ≠ 0` with `w² = a`. -/
theorem integral_exp_neg_mul_sq_zero_one {w : ℂ} (hw : w ≠ 0) :
    (∫ t : ℝ in (0:ℝ)..1, exp (-w^2*(t:ℂ)^2)) = Real.sqrt π/2*erf w/w := by
  have h := erf_complex_segment_integral w
  have hp : primitive (fun t => exp (-t^2)) w = w*(∫ t : ℝ in 0..1, exp (-((t:ℂ)*w)^2)) := by
    simp [primitive, segmentIntegral]
  rw [hp] at h
  have hsp : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : (∫ t : ℝ in (0:ℝ)..1, exp (-((t:ℂ)*w)^2)) = ∫ t : ℝ in (0:ℝ)..1,
      exp (-w^2*(t:ℂ)^2) := by
    congr 1; funext t; congr 1; ring
  rw [he] at h
  rw [h]; field_simp

/-- For `Re a > 0`: `∫₀¹ e^{-at²}/(t² + 1) dt = (π/4) e^a (1 - erf²√a)` (DLMF 7.7.5). -/
@[dlmf 7.7.E5]
theorem erf_squared_integral {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in 0..1, exp (-a*(t : ℂ)^2)/((t : ℂ)^2+1))=π/4*exp a*(1-erf (a^(1/2 : ℂ))^2) := by
  set U : Set ℂ := {a : ℂ | 0 < a.re}
  set I : ℂ → ℂ := fun a => ∫ t : ℝ in (0:ℝ)..1, exp (-a*(1+(t:ℂ)^2))/(1+(t:ℂ)^2)
  set Φ : ℂ → ℂ := fun a => I a - π/4*(1-erf (a^(1/2 : ℂ))^2)
  have hsp : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : (Real.sqrt π:ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hΦd : ∀ b ∈ U, HasDerivAt Φ 0 b := by
    intro b hb
    have hb : 0 < b.re := hb
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    have hm : b ∈ slitPlane := Or.inl hb
    set w := b^(1/2 : ℂ)
    have hw2 : w^2 = b := cpow_half_sq hb0
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw2; exact hb0 hw2.symm
    have hI := hasDerivAt_integral_exp_div_one_add_sq b
    have hint : (∫ t : ℝ in (0:ℝ)..1, -exp (-b*(1+(t:ℂ)^2))) =
        -(exp (-b)*(Real.sqrt π/2*erf w/w)) := by
      rw [← integral_exp_neg_mul_sq_zero_one hw0, hw2, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      congr 1; funext t; rw [← Complex.exp_add]; congr 2; ring
    rw [hint] at hI
    have hc : HasDerivAt (fun a : ℂ => a^(1/2 : ℂ)) ((1/2:ℂ)*b^((1/2:ℂ)-1)) b := by
      simpa using (hasDerivAt_id b).cpow_const (c := (1/2:ℂ)) hm
    have hc' : b^((1/2:ℂ)-1) = 1/w := by
      rw [cpow_sub _ _ hb0, cpow_one]; change w/b = 1/w; rw [← hw2]; field_simp
    rw [hc'] at hc
    have hE := (hasDerivAt_erf w).comp b hc
    have hF := hI.sub (((hE.pow 2).const_sub 1).const_mul ((π:ℂ)/4))
    refine hF.congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show b^(1/2:ℂ) = w from rfl, hw2]
    field_simp
    rw [hsq]
    ring
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hdiff : DifferentiableOn ℂ Φ U := fun b hb =>
      (hΦd b hb).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv Φ) 0 := fun b hb => (hΦd b hb).deriv
  have hconst : ∀ ε : ℝ, 0 < ε → Φ ε = Φ a := fun ε hε =>
    hU.is_const_of_deriv_eq_zero hUc hdiff hderiv (by simp [U, hε]) ha
  have hcont : ContinuousAt (fun ε : ℝ => Φ ε) 0 := by
    have h1 : ContinuousAt I ((0:ℝ):ℂ) := (hasDerivAt_integral_exp_div_one_add_sq _).continuousAt
    have h2 : ContinuousAt (fun y : ℂ => y^(1/2:ℂ)) ((0:ℝ):ℂ) :=
      continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
    have he : Continuous erf := differentiable_erf.continuous
    have : ContinuousAt Φ ((0:ℝ):ℂ) := h1.sub (continuousAt_const.mul
      (continuousAt_const.sub ((he.continuousAt.comp h2).pow 2)))
    exact this.comp (f := fun t : ℝ => (t:ℂ)) (by fun_prop)
  have hlim := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hlim2 : Tendsto (fun ε : ℝ => Φ ε) (𝓝[>] 0) (𝓝 (Φ a)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε using (hconst ε hε).symm)
  have hΦa : Φ a = Φ ((0:ℝ):ℂ) := tendsto_nhds_unique hlim2 hlim
  have hI0 : I 0 = π/4 := by
    simp only [I, neg_zero, zero_mul, Complex.exp_zero]
    have : (∫ t : ℝ in (0:ℝ)..1, (1:ℂ)/(1+(t:ℂ)^2)) =
        ((∫ t : ℝ in (0:ℝ)..1, 1/(1+t^2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
    rw [this, integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_zero]
    push_cast; ring
  have hΦ0 : Φ ((0:ℝ):ℂ) = 0 := by
    simp only [Φ, ofReal_zero, hI0]
    rw [zero_cpow (by norm_num), erf_zero]; ring
  rw [hΦ0] at hΦa
  have hIa : I a = exp (-a)*(∫ t : ℝ in 0..1, exp (-a*(t : ℂ)^2)/((t : ℂ)^2+1)) := by
    simp only [I]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t
    rw [mul_div_assoc', ← Complex.exp_add, add_comm ((t:ℂ)^2) 1]; congr 2; ring
  have h3 : I a = π/4*(1-erf (a^(1/2 : ℂ))^2) := by
    have := hΦa; simp only [Φ] at this; linear_combination this
  rw [hIa] at h3
  have h4 : exp a*exp (-a) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination exp a*h3 - (∫ t : ℝ in 0..1, exp (-a*(t : ℂ)^2)/((t : ℂ)^2+1))*h4

/-- For `Re a > 0` and real `x`: `∫_x^∞ e^{-(at² + 2bt + c)} dt
= (1/2)(π/a)^{1/2} e^{(b² - ac)/a} erfc(√a x + b/√a)` (DLMF 7.7.6). -/
@[dlmf 7.7.E6]
theorem gaussian_quadratic_tail {a : ℂ} (ha : 0 < a.re) (b c : ℂ) (x : ℝ) :
    (∫ t : ℝ in Ioi x, exp (-(a*(t : ℂ)^2+2*b*t+c)))=(π/a)^(1/2 : ℂ)/2*exp ((b^2-a*c)/a)*erfc
        (a^(1/2 : ℂ)*x+b/a^(1/2 : ℂ)) := by
  exact integral_Ioi_exp_neg_quadratic_eq_erfc ha b c x

/-- For `|ph a| < π/4` and `x > 0`: `∫_x^∞ e^{-a²t² - b²/t²} dt
= (√π/(4a)) (e^{2ab} erfc(ax + b/x) + e^{-2ab} erfc(ax - b/x))` (DLMF 7.7.7). -/
@[dlmf 7.7.E7]
theorem gaussian_reciprocal_tail {a : ℂ} (ha0 : a ≠ 0) (ha : |arg a| < π/4) (b : ℂ)
    {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ in Ioi x, exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2))=Real.sqrt
        π/(4*a)*(exp (2*a*b)*erfc (a*x+b/x)+exp (-2*a*b)*erfc (a*x-b/x)) := by
  have ha2 := re_sq_pos_of_abs_arg_lt ha0 ha
  have har : 0 < a.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (by linarith [Real.pi_pos])).resolve_right ha0
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set G : ℝ → ℂ := fun t => -(Real.sqrt π/(4*a))*(exp (2*a*b)*erfc (a*t+b/t)+
    exp (-2*a*b)*erfc (a*t+(-b)/t)) with hG
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt G (exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2)) t := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    have h := ((hasDerivAt_erfc_mul_add_div a b (ne_of_gt ht)).const_mul (exp (2*a*b))).add
      ((hasDerivAt_erfc_mul_add_div a (-b) (ne_of_gt ht)).const_mul (exp (-2*a*b)))
    convert h.const_mul (-(Real.sqrt π/(4*a))) using 1
    have e1 : exp (2*a*b)*exp (-(a*t+b/t)^2) = exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e2 : exp (-2*a*b)*exp (-(a*t+(-b)/t)^2) = exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have : -(Real.sqrt π/(4*a))*(exp (2*a*b)*-(2/Real.sqrt π*exp (-(a*t+b/t)^2)*(a-b/(t:ℂ)^2))+
        exp (-2*a*b)*-(2/Real.sqrt π*exp (-(a*t+(-b)/t)^2)*(a-(-b)/(t:ℂ)^2))) =
        (exp (2*a*b)*exp (-(a*t+b/t)^2))*(a-b/(t:ℂ)^2)/(2*a) +
        (exp (-2*a*b)*exp (-(a*t+(-b)/t)^2))*(a+b/(t:ℂ)^2)/(2*a) := by
      field_simp; ring
    rw [this, e1, e2]; field_simp; ring
  have hlim1 (c : ℂ) : Tendsto (fun t : ℝ => erfc (a*t+c/t)) atTop (𝓝 0) := by
    refine tendsto_erfc_zero_of_re ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => c.re/t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have : Tendsto (fun t : ℝ => a.re*t + c.re/t) atTop atTop :=
        (tendsto_id.const_mul_atTop har).atTop_add h0
      refine this.congr' ?_
      filter_upwards with t
      simp [div_ofReal_re]
    · have h0 : Tendsto (fun t : ℝ => 2*(a*c).re + (c^2).re/t^2) atTop (𝓝 (2*(a*c).re + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
      have : Tendsto (fun t : ℝ => (a^2).re*t^2 + (2*(a*c).re + (c^2).re/t^2)) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha2).atTop_add h0
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with t ht
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
      have : (a*(t:ℂ)+c/t)^2 = (a^2)*((t^2:ℝ):ℂ) + (2*(a*c) + c^2/((t^2:ℝ):ℂ)) := by
        push_cast; field_simp; ring
      rw [this]
      simp only [add_re, div_ofReal_re]
      rw [mul_comm (a^2), re_ofReal_mul]
      simp; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have := ((hlim1 b).const_mul (exp (2*a*b))).add ((hlim1 (-b)).const_mul (exp (-2*a*b)))
    simpa [hG] using this.const_mul (-(Real.sqrt π/(4*a)))
  have hint : IntegrableOn (fun t : ℝ => exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2)) (Ioi x) := by
    have hg : Integrable (fun t : ℝ => Real.exp (‖b^2‖/x^2) * Real.exp (-(a^2).re*t^2)) :=
      (integrable_exp_neg_mul_sq ha2).const_mul _
    refine Integrable.mono' hg.integrableOn ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans hx ht))
      exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 2 ht0)))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht : x < t := ht
      have htp : 0 < t := lt_trans hx ht
      rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (-a^2*(t:ℂ)^2-b^2/(t:ℂ)^2).re = -(a^2).re*t^2 - (b^2).re/t^2 := by
        rw [show (t:ℂ)^2 = ((t^2:ℝ):ℂ) by push_cast; ring, sub_re, div_ofReal_re, neg_mul,
          neg_re, re_mul_ofReal]
        ring
      rw [h1]
      have h2 : -(b^2).re/t^2 ≤ ‖b^2‖/x^2 := by
        have hb := neg_le_of_abs_le (Complex.abs_re_le_norm (b^2))
        have : ‖b^2‖/t^2 ≤ ‖b^2‖/x^2 := by gcongr
        calc -(b^2).re/t^2 ≤ ‖b^2‖/t^2 := by gcongr; linarith
          _ ≤ _ := this
      have : -(b^2).re/t^2 = -((b^2).re/t^2) := by ring
      linarith
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt
    (fun t ht => hd t (lt_trans hx ht)) hint hlim]
  simp only [hG, neg_div, ← sub_eq_add_neg]
  ring

/-- For `|ph a|, |ph b| < π/4`: `∫₀^∞ e^{-a²t² - b²/t²} dt = (√π/(2a)) e^{-2ab}` (DLMF 7.7.8). -/
@[dlmf 7.7.E8]
theorem gaussian_reciprocal_integral {a b : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : |arg a| < π/4)
    (hb : |arg b| < π/4) :
    (∫ t : ℝ in Ioi 0, exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2))=Real.sqrt π/(2*a)*exp (-2*a*b) := by
  have ha2 := re_sq_pos_of_abs_arg_lt ha0 ha
  have hb2 := re_sq_pos_of_abs_arg_lt hb0 hb
  have hbr : 0 < b.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (by linarith [Real.pi_pos])).resolve_right hb0
  set E : ℝ → ℂ := fun t => exp (-a^2*(t : ℂ)^2-b^2/(t : ℂ)^2) with hE
  have hbnd : ∀ t : ℝ, 0 < t → ‖E t‖ ≤ Real.exp (-(a^2).re*t^2) := by
    intro t ht
    rw [hE, Complex.norm_exp, Real.exp_le_exp]
    have h1 : (-a^2*(t:ℂ)^2-b^2/(t:ℂ)^2).re = -(a^2).re*t^2 - (b^2).re/t^2 := by
      rw [show (t:ℂ)^2 = ((t^2:ℝ):ℂ) by push_cast; ring, sub_re, div_ofReal_re, neg_mul,
        neg_re, re_mul_ofReal]
      ring
    rw [h1]
    have : 0 ≤ (b^2).re/t^2 := by positivity
    linarith
  have hint : IntegrableOn E (Ioi 0) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq ha2).integrableOn ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
      exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 2 ht0)))
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hbnd t ht)
  have hsplit : ∀ x : ℝ, 0 < x → (∫ t in Ioi 0, E t) = (∫ t in (0:ℝ)..x, E t) +
      Real.sqrt π/(4*a)*(exp (2*a*b)*erfc (a*x+b/x)+exp (-2*a*b)*erfc (a*x-b/x)) := by
    intro x hx
    rw [← gaussian_reciprocal_tail ha0 ha b hx, intervalIntegral.integral_of_le hx.le,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le)),
      Ioc_union_Ioi_eq_Ioi hx.le]
  have hI : Tendsto (fun x : ℝ => ∫ t in (0:ℝ)..x, E t) (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖∫ t in (0:ℝ)..x, E t‖ ≤ 1*|x-0| := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le (le_of_lt hx)] at ht
      exact (hbnd t ht.1).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
    refine squeeze_zero_norm' hb ?_
    have : Tendsto (fun x : ℝ => 1*|x-0|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0:ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x : ℝ => Real.sqrt π/(4*a)*(exp (2*a*b)*erfc (a*x+b/x)+
      exp (-2*a*b)*erfc (a*x-b/x))) (𝓝[>] 0) (𝓝 (Real.sqrt π/(4*a)*(exp (2*a*b)*0+
      exp (-2*a*b)*(2-0)))) := by
    have h1 := tendsto_erfc_mul_add_div_nhdsGT a hbr hb2
    have h2 := (tendsto_erfc_mul_add_div_nhdsGT (-a) hbr hb2).const_sub 2
    have h2' : Tendsto (fun x : ℝ => erfc (a*x-b/x)) (𝓝[>] 0) (𝓝 (2-0)) := by
      refine h2.congr fun x => ?_
      rw [← erfc_neg]; congr 1; ring
    exact ((h1.const_mul _).add (h2'.const_mul _)).const_mul _
  have hlim := hI.add hR
  have hc : Tendsto (fun x : ℝ => ∫ t in Ioi 0, E t) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, E t)) :=
    tendsto_const_nhds
  have heq := tendsto_nhds_unique (hc.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx using hsplit x hx)) hlim
  rw [heq]
  have ha' : a ≠ 0 := ha0
  field_simp; ring

/-- `∫₀^z erf t dt = z erf z + (e^{-z²} - 1)/√π` (DLMF 7.7.9), along the segment from `0` to `z`. -/
@[dlmf 7.7.E9]
theorem erf_primitive (z : ℂ) :
    primitive erf z=z*erf z+(exp (-z^2)-1)/Real.sqrt π := by
  have hπ : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd (w : ℂ) : HasDerivAt (fun w => w*erf w+(exp (-w^2)-1)/Real.sqrt π) (erf w) w := by
    have h := ((hasDerivAt_id' w).mul (hasDerivAt_erf w)).add
      ((((hasDerivAt_id' w).pow 2).neg.cexp.sub_const 1).div_const (Real.sqrt π:ℂ))
    convert h using 1
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp
    ring
  rw [primitive_eq_sub hd]
  simp

/-- `f(z) = (1/(π√2)) ∫₀^∞ t^{-1/2} e^{-πz²t/2}/(t² + 1) dt` for `|ph z| ≤ π/4` (DLMF 7.7.10). -/
@[dlmf 7.7.E10]
theorem fresnelAuxiliaryFComplex_laplace_integral {z : ℂ} (hz : |arg z| ≤ π/4) :
    fresnelAuxiliaryFComplex z=1/(π*Real.sqrt 2)*(∫ t : ℝ in Ioi 0,
        (t : ℂ)^(-1/2 : ℂ)*exp (-π*z^2*t/2)/((t : ℂ)^2+1)) := by
  have h := ErrorFunctionIntegrals.fresnelAuxiliary_laplace false hz
  simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, zero_sub] at h
  rw [h]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (-1/2 : ℂ) = -(1/2) by ring]; ring

/-- `g(z) = (1/(π√2)) ∫₀^∞ t^{1/2} e^{-πz²t/2}/(t² + 1) dt` for `|ph z| ≤ π/4` (DLMF 7.7.11). -/
@[dlmf 7.7.E11]
theorem fresnelAuxiliaryGComplex_laplace_integral {z : ℂ} (hz : |arg z| ≤ π/4) :
    fresnelAuxiliaryGComplex z=1/(π*Real.sqrt 2)*(∫ t : ℝ in Ioi 0,
        (t : ℂ)^(1/2 : ℂ)*exp (-π*z^2*t/2)/((t : ℂ)^2+1)) := by
  have h := ErrorFunctionIntegrals.fresnelAuxiliary_laplace true hz
  simp only [ite_true, Nat.cast_one] at h
  rw [h]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (1 : ℂ) - 1/2 = 1/2 by ring]; ring

/-- The map `(fun R : ℝ => exp (-π*I*z^2/2)*segmentIntegral (fun t => exp (π*I*t^2/2)) z R)` tends
to `(𝓝 (fresnelAuxiliaryGComplex z+I*fresnelAuxiliaryFComplex z))` along `atTop`. -/
@[dlmf 7.7.E12]
theorem FresnelAuxiliary.contour_tail (z : ℂ) :
    Tendsto (fun R : ℝ => exp (-π*I*z^2/2)*segmentIntegral (fun t => exp (π*I*t^2/2)) z R) atTop
        (𝓝 (fresnelAuxiliaryGComplex z+I*fresnelAuxiliaryFComplex z)) := by
  have h := (fresnelTail_horizontal_integral z).const_mul (exp (-π*I*z^2/2))
  convert h using 2
  have he : exp (-π*I*z^2/2) = cos (π*z^2/2) - sin (π*z^2/2)*I := by
    rw [show -π*I*z^2/2 = -(π*z^2/2)*I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [he, fresnelAuxiliaryGComplex, fresnelAuxiliaryFComplex, fresnelTail]
  ring_nf
  rw [I_sq]
  ring

end DLMF.Confluent
end
