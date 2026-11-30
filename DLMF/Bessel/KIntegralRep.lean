/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import ToMathlib.Analysis.SpecialFunctions.RamanujanMaster
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
public import DLMF.Bessel.KIntegralKernel

/-!
# Integral representations of `K_ν` (DLMF 10.32.9, 10.32.10)

For every complex order `ν` and `Re z > 0`,

`K_ν(z) = ½ ∫_ℝ e^{-z cosh t + νt} dt = ∫₀^∞ e^{-z cosh t} cosh(νt) dt` (DLMF 10.32.9),

and for `|ph z| < π/4`,

`K_ν(z) = ½ (z/2)^ν ∫₀^∞ e^{-t - z²/(4t)} t^{-ν-1} dt` (DLMF 10.32.10).

The file also gives uniform and exponential-decay bounds for `K_ν` in the right half-plane. The
kernel, its moments and their differential equation live in `DLMF.Bessel.KIntegralKernel`.

## Main definitions

* `BesselKIntegral.quarterSector`: the open sector `|ph z| < π/4`, written as `|Im z| < Re z`.

## Main results

* `besselKMomentWronskian_besselI_eq_two`, `besselKMomentWronskian_besselK_eq_zero`: the
  Wronskian constants `A(ν) = 2` and `B(ν) = 0`.
* `besselK_eq_half_integral`: `K_ν(z) = ½ ∫_ℝ e^{-z cosh t + νt} dt`.
* `besselK_eq_integral_cosh`: `K_ν(z) = ∫₀^∞ e^{-z cosh t} cosh(νt) dt` (DLMF 10.32.9).
* `besselK_ofReal_eq_integral_schlafli`, `besselK_ofReal_eq_integral_schlafli'`: Schläfli's form
  for real argument.
* `besselK_eq_integral_schlafli`, `besselK_eq_integral_schlafli_of_abs_arg_lt`: Schläfli's
  form for `|ph z| < π/4` (DLMF 10.32.10).
* `norm_besselK_le`, `norm_besselK_le_exp`: uniform and exponential-decay bounds for `K_ν`.

## Implementation notes

The proof does not use any Laplace-type representation of `K_ν`; this module sits below the
Tricomi integral representations (`DLMF.Confluent.IntegralRepresentations`), which may import it.

* The moments `Ψ_j` are holomorphic in `z` and `ν`, with `∂_z Ψ_j = -Ψ_{j+1}`; an integration by
  parts shows that `Φ = Ψ₀` solves the modified Bessel equation.
* For each solution `g`, the Wronskian combination `z (Φ g' - Φ' g)` is constant on the right
  half-plane; with `W{K_ν, I_ν} = 1/z` this gives `Φ = A(ν) K_ν - B(ν) I_ν`.
* The shift `t ↦ t - log(x/2)` and `v = e^t` turn `Φ` into Schläfli's form, whose limit as
  `x → 0⁺` gives `A(ν) = 2` for `Re ν > 0`; `A` is entire, hence `A ≡ 2`.
* The symmetry `Φ_{-ν} = Φ_ν`, `K_{-ν} = K_ν`, and the Wronskian of `I_{±ν}` give `B(ν) = 0` for
  `ν ∉ ℤ`; integer orders follow by continuity in `ν`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Bessel

/-- On the right half-plane `Φ_ν = A K_ν - B I_ν`, with `A, B` the Wronskian constants at `1`. -/
theorem besselKMoment_eq_wronskian_combination (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselKMoment 0 ν z = besselKMomentWronskian ν (besselI ν) 1 * besselK ν z -
      besselKMomentWronskian ν (besselK ν) 1 * besselI ν z := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hzs : z ∈ slitPlane := Or.inl hz
  rw [← besselKMomentWronskian_const ν (differentiableOn_besselI_slitPlane ν)
      (fun w hw => besselI_ode hw)
      hz h1, ← besselKMomentWronskian_const ν (differentiableOn_besselK_slitPlane ν)
      (fun w hw => besselK_ode_all ν hw) hz h1]
  have hW := wronskian_besselK_besselI ν hzs
  have hW' : z * (besselK ν z * deriv (besselI ν) z - deriv (besselK ν) z * besselI ν z) = 1 := by
    rw [hW]; field_simp [slitPlane_ne_zero hzs]
  unfold besselKMomentWronskian
  linear_combination (-besselKMoment 0 ν z) * hW'

/-- The constant `A(ν)` is entire in `ν`. -/
theorem differentiable_besselKMomentWronskian_besselI :
    Differentiable ℂ fun ν => besselKMomentWronskian ν (besselI ν) 1 := by
  have h1 : (1 : ℂ) ∈ slitPlane := Or.inl (by simp)
  have he : (fun ν => besselKMomentWronskian ν (besselI ν) 1) = fun ν =>
      1 * (besselKMoment 0 ν 1 * (ν / 1 * besselI ν 1 + besselI (ν + 1) 1) +
        besselKMoment 1 ν 1 * besselI ν 1) := by
    funext ν
    unfold besselKMomentWronskian
    rw [(hasDerivAt_besselI (ν := ν) h1).deriv]
  rw [he]
  have hI := differentiable_besselI_order (one_ne_zero (α := ℂ))
  have hI1 : Differentiable ℂ fun ν : ℂ => besselI (ν + 1) 1 :=
    hI.comp (differentiable_id.add_const 1)
  have h0 := differentiable_besselKMoment_order 0 (z := 1) (by simp)
  have h1' := differentiable_besselKMoment_order 1 (z := 1) (by simp)
  fun_prop

/-- Nonvanishing under the stated hypotheses: `∀ k : ℤ, ν ≠ k`. -/
theorem BesselKIntegral.not_int_of_mem_ball_half {ν : ℂ}
    (hν : ν ∈ Metric.ball (1 / 2 : ℂ) (1 / 2)) :
    ∀ k : ℤ, ν ≠ k := by
  intro k hk
  subst hk
  have h1 : |((k : ℂ) - 1 / 2).re| ≤ ‖(k : ℂ) - 1 / 2‖ := Complex.abs_re_le_norm _
  have h2 : ‖(k : ℂ) - 1 / 2‖ < 1 / 2 := by simpa [dist_eq_norm] using hν
  have h3 : ((k : ℂ) - 1 / 2).re = (k : ℝ) - 1 / 2 := by simp
  rw [h3] at h1
  have h4 := abs_lt.mp (lt_of_le_of_lt h1 h2)
  have h5 : (0 : ℝ) < k := by linarith [h4.1]
  have h6 : (k : ℝ) < 1 := by linarith [h4.2]
  have h7 : (0 : ℤ) < k := by exact_mod_cast h5
  have h8 : k < (1 : ℤ) := by exact_mod_cast h6
  omega

/-- `A(ν) = 2` for `Re ν > 0`, `ν ∉ ℤ`, from the behaviour as `x → 0⁺`. -/
theorem besselKMomentWronskian_besselI_eq_two_of_re_pos {ν : ℂ} (hν : 0 < ν.re)
    (hνk : ∀ k : ℤ, ν ≠ k) : besselKMomentWronskian ν (besselI ν) 1 = 2 := by
  set A := besselKMomentWronskian ν (besselI ν) 1
  set B := besselKMomentWronskian ν (besselK ν) 1
  have hs := sin_mul_pi_ne_zero hνk
  have hK : Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselK ν x) (𝓝[>] 0)
      (𝓝 (π / 2 * (1 / Gamma (1 - ν) - 0) / sin (ν * π))) := by
    have := (((tendsto_cpow_mul_besselI_neg ν).sub (tendsto_cpow_mul_besselI hν)).const_mul
      (π / 2 : ℂ)).div_const (sin (ν * π))
    refine this.congr fun x => ?_
    rw [besselK_eq_of_not_int hνk, besselE]
    ring
  have hlim := ((hK.const_mul A).sub ((tendsto_cpow_mul_besselI hν).const_mul B))
  have hlim' : Tendsto (fun x : ℝ => ((x : ℂ) / 2) ^ ν * besselKMoment 0 ν x) (𝓝[>] 0)
      (𝓝 (A * (π / 2 * (1 / Gamma (1 - ν) - 0) / sin (ν * π)) - B * 0)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < (x : ℂ).re := by simpa using hx
    rw [besselKMoment_eq_wronskian_combination ν hx']
    ring
  have heq := tendsto_nhds_unique (tendsto_cpow_mul_besselKMoment hν) hlim'
  have hG := Gamma_mul_Gamma_one_sub ν
  have hG0 : Gamma ν ≠ 0 := Gamma_ne_zero_of_re_pos hν
  have hG1 : Gamma (1 - ν) ≠ 0 := by
    intro h; rw [h, mul_zero] at hG
    have : (π : ℂ) / sin (π * ν) ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (by rw [mul_comm]; exact hs)
    exact this hG.symm
  rw [show sin (ν * π) = sin (π * ν) by ring_nf] at heq
  have hs' : sin (π * ν) ≠ 0 := by rw [mul_comm]; exact hs
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at heq hG
  apply mul_left_cancel₀ hpi
  linear_combination -heq + 2 * hG

/-- `A(ν) = 2` for every `ν`, by the identity theorem. -/
theorem besselKMomentWronskian_besselI_eq_two (ν : ℂ) :
    besselKMomentWronskian ν (besselI ν) 1 = 2 := by
  have hf : AnalyticOnNhd ℂ (fun ν => besselKMomentWronskian ν (besselI ν) 1) univ :=
    fun μ _ => differentiable_besselKMomentWronskian_besselI.analyticAt μ
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (2 : ℂ)) univ := fun _ _ => analyticAt_const
  have hev : (fun ν => besselKMomentWronskian ν (besselI ν) 1) =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun _ => (2 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with μ hμ
    refine besselKMomentWronskian_besselI_eq_two_of_re_pos ?_
        (BesselKIntegral.not_int_of_mem_ball_half hμ)
    have h1 : |(μ - 1 / 2).re| ≤ ‖μ - 1 / 2‖ := Complex.abs_re_le_norm _
    have h2 : ‖μ - 1 / 2‖ < 1 / 2 := by simpa [dist_eq_norm] using hμ
    have h3 : (μ - 1 / 2).re = μ.re - 1 / 2 := by simp
    rw [h3] at h1
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
  exact congrFun (hf.eq_of_eventuallyEq hg hev) ν

/-- `B(ν) = 0` for `ν ∉ ℤ`: the moment integral has no `I_ν` component. -/
theorem besselKMomentWronskian_besselK_eq_zero {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) :
    besselKMomentWronskian ν (besselK ν) 1 = 0 := by
  set B := fun μ : ℂ => besselKMomentWronskian μ (besselK μ) 1
  have h1 : (1 : ℂ) ∈ slitPlane := Or.inl (by simp)
  have hrel : ∀ z : ℂ, 0 < z.re → B ν * besselI ν z = B (-ν) * besselI (-ν) z := by
    intro z hz
    have e1 := besselKMoment_eq_wronskian_combination ν hz
    have e2 := besselKMoment_eq_wronskian_combination (-ν) hz
    rw [besselKMoment_neg_order, besselKMomentWronskian_besselI_eq_two,
      besselK_neg ν (Or.inl hz)] at e2
    rw [besselKMomentWronskian_besselI_eq_two] at e1
    simp only [B]
    linear_combination e1 - e2
  have hev : (fun z => B ν * besselI ν z) =ᶠ[𝓝 1] fun z => B (-ν) * besselI (-ν) z := by
    filter_upwards [isOpen_kIntRightHalfPlane.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)]
      with z hz using hrel z hz
  have hd := hev.deriv_eq
  rw [deriv_const_mul _ (analyticAt_besselI ν h1).differentiableAt,
    deriv_const_mul _ (analyticAt_besselI (-ν) h1).differentiableAt] at hd
  have hv := hrel 1 (by simp)
  have hW := wronskian_besselI_neg ν h1
  have hs := sin_mul_pi_ne_zero hν
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : B ν * (-2 * sin (ν * π) / (π * 1)) = 0 := by
    rw [← hW]
    linear_combination deriv (besselI (-ν)) 1 * hv - besselI (-ν) 1 * hd
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exfalso
    field_simp at h
    exact hs (by linear_combination -h / 2)

/-- **Integral representation of `K_ν` over the line** (equivalent to DLMF 10.32.9):
`K_ν(z) = ½ ∫_ℝ e^{-z cosh t + νt} dt` for every complex order `ν` and `Re z > 0`. -/
theorem besselK_eq_half_integral (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = 1 / 2 * ∫ t : ℝ, exp (-(z * (Real.cosh t : ℂ)) + ν * t) := by
  have hzs : z ∈ slitPlane := Or.inl hz
  have hmom : ∀ μ, (∫ t : ℝ, exp (-(z * (Real.cosh t : ℂ)) + μ * t)) = besselKMoment 0 μ z := by
    intro μ; simp [besselKMoment, besselKKernel]
  simp_rw [hmom]
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun μ => besselK μ z) (g := fun μ => 1 / 2 * besselKMoment 0 μ z)
    (continuousAt_besselK_order id continuous_id ν hzs)
    ((differentiable_besselKMoment_order 0 hz).continuous.continuousAt.const_mul _)
    (fun c hc => ?_)
  have hc' := Complex.forall_of_mem_integerComplement hc
  have e := besselKMoment_eq_wronskian_combination c hz
  rw [besselKMomentWronskian_besselI_eq_two, besselKMomentWronskian_besselK_eq_zero hc'] at e
  rw [e]
  ring

/-- **Basset-type integral for `K_ν`** (DLMF 10.32.9):
`K_ν(z) = ∫₀^∞ e^{-z cosh t} cosh(νt) dt` for every complex `ν` and `|ph z| < π/2`. -/
@[dlmf 10.32.E9]
theorem besselK_eq_integral_cosh (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = ∫ t : ℝ in Ioi 0, exp (-(z * (Real.cosh t : ℂ))) * cosh (ν * t) := by
  rw [besselK_eq_half_integral ν hz]
  have hk : Integrable (besselKKernel ν z) := integrable_besselKKernel hz
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hk.integrableOn hk.integrableOn
  have hneg := integral_comp_neg_Ioi 0 (besselKKernel ν z)
  rw [neg_zero] at hneg
  have hsum : ∫ t : ℝ in Ioi 0, (besselKKernel ν z t + besselKKernel ν z (-t)) =
      ∫ t : ℝ in Ioi 0, 2 * (exp (-(z * (Real.cosh t : ℂ))) * cosh (ν * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [besselKKernel, Real.cosh_neg, ofReal_neg, Complex.cosh, exp_add]
    rw [show ν * -(t : ℂ) = -(ν * t) by ring]
    ring
  have hkneg : IntegrableOn (fun t => besselKKernel ν z (-t)) (Ioi 0) :=
    (hk.comp_neg).integrableOn
  rw [integral_add hk.integrableOn hkneg, hneg, add_comm, hsplit, integral_const_mul] at hsum
  have : (∫ t : ℝ, exp (-(z * (Real.cosh t : ℂ)) + ν * t)) = ∫ t : ℝ, besselKKernel ν z t := rfl
  rw [this, hsum]
  ring

/-- Schläfli's form for real argument: for `x > 0` and every complex `ν`,
`K_ν(x) = ½ (x/2)^ν ∫₀^∞ e^{-t - x²/(4t)} t^{-ν-1} dt`. -/
theorem besselK_ofReal_eq_integral_schlafli {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    besselK ν x = 1 / 2 * ((x : ℂ) / 2) ^ ν *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) := by
  have hxr : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  have h := cpow_mul_besselKMoment_eq hx (-ν)
  rw [besselKMoment_neg_order] at h
  rw [← h, besselK_eq_half_integral ν hxr, cpow_neg]
  have : (∫ t : ℝ, exp (-((x : ℂ) * (Real.cosh t : ℂ)) + ν * t)) = besselKMoment 0 ν x := by
    simp [besselKMoment, besselKKernel]
  rw [this]
  field_simp [BesselKIntegral.cpow_ofReal_div_two_ne_zero hx ν]

/-- Pointwise majorant of the Schläfli integrand. -/
theorem norm_kSchlafli_integrand_le {v : ℝ} (hv : 0 < v) {w ν : ℂ} (hw : 0 ≤ (w ^ 2).re) :
    ‖exp (-(v : ℂ) - w ^ 2 / (4 * v)) * (v : ℂ) ^ (ν - 1)‖ ≤ Real.exp (-v) * v ^ (ν.re - 1) := by
  rw [norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hv]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have : 0 ≤ (w ^ 2 / (4 * v)).re := by
    rw [show w ^ 2 / (4 * v) = w ^ 2 * ((1 / (4 * v) : ℝ) : ℂ) by push_cast; ring,
      re_mul_ofReal]
    exact mul_nonneg hw (by positivity)
  simp only [sub_re, neg_re, ofReal_re]
  linarith

/-- For real order and argument the line integral equals the integral of the norm. -/
theorem norm_besselKMoment_ofReal (s y : ℝ) :
    ‖besselKMoment 0 s y‖ = ∫ t : ℝ, ‖besselKKernel s y t‖ := by
  have hk : ∀ t : ℝ, besselKKernel s y t = ((Real.exp (-(y * Real.cosh t) + s * t) : ℝ) : ℂ) := by
    intro t; simp [besselKKernel, ofReal_exp]
  have hn : ∀ t : ℝ, ‖besselKKernel s y t‖ = Real.exp (-(y * Real.cosh t) + s * t) := by
    intro t; rw [hk, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hI : besselKMoment 0 s y = ((∫ t : ℝ, Real.exp (-(y * Real.cosh t) + s * t) : ℝ) : ℂ) := by
    unfold besselKMoment
    simp_rw [pow_zero, one_mul, hk]
    exact integral_ofReal
  rw [hI, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => (Real.exp_pos _).le)]
  simp_rw [hn]

/-- `‖Φ_s(y)‖ ≤ Γ(s) (y/2)^{-s}` for real `s > 0` and `y > 0`. -/
theorem norm_besselKMoment_ofReal_le {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    ‖besselKMoment 0 s y‖ ≤ Real.Gamma s * (y / 2) ^ (-s) := by
  have h := cpow_mul_besselKMoment_eq hy (s : ℂ)
  have hy2 : (0 : ℝ) < y / 2 := by positivity
  have hpow : ‖((y : ℂ) / 2) ^ (s : ℂ)‖ = (y / 2) ^ s := by
    rw [show ((y : ℂ) / 2) = ((y / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hy2]
    simp
  have hle : ‖∫ v : ℝ in Ioi 0, exp (-(v : ℂ) - (y : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ ((s : ℂ) - 1)‖
      ≤ Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    have hb : ∀ v ∈ Ioi (0 : ℝ), ‖exp (-(v : ℂ) - (y : ℂ) ^ 2 / (4 * v)) * (v : ℂ) ^ ((s : ℂ) - 1)‖
        ≤ Real.exp (-v) * v ^ (s - 1) := fun v hv => by
      simpa using norm_kSchlafli_integrand_le hv (w := (y : ℂ)) (ν := (s : ℂ))
        (by rw [← ofReal_pow, ofReal_re]; positivity)
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_
      (Real.GammaIntegral_convergent hs) measurableSet_Ioi hb)
    refine ((Real.GammaIntegral_convergent hs).mono' (by fun_prop) ?_).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hb v hv
  have hmain : (y / 2) ^ s * ‖besselKMoment 0 s y‖ ≤ Real.Gamma s := by
    rw [← hpow, ← norm_mul, h]; exact hle
  rw [Real.rpow_neg hy2.le]
  have hp : 0 < (y / 2) ^ s := Real.rpow_pos_of_pos hy2 s
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [mul_comm ((y / 2) ^ s) ‖besselKMoment 0 s y‖]

/-- Schläfli's form with the opposite power, for real argument:
`K_ν(x) = ½ (x/2)^{-ν} ∫₀^∞ e^{-t - x²/(4t)} t^{ν-1} dt` (DLMF 10.32.10 with `ν ↦ -ν`). -/
theorem besselK_ofReal_eq_integral_schlafli' {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    besselK ν x = 1 / 2 * ((x : ℂ) / 2) ^ (-ν) *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) * (t : ℂ) ^ (ν - 1) := by
  have hxr : (0 : ℝ) < (x : ℂ).re := by simpa using hx
  rw [← cpow_mul_besselKMoment_eq hx ν, besselK_eq_half_integral ν hxr, cpow_neg]
  have : (∫ t : ℝ, exp (-((x : ℂ) * (Real.cosh t : ℂ)) + ν * t)) = besselKMoment 0 ν x := by
    simp [besselKMoment, besselKKernel]
  rw [this]
  field_simp [BesselKIntegral.cpow_ofReal_div_two_ne_zero hx ν]

/-- `∫ ‖e^{-w cosh t + νt}‖ dt ≤ 2 Γ(s) (Re w / 2)^{-s}` for `Re w > 0`, `s > 0`, `|Re ν| ≤ s`. -/
theorem integral_norm_besselKKernel_le {ν w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s)
    (hνs : |ν.re| ≤ s) :
    ∫ t : ℝ, ‖besselKKernel ν w t‖ ≤ 2 * (Real.Gamma s * (w.re / 2) ^ (-s)) := by
  set y := w.re
  have hyc : (0 : ℝ) < (y : ℂ).re := by simpa using hw
  have hkn : ∀ t, ‖besselKKernel ν w t‖ ≤ ‖besselKKernel s y t‖ + ‖besselKKernel (-s) y t‖ := by
    intro t
    simp only [norm_besselKKernel, ofReal_re, neg_re]
    have h1 : ν.re * t ≤ s * |t| := by
      calc ν.re * t ≤ |ν.re * t| := le_abs_self _
        _ = |ν.re| * |t| := abs_mul _ _
        _ ≤ s * |t| := mul_le_mul_of_nonneg_right hνs (abs_nonneg t)
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h1
      have := Real.exp_le_exp.mpr (by linarith : -(y * Real.cosh t) + ν.re * t ≤
        -(y * Real.cosh t) + s * t)
      linarith [Real.exp_pos (-(y * Real.cosh t) + -s * t)]
    · rw [abs_of_nonpos ht] at h1
      have := Real.exp_le_exp.mpr (by linarith : -(y * Real.cosh t) + ν.re * t ≤
        -(y * Real.cosh t) + -s * t)
      linarith [Real.exp_pos (-(y * Real.cosh t) + s * t)]
  have hint : ∀ μ : ℂ, Integrable fun t => ‖besselKKernel μ y t‖ :=
    fun μ => (integrable_besselKKernel hyc).norm
  have h1 : ∫ t : ℝ, ‖besselKKernel ν w t‖ ≤
      ‖besselKMoment 0 s y‖ + ‖besselKMoment 0 (-s) y‖ := by
    have e2 : besselKMoment 0 (-s) y = besselKMoment 0 ((-s : ℝ) : ℂ) y := by push_cast; rfl
    rw [norm_besselKMoment_ofReal, e2, norm_besselKMoment_ofReal, ← integral_add (hint _)
      (by simpa using hint (-(s : ℂ)))]
    refine integral_mono (integrable_besselKKernel hw).norm
      ((hint _).add (by simpa using hint (-(s : ℂ)))) fun t => ?_
    simpa [besselKKernel] using hkn t
  rw [besselKMoment_neg_order] at h1
  have h2 := norm_besselKMoment_ofReal_le hs hw
  linarith

/-- **A uniform bound for `K_ν`**: for `Re w > 0`, `s > 0` and `|Re ν| ≤ s`,
`‖K_ν(w)‖ ≤ Γ(s) (Re w / 2)^{-s}`. -/
theorem norm_besselK_le {ν w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) (hνs : |ν.re| ≤ s) :
    ‖besselK ν w‖ ≤ Real.Gamma s * (w.re / 2) ^ (-s) := by
  rw [besselK_eq_half_integral ν hw, norm_mul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  have h1 := (norm_integral_le_integral_norm (μ := volume) (besselKKernel ν w)).trans
    (integral_norm_besselKKernel_le hw hs hνs)
  have e : (∫ t : ℝ, exp (-(w * (Real.cosh t : ℂ)) + ν * t)) = ∫ t : ℝ, besselKKernel ν w t := rfl
  rw [e]
  linarith

/-- **Exponential decay bound for `K_ν`**: for `Re w > 0`, `s > 0` and `|Re ν| ≤ s`,
`‖K_ν(w)‖ ≤ e^{-Re w / 2} Γ(s) (Re w / 4)^{-s}`. -/
theorem norm_besselK_le_exp {ν w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s)
    (hνs : |ν.re| ≤ s) :
    ‖besselK ν w‖ ≤ Real.exp (-(w.re / 2)) * (Real.Gamma s * (w.re / 4) ^ (-s)) := by
  set y := w.re
  have hy2 : (0 : ℝ) < ((y / 2 : ℝ) : ℂ).re := by simp; linarith
  have hk : ∀ t, ‖besselKKernel ν w t‖ ≤
      Real.exp (-(y / 2)) * ‖besselKKernel ν ((y / 2 : ℝ) : ℂ) t‖ := by
    intro t
    rw [norm_besselKKernel, norm_besselKKernel, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [ofReal_re]
    nlinarith [Real.one_le_cosh t]
  have hI : ∫ t : ℝ, ‖besselKKernel ν w t‖ ≤
      Real.exp (-(y / 2)) * (2 * (Real.Gamma s * (y / 4) ^ (-s))) := by
    have h := integral_norm_besselKKernel_le hy2 hs hνs
    simp only [ofReal_re] at h
    rw [show y / 2 / 2 = y / 4 by ring] at h
    calc ∫ t : ℝ, ‖besselKKernel ν w t‖
        ≤ ∫ t : ℝ, Real.exp (-(y / 2)) * ‖besselKKernel ν ((y / 2 : ℝ) : ℂ) t‖ :=
          integral_mono (integrable_besselKKernel hw).norm
            ((integrable_besselKKernel hy2).norm.const_mul _) hk
      _ = Real.exp (-(y / 2)) * ∫ t : ℝ, ‖besselKKernel ν ((y / 2 : ℝ) : ℂ) t‖ :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  rw [besselK_eq_half_integral ν hw, norm_mul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  have h1 := (norm_integral_le_integral_norm (μ := volume) (besselKKernel ν w)).trans hI
  have e : (∫ t : ℝ, exp (-(w * (Real.cosh t : ℂ)) + ν * t)) = ∫ t : ℝ, besselKKernel ν w t := rfl
  rw [e]
  linarith

/-- The open sector `|ph z| < π/4`, written as `|Im z| < Re z`. -/
@[expose]
def BesselKIntegral.quarterSector : Set ℂ := {z : ℂ | |z.im| < z.re}

/-- The indicated domain is open: `IsOpen BesselKIntegral.quarterSector`. -/
theorem isOpen_kIntQuarterSector : IsOpen BesselKIntegral.quarterSector :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_re

/-- The stated relation follows from the given hypotheses: `Convex ℝ BesselKIntegral.quarterSector`.
-/
theorem convex_kIntQuarterSector : Convex ℝ BesselKIntegral.quarterSector := by
  have h1 : Convex ℝ {z : ℂ | z.im - z.re < 0} :=
    convex_halfSpace_lt (f := fun z : ℂ => z.im - z.re)
      ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ 0
  have h2 : Convex ℝ {z : ℂ | -z.im - z.re < 0} :=
    convex_halfSpace_lt (f := fun z : ℂ => -z.im - z.re)
      ⟨fun a b => by simp; ring, fun c a => by simp; ring⟩ 0
  convert h1.inter h2 using 1
  ext z
  simp only [BesselKIntegral.quarterSector, mem_ofPred_eq, mem_inter_iff, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Estimate under the stated parameter and domain assumptions: `0 < z.re`. -/
theorem re_pos_of_mem_kIntQuarterSector {z : ℂ}
    (hz : z ∈ BesselKIntegral.quarterSector) : 0 < z.re :=
  (abs_nonneg _).trans_lt hz

/-- Estimate under the stated parameter and domain assumptions: `0 < (z ^ 2).re`. -/
theorem re_sq_pos_of_mem_kIntQuarterSector {z : ℂ} (hz : z ∈ BesselKIntegral.quarterSector) : 0 <
    (z ^ 2).re := by
  have h : |z.im| < z.re := hz
  have h0 := (abs_nonneg z.im).trans_lt h
  rw [sq, mul_re]
  nlinarith [abs_mul_abs_self z.im, abs_nonneg z.im]

/-- Holomorphy of the Schläfli integral on `Re z² > 0`. -/
theorem differentiableOn_kSchlafli_integral (ν : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t : ℝ in Ioi 0,
      exp (-(t : ℂ) - z ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1)) {z : ℂ | 0 < (z ^ 2).re} := by
  have hU : IsOpen {z : ℂ | 0 < (z ^ 2).re} :=
    isOpen_lt continuous_const (continuous_re.comp (continuous_pow 2))
  refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0
    (fun z _ => ?_) ?_ (fun z₀ hz₀ => ?_)
  · exact ContinuousOn.aestronglyMeasurable (fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      have hts : (t : ℂ) ∈ slitPlane := by simpa using ht'
      refine ContinuousAt.continuousWithinAt ?_
      have hc : ContinuousAt (fun s : ℝ => (s : ℂ)) t := continuous_ofReal.continuousAt
      have hne : (4 * (t : ℂ)) ≠ 0 := by
        have : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
        exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) this
      exact (((hc.neg).sub (continuousAt_const.div (continuousAt_const.mul hc) hne)).cexp).mul
        (hc.cpow continuousAt_const hts)) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hne : (4 * (t : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (by exact_mod_cast ht'.ne')
    exact (((differentiable_const _).sub ((differentiable_pow 2).div_const _)).cexp.mul
      (differentiable_const _)).differentiableOn
  · change 0 < (z₀ ^ 2).re at hz₀
    set δ := (z₀ ^ 2).re / 2
    have hδ : 0 < δ := by positivity
    have hV : {z : ℂ | δ < (z ^ 2).re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const (continuous_re.comp (continuous_pow 2))).mem_nhds
        (by change δ < (z₀ ^ 2).re; exact half_lt_self hz₀)
    refine ⟨_, hV, fun t => ‖exp (-(t : ℂ) - ((Real.sqrt δ : ℝ) : ℂ) ^ 2 / (4 * t)) *
      (t : ℂ) ^ (-((ν.re : ℝ) : ℂ) - 1)‖, ?_, ?_⟩
    · have := (integrableOn_kSchlafli_real (Real.sqrt_pos.mpr hδ) (-((ν.re : ℝ) : ℂ))).norm
      exact this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht' : (0 : ℝ) < t := ht
      change δ < (z ^ 2).re at hz
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        norm_cpow_eq_rpow_re_of_pos ht', norm_cpow_eq_rpow_re_of_pos ht']
      have hr : ∀ w : ℂ, (-(t : ℂ) - w / (4 * t)).re = -t - w.re / (4 * t) := by
        intro w
        rw [show w / (4 * t) = w * ((1 / (4 * t) : ℝ) : ℂ) by push_cast; ring]
        simp
        ring
      rw [hr, hr, ← ofReal_pow, ofReal_re, Real.sq_sqrt hδ.le]
      have : (-ν - 1).re = (-((ν.re : ℝ) : ℂ) - 1).re := by simp
      rw [this]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      have h4 : 0 < 4 * t := by positivity
      have := div_le_div_of_nonneg_right hz.le h4.le
      linarith

/-- **Schläfli-type integral for `K_ν`** (DLMF 10.32.10), with the sector `|ph z| < π/4` written
as `|Im z| < Re z`: `K_ν(z) = ½ (z/2)^ν ∫₀^∞ e^{-t - z²/(4t)} t^{-ν-1} dt`, for every complex `ν`.
-/
theorem besselK_eq_integral_schlafli (ν : ℂ) {z : ℂ} (hz : |z.im| < z.re) :
    besselK ν z = 1 / 2 * (z / 2) ^ ν *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - z ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) := by
  have hS : BesselKIntegral.quarterSector ⊆ slitPlane := fun w hw =>
      Or.inl (re_pos_of_mem_kIntQuarterSector hw)
  have hf : AnalyticOnNhd ℂ (besselK ν) BesselKIntegral.quarterSector :=
    ((differentiableOn_besselK_slitPlane ν).mono hS).analyticOnNhd isOpen_kIntQuarterSector
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => 1 / 2 * (w / 2) ^ ν *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - w ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1))
      BesselKIntegral.quarterSector := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_kIntQuarterSector
    refine DifferentiableOn.mul ?_ ((differentiableOn_kSchlafli_integral ν).mono
      fun w hw => re_sq_pos_of_mem_kIntQuarterSector hw)
    refine DifferentiableOn.const_mul (fun w hw => ?_) _
    have hw2 : w / 2 ∈ slitPlane := Or.inl (by
      have := re_pos_of_mem_kIntQuarterSector hw; simp; linarith)
    exact ((differentiableAt_id.div_const 2).cpow_const hw2).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ BesselKIntegral.quarterSector := by simp [BesselKIntegral.quarterSector]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), besselK ν w = 1 / 2 * (w / 2) ^ ν *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - w ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := by
      simpa using Complex.tendsto_ofReal_nhdsNE 1
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with r hr
    exact besselK_ofReal_eq_integral_schlafli hr ν
  exact hf.eqOn_of_preconnected_of_frequently_eq hg convex_kIntQuarterSector.isPreconnected h1
    hfreq hz

/-- Estimate under the stated parameter and domain assumptions: `|z.im| < z.re`. -/
theorem BesselKIntegral.abs_im_lt_re_of_abs_arg_lt {z : ℂ} (hz0 : z ≠ 0) (hz : |z.arg| < π / 4) :
    |z.im| < z.re := by
  set θ := z.arg
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpi := Real.pi_pos
  have habs : |θ| < π / 4 := hz
  have hb := abs_lt.mp habs
  have hcos : Real.cos (π / 4) < Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg θ) (by linarith) habs
  have hsin : |Real.sin θ| < Real.sin (π / 4) := by
    rw [show |Real.sin θ| = Real.sin |θ| by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
          (by linarith)), Real.sin_neg]]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg θ]) (by linarith) habs
  rw [Real.sin_pi_div_four] at hsin
  rw [Real.cos_pi_div_four] at hcos
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, abs_mul, abs_of_pos hn]
  exact mul_lt_mul_of_pos_left (hsin.trans hcos) hn

/-- DLMF 10.32.10 in the phase form `|ph z| < π/4`, `z ≠ 0`. -/
@[dlmf 10.32.E10]
theorem besselK_eq_integral_schlafli_of_abs_arg_lt (ν : ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : |z.arg| < π / 4) :
    besselK ν z = 1 / 2 * (z / 2) ^ ν *
      ∫ t : ℝ in Ioi 0, exp (-(t : ℂ) - z ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) :=
  besselK_eq_integral_schlafli ν (BesselKIntegral.abs_im_lt_re_of_abs_arg_lt hz0 hz)

end DLMF.Bessel
