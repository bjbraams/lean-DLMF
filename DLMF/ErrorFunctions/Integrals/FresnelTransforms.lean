/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
public import Mathlib.Analysis.MellinTransform
import DLMF.ErrorFunctions.Integrals.GaussianAndCauchy
import DLMF.ErrorFunctions.Integrals.GaussianTools
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import ToMathlib.Analysis.SpecialFunctions.Pow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.ErrorFunctions.IntegralTools
import DLMF.Bessel.KMellin
import DLMF.ErrorFunctions.Relations
import DLMF.ErrorFunctions.AnalyticProperties
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Gamma.MellinBarnes
import Mathlib.Analysis.MellinInversion
import DLMF.Gamma.BetaFunction.ParameterIntegrals
import DLMF.Gamma.VerticalBounds
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.ErrorFunctions.Basic.Properties
public import DLMF.ErrorFunctions.Integrals.FresnelMellinBarnes

/-!
# Mellin–Barnes and Laplace transforms of Fresnel functions (DLMF §§7.7, 7.14)

Mellin–Barnes representations of the Fresnel auxiliary functions, Laplace transforms of the
oscillatory Gaussian kernels `cos t²`, `sin t²`, and the Laplace and Fourier transforms of error
functions of DLMF 7.14.1–7.14.3. The Mellin transforms and the Mellin–Barnes integrand live in
`DLMF.ErrorFunctions.Integrals.FresnelMellinBarnes`.

## Main results

* `FresnelMellinBarnes.mellinBarnes`: the Mellin–Barnes integral for the auxiliary functions in
  the right half-plane.
* `fresnelAuxiliaryFComplex_mellinBarnes`, `fresnelAuxiliaryGComplex_mellinBarnes`: the
  Mellin–Barnes integrals for `f(z)` and `g(z)` (DLMF 7.7.13, 7.7.14).
* `laplace_exp_I_sq`: the Laplace transform of `exp(± i t²)`.
* `fresnelAuxiliaryFComplex_laplace_square`, `fresnelAuxiliaryGComplex_laplace_square`: Laplace
  transforms of `cos t²` and `sin t²` (DLMF 7.7.15, 7.7.16).
* `erfc_fourier_halfLine`, `erf_laplace`, `erf_sqrt_laplace`: DLMF 7.14.1–7.14.3.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-! ### Mellin–Barnes integrals for the auxiliary Fresnel functions (DLMF 7.7.13–14)

The Laplace forms 7.7.10–11 and the Gaussian Mellin transform give the Mellin transform of
`X ↦ f(2 X^{1/4}/√π)` and `X ↦ g(2 X^{1/4}/√π)`; Mellin inversion
(`mellinInv_mellin_eq`) gives 7.7.13–14 on the positive axis, and analytic continuation in
`1/z` (`DLMF.Gamma.differentiableOn_integral_mul_cpow`) extends them to `|arg z| < π/2`. -/

section FresnelMellinBarnes

/-- The Mellin–Barnes integral for the auxiliary Fresnel functions (DLMF 7.7.13–14),
in the right half-plane. -/
theorem FresnelMellinBarnes.mellinBarnes (aux : Bool) {c : ℝ} (hc : 0 < c)
    (hc1 : c < ((if aux then 1 else 0 : ℕ) : ℝ) / 2 + 1 / 4) {z : ℂ} (hz : 0 < z.re) :
    ∫ y : ℝ, FresnelMellinBarnes.integrand (3 / 4 - ((if aux then 1 else 0 : ℕ) : ℝ) / 2) c z y =
      2 * π * (2 * π : ℂ) ^ (3 / 2 : ℂ) * FresnelMellinBarnes.auxiliaryFunction aux z := by
  set k : ℕ := if aux then 1 else 0 with hkdef
  set b : ℝ := 3 / 4 - (k : ℝ) / 2 with hb
  have hk : (k : ℝ) ≤ 1 := by simp only [k]; split_ifs <;> norm_num
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcb : 0 < c + b := by rw [hb]; linarith
  have hcb1 : c < 1 - b := by rw [hb]; linarith
  obtain ⟨C, K, hCK⟩ := FresnelMellinBarnes.bound_rescaledAmplitude hc hcb hcb1
  have hG := DLMF.Gamma.differentiableOn_integral_mul_cpow
      (FresnelMellinBarnes.continuous_rescaledAmplitude hc hcb hcb1)
    hCK (4 * c)
  set V : ℂ := 2 * π * (2 * π : ℂ) ^ (3 / 2 : ℂ)
  have hR : DifferentiableOn ℂ (fun w : ℂ => 4 * V * FresnelMellinBarnes.auxiliaryFunction aux w⁻¹)
      {w | 0 < w.re} := by
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    exact (((FresnelMellinBarnes.differentiable_auxiliaryFunction aux).differentiableAt.comp w
      (differentiableAt_inv hw0)).const_mul _).differentiableWithinAt
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_re_gt 0
  have h1 : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hzi : 0 < z⁻¹.re := by
    rw [inv_re]; exact div_pos hz (normSq_pos.mpr (by rintro rfl; simp at hz))
  have key := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 1)
    (hG.analyticOnNhd hU) (hR.analyticOnNhd hU) hconv.isPreconnected h1 ?_ hzi
  · rw [FresnelMellinBarnes.integral_integrand_eq hz]
    simp only at key
    rw [key, inv_inv]; ring
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1,
      (∫ y : ℝ, FresnelMellinBarnes.rescaledAmplitude b c y *
          (x : ℂ) ^ (((4 * c : ℝ) : ℂ) + I * y)) =
        4 * V * FresnelMellinBarnes.auxiliaryFunction aux (x : ℂ)⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x hx
    have hxr : 0 < ((x : ℂ)⁻¹).re := by
      rw [← ofReal_inv, ofReal_re]; exact inv_pos.mpr hx
    have h := FresnelMellinBarnes.integral_integrand_eq (b := b) (c := c) hxr
    rw [inv_inv] at h
    have hr := (FresnelMellinBarnes.integral_integrand_real aux hc hc1 (inv_pos.mpr hx)).2
    rw [← hkdef, ← hb, ofReal_inv, h] at hr
    show _ = 4 * (2 * π * (2 * π : ℂ) ^ (3 / 2 : ℂ)) * _
    linear_combination 4 * hr
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa using Complex.tendsto_ofReal_nhdsNE 1
  exact ht.frequently hev.frequently

end FresnelMellinBarnes

/-- The Mellin–Barnes integral for `f(z)` (DLMF 7.7.13), for `z ≠ 0`, `|ph z| < π/2` and
`0 < c < 1/4`: the integral over `s = c + iy` of
`e^{-s(2 ln π - ln 16 + 4 ln z)} Γ(s)Γ(s + 1/2)Γ(s + 3/4)Γ(1/4 - s)`, a branch of
`(π²z⁴/16)^{-s}`, equals `2π (2π)^{3/2} f(z)`. -/
@[dlmf 7.7.E13]
theorem fresnelAuxiliaryFComplex_mellinBarnes {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π/2) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1/4) :
    HasIntegralWholeLine
        (fun y : ℝ => let s : ℂ := c+y*I;
        exp (-s*(2*log (π : ℂ)-log 16+4*log z))*Gamma s*Gamma (s+1/2)*Gamma (s+3/4)*Gamma (1/4-s))
        (2*π*(2*π : ℂ)^(3/2 : ℂ)*fresnelAuxiliaryFComplex z) := by
  have hre : 0 < z.re := (abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hz0
  have hv := FresnelMellinBarnes.mellinBarnes false hc (by norm_num; linarith) hre
  have e : (3 / 4 - ((if false = true then 1 else 0 : ℕ) : ℝ) / 2) = 3 / 4 := by norm_num
  rw [e] at hv
  have hI := FresnelMellinBarnes.integrable_integrand (b := 3 / 4) hc (by linarith) (by linarith) hz
  have h := FresnelMellinBarnes.hasIntegralWholeLine hI
  rw [hv] at h
  convert h using 2 with y
  simp only [FresnelMellinBarnes.integrand, FresnelMellinBarnes.gammaProduct]
  push_cast
  ring_nf
  simp [FresnelMellinBarnes.auxiliaryFunction]

/-- The Mellin–Barnes integral for `g(z)` (DLMF 7.7.14), for `z ≠ 0`, `|ph z| < π/2` and
`0 < c < 3/4`, of the same form as `fresnelAuxiliaryFComplex_mellinBarnes` with the Gamma product
of DLMF 7.7.14. -/
@[dlmf 7.7.E14]
theorem fresnelAuxiliaryGComplex_mellinBarnes {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π/2) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 3/4) :
    HasIntegralWholeLine
        (fun y : ℝ => let s : ℂ := c+y*I;
        exp (-s*(2*log (π : ℂ)-log 16+4*log z))*Gamma s*Gamma (s+1/2)*Gamma (s+1/4)*Gamma (3/4-s))
        (2*π*(2*π : ℂ)^(3/2 : ℂ)*fresnelAuxiliaryGComplex z) := by
  have hre : 0 < z.re := (abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hz0
  have hv := FresnelMellinBarnes.mellinBarnes true hc (by norm_num; linarith) hre
  have e : (3 / 4 - ((if true = true then 1 else 0 : ℕ) : ℝ) / 2) = 1 / 4 := by norm_num
  rw [e] at hv
  have hI := FresnelMellinBarnes.integrable_integrand (b := 1 / 4) hc (by linarith) (by linarith) hz
  have h := FresnelMellinBarnes.hasIntegralWholeLine hI
  rw [hv] at h
  convert h using 2 with y
  simp only [FresnelMellinBarnes.integrand, FresnelMellinBarnes.gammaProduct]
  push_cast
  ring_nf
  simp [FresnelMellinBarnes.auxiliaryFunction]

/-- The half-line Gaussian Laplace transform on the boundary `Re b = 0`, obtained from the
case `Re b > 0` by dominated convergence. -/
theorem laplace_gaussian_boundary {a b0 : ℂ} (ha : 0 < a.re) (hb0re : b0.re = 0) (hb0ne : b0 ≠ 0)
    (hslit : b0 ∈ slitPlane) (hslit2 : (π:ℂ)/b0 ∈ slitPlane) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*exp (-(b0*(t:ℂ)^2))) =
      (π/b0)^(1/2 : ℂ)/2*exp ((a/2)^2/b0)*erfc ((a/2)/b0^(1/2 : ℂ)) := by
  set R : ℂ → ℂ := fun b => (π/b)^(1/2 : ℂ)/2*exp (((a/2)^2-b*0)/b)*
    erfc (b^(1/2 : ℂ)*((0:ℝ):ℂ)+(a/2)/b^(1/2 : ℂ)) with hR
  set A : ℝ → ℂ := fun δ => (δ:ℂ)+b0 with hA
  have hT : ∀ δ : ℝ, 0 < δ →
      (∫ t : ℝ in Ioi 0, exp (-(A δ*(t:ℂ)^2+2*(a/2)*t+0))) = R (A δ) := by
    intro δ hδ
    exact gaussian_quadratic_tail (by simp [hA, hb0re, hδ]) (a/2) 0 0
  have hDCT : Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0, exp (-(A δ*(t:ℂ)^2+2*(a/2)*t+0)))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioi 0, exp (-a*t)*exp (-(b0*(t:ℂ)^2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-a.re*t)) ?_ ?_
      (exp_neg_integrableOn_Ioi 0 ha) ?_
    · exact Eventually.of_forall fun δ =>
        (by fun_prop : Continuous fun t : ℝ =>
              exp (-(A δ*(t:ℂ)^2+2*(a/2)*t+0))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : (0:ℝ) < δ := hδ
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht : (0:ℝ) < t := ht
      rw [Complex.norm_exp, Real.exp_le_exp]
      have : (-(A δ*(t:ℂ)^2+2*(a/2)*t+0)).re = -(δ*t^2) - a.re*t := by
        simp [hA, hb0re, ← ofReal_pow]; ring
      rw [this]
      nlinarith [mul_pos hδ (pow_pos ht 2)]
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun δ : ℝ => exp (-(A δ*(t:ℂ)^2+2*(a/2)*t+0)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      convert this using 2
      rw [← Complex.exp_add]
      congr 1
      simp only [hA]
      push_cast
      ring
  have hs0 : b0^(1/2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; simp [hb0ne]
  have hRc : ContinuousAt R b0 := by
    have h1 : ContinuousAt (fun b : ℂ => (π/b)^(1/2 : ℂ)) b0 :=
      (continuousAt_cpow_const hslit2).comp (continuousAt_const.div continuousAt_id hb0ne)
    have h2 : ContinuousAt (fun b : ℂ => b^(1/2 : ℂ)) b0 := continuousAt_cpow_const hslit
    have he : Continuous erfc := by
      have : Continuous erf := differentiable_erf.continuous
      unfold erfc; fun_prop
    simp only [hR]
    refine ((h1.div_const 2).mul ?_).mul ?_
    · exact Complex.continuous_exp.continuousAt.comp
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
            continuousAt_id hb0ne)
    · exact he.continuousAt.comp ((h2.mul continuousAt_const).add (continuousAt_const.div h2 hs0))
  have hAt : Tendsto A (𝓝[>] 0) (𝓝 b0) := by
    have : Tendsto A (𝓝 0) (𝓝 (((0:ℝ):ℂ)+b0)) :=
        ((continuous_ofReal.add continuous_const).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun δ : ℝ => ∫ t : ℝ in Ioi 0, exp (-(A δ*(t:ℂ)^2+2*(a/2)*t+0)))
      (𝓝[>] 0) (𝓝 (R b0)) := by
    refine (hRc.tendsto.comp hAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hT δ hδ).symm
  rw [tendsto_nhds_unique hDCT hlim2]
  simp [hR]

/-- Laplace transform of `exp(± i t²)`: for `ε = ±1` and `Re a > 0`,
`∫₀^∞ e^{-at} e^{iεt²} dt = √(π/2) (f(z) + iε g(z))` with `z = a/√(2π)`. -/
theorem laplace_exp_I_sq {a : ℂ} (ha : 0 < a.re) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*exp (ε*I*(t:ℂ)^2)) =
      Real.sqrt (π/2)*(fresnelAuxiliaryFComplex (a/Real.sqrt (2*π)) +
        ε*I*fresnelAuxiliaryGComplex (a/Real.sqrt (2*π))) := by
  have hneg : (-ε = 1 ∨ -ε = -1) := by rcases hε with rfl | rfl <;> norm_num
  have hF := FresnelAuxiliary.signed_erfc (a/Real.sqrt (2*π)) hneg
  have hζ : fresnelZetaComplex (-ε) (a/Real.sqrt (2*π)) =
      Real.sqrt π/2*(1+ε*I)*(a/Real.sqrt (2*π)) := by
    unfold fresnelZetaComplex; push_cast; ring
  rw [hζ] at hF
  push_cast at hF
  rw [show -(ε:ℂ)*I = -((ε:ℂ)*I) by ring] at hF
  have hσre : ((ε:ℂ)*I).re = 0 := by simp
  have hσim : ((ε:ℂ)*I).im ≠ 0 := by simp; rcases hε with rfl | rfl <;> norm_num
  have hσ2 : ((ε:ℂ)*I)^2 = -1 := by
    rw [mul_pow, I_sq]; rcases hε with rfl | rfl <;> norm_num
  have heI : ∀ t : ℝ, exp (ε*I*(t:ℂ)^2) = exp (-(-((ε:ℂ)*I)*(t:ℂ)^2)) := fun t => by ring_nf
  simp_rw [heI]
  generalize (ε:ℂ)*I = σ at hσre hσim hσ2 hF ⊢
  have hb0ne : -σ ≠ 0 := fun h => hσim (by simpa using congrArg Complex.im h)
  have hslit : -σ ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simpa using hσim
  have hpσ : (π:ℂ)/(-σ) = π*σ := by
    have : σ ≠ 0 := fun h => hb0ne (by simp [h])
    rw [eq_comm, eq_div_iff hb0ne]; linear_combination -(π:ℂ)*hσ2
  have hslit2 : (π:ℂ)/(-σ) ∈ slitPlane := by
    rw [hpσ, mem_slitPlane_iff]; right
    simp [Real.pi_ne_zero, hσim, hσre]
  rw [laplace_gaussian_boundary ha (by simpa using hσre) hb0ne hslit hslit2]
  have hsq2 : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsqp : ((Real.sqrt π:ℝ):ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hs2 : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hsp : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsb : (-σ)^(1/2 : ℂ) = (1-σ)/Real.sqrt 2 := by
    rw [show -σ = ((1-σ)/Real.sqrt 2)^2 by
      rw [div_pow, hsq2]; linear_combination (-1/2:ℂ)*hσ2]
    refine sq_cpow_half ?_
    rw [div_ofReal_re]; refine div_pos ?_ (Real.sqrt_pos.mpr two_pos); simp [hσre]
  have hpb : ((π:ℂ)/(-σ))^(1/2 : ℂ) = Real.sqrt π*(1+σ)/Real.sqrt 2 := by
    rw [hpσ, show (π:ℂ)*σ = (Real.sqrt π*(1+σ)/Real.sqrt 2)^2 by
      rw [div_pow, mul_pow, hsq2, hsqp]; linear_combination (-(π:ℂ)/2)*hσ2]
    refine sq_cpow_half ?_
    rw [div_ofReal_re]; refine div_pos ?_ (Real.sqrt_pos.mpr two_pos)
    rw [re_ofReal_mul]; simp [hσre]; exact Real.pi_pos
  have h2p : ((Real.sqrt (2*π):ℝ):ℂ) = Real.sqrt 2*Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have h1σ : (1:ℂ)-σ ≠ 0 := by
    intro h; apply hσim; have := congrArg Complex.im h; simp at this; simp [← this]
  set ζ := Real.sqrt π/2*(1+σ)*(a/Real.sqrt (2*π))
  have hz : (a/2)/(-σ)^(1/2 : ℂ) = ζ := by
    rw [hsb]; simp only [ζ]; rw [h2p]
    field_simp
    linear_combination a*hσ2 + a*hsq2
  have hz2 : (a/2)^2/(-σ) = ζ^2 := by
    rw [← hz, div_pow (a/2), cpow_half_sq hb0ne]
  rw [hpb, hz, hz2]
  set E := exp (ζ^2)*erfc ζ
  set f := fresnelAuxiliaryFComplex (a/Real.sqrt (2*π))
  set g := fresnelAuxiliaryGComplex (a/Real.sqrt (2*π))
  have hE : E = (1+σ)*(g-σ*f) := by
    linear_combination (-(1+σ))*hF + E/2*hσ2
  have hsq : (Real.sqrt (π/2):ℂ) = Real.sqrt π/Real.sqrt 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]; push_cast; ring
  rw [hsq, mul_assoc _ (exp _), show exp (ζ^2)*erfc ζ = E from rfl]
  linear_combination (Real.sqrt π/Real.sqrt 2*(1+σ)/2)*hE +
    (Real.sqrt π/Real.sqrt 2*(-f+(g-σ*f)/2))*hσ2

/-- Integrability of `e^{-at} e^{iεt²}` on `(0, ∞)`. -/
theorem integrableOn_exp_mul_exp_I_sq {a : ℂ} (ha : 0 < a.re) (ε : ℝ) :
    IntegrableOn (fun t : ℝ => exp (-a*t)*exp (ε*I*(t:ℂ)^2)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 ha).mono' (by fun_prop : Continuous fun t : ℝ =>
    exp (-a*t)*exp (ε*I*(t:ℂ)^2)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (ε*I*(t:ℂ)^2).re = 0 := by simp [← ofReal_pow]
  rw [h1]; simp

/-- `∫₀^∞ e^{-at} cos(t²) dt = √(π/2) f(a/√(2π))` for `Re a > 0` (DLMF 7.7.15). -/
@[dlmf 7.7.E15]
theorem fresnelAuxiliaryFComplex_laplace_square {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*cos ((t : ℂ)^2))=Real.sqrt (π/2)*fresnelAuxiliaryFComplex
        (a/Real.sqrt (2*π)) := by
  have h1 := laplace_exp_I_sq ha (Or.inl rfl)
  have h2 := laplace_exp_I_sq ha (Or.inr rfl)
  have e : (fun t : ℝ => exp (-a*t)*cos ((t : ℂ)^2)) = fun t : ℝ =>
      (exp (-a*t)*exp (((1:ℝ):ℂ)*I*(t:ℂ)^2) + exp (-a*t)*exp (((-1:ℝ):ℂ)*I*(t:ℂ)^2))/2 := by
    funext t; rw [Complex.cos]; push_cast; ring_nf
  rw [e, integral_div, integral_add (integrableOn_exp_mul_exp_I_sq ha 1)
    (integrableOn_exp_mul_exp_I_sq ha (-1)), h1, h2]
  push_cast; ring

/-- `∫₀^∞ e^{-at} sin(t²) dt = √(π/2) g(a/√(2π))` for `Re a > 0` (DLMF 7.7.16). -/
@[dlmf 7.7.E16]
theorem fresnelAuxiliaryGComplex_laplace_square {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*sin ((t : ℂ)^2))=Real.sqrt (π/2)*fresnelAuxiliaryGComplex
        (a/Real.sqrt (2*π)) := by
  have h1 := laplace_exp_I_sq ha (Or.inl rfl)
  have h2 := laplace_exp_I_sq ha (Or.inr rfl)
  have e : (fun t : ℝ => exp (-a*t)*sin ((t : ℂ)^2)) = fun t : ℝ =>
      (exp (-a*t)*exp (((-1:ℝ):ℂ)*I*(t:ℂ)^2) - exp (-a*t)*exp (((1:ℝ):ℂ)*I*(t:ℂ)^2))*I/2 := by
    funext t; rw [Complex.sin]; push_cast; ring_nf
  rw [e, integral_div, integral_mul_const, integral_sub (integrableOn_exp_mul_exp_I_sq ha (-1))
    (integrableOn_exp_mul_exp_I_sq ha 1), h1, h2]
  push_cast; ring_nf; rw [I_sq]; ring

/-- For `|ph b| < π/4`: `∫₀^∞ e^{2iat} erfc(bt) dt = F(a/b)/(a√π) + (i/(2a))(1 - e^{-(a/b)²})`,
and `1/(b√π)` at `a = 0` (DLMF 7.14.1). -/
@[dlmf 7.14.E1]
theorem erfc_fourier_halfLine {b : ℂ} (hb0 : b ≠ 0) (hb : |arg b| < π/4) (a : ℂ) :
    (∫ t : ℝ in Ioi 0, exp (2*I*a*t)*erfc (b*t))=if a=0 then 1/(b*Real.sqrt π) else
        dawsonF (a/b)/(a*Real.sqrt π)+I/(2*a)*(1-exp (-(a/b)^2)) := by
  have hbr : 0 < b.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (by linarith [Real.pi_pos])).resolve_right hb0
  have hb2 := re_sq_pos_of_abs_arg_lt hb0 hb
  set β := (b^2).re
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : (b^2)^(1/2 : ℂ) = b := sq_cpow_half hbr
  obtain ⟨C, hC0, hC⟩ := exists_norm_erfc_mul_le hb0 hb
  -- the Gaussian majorant
  have hnexp (t : ℝ) : ‖exp (2*I*a*t)‖ = Real.exp (-2*a.im*t) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hmaj : ∀ t : ℝ, 0 < t → ‖exp (2*I*a*t)*erfc (b*t)‖ ≤ C*Real.exp (-β*t^2+(-2*a.im)*t) := by
    intro t ht
    rw [norm_mul, hnexp, show -β*t^2+(-2*a.im)*t = -2*a.im*t + -β*t^2 by ring, Real.exp_add]
    have := hC t ht
    have : 0 ≤ Real.exp (-2*a.im*t) := (Real.exp_pos _).le
    nlinarith
  have hgint : Integrable (fun t : ℝ => C*Real.exp (-β*t^2+(-2*a.im)*t)) := by
    have := (integrable_cexp_quadratic (b := (β:ℂ)) (by simpa using hb2) ((-2*a.im:ℝ):ℂ) 0).norm
    refine (this.const_mul C).congr (ae_of_all _ fun t => ?_)
    simp only
    rw [Complex.norm_exp]
    congr 2; simp [← ofReal_pow]
  have hmajlim : Tendsto (fun t : ℝ => C*Real.exp (-β*t^2+(-2*a.im)*t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t*(β*t+2*a.im)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop' hb2))
    have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have h3 := h2.const_mul C
    rw [mul_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply]; congr 2; ring
  have hint : IntegrableOn (fun t : ℝ => exp (2*I*a*t)*erfc (b*t)) (Ioi 0) := by
    refine Integrable.mono' hgint.integrableOn ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by
        have : Continuous erfc := by unfold erfc; have :=
                                       differentiable_erf.continuous; fun_prop
        fun_prop))
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hmaj t ht)
  have hPlim : Tendsto (fun t : ℝ => exp (2*I*a*t)*erfc (b*t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmajlim
    filter_upwards [eventually_gt_atTop 0] with t ht using hmaj t ht
  have herfc (t : ℝ) : HasDerivAt (fun t : ℝ => erfc (b*(t:ℂ)))
      (-(2/Real.sqrt π*exp (-(b*t)^2)*b)) t := by
    have := (hasDerivAt_erf (b*t)).comp t (((hasDerivAt_id (t:ℂ)).const_mul b).comp_ofReal)
    simpa [erfc, Function.comp_def] using this.const_sub 1
  split_ifs with ha
  · subst ha
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
    set F : ℝ → ℂ := fun t => t*erfc (b*t) - exp (-(b^2)*t^2)/(b*Real.sqrt π) with hF
    have hd (t : ℝ) : HasDerivAt F (erfc (b*t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => exp (-(b^2)*(t:ℂ)^2))
          (exp (-(b^2)*t^2)*(-(b^2)*(2*t))) t := by
        have := (((hasDerivAt_id (t:ℂ)).pow 2).const_mul (-(b^2))).cexp
        simpa using this.comp_ofReal
      have := ((hasDerivAt_id t).ofReal_comp.mul (herfc t)).sub (h1.div_const (b*Real.sqrt π))
      convert this using 1
      · funext s; simp [F]
      · have e : exp (-(b*t)^2) = exp (-(b^2)*t^2) := by congr 1; ring
        rw [e]; simp; field_simp; ring
    have hlim : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (t:ℂ)*erfc (b*t)) atTop (𝓝 0) := by
        have hs0 : 0 < Real.sqrt (π*β) := Real.sqrt_pos.mpr (by positivity)
        have hm : Tendsto (fun t : ℝ => Real.exp (-β*t^2)/Real.sqrt (π*β)) atTop (𝓝 0) := by
          have := (Real.tendsto_exp_atBot.comp
              ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
            (by linarith : -β < 0))).div_const (Real.sqrt (π*β))
          simpa using this
        refine squeeze_zero_norm' ?_ hm
        filter_upwards [eventually_gt_atTop 0] with t ht
        obtain ⟨h1, h2⟩ := re_mul_ofReal_pos_and_sq hb0 hb ht
        have hre : ((b*t)^2).re = β*t^2 := by rw [mul_pow, ← ofReal_pow, re_mul_ofReal]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hb := norm_erfc_le h1 h2
        rw [Complex.norm_exp, neg_re, hre, show π*(β*t^2) = (π*β)*t^2 by ring,
          Real.sqrt_mul' _ (sq_nonneg t), Real.sqrt_sq ht.le] at hb
        calc t*‖erfc (b*t)‖ ≤ t*(Real.exp (-(β*t^2))/(Real.sqrt (π*β)*t)) :=
              mul_le_mul_of_nonneg_left hb ht.le
          _ = _ := by rw [show -(β*t^2) = -β*t^2 by ring]; field_simp
      have h2 : Tendsto (fun t : ℝ => exp (-(b^2)*(t:ℂ)^2)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : Tendsto (fun t : ℝ => Real.exp (-β*t^2)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
              ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith))
        refine this.congr fun t => ?_
        rw [Complex.norm_exp]; congr 1
        rw [← ofReal_pow, re_mul_ofReal, neg_re]
      simpa [hF] using h1.sub (h2.div_const (b*Real.sqrt π))
    have hint0 : IntegrableOn (fun t : ℝ => erfc (b*t)) (Ioi 0) := by
      refine hint.congr_fun (fun t _ => by simp) measurableSet_Ioi
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
      (fun t _ => hd t) hint0 hlim]
    simp [hF]
  · have hQ := hasDerivAt_gaussianQuadratic hb2 (-I*a) 0
    simp only [hsq] at hQ
    set Q : ℝ → ℂ := fun t => -(Real.sqrt π/(2*b))*exp (((-I*a)^2-b^2*0)/b^2)*erfc (b*t+(-I*a)/b)
    set F : ℝ → ℂ := fun t => exp (2*I*a*t)*erfc (b*t)/(2*I*a) + b/(I*a*Real.sqrt π)*Q t with hF
    have hd (t : ℝ) : HasDerivAt F (exp (2*I*a*t)*erfc (b*t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => exp (2*I*a*(t:ℂ))) (exp (2*I*a*t)*(2*I*a)) t := by
        have := ((hasDerivAt_id (t:ℂ)).const_mul (2*I*a)).cexp
        simpa using this.comp_ofReal
      have := ((h1.mul (herfc t)).div_const (2*I*a)).add ((hQ t).const_mul (b/(I*a*Real.sqrt π)))
      convert this using 1
      have e : exp (-(b^2*(t:ℂ)^2+2*(-I*a)*t+0)) = exp (2*I*a*t)*exp (-(b*t)^2) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [e]; field_simp; ring
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hQ0 : Tendsto Q atTop (𝓝 0) := by
        have := (tendsto_erfc_mul_add_atTop hbr hb2 ((-I*a)/b)).const_mul
          (-(Real.sqrt π/(2*b))*exp (((-I*a)^2-b^2*0)/b^2))
        simpa [Q] using this
      have := (hPlim.div_const (2*I*a)).add (hQ0.const_mul (b/(I*a*Real.sqrt π)))
      simpa [hF] using this
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
      (fun t _ => hd t) hint hlim]
    simp only [hF, Q, ofReal_zero, mul_zero, Complex.exp_zero, zero_add]
    set w := a/b
    have hD := (dawsonF_faddeeva w).2
    have hk : ((-I*a)^2-0)/b^2 = -w^2 := by
      simp only [w]; field_simp; ring_nf; rw [I_sq]; ring
    have hm : -I*a/b = -(I*w) := by simp only [w]; ring
    rw [hk, hm, erfc_neg, hD]
    have hb' : b ≠ 0 := hb0
    simp only [erfc, erf_zero, sub_zero]
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- For `Re a > 0` and `|ph b| < π/4`: `∫₀^∞ e^{-at} erf(bt) dt = (1/a) e^{a²/(4b²)} erfc(a/(2b))`
(DLMF 7.14.2). -/
@[dlmf 7.14.E2]
theorem erf_laplace {a b : ℂ} (ha : 0 < a.re) (hb0 : b ≠ 0) (hb : |arg b| < π/4) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*erf (b*t))=exp (a^2/(4*b^2))/a*erfc (a/(2*b)) := by
  have hbr : 0 < b.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (by linarith [Real.pi_pos])).resolve_right hb0
  have hb2 := re_sq_pos_of_abs_arg_lt hb0 hb
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : (b^2)^(1/2 : ℂ) = b := sq_cpow_half hbr
  have hQ := hasDerivAt_gaussianQuadratic hb2 (a/2) 0
  simp only [hsq] at hQ
  set Q : ℝ → ℂ := fun t => -(Real.sqrt π/(2*b))*exp (((a/2)^2-b^2*0)/b^2)*erfc (b*t+a/2/b)
  set F : ℝ → ℂ := fun t => -(exp (-a*t)*erf (b*t))/a + 2*b/(a*Real.sqrt π)*Q t with hF
  have hd (t : ℝ) : HasDerivAt F (exp (-a*t)*erf (b*t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => exp (-a*(t:ℂ))) (exp (-a*t)*(-a)) t := by
      have := ((hasDerivAt_id (t:ℂ)).const_mul (-a)).cexp
      simpa using this.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => erf (b*(t:ℂ))) (2/Real.sqrt π*exp (-(b*t)^2)*b) t := by
      have := (hasDerivAt_erf (b*t)).comp t
        (((hasDerivAt_id (t:ℂ)).const_mul b).comp_ofReal)
      simpa [Function.comp_def] using this
    have := ((h1.mul h2).neg.div_const a).add ((hQ t).const_mul (2*b/(a*Real.sqrt π)))
    convert this using 1
    have e : exp (-(b^2*(t:ℂ)^2+2*(a/2)*t+0)) = exp (-a*t)*exp (-(b*t)^2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e]; field_simp; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hQ0 : Tendsto Q atTop (𝓝 0) := by
      have := (tendsto_erfc_mul_add_atTop hbr hb2 (a/2/b)).const_mul
        (-(Real.sqrt π/(2*b))*exp (((a/2)^2-b^2*0)/b^2))
      simpa [Q] using this
    have hP : Tendsto (fun t : ℝ => exp (-a*t)*erf (b*t)) atTop (𝓝 0) := by
      have hev : ∀ᶠ t : ℝ in atTop, ‖exp (-a*t)*erf (b*t)‖ ≤ 2*Real.exp (-a.re*t) := by
        filter_upwards [eventually_gt_atTop 0] with t ht
        obtain ⟨h1, h2⟩ := re_mul_ofReal_pos_and_sq hb0 hb ht
        rw [norm_mul, Complex.norm_exp]
        have : (-a*(t:ℂ)).re = -a.re*t := by simp
        rw [this, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_erf_le_two h1 h2) (Real.exp_pos _).le
      refine squeeze_zero_norm' hev ?_
      have : Tendsto (fun t : ℝ => -a.re*t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
    have := (hP.neg.div_const a).add (hQ0.const_mul (2*b/(a*Real.sqrt π)))
    simpa [hF] using this
  have hint : IntegrableOn (fun t : ℝ => exp (-a*t)*erf (b*t)) (Ioi 0) := by
    have hg : IntegrableOn (fun t : ℝ => 2*Real.exp (-a.re*t)) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 ha).const_mul 2 :)
    refine Integrable.mono' hg ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by
        have := differentiable_erf.continuous; fun_prop))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      obtain ⟨h1, h2⟩ := re_mul_ofReal_pos_and_sq hb0 hb ht
      rw [norm_mul, Complex.norm_exp]
      have : (-a*(t:ℂ)).re = -a.re*t := by simp
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_erf_le_two h1 h2) (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun t _ => hd t) hint hlim]
  simp only [hF, Q, ofReal_zero, mul_zero, erf_zero, zero_add]
  have hb0' : b^2 ≠ 0 := pow_ne_zero 2 hb0
  rw [show ((a/2)^2-0)/b^2 = a^2/(4*b^2) by field_simp; ring, show a/2/b = a/(2*b) by ring]
  field_simp
  ring

/-- `(b/c)^{1/2} = b^{1/2}/c^{1/2}` in the right half-plane. -/
theorem div_cpow_half {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) :
    (b/c)^(1/2 : ℂ) = b^(1/2 : ℂ)/c^(1/2 : ℂ) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set p := b^(1/2 : ℂ); set q := c^(1/2 : ℂ)
  have hp2 : p^2 = b := cpow_half_sq hb0
  have hq2 : q^2 = c := cpow_half_sq hc0
  have hp : 0 < p.re := re_cpow_half_pos hb
  have hq : 0 < q.re := re_cpow_half_pos hc
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have ep : (p^2).re = p.re^2 - p.im^2 := by simp [sq]
  have eq : (q^2).re = q.re^2 - q.im^2 := by simp [sq]
  rw [hp2] at ep; rw [hq2] at eq
  have hre : 0 < (p/q).re := by
    rw [div_re]
    have hn : 0 < normSq q := normSq_pos.mpr hq0
    have hlt : (p.im*q.im)^2 < (p.re*q.re)^2 := by
      rw [mul_pow, mul_pow]
      have h3 : p.im^2*q.im^2 ≤ p.re^2*q.im^2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h4 : p.re^2*q.im^2 < p.re^2*q.re^2 :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      linarith
    have := abs_lt_of_sq_lt_sq hlt (by positivity)
    have h5 : 0 < p.re*q.re + p.im*q.im := by linarith [neg_abs_le (p.im*q.im)]
    rw [← add_div]
    exact div_pos (by linarith) hn
  rw [← sq_cpow_half hre, div_pow, hp2, hq2]

/-- For `Re a > 0` and `Re b > 0`: `∫₀^∞ e^{-at} erf(√(bt)) dt = (b/(a + b))^{1/2}/a` (DLMF 7.14.3).
-/
@[dlmf 7.14.E3]
theorem erf_sqrt_laplace {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*erf ((b*t)^(1/2 : ℂ)))=(b/(a+b))^(1/2 : ℂ)/a := by
  set c := a+b with hcdef
  have hc : 0 < c.re := by simp [hcdef]; linarith
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set p := b^(1/2 : ℂ); set q := c^(1/2 : ℂ)
  have hp2 : p^2 = b := cpow_half_sq hb0
  have hq2 : q^2 = c := cpow_half_sq hc0
  have hpre : 0 < p.re := re_cpow_half_pos hb
  have hqre : 0 < q.re := re_cpow_half_pos hc
  have hq0 : q ≠ 0 := fun h => by simp [h] at hqre
  have hp0 : (Real.sqrt π:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsplit (t : ℝ) (ht : 0 < t) : (b*t)^(1/2 : ℂ) = p*(t:ℂ)^(1/2 : ℂ) := by
    rw [mul_comm, ofReal_mul_cpow_of_pos ht hb0, mul_comm]
  set K := p/(a*q)
  set F : ℝ → ℂ := fun t => -(exp (-a*t)/a)*erf (p*(t:ℂ)^(1/2 : ℂ)) + K*erf (q*(t:ℂ)^(1/2 : ℂ))
    with hF
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt F (exp (-a*t)*erf ((b*t)^(1/2 : ℂ))) t := by
    intro t ht
    have hm : (t:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff, ht]
    have ht0 : (t:ℂ)^(1/2 : ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; simp [ht.ne']
    have hts : ((t:ℂ)^(1/2 : ℂ))^2 = t := cpow_half_sq (by exact_mod_cast ht.ne')
    have h1 : HasDerivAt (fun t : ℝ => (t:ℂ)^(1/2 : ℂ)) ((1/2:ℂ)*(((t:ℂ)^(1/2 : ℂ))⁻¹)) t := by
      have := ((hasDerivAt_id (t:ℂ)).cpow_const (c := (1/2:ℂ)) hm).comp_ofReal
      rw [show (1/2:ℂ)-1 = -(1/2) by norm_num, cpow_neg] at this
      simpa using this
    have hE (r : ℂ) : HasDerivAt (fun t : ℝ => erf (r*(t:ℂ)^(1/2 : ℂ)))
        (2/Real.sqrt π*exp (-(r*(t:ℂ)^(1/2 : ℂ))^2)*(r*((1/2:ℂ)*(((t:ℂ)^(1/2 : ℂ))⁻¹)))) t :=
      (hasDerivAt_erf _).comp t (h1.const_mul r)
    have hexp : HasDerivAt (fun t : ℝ => exp (-a*(t:ℂ))) (exp (-a*t)*(-a)) t := by
      have := ((hasDerivAt_id (t:ℂ)).const_mul (-a)).cexp
      simpa using this.comp_ofReal
    have h := (((hexp.div_const a).mul (hE p)).neg).add ((hE q).const_mul K)
    convert h using 1
    · funext s; simp [hF]
    · rw [hsplit t ht, mul_pow, mul_pow, hts, hp2, hq2]
      have hex : exp (-((a:ℂ)*t))*exp (-((t:ℂ)*b)) = exp (-((t:ℂ)*c)) := by
        rw [← Complex.exp_add]; congr 1; simp [hcdef]; ring
      simp only [K]
      field_simp
      linear_combination p*hex
  have hsqrt (t : ℝ) (ht : 0 ≤ t) : (t:ℂ)^(1/2 : ℂ) = ((Real.sqrt t:ℝ):ℂ) := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring, ← ofReal_cpow ht, Real.sqrt_eq_rpow]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (t:ℂ)^(1/2 : ℂ)) 0 := by
      have : ContinuousAt (fun y : ℂ => y^(1/2:ℂ)) ((0:ℝ):ℂ) :=
        continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun t : ℝ => (t:ℂ)) (by fun_prop)
    have he : Continuous erf := differentiable_erf.continuous
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hF]
    exact (((by fun_prop : Continuous fun t : ℝ => exp (-a*t)/a).continuousAt.neg).mul
      (he.continuousAt.comp (h1.const_mul p))).add (continuousAt_const.mul
      (he.continuousAt.comp (h1.const_mul q)))
  have hlim : Tendsto F atTop (𝓝 (0 + K*1)) := by
    refine Tendsto.add ?_ (Tendsto.const_mul K ?_)
    · have hev : ∀ᶠ t : ℝ in atTop, ‖-(exp (-a*t)/a)*erf (p*(t:ℂ)^(1/2 : ℂ))‖ ≤
          2/‖a‖*Real.exp (-a.re*t) := by
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hsqrt t ht.le, norm_mul, norm_neg, norm_div, Complex.norm_exp]
        have h1 : 0 < (p*((Real.sqrt t:ℝ):ℂ)).re := by
          rw [re_mul_ofReal]; exact mul_pos hpre (Real.sqrt_pos.mpr ht)
        have h2 : 0 < ((p*((Real.sqrt t:ℝ):ℂ))^2).re := by
          rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le, hp2, re_mul_ofReal]; positivity
        have := norm_erf_le_two h1 h2
        have hre : (-a*(t:ℂ)).re = -a.re*t := by simp
        rw [hre]
        have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        calc Real.exp (-a.re*t)/‖a‖*‖erf (p*((Real.sqrt t:ℝ):ℂ))‖ ≤ Real.exp (-a.re*t)/‖a‖*2 := by
              gcongr
          _ = _ := by ring
      refine squeeze_zero_norm' hev ?_
      have : Tendsto (fun t : ℝ => -a.re*t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (2/‖a‖)
    · have h0 : Tendsto (fun t : ℝ => erfc (q*(t:ℂ)^(1/2 : ℂ))) atTop (𝓝 0) := by
        refine tendsto_erfc_zero_of_re_sq ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with t ht
          rw [hsqrt t ht.le, re_mul_ofReal]; exact mul_pos hqre (Real.sqrt_pos.mpr ht)
        · have h0 : Tendsto (fun t : ℝ => c.re*t) atTop atTop := tendsto_id.const_mul_atTop' hc
          refine h0.congr' ?_
          filter_upwards [eventually_ge_atTop 0] with t ht
          rw [hsqrt t ht, mul_pow, ← ofReal_pow, Real.sq_sqrt ht, hq2, re_mul_ofReal]
      have := h0.const_sub 1
      simp only [sub_zero] at this
      refine this.congr fun t => ?_
      simp [erfc]
  have hint : IntegrableOn (fun t : ℝ => exp (-a*t)*erf ((b*t)^(1/2 : ℂ))) (Ioi 0) := by
    have hg : IntegrableOn (fun t : ℝ => 2*Real.exp (-a.re*t)) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 ha).const_mul 2 :)
    refine hg.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht : (0:ℝ) < t := ht
      have hm : b*(t:ℂ) ∈ slitPlane := Or.inl (by rw [re_mul_ofReal]; positivity)
      have hc1 : ContinuousAt (fun y : ℂ => y^(1/2:ℂ)) (b*(t:ℂ)) := continuousAt_cpow_const hm
      refine ContinuousAt.continuousWithinAt ?_
      exact (by fun_prop : Continuous fun t : ℝ => exp (-a*t)).continuousAt.mul
        (differentiable_erf.continuous.continuousAt.comp
          (hc1.comp (f := fun t : ℝ => b*(t:ℂ)) (by fun_prop)))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht : (0:ℝ) < t := ht
      have hbt : 0 < (b*(t:ℂ)).re := by rw [re_mul_ofReal]; positivity
      have h1 := re_cpow_half_pos hbt
      have h2 : 0 < (((b*(t:ℂ))^(1/2 : ℂ))^2).re := by
        rw [cpow_half_sq (fun h => by simp [h] at hbt)]; exact hbt
      rw [norm_mul, Complex.norm_exp, mul_comm]
      have : (-a*(t:ℂ)).re = -a.re*t := by simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (norm_erf_le_two h1 h2) (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t ht => hd t ht) hint hlim]
  have h00 : ((0:ℝ):ℂ)^(1/2 : ℂ) = 0 := by simp
  simp only [hF, h00, mul_zero, erf_zero, zero_add, sub_zero]
  rw [div_cpow_half hb hc]
  simp only [K]
  change p/(a*q)*1 = p/q/a
  field_simp

end DLMF.Confluent
end
