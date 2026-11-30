/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
import DLMF.ErrorFunctions.Integrals.FresnelTransforms
import DLMF.ErrorFunctions.Integrals.GaussianAndCauchy
import DLMF.ErrorFunctions.Integrals.GaussianTools
import DLMF.ErrorFunctions.Relations
import DLMF.ErrorFunctions.AnalyticProperties
import DLMF.Confluent.ErrorFunctions
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Antiderivatives for the Laplace transforms of error functions

The antiderivatives used for DLMF 7.14.4 and its companion, and the transform of DLMF 7.14.4.

## Main definitions

* `ErrorFunctionIntegrals.laplaceAntideriv`: the antiderivative (in `x = √t`) used for DLMF 7.14.4.

## Main results

* `ErrorFunctionIntegrals.laplace_plus`: the transform of DLMF 7.14.4 for `Re a > 0`, `Re b > 0`,
  `Re c ≥ 0`, by continuity from `Re c > 0`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

/-! ### Tools for DLMF 7.14.4 and its companion -/

/-- The antiderivative (in `x = √t`) for the Laplace transforms of DLMF 7.14.4. -/
@[expose]
noncomputable def ErrorFunctionIntegrals.laplaceAntideriv (p α β γ : ℂ) (x : ℝ) : ℂ :=
  1/p*exp (p*(x:ℂ)^2)*erfc (α*x+γ/x) - exp (-2*α*γ)/p*((1+α/β)/2*exp (2*β*γ)*erfc (β*x+γ/x) +
    (α/β-1)/2*exp (-2*β*γ)*erfc (β*x+(-γ)/x))

/-- At `x`, the function `(ErrorFunctionIntegrals.laplaceAntideriv p α β γ)` has derivative
`(2*x*exp (p*(x:ℂ)^2)*erfc (α*x+γ/x))`. -/
theorem ErrorFunctionIntegrals.hasDerivAt_laplaceAntideriv {p α β γ : ℂ} (hp : p = α^2-β^2)
    (hp0 : p ≠ 0) (hβ : β ≠ 0)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (ErrorFunctionIntegrals.laplaceAntideriv p α β γ)
        (2*x*exp (p*(x:ℂ)^2)*erfc (α*x+γ/x)) x := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have hsq : HasDerivAt (fun x : ℝ => exp (p*(x:ℂ)^2)) (exp (p*(x:ℂ)^2)*(p*(2*x))) x := by
    have h : HasDerivAt (fun w : ℂ => p*w^2) (p*(2*(x:ℂ))) (x:ℂ) := by
      simpa using ((hasDerivAt_pow 2 (x:ℂ)).const_mul p)
    exact h.cexp.comp_ofReal
  have h1 := hasDerivAt_erfc_mul_add_div α γ hx
  have h2 := hasDerivAt_erfc_mul_add_div β γ hx
  have h3 := hasDerivAt_erfc_mul_add_div β (-γ) hx
  have h := (((hsq.const_mul (1/p)).mul h1).sub ((((h2.const_mul
    ((1+α/β)/2*exp (2*β*γ))).add (h3.const_mul ((α/β-1)/2*exp (-2*β*γ)))).const_mul
    (exp (-2*α*γ)/p))))
  convert h using 1
  · funext y; simp only
        [ErrorFunctionIntegrals.laplaceAntideriv, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  · have e1 : exp (-(α*x+γ/x)^2) = exp (-2*α*γ)*exp (-(β^2*x^2+γ^2/x^2))*exp (-(p*(x:ℂ)^2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hp]; field_simp; ring
    have e2 : exp (-(β*x+γ/x)^2) = exp (-(β^2*x^2+γ^2/x^2))*exp (-2*β*γ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e3 : exp (-(β*x+(-γ)/x)^2) = exp (-(β^2*x^2+γ^2/x^2))*exp (2*β*γ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have hA : exp (p*(x:ℂ)^2) * exp (-(p*(x:ℂ)^2)) = 1 := by rw [← Complex.exp_add]; simp
    have hB : exp (2*β*γ) * exp (-2*β*γ) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
    rw [e1, e2, e3]
    generalize exp (-(β^2*x^2+γ^2/x^2)) = Q at *
    generalize exp (p*(x:ℂ)^2) = A at *
    generalize exp (-(p*(x:ℂ)^2)) = A' at *
    generalize exp (2*β*γ) = B at *
    generalize exp (-2*β*γ) = B' at *
    generalize (Real.sqrt π : ℂ) = P at *
    generalize erfc (α*x+γ/x) = F at *
    field_simp
    linear_combination (2*β*cexp (-(2*α*γ))*Q*((x:ℂ)^2*α-γ)/P) * hA -
      (2*β*cexp (-(2*α*γ))*Q*((x:ℂ)^2*α-γ)/P) * hB

/-- The derivative of `G(√t)`. -/
theorem ErrorFunctionIntegrals.hasDerivAt_laplaceAntideriv_sqrt {p α β γ : ℂ} (hp : p = α^2-β^2)
    (hp0 : p ≠ 0) (hβ : β ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => ErrorFunctionIntegrals.laplaceAntideriv p α β γ (Real.sqrt t))
      (exp (p*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t)) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h := (ErrorFunctionIntegrals.hasDerivAt_laplaceAntideriv (γ := γ) hp hp0 hβ hs.ne').scomp t
    (Real.hasDerivAt_sqrt ht.ne')
  have hs' : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : (Real.sqrt t : ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  refine (h.congr_deriv ?_ :)
  rw [hsq, real_smul]; push_cast; field_simp

/-- `erfc (βx + δ/x) → 0` as `x → ∞` when `Re β > 0` and `Re β² > 0`. -/
theorem ErrorFunctionIntegrals.tendsto_erfc_atTop {β : ℂ} (hβ : 0 < β.re)
    (hβ2 : 0 < (β^2).re) (δ : ℂ) :
    Tendsto (fun x : ℝ => erfc (β*x+δ/x)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine tendsto_erfc_zero_of_re ?_ ?_
  · have h1 : Tendsto (fun x : ℝ => δ.re*x⁻¹) atTop (𝓝 0) := by simpa using hinv.const_mul δ.re
    have : Tendsto (fun x : ℝ => β.re*x + δ.re*x⁻¹) atTop atTop :=
      (tendsto_id.const_mul_atTop hβ).atTop_add h1
    refine this.congr' ?_
    filter_upwards with x
    rw [add_re, div_ofReal_re, re_mul_ofReal]; simp [div_eq_mul_inv]
  · have h1 : Tendsto (fun x : ℝ => (δ^2).re*(x⁻¹)^2 + 2*(β*δ).re) atTop (𝓝 (2*(β*δ).re)) := by
      simpa using ((hinv.pow 2).const_mul (δ^2).re).add_const (2*(β*δ).re)
    have : Tendsto (fun x : ℝ => (β^2).re*x^2 + ((δ^2).re*(x⁻¹)^2 + 2*(β*δ).re)) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hβ2).atTop_add h1
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    have : (β*(x:ℂ)+δ/x)^2 = β^2*((x^2:ℝ):ℂ) + 2*(β*δ) + δ^2/((x^2:ℝ):ℂ) := by
      push_cast; field_simp; ring
    rw [this]
    simp only [add_re, div_ofReal_re]
    rw [mul_comm (β^2), re_ofReal_mul]
    simp [div_eq_mul_inv]; ring

/-- **Core of DLMF 7.14.4**: with `p = α² - β²`, the Laplace-type integral
`∫₀^∞ e^{pt} erfc(α√t + γ/√t) dt` equals `e^{-2αγ-2βγ}/(β(α+β))`, given integrability and the
decay of `e^{px²} erfc(αx+γ/x)` at infinity. -/
theorem ErrorFunctionIntegrals.laplace_core {p α β γ : ℂ} (hp : p = α^2-β^2) (hp0 : p ≠ 0)
    (hβ : 0 < β.re)
    (hβ2 : 0 < (β^2).re) (hγ : 0 < γ.re) (hγ2 : 0 < (γ^2).re) (hαβ : α + β ≠ 0)
    (hint : IntegrableOn (fun t : ℝ => exp (p*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t)) (Ioi 0))
    (hlim : Tendsto (fun x : ℝ => exp (p*(x:ℂ)^2)*erfc (α*x+γ/x)) atTop (𝓝 0)) :
    (∫ t in Ioi (0:ℝ), exp (p*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t)) =
      exp (-2*α*γ-2*β*γ)/(β*(α+β)) := by
  have hβ0 : β ≠ 0 := fun h => by simp [h] at hβ
  set L0 : ℂ := -(exp (-2*α*γ)/p*((α/β-1)*exp (-2*β*γ))) with hL0
  -- limit of `G` at `0⁺`
  have hG0 : Tendsto (ErrorFunctionIntegrals.laplaceAntideriv p α β γ) (𝓝[>] 0) (𝓝 L0) := by
    have hx0 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have he : Tendsto (fun x : ℝ => exp (p*(x:ℂ)^2)) (𝓝[>] 0) (𝓝 1) := by
      have := ((hx0.pow 2).const_mul p).cexp
      simpa using this
    have h1 := tendsto_erfc_mul_add_div_nhdsGT α hγ hγ2
    have h2 := tendsto_erfc_mul_add_div_nhdsGT β hγ hγ2
    have h3 : Tendsto (fun x : ℝ => erfc (β*x+(-γ)/x)) (𝓝[>] 0) (𝓝 (2 - 0)) := by
      have := (tendsto_erfc_mul_add_div_nhdsGT (-β) hγ hγ2).const_sub 2
      refine this.congr fun x => ?_
      rw [← erfc_neg]; congr 1; ring
    have := ((he.const_mul (1/p)).mul h1).sub ((((h2.const_mul ((1+α/β)/2*exp (2*β*γ))).add
      (h3.const_mul ((α/β-1)/2*exp (-2*β*γ))))).const_mul (exp (-2*α*γ)/p))
    have hv : L0 = 1/p*1*0 - exp (-2*α*γ)/p*((1+α/β)/2*exp (2*β*γ)*0 +
        (α/β-1)/2*exp (-2*β*γ)*(2-0)) := by rw [hL0]; ring
    rw [hv]
    refine this.congr fun x => ?_
    rw [ErrorFunctionIntegrals.laplaceAntideriv]
  -- limit of `G` at `∞`
  have hGi : Tendsto (ErrorFunctionIntegrals.laplaceAntideriv p α β γ) atTop (𝓝 0) := by
    have h2 := ErrorFunctionIntegrals.tendsto_erfc_atTop hβ hβ2 γ
    have h3 := ErrorFunctionIntegrals.tendsto_erfc_atTop hβ hβ2 (-γ)
    have := (hlim.const_mul (1/p)).sub ((((h2.const_mul ((1+α/β)/2*exp (2*β*γ))).add
      (h3.const_mul ((α/β-1)/2*exp (-2*β*γ))))).const_mul (exp (-2*α*γ)/p))
    simp only [mul_zero, add_zero, sub_zero] at this
    refine this.congr fun x => ?_
    rw [ErrorFunctionIntegrals.laplaceAntideriv]; ring
  set f : ℝ → ℂ := Function.update
      (fun t : ℝ => ErrorFunctionIntegrals.laplaceAntideriv p α β γ (Real.sqrt t)) 0 L0 with hf
  have hsq0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hf0 : f 0 = L0 := by simp [hf]
    rw [hf0]
    refine (hG0.comp hsq0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hf, Function.update_of_ne (ne_of_gt (mem_Ioi.1 ht))]
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt f
      (exp (p*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t)) t := by
    intro t ht
    have ht : (0:ℝ) < t := ht
    refine (ErrorFunctionIntegrals.hasDerivAt_laplaceAntideriv_sqrt hp hp0 hβ0
        ht).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [hf, Function.update_of_ne (ne_of_gt hs)]
  have hfi : Tendsto f atTop (𝓝 0) := by
    refine (hGi.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [hf, Function.update_of_ne (ne_of_gt ht)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hfi]
  have hf0 : f 0 = L0 := by simp [hf]
  rw [hf0, hL0, hp]
  have hp' : α^2-β^2 ≠ 0 := hp ▸ hp0
  have hab : α - β ≠ 0 := fun h => hp' (by linear_combination (α+β)*h)
  rw [show -2*α*γ-2*β*γ = -2*α*γ + (-2*β*γ) by ring, Complex.exp_add]
  field_simp
  ring

/-- If `Re a > 0` and `Re c ≥ 0`, then `ac` is not a negative real number. -/
theorem ErrorFunctionIntegrals.re_mul_nonneg_or {a c : ℂ} (ha : 0 < a.re) (hc : 0 ≤ c.re) :
    0 ≤ (a*c).re ∨ (a*c).im ≠ 0 := by
  by_cases h : (a*c).im = 0
  · left
    simp only [mul_re, mul_im] at h ⊢
    have : (a.re*c.re - a.im*c.im) * a.re = c.re*(a.re^2+a.im^2) := by
      linear_combination (-a.im) * h
    have h2 : 0 ≤ c.re*(a.re^2+a.im^2) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  · exact Or.inr h

/-- `(a t)^{1/2} = a^{1/2} √t` for `Re a > 0`, `t > 0`. -/
theorem ErrorFunctionIntegrals.cpow_half_mul_ofReal {a : ℂ} (ha : 0 < a.re) {t : ℝ} (ht : 0 < t) :
    (a*t)^(1/2 : ℂ) = a^(1/2 : ℂ)*Real.sqrt t := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hr : 0 < (a^(1/2 : ℂ)*(Real.sqrt t:ℂ)).re := by
    rw [re_mul_ofReal]; exact mul_pos (re_cpow_half_pos ha) (Real.sqrt_pos.2 ht)
  have hsq : (a^(1/2 : ℂ)*(Real.sqrt t:ℂ))^2 = a*t := by
    rw [mul_pow, cpow_half_sq ha0]; congr 1; exact_mod_cast Real.sq_sqrt ht.le
  rw [← hsq, sq_cpow_half hr]

/-- `(c/t)^{1/2} = c^{1/2}/√t` for `Re c > 0`, `t > 0`. -/
theorem ErrorFunctionIntegrals.cpow_half_div_ofReal {c : ℂ} (hc : 0 < c.re) {t : ℝ} (ht : 0 < t) :
    (c/t)^(1/2 : ℂ) = c^(1/2 : ℂ)/Real.sqrt t := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hr : 0 < (c^(1/2 : ℂ)/(Real.sqrt t:ℂ)).re := by
    rw [div_ofReal_re]; exact div_pos (re_cpow_half_pos hc) hs
  have hsq : (c^(1/2 : ℂ)/(Real.sqrt t:ℂ))^2 = c/t := by
    rw [div_pow, cpow_half_sq hc0]; congr 1; exact_mod_cast Real.sq_sqrt ht.le
  rw [← hsq, sq_cpow_half hr]

/-- `(ac)^{1/2} = a^{1/2} c^{1/2}` for `Re a > 0`, `Re c > 0`. -/
theorem ErrorFunctionIntegrals.cpow_half_mul {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    (a*c)^(1/2 : ℂ) = a^(1/2 : ℂ)*c^(1/2 : ℂ) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hr : 0 < (a^(1/2 : ℂ)*c^(1/2 : ℂ)).re := by
    refine re_mul_pos_of_re_sq_pos (re_cpow_half_pos ha) ?_ (re_cpow_half_pos hc) ?_
    · rw [cpow_half_sq ha0]; exact ha
    · rw [cpow_half_sq hc0]; exact hc.le
  have hsq : (a^(1/2 : ℂ)*c^(1/2 : ℂ))^2 = a*c := by
    rw [mul_pow, cpow_half_sq ha0, cpow_half_sq hc0]
  rw [← hsq, sq_cpow_half hr]

/-- The sharp bound for the integrand of DLMF 7.14.4: for `Re a > 0`, `Re c > 0`, `t > 0`,
`z = (at)^{1/2} + (c/t)^{1/2}` has `Re z > 0` and `Re z² ≥ Re a · t`. -/
theorem ErrorFunctionIntegrals.re_sq_ge {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    {t : ℝ} (ht : 0 < t) :
    0 < ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ)).re ∧
      a.re*t ≤ (((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))^2).re := by
  have hat : 0 < (a*(t:ℂ)).re := by rw [re_mul_ofReal]; positivity
  have hct : 0 < (c/(t:ℂ)).re := by rw [div_ofReal_re]; positivity
  have hat0 : a*(t:ℂ) ≠ 0 := fun h => by rw [h] at hat; simp at hat
  have hct0 : c/(t:ℂ) ≠ 0 := fun h => by rw [h] at hct; simp at hct
  set u := (a*t)^(1/2 : ℂ)
  set v := (c/t)^(1/2 : ℂ)
  have hu := re_cpow_half_pos hat
  have hv := re_cpow_half_pos hct
  have hu2 : u^2 = a*t := cpow_half_sq hat0
  have hv2 : v^2 = c/t := cpow_half_sq hct0
  have huv : 0 < (u*v).re :=
    re_mul_pos_of_re_sq_pos hu (by rw [hu2]; exact hat) hv (by rw [hv2]; exact hct.le)
  refine ⟨by rw [add_re]; linarith, ?_⟩
  have : (u+v)^2 = u^2 + 2*(u*v) + v^2 := by ring
  rw [this, hu2, hv2]
  simp only [add_re, re_mul_ofReal, div_ofReal_re]
  have : (2*(u*v)).re = 2*(u*v).re := by simp
  rw [this]
  have : 0 < c.re / t := by positivity
  linarith

/-- Bound for the integrand of DLMF 7.14.4: `‖erfc((at)^{1/2} + (c/t)^{1/2})‖ ≤ 1` and
`≤ e^{-Re a t}/√(π Re a t)`. -/
theorem ErrorFunctionIntegrals.norm_erfc_plus_le {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    {t : ℝ} (ht : 0 < t) :
    ‖erfc ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖ ≤ 1 ∧
      ‖erfc ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖ ≤
        Real.exp (-(a.re*t))/Real.sqrt (π*(a.re*t)) := by
  obtain ⟨h1, h2⟩ := ErrorFunctionIntegrals.re_sq_ge ha hc ht
  have hat : 0 < a.re*t := by positivity
  have h2' : 0 < (((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))^2).re := lt_of_lt_of_le hat h2
  refine ⟨norm_erfc_le_one h1 h2', (norm_erfc_le h1 h2').trans ?_⟩
  rw [Complex.norm_exp, neg_re]
  gcongr

/-- A uniform exponential majorant for the integrand of DLMF 7.14.4. -/
theorem ErrorFunctionIntegrals.norm_plus_le {a b c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    {t : ℝ} (ht : 0 < t) :
    ‖exp ((a-b)*t)*erfc ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖ ≤
      (Real.exp (|(a-b).re| + |b.re|) + 1/Real.sqrt (π*a.re)) * Real.exp (-(b.re*t)) := by
  obtain ⟨h1, h2⟩ := ErrorFunctionIntegrals.norm_erfc_plus_le ha hc ht
  have hre : ((a-b)*(t:ℂ)).re = (a.re - b.re)*t := by simp [sub_re]
  rw [norm_mul, Complex.norm_exp, hre]
  have hK : 0 ≤ 1/Real.sqrt (π*a.re) := by positivity
  rcases le_or_gt t 1 with h | h
  · have e1 : Real.exp ((a.re - b.re)*t) ≤ Real.exp (|(a-b).re|) := by
      gcongr
      have : (a-b).re = a.re - b.re := sub_re a b
      rw [← this]
      calc (a-b).re * t ≤ |(a-b).re| * t := by gcongr; exact le_abs_self _
        _ ≤ |(a-b).re| * 1 := by gcongr
        _ = _ := mul_one _
    have e2 : 1 ≤ Real.exp (|b.re|) * Real.exp (-(b.re*t)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : b.re * t ≤ |b.re| := by
        calc b.re * t ≤ |b.re| * t := by gcongr; exact le_abs_self _
          _ ≤ |b.re| * 1 := by gcongr
          _ = _ := mul_one _
      linarith
    calc Real.exp ((a.re - b.re)*t) * ‖erfc ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖
        ≤ Real.exp (|(a-b).re|) * 1 := by gcongr
      _ ≤ Real.exp (|(a-b).re|) * (Real.exp (|b.re|) * Real.exp (-(b.re*t))) := by gcongr
      _ = Real.exp (|(a-b).re| + |b.re|) * Real.exp (-(b.re*t)) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith
  · have hs : Real.sqrt (π*a.re) ≤ Real.sqrt (π*(a.re*t)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ha.le h.le)
        Real.pi_pos.le)
    have hs0 : 0 < Real.sqrt (π*a.re) := Real.sqrt_pos.2 (by positivity)
    calc Real.exp ((a.re - b.re)*t) * ‖erfc ((a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖
        ≤ Real.exp ((a.re - b.re)*t) * (Real.exp (-(a.re*t))/Real.sqrt (π*(a.re*t))) := by
          gcongr
      _ ≤ Real.exp ((a.re - b.re)*t) * (Real.exp (-(a.re*t))/Real.sqrt (π*a.re)) := by gcongr
      _ = 1/Real.sqrt (π*a.re) * Real.exp (-(b.re*t)) := by
          rw [mul_div_assoc', ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          linarith [Real.exp_pos (|(a-b).re| + |b.re|)]

/-- Continuity of the integrand of DLMF 7.14.4 on `(0, ∞)`. -/
theorem ErrorFunctionIntegrals.continuousOn_plus (s : ℂ) {a c : ℂ} (ha : 0 ≤ a.re)
    (hc : 0 ≤ c.re) (σ : ℂ) :
    ContinuousOn (fun t : ℝ => exp (s*t)*erfc (σ*(a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))) (Ioi 0) := by
  intro t ht
  have ht : (0:ℝ) < t := ht
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ContinuousAt.continuousWithinAt ?_
  have hE : Continuous erfc := by
    unfold erfc; have := differentiable_erf_complex.continuous; fun_prop
  have h1 : ContinuousAt (fun t : ℝ => (a*t)^(1/2 : ℂ)) t := by
    refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by norm_num)).comp
      (by fun_prop : Continuous fun t : ℝ => a*(t:ℂ)).continuousAt
    rw [re_mul_ofReal]; positivity
  have h2 : ContinuousAt (fun t : ℝ => (c/t)^(1/2 : ℂ)) t := by
    refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by norm_num)).comp ?_
    · rw [div_ofReal_re]; positivity
    · exact (continuous_const.continuousAt).div (Complex.continuous_ofReal.continuousAt) ht'
  exact ((by fun_prop : Continuous fun t : ℝ => exp (s*t)).continuousAt).mul
    (hE.continuousAt.comp ((continuousAt_const.mul h1).add h2))

/-- **DLMF 7.14.4 for `Re c > 0`, `a ≠ b`.** -/
theorem ErrorFunctionIntegrals.laplace_plus_of_re_pos {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re)
    (hab : a ≠ b) :
    (∫ t : ℝ in Ioi 0, exp ((a-b)*t)*erfc ((a*t)^(1/2 : ℂ)+(c/t)^(1/2 : ℂ))) =
      exp (-2*((a*c)^(1/2 : ℂ)+(b*c)^(1/2 : ℂ)))/(b^(1/2 : ℂ)*(a^(1/2 : ℂ)+b^(1/2 : ℂ))) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  set α := a^(1/2 : ℂ) with hα
  set β := b^(1/2 : ℂ) with hβ
  set γ := c^(1/2 : ℂ) with hγ
  have hαr : 0 < α.re := re_cpow_half_pos ha
  have hβr : 0 < β.re := re_cpow_half_pos hb
  have hγr : 0 < γ.re := re_cpow_half_pos hc
  have hα2 : α^2 = a := cpow_half_sq ha0
  have hβ2 : β^2 = b := cpow_half_sq hb0
  have hγ2 : γ^2 = c := cpow_half_sq hc0
  have hp : a - b = α^2 - β^2 := by rw [hα2, hβ2]
  have hp0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have hαβ : α + β ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  -- the integrand in `√t` form
  have hform : ∀ t : ℝ, 0 < t → exp ((a-b)*t)*erfc ((a*t)^(1/2 : ℂ)+(c/t)^(1/2 : ℂ)) =
      exp ((a-b)*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t) := by
    intro t ht
    rw [ErrorFunctionIntegrals.cpow_half_mul_ofReal ha ht,
        ErrorFunctionIntegrals.cpow_half_div_ofReal hc ht]
  have hint0 : IntegrableOn (fun t : ℝ => exp ((a-b)*t)*erfc ((a*t)^(1/2 : ℂ)+(c/t)^(1/2 : ℂ)))
      (Ioi 0) := by
    have hg : IntegrableOn (fun t : ℝ => (Real.exp (|(a-b).re| + |b.re|) +
        1/Real.sqrt (π*a.re)) * Real.exp (-(b.re*t))) (Ioi 0) := by
      have : IntegrableOn (fun t : ℝ => (Real.exp (|(a-b).re| + |b.re|) +
          1/Real.sqrt (π*a.re)) * Real.exp (-b.re*t)) (Ioi 0) :=
        (exp_neg_integrableOn_Ioi 0 hb).const_mul _
      refine this.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
    refine hg.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t ht => ErrorFunctionIntegrals.norm_plus_le ha hc ht))
    have := ErrorFunctionIntegrals.continuousOn_plus (a-b) ha.le hc.le 1
    simp only [one_mul] at this
    exact this.aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => exp ((a-b)*t)*erfc (α*Real.sqrt t+γ/Real.sqrt t))
      (Ioi 0) := hint0.congr_fun (fun t ht => hform t ht) measurableSet_Ioi
  have hlim : Tendsto (fun x : ℝ => exp ((a-b)*(x:ℂ)^2)*erfc (α*x+γ/x)) atTop (𝓝 0) := by
    have hd : Tendsto (fun x : ℝ => (Real.exp (|(a-b).re| + |b.re|) + 1/Real.sqrt (π*a.re)) *
        Real.exp (-(b.re*x^2))) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => -(b.re*x^2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hb)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul
        (Real.exp (|(a-b).re| + |b.re|) + 1/Real.sqrt (π*a.re))
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx2 : (0:ℝ) < x^2 := by positivity
    have := ErrorFunctionIntegrals.norm_plus_le (b := b) ha hc hx2
    rw [hform _ hx2, Real.sqrt_sq hx.le] at this
    push_cast at this
    exact this
  have hcore := ErrorFunctionIntegrals.laplace_core hp hp0 hβr (by rw [hβ2]; exact hb) hγr
      (by rw [hγ2]; exact hc)
    hαβ hint hlim
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hform t ht), hcore,
    ErrorFunctionIntegrals.cpow_half_mul ha hc, ErrorFunctionIntegrals.cpow_half_mul hb hc]
  simp only [hα, hβ, hγ]
  congr 1
  ring_nf

/-- Continuity of `w ↦ w^{1/2}` at points with `Re w ≥ 0`. -/
theorem ErrorFunctionIntegrals.continuousAt_cpow_half {w : ℂ} (hw : 0 ≤ w.re ∨ w.im ≠ 0) :
    ContinuousAt (fun z : ℂ => z^(1/2 : ℂ)) w :=
  continuousAt_cpow_const_of_re_pos hw (by norm_num)

/-- `ε ↦ (c+ε)/t` and the half power: continuity at `ε = 0` for `Re c ≥ 0`, `t > 0`. -/
theorem ErrorFunctionIntegrals.tendsto_cpow_half_shift {c : ℂ} (hc : 0 ≤ c.re)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => ((c+ε)/t)^(1/2 : ℂ)) (𝓝[>] 0) (𝓝 ((c/t)^(1/2 : ℂ))) := by
  have hg : ContinuousAt (fun z : ℂ => z^(1/2:ℂ)) ((c + ((0:ℝ):ℂ))/(t:ℂ)) :=
    ErrorFunctionIntegrals.continuousAt_cpow_half (Or.inl (by
      simp only [ofReal_zero, add_zero, div_ofReal_re]; positivity))
  have hf : ContinuousAt (fun ε : ℝ => (c+(ε:ℂ))/(t:ℂ)) 0 := by fun_prop
  have h : ContinuousAt (fun ε : ℝ => ((c+ε)/t)^(1/2 : ℂ)) 0 :=
    ContinuousAt.comp (g := fun z : ℂ => z^(1/2:ℂ)) hg hf
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- **DLMF 7.14.4** in full: `Re a > 0`, `Re b > 0`, `Re c ≥ 0`. From
`ErrorFunctionIntegrals.laplace_plus_of_re_pos` by continuity in `(b, c) ↦ (b+ε, c+ε)`, `ε → 0⁺`. -/
theorem ErrorFunctionIntegrals.laplace_plus {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 ≤ c.re) :
    (∫ t : ℝ in Ioi 0, exp ((a-b)*t)*erfc ((a*t)^(1/2 : ℂ)+(c/t)^(1/2 : ℂ))) =
      exp (-2*((a*c)^(1/2 : ℂ)+(b*c)^(1/2 : ℂ)))/(b^(1/2 : ℂ)*(a^(1/2 : ℂ)+b^(1/2 : ℂ))) := by
  set F : ℝ → ℝ → ℂ := fun ε t => exp ((a-(b+ε))*t)*erfc ((a*t)^(1/2 : ℂ)+((c+ε)/t)^(1/2 : ℂ))
    with hF
  set R : ℝ → ℂ := fun ε => exp (-2*((a*(c+ε))^(1/2 : ℂ)+((b+ε)*(c+ε))^(1/2 : ℂ)))/
    ((b+ε)^(1/2 : ℂ)*(a^(1/2 : ℂ)+(b+ε)^(1/2 : ℂ))) with hR
  have hre1 : ∀ ε : ℝ, 0 < ε → 0 < (b+ε).re ∧ 0 < (c+ε).re := fun ε hε => by
    simp only [add_re, ofReal_re]; constructor <;> linarith
  -- the integrals converge
  set K : ℝ := Real.exp (|(a-b).re| + 1 + (|b.re| + 1)) + 1/Real.sqrt (π*a.re) with hK
  have hI : Tendsto (fun ε => ∫ t in Ioi (0:ℝ), F ε t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), F 0 t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => K * Real.exp (-b.re*t))
      ?_ ?_ ((exp_neg_integrableOn_Ioi 0 hb).const_mul K) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have := ErrorFunctionIntegrals.continuousOn_plus (a-(b+ε)) (a := a) (c := c+ε) ha.le
          (hre1 ε hε).2.le 1
      simp only [one_mul] at this
      exact this.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : (0:ℝ) < t := ht
      have h := ErrorFunctionIntegrals.norm_plus_le (b := b+ε) ha (hre1 ε hε.1).2 ht
      refine h.trans ?_
      have e1 : |(a-(b+ε)).re| ≤ |(a-b).re| + 1 := by
        have : (a-(b+ε)).re = (a-b).re - ε := by simp [sub_re]; ring
        rw [this]
        calc |(a-b).re - ε| ≤ |(a-b).re| + |ε| := abs_sub _ _
          _ ≤ _ := by rw [abs_of_pos hε.1]; linarith [hε.2]
      have e2 : |(b+ε).re| ≤ |b.re| + 1 := by
        simp only [add_re, ofReal_re]
        calc |b.re + ε| ≤ |b.re| + |ε| := abs_add_le _ _
          _ ≤ _ := by rw [abs_of_pos hε.1]; linarith [hε.2]
      have e3 : Real.exp (-((b+ε).re*t)) ≤ Real.exp (-b.re*t) := by
        gcongr; simp only [add_re, ofReal_re]; nlinarith [hε.1]
      have hK' : Real.exp (|(a-(b+ε)).re| + |(b+ε).re|) + 1/Real.sqrt (π*a.re) ≤ K := by
        simp only [hK]; gcongr
      exact mul_le_mul hK' e3 (by positivity) (by simp only [hK]; positivity)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : (0:ℝ) < t := ht
      have hE : Continuous erfc := by
        unfold erfc; have := differentiable_erf_complex.continuous; fun_prop
      have h1 : Tendsto (fun ε : ℝ => exp ((a-(b+ε))*t)) (𝓝[>] 0) (𝓝 (exp ((a-(b+((0:ℝ):ℂ)))*t))) :=
        ((by fun_prop : Continuous fun ε : ℝ => exp ((a-(b+ε))*t)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 := ((hE.tendsto _).comp
          ((ErrorFunctionIntegrals.tendsto_cpow_half_shift hc ht).const_add
        ((a*t)^(1/2 : ℂ))))
      have := h1.mul h2
      simp only [ofReal_zero, add_zero] at this
      simpa [hF] using this
  -- the right-hand sides converge
  have hRc : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
    have hbc : ContinuousAt (fun ε : ℝ => (b+ε)^(1/2 : ℂ)) 0 :=
      ContinuousAt.comp (g := fun z : ℂ => z^(1/2:ℂ)) (f := fun ε : ℝ => b+(ε:ℂ))
        (ErrorFunctionIntegrals.continuousAt_cpow_half
            (Or.inl (by simp; exact hb.le))) (by fun_prop)
    have hac : ContinuousAt (fun ε : ℝ => (a*(c+ε))^(1/2 : ℂ)) 0 :=
      ContinuousAt.comp (g := fun z : ℂ => z^(1/2:ℂ)) (f := fun ε : ℝ => a*(c+(ε:ℂ)))
        (ErrorFunctionIntegrals.continuousAt_cpow_half
            (by simpa using ErrorFunctionIntegrals.re_mul_nonneg_or ha hc))
        (by fun_prop)
    have hbc' : ContinuousAt (fun ε : ℝ => ((b+ε)*(c+ε))^(1/2 : ℂ)) 0 :=
      ContinuousAt.comp (g := fun z : ℂ => z^(1/2:ℂ)) (f := fun ε : ℝ => (b+(ε:ℂ))*(c+(ε:ℂ)))
        (ErrorFunctionIntegrals.continuousAt_cpow_half
            (by simpa using ErrorFunctionIntegrals.re_mul_nonneg_or hb hc))
        (by fun_prop)
    have hden : ((b+((0:ℝ):ℂ))^(1/2 : ℂ)*(a^(1/2 : ℂ)+(b+((0:ℝ):ℂ))^(1/2 : ℂ))) ≠ 0 := by
      simp only [ofReal_zero, add_zero]
      have h1 := re_cpow_half_pos hb
      have h2 := re_cpow_half_pos ha
      refine mul_ne_zero (fun h => by rw [h] at h1; simp at h1) (fun h => ?_)
      have := congrArg re h; simp at this; linarith
    have hcont : ContinuousAt R 0 := by
      simp only [hR]
      refine ContinuousAt.div ?_ (hbc.mul (continuousAt_const.add hbc)) hden
      exact ((continuousAt_const.mul (hac.add hbc')).cexp)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- they agree for small `ε > 0`
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, a ≠ b + ε := by
    by_cases hab : a = b
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro h
      have : ((ε:ℝ):ℂ) = 0 := by linear_combination hab - h
      have : ε = 0 := by exact_mod_cast this
      exact (ne_of_gt (mem_Ioi.1 hε)) this
    · have hc' : Tendsto (fun ε : ℝ => b + (ε:ℂ)) (𝓝[>] 0) (𝓝 b) := by
        have := ((by fun_prop : Continuous fun ε : ℝ => b+(ε:ℂ)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      filter_upwards [hc'.eventually_ne (Ne.symm hab)] with ε hε using Ne.symm hε
  have heq : (fun ε => ∫ t in Ioi (0:ℝ), F ε t) =ᶠ[𝓝[>] 0] R := by
    filter_upwards [self_mem_nhdsWithin, hne] with ε hε hab
    obtain ⟨h1, h2⟩ := hre1 ε hε
    exact ErrorFunctionIntegrals.laplace_plus_of_re_pos ha h1 h2 hab
  have := tendsto_nhds_unique (hI.congr' heq) hRc
  simpa [hF, hR] using this

/-- A crude global bound: `‖erf w‖ ≤ (2/√π) ‖w‖ e^{max(0, -Re w²)}`. -/
theorem ErrorFunctionIntegrals.norm_erf_le_exp_mul_norm (w : ℂ) :
    ‖erf w‖ ≤ 2/Real.sqrt π * Real.exp (max 0 (-(w^2).re)) * ‖w‖ := by
  have hs : Convex ℝ (segment ℝ (0:ℂ) w) := convex_segment _ _
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := erf)
    (f' := fun z => 2/Real.sqrt π*exp (-z^2))
    (C := 2/Real.sqrt π * Real.exp (max 0 (-(w^2).re)))
    (fun z _ => (hasDerivAt_erf_complex z).hasDerivWithinAt) (fun z hz => ?_)
    (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
  · have he : erf 0 = 0 := by simp [erf]
    simpa [he] using h
  · rw [segment_eq_image'] at hz
    obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := hz
    simp only [zero_add, sub_zero]
    have hπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    rw [norm_mul, Complex.norm_exp, norm_div, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    simp only [Complex.norm_ofNat]
    gcongr
    have : (-(τ • w)^2).re = -(τ^2 * (w^2).re) := by
      rw [real_smul, mul_pow, ← ofReal_pow, neg_re, re_ofReal_mul]
    rw [this]
    have h1 : τ^2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ τ^2 := sq_nonneg τ
    rcases le_total 0 (w^2).re with h | h
    · have : 0 ≤ τ^2 * (w^2).re := mul_nonneg h2 h
      linarith [le_max_left 0 (-(w^2).re)]
    · have : (w^2).re ≤ τ^2 * (w^2).re := by nlinarith
      linarith [le_max_right 0 (-(w^2).re)]

/-- Bound for the integrand of the companion of DLMF 7.14.4: for `Re a > 0`, `Re c > 0`,
`‖c‖ ≤ M`, `t > 0`. -/
theorem ErrorFunctionIntegrals.norm_erfc_minus_le {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) {M : ℝ}
    (hM : ‖c‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖erfc (-(a*t)^(1/2 : ℂ) + (c/t)^(1/2 : ℂ))‖ ≤ 1 + 2/Real.sqrt π *
      Real.exp (2*Real.sqrt (‖a‖*M)) *
          (Real.sqrt ‖a‖ * Real.sqrt t + Real.sqrt M / Real.sqrt t) := by
  have hat : 0 < (a*(t:ℂ)).re := by rw [re_mul_ofReal]; positivity
  have hct : 0 < (c/(t:ℂ)).re := by rw [div_ofReal_re]; positivity
  have hat0 : a*(t:ℂ) ≠ 0 := fun h => by rw [h] at hat; simp at hat
  have hct0 : c/(t:ℂ) ≠ 0 := fun h => by rw [h] at hct; simp at hct
  set u := (a*t)^(1/2 : ℂ)
  set v := (c/t)^(1/2 : ℂ)
  have hu2 : u^2 = a*t := cpow_half_sq hat0
  have hv2 : v^2 = c/t := cpow_half_sq hct0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hnu : ‖u‖ = Real.sqrt ‖a‖ * Real.sqrt t := by
    have : ‖u‖^2 = ‖a‖ * t := by
      rw [← norm_pow, hu2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [← Real.sqrt_mul (norm_nonneg _), ← this, Real.sqrt_sq (norm_nonneg _)]
  have hnv : ‖v‖ ≤ Real.sqrt M / Real.sqrt t := by
    have : ‖v‖^2 = ‖c‖ / t := by
      rw [← norm_pow, hv2, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [← Real.sqrt_div' _ ht.le, ← Real.sqrt_sq (norm_nonneg v), this]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM ht.le)
  have hw : ‖-u + v‖ ≤ Real.sqrt ‖a‖ * Real.sqrt t + Real.sqrt M / Real.sqrt t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, hnu]; linarith
  have hre : max 0 (-((-u+v)^2).re) ≤ 2*Real.sqrt (‖a‖*M) := by
    have hsq : (-u+v)^2 = u^2 - 2*(u*v) + v^2 := by ring
    have h1 : -((-u+v)^2).re ≤ 2*‖u*v‖ := by
      rw [hsq, hu2, hv2]
      simp only [sub_re, add_re, re_mul_ofReal, div_ofReal_re]
      have : (2*(u*v)).re = 2*(u*v).re := by simp
      rw [this]
      have : 0 < a.re * t := by positivity
      have : 0 < c.re / t := by positivity
      have := re_le_norm (u*v)
      linarith
    have h2 : ‖u*v‖ ≤ Real.sqrt (‖a‖*M) := by
      rw [norm_mul, hnu]
      calc Real.sqrt ‖a‖ * Real.sqrt t * ‖v‖ ≤ Real.sqrt ‖a‖ * Real.sqrt t *
            (Real.sqrt M / Real.sqrt t) := by gcongr
        _ = Real.sqrt (‖a‖*M) := by
            rw [Real.sqrt_mul (norm_nonneg _)]; field_simp
    refine max_le (by positivity) (by linarith)
  have herf := ErrorFunctionIntegrals.norm_erf_le_exp_mul_norm (-u+v)
  have : erfc (-u+v) = 1 - erf (-u+v) := rfl
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  gcongr
  calc ‖erf (-u+v)‖ ≤ 2/Real.sqrt π * Real.exp (max 0 (-((-u+v)^2).re)) * ‖-u+v‖ := herf
    _ ≤ 2/Real.sqrt π * Real.exp (2*Real.sqrt (‖a‖*M)) *
        (Real.sqrt ‖a‖ * Real.sqrt t + Real.sqrt M / Real.sqrt t) := by gcongr

end DLMF.Confluent

end
