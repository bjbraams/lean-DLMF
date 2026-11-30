/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Hyperbolic.IdentitiesAndSeries
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import DLMF.Core.Basic
import DLMF.Elementary.ArcsineContinuedFraction
import DLMF.Elementary.LogarithmContinuedFraction
import DLMF.Elementary.Hyperbolic.InverseIdentities
import DLMF.Elementary.OddContinuedFraction
import DLMF.Gamma.BetaFunction.Cosine
import DLMF.Gamma.SeriesExpansions
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import TauCeti.Analysis.Complex.Sqrt
import DLMF.Elementary.Hyperbolic.InverseBranches.InverseFamiliesAndSeries
import TauCeti.Analysis.SpecialFunctions.Artanh
import DLMF.Gamma.SpecialValues
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Elementary.Basic.InverseHyperbolic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Continued fractions and antiderivatives of hyperbolic functions

Continued fractions of `tanh`, `arcsinh`, `arctanh` (DLMF §4.39), and real antiderivatives and
definite integrals of hyperbolic and inverse hyperbolic functions (DLMF §4.40).

## Main results

* `tanh_continued_fraction`, `arcsinh_continued_fraction`, `arctanh_continued_fraction`:
  DLMF 4.39.1–4.39.3.
* `antiderivative_tanh`, `antiderivative_csch`, `antiderivative_sech`, `antiderivative_coth`:
  real antiderivatives (DLMF 4.40.3–4.40.6).
* `integral_exp_sin_div_sinh`, `integral_sinh_div_sinh`, `integral_exp_div_cosh_sq`,
  `integral_tanh_difference`: definite integrals (DLMF 4.40.7–4.40.10).
* `antiderivative_arcsinh`, `antiderivative_arccosh`, `antiderivative_arctanh`,
  `antiderivative_arccsch`, `antiderivative_arcsech`, `antiderivative_arccoth`: real
  antiderivatives of the inverse functions (DLMF 4.40.11–4.40.16).

## Implementation notes

The real inverse functions `Real.arsinh`, `Real.arcosh`, `Real.artanh` of Mathlib are used for
real antiderivatives. The tangent difference integral applies Mathlib's Frullani theorem after an
exponential mean-value bound; continuity uses TauCeti's `Real.continuous_tanh`. The exponential
over squared-cosh integral specializes the cosh-power Beta integral in
`DLMF.Gamma.BetaFunction.Cosine` and Mathlib's Gamma reflection formula. The sine and
hyperbolic-sine kernels use the digamma series, special values and real digamma integral of the
Gamma area; the Laplace sine integral is the imaginary part of Mathlib's complex exponential
integral.

## Upstream results

The proof of `integral_tanh_difference` uses `Real.tendsto_tanh_atTop` from
`TauCeti.Analysis.SpecialFunctions.Hyperbolic`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory

open scoped Real Topology

namespace DLMF.Elementary

/-- DLMF 4.39.1: `tanh z = z/(1 + z²/(3 + z²/(5 + ⋯)))` wherever `cosh z ≠ 0`. -/
@[dlmf 4.39.E1]
theorem tanh_continued_fraction {z : ℂ} (hz : Complex.cosh z≠0) :
    DLMF.Core.HasContinuedFraction (fun n => if n=0 then z else z^2) (fun n => (2*n+1:ℂ))
        (Complex.tanh z) :=
  hasContinuedFraction_tanh hz

/-- DLMF 4.39.2: the continued fraction `z/(1 + 1·2z²/(3 + 1·2z²/(5 + 3·4z²/(7 + ⋯))))` for
`arcsinh z / √(1 + z²)`, on the domain `arcsinhDomain`. -/
@[dlmf 4.39.E2]
theorem arcsinh_continued_fraction {z : ℂ} (hz : z∈arcsinhDomain) :
    DLMF.Core.HasContinuedFraction
      (fun n => if n=0 then z else ((2*((n+1)/2)-1:ℕ):ℂ)*((2*((n+1)/2):ℕ):ℂ)*z^2)
      (fun n => (2*n+1:ℂ)) (arcsinh z/Complex.sqrt (1+z^2)) := by
  exact ArcsineContinuedFraction.hasContinuedFraction_arcsinh hz

/-- DLMF 4.39.3: `arctanh z = z/(1 - z²/(3 - 4z²/(5 - 9z²/(7 - ⋯))))` on the domain `arctanhDomain`.
-/
@[dlmf 4.39.E3]
theorem arctanh_continued_fraction {z : ℂ} (hz : z∈arctanhDomain) :
    DLMF.Core.HasContinuedFraction (fun n => if n=0 then z else -(n:ℂ)^2*z^2)
      (fun n => (2*n+1:ℂ)) (arctanh z) := by
  exact LogarithmContinuedFraction.hasContinuedFraction_arctanh hz

/-- At `x`, the function `(fun t : ℝ => Real.log (Real.cosh t))` has derivative `(Real.tanh x)`. -/
@[dlmf 4.40.E3]
theorem antiderivative_tanh (x : ℝ) : HasDerivAt (fun t : ℝ => Real.log (Real.cosh t))
    (Real.tanh x) x := by
  simpa only [Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

/-- At `x`, the function `(fun t : ℝ => Real.log (Real.tanh (t/2)))` has derivative `(Real.sinh
x)⁻¹`. -/
@[dlmf 4.40.E4]
theorem antiderivative_csch {x : ℝ} (hx : 0<x) : HasDerivAt
    (fun t : ℝ => Real.log (Real.tanh (t/2))) (Real.sinh x)⁻¹ x := by
  have hs : 0 < Real.sinh (x/2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < Real.cosh (x/2) := Real.cosh_pos _
  have hf : (fun t : ℝ => Real.log (Real.tanh (t/2))) =
      fun t => Real.log (Real.sinh (t/2)/Real.cosh (t/2)) := by
    funext t; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  have h1 := ((hasDerivAt_id x).div_const 2).sinh
  have h2 := ((hasDerivAt_id x).div_const 2).cosh
  have hd := (h1.div h2 hc.ne').log (div_pos hs hc).ne'
  convert hd using 1
  · rfl
  · dsimp only [id, Pi.div_apply]
    have h2x : Real.sinh x = 2*Real.sinh (x/2)*Real.cosh (x/2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    rw [h2x]
    field_simp
    nlinarith [Real.cosh_sq (x/2)]

/-- At `x`, the function `(fun t : ℝ => 2*Real.arctan (Real.exp t)-π/2)` has derivative
`(Real.cosh x)⁻¹`. -/
@[dlmf 4.40.E5]
theorem antiderivative_sech (x : ℝ) : HasDerivAt (fun t : ℝ => 2*Real.arctan (Real.exp t)-π/2)
    (Real.cosh x)⁻¹ x := by
  have hd:=((Real.hasDerivAt_exp x).arctan.const_mul 2).sub_const (π/2)
  convert hd using 1
  rw [Real.cosh_eq,Real.exp_neg]
  field_simp; ring

/-- At `x`, the function `(fun t : ℝ => Real.log (Real.sinh t))` has derivative `(Real.cosh
x/Real.sinh x)`. -/
@[dlmf 4.40.E6]
theorem antiderivative_coth {x : ℝ} (hx : 0<x) : HasDerivAt (fun t : ℝ => Real.log (Real.sinh t))
    (Real.cosh x/Real.sinh x) x := by
  exact (Real.hasDerivAt_sinh x).log (Real.sinh_pos_iff.mpr hx).ne'

/-- The imaginary part of the complex exponential Laplace integral evaluates a damped sine. -/
private lemma laplace_sin {a b : ℝ} (hb : 0<b) :
    IntegrableOn (fun x : ℝ => Real.exp (-b*x)*Real.sin (a*x)) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, Real.exp (-b*x)*Real.sin (a*x)) = a/(b^2+a^2) := by
  let c : ℂ := -b+I*a
  have hc : c.re<0 := by dsimp [c]; simpa using neg_neg_of_pos hb
  have hi := integrableOn_exp_mul_complex_Ioi hc 0
  have he : (fun x : ℝ => (Complex.exp (c*x)).im) =
      fun x => Real.exp (-b*x)*Real.sin (a*x) := by
    ext x
    simp [c, Complex.exp_im]
  have him : IntegrableOn (fun x : ℝ => (Complex.exp (c*x)).im) (Ioi 0) := hi.im
  rw [he] at him
  refine ⟨him, ?_⟩
  rw [← he]
  simp only [← RCLike.im_to_complex]
  rw [integral_im hi, integral_exp_mul_complex_Ioi hc]
  simp [c, Complex.div_im, Complex.normSq_apply]
  ring
/-- Integral norms of the exponential-sine terms are bounded by a summable quadratic tail. -/
private lemma exp_sin_term_integral_norm_bound (a : ℝ) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), ‖2*Real.exp (-(2*(n+1:ℝ))*x)*Real.sin (a*x)‖) ≤
      |a| /(2*(n+1:ℝ)^2) := by
  have hb : 0<2*(n+1:ℝ) := by positivity
  have hFn : IntegrableOn (fun x : ℝ => 2*Real.exp (-(2*(n+1:ℝ))*x)*Real.sin (a*x))
      (Ioi 0) := by
    simpa [IntegrableOn, mul_assoc] using (laplace_sin (a:=a) hb).1.const_mul 2
  have hI := (DLMF.Gamma.integrableOn_exp_mul_pow hb 1).const_mul (2 * |a| )
  have hlt : ∀ x ∈ Ioi (0:ℝ), ‖2*Real.exp (-(2*(n+1:ℝ))*x)*Real.sin (a*x)‖ ≤ 2 * |a|  *
      (Real.exp (-(2*(n+1:ℝ))*x)*x^1) := by
    intro x hx
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by norm_num : (0:ℝ)≤2), pow_one]
    have hs := Real.abs_sin_le_abs (x := a*x)
    rw [abs_mul, abs_of_pos (show 0<x from hx)] at hs
    nlinarith [Real.exp_pos (-(2*(n+1:ℝ))*x)]
  have h := integral_mono_ae hFn.norm hI
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (hlt)))
  apply h.trans_eq
  rw [integral_const_mul, DLMF.Gamma.integral_exp_mul_pow hb 1]
  norm_num
  field_simp

/-- A bounded sine and `x ≤ sinh x` control the removable quotient by `|a| exp (-x)`. -/
private lemma integrable_exp_sin_div_sinh (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)*Real.sin (a*x)/Real.sinh x) (Ioi 0) := by
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul |a|)
  · have hc : ContinuousOn (fun x : ℝ => Real.exp (-x)*Real.sin (a*x)/Real.sinh x) (Ioi 0) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact (Real.sinh_pos_iff.mpr hx).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hs := Real.abs_sin_le_abs (x := a*x)
    rw [abs_mul, abs_of_pos (show 0<x from hx)] at hs
    rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr hx)]
    apply (div_le_iff₀ (Real.sinh_pos_iff.mpr hx)).mpr
    have hxsh := Real.self_le_sinh_iff.mpr hx.le
    have he := Real.exp_pos (-x)
    simp only [neg_one_mul]
    calc Real.exp (-x)*|Real.sin (a*x)| ≤ Real.exp (-x)*(|a| *x) :=
          mul_le_mul_of_nonneg_left hs he.le
      _ = (|a| *Real.exp (-x))*x := by ring
      _ ≤ (|a| *Real.exp (-x))*Real.sinh x :=
          mul_le_mul_of_nonneg_left hxsh (mul_nonneg (abs_nonneg a) he.le)

/-- DLMF 4.40.7: for real `a ≠ 0`, `e^{-x} sin (ax) / sinh x` is integrable on `(0, ∞)` and
`∫₀^∞ e^{-x} sin (ax) / sinh x dx = (π/2) coth (πa/2) - 1/a`. -/
@[dlmf 4.40.E7]
theorem integral_exp_sin_div_sinh {a : ℝ} (ha : a≠0) : IntegrableOn
    (fun x : ℝ => Real.exp (-x)*Real.sin (a*x)/Real.sinh x) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.exp (-x)*Real.sin (a*x)/Real.sinh x)=π/2*(Real.cosh (π*a/2)/Real.sinh
    (π*a/2))-1/a := by
  let F : ℕ → ℝ → ℝ := fun n x => 2*Real.exp (-(2*(n+1:ℝ))*x)*Real.sin (a*x)
  have hb (n : ℕ) : 0<2*(n+1:ℝ) := by positivity
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    simpa [IntegrableOn, F, mul_assoc] using (laplace_sin (a:=a) (hb n)).1.const_mul 2
  have hbound (n : ℕ) : (∫ x in Ioi (0:ℝ), ‖F n x‖) ≤
      |a| /(2*(n+1:ℝ)^2) := exp_sin_term_integral_norm_bound a n
  have hsum : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖F n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hbound
    have hp : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)
    have h := ((summable_nat_add_iff 1).mpr hp).mul_left (|a| /2)
    convert h using 1
    ext n
    push_cast
    field_simp
  have he : EqOn (fun x : ℝ => ∑' n, F n x)
      (fun x => Real.exp (-x)*Real.sin (a*x)/Real.sinh x) (Ioi 0) := by
    intro x hx
    have hx0 : 0<x := hx
    have hxexp : Real.exp (-2*x)<1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hf (n : ℕ) : F n x = (2*Real.exp (-2*x)*Real.sin (a*x))*Real.exp (-2*x)^n := by
      dsimp only [F]
      rw [show -(2*(n+1:ℝ))*x = -2*x+(n:ℝ)*(-2*x) by ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    simp_rw [hf]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hxexp]
    rw [Real.sinh_eq, show -2*x=-(x+x) by ring, Real.exp_neg, Real.exp_add, Real.exp_neg]
    field_simp
  have htsum := integral_tsum_of_summable_integral_norm hi hsum
  refine ⟨integrable_exp_sin_div_sinh a, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, ← htsum]
  have hv (n : ℕ) : (∫ x in Ioi (0:ℝ), F n x) = (a/2)/((n+1:ℝ)^2+(a/2)^2) := by
    have h := (laplace_sin (a:=a) (hb n)).2
    have hf : F n = fun x => 2 * (Real.exp (-(2*(n+1:ℝ))*x)*Real.sin (a*x)) := by
      ext x; dsimp only [F]; ring
    rw [hf, integral_const_mul, h]
    field_simp
  simp_rw [hv]
  rw [← DLMF.Gamma.digamma_one_add_mul_I_im_series (a/2),
    DLMF.Gamma.digamma_one_add_mul_I_im (a/2) (div_ne_zero ha (by norm_num))]
  rw [show 2*(a/2)=a by ring, show π*(a/2)=π*a/2 by ring]
  ring

/-- DLMF 4.40.8: for `-π < a < π`, `sinh (ax) / sinh (πx)` is integrable on `(0, ∞)` and its
integral is `tan (a/2) / 2`. -/
@[dlmf 4.40.E8]
theorem integral_sinh_div_sinh {a : ℝ} (ha : -π<a ∧ a<π) : IntegrableOn
    (fun x : ℝ => Real.sinh (a*x)/Real.sinh (π*x)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, Real.sinh (a*x)/Real.sinh (π*x))=Real.tan (a/2)/2 := by
  let p := (π-a)/(2*π)
  have hp : 0<p := div_pos (by linarith) (by positivity)
  have hp1 : p<1 := (div_lt_one (by positivity : 0<2*π)).mpr (by linarith)
  let F := fun (s t : ℝ) => (Real.exp (-t)-Real.exp (-s*t))/(1-Real.exp (-t))
  let H := fun t : ℝ => F (1-p) t-F p t
  have hi : IntegrableOn H (Ioi 0) :=
    (DLMF.Gamma.integrableOn_digamma_add_euler (by linarith : 0<1-p)).sub
      (DLMF.Gamma.integrableOn_digamma_add_euler hp)
  have hv : (∫ t in Ioi (0:ℝ), H t) = π * Real.cot (π*p) := by
    rw [integral_sub (DLMF.Gamma.integrableOn_digamma_add_euler (by linarith : 0<1-p))
      (DLMF.Gamma.integrableOn_digamma_add_euler hp),
      ← DLMF.Gamma.digamma_add_euler_Ioi (by linarith : 0<1-p),
      ← DLMF.Gamma.digamma_add_euler_Ioi hp]
    have h := Gamma.Real.digamma_one_sub hp hp1
    dsimp only [H, F] at *
    linarith
  have he : EqOn (fun x : ℝ => H ((2*π)*x))
      (fun x : ℝ => Real.sinh (a*x)/Real.sinh (π*x)) (Ioi 0) := by
    intro x hx
    have hx0 : 0<x := hx
    have hex : Real.exp (-(2*π*x)) ≠ 1 :=
        ne_of_lt (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
    have hs : Real.sinh (π*x) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
    dsimp only [H, F, p]
    rw [show -(1-(π-a)/(2*π))*((2*π)*x) = -π*x-a*x by field_simp; ring,
      show -((π-a)/(2*π))*((2*π)*x) = -π*x+a*x by field_simp; ring]
    rw [Real.sinh_eq, Real.sinh_eq]
    rw [Real.exp_sub, Real.exp_add, show -(2*π*x)=-(π*x+π*x) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_neg, Real.exp_neg]
    simp only [neg_mul, Real.exp_neg]
    field_simp
    ring
  have hi' : IntegrableOn (fun x : ℝ => H ((2*π)*x)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff H 0 (by positivity : 0<2*π)).mpr
      (by simpa using hi)
  refine ⟨hi'.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_comp_mul_left_Ioi H 0 (by positivity : 0<2*π)]
  simp only [mul_zero, smul_eq_mul]
  rw [hv, Real.cot_eq_cos_div_sin, show π*p=π/2-a/2 by dsimp only [p]; field_simp,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos]
  field_simp

/-- DLMF 4.40.9: for `-1 < a < 1`, `e^{ax} / cosh² (x/2)` is integrable on `ℝ` and its integral is
`4πa / sin (πa)`, with the value `4` at `a = 0`. -/
@[dlmf 4.40.E9]
theorem integral_exp_div_cosh_sq {a : ℝ} (ha : -1<a ∧ a<1) : Integrable
    (fun x : ℝ => Real.exp (a*x)/(Real.cosh (x/2))^2) ∧
    (∫ x : ℝ, Real.exp (a*x)/(Real.cosh (x/2))^2)=(if a=0 then 4 else 4*π*a/Real.sin (π*a)) := by
  have habs : |a| < 1 := abs_lt.mpr ha
  obtain ⟨hi,hv⟩ := DLMF.Gamma.integral_exp_div_cosh_rpow (a := 1) habs
  have he : (fun t : ℝ => Real.exp (2*a*t)/Real.cosh t^(2*(1:ℝ))) =
      fun t => Real.exp (2*a*t)/Real.cosh t^2 := by
    funext t
    norm_num
  rw [he] at hi hv
  have hcomp := (integrable_comp_mul_left_iff (g := fun t : ℝ => Real.exp (2*a*t)/Real.cosh t^2)
    (by norm_num : (1/2:ℝ) ≠ 0)).mpr hi
  have hform : (fun x : ℝ => Real.exp (a*x)/Real.cosh (x/2)^2) =
      fun x => Real.exp (2*a*((1/2)*x))/Real.cosh ((1/2)*x)^2 := by
    funext x
    rw [show 2*a*((1/2)*x) = a*x by ring, show (1/2:ℝ)*x = x/2 by ring]
  rw [hform]
  refine ⟨hcomp, ?_⟩
  rw [Measure.integral_comp_mul_left (fun t : ℝ => Real.exp (2*a*t)/Real.cosh t^2) (1/2), hv]
  norm_num
  by_cases ha0 : a=0
  · subst a
    norm_num [Real.Gamma_one]
  · rw [ite_eq_right ha0, show 1+a=a+1 by ring, Real.Gamma_add_one ha0,
      mul_assoc, Real.Gamma_mul_Gamma_one_sub a]
    ring

/-- The real derivative of hyperbolic tangent is the real restriction of its complex derivative. -/
private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hc : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos x).ne'
  simpa only [sech, ← Complex.ofReal_cosh, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_tanh, Complex.ofReal_re] using
    (hasDerivAt_tanh hc).real_of_complex
/-- The derivative of hyperbolic tangent has an exponential upper bound on the real line. -/
private lemma norm_real_tanh_deriv_le (x : ℝ) :
    ‖(Real.cosh x)⁻¹ ^ 2‖ ≤ 4 * Real.exp (-2 * x) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have he : 0 < Real.exp x := Real.exp_pos x
  have hl : Real.exp x ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hi : (Real.cosh x)⁻¹ ≤ 2 * (Real.exp x)⁻¹ := by
    apply (inv_le_iff_one_le_mul₀ hc).mpr
    have hh : 1 ≤ (2 * Real.cosh x) / Real.exp x :=
      (le_div_iff₀ he).mpr (by simpa using hl)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have hx : Real.exp (-2 * x) = ((Real.exp x)⁻¹)^2 := by
    rw [show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add, mul_inv, pow_two]
  rw [hx]
  nlinarith [inv_pos.mpr hc, inv_pos.mpr he]
/-- A mean-value bound for two scaled hyperbolic tangents cancels the Frullani kernel’s apparent
singularity. -/
private lemma norm_real_tanh_sub_le {a b t : ℝ} (ht : 0 ≤ t) :
    ‖Real.tanh (a*t) - Real.tanh (b*t)‖ ≤
      4 * Real.exp (-2 * min a b * t) * (|a-b| * t) := by
  have hd (x : ℝ) (_hx : x ∈ uIcc (b*t) (a*t)) :=
    (hasDerivAt_real_tanh x).hasDerivWithinAt (s := uIcc (b*t) (a*t))
  have hb (x : ℝ) (hx : x ∈ uIcc (b*t) (a*t)) :
      ‖(Real.cosh x)⁻¹ ^ 2‖ ≤ 4 * Real.exp (-2 * min a b * t) := by
    apply (norm_real_tanh_deriv_le x).trans
    have hmin : min a b * t ≤ x := by
      rw [uIcc, mem_Icc] at hx
      rw [min_mul_of_nonneg _ _ ht]
      simpa [min_comm] using hx.1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have h := (convex_uIcc (b*t) (a*t)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_uIcc) (right_mem_uIcc)
  simpa only [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg ht] using h

/-- DLMF 4.40.10: for `a, b > 0`, `(tanh (ax) - tanh (bx)) / x` is integrable on `(0, ∞)` and its
integral is `log (a/b)`. -/
@[dlmf 4.40.E10]
theorem integral_tanh_difference {a b : ℝ} (ha : 0<a) (hb : 0<b) : IntegrableOn
    (fun x : ℝ => (Real.tanh (a*x)-Real.tanh (b*x))/x) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, (Real.tanh (a*x)-Real.tanh (b*x))/x)=Real.log (a/b) := by
  -- TauCeti supplies continuity of the total real hyperbolic tangent.
  have hc := Real.continuous_tanh
  have hm : -2 * min a b < 0 := by nlinarith [lt_min ha hb]
  have hi : IntegrableOn (fun x : ℝ => (Real.tanh (a*x)-Real.tanh (b*x))/x) (Ioi 0) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi hm 0).const_mul (4 * |a-b|))
    · have hg : ContinuousOn (fun x : ℝ => (Real.tanh (a*x)-Real.tanh (b*x))/x) (Ioi 0) :=
        ((hc.comp (by fun_prop)).continuousOn.sub (hc.comp (by fun_prop)).continuousOn).div
          continuousOn_id (fun x hx => (ne_of_gt hx))
      exact hg.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0]
      apply (div_le_iff₀ hx0).mpr
      have h := norm_real_tanh_sub_le (a := a) (b := b) hx0.le
      convert h using 1
      ring
  refine ⟨hi, ?_⟩
  have hl : Tendsto Real.tanh (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hi' : IntegrableOn (fun x : ℝ => x⁻¹ • (Real.tanh (a*x)-Real.tanh (b*x))) (Ioi 0) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hi
  have h := Frullani.integral_Ioi_eq (hc.locallyIntegrable.locallyIntegrableOn _) ha hb hl
    Real.tendsto_tanh_atTop hi'
  rw [Real.log_div hb.ne' ha.ne'] at h
  rw [Real.log_div ha.ne' hb.ne']
  convert h using 1 <;> simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- At `x`, the function `(fun t : ℝ => t*Real.arsinh t-Real.sqrt (1+t^2))` has derivative
`(Real.arsinh x)`. -/
@[dlmf 4.40.E11]
theorem antiderivative_arcsinh (x : ℝ) : HasDerivAt (fun t : ℝ => t*Real.arsinh t-Real.sqrt (1+t^2))
    (Real.arsinh x) x := by
  have hp:0<1+x^2 := by positivity
  have hd:=((hasDerivAt_id x).mul (Real.hasDerivAt_arsinh x)).sub
    ((((hasDerivAt_id x).pow 2).const_add 1).sqrt hp.ne')
  convert hd using 1
  · rfl
  · dsimp only [id,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
    field_simp
    ring

/-- At `x`, the function `(fun t : ℝ => t*Real.arcosh t-Real.sqrt (t^2-1))` has derivative
`(Real.arcosh x)`. -/
@[dlmf 4.40.E12]
theorem antiderivative_arccosh {x : ℝ} (hx : 1<x) : HasDerivAt
    (fun t : ℝ => t*Real.arcosh t-Real.sqrt (t^2-1)) (Real.arcosh x) x := by
  have hp:0<x^2-1 := by nlinarith
  have hd:=((hasDerivAt_id x).mul (Real.hasDerivAt_arcosh hx)).sub
    ((((hasDerivAt_id x).pow 2).sub_const 1).sqrt hp.ne')
  convert hd using 1
  · rfl
  · dsimp only [id,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
    field_simp
    ring

/-- At `x`, the function `(fun t : ℝ => t*Real.artanh t+Real.log (1-t^2)/2)` has derivative
`(Real.artanh x)`. -/
@[dlmf 4.40.E13]
theorem antiderivative_arctanh {x : ℝ} (hx : |x|<1) : HasDerivAt
    (fun t : ℝ => t*Real.artanh t+Real.log (1-t^2)/2) (Real.artanh x) x := by
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2⟩
  have hp : 0 < 1-x^2 := by nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_artanh hx')).add
    ((((hasDerivAt_id x).pow 2).const_sub 1).log hp.ne' |>.div_const 2)
  convert hd using 1
  · rfl
  · dsimp only [id, Pi.pow_apply]
    field_simp
    ring

/-- At `x`, the function `(fun t : ℝ => t*Real.arsinh t⁻¹+Real.arsinh t)` has derivative
`(Real.arsinh x⁻¹)`. -/
@[dlmf 4.40.E14]
theorem antiderivative_arccsch {x : ℝ} (hx : 0<x) : HasDerivAt
    (fun t : ℝ => t*Real.arsinh t⁻¹+Real.arsinh t) (Real.arsinh x⁻¹) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd := ((hasDerivAt_id x).mul ((hasDerivAt_inv hx.ne').arsinh)).add (Real.hasDerivAt_arsinh x)
  convert hd using 1
  · rfl
  · dsimp only [id]
    have hq : Real.sqrt (1+(x⁻¹)^2) = Real.sqrt (1+x^2)/x := by
      rw [show 1+(x⁻¹)^2 = (1+x^2)/x^2 by field_simp; ring, Real.sqrt_div (by positivity),
        Real.sqrt_sq hx.le]
    rw [hq, smul_eq_mul]
    have : 0 < Real.sqrt (1+x^2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
    ring

/-- At `x`, the function `(fun t : ℝ => t*Real.arcosh t⁻¹+Real.arcsin t)` has derivative
`(Real.arcosh x⁻¹)`. -/
@[dlmf 4.40.E15]
theorem antiderivative_arcsech {x : ℝ} (hx : 0<x ∧ x<1) : HasDerivAt
    (fun t : ℝ => t*Real.arcosh t⁻¹+Real.arcsin t) (Real.arcosh x⁻¹) x := by
  obtain ⟨h0,h1⟩ := hx
  have hx0 : x ≠ 0 := h0.ne'
  have hi : x⁻¹ ∈ Ioi (1:ℝ) := by
    show 1 < x⁻¹
    exact one_lt_inv₀ h0 |>.mpr h1
  have hd := ((hasDerivAt_id x).mul
      ((Real.hasDerivAt_arcosh hi).comp x (hasDerivAt_inv h0.ne'))).add
    (Real.hasDerivAt_arcsin (by linarith) (by linarith : x ≠ 1))
  convert hd using 1
  · rfl
  · dsimp only [id, Function.comp]
    have hq : Real.sqrt ((x⁻¹)^2-1) = Real.sqrt (1-x^2)/x := by
      rw [show (x⁻¹)^2-1 = (1-x^2)/x^2 by field_simp, Real.sqrt_div (by nlinarith),
        Real.sqrt_sq h0.le]
    rw [hq]
    have : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by nlinarith)
    field_simp
    ring

/-- At `x`, the function `(fun t : ℝ => t*Real.artanh t⁻¹+Real.log (t^2-1)/2)` has derivative
`(Real.artanh x⁻¹)`. -/
@[dlmf 4.40.E16]
theorem antiderivative_arccoth {x : ℝ} (hx : 1<x) : HasDerivAt
    (fun t : ℝ => t*Real.artanh t⁻¹+Real.log (t^2-1)/2) (Real.artanh x⁻¹) x := by
  have hi : x⁻¹ ∈ Ioo (-1:ℝ) 1 := ⟨by have := inv_pos.mpr (by linarith : (0:ℝ)<x); linarith,
    inv_lt_one_of_one_lt₀ hx⟩
  have hp : 0 < x^2-1 := by nlinarith
  have hd := ((hasDerivAt_id x).mul ((Real.hasDerivAt_artanh hi).comp x
    (hasDerivAt_inv (by linarith : x ≠ 0)))).add
    ((((hasDerivAt_id x).pow 2).sub_const 1).log hp.ne' |>.div_const 2)
  convert hd using 1
  · rfl
  · dsimp only [id, Function.comp, Pi.pow_apply]
    have hx0 : x ≠ 0 := by linarith
    have : 1-(x⁻¹)^2 = (x^2-1)/x^2 := by field_simp
    rw [this]
    field_simp
    ring

end DLMF.Elementary

end
