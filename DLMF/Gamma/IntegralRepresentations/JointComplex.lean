/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMF.Gamma.Asymptotics.ShiftedStirling
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMFMathlib.Analysis.Complex.ExponentialBounds
import DLMFMathlib.Analysis.Integral.Arctangent
import DLMFMathlib.Analysis.Integral.ExponentialSubstitution
import DLMFMathlib.Analysis.Integral.Frullani
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Joint complex integrals for digamma and logarithmic gamma

Andrews, Askey and Roy, *Special Functions*, Theorems 1.6.1–1.6.3.
The logarithmic gamma is TauCeti's analytic branch on the slit plane, real on
the positive real axis. Singular summands at zero are integrated together.
Each evaluation includes integrability of the combined integrand.
Binet’s exponential representation reuses the holomorphic Binet function and its Laplace form.
Differentiating that form and combining it with the complex Frullani integral gives the
exponential digamma integral without separating its singular summands.
Integrating the joint digamma kernel along a right-half-plane parameter segment, with a
uniform exponential majorant and Fubini, gives Malmsten’s joint integral.
The translated exponential substitution transports the digamma difference to its algebraic
kernel; the Euler-constant integral supplies the normalization.
The arctangent integral is holomorphic on the right half-plane by a first-moment
majorant; analytic continuation of the proved real Binet formula gives its value.
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace DLMF.Gamma

/-- The Laplace transform of Binet's beta kernel converges in the right half-plane. -/
theorem integrableOn_cexp_mul_binetBeta {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * t) * (binetBeta t : ℂ)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_pow hz 1).const_mul (1 / 12 : ℝ)).mono' ?_ ?_
  · exact ((by fun_prop : Continuous (fun t : ℝ => exp (-z * t))).continuousOn.mul
      (continuous_ofReal.comp_continuousOn continuousOn_binetBeta)).aestronglyMeasurable
        measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (binetBeta_nonneg ht0)]
    simp only [pow_one]
    have he : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [he]
    calc
      _ ≤ Real.exp (-z.re * t) * (t / 12) :=
        mul_le_mul_of_nonneg_left (binetBeta_le ht0) (Real.exp_pos _).le
      _ = _ := by ring

/-- The derivative of Binet's function is the negative Laplace transform of its beta kernel. -/
private theorem hasDerivAt_binetMu_laplace {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt binetMu (-(∫ t in Ioi (0 : ℝ), exp (-z * t) * (binetBeta t : ℂ))) z := by
  have he : binetMu =ᶠ[𝓝 z] (fun w => ∫ t in Ioi (0 : ℝ),
      exp (-w * t) * ((binetBeta t / t : ℝ) : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact binetMu_eq_laplace hw
  have hd := (hasDerivAt_laplace_binetMu hz).congr_of_eventuallyEq he
  apply hd.congr_deriv
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ht : 0 < t).ne'
  push_cast
  field_simp [ht0]

/-- The complex digamma function has Binet's Laplace representation in the right half-plane. -/
private theorem digamma_eq_log_sub_laplace_binetBeta {z : ℂ} (hz : 0 < z.re) :
    digamma z = log z - 1 / (2 * z) -
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (binetBeta t : ℂ) := by
  have hslit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hLG := ((TauCeti.differentiableOn_logGamma z hslit).differentiableAt
    (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  rw [TauCeti.deriv_logGamma hslit] at hLG
  have hm := hasDerivAt_binetMu_laplace hz
  have hd := (((((hasDerivAt_id z).sub_const (1 / 2)).mul
    (hasDerivAt_log hslit)).sub (hasDerivAt_id z)).add_const
      ((1 / 2 : ℂ) * log (2 * Real.pi))).add hm
  have hB : HasDerivAt binetExponent
      (log z - 1 / (2 * z) - ∫ t in Ioi (0 : ℝ), exp (-z * t) * (binetBeta t : ℂ)) z := by
    apply hd.congr_deriv
    simp only [id_eq]
    field_simp [hz0]
    ring
  have he : TauCeti.logGamma =ᶠ[𝓝 z] binetExponent := by
    filter_upwards [isOpen_slitPlane.mem_nhds hslit] with w hw
    exact logGamma_eq_binetExponent hw
  exact hLG.unique (hB.congr_of_eventuallyEq he)

/-- The exponential-kernel joint integral for digamma in the right half-plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.6.1, p. 26
(synopsis AAR-1.6.1–1.7.1); Temme, *Special Functions*, §3.8. -/
theorem digamma_integral_exponential {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-(t : ℂ)) / (t : ℂ) -
      exp (-z * t) / (1 - exp (-(t : ℂ)))) (Ioi 0) ∧
      digamma z = ∫ t : ℝ in Ioi 0,
        exp (-(t : ℂ)) / (t : ℂ) - exp (-z * t) / (1 - exp (-(t : ℂ))) := by
  let E : ℝ → ℂ := fun t => exp (-z * t)
  let B : ℝ → ℂ := fun t => E t * (binetBeta t : ℂ)
  let F : ℝ → ℂ := fun t => (exp (-(t : ℂ)) - E t) / (t : ℂ)
  have hE : IntegrableOn E (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using neg_neg_of_pos hz) 0
  have hB : IntegrableOn B (Ioi 0) := integrableOn_cexp_mul_binetBeta hz
  have hF : IntegrableOn F (Ioi 0) := by
    simpa only [F, E, one_mul, neg_mul] using
      (integrableOn_exp_sub_exp_div hz (by norm_num : 0 < (1 : ℂ).re))
  have he (t : ℝ) (ht : t ∈ Ioi 0) : F t - B t - (1 / 2 : ℂ) * E t =
      exp (-(t : ℂ)) / (t : ℂ) - exp (-z * t) / (1 - exp (-(t : ℂ))) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ht : 0 < t).ne'
    have hd : exp (t : ℂ) - 1 ≠ 0 := by
      rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub]
      exact_mod_cast (sub_pos.mpr (Real.one_lt_exp_iff.mpr (ht : 0 < t))).ne'
    dsimp only [F, B, E]
    rw [binetBeta]
    push_cast
    rw [exp_neg (t : ℂ)]
    field_simp [ht0, exp_ne_zero, hd]
    ring
  have hEval : (∫ t in Ioi (0 : ℝ), E t) = 1 / z := by
    simpa only [E, ofReal_zero, mul_zero, exp_zero, div_neg, neg_div, neg_neg] using
      (integral_exp_mul_complex_Ioi (a := -z) (by simpa using neg_neg_of_pos hz) 0)
  have hFval : (∫ t in Ioi (0 : ℝ), F t) = log z := by
    simpa only [F, E, neg_mul, one_mul, log_one, sub_zero] using
      (integral_exp_sub_exp_div_eq_log_sub hz (by norm_num : 0 < (1 : ℂ).re))
  have hi := (hF.sub hB).sub (hE.const_mul (1 / 2 : ℂ))
  refine ⟨hi.congr_fun he measurableSet_Ioi, ?_⟩
  have hval : (∫ t in Ioi (0 : ℝ),
      exp (-(t : ℂ)) / (t : ℂ) - exp (-z * t) / (1 - exp (-(t : ℂ)))) =
      log z - (∫ t in Ioi (0 : ℝ), B t) - (1 / 2 : ℂ) * (1 / z) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), F t - B t - (1 / 2 : ℂ) * E t :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => (he t ht).symm)
      _ = _ := by
        rw [integral_sub (f := fun t => F t - B t) (g := fun t => (1 / 2 : ℂ) * E t)
          (hF.sub hB) (hE.const_mul _), integral_sub hF hB,
          integral_const_mul, hEval, hFval]
  rw [hval, digamma_eq_log_sub_laplace_binetBeta hz]
  dsimp only [B, E]
  ring

/-- The algebraic-kernel joint integral for digamma in the right half-plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.6.1, p. 26
(synopsis AAR-1.6.1–1.7.1); Temme, *Special Functions*, §3.8. -/
theorem digamma_integral_algebraic {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ =>
      (exp (-(t : ℂ)) - (1 + (t : ℂ)) ^ (-z)) / (t : ℂ)) (Ioi 0) ∧
      digamma z = ∫ t : ℝ in Ioi 0,
        (exp (-(t : ℂ)) - (1 + (t : ℂ)) ^ (-z)) / (t : ℂ) := by
  let P : ℂ → ℝ → ℂ := fun w t => exp (-(t : ℂ)) / (t : ℂ) -
    exp (-w * t) / (1 - exp (-(t : ℂ)))
  let H : ℝ → ℂ := fun t => (exp (-(t : ℂ)) - exp (-z * t)) / (1 - exp (-(t : ℂ)))
  let G : ℝ → ℂ := fun u => (1 / (1 + (u : ℂ)) - (1 + (u : ℂ)) ^ (-z)) / (u : ℂ)
  obtain ⟨hZ, hZv⟩ := digamma_integral_exponential hz
  obtain ⟨hO, hOv⟩ := digamma_integral_exponential (by norm_num : 0 < (1 : ℂ).re)
  have hdiff (t : ℝ) : P z t - P 1 t = H t := by dsimp only [P, H]; ring_nf
  have hH : IntegrableOn H (Ioi 0) :=
    (hZ.sub hO).congr_fun (fun t _ => hdiff t) measurableSet_Ioi
  have hHv : (∫ t in Ioi (0 : ℝ), H t) = digamma z - digamma 1 := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), P z t - P 1 t :=
        setIntegral_congr_fun measurableSet_Ioi (fun t _ => (hdiff t).symm)
      _ = _ := by rw [integral_sub hZ hO, ← hZv, ← hOv]
  have hcomp (t : ℝ) (ht : t ∈ Ioi 0) : Real.exp t • G (Real.exp t - 1) = H t := by
    have hne : exp (t : ℂ) - 1 ≠ 0 := by
      rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub]
      exact_mod_cast (sub_pos.mpr (Real.one_lt_exp_iff.mpr (ht : 0 < t))).ne'
    have hpow : exp (t : ℂ) ^ (-z) = exp (-z * t) := by
      rw [cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp (by simpa using Real.pi_pos) (by simpa using Real.pi_nonneg)]
      congr 1
      ring_nf
    dsimp only [G, H]
    simp only [real_smul, ofReal_sub, ofReal_one, ofReal_exp, add_sub_cancel, hpow]
    rw [exp_neg (t : ℂ)]
    field_simp [hne, exp_ne_zero]
  have hG : IntegrableOn G (Ioi 0) := by
    have h := (MeasureTheory.integrableOn_comp_exp_sub_const_Ioi G 0 1).mp
      (hH.congr_fun (fun t ht => (hcomp t ht).symm) measurableSet_Ioi)
    simpa only [Real.exp_zero, sub_self] using h
  have hGv : (∫ t in Ioi (0 : ℝ), G t) = digamma z - digamma 1 := by
    have h := MeasureTheory.integral_comp_exp_sub_const_Ioi G 0 1
    simp only [Real.exp_zero, sub_self] at h
    exact h.symm.trans ((setIntegral_congr_fun measurableSet_Ioi hcomp).trans hHv)
  let C : ℝ → ℂ := fun u => (exp (-(u : ℂ)) - 1 / (1 + (u : ℂ))) / (u : ℂ)
  have hCeq : C = (fun u : ℝ => -(((1 / (1 + u) - Real.exp (-u)) / u : ℝ) : ℂ)) := by
    funext u
    dsimp only [C]
    push_cast
    ring_nf
  have hC : IntegrableOn C (Ioi 0) := by
    rw [hCeq]
    exact integrableOn_eulerIntegrand.ofReal.neg
  have hCv : (∫ t in Ioi (0 : ℝ), C t) = digamma 1 := by
    rw [hCeq, integral_neg, integral_complex_ofReal,
      ← eulerMascheroni_eq_integral_recip_one_add, Complex.digamma_one]
  have hadd (t : ℝ) : G t + C t =
      (exp (-(t : ℂ)) - (1 + (t : ℂ)) ^ (-z)) / (t : ℂ) := by
    dsimp only [G, C]
    ring_nf
  refine ⟨(hG.add hC).congr_fun (fun t _ => hadd t) measurableSet_Ioi, ?_⟩
  calc
    _ = (∫ t in Ioi (0 : ℝ), G t) + ∫ t in Ioi (0 : ℝ), C t := by rw [hGv, hCv]; ring_nf
    _ = ∫ t in Ioi (0 : ℝ), G t + C t := (integral_add hG hC).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun t _ => hadd t)

namespace JointIntegral


/-- The totalized joint exponential kernel for digamma on the real integration axis. -/
private noncomputable def digammaIntegralKernel (z : ℂ) (t : ℝ) : ℂ :=
  exp (-(t : ℂ)) / (t : ℂ) - exp (-z * t) / (1 - exp (-(t : ℂ)))

/-- The defining exponential difference of the digamma kernel. -/
private theorem digammaIntegralKernel_def (z : ℂ) (t : ℝ) :
    digammaIntegralKernel z t = exp (-(t : ℂ)) / (t : ℂ) -
      exp (-z * t) / (1 - exp (-(t : ℂ))) := rfl

/-- The digamma kernel splits into an integrable Frullani quotient, Binet's beta term,
and an elementary exponential. -/
private theorem digammaIntegralKernel_eq (z : ℂ) {t : ℝ} (ht : 0 < t) :
    digammaIntegralKernel z t = (exp (-(t : ℂ)) - exp (-z * t)) / (t : ℂ) -
      exp (-z * t) * (binetBeta t : ℂ) - (1 / 2 : ℂ) * exp (-z * t) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : exp (t : ℂ) - 1 ≠ 0 := by
    rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub]
    exact_mod_cast (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  rw [digammaIntegralKernel_def, binetBeta]
  push_cast
  rw [exp_neg (t : ℂ)]
  field_simp [ht0, exp_ne_zero, hd]
  ring

/-- The digamma kernel admits an exponential majorant uniform over bounded parameter
segments with a common lower bound on their real parts. -/
private theorem norm_digammaIntegralKernel_le {z : ℂ} {m L t : ℝ}
    (hmz : m ≤ z.re) (hm1 : m ≤ 1) (hL : ‖z - 1‖ ≤ L) (ht : 0 ≤ t) :
    ‖digammaIntegralKernel z t‖ ≤ (L + 1 / 2 + t / 12) * Real.exp (-m * t) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp only [digammaIntegralKernel_def, ofReal_zero, mul_zero, exp_zero, div_zero,
      sub_self, neg_zero, norm_zero, zero_div, add_zero,
      Real.exp_zero, mul_one]
    linarith
  let e := Real.exp (-m * t)
  have he : 0 < e := Real.exp_pos _
  have hE : ‖exp (-z * t)‖ ≤ e := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hmz) ht.le
  have hmin : m ≤ min z.re (1 : ℂ).re := by simpa only [one_re] using le_min hmz hm1
  have hExp : Real.exp (-(min z.re (1 : ℂ).re) * t) ≤ e :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hmin) ht.le)
  have hF : ‖(exp (-(t : ℂ)) - exp (-z * t)) / (t : ℂ)‖ ≤ L * e := by
    have h := Complex.norm_exp_sub_exp_div_le z 1 ht.le
    simp only [neg_one_mul] at h
    exact h.trans (mul_le_mul hL hExp (Real.exp_pos _).le hL0)
  have hB : ‖exp (-z * t) * (binetBeta t : ℂ)‖ ≤ (t / 12) * e := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (binetBeta_nonneg ht)]
    calc
      _ ≤ e * (t / 12) := mul_le_mul hE (binetBeta_le ht) (binetBeta_nonneg ht) he.le
      _ = _ := mul_comm _ _
  have hC : ‖(1 / 2 : ℂ) * exp (-z * t)‖ ≤ (1 / 2 : ℝ) * e := by
    rw [norm_mul]
    norm_num only [norm_div, norm_one, norm_ofNat] at ⊢
    exact mul_le_mul_of_nonneg_left hE (by norm_num)
  rw [digammaIntegralKernel_eq z ht]
  calc
    _ ≤ (‖(exp (-(t : ℂ)) - exp (-z * t)) / (t : ℂ)‖ +
        ‖exp (-z * t) * (binetBeta t : ℂ)‖) + ‖(1 / 2 : ℂ) * exp (-z * t)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ L * e + (t / 12) * e + (1 / 2 : ℝ) * e := add_le_add (add_le_add hF hB) hC
    _ = _ := by dsimp only [e]; ring

/-- Malmsten's joint kernel, with the two singular summands kept together. -/
private noncomputable def malmstenIntegralKernel (z : ℂ) (t : ℝ) : ℂ :=
  ((z - 1) * exp (-(t : ℂ)) -
    (exp (-(t : ℂ)) - exp (-z * t)) / (1 - exp (-(t : ℂ)))) / (t : ℂ)

/-- The defining joint exponential expression for Malmsten's kernel. -/
private theorem malmstenIntegralKernel_def (z : ℂ) (t : ℝ) :
    malmstenIntegralKernel z t = ((z - 1) * exp (-(t : ℂ)) -
      (exp (-(t : ℂ)) - exp (-z * t)) / (1 - exp (-(t : ℂ)))) / (t : ℂ) := rfl

/-- Malmsten's kernel vanishes at the normalization point `z = 1`. -/
private theorem malmstenIntegralKernel_one (t : ℝ) : malmstenIntegralKernel 1 t = 0 := by
  simp only [malmstenIntegralKernel_def, sub_self, zero_mul, neg_one_mul, zero_div]

/-- Integrating the digamma kernel along a finite parameter segment gives Malmsten's
kernel pointwise, without any restriction on the complex endpoint. -/
private theorem integral_digammaIntegralKernel_segment (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ u in (0 : ℝ)..1, (z - 1) * digammaIntegralKernel (1 + u * (z - 1)) t) =
      malmstenIntegralKernel z t := by
  let w : ℝ → ℂ := fun u => 1 + u * (z - 1)
  have hw (u : ℝ) : HasDerivAt w (z - 1) u := by
    simpa only [w, Complex.ofRealCLM_apply, ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (z - 1)).const_add 1
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hD : 1 - exp (-(t : ℂ)) ≠ 0 := by
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub]
    exact_mod_cast (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).ne'
  have hd (u : ℝ) : HasDerivAt (fun v => malmstenIntegralKernel (w v) t)
      ((z - 1) * digammaIntegralKernel (w u) t) u := by
    have hE := ((hw u).neg.mul_const (t : ℂ)).cexp
    have hA := ((hw u).sub_const 1).mul_const (exp (-(t : ℂ)))
    have hB := ((hasDerivAt_const u (exp (-(t : ℂ)))).sub hE).div_const
      (1 - exp (-(t : ℂ)))
    have h := (hA.sub hB).div_const (t : ℂ)
    apply h.congr_deriv
    simp only [digammaIntegralKernel_def, Pi.neg_apply]
    field_simp [ht0, hD]
    ring
  have hc : Continuous (fun u : ℝ => (z - 1) * digammaIntegralKernel (w u) t) := by
    simp only [digammaIntegralKernel_def, w]
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable 0 1)
  have hw0 : w 0 = 1 := by simp only [w, ofReal_zero, zero_mul, add_zero]
  have hw1 : w 1 = z := by simp only [w, ofReal_one, one_mul]; abel
  rw [hw0, hw1, malmstenIntegralKernel_one, sub_zero] at h
  exact h

/-- The parameter-segment digamma kernel is jointly integrable in the right half-plane. -/
private theorem integrable_segment_digammaIntegralKernel {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun p : ℝ × ℝ => (z - 1) *
      digammaIntegralKernel (1 + p.1 * (z - 1)) p.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let m := min z.re 1
  let C := ‖z - 1‖
  have hm : 0 < m := lt_min hz zero_lt_one
  have hM : IntegrableOn (fun t : ℝ =>
      C * (C + 1 / 2 + t / 12) * Real.exp (-m * t)) (Ioi 0) := by
    have h0 := (integrableOn_exp_mul_pow hm 0).const_mul (C * (C + 1 / 2))
    have h1 := (integrableOn_exp_mul_pow hm 1).const_mul (C / 12)
    apply IntegrableOn.congr_fun (h0.add h1) _ measurableSet_Ioi
    intro t _
    simp only [Pi.add_apply, pow_zero, mul_one, pow_one]
    ring
  have hbase := (integrable_const (1 : ℝ) (μ := μ)).mul_prod hM
  refine hbase.mono' ?_ ?_
  · exact (by
      simp only [digammaIntegralKernel_def]
      fun_prop : Measurable (fun p : ℝ × ℝ =>
        (z - 1) * digammaIntegralKernel (1 + p.1 * (z - 1)) p.2)).aestronglyMeasurable
  · dsimp only [μ, ν] at *
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have hmin : m ≤ (1 + p.1 * (z - 1)).re := by
      simpa only [m, one_re, ofReal_one] using re_segment_ge_min z 1 ⟨hp.1.1.le, hp.1.2⟩
    have hnorm : ‖1 + (p.1 : ℂ) * (z - 1) - 1‖ ≤ C := by
      rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hp.1.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hp.1.2
    rw [norm_mul]
    simpa only [one_mul, C, mul_assoc] using mul_le_mul_of_nonneg_left
      (norm_digammaIntegralKernel_le hmin (min_le_right z.re 1) hnorm hp.2.le)
      (norm_nonneg (z - 1))

/-- The segment integral of digamma is the normalized logarithmic gamma difference. -/
private theorem integral_segment_digamma {z : ℂ} (hz : 0 < z.re) :
    (∫ u in (0 : ℝ)..1, (z - 1) * digamma (1 + u * (z - 1))) =
      TauCeti.logGamma z := by
  let w : ℝ → ℂ := fun u => 1 + u * (z - 1)
  have hw (u : ℝ) : HasDerivAt w (z - 1) u := by
    simpa only [w, Complex.ofRealCLM_apply, ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (z - 1)).const_add 1
  have hs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : w u ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    exact (lt_min hz zero_lt_one).trans_le (by
      simpa only [w, one_re, ofReal_one] using re_segment_ge_min z 1 hu)
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v => TauCeti.logGamma (w v)) ((z - 1) * digamma (w u)) u := by
    have hslit := hs u (by simpa using hu)
    have hΓ := (TauCeti.analyticOnNhd_logGamma _ hslit).differentiableAt.hasDerivAt
    rw [TauCeti.deriv_logGamma hslit] at hΓ
    simpa only [Function.comp_apply, smul_eq_mul] using! hΓ.scomp u (hw u)
  have hc : ContinuousOn (fun u : ℝ => (z - 1) * digamma (w u)) (Icc 0 1) := by
    intro u hu
    have hslit := hs u hu
    have he : digamma =ᶠ[𝓝 (w u)] deriv TauCeti.logGamma := by
      filter_upwards [isOpen_slitPlane.mem_nhds hslit] with q hq
      exact (TauCeti.deriv_logGamma hq).symm
    have hc := (TauCeti.analyticOnNhd_logGamma _ hslit).deriv.continuousAt
      |>.congr_of_eventuallyEq he
    exact (continuousAt_const.mul (hc.comp (hw u).continuousAt)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hw0 : w 0 = 1 := by simp only [w, ofReal_zero, zero_mul, add_zero]
  have hw1 : w 1 = z := by simp only [w, ofReal_one, one_mul]; abel
  rw [hw0, hw1] at h
  have hΓ1 : TauCeti.logGamma 1 = 0 := by
    simpa only [ofReal_one, Real.Gamma_one, Real.log_one, ofReal_zero] using
      TauCeti.logGamma_ofReal (x := 1) zero_lt_one
  simpa only [hΓ1, sub_zero] using h

/-- Malmsten's joint integral, obtained by integrating digamma along the parameter segment. -/
private theorem malmsten_integral {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (malmstenIntegralKernel z) (Ioi 0) ∧
      TauCeti.logGamma z = ∫ t in Ioi (0 : ℝ), malmstenIntegralKernel z t := by
  have hK := integrable_segment_digammaIntegralKernel hz
  have hi : IntegrableOn (malmstenIntegralKernel z) (Ioi 0) := by
    apply IntegrableOn.congr_fun hK.integral_prod_right _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_digammaIntegralKernel_segment z ht
  refine ⟨hi, ?_⟩
  have heq : (∫ t in Ioi (0 : ℝ), malmstenIntegralKernel z t) =
      ∫ t in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1,
        (z - 1) * digammaIntegralKernel (1 + u * (z - 1)) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integral_digammaIntegralKernel_segment z ht).symm
  rw [heq, ← integral_integral_swap hK]
  have hinner : (∫ u in Ioc (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ),
      (z - 1) * digammaIntegralKernel (1 + u * (z - 1)) t) =
      ∫ u in Ioc (0 : ℝ) 1, (z - 1) * digamma (1 + u * (z - 1)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    have hp : 0 < (1 + u * (z - 1)).re :=
      (lt_min hz zero_lt_one).trans_le (by
        simpa only [one_re, ofReal_one] using re_segment_ge_min z 1 ⟨hu.1.le, hu.2⟩)
    rw [integral_const_mul]
    exact congrArg ((z - 1) * ·) (digamma_integral_exponential hp).2.symm
  rw [hinner, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (integral_segment_digamma hz).symm

end JointIntegral

/-- Malmsten's joint integral for the analytic logarithmic gamma.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.6.2, p. 27
(synopsis AAR-1.6.1–1.7.1); Temme, *Special Functions*, §3.8. -/
theorem logGamma_integral_malmsten {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((z - 1) * exp (-(t : ℂ)) -
      (exp (-(t : ℂ)) - exp (-z * t)) / (1 - exp (-(t : ℂ)))) / (t : ℂ)) (Ioi 0) ∧
      TauCeti.logGamma z = ∫ t : ℝ in Ioi 0,
        ((z - 1) * exp (-(t : ℂ)) -
          (exp (-(t : ℂ)) - exp (-z * t)) / (1 - exp (-(t : ℂ)))) / (t : ℂ) := by
  exact JointIntegral.malmsten_integral hz

/-- Binet's exponential integral for analytic logarithmic gamma on the right half-plane.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.6.3, p. 28
(synopsis AAR-1.6.1–1.7.1); Temme, *Special Functions*, §3.8. -/
theorem logGamma_integral_binet_exponential {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (1 / 2 - 1 / (t : ℂ) + 1 / (exp (t : ℂ) - 1)) *
      exp (-z * t) / (t : ℂ)) (Ioi 0) ∧
      TauCeti.logGamma z = (z - 1 / 2) * log z - z + log (2 * Real.pi : ℂ) / 2 +
        ∫ t : ℝ in Ioi 0,
          (1 / 2 - 1 / (t : ℂ) + 1 / (exp (t : ℂ) - 1)) * exp (-z * t) / (t : ℂ) := by
  have hk (t : ℝ) : exp (-z * t) * ((binetBeta t / t : ℝ) : ℂ) =
      (1 / 2 - 1 / (t : ℂ) + 1 / (exp (t : ℂ) - 1)) * exp (-z * t) / (t : ℂ) := by
    rw [binetBeta]
    push_cast
    ring
  refine ⟨(integrableOn_cexp_mul_binetBeta_div hz).congr_fun
    (fun t _ => hk t) measurableSet_Ioi, ?_⟩
  rw [logGamma_eq_binetExponent (mem_slitPlane_iff.mpr (Or.inl hz)),
    binetExponent, binetMu_eq_laplace hz]
  have hi : (∫ t in Ioi (0 : ℝ), exp (-z * t) * ((binetBeta t / t : ℝ) : ℂ)) =
      ∫ t in Ioi (0 : ℝ),
        (1 / 2 - 1 / (t : ℂ) + 1 / (exp (t : ℂ) - 1)) * exp (-z * t) / (t : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t _ => hk t)
  rw [hi]
  ring

/-- Binet's arctangent integral, on the analytic arctangent branch continued from positive
real arguments. Andrews–Askey–Roy, *Special Functions*, Theorem 1.6.3, p. 28
(synopsis AAR-1.6.1–1.7.1); Temme, *Special Functions*, §3.8. -/
theorem logGamma_integral_binet_arctan {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => arctan ((t : ℂ) / z) /
      (exp (2 * Real.pi * t : ℂ) - 1)) (Ioi 0) ∧
      TauCeti.logGamma z = (z - 1 / 2) * log z - z + log (2 * Real.pi : ℂ) / 2 +
        2 * ∫ t : ℝ in Ioi 0, arctan ((t : ℂ) / z) /
          (exp (2 * Real.pi * t : ℂ) - 1) := by
  let g : ℝ → ℂ := fun t => 1 / (exp (2 * Real.pi * t : ℂ) - 1)
  let H : ℂ → ℂ := fun w => ∫ t in Ioi (0 : ℝ), g t * arctan ((t : ℂ) / w)
  have hm : IntegrableOn (fun t : ℝ => (t : ℂ) * g t) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ =>
        ((t * (1 + t) ^ 0 / (Real.exp (2 * Real.pi * t) - 1) : ℝ) : ℂ)) (Ioi 0) := by
      simpa only using!
        (Real.integrableOn_mul_one_add_pow_div_exp_two_pi_sub_one 0).ofReal (𝕜 := ℂ)
    apply IntegrableOn.congr_fun h _ measurableSet_Ioi
    intro t _
    dsimp only [g]
    simp only [pow_zero, mul_one, ofReal_div, ofReal_sub, ofReal_one,
      ofReal_exp, ofReal_mul, ofReal_ofNat]
    ring
  have he (w : ℂ) (t : ℝ) : g t * arctan ((t : ℂ) / w) =
      arctan ((t : ℂ) / w) / (exp (2 * Real.pi * t : ℂ) - 1) := by
    dsimp only [g]
    ring
  have hH : DifferentiableOn ℂ H {w : ℂ | 0 < w.re} := fun w hw =>
    (MeasureTheory.hasDerivAt_integral_mul_arctan_div hm hw).differentiableAt.differentiableWithinAt
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hμ : AnalyticOnNhd ℂ binetMu {w : ℂ | 0 < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hslit := mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableOn_binetMu w hslit).differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).differentiableWithinAt
  have hHe : binetMu z = 2 * H z := by
    refine hμ.eqOn_of_preconnected_of_frequently_eq
      ((hH.const_mul (2 : ℂ)).analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1, binetMu x = 2 * H x := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with x hx
      have hr : binetIntegral x = 2 * ∫ t in Ioi (0 : ℝ),
          Real.arctan (t / x) / (Real.exp (2 * Real.pi * t) - 1) := by
        have h1 := log_Gamma_binet_arctan hx
        rw [log_Gamma_eq_add_binetIntegral hx] at h1
        linarith
      rw [binetMu_ofReal, binetMuReal_eq_binetIntegral hx, hr, ofReal_mul, ofReal_ofNat,
        ← integral_complex_ofReal]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [he]
      simp only [ofReal_div, ofReal_arctan, ofReal_sub, ofReal_exp,
        ofReal_mul, ofReal_ofNat, ofReal_one]
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) :=
      continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by simpa using hx
    exact ht.frequently hev.frequently
  refine ⟨IntegrableOn.congr_fun (hm.mul_arctan_div hz) (fun t _ => he z t)
    measurableSet_Ioi, ?_⟩
  rw [logGamma_eq_binetExponent (mem_slitPlane_iff.mpr (Or.inl hz)), binetExponent, hHe]
  dsimp only [H]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => he z t)]
  ring

end DLMF.Gamma
