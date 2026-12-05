/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import DLMFMathlib.Analysis.Asymptotics.WatsonGaussianSector
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Regular level tangents, contour deformation and Gaussian saddle integrals

Temme, *Special Functions* (1996), Chapter 2, pp. 34–38.
The contour theorem retains an actual analytic homotopy and the two vanishing joining
integrals; the local quadratic coordinate alone supplies no deformation theorem.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology

namespace Complex

/-- A regular constant-imaginary-part level curve has tangent parallel to the gradient
of the real part, represented by the conjugate complex derivative.
Temme, Chapter 2, pp. 34–38. -/
theorem tangent_level_im_eq_real_mul_conj_deriv {φ : ℂ → ℂ} {γ : ℝ → ℂ}
    {t : ℝ} {v : ℂ} (hφ : DifferentiableAt ℂ φ (γ t))
    (hγ : HasDerivAt γ v t) (hlevel : ∀ᶠ s : ℝ in 𝓝 t, (φ (γ s)).im = (φ (γ t)).im)
    (hregular : deriv φ (γ t) ≠ 0) :
    ∃ c : ℝ, v = c * star (deriv φ (γ t)) := by
  set d := deriv φ (γ t)
  have hcomp : HasDerivAt (fun s => φ (γ s)) (d * v) t := HasDerivAt.comp t hφ.hasDerivAt hγ
  have him : HasDerivAt (fun s => (φ (γ s)).im) (d * v).im t :=
    (HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt hcomp :)
  have hzero : (d * v).im = 0 :=
    him.unique ((hasDerivAt_const t (φ (γ t)).im).congr_of_eventuallyEq hlevel)
  have hd : (Complex.normSq d : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hregular).ne'
  refine ⟨(d * v).re / Complex.normSq d, ?_⟩
  have hdv : d * v = ((d * v).re : ℂ) := Complex.ext (by simp) (by simp [hzero])
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hd, ← hdv, ← Complex.mul_conj,
    Complex.star_def]
  ring

/-- A holomorphic contour deformation with joining arcs tending to zero preserves
an ordinary improper integral. The homotopy is given concretely by `H(s,t)`, with
`s∈[0,1]` and `t∈ℝ`; both oriented joining integrals are explicitly retained.
Temme, Chapter 2, pp. 34–38. -/
theorem tendsto_integral_homotopy_of_joining_arcs_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) {H : ℝ × ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (himage : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H (s, t) ∈ Ω)
    (hupper : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, R)) * deriv (fun u : ℝ => H (u, R)) s) atTop (𝓝 0))
    (hlower : Tendsto (fun R : ℝ => ∫ s : ℝ in (0 : ℝ)..1,
      f (H (s, -R)) * deriv (fun u : ℝ => H (u, -R)) s) atTop (𝓝 0))
    {L : ℂ} (hlimit : Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (1, t)) * deriv (fun u : ℝ => H (1, u)) t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in (-R)..R,
      f (H (0, t)) * deriv (fun u : ℝ => H (0, u)) t) atTop (𝓝 L) := by
  sorry

end Complex

namespace Asymptotics

/-- The full Gaussian saddle expansion for an analytic amplitude with an integrable
Gaussian-weighted tail. This tail assumption implies exponentially negligible outer
pieces after increasing the Laplace parameter. Temme, Chapter 2, pp. 34–38. -/
theorem hasAsymptoticExpansion_integral_gaussian_of_analyticAt {g : ℝ → ℂ}
    (hg : AnalyticAt ℝ g 0) {c : ℝ} (hc : 0 < c)
    (hi : Integrable (fun u : ℝ => (_root_.Real.exp (-c * u ^ 2) : ℂ) * g u)) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (w : ℝ) => (w : ℂ) ^ (-((n : ℂ) + 1 / 2)))
      (fun n => (_root_.Real.sqrt (2 * π) : ℂ) * iteratedDeriv (2 * n) g 0 /
        (2 ^ n * (n.factorial : ℂ)))
      (fun w : ℝ => ∫ u : ℝ, (_root_.Real.exp (-w * u ^ 2 / 2) : ℂ) * g u) := by
  obtain ⟨p, R, hR⟩ := hg
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  have hr : (0 : ℝ) < r := by exact_mod_cast hr0
  have hcont : ContinuousOn g (Icc (-(r : ℝ)) r) := by
    refine hR.continuousOn.mono fun u hu => ?_
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hrR
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_le.2 hu
  have hmain := hasAsymptoticExpansion_integral_cexp_neg_mul_sq hR.hasFPowerSeriesAt hr
    (show (0 : ℝ) < 1 / 2 by norm_num) hcont
  have htend : Tendsto (fun w : ℝ => ((w / 2 : ℝ) : ℂ)) atTop (sectorAtTop (1 / 2)) := by
    rw [sectorAtTop_def]
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · have : (fun w : ℝ => ‖((w / 2 : ℝ) : ℂ)‖) =ᶠ[atTop] fun w => w / 2 := by
        filter_upwards [eventually_ge_atTop 0] with w hw
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr' this.symm
    · filter_upwards [eventually_ge_atTop 0] with w hw
      simp only [norm_real, ofReal_re, Real.norm_of_nonneg (by linarith : 0 ≤ w / 2)]
      linarith
  have hm := hmain.comp_tendsto htend
  set k : ℝ → ℂ := fun u => (Real.exp (-c * u ^ 2) : ℂ) * g u
  set F : ℝ → ℝ → ℂ := fun w u => (Real.exp (-w * u ^ 2 / 2) : ℂ) * g u
  have hFk : ∀ w u, F w u = (Real.exp (-(w / 2 - c) * u ^ 2) : ℂ) * k u := by
    intro w u
    simp only [F, k, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  have hFint : ∀ w, 2 * c ≤ w → Integrable (F w) := by
    intro w hw
    refine hi.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
    · have : F w = fun u => (Real.exp (-(w / 2 - c) * u ^ 2) : ℂ) * k u :=
        funext (hFk w)
      rw [this]
      exact (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · rw [hFk, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      nlinarith [sq_nonneg u]
  set K := ∫ u, ‖k u‖
  have htail : ∀ s : ℝ, (fun w : ℝ => (∫ u, F w u) -
      ∫ x in -(r : ℝ)..r, cexp (-((w / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) • g x) =O[atTop]
      fun w => w ^ s := by
    intro s
    refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop
      (show 0 < (r : ℝ) ^ 2 / 2 by positivity) s).isBigO
    refine IsBigO.of_bound (K * Real.exp (c * r ^ 2)) ?_
    filter_upwards [eventually_ge_atTop (2 * c)] with w hw
    have hM : (∫ x in -(r : ℝ)..r, cexp (-((w / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) • g x) =
        ∫ x in Ioc (-(r : ℝ)) r, F w x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [F, smul_eq_mul]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hM, ← integral_add_compl measurableSet_Ioc (hFint w hw), add_sub_cancel_left]
    have hb : ∀ u ∈ (Ioc (-(r : ℝ)) r)ᶜ, ‖F w u‖ ≤ Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ := by
      intro u hu
      rw [hFk, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have hu2 : (r : ℝ) ^ 2 ≤ u ^ 2 := by
        simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hu
        rcases hu with hu | hu <;> nlinarith
      nlinarith
    have h1 : ‖∫ u in (Ioc (-(r : ℝ)) r)ᶜ, F w u‖ ≤
        ∫ u in (Ioc (-(r : ℝ)) r)ᶜ, Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ :=
      norm_integral_le_of_norm_le ((hi.norm.const_mul _).integrableOn)
        ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall hb))
    have h2 : ∫ u in (Ioc (-(r : ℝ)) r)ᶜ, Real.exp (-(w / 2 - c) * r ^ 2) * ‖k u‖ ≤
        Real.exp (-(w / 2 - c) * r ^ 2) * K := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi.norm
        (Eventually.of_forall fun u => norm_nonneg _)) (Real.exp_pos _).le
    have h3 : Real.exp (-(w / 2 - c) * r ^ 2) * K =
        K * Real.exp (c * r ^ 2) * ‖Real.exp (-((r : ℝ) ^ 2 / 2) * w)‖ := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      ring
    linarith
  have hm2 := hm.smul_scale (ψ := fun (n : ℕ) (w : ℝ) => (w : ℂ) ^ (-((n : ℂ) + 1 / 2)))
    (κ := fun n => ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2))) (fun n => by
      filter_upwards [eventually_ge_atTop 0] with w hw
      rw [show ((w / 2 : ℝ) : ℂ) = (w : ℂ) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_nonneg hw (by norm_num)]
      ring)
  have hcoef : ∀ n : ℕ, ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) •
      (Complex.Gamma ((n : ℂ) + 1 / 2) • p.coeff (2 * n)) =
      (_root_.Real.sqrt (2 * π) : ℂ) * iteratedDeriv (2 * n) g 0 /
        (2 ^ n * (n.factorial : ℂ)) := by
    intro n
    have h2fac : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
    have hcoeff : p.coeff (2 * n) = iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ) := by
      have h := hR.factorial_smul 1 (2 * n)
      rw [iteratedDeriv_eq_iteratedFDeriv, ← h, nsmul_eq_mul, mul_div_cancel_left₀ _ h2fac]
      rfl
    have hΓ := Complex.Gamma_mul_Gamma_add_half ((n : ℂ) + 1 / 2)
    rw [show (n : ℂ) + 1 / 2 + 1 / 2 = (n : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
      show 2 * ((n : ℂ) + 1 / 2) = ((2 * n : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial,
      show (1 : ℂ) - (((2 * n : ℕ) : ℂ) + 1) = -((2 * n : ℕ) : ℂ) by ring,
      Complex.cpow_neg, Complex.cpow_natCast] at hΓ
    have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hG : Complex.Gamma ((n : ℂ) + 1 / 2) =
        ((2 * n).factorial : ℂ) * ((2 : ℂ) ^ (2 * n))⁻¹ * (√π : ℂ) / (n.factorial : ℂ) := by
      rw [eq_div_iff hfac, hΓ]
    have hκ : ((1 / 2 : ℝ) : ℂ) ^ (-((n : ℂ) + 1 / 2)) = 2 ^ n * (√2 : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring,
        Complex.inv_cpow _ _ (by
          rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, neg_neg,
        Complex.cpow_add _ _ (by norm_num), Complex.cpow_natCast,
        show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by norm_num), Real.sqrt_eq_rpow]
      push_cast
      ring
    rw [hκ, hG, hcoeff, smul_eq_mul, smul_eq_mul,
      show _root_.Real.sqrt (2 * π) = √2 * √π from Real.sqrt_mul (by norm_num) _]
    push_cast
    field_simp
    ring
  have hm3 := hm2.congr_coeff hcoef
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  have hb : (fun w : ℝ => w ^ (-((N : ℝ) + 1 / 2))) =O[atTop]
      fun w : ℝ => (w : ℂ) ^ (-((N : ℂ) + 1 / 2)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [norm_cpow_eq_rpow_re_of_pos hw, Real.norm_of_nonneg (by positivity)]
    simp
  refine ((hm3.isBigO N).add ((htail _).trans hb)).congr_left fun w => ?_
  simp only [Function.comp_apply]
  abel

end Asymptotics
