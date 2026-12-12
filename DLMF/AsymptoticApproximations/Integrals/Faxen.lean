/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Scorer
public import DLMF.Confluent.Basic.ErrorFunctions
import DLMF.Airy.Scorer.Representations
import DLMF.Core.Basic
import DLMF.ErrorFunctions.AnalyticProperties
import DLMF.ErrorFunctions.Relations
import DLMF.ErrorFunctions.Basic.Properties
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Faxen's integral

The entire function of its last variable defined by
`Fi(a,b;y) = integral exp(-t + y*t^a)*t^(b-1)` for `0 <= re a < 1`, `0 < re b`.
The powers of positive real `t` use its real logarithm. This is Olver,
*Asymptotics and Special Functions*, Chapter 9, §4, pp. 332–333; its role as the
critical perturbed-Laplace coefficient is formalized in `PerturbedLaplace`.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- Faxen's integral on the positive real axis, with `t^a = exp(a*log(t))`.
The integral is absolutely convergent for `0 <= re a < 1` and `0 < re b`; outside
that parameter domain this definition uses Lean's totalized integral. Olver,
Chapter 9, §4, p. 332. -/
@[expose]
def faxenIntegral (a b y : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) + y * (t : ℂ) ^ a) * (t : ℂ) ^ (b - 1)

/-- The defining positive-axis integral of the Faxen function. -/
theorem faxenIntegral_def (a b y : ℂ) :
    faxenIntegral a b y =
      ∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) + y * (t : ℂ) ^ a) * (t : ℂ) ^ (b - 1) := rfl

/-- Faxén integrand on the positive ray with principal complex powers. -/
private def faxenIntegrand (a b y : ℂ) (t : ℝ) : ℂ :=
  exp (-(t : ℂ) + y * (t : ℂ) ^ a) * (t : ℂ) ^ (b - 1)

/-- Real majorant for the Faxén integrand on a parameter disk. -/
private def faxenMajorant (p q R t : ℝ) : ℝ := Real.exp (-t + R * t ^ p) * t ^ (q - 1)

/-- A sublinear power perturbation preserves exponential decay. -/
private theorem faxen_exponent_bound {p R : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ t > 0, -t + R * t ^ p ≤ C - t / 2 := by
  have htend : Tendsto (fun t : ℝ => R * t ^ (p - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_const_nhds (x := R)).mul (tendsto_rpow_neg_atTop (sub_pos.mpr hp'))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  let T := max 1 T₀
  have hT : 0 ≤ T := zero_le_one.trans (le_max_left 1 T₀)
  refine ⟨R * T ^ p, fun t ht => ?_⟩
  rcases le_or_gt t T with htT | htT
  · have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htT hp) hR
    linarith
  · have h := mul_lt_mul_of_pos_right (hT₀ t ((le_max_right 1 T₀).trans htT.le)) ht
    have hpow : t ^ p = t ^ (p - 1) * t := by
      calc
        t ^ p = t ^ (p - 1 + 1) := by rw [sub_add_cancel]
        _ = t ^ (p - 1) * t := by rw [Real.rpow_add ht, Real.rpow_one]
    rw [mul_assoc, ← hpow] at h
    linarith [mul_nonneg hR (Real.rpow_nonneg hT p)]

/-- Integrability of the majorant for a positive endpoint exponent parameter. -/
private theorem integrable_faxenMajorant {p q R : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hq : 0 < q) (hR : 0 ≤ R) :
    IntegrableOn (faxenMajorant p q R) (Ioi 0) := by
  obtain ⟨C, hC⟩ := faxen_exponent_bound hp hp' hR
  have hd := (integrableOn_rpow_mul_exp_neg_mul (r := q - 1) (s := 1 / 2)
    (by linarith) (by norm_num)).const_mul (Real.exp C)
  have hm : AEStronglyMeasurable (faxenMajorant p q R) (volume.restrict (Ioi 0)) := by
    unfold faxenMajorant
    fun_prop
  refine hd.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold faxenMajorant; positivity)]
  have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hC t ht))
    (Real.rpow_nonneg ht.le (q - 1))
  simpa only [faxenMajorant, sub_eq_add_neg, Real.exp_add, div_eq_mul_inv, mul_one, one_mul,
    mul_left_comm, mul_assoc, mul_comm] using he

/-- Almost everywhere strong measurability on the positive ray. -/
private theorem faxenIntegrand_measurable (a b y : ℂ) :
    AEStronglyMeasurable (faxenIntegrand a b y) (volume.restrict (Ioi 0)) := by
  have hc (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Ioi 0) :=
    fun t (ht : 0 < t) =>
      (Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')).continuousWithinAt
  have hh : ContinuousOn (fun t : ℝ => -(t : ℂ) + y * (t : ℂ) ^ a) (Ioi 0) :=
    continuous_ofReal.continuousOn.neg.add ((hc a).const_mul y)
  exact ((Complex.continuous_exp.comp_continuousOn hh).mul
    (hc (b - 1))).aestronglyMeasurable measurableSet_Ioi

/-- Bound the integrand by the majorant on a parameter disk. -/
private theorem norm_faxenIntegrand_le {a b y : ℂ} {R t : ℝ} (ht : 0 < t) (hR : ‖y‖ ≤ R) :
    ‖faxenIntegrand a b y t‖ ≤ faxenMajorant a.re b.re R t := by
  rw [faxenIntegrand, faxenMajorant, norm_mul, Complex.norm_exp,
    norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  rw [add_re, neg_re, ofReal_re]
  apply add_le_add_right
  calc
    (y * (t : ℂ) ^ a).re ≤ ‖y * (t : ℂ) ^ a‖ := Complex.re_le_norm _
    _ = ‖y‖ * t ^ a.re := by rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    _ ≤ R * t ^ a.re := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg ht.le _)

/-- Absolute convergence of Faxen's integral throughout its source parameter domain.
Olver, Chapter 9, §4, p. 332. -/
theorem integrableOn_faxenIntegral {a b : ℂ} (ha : 0 ≤ a.re) (ha' : a.re < 1)
    (hb : 0 < b.re) (y : ℂ) :
    IntegrableOn (fun t : ℝ =>
      exp (-(t : ℂ) + y * (t : ℂ) ^ a) * (t : ℂ) ^ (b - 1)) (Ioi 0) := by
  refine (integrable_faxenMajorant ha ha' hb (norm_nonneg y)).mono'
    (faxenIntegrand_measurable a b y) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact norm_faxenIntegrand_le ht le_rfl

/-- Faxen's integral is entire in `y`. Olver, Chapter 9, §4, p. 332. -/
theorem analyticOnNhd_faxenIntegral {a b : ℂ} (ha : 0 ≤ a.re) (ha' : a.re < 1)
    (hb : 0 < b.re) : AnalyticOnNhd ℂ (faxenIntegral a b) univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  intro y
  let R := ‖y‖ + 1
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) zero_le_one
  have hba : 0 < (b + a).re := by rw [add_re]; linarith
  have hdom := integrable_faxenMajorant ha ha' hba hR
  have hint := integrableOn_faxenIntegral ha ha' hb y
  let s := Metric.ball y 1
  have hs : s ∈ 𝓝 y := Metric.ball_mem_nhds _ one_pos
  have hy : ∀ z ∈ s, ‖z‖ ≤ R := by
    intro z hz
    have hz' : ‖z - y‖ < 1 := by simpa only [s, Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (z - y) y
      _ ≤ R := by dsimp only [R]; linarith
  have hbnd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ s,
      ‖faxenIntegrand a (b + a) z t‖ ≤ faxenMajorant a.re (b + a).re R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact fun z hz => norm_faxenIntegrand_le ht (hy z hz)
  have hder : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ s,
      HasDerivAt (fun z => faxenIntegrand a b z t) (faxenIntegrand a (b + a) z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro z _
    unfold faxenIntegrand
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have h := (((hasDerivAt_id z).mul_const ((t : ℂ) ^ a)).const_add (-(t : ℂ))).cexp.mul_const
      ((t : ℂ) ^ (b - 1))
    apply h.congr_deriv
    rw [show b + a - 1 = a + (b - 1) by ring, cpow_add _ _ ht0]
    simp only [id_eq, one_mul]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall (faxenIntegrand_measurable a b)) hint
    (faxenIntegrand_measurable a (b + a) y) hbnd hdom hder).2.differentiableAt

/-- The Taylor coefficients of Faxen's integral are Gamma values obtained by
integrating the exponential series. Olver, Chapter 9, §4, p. 332. -/
theorem hasSum_faxenIntegral {a b : ℂ} (ha : 0 ≤ a.re) (ha' : a.re < 1)
    (hb : 0 < b.re) (y : ℂ) :
    HasSum (fun n : ℕ => Gamma (b + a * n) * y ^ n / n.factorial)
      (faxenIntegral a b y) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) (t : ℝ) : ℂ :=
    (y * (t : ℂ) ^ a) ^ n / n.factorial * (exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1))
  let bound (n : ℕ) (t : ℝ) : ℝ :=
    (‖y‖ * t ^ a.re) ^ n / n.factorial * (Real.exp (-t) * t ^ (b.re - 1))
  have hterm (n : ℕ) {t : ℝ} (ht : 0 < t) :
      F n t = y ^ n / n.factorial * faxenIntegrand a (b + a * n) 0 t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    simp only [F, faxenIntegrand, zero_mul, add_zero, mul_pow]
    rw [show b + a * n - 1 = ((n : ℂ) * a) + (b - 1) by ring_nf,
      cpow_add _ _ ht0, cpow_nat_mul]
    ring_nf
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((faxenIntegrand_measurable a (b + a * n) 0).const_mul (y ^ n / n.factorial)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => (hterm n ht).symm)
  have hbound (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ bound n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [F, bound, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp,
      norm_cpow_eq_rpow_re_of_pos ht, neg_re, ofReal_re, sub_re, one_re]
    exact le_rfl
  have hsum (t : ℝ) : HasSum (fun n => bound n t) (faxenMajorant a.re b.re ‖y‖ t) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (‖y‖ * t ^ a.re)).mul_right
      (Real.exp (-t) * t ^ (b.re - 1))
    rw [← Real.exp_eq_exp_ℝ, ← mul_assoc, ← Real.exp_add, add_comm (‖y‖ * t ^ a.re)] at h
    exact h
  have hdom : Integrable (fun t => ∑' n, bound n t) μ :=
    (integrable_faxenMajorant ha ha' hb (norm_nonneg y)).congr
      (Eventually.of_forall fun t => (hsum t).tsum_eq.symm)
  have hsumF : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (faxenIntegrand a b y t) := by
    exact Eventually.of_forall fun t => by
      have h := (NormedSpace.expSeries_div_hasSum_exp (y * (t : ℂ) ^ a)).mul_right
        (exp (-(t : ℂ)) * (t : ℂ) ^ (b - 1))
      rw [← Complex.exp_eq_exp_ℂ, ← mul_assoc, ← Complex.exp_add, add_comm (y * (t : ℂ) ^ a)] at h
      exact h
  have h := hasSum_integral_of_dominated_convergence bound hmeas hbound
    (Eventually.of_forall fun t => (hsum t).summable) hdom hsumF
  refine h.congr_fun fun n => ?_
  have hpos : 0 < (b + a * n).re := by
    rw [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg ha n.cast_nonneg)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => hterm n ht), integral_const_mul,
    Complex.Gamma_eq_integral hpos, Complex.GammaIntegral]
  simp only [faxenIntegrand, zero_mul, add_zero, ofReal_exp, ofReal_neg]
  ring_nf

/-- Power substitution for equal positive reciprocal parameters. -/
private theorem faxenIntegral_inv_inv {p : ℝ} (hp : 0 < p) (y : ℂ) :
    faxenIntegral ((p : ℂ)⁻¹) ((p : ℂ)⁻¹) y =
      (p : ℂ) * ∫ t in Ioi (0 : ℝ), exp (-((t ^ p : ℝ) : ℂ) + y * t) := by
  rw [faxenIntegral_def, ← integral_comp_rpow_Ioi_of_pos hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hpow (r : ℝ) : ((t ^ p : ℝ) : ℂ) ^ (r : ℂ) = ((t ^ (p * r) : ℝ) : ℂ) := by
    rw [← ofReal_cpow (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  have h₁ : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h₂ : p * (p⁻¹ - 1) = 1 - p := by rw [mul_sub, h₁, mul_one]
  rw [← ofReal_inv, ← ofReal_one, ← ofReal_sub, hpow, hpow, h₁, h₂, Real.rpow_one]
  rw [Algebra.smul_def]
  change ((p * t ^ (p - 1) : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_mul]
  calc
    _ = (p : ℂ) * exp (-((t ^ p : ℝ) : ℂ) + y * t) *
        (((t ^ (p - 1) * t ^ (1 - p) : ℝ) : ℂ)) := by push_cast; ring_nf
    _ = _ := by
      rw [← Real.rpow_add ht, show p - 1 + (1 - p) = 0 by ring_nf,
        Real.rpow_zero, ofReal_one, mul_one]

/-- Half-line integrability of a Gaussian with a complex linear perturbation. -/
private theorem integrableOn_gaussian_half_line (y : ℂ) :
    IntegrableOn (fun t : ℝ => exp (-(t : ℂ) ^ 2 + y * t)) (Ioi 0) := by
  have h := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
    (s := Ioi (0 : ℝ))
  refine (h.const_mul (Real.exp (y.re ^ 2 / 2))).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun t => ?_
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [add_re, neg_re, pow_two, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  nlinarith [sq_nonneg (t - y.re)]

/-- At `a=b=1/2` Faxen's function is an error-function expression, with the
normalization continued from the positive real axis. Olver, Chapter 9, §4, p. 332. -/
theorem faxenIntegral_half_half (y : ℂ) :
    faxenIntegral (1 / 2) (1 / 2) y =
      Real.sqrt Real.pi * exp (y ^ 2 / 4) * (1 + DLMF.Confluent.erf (y / 2)) := by
  have hf := faxenIntegral_inv_inv (p := 2) (by norm_num) y
  simp only [ofReal_ofNat, ← one_div, Real.rpow_two, ofReal_pow] at hf
  rw [hf]
  have hexp (t : ℝ) : -(t : ℂ) ^ 2 + y * t = y ^ 2 / 4 - (-y / 2 + t) ^ 2 := by ring_nf
  have hshift (t : ℝ) : exp (-(-y / 2 + t) ^ 2) =
      exp (-(y ^ 2 / 4)) * exp (-(t : ℂ) ^ 2 + y * t) := by
    rw [← exp_add]
    congr 1
    ring_nf
  have hi : IntegrableOn (fun t : ℝ => exp (-(-y / 2 + t) ^ 2)) (Ioi 0) := by
    simpa only [IntegrableOn, hshift] using
      (integrableOn_gaussian_half_line y).const_mul (exp (-(y ^ 2 / 4)))
  have he := DLMF.Confluent.erfc_horizontal_integral (-y / 2)
  have heq : (∫ t in Ioi (0 : ℝ), exp (-(-y / 2 + t) ^ 2)) =
      (Real.sqrt Real.pi : ℂ) / 2 * DLMF.Confluent.erfc (-y / 2) :=
    tendsto_nhds_unique (DLMF.Core.hasIntegralAtTop_of_integrableOn hi).tendsto he.tendsto
  simp_rw [hexp, sub_eq_add_neg, exp_add]
  rw [integral_const_mul, heq, DLMF.Confluent.erfc_def,
    show -y / 2 = -(y / 2) by ring_nf, DLMF.Confluent.erf_neg]
  ring_nf

/-- At `a = b = 1/3` Faxen's function is Scorer's `Hi`:
`Fi(1/3, 1/3; y) = 3^{2/3} π Hi(3^{-1/3} y)` for every complex `y`. The substitutions
`t = u³` and `u = 3^{-1/3} s` turn the defining integral into `3 · 3^{-1/3}` times Scorer's
integral `Hi(x) = π⁻¹ ∫₀^∞ exp(-s³/3 + x s) ds`; at `y = 0` both sides equal `Γ(1/3)`.
Olver, Chapter 9, §4, p. 332. -/
theorem faxenIntegral_third_third (y : ℂ) :
    faxenIntegral (1 / 3) (1 / 3) y =
      (Real.rpow 3 (2 / 3) : ℝ) * Real.pi *
        DLMF.Airy.scorerHi ((Real.rpow 3 (-(1 / 3)) : ℝ) * y) := by
  let ρ := (3 : ℝ) ^ (-(1 / 3) : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ3 : ρ ^ 3 = (1 / 3 : ℝ) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (-(1 / 3) : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hρmul : 3 * ρ = Real.rpow 3 (2 / 3) := by
    calc
      3 * ρ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [Real.rpow_one]
      _ = (3 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add (by norm_num), show (1 : ℝ) + -(1 / 3) = 2 / 3 by norm_num]
  have hf := faxenIntegral_inv_inv (p := 3) (by norm_num) y
  simp only [ofReal_ofNat, ← one_div, Real.rpow_ofNat, ofReal_pow] at hf
  let g (t : ℝ) : ℂ := exp (-(t : ℂ) ^ 3 + y * t)
  have hc : (fun t : ℝ => g (ρ * t)) = fun t : ℝ =>
      exp (-(t : ℂ) ^ 3 / 3 + ((ρ : ℂ) * y) * t) := by
    funext t
    dsimp only [g]
    rw [ofReal_mul, mul_pow, ← ofReal_pow, hρ3, ofReal_div, ofReal_one, ofReal_ofNat]
    congr 1
    ring_nf
  have he := integral_comp_mul_left_Ioi' g 0 hρ
  rw [mul_zero, hc, Algebra.smul_def] at he
  change (ρ : ℂ) * _ = _ at he
  change _ = (Real.rpow 3 (2 / 3) : ℝ) * Real.pi * DLMF.Airy.scorerHi ((ρ : ℂ) * y)
  rw [hf, ← he, (DLMF.Airy.scorerHi_exp_integral ((ρ : ℂ) * y)).2, ← hρmul, ofReal_mul,
    ofReal_ofNat]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

end DLMF.AsymptoticApproximations
