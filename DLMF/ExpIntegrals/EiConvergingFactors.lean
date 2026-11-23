/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic
public import DLMF.ExpIntegrals.Continuation
public import DLMF.Gamma.SaddleCoordinates
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.Asymptotics.Defs
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Complex.ExponentialParameter
import DLMF.ExpIntegrals.Representations
import DLMFMathlib.Analysis.Integral.CauchyBoundary
import DLMFMathlib.Analysis.Integral.HilbertKernel
import DLMFMathlib.Analysis.Integral.PrincipalValue
import DLMFMathlib.Analysis.Integral.PrincipalValueExcision
import DLMFMathlib.Analysis.Integral.GaussianPrincipalValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay
public import DLMF.IncompleteGamma.PrincipalValueMoments

/-!
# Ei converging factors and the pole-subtracted saddle algorithm

Olver, *Asymptotics and Special Functions*, Chapter 14, §4,
pp. 527–530, synopsis O-14.03. The actual inverse Gamma saddle coordinate
is reused. Its simple pole is subtracted before forming the even Gaussian moments,
and the complete normalization is expanded by a formal exponential.
The exact adjacent-index relation gives the differential equation. Analytic divided
differences remove the central pole, using the normalized inverse's second derivative
`2/3`. Mathlib's formal substitution API gives the initial normalization coefficient.
For positive Ei arguments and positive integer Gaussian parameters, change of
variables through the inverse saddle map gives an exact Gaussian integral.
The odd pole has zero integral on each symmetric cutoff; asymmetric principal
value stability and absolute integrability justify removal of the cutoff.
-/

public noncomputable section
open Complex Polynomial MeasureTheory Filter Set
open scoped Topology
open DLMF.Core
namespace DLMF.Confluent.EiConvergingFactor

/-- The omitted positive Ei term. Olver, Chapter 14, §4, pp. 527–530. -/
@[expose]
def omittedTerm (n : ℕ) (x : ℝ) : ℝ := n.factorial / x ^ (n + 1)

/-- The exact Ei remainder divided by its first omitted term, for x>0.
Olver, Chapter 14, §4, pp. 527–530. -/
@[expose]
def value (n : ℕ) (x : ℝ) : ℝ :=
  (Real.exp (-x) * Real.expIntegralEi x - ∑ s ∈ Finset.range n, omittedTerm s x) /
    omittedTerm n x

/-- The regularized amplitude of the signed Gaussian saddle coordinate.
Olver, Chapter 14, §4. The value at zero removes the -1/s pole. -/
@[expose]
def regularizedAmplitude (ζ s : ℝ) : ℝ :=
  if s = 0 then ζ - 1 / 3 else
    Real.exp (-ζ * (DLMF.Gamma.Real.gammaSaddleInverse s - 1)) *
      deriv DLMF.Gamma.Real.gammaSaddleInverse s /
        (1 - DLMF.Gamma.Real.gammaSaddleInverse s) + 1 / s

/-- Coefficients of the logarithm of the Gaussian/Stirling prefactor.
Olver, Chapter 14, §4. The zero constant is required for formal substitution. -/
@[expose]
def normalizationLogCoefficient (ζ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    (-1 : ℝ) ^ j * ζ ^ (j + 1) / (j + 1) +
      (-1 : ℝ) ^ (j + 1) * ζ ^ j / j - (bernoulli (j + 1) : ℝ) / (j * (j + 1))

/-- The reciprocal-Stirling normalization coefficients, by formal exponential.
Olver, Chapter 14, §4, pp. 527–530. -/
@[expose]
def normalizationCoefficient (ζ : ℝ) (j : ℕ) : ℝ :=
  PowerSeries.coeff j ((PowerSeries.exp ℝ).subst
    (PowerSeries.mk (normalizationLogCoefficient ζ)))

/-- The complete effective coefficient algorithm: pole-subtracted even saddle
moments convolved with the reciprocal-Stirling prefactor. Olver, Chapter 14, §4. -/
@[expose]
def coefficient (j : ℕ) (ζ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), normalizationCoefficient ζ (j - k) *
    iteratedDeriv (2 * k) (regularizedAmplitude ζ) 0 / ((2 : ℝ) ^ k * k.factorial)

/-- The defining positive omitted term. -/
theorem omittedTerm_def (n : ℕ) (x : ℝ) : omittedTerm n x = n.factorial / x ^ (n + 1) := rfl

/-- The exact defining Ei quotient. -/
theorem value_def (n : ℕ) (x : ℝ) : value n x =
    (Real.exp (-x) * Real.expIntegralEi x - ∑ s ∈ Finset.range n, omittedTerm s x) /
      omittedTerm n x := rfl

/-- The defining pole-subtracted amplitude. -/
theorem regularizedAmplitude_def (ζ s : ℝ) : regularizedAmplitude ζ s =
    if s = 0 then ζ - 1 / 3 else
      Real.exp (-ζ * (DLMF.Gamma.Real.gammaSaddleInverse s - 1)) *
        deriv DLMF.Gamma.Real.gammaSaddleInverse s /
          (1 - DLMF.Gamma.Real.gammaSaddleInverse s) + 1 / s := rfl

/-- The defining formal normalization logarithm. -/
theorem normalizationLogCoefficient_def (ζ : ℝ) (j : ℕ) :
    normalizationLogCoefficient ζ j = if j = 0 then 0 else
      (-1 : ℝ) ^ j * ζ ^ (j + 1) / (j + 1) +
        (-1 : ℝ) ^ (j + 1) * ζ ^ j / j - (bernoulli (j + 1) : ℝ) / (j * (j + 1)) := rfl

/-- The defining formal exponential coefficient. -/
theorem normalizationCoefficient_def (ζ : ℝ) (j : ℕ) : normalizationCoefficient ζ j =
    PowerSeries.coeff j ((PowerSeries.exp ℝ).subst
      (PowerSeries.mk (normalizationLogCoefficient ζ))) := rfl

/-- The defining finite Gaussian convolution. -/
theorem coefficient_def (j : ℕ) (ζ : ℝ) : coefficient j ζ =
    ∑ k ∈ Finset.range (j + 1), normalizationCoefficient ζ (j - k) *
      iteratedDeriv (2 * k) (regularizedAmplitude ζ) 0 / ((2 : ℝ) ^ k * k.factorial) := rfl

/-- The central formal normalization is one for every real parameter. -/
theorem normalizationCoefficient_zero (ζ : ℝ) : normalizationCoefficient ζ 0 = 1 := by
  rw [normalizationCoefficient_def, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : (PowerSeries.mk (normalizationLogCoefficient ζ)).constantCoeff = 0 := by
    simp only [PowerSeries.constantCoeff_mk, normalizationLogCoefficient_def, ↓reduceIte]
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0 (PowerSeries.exp ℝ)).trans
    (PowerSeries.constantCoeff_exp (A := ℝ))

/-- The exact upper-bank E1/Ei multiplier. Olver, Chapter 14, §4, pp. 527–530. -/
theorem upper_bank_multiplier {x : ℝ} (hx : 0 < x) :
    -(Real.exp (-x) : ℂ) * expIntE1OnLog ((Real.log x : ℂ) + I * Real.pi) =
      (Real.exp (-x) * Real.expIntegralEi x : ℝ) + I * Real.pi * Real.exp (-x) := by
  have he : ((Real.log x : ℂ) + I * Real.pi) =
      (Real.log x : ℂ) + (1 : ℝ) * Real.pi * I := by push_cast; ring
  rw [he, expIntE1OnLog_halfTurn _ (Or.inl rfl)]
  rw [← Complex.ofReal_exp, Real.exp_log hx]
  push_cast
  rw [expIntegralEi_eq_Ein hx]
  ring

/-- Multiplication by the omitted term recovers the unnormalized remainder. -/
theorem value_mul_omittedTerm (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    value n x * n.factorial / x ^ (n + 1) = Real.exp (-x) * Real.expIntegralEi x -
      ∑ k ∈ Finset.range n, omittedTerm k x := by
  rw [value_def, omittedTerm_def]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hf, hx]

/-- Natural-order indented moments are the negative Ei remainders. -/
theorem upperGammaIndentPV_nat_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    upperGammaIndentPV (n : ℂ) x =
      -((value n x * n.factorial / x ^ (n + 1) : ℝ) : ℂ) := by
  rw [value_mul_omittedTerm n hx.ne']
  induction n with
  | zero =>
    have h0 := upperIncompleteGamma_indented_integral_ofReal (a := 0) (ε := 1)
      (by norm_num) hx (Or.inl rfl)
    simp only [neg_zero, upperIncompleteGammaOnLog_zero, one_mul, mul_zero, exp_zero,
      add_zero, Gamma_one, div_one, ofReal_one] at h0
    have hb := upper_bank_multiplier hx
    simp only [expIntE1OnLog, mul_comm I (Real.pi : ℂ)] at hb
    rw [Complex.ofReal_log hx.le] at hb
    simp only [Nat.cast_zero, Finset.sum_range_zero, sub_zero]
    push_cast at hb ⊢
    rw [exp_neg] at h0 hb ⊢
    field_simp [exp_ne_zero] at h0 hb ⊢
    linear_combination -hb - h0
  | succ n ih =>
    rw [upperGammaIndentPV_nat_succ n hx, ih, Finset.sum_range_succ, omittedTerm_def]
    push_cast
    ring

/-- The exact principal-value remainder, with ordinary pole cancellation.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem hasPrincipalValueIoi_value (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasPrincipalValueIoi (fun t : ℝ =>
      ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)) 0 1
      ((value n x * n.factorial / x ^ (n + 1) : ℝ) : ℂ) := by
  let G : ℝ → ℂ := fun t => (t : ℂ) ^ (n : ℂ) * exp (-(x : ℂ) * t) / (t - 1)
  have hp : HasPrincipalValueIoi G 0 1 (upperGammaIndentPV n x) :=
    upperGammaIndentPV_converges (a := (n : ℂ)) (z := (x : ℂ))
      (by simp only [natCast_re];
          exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by simpa using hx)
  have hf : (fun t : ℝ => ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)) =
      fun t => -G t := by
    funext t
    dsimp only [G]
    rw [cpow_natCast]
    push_cast
    rw [show (1 : ℂ) - t = -((t : ℂ) - 1) by ring, div_neg]
    ring
  rw [hf]
  have ht (ε : ℝ) (hε : 0 < ε) :
      HasIntegralAtTop (fun t => -G t) (1 + ε) (-improperAtTop G (1 + ε)) := by
    have h := hp.2.2.1 ε hε
    refine ⟨fun _ hR => (h.intervalIntegrable hR).neg, ?_⟩
    simpa only [intervalIntegral.integral_neg] using h.tendsto.neg
  have hi (ε : ℝ) (hε : 0 < ε) :
      improperAtTop (fun t => -G t) (1 + ε) = -improperAtTop G (1 + ε) :=
    (ht ε hε).limUnder_eq
  refine ⟨hp.1, fun ε hε => (hp.2.1 ε hε).neg, fun ε hε => ?_, ?_⟩
  · rw [hi ε hε]
    exact ht ε hε
  · have h := hp.2.2.2.neg
    rw [upperGammaIndentPV_nat_eq n hx, neg_neg] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [intervalIntegral.integral_neg, hi ε hε]
    ring

/-- The exact adjacent-index relation. Olver, Chapter 14, §4, pp. 527–530. -/
theorem value_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (n + 1 : ℝ) * value (n + 1) x = x * value n x - x := by
  rw [value_def, value_def, Finset.sum_range_succ, omittedTerm_def, omittedTerm_def,
    Nat.factorial_succ]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hx.ne', hf, hn]
  ring

/-- Each fixed-index Ei converging factor is differentiable on the positive ray. -/
theorem hasDerivAt_value (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (value n) ((x - (x - n - 1) * value n x) / x) x := by
  induction n with
  | zero =>
    have he : value 0 = fun y : ℝ => y * (Real.exp (-y) * Real.expIntegralEi y) := by
      funext y
      rw [value_def, omittedTerm_def]
      simp only [Finset.sum_range_zero, sub_zero, Nat.factorial_zero, Nat.cast_one,
        Nat.zero_add, pow_one, one_div, div_inv_eq_mul]
      ring
    have hH := (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul
      (Real.hasDerivAt_expIntegralEi hx))
    have h := (hasDerivAt_id x).mul hH
    rw [he]
    simp only [Pi.mul_def, Function.comp_def, id_eq] at h
    apply h.congr_deriv
    simp only [Nat.cast_zero, sub_zero]
    rw [Real.exp_neg]
    field_simp [hx.ne', (Real.exp_pos x).ne']
    ring
  | succ n ih =>
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have he : value (n + 1) =ᶠ[𝓝 x] (fun y : ℝ =>
        (y * value n y - y) / (n + 1)) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      apply (eq_div_iff hn).mpr
      simpa only [mul_comm] using value_succ n hy
    have hd := (((hasDerivAt_id x).mul ih).sub (hasDerivAt_id x)).div_const (n + 1 : ℝ)
    simp only [Pi.mul_def, Pi.sub_def, id_eq] at hd
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    rw [he.self_of_nhds]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hx.ne', hn]
    ring

/-- The exact fixed-index Ei converging-factor differential equation.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem value_differential_equation (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * deriv (value n) x + (x - n - 1) * value n x = x := by
  rw [(hasDerivAt_value n hx).deriv]
  field_simp [hx.ne']
  ring

/-- The pole-subtracted saddle amplitude is the negative divided difference of
its analytic numerator, including the filled central value. -/
theorem regularizedAmplitude_eventuallyEq_neg_dslope (ζ : ℝ) :
    regularizedAmplitude ζ =ᶠ[𝓝 0] fun s =>
      -dslope (fun u : ℝ => Real.exp (-ζ * (DLMF.Gamma.Real.gammaSaddleInverse u - 1)) *
        deriv DLMF.Gamma.Real.gammaSaddleInverse u /
          dslope DLMF.Gamma.Real.gammaSaddleInverse 0 u) 0 s := by
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  let h := dslope g 0
  have ha : AnalyticAt ℝ g 0 := DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero
  have hh : AnalyticAt ℝ h 0 := ha.dslope 0
  have hg0 : g 0 = 1 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
  have hgd0 : deriv g 0 = 1 := DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_zero.deriv
  have hh0 : h 0 = 1 := by dsimp only [h]; rw [dslope_same, hgd0]
  have hgd2 : deriv (deriv g) 0 = 2 / 3 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, g] using
      DLMF.Gamma.Real.iteratedDeriv_two_gammaSaddleInverse_zero
  have hhd : deriv h 0 = 1 / 3 := by
    have he := ha.two_smul_deriv_dslope_same
    rw [DLMF.Gamma.Real.iteratedDeriv_two_gammaSaddleInverse_zero, smul_eq_mul] at he
    linear_combination (1 / 2 : ℝ) * he
  let τ : ℝ → ℝ := fun s => Real.exp (-ζ * (g s - 1))
  have hτ0 : τ 0 = 1 := by simp only [τ, hg0, sub_self, mul_zero, Real.exp_zero]
  have hτd : HasDerivAt τ (-ζ) 0 := by
    have hd := (((ha.differentiableAt.hasDerivAt.sub_const 1).const_mul (-ζ)).exp)
    simpa only [hg0, hgd0, sub_self, mul_zero, Real.exp_zero, mul_one, one_mul] using hd
  let B : ℝ → ℝ := fun s => τ s * deriv g s / h s
  have hB0 : B 0 = 1 := by dsimp only [B]; rw [hτ0, hgd0, hh0]; norm_num
  have hBd : deriv B 0 = -ζ + 1 / 3 := by
    have hd := (hτd.mul (ha.deriv.differentiableAt.hasDerivAt.congr_deriv hgd2)).div
      (hh.differentiableAt.hasDerivAt.congr_deriv hhd) (by rw [hh0]; norm_num)
    have he := hd.deriv
    simp only [Pi.div_def, Pi.mul_def] at he
    rw [hτ0, hgd0, hh0] at he
    dsimp only [B]
    rw [he]
    ring
  have he : regularizedAmplitude ζ =ᶠ[𝓝 0] (fun s => -dslope B 0 s) := by
    have hhn : h 0 ≠ 0 := by rw [hh0]; norm_num
    filter_upwards [hh.continuousAt.eventually_ne hhn] with s hs
    by_cases hs0 : s = 0
    · rw [hs0, regularizedAmplitude_def, dslope_same, hBd]
      norm_num
      ring
    · have hg : g s - 1 = s * h s := by
        simpa only [sub_zero, smul_eq_mul, hg0] using (sub_smul_dslope g 0 s).symm
      rw [regularizedAmplitude_def, ite_eq_right hs0, dslope_of_ne _ hs0,
        slope_def_field, hB0, sub_zero]
      dsimp only [B, τ]
      rw [show 1 - g s = -(g s - 1) by ring, hg]
      field_simp [hs0, hs]
      ring
  simpa only [B, τ, h, g] using he


/-- Every central derivative of the regularized saddle amplitude is polynomial
in its real shift parameter. -/
theorem exists_polynomial_iteratedDeriv_regularizedAmplitude (n : ℕ) :
    ∃ p : ℝ[X], ∀ ζ : ℝ, iteratedDeriv n (regularizedAmplitude ζ) 0 = p.eval ζ := by
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  let h := dslope g 0
  let L : ℝ → ℝ := fun u => -(g u - 1)
  let A : ℝ → ℝ := fun u => deriv g u / h u
  have ha : AnalyticAt ℝ g 0 := DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero
  have hg0 : g 0 = 1 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
  have hg' : deriv g 0 = 1 := DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_zero.deriv
  have hh : AnalyticAt ℝ h 0 := ha.dslope 0
  have hh0 : h 0 = 1 := by dsimp only [h]; rw [dslope_same, hg']
  have hL : AnalyticAt ℝ L 0 := (ha.sub analyticAt_const).neg
  have hA : AnalyticAt ℝ A 0 := ha.deriv.div hh (by rw [hh0]; norm_num)
  obtain ⟨P, _, hP⟩ := hL.exists_polynomial_iteratedDeriv_mul_of_hasDerivAt_self
    hA Real.hasDerivAt_exp (n + 1)
  refine ⟨-(C ((n + 1 : ℝ)⁻¹) * P), fun ζ => ?_⟩
  let B : ℝ → ℝ := fun u => Real.exp (ζ * L u) * A u
  have hB : AnalyticAt ℝ B 0 := (((analyticAt_const (v := ζ)).mul hL).rexp').mul hA
  have he : regularizedAmplitude ζ =ᶠ[𝓝 0] fun s => -dslope B 0 s := by
    simpa only [B, L, A, g, h, mul_neg, neg_mul, div_eq_mul_inv, mul_assoc] using
      regularizedAmplitude_eventuallyEq_neg_dslope ζ
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_neg]
  have hd := hB.succ_smul_iteratedDeriv_dslope_same n
  have hPζ : iteratedDeriv (n + 1) B 0 = P.eval ζ := by
    simpa only [B, L, hg0, sub_self, neg_zero, mul_zero, Real.exp_zero, mul_one] using hP ζ
  rw [nsmul_eq_mul, hPζ] at hd
  push_cast at hd
  simp only [eval_neg, eval_mul, eval_C]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]
  linear_combination -hd

/-- The subtracted saddle amplitude is analytic at its removable point.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem analyticAt_regularizedAmplitude_zero (ζ : ℝ) :
    AnalyticAt ℝ (regularizedAmplitude ζ) 0 := by
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  have ha : AnalyticAt ℝ g 0 := DLMF.Gamma.Real.analyticAt_gammaSaddleInverse_zero
  have hh : AnalyticAt ℝ (dslope g 0) 0 := ha.dslope 0
  have hh0 : dslope g 0 0 = 1 := by
    rw [dslope_same, DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_zero.deriv]
  have hB : AnalyticAt ℝ (fun u => Real.exp (-ζ * (g u - 1)) *
      deriv g u / dslope g 0 u) 0 := by
    apply AnalyticAt.div _ hh (by rw [hh0]; norm_num)
    fun_prop
  exact ((hB.dslope 0).neg).congr
    (regularizedAmplitude_eventuallyEq_neg_dslope ζ).symm

/-- The real Ei remainder kernel is absolutely integrable to the right of its pole,
for every nonnegative integer index and positive real argument. -/
theorem integrableOn_valueKernel_tail (n : ℕ) {x r : ℝ} (hx : 0 < x) (hr : 1 < r) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)) (Ioi r) := by
  have hbr : IntegrableOn (fun t : ℝ => Real.exp (-x * t) * t ^ n) (Ioi 0) := by
    convert TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hx using 1
    funext t
    rw [neg_mul]
    ring
  have hb : IntegrableOn (fun t : ℝ => ((Real.exp (-x * t) * t ^ n : ℝ) : ℂ)) (Ioi 0) :=
    hbr.ofReal
  have hi := integrableOn_Ioi_div_sub_add_mul_I (c := 1) hr
    (hb.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ r))) 0
  apply hi.neg.congr_fun _ measurableSet_Ioi
  intro t _
  simp only [Pi.neg_apply]
  push_cast
  simp only [zero_mul, add_zero]
  rw [show (1 : ℂ) - t = -((t : ℂ) - 1) by ring, div_neg]

/-- The pole-subtracted Ei saddle amplitude is real analytic on the whole real axis,
including its filled value at the saddle. -/
theorem analyticAt_regularizedAmplitude (ζ u : ℝ) : AnalyticAt ℝ (regularizedAmplitude ζ) u := by
  by_cases hu : u = 0
  · subst u
    exact analyticAt_regularizedAmplitude_zero ζ
  have hg := DLMF.Gamma.Real.analyticAt_gammaSaddleInverse u
  have hgu : 1 - DLMF.Gamma.Real.gammaSaddleInverse u ≠ 0 :=
    sub_ne_zero.mpr (DLMF.Gamma.Real.gammaSaddleInverse_ne_one hu).symm
  have ha : AnalyticAt ℝ (fun v => Real.exp (-ζ *
      (DLMF.Gamma.Real.gammaSaddleInverse v - 1)) *
      deriv DLMF.Gamma.Real.gammaSaddleInverse v /
      (1 - DLMF.Gamma.Real.gammaSaddleInverse v) + 1 / v) u := by
    have he : AnalyticAt ℝ (fun v => Real.exp (-ζ *
        (DLMF.Gamma.Real.gammaSaddleInverse v - 1))) u := by fun_prop
    exact ((he.mul hg.deriv).div (analyticAt_const.sub hg) hgu).add
      (analyticAt_const.div analyticAt_id hu)
  apply ha.congr
  filter_upwards [eventually_ne_nhds hu] with v hv
  simp only [regularizedAmplitude_def, hv, ↓reduceIte]

/-- Excision through the Gamma saddle inverse preserves the Ei remainder principal value.
The left and right excision widths have ratio tending to one. -/
theorem tendsto_valueKernel_gammaSaddle_excision (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ =>
      (∫ t in (0 : ℝ)..DLMF.Gamma.Real.gammaSaddleInverse (-ε),
        ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)) +
      ∫ t in Ioi (DLMF.Gamma.Real.gammaSaddleInverse ε),
        ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((value n x * n.factorial / x ^ (n + 1) : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun t => ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  let A : ℂ := -(Real.exp (-x) : ℂ)
  let L : ℂ := (∫ t in (0 : ℝ)..2, F t - A / (t - 1)) +
    A * Real.log ((2 - (1 : ℝ)) / (1 - 0)) + ∫ t in Ioi (2 : ℝ), F t
  have hreg : IntegrableOn (fun t : ℝ =>
      ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ) -
        (-(Real.exp (-x) : ℂ)) / ((t : ℂ) - 1)) (Icc 0 2) := by
    let k : ℝ → ℂ := fun t => -((Real.exp (-x * t) * t ^ n : ℝ) : ℂ)
    have hk : Continuous k := by fun_prop
    have hd : DifferentiableAt ℝ k 1 := by fun_prop
    have h := pv_integrableOn_sub_of_differentiableAt (a := 0) (b := 2) hk.integrableOn_Icc hd
    apply h.congr_fun _ measurableSet_Icc
    intro t _
    dsimp only [k]
    simp only [mul_one, one_pow, mul_one]
    push_cast
    rw [show (1 : ℂ) - t = -((t : ℂ) - 1) by ring, div_neg, neg_div]
  have ht := integrableOn_valueKernel_tail n hx (show (1 : ℝ) < 2 by norm_num)
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using hId.const_sub 1
  have hv : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using hId.const_add 1
  have hcut : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 - ε < 1 ∧ 1 < 1 + ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    constructor <;> linarith [mem_Ioi.mp hε]
  have hratio : Tendsto (fun ε : ℝ => (1 - (1 - ε)) / ((1 + ε) - 1))
      (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    field_simp [ne_of_gt hε]
    ring
  have hsym : Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..1 - ε, F t) +
      ∫ t in Ioi (1 + ε), F t) (𝓝[>] 0) (𝓝 L) :=
    MeasureTheory.pv_tendsto_intervalIntegral_add_Ioi_of_integrableOn_sub_of_tendsto_ratio
      A (by norm_num) (by norm_num) hreg ht hu hv hcut hratio
  have hpv := hasPrincipalValueIoi_value n hx
  have hsymValue : Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..1 - ε, F t) +
      ∫ t in Ioi (1 + ε), F t) (𝓝[>] 0)
      (𝓝 ((value n x * n.factorial / x ^ (n + 1) : ℝ) : ℂ)) := by
    apply hpv.2.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he : improperAtTop F (1 + ε) = ∫ t in Ioi (1 + ε), F t :=
      (intervalIntegral_tendsto_integral_Ioi (1 + ε)
        (integrableOn_valueKernel_tail n hx (by linarith [mem_Ioi.mp hε])) tendsto_id).limUnder_eq
    rw [he]
  have hL := tendsto_nhds_unique hsym hsymValue
  have hg0 : g 0 = 1 := (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2
  have hg : Continuous g := continuous_iff_continuousAt.mpr
    fun u => (DLMF.Gamma.Real.analyticAt_gammaSaddleInverse u).continuousAt
  have hgu : Tendsto (fun ε : ℝ => g (-ε)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => g (-ε)) (𝓝 0) (𝓝 1) := by
      simpa only [Function.comp_def, hg0, neg_zero] using (hg.comp continuous_neg).tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  have hgv : Tendsto (fun ε : ℝ => g ε) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto g (𝓝 0) (𝓝 1) := by simpa only [hg0] using hg.tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  have hgc : ∀ᶠ ε : ℝ in 𝓝[>] 0, g (-ε) < 1 ∧ 1 < g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    constructor
    · rw [← hg0]
      exact DLMF.Gamma.Real.strictMono_gammaSaddleInverse (by linarith [mem_Ioi.mp hε])
    · rw [← hg0]
      exact DLMF.Gamma.Real.strictMono_gammaSaddleInverse hε
  have hgr : Tendsto (fun ε : ℝ => (1 - g (-ε)) / (g ε - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [g, zero_sub, zero_add,
      (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2] using
      DLMF.Gamma.Real.hasDerivAt_gammaSaddleInverse_zero.tendsto_left_right_increment_ratio
        one_ne_zero
  have h : Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..g (-ε), F t) +
      ∫ t in Ioi (g ε), F t) (𝓝[>] 0) (𝓝 L) :=
    MeasureTheory.pv_tendsto_intervalIntegral_add_Ioi_of_integrableOn_sub_of_tendsto_ratio
      A (by norm_num) (by norm_num) hreg ht hgu hgv hgc hgr
  rw [hL] at h
  exact h

/-- Away from a symmetric saddle cutoff, the Ei remainder kernel has an integrable
pullback, whose integral equals the two integrals on either side of its pole. -/
theorem integrableOn_valueKernel_gammaSaddle_cut (n : ℕ) {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => deriv DLMF.Gamma.Real.gammaSaddleInverse u •
      ((Real.exp (-x * DLMF.Gamma.Real.gammaSaddleInverse u) *
        DLMF.Gamma.Real.gammaSaddleInverse u ^ n /
        (1 - DLMF.Gamma.Real.gammaSaddleInverse u) : ℝ) : ℂ))
      {u : ℝ | ε < |u|} ∧
    (∫ u in {u : ℝ | ε < |u|}, deriv DLMF.Gamma.Real.gammaSaddleInverse u •
      ((Real.exp (-x * DLMF.Gamma.Real.gammaSaddleInverse u) *
        DLMF.Gamma.Real.gammaSaddleInverse u ^ n /
        (1 - DLMF.Gamma.Real.gammaSaddleInverse u) : ℝ) : ℂ)) =
      (∫ t in (0 : ℝ)..DLMF.Gamma.Real.gammaSaddleInverse (-ε),
        ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)) +
      ∫ t in Ioi (DLMF.Gamma.Real.gammaSaddleInverse ε),
        ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ) := by
  let g := DLMF.Gamma.Real.gammaSaddleInverse
  let F : ℝ → ℂ := fun t => ((Real.exp (-x * t) * t ^ n / (1 - t) : ℝ) : ℂ)
  let S : Set ℝ := {u : ℝ | ε < |u|}
  have hf : StrictMono g := DLMF.Gamma.Real.strictMono_gammaSaddleInverse
  have hr : Set.range g = Ioi 0 := DLMF.Gamma.Real.range_gammaSaddleInverse
  have himl (a : ℝ) : g '' Iio a = Ioo 0 (g a) := by
    have he : g ⁻¹' Iio (g a) = Iio a := by ext u; exact hf.lt_iff_lt
    rw [← he, image_preimage_eq_inter_range, hr]
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
  have himr (a : ℝ) : g '' Ioi a = Ioi (g a) := by
    have he : g ⁻¹' Ioi (g a) = Ioi a := by ext u; exact hf.lt_iff_lt
    rw [← he, image_preimage_eq_inter_range, hr]
    exact inter_eq_left.mpr (Ioi_subset_Ioi (DLMF.Gamma.Real.gammaSaddleInverse_spec a).1.le)
  have hSl : S = Iio (-ε) ∪ Ioi ε := by
    ext u
    simp only [S, mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have him : g '' S = Ioo 0 (g (-ε)) ∪ Ioi (g ε) := by
    rw [hSl, image_union, himl, himr]
  have hgm : g (-ε) < 1 := by
    simpa only [g, (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2] using
      hf (show -ε < 0 by linarith)
  have hgp : 1 < g ε := by
    simpa only [g, (DLMF.Gamma.Real.gammaSaddleInverse_spec 0).2.2] using hf hε
  have hleft : IntegrableOn F (Ioo 0 (g (-ε))) := by
    apply ContinuousOn.integrableOn_Icc (a := 0) (b := g (-ε)) ?_
      |>.mono_set Ioo_subset_Icc_self
    dsimp only [F]
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    exact sub_ne_zero.mpr (by linarith [ht.2])
  have hright : IntegrableOn F (Ioi (g ε)) := integrableOn_valueKernel_tail n hx hgp
  have hsource : IntegrableOn F (g '' S) := by
    rw [him]
    exact hleft.union hright
  have hS : MeasurableSet S := by dsimp only [S]; measurability
  have hD (u : ℝ) (_ : u ∈ S) : HasDerivWithinAt g (deriv g u) S u :=
    (DLMF.Gamma.Real.analyticAt_gammaSaddleInverse u).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hmono : MonotoneOn g S := fun _ _ _ _ huv => hf.monotone huv
  have hInt := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hS hD hmono F
  refine ⟨hInt.mp hsource, ?_⟩
  have hJac := integral_image_eq_integral_deriv_smul_of_monotoneOn hS hD hmono F
  have hdis : Disjoint (Ioo 0 (g (-ε))) (Ioi (g ε)) := by
    apply disjoint_left.mpr
    intro t ht ht'
    linarith [ht.2, mem_Ioi.mp ht']
  rw [← hJac, him, setIntegral_union hdis measurableSet_Ioi hleft hright,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (DLMF.Gamma.Real.gammaSaddleInverse_spec (-ε)).1.le]

/-- Multiplication by the saddle exponential expresses the pulled-back Ei kernel as
the regularized Gaussian amplitude minus its odd Gaussian pole, away from the saddle. -/
theorem exp_mul_valueKernel_gammaSaddle_eq (n : ℕ) (ζ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    (Real.exp ((n : ℝ) + ζ) : ℂ) *
      (deriv DLMF.Gamma.Real.gammaSaddleInverse u •
        ((Real.exp (-((n : ℝ) + ζ) * DLMF.Gamma.Real.gammaSaddleInverse u) *
          DLMF.Gamma.Real.gammaSaddleInverse u ^ n /
          (1 - DLMF.Gamma.Real.gammaSaddleInverse u) : ℝ) : ℂ)) =
      ((Real.exp (-(n : ℝ) * u ^ 2 / 2) * regularizedAmplitude ζ u : ℝ) : ℂ) -
        ((Real.exp (-(n : ℝ) * u ^ 2 / 2) / u : ℝ) : ℂ) := by
  let t := DLMF.Gamma.Real.gammaSaddleInverse u
  let d := deriv DLMF.Gamma.Real.gammaSaddleInverse u
  have ht : 0 < t := (DLMF.Gamma.Real.gammaSaddleInverse_spec u).1
  have hs := DLMF.Gamma.Real.gammaSaddleCoordinate_sq ht
  rw [(DLMF.Gamma.Real.gammaSaddleInverse_spec u).2.1] at hs
  have hp : t - Real.log t - 1 = u ^ 2 / 2 := by linarith
  have he : Real.exp ((n : ℝ) + ζ) * Real.exp (-((n : ℝ) + ζ) * t) * t ^ n =
      Real.exp (-(n : ℝ) * u ^ 2 / 2) * Real.exp (-ζ * (t - 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    linear_combination -(n : ℝ) * hp
  have hr : Real.exp ((n : ℝ) + ζ) *
      (d * (Real.exp (-((n : ℝ) + ζ) * t) * t ^ n / (1 - t))) =
      Real.exp (-(n : ℝ) * u ^ 2 / 2) * regularizedAmplitude ζ u -
        Real.exp (-(n : ℝ) * u ^ 2 / 2) / u := by
    rw [regularizedAmplitude_def, ite_eq_right hu]
    change Real.exp ((n : ℝ) + ζ) *
      (d * (Real.exp (-((n : ℝ) + ζ) * t) * t ^ n / (1 - t))) =
      Real.exp (-(n : ℝ) * u ^ 2 / 2) *
        (Real.exp (-ζ * (t - 1)) * d / (1 - t) + 1 / u) -
      Real.exp (-(n : ℝ) * u ^ 2 / 2) / u
    linear_combination (d / (1 - t)) * he
  simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub] using
    congrArg Complex.ofReal hr

/-- The regularized Ei amplitude times its positive-parameter Gaussian is absolutely
integrable when the corresponding real Ei argument is positive. -/
theorem integrable_gaussian_mul_regularizedAmplitude {n : ℕ} (hn : 1 ≤ n) {ζ : ℝ} (hx : 0 < n + ζ) :
    Integrable (fun u : ℝ => ((Real.exp (-(n : ℝ) * u ^ 2 / 2) *
      regularizedAmplitude ζ u : ℝ) : ℂ)) := by
  have hn0 : (0 : ℝ) < n / 2 := by
    have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_pos h (by norm_num)
  have hGaussian (u : ℝ) : -(n : ℝ) * u ^ 2 / 2 = -((n : ℝ) / 2) * u ^ 2 := by ring
  let H : ℝ → ℂ := fun u => ((Real.exp (-(n : ℝ) * u ^ 2 / 2) *
    regularizedAmplitude ζ u : ℝ) : ℂ)
  let G : ℝ → ℂ := fun u => ((Real.exp (-(n : ℝ) * u ^ 2 / 2) / u : ℝ) : ℂ)
  let K : ℝ → ℂ := fun u => deriv DLMF.Gamma.Real.gammaSaddleInverse u •
    ((Real.exp (-((n : ℝ) + ζ) * DLMF.Gamma.Real.gammaSaddleInverse u) *
      DLMF.Gamma.Real.gammaSaddleInverse u ^ n /
      (1 - DLMF.Gamma.Real.gammaSaddleInverse u) : ℝ) : ℂ)
  have hK : IntegrableOn K {u : ℝ | (1 : ℝ) < |u|} :=
    (integrableOn_valueKernel_gammaSaddle_cut n hx (by norm_num : (0 : ℝ) < 1)).1
  have hG : IntegrableOn G {u : ℝ | (1 : ℝ) < |u|} :=
    by
      convert MeasureTheory.integrableOn_gaussian_div_cut (K := ℂ) hn0
        (by norm_num : (0 : ℝ) < 1) using 1
      funext u
      simp only [G, hGaussian, Complex.ofReal_div]
      rfl
  have hH : IntegrableOn H {u : ℝ | (1 : ℝ) < |u|} := by
    have hi : IntegrableOn (fun u => (Real.exp ((n : ℝ) + ζ) : ℂ) * K u + G u)
        {u : ℝ | (1 : ℝ) < |u|} :=
      (hK.const_mul (Real.exp ((n : ℝ) + ζ) : ℂ)).add hG
    apply hi.congr_fun _ (by measurability)
    intro u hu
    have hu0 : u ≠ 0 := by
      intro he
      simp only [mem_ofPred_eq, he, abs_zero] at hu
      exact (by norm_num : ¬(1 : ℝ) < 0) hu
    have h := exp_mul_valueKernel_gammaSaddle_eq n ζ hu0
    change (Real.exp ((n : ℝ) + ζ) : ℂ) * K u + G u = H u
    change (Real.exp ((n : ℝ) + ζ) : ℂ) * K u = H u - G u at h
    rw [h, sub_add_cancel]
  have hHC : Continuous H := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.mul (by fun_prop)
    exact continuous_iff_continuousAt.mpr fun u =>
      (analyticAt_regularizedAmplitude ζ u).continuousAt
  have he : {u : ℝ | (1 : ℝ) < |u|} ∪ Icc (-1) 1 = univ := by
    ext u
    simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_univ, iff_true]
    by_cases h : (1 : ℝ) < |u|
    · exact Or.inl h
    · exact Or.inr (abs_le.mp (le_of_not_gt h))
  have h := hH.union (hHC.integrableOn_Icc (a := -1) (b := 1))
  rw [he, integrableOn_univ] at h
  exact h

/-- The exact Gaussian saddle representation after subtracting the odd pole.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem value_eq_gaussian_integral {n : ℕ} (hn : 1 ≤ n) {ζ : ℝ} (hx : 0 < n + ζ) :
    value n (n + ζ) = Real.exp (-(n + ζ)) * (n + ζ) ^ (n + 1) / n.factorial *
      ∫ s : ℝ, Real.exp (-(n : ℝ) * s ^ 2 / 2) * regularizedAmplitude ζ s := by
  have hn0 : (0 : ℝ) < n / 2 := by
    have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_pos h (by norm_num)
  have hGaussian (u : ℝ) : -(n : ℝ) * u ^ 2 / 2 = -((n : ℝ) / 2) * u ^ 2 := by ring
  let H : ℝ → ℂ := fun u => ((Real.exp (-(n : ℝ) * u ^ 2 / 2) *
    regularizedAmplitude ζ u : ℝ) : ℂ)
  let G : ℝ → ℂ := fun u => ((Real.exp (-(n : ℝ) * u ^ 2 / 2) / u : ℝ) : ℂ)
  let K : ℝ → ℂ := fun u => deriv DLMF.Gamma.Real.gammaSaddleInverse u •
    ((Real.exp (-((n : ℝ) + ζ) * DLMF.Gamma.Real.gammaSaddleInverse u) *
      DLMF.Gamma.Real.gammaSaddleInverse u ^ n /
      (1 - DLMF.Gamma.Real.gammaSaddleInverse u) : ℝ) : ℂ)
  let T : ℝ → ℂ := fun ε =>
    (∫ t in (0 : ℝ)..DLMF.Gamma.Real.gammaSaddleInverse (-ε),
      ((Real.exp (-((n : ℝ) + ζ) * t) * t ^ n / (1 - t) : ℝ) : ℂ)) +
    ∫ t in Ioi (DLMF.Gamma.Real.gammaSaddleInverse ε),
      ((Real.exp (-((n : ℝ) + ζ) * t) * t ^ n / (1 - t) : ℝ) : ℂ)
  have hH : Integrable H := integrable_gaussian_mul_regularizedAmplitude hn hx
  have hcut {ε : ℝ} (hε : 0 < ε) :
      (Real.exp ((n : ℝ) + ζ) : ℂ) * T ε = ∫ u in {u : ℝ | ε < |u|}, H u := by
    have hG : IntegrableOn G {u : ℝ | ε < |u|} := by
      convert MeasureTheory.integrableOn_gaussian_div_cut (K := ℂ) hn0 hε using 1
      funext u
      simp only [G, hGaussian, Complex.ofReal_div]
      rfl
    have hG0 : (∫ u in {u : ℝ | ε < |u|}, G u) = 0 := by
      convert MeasureTheory.integral_gaussian_div_cut (K := ℂ) hn0 hε using 1
      congr 1
      funext u
      simp only [G, hGaussian, Complex.ofReal_div]
      rfl
    have hJac : (∫ u in {u : ℝ | ε < |u|}, K u) = T ε :=
      (integrableOn_valueKernel_gammaSaddle_cut n hx hε).2
    rw [← hJac, ← integral_const_mul]
    have he : (∫ u in {u : ℝ | ε < |u|}, (Real.exp ((n : ℝ) + ζ) : ℂ) * K u) =
        ∫ u in {u : ℝ | ε < |u|}, H u - G u := by
      apply setIntegral_congr_fun (by measurability)
      intro u hu
      exact exp_mul_valueKernel_gammaSaddle_eq n ζ (by
        intro h
        simp only [mem_ofPred_eq, h, abs_zero] at hu
        exact (not_lt_of_ge hε.le) hu)
    rw [he, integral_sub hH.integrableOn hG, hG0, sub_zero]
  have hlim : Tendsto (fun ε : ℝ => ∫ u in {u : ℝ | ε < |u|}, H u)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, H u)) := by
    have h := tendsto_setIntegral_diff_Icc_symm_of_integrableOn_sub
      (F := H) (S := univ) (a := -1) (b := 1) (c := 0) 0
      (by norm_num) (by norm_num) MeasurableSet.univ (subset_univ _)
      (by simpa using hH)
    have he (ε : ℝ) : univ \ Icc ((0 : ℝ) - ε) (0 + ε) = {u : ℝ | ε < |u|} := by
      ext u
      simp only [Set.mem_sdiff, mem_univ, true_and, zero_sub, zero_add, mem_Icc,
        not_and_or, not_le, mem_ofPred_eq, lt_abs]
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    simpa only [he, zero_div, indicator_zero, sub_zero, setIntegral_univ, zero_mul,
      add_zero] using h
  have hscaled : Tendsto (fun ε : ℝ => (Real.exp ((n : ℝ) + ζ) : ℂ) * T ε)
      (𝓝[>] 0) (𝓝 ((Real.exp ((n : ℝ) + ζ) : ℂ) *
        ((value n (n + ζ) * n.factorial / (n + ζ) ^ (n + 1) : ℝ) : ℂ))) :=
    (tendsto_valueKernel_gammaSaddle_excision n hx).const_mul _
  have heq : (Real.exp ((n : ℝ) + ζ) : ℂ) *
      ((value n (n + ζ) * n.factorial / (n + ζ) ^ (n + 1) : ℝ) : ℂ) = ∫ u : ℝ, H u := by
    apply tendsto_nhds_unique hscaled
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hcut hε).symm
  have hreal : Real.exp ((n : ℝ) + ζ) *
      (value n (n + ζ) * n.factorial / (n + ζ) ^ (n + 1)) =
      ∫ s : ℝ, Real.exp (-(n : ℝ) * s ^ 2 / 2) * regularizedAmplitude ζ s := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul]
    rw [← integral_complex_ofReal]
    exact heq
  have hxn : ((n : ℝ) + ζ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hx.ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Real.exp_neg]
  rw [← hreal]
  field_simp

/-- The initial polynomial is zeta-1/3. Olver, Chapter 14, §4, pp. 527–530. -/
theorem coefficient_zero (ζ : ℝ) : coefficient 0 ζ = ζ - 1 / 3 := by
  rw [coefficient_def]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
    normalizationCoefficient_zero, Nat.mul_zero, iteratedDeriv_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_mul,
    regularizedAmplitude_def, ↓reduceIte]

/-- Every coefficient of the formal normalization is polynomial in the real shift. -/
theorem exists_polynomial_normalizationCoefficient (j : ℕ) :
    ∃ p : ℝ[X], ∀ ζ : ℝ, normalizationCoefficient ζ j = p.eval ζ := by
  let H : ℕ → ℝ[X] := fun k => if k = 0 then 0 else
    C ((-1 : ℝ) ^ k / (k + 1)) * X ^ (k + 1) +
      C ((-1 : ℝ) ^ (k + 1) / k) * X ^ k -
        C ((bernoulli (k + 1) : ℝ) / (k * (k + 1)))
  let F : PowerSeries ℝ[X] := PowerSeries.mk H
  have hF0 : F.constantCoeff = 0 := by
    simp only [F, PowerSeries.constantCoeff_mk, H, ↓reduceIte]
  refine ⟨PowerSeries.coeff j ((PowerSeries.exp ℝ[X]).subst F), fun ζ => ?_⟩
  have hm : F.map (Polynomial.evalRingHom ζ) =
      PowerSeries.mk (normalizationLogCoefficient ζ) := by
    ext k
    simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Polynomial.coe_evalRingHom, normalizationLogCoefficient_def]
    dsimp only [H]
    split_ifs <;> simp only [eval_zero, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hm' : MvPowerSeries.map (Polynomial.evalRingHom ζ) F =
      PowerSeries.mk (normalizationLogCoefficient ζ) := hm
  have he := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0)
    (h := Polynomial.evalRingHom ζ) (PowerSeries.exp ℝ[X])
  rw [PowerSeries.map_exp, hm'] at he
  have he' : PowerSeries.map (Polynomial.evalRingHom ζ)
      ((PowerSeries.exp ℝ[X]).subst F) =
        (PowerSeries.exp ℝ).subst (PowerSeries.mk (normalizationLogCoefficient ζ)) := he
  have hc := congrArg (PowerSeries.coeff j) he'
  simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
    normalizationCoefficient_def] using hc.symm

/-- The saddle algorithm produces a polynomial at every order.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem exists_polynomial_coefficient (j : ℕ) :
    ∃ p : ℝ[X], ∀ ζ : ℝ, coefficient j ζ = p.eval ζ := by
  classical
  choose P hP using exists_polynomial_normalizationCoefficient
  choose Q hQ using exists_polynomial_iteratedDeriv_regularizedAmplitude
  refine ⟨∑ k ∈ Finset.range (j + 1), P (j - k) * Q (2 * k) *
    C (((2 : ℝ) ^ k * k.factorial)⁻¹), fun ζ => ?_⟩
  rw [coefficient_def]
  simp only [eval_finsetSum, eval_mul, eval_C, ← hP, ← hQ, div_eq_mul_inv]

/-- The full growing-index Ei expansion is uniform for bounded real zeta.
Olver, Chapter 14, §4, pp. 527–530. -/
theorem exists_uniform_growing_index_remainder_le {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ ζ ∈ Icc (-A) A, |value n (n + ζ) -
        ∑ s ∈ Finset.range N, coefficient s ζ / (n : ℝ) ^ s| ≤ M / (n : ℝ) ^ N := by
  sorry

end DLMF.Confluent.EiConvergingFactor
