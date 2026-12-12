/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.IncompleteGamma.Asymptotics.LargeArgumentRemainders
import DLMF.Core.LogarithmicLaplaceExpansion
public import DLMFMathlib.Analysis.Integral.RayLaplace
public import DLMF.Confluent.Basic.TricomiLogarithmic
import DLMF.Confluent.Asymptotics.LogarithmicSector
import DLMF.Confluent.IncompleteGamma
import DLMF.IncompleteGamma.Representations.LowerTrigonometric
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.SeriesRecurrences
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Laplace densities for the fixed-ratio incomplete Gamma expansions

The logarithmic integral for `Γ(sa, λa)` has phase `λ (exp t - 1) - s t`.
If `s < λ` and `0 < λ`, it is converted to a Laplace integral by this
phase. An analytic continuation of the density determines the sector of
Watson's expansion. The rational derivatives of the density give the
coefficient recurrence of DLMF 8.11.9.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set DLMF.Core
open scoped Real Topology Interval

namespace DLMF.Confluent.IncompleteGammaAsymptotics

/-- Rational derivatives of a fixed-ratio Laplace density with phase inverse `v`. -/
@[expose] def fixedRatioDerivative (ε : ℂ) (v : ℂ → ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  ε ^ n * (incGammaLambdaPolynomial n).eval (v u) / (ε * (1 - v u)) ^ (2 * n + 1)

/-- Differentiation raises the fixed-ratio kernel derivative index by one. -/
private theorem hasDerivAt_fixedRatioDerivative {ε : ℂ} {f : ℂ → ℂ} (n : ℕ) {u : ℂ}
    (hu : HasDerivAt f (f u / (ε * (1 - f u))) u) (hε : ε ≠ 0) (hv : f u ≠ 1) :
    HasDerivAt (fixedRatioDerivative ε f n) (fixedRatioDerivative ε f (n + 1) u) u := by
  let v := f u
  let p := incGammaLambdaPolynomial n
  let d := ε * (1 - v)
  have hd : d ≠ 0 := mul_ne_zero hε (sub_ne_zero.mpr hv.symm)
  have hp := ((Polynomial.hasDerivAt p v).comp u hu).const_mul (ε ^ n)
  have ha := ((hu.const_sub 1).const_mul ε).pow (2 * n + 1)
  have hquo := hp.div ha (pow_ne_zero _ hd)
  apply hquo.congr_deriv
  simp only [fixedRatioDerivative, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
    incGammaLambdaPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel, pow_add, Pi.pow_apply,
    Function.comp_apply, pow_one]
  change ((ε ^ n * (p.derivative.eval v * (v / d))) * (d ^ (2 * n) * d) -
      (ε ^ n * p.eval v) * ((2 * (n : ℂ) + 1) * d ^ (2 * n) * (ε * -(v / d)))) /
        (d ^ (2 * n) * d) ^ 2 =
        (ε ^ n * ε) * (v * (1 - v) * p.derivative.eval v +
          (2 * (n : ℂ) + 1) * v * p.eval v) / (d ^ (2 * n) * d * d ^ 2)
  field_simp [hd, pow_ne_zero _ hd]
  rw [show d = ε * (1 - v) from rfl]
  ring

/-- The order-zero rational derivative is the reciprocal of the phase Jacobian. -/
theorem fixedRatioDerivative_zero (ε : ℂ) (f : ℂ → ℂ) (u : ℂ) :
    fixedRatioDerivative ε f 0 u = 1 / (ε * (1 - f u)) := by
  simp [fixedRatioDerivative, incGammaLambdaPolynomial]

/-- Every derivative of the transformed phase density is its rational coefficient. -/
theorem iteratedDeriv_fixedRatioDerivative {ε : ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hε : ε ≠ 0) (hf₁ : ∀ u ∈ U, f u ≠ 1)
    (hf : ∀ u ∈ U, HasDerivAt f (f u / (ε * (1 - f u))) u) (n : ℕ) {u : ℂ} (hu : u ∈ U) :
    iteratedDeriv n (fixedRatioDerivative ε f 0) u = fixedRatioDerivative ε f n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
      have he : iteratedDeriv n (fixedRatioDerivative ε f 0) =ᶠ[𝓝 u]
          fixedRatioDerivative ε f n := by
        filter_upwards [hU.mem_nhds hu] with t ht
        exact ih ht
      rw [iteratedDeriv_succ, he.deriv_eq, (hasDerivAt_fixedRatioDerivative n (hf u hu) hε
        (hf₁ u hu)).deriv]

/-- The rational coefficient with index zero is analytic wherever the phase inverse
is holomorphic and avoids one. -/
theorem differentiableAt_fixedRatioDensity {ε : ℂ} {f : ℂ → ℂ}
    (hε : ε ≠ 0) {u : ℂ} (hf₁ : f u ≠ 1)
    (hf : HasDerivAt f (f u / (ε * (1 - f u))) u) :
    DifferentiableAt ℂ (fixedRatioDerivative ε f 0) u :=
  (hasDerivAt_fixedRatioDerivative 0 hf hε hf₁).differentiableAt

/-- A unit complex number can be close to the phase inverse only while the phase
variable is bounded. -/
theorem norm_inv_sub_le_of_large_phase {u v s : ℂ} {C : ℝ} (hs : ‖s‖ = 1)
    (hphase : ‖u‖ ≤ ‖v‖ + ‖log v‖ + C) (hR : 4 + π + C ≤ ‖u‖) :
    ‖1 / (v - s)‖ ≤ 2 := by
  have hsep : (1 / 2 : ℝ) ≤ ‖v - s‖ := by
    by_contra h
    have hlt : ‖v - s‖ < 1 / 2 := lt_of_not_ge h
    have hvup : ‖v‖ < 3 / 2 := by
      have hh := norm_add_le (v - s) s
      rw [sub_add_cancel, hs] at hh
      linarith
    have hvlo : 1 / 2 < ‖v‖ := by
      have hh := norm_sub_le v (v - s)
      rw [sub_sub_cancel, hs] at hh
      linarith
    have hvnorm : 0 < ‖v‖ := by positivity
    have hlog : |Real.log ‖v‖| ≤ 1 := by
      have h_inv : ‖v‖⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ hvnorm]
        linarith
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hvnorm)
      rw [Real.log_inv] at hl
      rw [abs_le]
      exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hvnorm]⟩
    have hlogv : ‖log v‖ ≤ 1 + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      exact add_le_add hlog (abs_arg_le_pi _)
    linarith
  have hnorm1 : 0 < ‖v - s‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hsep
  rw [norm_div, norm_one]
  exact (div_le_iff₀ hnorm1).2 (by linarith)

/-- The incomplete Gamma and Tricomi identity continued on the logarithmic plane. -/
theorem upperIncompleteGammaOnLog_eq_tricomi (a w : ℂ) :
    upperIncompleteGammaOnLog a w = exp (a * w - exp w) *
      kummerUContinuedOnLog 1 (a + 1) w := by
  let G := fun v : ℂ => exp (a * v - exp v) * kummerUContinuedOnLog 1 (a + 1) v
  have hU' : Differentiable ℂ (upperIncompleteGammaOnLog a) :=
    fun v => (hasDerivAt_upperIncompleteGammaOnLog a v).differentiableAt
  have hU : AnalyticOnNhd ℂ (upperIncompleteGammaOnLog a) univ :=
    hU'.differentiableOn.analyticOnNhd isOpen_univ
  have hG : AnalyticOnNhd ℂ G univ := by
    intro v _
    have h := (analyticAt_kummerUContinuedOnLog 1 (a + 1) v).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    exact (((analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_cexp).cexp).fun_mul h
  refine hU.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ (mem_univ (0 : ℂ)) ?_
    (mem_univ w)
  have hopen : IsOpen {v : ℂ | |v.im| < π} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds (by simpa using Real.pi_pos)] with v hv
  have hv' : |v.im| < π := hv
  have hl := (abs_lt.mp hv').1
  have hr := (abs_lt.mp hv').2.le
  dsimp only [G]
  rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma a hl hr,
    upperIncompleteGamma_eq_cpow_mul_kummerU a (exp_ne_zero v),
    kummerUContinuedOnLog_eq_principal _ _ hv', cpow_def_of_ne_zero (exp_ne_zero _),
    log_exp hl hr, sub_eq_add_neg, exp_add]
  ring

/-- The transformed phase density is normalized by its real Jacobian. -/
theorem fixedRatio_eq_rayLaplace_zero {s lam0 : ℝ} (hlam0 : 0 < lam0) (hs : s ≤ lam0)
    {q : ℂ → ℂ}
    (hq : ∀ t : ℝ, 0 < t →
      q (↑(lam0 * (Real.exp t - 1) - s * t) : ℂ) = 1 / ↑(lam0 * Real.exp t - s))
    (w : ℝ) :
    kummerUContinuedOnLog 1 (1 + (s : ℂ) * exp (w : ℂ)) ((w : ℂ) + Real.log lam0) =
      rayLaplace q 0 w := by
  let A := exp (w : ℂ)
  let v : ℂ := (w : ℂ) + Real.log lam0
  let E := exp ((s : ℂ) * A * v - (lam0 : ℂ) * A)
  let φ : ℝ → ℝ := fun t => lam0 * (Real.exp t - 1) - s * t
  have hφ (t : ℝ) : HasDerivAt φ (lam0 * Real.exp t - s) t := by
    simpa only [φ, id_eq, mul_one] using
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul lam0).fun_sub ((hasDerivAt_id t).const_mul s)
  have hCont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hPos (t : ℝ) (ht : 0 < t) : 0 < lam0 * Real.exp t - s := by
    have h := mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr ht) hlam0
    linarith
  have hMono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hCont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hφ t).deriv]
    exact hPos t ht
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hlam0)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have hquad := Real.quadratic_le_exp_of_nonneg ht0
    have hlin : 1 + 2 * t ≤ Real.exp t := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
    have hmul := mul_le_mul_of_nonneg_left hlin hlam0.le
    have hst := mul_le_mul_of_nonneg_right hs ht0
    dsimp [φ]
    linarith
  have hImg : φ '' Ioi (0 : ℝ) = Ioi 0 := by
    rw [hCont.continuousOn.image_Ioi_of_strictMonoOn hMono htop]
    simp [φ]
  have hray : rayLaplace q 0 w = ∫ t : ℝ in Ioi 0, exp (-A * (φ t : ℂ)) := by
    have hJ := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun t _ => (hφ t).hasDerivWithinAt) (hMono.injOn.mono Ioi_subset_Ici_self)
      (fun r : ℝ => exp (-(A * r)) * q r)
    rw [hImg] at hJ
    rw [rayLaplace_zero]
    exact hJ.trans (setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have hpos := hPos t ht
      have hden : (↑(lam0 * Real.exp t - s) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
      rw [abs_of_pos hpos, Complex.real_smul, show q ↑(φ t) = _ from hq t ht]
      rw [← mul_left_comm, mul_one_div_cancel hden, mul_one, neg_mul])
  have hv0 : v.im = 0 := by simp [v]
  have hleft : -π < v.im := by simp [hv0, Real.pi_pos]
  have hright : v.im ≤ π := by simp [hv0, Real.pi_pos.le]
  have he : exp v = A * lam0 := by
    have he' : exp (↑(Real.log lam0) : ℂ) = lam0 := by rw [← ofReal_exp, Real.exp_log hlam0]
    rw [show v = (w : ℂ) + Real.log lam0 from rfl, exp_add, he']
  have hRe : 0 < (exp v).re := by
    rw [he, show A = (Real.exp w : ℂ) by rw [ofReal_exp], ← ofReal_mul, ofReal_re]
    positivity
  have hG : upperIncompleteGammaOnLog ((s : ℂ) * A) v =
      E * ∫ t : ℝ in Ioi 0, exp (-A * (φ t : ℂ)) := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma _ hleft hright,
      upperIncompleteGamma_logarithmic_integral _ hRe, cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp hleft hright, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [E, φ]
    rw [← exp_add, ← exp_add, he]
    congr 1
    push_cast
    ring
  have hU : upperIncompleteGammaOnLog ((s : ℂ) * A) v =
      E * kummerUContinuedOnLog 1 (1 + (s : ℂ) * A) v := by
    rw [upperIncompleteGammaOnLog_eq_tricomi, he, add_comm ((s : ℂ) * A)]
    simp only [E, mul_comm A]
  change kummerUContinuedOnLog 1 (1 + (s : ℂ) * A) v = rayLaplace q 0 w
  apply mul_left_cancel₀ (exp_ne_zero ((s : ℂ) * A * v - (lam0 : ℂ) * A))
  calc
    _ = upperIncompleteGammaOnLog ((s : ℂ) * A) v := hU.symm
    _ = _ := by rw [hG, hray]

/-- The fixed-ratio expansion follows from analytic continuation and boundedness
of the transformed phase density. -/
theorem hasAsymptoticExpansion_upperIncompleteGamma_fixed_ratio {s lam0 β δ R K : ℝ}
    (hlam0 : 0 < lam0) (hs : s < lam0) (hβ : 0 < β) (hβπ : β ≤ π) (hδ : 0 < δ)
    {q : ℂ → ℂ} {A : ℕ → ℂ} (hA : ∀ n : ℕ, A n ≠ 0)
    (hq : ∀ t : ℝ, 0 < t →
      q (↑(lam0 * (Real.exp t - 1) - s * t) : ℂ) = 1 / ↑(lam0 * Real.exp t - s))
    (hDiff : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ, |θ| < β →
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)))
    (hAnalytic : AnalyticAt ℂ q 0) (hK : 0 ≤ K)
    (hFar : ∀ (r : ℝ), R ≤ r → ∀ θ : ℝ, |θ| < β → ‖q ((r : ℂ) * exp (θ * I))‖ ≤ K) :
    HasAsymptoticExpansion (logSector (π / 2 + β - δ))
      (fun (n : ℕ) (w : ℂ) =>
        exp (s * exp w * (w + Real.log lam0) - lam0 * exp w - (n + 1 : ℂ) * w) / A n)
      (fun n => A n * iteratedDeriv n q 0)
      (fun w : ℂ => upperIncompleteGammaOnLog (s * exp w) (w + Real.log lam0)) := by
  let G (w : ℂ) := kummerUContinuedOnLog 1 (1 + (s : ℂ) * exp w) (w + Real.log lam0)
  have hG (w : ℂ) : AnalyticAt ℂ G w :=
    (analyticAt_kummerUContinuedOnLog 1 (1 + (s : ℂ) * exp w) (w + Real.log lam0)).comp_of_eq
      (analyticAt_const.prod ((analyticAt_const.fun_add
        (analyticAt_const.fun_mul analyticAt_cexp)).prod (analyticAt_id.add analyticAt_const))) rfl
  have hexp := hasAsymptoticExpansion_logSector_of_rayLaplace hβ hβπ hδ hG
    (fixedRatio_eq_rayLaplace_zero hlam0 hs.le hq) hDiff hAnalytic hK hFar
  let E (w : ℂ) := exp (s * exp w * (w + Real.log lam0) - lam0 * exp w)
  refine ((hexp.smul_left E).smul_scale (κ := A)
    (ψ := fun n w => exp (s * exp w * (w + Real.log lam0) - lam0 * exp w - (n + 1 : ℂ) * w) / A n)
    (fun n => Eventually.of_forall fun w => ?_)).congr' (Eventually.of_forall fun w => ?_)
  · dsimp only [E]
    rw [mul_div_cancel₀ _ (hA n), ← exp_add]
    congr 1
    ring
  · dsimp only [E, G]
    rw [smul_eq_mul, upperIncompleteGammaOnLog_eq_tricomi,
      exp_add, show exp (↑(Real.log lam0) : ℂ) = lam0 by rw [← ofReal_exp, Real.exp_log hlam0],
      add_comm ((s : ℂ) * exp w), mul_comm (exp w) (lam0 : ℂ)]

end DLMF.Confluent.IncompleteGammaAsymptotics
