/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.BellSaddle.ExactSaddle
import DLMF.Combinatorics.Bell.GeneratingFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Combinatorics.Stirling.ComplexGeneratingFunctions
import DLMF.Combinatorics.Stirling.DefinitionsAndSeries
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases

/-!
# Sharp relative error for the Bell coefficient at the exact saddle

Olver, *Asymptotics and Special Functions*, Chapter 9, §3, pp. 329–331.
-/

public noncomputable section

open Complex Filter Asymptotics Set Finset
open scoped ComplexConjugate Real Topology

namespace DLMF.Combinatorics.BellSaddle

-- The Bell coefficient is a Fourier coefficient on the circle through the exact saddle.
/-- Circular parametrization at the Bell saddle. -/
private def bellCircle (r θ : ℝ) : ℂ :=
  (r : ℂ) * cexp ((θ : ℂ) * I)

/-- Complex exponential along the saddle circle. -/
private def bellAngle (r θ : ℝ) : ℂ :=
  cexp (bellCircle r θ)

/-- Angular derivatives of the exponential along the circle through order four, zero thereafter. -/
private def bellAngleDerivative (r : ℝ) (k : ℕ) (θ : ℝ) : ℂ :=
  let w := bellCircle r θ
  let g := cexp w
  match k with
  | 0 => g
  | 1 => I * (g * w)
  | 2 => -(g * (w + w ^ 2))
  | 3 => -I * (g * (w + 3 * w ^ 2 + w ^ 3))
  | 4 => g * (w + 7 * w ^ 2 + 6 * w ^ 3 + w ^ 4)
  | _ => 0

/-- The angular velocity is the circle point times i. -/
private theorem hasDerivAt_bellCircle (r θ : ℝ) :
    HasDerivAt (bellCircle r) (I * bellCircle r θ) θ := by
  have h := ((ofRealCLM.hasDerivAt (x := θ)).mul_const I).cexp.const_mul (r : ℂ)
  convert h using 1
  · rfl
  · simp only [bellCircle, ofRealCLM_apply, ofReal_one, one_mul]
    ring

/-- Differentiation raises the angular derivative index. -/
private theorem hasDerivAt_bellAngleDerivative (r θ : ℝ) {k : ℕ} (hk : k < 4) :
    HasDerivAt (bellAngleDerivative r k) (bellAngleDerivative r (k + 1) θ) θ := by
  let w := bellCircle r θ
  let dw := I * w
  have hw : HasDerivAt (bellCircle r) dw θ := hasDerivAt_bellCircle r θ
  have hg := hw.cexp
  interval_cases k
  · refine hg.congr_deriv ?_
    simp [bellAngleDerivative, w, dw]
    ring
  · refine ((hg.mul hw).const_mul I).congr_deriv ?_
    simp [bellAngleDerivative, w, dw]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  · refine (hg.mul (hw.add (hw.pow 2))).neg.congr_deriv ?_
    simp [bellAngleDerivative, w, dw, Pi.add_apply, Pi.pow_apply]
    ring
  · have hpol := (hw.add ((hw.pow 2).const_mul 3)).add (hw.pow 3)
    refine ((hg.mul hpol).const_mul (-I)).congr_deriv ?_
    simp [bellAngleDerivative, w, dw, Pi.add_apply, Pi.pow_apply]
    ring_nf
    simp [Complex.I_sq]

/-- Recursive derivatives agree with iterated angular derivatives. -/
private theorem iteratedDeriv_bellAngle (r : ℝ) {k : ℕ} (hk : k ≤ 4) :
    iteratedDeriv k (bellAngle r) = bellAngleDerivative r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext θ
    exact (hasDerivAt_bellAngleDerivative r θ (by omega)).deriv

/-- The angular exponential is analytic. -/
private theorem contDiff_bellAngle (r : ℝ) : ContDiff ℝ ⊤ (bellAngle r) := by
  have h : ContDiff ℝ ⊤ (fun θ : ℝ => (θ : ℂ)) := ofRealCLM.contDiff
  have hI : ContDiff ℝ ⊤ (fun _ : ℝ => I) := contDiff_const
  have hr : ContDiff ℝ ⊤ (fun _ : ℝ => (r : ℂ)) := contDiff_const
  exact (hr.mul ((h.mul hI).cexp)).cexp

/-- The circle point has norm equal to the radius. -/
private theorem norm_bellCircle {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖bellCircle r θ‖ = r := by
  simp only [bellCircle, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_one]

/-- Exponential radius bound for the angular function. -/
private theorem norm_bellAngle_le {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖bellAngle r θ‖ ≤ Real.exp r := by
  rw [bellAngle, norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans_eq (norm_bellCircle hr θ)

/-- Complex natural numbers have norm equal to their real value. -/
private theorem complex_norm_nat (k : ℕ) : ‖(k : ℂ)‖ = k := Complex.norm_natCast k

/-- Uniform third derivative estimate on the circle. -/
private theorem norm_bellAngleDerivative_three {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) :
    ‖bellAngleDerivative r 3 θ‖ ≤ 5 * Real.exp r * r ^ 3 := by
  let w := bellCircle r θ
  have hW : ‖w‖ = r := norm_bellCircle (zero_le_one.trans hr) θ
  have hg : ‖cexp w‖ ≤ Real.exp r := norm_bellAngle_le (zero_le_one.trans hr) θ
  have h₁ : r ≤ r ^ 3 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 3 by decide)
  have h₂ : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by decide)
  let u := (3 : ℂ) * w ^ 2
  have hu : ‖u‖ = 3 * r ^ 2 := by
    simp only [u, norm_mul, norm_pow, hW, show ‖(3 : ℂ)‖ = 3 from complex_norm_nat 3]
  have hp : ‖(w + u) + w ^ 3‖ ≤ 5 * r ^ 3 := by
    calc
      ‖(w + u) + w ^ 3‖ ≤ ‖w + u‖ + ‖w ^ 3‖ := norm_add_le _ _
      _ ≤ (‖w‖ + ‖u‖) + ‖w ^ 3‖ := add_le_add (norm_add_le w u) (le_refl ‖w ^ 3‖)
      _ = r + 3 * r ^ 2 + r ^ 3 := by rw [hu, norm_pow, hW]
      _ ≤ _ := by linarith
  change ‖-I * (cexp w * ((w + u) + w ^ 3))‖ ≤ _
  rw [norm_mul, norm_neg, norm_I, one_mul, norm_mul]
  calc _ ≤ Real.exp r * (5 * r ^ 3) := by gcongr
    _ = _ := by ring

/-- Uniform fourth derivative estimate on the circle. -/
private theorem norm_bellAngleDerivative_four {r : ℝ} (hr : 1 ≤ r) (θ : ℝ) :
    ‖bellAngleDerivative r 4 θ‖ ≤ 15 * Real.exp r * r ^ 4 := by
  let w := bellCircle r θ
  have hW : ‖w‖ = r := norm_bellCircle (zero_le_one.trans hr) θ
  have hg : ‖cexp w‖ ≤ Real.exp r := norm_bellAngle_le (zero_le_one.trans hr) θ
  have h₁ : r ≤ r ^ 4 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 4 by decide)
  have h₂ : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by decide)
  have h₃ : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by decide)
  let u := (7 : ℂ) * w ^ 2
  let v := (6 : ℂ) * w ^ 3
  have hu : ‖u‖ = 7 * r ^ 2 := by
    simp only [u, norm_mul, norm_pow, hW, show ‖(7 : ℂ)‖ = 7 from complex_norm_nat 7]
  have hv : ‖v‖ = 6 * r ^ 3 := by
    simp only [v, norm_mul, norm_pow, hW, show ‖(6 : ℂ)‖ = 6 from complex_norm_nat 6]
  have hp : ‖((w + u) + v) + w ^ 4‖ ≤ 15 * r ^ 4 := by
    calc
      ‖((w + u) + v) + w ^ 4‖ ≤ ‖(w + u) + v‖ + ‖w ^ 4‖ := norm_add_le _ _
      _ ≤ (‖w + u‖ + ‖v‖) + ‖w ^ 4‖ :=
        add_le_add (norm_add_le (w + u) v) (le_refl ‖w ^ 4‖)
      _ ≤ (‖w‖ + ‖u‖ + ‖v‖) + ‖w ^ 4‖ :=
        add_le_add (add_le_add (norm_add_le w u) (le_refl ‖v‖)) (le_refl ‖w ^ 4‖)
      _ = r + 7 * r ^ 2 + 6 * r ^ 3 + r ^ 4 := by rw [hu, hv, norm_pow, hW]
      _ ≤ _ := by linarith
  change ‖cexp w * (((w + u) + v) + w ^ 4)‖ ≤ _
  rw [norm_mul]
  calc _ ≤ Real.exp r * (15 * r ^ 4) := by gcongr
    _ = _ := by ring

/-- Quadratic scale of the Bell saddle. -/
private def bellVariance (r : ℝ) : ℝ := Real.exp r * r * (r + 1)

/-- Centered phase of the Fourier integral. -/
private def bellPhase (r θ : ℝ) : ℂ :=
  bellAngle r θ - (Real.exp r : ℂ) - I * ((Real.exp r * r * θ : ℝ) : ℂ)

/-- Second-order Taylor estimate at the saddle. -/
private theorem taylor_bellAngle_two (r θ : ℝ) (hθ : 0 < θ) :
    taylorWithinEval (bellAngle r) 2 (Icc 0 θ) 0 θ =
      (Real.exp r : ℂ) + I * ((Real.exp r * r * θ : ℝ) : ℂ) -
        ((bellVariance r * θ ^ 2 / 2 : ℝ) : ℂ) := by
  have H (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k (bellAngle r) (Icc 0 θ) 0 = bellAngleDerivative r k 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ)
      ((contDiff_bellAngle r).contDiffAt.of_le le_top) (left_mem_Icc.mpr hθ.le),
      iteratedDeriv_bellAngle r hk]
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, H, bellAngleDerivative, bellCircle, bellVariance,
    ← Complex.ofReal_exp, Complex.real_smul]
  push_cast
  ring

/-- Third-order Taylor estimate at the saddle. -/
private theorem taylor_bellAngle_three (r θ : ℝ) (hθ : 0 < θ) :
    taylorWithinEval (bellAngle r) 3 (Icc 0 θ) 0 θ =
      taylorWithinEval (bellAngle r) 2 (Icc 0 θ) 0 θ -
        I * ((Real.exp r * (r + 3 * r ^ 2 + r ^ 3) * θ ^ 3 / 6 : ℝ) : ℂ) := by
  have H : iteratedDerivWithin 3 (bellAngle r) (Icc 0 θ) 0 = bellAngleDerivative r 3 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ)
      ((contDiff_bellAngle r).contDiffAt.of_le le_top) (left_mem_Icc.mpr hθ.le),
      iteratedDeriv_bellAngle r (by decide)]
  rw [taylorWithinEval_succ, H]
  norm_num [bellAngleDerivative, bellCircle, ← Complex.ofReal_exp, Complex.real_smul]
  push_cast
  ring

/-- Cubic estimate for the imaginary phase. -/
private theorem bellPhase_im_bound {r θ : ℝ} (hr : 1 ≤ r) (hθ : 0 ≤ θ) :
    |(bellPhase r θ).im| ≤ 5 * Real.exp r * r ^ 3 * θ ^ 3 := by
  rcases hθ.eq_or_lt with rfl | hθ
  · simp [bellPhase, bellAngle, bellCircle, ← Complex.ofReal_exp]
  have h := taylor_mean_remainder_bound
    (n := 2) (C := 5 * Real.exp r * r ^ 3)
    ((contDiff_bellAngle r).of_le le_top).contDiffOn (right_mem_Icc.mpr hθ.le)
    (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ)
        ((contDiff_bellAngle r).contDiffAt.of_le le_top) hy, iteratedDeriv_bellAngle r (by decide)]
      exact norm_bellAngleDerivative_three hr y)
  rw [taylor_bellAngle_two r θ hθ] at h
  have he : (bellPhase r θ).im =
      (bellAngle r θ - ((Real.exp r : ℂ) + I * ((Real.exp r * r * θ : ℝ) : ℂ) -
        ((bellVariance r * θ ^ 2 / 2 : ℝ) : ℂ))).im := by
    simp only [bellPhase, sub_im, add_im, ofReal_im, ofReal_re, mul_im, I_re, I_im,
      zero_mul, one_mul, zero_add, sub_zero]
  rw [he]
  refine (Complex.abs_im_le_norm _).trans (h.trans ?_)
  have H : 0 ≤ Real.exp r * r ^ 3 * θ ^ 3 := by positivity
  norm_num
  nlinarith

/-- Quartic estimate for the real phase after removing its quadratic term. -/
private theorem bellPhase_re_bound {r θ : ℝ} (hr : 1 ≤ r) (hθ : 0 ≤ θ) :
    |(bellPhase r θ).re + bellVariance r * θ ^ 2 / 2| ≤
      15 * Real.exp r * r ^ 4 * θ ^ 4 := by
  rcases hθ.eq_or_lt with rfl | hθ
  · simp [bellPhase, bellAngle, bellCircle, ← Complex.ofReal_exp]
  have h := taylor_mean_remainder_bound
    (n := 3) (C := 15 * Real.exp r * r ^ 4)
    ((contDiff_bellAngle r).of_le le_top).contDiffOn (right_mem_Icc.mpr hθ.le)
    (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hθ)
        ((contDiff_bellAngle r).contDiffAt.of_le le_top) hy, iteratedDeriv_bellAngle r (by decide)]
      exact norm_bellAngleDerivative_four hr y)
  rw [taylor_bellAngle_three r θ hθ, taylor_bellAngle_two r θ hθ] at h
  have he : (bellPhase r θ).re + bellVariance r * θ ^ 2 / 2 =
      (bellAngle r θ - ((Real.exp r : ℂ) + I * ((Real.exp r * r * θ : ℝ) : ℂ) -
        ((bellVariance r * θ ^ 2 / 2 : ℝ) : ℂ) -
        I * ((Real.exp r * (r + 3 * r ^ 2 + r ^ 3) * θ ^ 3 / 6 : ℝ) : ℂ))).re := by
    simp only [bellPhase, sub_re, add_re, ofReal_im, ofReal_re, mul_re, I_re, I_im,
      zero_mul, one_mul, add_zero, sub_zero]
    ring
  rw [he]
  refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
  have H : 0 ≤ Real.exp r * r ^ 4 * θ ^ 4 := by positivity
  norm_num
  nlinarith


/-- Real exponential generating series for Bell numbers. -/
private theorem hasSum_bellCoefficient_real (x : ℝ) :
    HasSum (fun n : ℕ => coefficient n * x ^ n) (Real.exp (Real.exp x)) := by
  convert (hasSum_bell_div_factorial x).mul_left (Real.exp 1) using 1
  · funext n
    rw [coefficient_def]
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

/-- Complex exponential generating series for Bell numbers. -/
private theorem hasSum_bellCoefficient_complex (z : ℂ) :
    HasSum (fun n : ℕ => (coefficient n : ℂ) * z ^ n) (cexp (cexp z)) := by
  let F (nm : ℕ × ℕ) := (nm.1.stirlingSecond nm.2 : ℂ) * z ^ nm.1 / nm.1.factorial
  have hs : Summable F := Summable.of_norm <| by
    refine ((hasSum_stirlingSecond_bivariate ‖z‖ 1).summable).congr fun nm => ?_
    simp only [F, norm_div, norm_mul, norm_pow, Complex.norm_natCast, one_pow, mul_one]
  have hs' : Summable (fun mn : ℕ × ℕ => F (mn.2, mn.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have hM := hs'.hasSum.prod_fiberwise (fun m => hasSum_stirlingSecond_complex m z)
  have he := NormedSpace.expSeries_div_hasSum_exp (cexp z - 1)
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hF : HasSum F (cexp (cexp z - 1)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp (hM.unique he ▸ hs'.hasSum)
  have hS : HasSum (fun n : ℕ => (Nat.bell n : ℂ) * z ^ n / n.factorial) (cexp (cexp z - 1)) := by
    refine hF.prod_fiberwise fun n => ?_
    have hC : (Nat.bell n : ℂ) * z ^ n / n.factorial =
        ∑ m ∈ range (n + 1), F (n, m) := by
      rw [bell_eq_sum_stirlingSecond, Nat.cast_sum, sum_mul, sum_div]
    rw [hC]
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    have hnm : n < m := by simp only [Finset.mem_range] at hm; omega
    simp [F, Nat.stirlingSecond_eq_zero_of_lt hnm]
  convert hS.mul_left (cexp 1) using 1
  · funext n
    rw [coefficient_def]
    push_cast
    ring
  · rw [← Complex.exp_add]
    congr 1
    ring

/-- Fourier orthogonality over one period. -/
private theorem integral_fourier_weight (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hc : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [ite_eq_right hk, integral_exp_mul_complex hc]
    have h1 : cexp (I * (k : ℂ) * (2 * (π : ℂ))) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]
      congr 1
      ring
    simp [h1]

/-- Fourier expansion of the centered saddle exponential. -/
private theorem hasSum_fourier_bellPhase {r : ℝ} (n : ℕ)
    (hn : Real.exp r * r = n) (θ : ℝ) :
    HasSum (fun m : ℕ => ((coefficient m * r ^ m * Real.exp (-Real.exp r) : ℝ) : ℂ) *
      cexp (I * (((m : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))) (cexp (bellPhase r θ)) := by
  have H := (hasSum_bellCoefficient_complex (bellCircle r θ)).mul_right
    (cexp (-(Real.exp r : ℂ) - I * ((n : ℂ) * (θ : ℂ))))
  convert H using 1
  · funext m
    rw [bellCircle, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    ring_nf
  · rw [← Complex.exp_add]
    congr 1
    unfold bellPhase bellAngle
    rw [hn]
    push_cast
    ring

/-- Integration over a period extracts the Bell coefficient. -/
private theorem bellPhase_integral_period {r : ℝ} (n : ℕ) (hn : Real.exp r * r = n) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (bellPhase r θ) =
      ((2 * π * (coefficient n * r ^ n * Real.exp (-Real.exp r)) : ℝ) : ℂ) := by
  let w (m : ℕ) : ℝ := coefficient m * r ^ m * Real.exp (-Real.exp r)
  let F (m : ℕ) (θ : ℝ) : ℂ := (w m : ℂ) *
    cexp (I * (((m : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))
  have hs : Summable (fun m => |w m|) := by
    simpa only [Real.norm_eq_abs, w] using
      ((hasSum_bellCoefficient_real r).mul_right _).summable.norm
  have hF (m : ℕ) : Continuous (F m) := by
    unfold F
    fun_prop
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (F := F)
    (f := fun θ => cexp (bellPhase r θ)) (fun m _ => |w m|)
    (fun m => (hF m).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun θ _ => by
      simp only [F, norm_mul, norm_real, Real.norm_eq_abs]
      have h : ‖cexp (I * (((m : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [norm_exp]
        push_cast
        simp [mul_re, mul_im]
      rw [h, mul_one])
    (Filter.Eventually.of_forall fun _ _ => hs)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hasSum_fourier_bellPhase n hn θ)
  have hterm (m : ℕ) : ∫ θ in (0 : ℝ)..2 * π, F m θ =
      if m = n then ((2 * π * w n : ℝ) : ℂ) else 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_fourier_weight]
    by_cases hm : m = n
    · simp [hm, mul_comm]
    · have hmn : ((m : ℤ) - n : ℤ) ≠ 0 := by omega
      simp [hm, hmn]
  simp only [hterm] at H
  exact H.unique (hasSum_ite_eq n ((2 * π * w n : ℝ) : ℂ))

/-- Real part of the Fourier integral for the coefficient. -/
private theorem bellPhase_re_integral {r : ℝ} (n : ℕ) (hn : Real.exp r * r = n) :
    ∫ θ in (0 : ℝ)..π, (cexp (bellPhase r θ)).re =
      π * (coefficient n * r ^ n * Real.exp (-Real.exp r)) := by
  let f (θ : ℝ) := cexp (bellPhase r θ)
  let R (θ : ℝ) := (f θ).re
  have hc : Continuous f := by unfold f bellPhase bellAngle bellCircle; fun_prop
  have hcR : Continuous R := continuous_re.comp hc
  have hd : (∫ θ in (0 : ℝ)..2 * π, R θ) =
      2 * π * (coefficient n * r ^ n * Real.exp (-Real.exp r)) := by
    have H := congrArg Complex.re (bellPhase_integral_period n hn)
    have hR := Complex.reCLM.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
    change (∫ θ in (0 : ℝ)..2 * π, R θ) = _ at hR
    rw [hR]
    exact H
  have hsym (θ : ℝ) : R (2 * π - θ) = R θ := by
    have hw : bellCircle r (2 * π - θ) = conj (bellCircle r θ) := by
      unfold bellCircle
      push_cast
      rw [map_mul, conj_ofReal, ← exp_conj]
      have h1 : ((2 : ℂ) * (π : ℂ) - (θ : ℂ)) * I =
          (2 * π : ℂ) * I - (θ : ℂ) * I := by ring
      rw [h1, Complex.exp_sub, exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
      simp only [map_mul, conj_ofReal, conj_I, mul_neg]
    have hphase : bellPhase r (2 * π - θ) =
        conj (bellPhase r θ) - (2 * π : ℂ) * I * (n : ℂ) := by
      unfold bellPhase bellAngle
      rw [hw, hn]
      simp only [map_sub, map_mul, conj_ofReal, conj_I, ← exp_conj]
      push_cast
      ring
    change (cexp (bellPhase r (2 * π - θ))).re = _
    rw [hphase, Complex.exp_sub]
    have hN : cexp ((2 * π : ℂ) * I * (n : ℂ)) = 1 := by
      rw [mul_comm _ (n : ℂ), Complex.exp_nat_mul, exp_two_pi_mul_I, one_pow]
    simp only [hN, div_one, exp_conj, conj_re, R, f]
  have hright : (∫ θ in π..2 * π, R θ) = ∫ θ in (0 : ℝ)..π, R θ := by
    have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) R (2 * π)
    simp only [hsym, sub_zero, show 2 * π - π = π by ring] at H
    exact H.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcR.intervalIntegrable (μ := MeasureTheory.volume) 0 π)
    (hcR.intervalIntegrable π (2 * π))
  rw [hright, hd] at hsplit
  change (∫ θ in (0 : ℝ)..π, R θ) = _
  linarith


/-- Real integrand of the centered saddle integral. -/
private def bellIntegrand (r θ : ℝ) : ℝ := (cexp (bellPhase r θ)).re

/-- Gaussian scaling factor. -/
private def bellScale (r : ℝ) : ℝ := Real.sqrt (bellVariance r)

/-- Gaussian approximation to the centered integrand. -/
private def bellGaussian (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)

/-- Local error majorant for the Gaussian approximation. -/
private def bellNearMajorant (x : ℝ) : ℝ :=
  (15 * x ^ 4 + 13 * x ^ 6) * Real.exp (-x ^ 2 / 4)

/-- The saddle variance is positive. -/
private theorem bellVariance_pos {r : ℝ} (hr : 0 < r) : 0 < bellVariance r := by
  unfold bellVariance
  positivity

/-- The Gaussian scale is positive. -/
private theorem bellScale_pos {r : ℝ} (hr : 0 < r) : 0 < bellScale r :=
  Real.sqrt_pos.mpr (bellVariance_pos hr)

/-- The squared scale equals the variance. -/
private theorem bellScale_sq {r : ℝ} (hr : 0 < r) : bellScale r ^ 2 = bellVariance r :=
  Real.sq_sqrt (bellVariance_pos hr).le

/-- Mean-value bound for differences of exponentials. -/
private theorem abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ Real.exp (max u v) * |u - v| := by
  have H (a b : ℝ) (h : b ≤ a) : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_nonneg a)
    rw [← Real.exp_add] at H
    rw [show a + (b - a) = b by ring] at H
    nlinarith
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact H v u h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact H u v h

/-- Quadratic upper bound for one minus cosine. -/
private theorem one_sub_cos_le_sq_div_two (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  have ht := sq_le_sq.mpr (Real.abs_sin_le_abs (x := t / 2))
  nlinarith

-- The odd cubic part of the phase contributes quadratically to its real exponential.
/-- Local difference estimate between the integrand and the Gaussian. -/
private theorem bellIntegrand_near {r θ : ℝ} (hr : 1 ≤ r) (hθ : 0 ≤ θ)
    (hδ : θ ≤ 1 / (20 * r)) :
    |bellIntegrand r θ - bellGaussian (bellScale r * θ)| ≤
      bellNearMajorant (bellScale r * θ) / Real.exp r := by
  let N := Real.exp r
  let x := bellScale r * θ
  let u := r * θ
  let a := (bellPhase r θ).re
  let c := (bellPhase r θ).im
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hN : 0 < N := Real.exp_pos r
  have hu : 0 ≤ u := mul_nonneg hr0.le hθ
  have hu1 : u ≤ 1 / 20 := by
    have H := (le_div_iff₀ (by positivity : 0 < 20 * r)).mp hδ
    dsimp only [u]
    nlinarith
  have hx : 0 ≤ x := mul_nonneg (bellScale_pos hr0).le hθ
  have hx2 : x ^ 2 = bellVariance r * θ ^ 2 := by
    rw [show x = bellScale r * θ from rfl, mul_pow, bellScale_sq hr0]
  have hxu : N * u ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    have H : N * r ^ 2 ≤ bellVariance r := by
      unfold bellVariance
      dsimp only [N]
      nlinarith [mul_nonneg (Real.exp_nonneg r) hr0.le]
    calc N * u ^ 2 = (N * r ^ 2) * θ ^ 2 := by dsimp only [u]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H (sq_nonneg θ)
  have hrE : |a + x ^ 2 / 2| ≤ 15 * N * u ^ 4 := by
    rw [hx2]
    convert bellPhase_re_bound hr hθ using 1
    dsimp only [u]
    ring
  have hcE : |c| ≤ 5 * N * u ^ 3 := by
    convert bellPhase_im_bound hr hθ using 1
    dsimp only [u]
    ring
  have hQuarter : 15 * N * u ^ 4 ≤ x ^ 2 / 4 := by
    have H : u ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hu hu1 _
    calc 15 * N * u ^ 4 = (N * u ^ 2) * (15 * u ^ 2) := by ring
      _ ≤ (N * u ^ 2) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := by linarith
  have ha : a ≤ -x ^ 2 / 4 := by linarith [(le_abs_self (a + x ^ 2 / 2)).trans (hrE.trans hQuarter)]
  have he : |a - (-x ^ 2 / 2)| ≤ 15 * x ^ 4 / N := by
    have H := pow_le_pow_left₀ (show 0 ≤ N * u ^ 2 by positivity) hxu 2
    rw [show a - (-x ^ 2 / 2) = a + x ^ 2 / 2 by ring]
    refine hrE.trans ((le_div_iff₀ hN).mpr ?_)
    nlinarith only [H]
  have hi : c ^ 2 / 2 ≤ 13 * x ^ 6 / N := by
    have H1 : c ^ 2 ≤ (5 * N * u ^ 3) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ 5 * N * u ^ 3)])
    have H2 := pow_le_pow_left₀ (show 0 ≤ N * u ^ 2 by positivity) hxu 3
    have hx6 : 0 ≤ x ^ 6 := by positivity
    apply (le_div_iff₀ hN).mpr
    calc c ^ 2 / 2 * N ≤ (5 * N * u ^ 3) ^ 2 / 2 * N := by gcongr
      _ ≤ 13 * x ^ 6 := by nlinarith only [H2, hx6]
  have ex1 : |Real.exp a * Real.cos c - Real.exp a| ≤
      Real.exp (-x ^ 2 / 4) * (13 * x ^ 6 / N) := by
    rw [show Real.exp a * Real.cos c - Real.exp a = Real.exp a * (Real.cos c - 1) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _)), neg_sub]
    exact mul_le_mul (Real.exp_le_exp.mpr ha) ((one_sub_cos_le_sq_div_two c).trans hi)
      (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_nonneg _)
  have ex2 : |Real.exp a - Real.exp (-x ^ 2 / 2)| ≤
      Real.exp (-x ^ 2 / 4) * (15 * x ^ 4 / N) := by
    refine (abs_exp_sub_exp_le _ _).trans
      (mul_le_mul (Real.exp_le_exp.mpr (max_le ha (by nlinarith [sq_nonneg x])))
        he (abs_nonneg _) (Real.exp_nonneg _))
  change |(cexp (bellPhase r θ)).re - Real.exp (-x ^ 2 / 2)| ≤ _
  rw [Complex.exp_re]
  change |Real.exp a * Real.cos c - Real.exp (-x ^ 2 / 2)| ≤ bellNearMajorant x / N
  calc |Real.exp a * Real.cos c - Real.exp (-x ^ 2 / 2)| ≤
      |Real.exp a * Real.cos c - Real.exp a| + |Real.exp a - Real.exp (-x ^ 2 / 2)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (Real.exp a * Real.cos c - Real.exp a) (Real.exp a - Real.exp (-x ^ 2 / 2))
    _ ≤ _ := by
      unfold bellNearMajorant
      have H := add_le_add ex1 ex2
      linear_combination H

/-- Linear upper bound for a decaying exponential near zero. -/
private theorem exp_neg_le_one_sub_half {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (-v) ≤ 1 - v / 2 := by
  rw [Real.exp_neg]
  calc (Real.exp v)⁻¹ ≤ (1 + v)⁻¹ := by
        have h1 : 0 < 1 + v := by linarith
        exact (inv_le_inv₀ (Real.exp_pos v) h1).mpr (by linarith [Real.add_one_le_exp v])
    _ ≤ _ := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]

/-- Exponential decay of the integrand away from the saddle. -/
private theorem bellIntegrand_far {r θ : ℝ} (hr : 1 ≤ r) (hδ : 1 / (20 * r) ≤ θ)
    (hθ : θ ≤ π) : |bellIntegrand r θ| ≤ Real.exp (-(Real.exp r / (6400 * r))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ 1 / (20 * r)).trans hδ
  have hcos := Real.cos_le_one_sub_mul_cos_sq (by rwa [abs_of_nonneg hθ0])
  have hpi : (1 / 8 : ℝ) ≤ 2 / π ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, Real.pi_lt_four])
  have hdrop : 1 / (3200 * r) ≤ r * (1 - Real.cos θ) := by
    calc 1 / (3200 * r) = (r / 8) * (1 / (20 * r)) ^ 2 := by field_simp; norm_num
      _ ≤ (r / 8) * θ ^ 2 := by gcongr
      _ ≤ r * (2 / π ^ 2 * θ ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hpi (sq_nonneg θ)
        nlinarith [mul_le_mul_of_nonneg_left h hr0.le]
      _ ≤ _ := by
        gcongr
        linarith
  let v := 1 / (3200 * r)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hv1 : v ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hW : (bellCircle r θ).re = r * Real.cos θ := by
    rw [bellCircle, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hG : (bellAngle r θ).re ≤ Real.exp (r - v) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [bellAngle, norm_exp, Real.exp_le_exp, hW]
    dsimp only [v] at hdrop ⊢
    linarith
  have hRe : (bellPhase r θ).re ≤ -(Real.exp r / (6400 * r)) := by
    rw [bellPhase]
    simp only [sub_re, mul_re, I_re, I_im, ofReal_im, ofReal_re, zero_mul, mul_zero,
      sub_zero]
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hG
    have H := mul_le_mul_of_nonneg_left (exp_neg_le_one_sub_half hv hv1) (Real.exp_nonneg r)
    have hV : (Real.exp r) * (1 - v / 2) - Real.exp r = -(Real.exp r / (6400 * r)) := by
      dsimp only [v]
      field_simp
      ring
    linarith
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_exp]; exact Real.exp_le_exp.mpr hRe)


open MeasureTheory Asymptotics

/-- Global majorant for the scaled saddle error. -/
private def bellErrorMajorant (x : ℝ) : ℝ :=
  bellNearMajorant x + 400 * x ^ 2 * bellGaussian x + (1 + π ^ 2) / (1 + x ^ 2)

/-- The global error majorant is integrable. -/
private theorem integrable_bellErrorMajorant : Integrable bellErrorMajorant := by
  have hG (b : ℝ) (hb : 0 < b) (n : ℕ) :
      Integrable (fun x : ℝ => x ^ n * Real.exp (-(b * x ^ 2))) := by
    simpa only [Real.rpow_natCast, neg_mul] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
        (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)))
  have h4 := (hG (1 / 4) (by norm_num) 4).const_mul 15
  have h6 := (hG (1 / 4) (by norm_num) 6).const_mul 13
  have h2 := (hG (1 / 2) (by norm_num) 2).const_mul 400
  have hI := integrable_inv_one_add_sq.const_mul (1 + π ^ 2)
  convert ((h4.add h6).add h2).add hI using 1
  funext x
  dsimp only [bellErrorMajorant, bellNearMajorant, bellGaussian, Pi.add_apply]
  rw [div_eq_mul_inv]
  ring_nf

/-- The comparison Gaussian is integrable. -/
private theorem integrable_bellGaussian : Integrable bellGaussian := by
  convert integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num) using 1
  funext x
  unfold bellGaussian
  congr 1
  ring

/-- Exact integral of the comparison Gaussian. -/
private theorem integral_bellGaussian :
    ∫ x in Ioi (0 : ℝ), bellGaussian x = Real.sqrt (π / 2) := by
  have H := integral_gaussian_Ioi (1 / 2)
  have he : (fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = bellGaussian := by
    funext x
    unfold bellGaussian
    congr 1
    ring
  rw [he] at H
  rw [H]
  have h1 : 0 ≤ Real.sqrt (π / (1 / 2)) / 2 := by positivity
  have h2 : 0 ≤ Real.sqrt (π / 2) := by positivity
  have hh : (Real.sqrt (π / (1 / 2)) / 2) ^ 2 = Real.sqrt (π / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [pow_two, pow_two] at hh
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq h2 hh.le)
    (nonneg_le_nonneg_of_sq_le_sq h1 hh.ge)

-- A scaled integrable majorant bounds the error both near the saddle and on its tail.
/-- Error estimate for replacing the saddle integral by its Gaussian. -/
private theorem bell_saddle_integral_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 153600 ≤ r →
      |bellScale r * (∫ θ in (0 : ℝ)..π, bellIntegrand r θ) - Real.sqrt (π / 2)| ≤
        C / Real.exp r := by
  refine ⟨∫ x in Ioi (0 : ℝ), bellErrorMajorant x,
    integral_nonneg (fun x => by
      unfold bellErrorMajorant bellNearMajorant bellGaussian
      positivity), fun {r} hR => ?_⟩
  let N := Real.exp r
  let s := bellScale r
  let d := s * (1 / (20 * r))
  let A := s * π
  let Q : ℝ → ℝ := (Ioc 0 A).indicator fun x => bellIntegrand r (x / s)
  have h1 : 1 ≤ r := by linarith
  have hr : 0 < r := by linarith
  have hN : 0 < N := Real.exp_pos _
  have hN1 : 1 ≤ N := Real.one_le_exp_iff.mpr hr.le
  have hs : 0 < s := bellScale_pos hr
  have hA : 0 ≤ A := mul_nonneg hs.le Real.pi_pos.le
  have hL : 25600 * r ^ 2 ≤ N := by
    have H := Real.pow_div_factorial_le_exp r hr.le 3
    norm_num at H
    have H' := mul_le_mul_of_nonneg_right hR (sq_nonneg r)
    nlinarith
  have hsN : s ≤ N := by
    apply nonneg_le_nonneg_of_sq_le_sq hN.le
    rw [← pow_two, ← pow_two, show s ^ 2 = bellVariance r from bellScale_sq hr]
    have hB : r * (r + 1) ≤ N := by nlinarith
    unfold bellVariance
    nlinarith [mul_le_mul_of_nonneg_left hB hN.le]
  have hdrop : 4 * r ≤ N / (6400 * r) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hfarExp : Real.exp (-(N / (6400 * r))) ≤ (N ^ 4)⁻¹ := by
    calc Real.exp (-(N / (6400 * r))) ≤ Real.exp (-(4 * r)) :=
        Real.exp_le_exp.mpr (neg_le_neg hdrop)
      _ = _ := by rw [Real.exp_neg]; congr 1; exact Real.exp_nat_mul r 4
  have hAnear : d ≤ A := by
    have hD : (1 / (20 * r) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (hD.trans (by linarith [Real.pi_gt_three])) hs.le
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hd2 : N / 400 ≤ d ^ 2 := by
    have hD : d ^ 2 = N * (r + 1) / (400 * r) := by
      dsimp only [d]
      rw [mul_pow, show s ^ 2 = bellVariance r from bellScale_sq hr]
      unfold bellVariance N
      field_simp
      ring
    rw [hD]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hpoint (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ‖Q x - bellGaussian x‖ ≤ bellErrorMajorant x / N := by
    have hx0 : 0 < x := hx
    by_cases hxd : x ≤ d
    · have hq : Q x = bellIntegrand r (x / s) :=
        Set.indicator_of_mem (show x ∈ Ioc 0 A from ⟨hx0, hxd.trans hAnear⟩) _
      have hθ : x / s ≤ 1 / (20 * r) :=
        (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hxd)
      have H := bellIntegrand_near h1 (div_nonneg hx0.le hs.le) hθ
      have hX : bellScale r * (x / s) = x := by rw [show bellScale r = s from rfl]; field_simp
      rw [hX] at H
      rw [Real.norm_eq_abs, hq]
      apply H.trans (div_le_div_of_nonneg_right _ hN.le)
      unfold bellErrorMajorant bellGaussian
      have h0 : 0 ≤ (400 * x ^ 2) * Real.exp (-x ^ 2 / 2) := by positivity
      have h3 : 0 ≤ (1 + π ^ 2) / (1 + x ^ 2) := by positivity
      linarith
    · have hxD : d < x := lt_of_not_ge hxd
      have hg : bellGaussian x ≤ 400 * x ^ 2 * bellGaussian x / N := by
        have hx2 := hd2.trans (pow_le_pow_left₀ hd0 hxD.le 2)
        unfold bellGaussian
        apply (le_div_iff₀ hN).mpr
        have H := mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg (-x ^ 2 / 2))
        nlinarith
      have hq : |Q x| ≤ ((1 + π ^ 2) / (1 + x ^ 2)) / N := by
        by_cases hxA : x ≤ A
        · rw [show Q x = bellIntegrand r (x / s) from
            Set.indicator_of_mem (show x ∈ Ioc 0 A from ⟨hx0, hxA⟩) _]
          have hθ : 1 / (20 * r) ≤ x / s :=
            (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hxD.le)
          have hπ : x / s ≤ π := (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hxA)
          refine (bellIntegrand_far h1 hθ hπ).trans (hfarExp.trans ?_)
          have hxN : x ≤ N * π := hxA.trans (mul_le_mul_of_nonneg_right hsN Real.pi_pos.le)
          have hx2 : x ^ 2 ≤ (N * π) ^ 2 := pow_le_pow_left₀ hx0.le hxN 2
          have hD1 : 0 < 1 + x ^ 2 := by positivity
          have hD2 : 0 < N ^ 4 := by positivity
          rw [← one_div, div_div, div_le_div_iff₀ hD2 (mul_pos hD1 hN)]
          have hN2 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by decide)
          have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
          have H1 : 1 + x ^ 2 ≤ (1 + π ^ 2) * N ^ 3 := by
            nlinarith [mul_le_mul_of_nonneg_right hN2 (sq_nonneg π), hx2]
          nlinarith [mul_le_mul_of_nonneg_right H1 hN.le]
        · have hxA' : x ∉ Ioc 0 A := fun hx => hxA hx.2
          rw [show Q x = 0 from Set.indicator_of_notMem hxA' _, abs_zero]
          positivity
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ bellGaussian x from Real.exp_nonneg _)]
      refine (add_le_add hq hg).trans ?_
      have hNear : 0 ≤ bellNearMajorant x := by unfold bellNearMajorant; positivity
      unfold bellErrorMajorant
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hN.le
      linarith only [hNear]
  have hQCont : Continuous (fun x => bellIntegrand r (x / s)) := by
    unfold bellIntegrand bellPhase bellAngle bellCircle
    fun_prop
  have hQI : IntegrableOn (fun x => bellIntegrand r (x / s)) (Ioc 0 A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mp (hQCont.intervalIntegrable _ _)
  have hQI' : Integrable Q := (integrable_indicator_iff measurableSet_Ioc).mpr hQI
  have hQ : (∫ x in Ioi (0 : ℝ), Q x) = s * ∫ θ in (0 : ℝ)..π, bellIntegrand r θ := by
    dsimp only [Q]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hset : Ioc 0 A ∩ Ioi (0 : ℝ) = Ioc 0 A :=
      inter_eq_left.mpr (fun x hx => hx.1)
    rw [hset, ← intervalIntegral.integral_of_le hA, intervalIntegral.integral_comp_div _ hs.ne']
    simp [A, hs.ne', smul_eq_mul]
  have hF : IntegrableOn (fun x => Q x - bellGaussian x) (Ioi (0 : ℝ)) :=
    (hQI'.sub integrable_bellGaussian).integrableOn
  have hM : IntegrableOn (fun x => bellErrorMajorant x / N) (Ioi (0 : ℝ)) :=
    (integrable_bellErrorMajorant.div_const _).integrableOn
  calc |s * (∫ θ in (0 : ℝ)..π, bellIntegrand r θ) - Real.sqrt (π / 2)| =
      ‖∫ x in Ioi (0 : ℝ), Q x - bellGaussian x‖ := by
        rw [Real.norm_eq_abs, integral_sub hQI'.integrableOn integrable_bellGaussian.integrableOn,
          hQ, integral_bellGaussian]
    _ ≤ ∫ x in Ioi (0 : ℝ), ‖Q x - bellGaussian x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), bellErrorMajorant x / N :=
      setIntegral_mono_on hF.norm hM measurableSet_Ioi hpoint
    _ = _ := integral_div _ _

/-- The normalized Bell ratio is a scaled saddle integral. -/
private theorem ratio_eq_scaled_bell_integral {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hn : Real.exp r * r = n) :
    coefficient n /
      (Real.exp (Real.exp r) / (Real.sqrt (2 * π * (n + Real.exp r)) *
        r ^ ((n : ℝ) + 1 / 2))) =
      bellScale r * (∫ θ in (0 : ℝ)..π, bellIntegrand r θ) / Real.sqrt (π / 2) := by
  let s := bellScale r
  let N := Real.exp r
  let G := Real.sqrt (π / 2)
  have hN : 0 < N := Real.exp_pos _
  have hG : 0 < G := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < s := bellScale_pos hr
  have hb : (n + N) * r = bellVariance r := by
    rw [← hn]
    unfold bellVariance N
    ring
  have hS : Real.sqrt (2 * π * (n + N)) * Real.sqrt r = π * s / G := by
    apply (eq_div_iff hG.ne').mpr
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * π * (n + N)),
      show (2 * π * (n + N)) * r = (2 * π) * bellVariance r by rw [← hb]; ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
    have hπ : Real.sqrt (2 * π) * G = π := by
      dsimp only [G]
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
        show 2 * π * (π / 2) = π ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
    change Real.sqrt (2 * π) * s * G = π * s
    rw [mul_right_comm, hπ]
  have hp : r ^ ((n : ℝ) + 1 / 2) = r ^ n * Real.sqrt r := by
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hEq : Real.sqrt (2 * π * (n + N)) * r ^ ((n : ℝ) + 1 / 2) = (π * s / G) * r ^ n := by
    calc Real.sqrt (2 * π * (n + N)) * r ^ ((n : ℝ) + 1 / 2) =
          (Real.sqrt (2 * π * (n + N)) * Real.sqrt r) * r ^ n := by rw [hp]; ring
      _ = _ := by rw [hS]
  change coefficient n / (Real.exp N /
      (Real.sqrt (2 * π * (n + N)) * r ^ ((n : ℝ) + 1 / 2))) =
    s * (∫ θ in (0 : ℝ)..π, (cexp (bellPhase r θ)).re) / G
  rw [bellPhase_re_integral n hn, hEq, Real.exp_neg]
  field_simp
  ring

/-- The sharp relative error is `O(1/N)`. Olver, Chapter 9, §3, pp. 329–331. -/
theorem isBigO_coefficient_div_main_sub_one :
    (fun n : ℕ => coefficient n /
      (Real.exp (value n) / (Real.sqrt (2 * Real.pi * (n + value n)) *
        Real.log (value n) ^ ((n : ℝ) + 1 / 2))) - 1) =O[atTop]
          (fun n : ℕ => (value n)⁻¹) := by
  obtain ⟨C, hC, hE⟩ := bell_saddle_integral_estimate
  let G := Real.sqrt (π / 2)
  have hG : 0 < G := Real.sqrt_pos.mpr (by positivity)
  refine IsBigO.of_bound (C / G) ?_
  filter_upwards [tendsto_log_value_atTop.eventually (eventually_ge_atTop (153600 : ℝ))]
    with n hr
  let r := Real.log (value n)
  have hv : 0 < value n := zero_lt_one.trans_le (value_spec n).1
  have hr0 : 0 < r := by change 0 < Real.log (value n); linarith
  have hExp : Real.exp r = value n := Real.exp_log hv
  have hn : Real.exp r * r = n := by rw [hExp]; exact (value_spec n).2
  have he := ratio_eq_scaled_bell_integral hr0 hn
  rw [hExp] at he
  change ‖coefficient n / (Real.exp (value n) /
    (Real.sqrt (2 * π * (n + value n)) * r ^ ((n : ℝ) + 1 / 2))) - 1‖ ≤
    C / G * ‖(value n)⁻¹‖
  rw [he, Real.norm_eq_abs, div_sub_one hG.ne', abs_div, abs_of_pos hG, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hv.le)]
  calc |bellScale r * (∫ θ in (0 : ℝ)..π, bellIntegrand r θ) - G| / G ≤
      (C / Real.exp r) / G := div_le_div_of_nonneg_right (hE hr) hG.le
    _ = _ := by rw [hExp]; ring


end DLMF.Combinatorics.BellSaddle
