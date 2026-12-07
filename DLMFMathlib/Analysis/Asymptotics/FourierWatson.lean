/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Analysis.Calculus.Taylor
import DLMFMathlib.Analysis.Integral.Improper
import DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Integral.LaplaceConvergence
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Endpoint expansions for half-line and finite Fourier integrals

A smooth complex amplitude with a differentiable real power expansion at zero has a
corresponding expansion of its Fourier integral at large positive frequencies when
the tails for all derivatives converge uniformly. See DLMF 2.3.20.

Subtract power terms up to an integer derivative order. Abel regularization permits
integration by parts against the resulting remainder and gives the Gamma factors of
the subtracted model. The directly convergent Fourier integral of the last derivative
of the remainder gives the uniform bound. The boundedness argument for the amplitude
derivatives follows Olver, *Asymptotics and Special Functions*, Chapter 3, §5.2.

For a finite interval, a smooth localization separates the two endpoints. A Taylor estimate
allows the expansion of the left piece to be differentiated when the amplitude derivatives
have power bounds at zero. Integration by parts gives the integer-power expansion at a
regular right endpoint, using the one-sided limits of the derivatives there.
-/


public noncomputable section

open MeasureTheory Set Filter Finset Asymptotics Complex
open scoped Topology Real ContDiff Interval

namespace Asymptotics

/-- The positive-frequency Fourier kernel. -/
private def fourierMode (x t : ℝ) : ℂ := Complex.exp (I * x * t)

/-- The Fourier kernel has unit modulus. -/
private lemma norm_fourierMode (x t : ℝ) : ‖fourierMode x t‖ = 1 := by
  exact norm_exp_I_mul_mul x t

/-- Differentiating the Fourier kernel introduces the frequency factor. -/
private lemma hasDerivAt_fourierMode (x t : ℝ) :
    HasDerivAt (fourierMode x) (I * x * fourierMode x t) t := by
  have he : HasDerivAt (fun t : ℝ => I * (x : ℂ) * (t : ℂ)) (I * x) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (I * x)).comp_ofReal
  unfold fourierMode
  simpa only [mul_comm (I * (x : ℂ))] using he.cexp

/-- Convergence of the two Fourier tails bounds the amplitude at infinity. -/
private lemma isBigO_of_tendsto_fourier_mul_and_deriv {f f' : ℝ → ℂ} {x : ℝ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Ioi 0)) {L L' : ℂ}
    (hL : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * f t) atTop (𝓝 L))
    (hL' : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * f' t) atTop (𝓝 L')) :
    f =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have hmode : Continuous (fourierMode x) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fourierMode x t).continuousAt
  have hf : ContinuousOn f (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hprod :
      Tendsto (fun T => fourierMode x T * f T) atTop
        (𝓝 (I * x * L + L' + fourierMode x 1 * f 1)) := by
    refine (((hL.const_mul (I * x)).add hL').add_const (fourierMode x 1 * f 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hsub : uIcc (1 : ℝ) T ⊆ Ioi 0 := by
      rw [uIcc_of_le hT]
      exact fun _ ht => zero_lt_one.trans_le ht.1
    have hfInt : IntervalIntegrable (fun t => fourierMode x t * f t) volume 1 T :=
      (hmode.continuousOn.mul (hf.mono hsub)).intervalIntegrable
    have hf'Int : IntervalIntegrable (fun t => fourierMode x t * f' t) volume 1 T :=
      (hmode.continuousOn.mul (hf'.mono hsub)).intervalIntegrable
    have hD (t : ℝ) (ht : t ∈ uIcc (1 : ℝ) T) :
        HasDerivAt (fun t => fourierMode x t * f t)
          (I * x * (fourierMode x t * f t) + fourierMode x t * f' t) t := by
      simpa only [mul_assoc] using (hasDerivAt_fourierMode x t).fun_mul (hd t (hsub ht))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      ((hfInt.const_mul (I * x)).add hf'Int)
    rw [intervalIntegral.integral_add (hfInt.const_mul (I * x)) hf'Int,
      intervalIntegral.integral_const_mul] at hFTC
    linear_combination hFTC
  let k := ‖I * (x : ℂ) * L + L' + fourierMode x 1 * f 1‖
  have h := hprod.norm.eventually_le_const (show k < k + 1 by linarith)
  refine IsBigO.of_bound (k + 1) ?_
  filter_upwards [h] with t ht
  simpa only [norm_mul, norm_fourierMode, one_mul, norm_one, mul_one] using ht

/-- The Abel limit of a positive-index Fourier power moment. -/
private lemma tendsto_damped_fourier_power {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(ε * t)) • (fourierMode x t * ((t ^ (β - 1) : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 (Complex.exp ((β : ℂ) * π * I / 2) * Real.Gamma β * (x ^ (-β) : ℝ))) := by
  let g : ℝ → ℂ := fun ε => Complex.Gamma β * (((ε : ℂ) - I * x) ^ (-(β : ℂ)))
  have hg : ContinuousAt g 0 := by
    have h := (continuous_ofReal.continuousAt (x := (0 : ℝ))).sub
      (continuousAt_const (y := I * (x : ℂ)))
    have hcut : ((0 : ℝ) : ℂ) - I * x ∈ slitPlane := by
      simp only [ofReal_zero, zero_sub, mem_slitPlane_iff, neg_re, neg_im, I_mul_re, I_mul_im,
        ofReal_re, ofReal_im, neg_zero]
      exact Or.inr (neg_ne_zero.mpr hx.ne')
    exact continuousAt_const.mul (h.cpow continuousAt_const hcut)
  have he (ε : ℝ) (hε : 0 < ε) :
      (∫ t in Ioi (0 : ℝ),
        Real.exp (-(ε * t)) • (fourierMode x t * ((t ^ (β - 1) : ℝ) : ℂ))) = g ε := by
    have hInt := integral_cpow_mul_cexp_neg_mul_Ioi (s := (β : ℂ))
      (z := (ε : ℂ) - I * x) (by simpa using hβ) (by simpa using hε)
    dsimp only [g]
    rw [← hInt]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Complex.real_smul, ofReal_exp, ofReal_cpow ht.le, ofReal_sub, ofReal_one, fourierMode]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    rw [show -(ε * t) + I * x * t = -(((ε : ℂ) - I * x) * t) by ring, mul_comm]
  have h0 : g 0 = Complex.exp ((β : ℂ) * π * I / 2) * Real.Gamma β * (x ^ (-β) : ℝ) := by
    simp only [g, ofReal_zero, zero_sub, ← Complex.Gamma_ofReal, neg_I_mul_cpow_neg hx]
    rw [show I * (π : ℂ) * (β : ℂ) / 2 = (β : ℂ) * π * I / 2 by ring]
    ring
  rw [← h0]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (he ε hε).symm

/-- The order-`k` derivative of a single unregularized power model. -/
private def fourierPowerDerivative (β : ℝ) (a : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (descPochhammer ℝ k).eval (β - 1) • (t ^ (β - 1 - k) • a)

/-- Differentiating a power model once lowers its exponent and adds a falling-factorial factor. -/
private lemma hasDerivAt_fourierPowerDerivative (β : ℝ) (a : ℂ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fourierPowerDerivative β a k) (fourierPowerDerivative β a (k + 1) t) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := β - 1 - k) (Or.inl ht.ne')).smul_const a
  unfold fourierPowerDerivative
  refine (hd.const_smul ((descPochhammer ℝ k).eval (β - 1))).congr_deriv ?_
  rw [descPochhammer_succ_eval, Nat.cast_add, Nat.cast_one, ← smul_assoc, ← smul_assoc]
  simp only [smul_eq_mul]
  have he : (β - 1 - ((k : ℝ) + 1)) = β - 1 - k - 1 := by ring
  rw [he]
  apply congrArg (fun r : ℝ => r • a)
  ring

/-- The differentiated remainder after subtracting the first `m` terms. -/
private def fourierRemainder (q : ℝ → ℂ) (β : ℕ → ℝ) (a : ℕ → ℂ) (m k : ℕ)
    (t : ℝ) : ℂ :=
  iteratedDeriv k q t - ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t

/-- Iterated derivatives of a smooth amplitude remain smooth on an open set. -/
private lemma contDiffOn_iteratedDeriv_isOpen {S : Set ℝ} (hS : IsOpen S) {q : ℝ → ℂ}
    (hq : ContDiffOn ℝ ∞ q S) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k q) S := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hq
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen hS (by simp)

/-- The sequence of differentiated remainders is compatible with ordinary differentiation. -/
private lemma hasDerivAt_fourierRemainder {q : ℝ → ℂ} (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    (β : ℕ → ℝ) (a : ℕ → ℂ) (m k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fourierRemainder q β a m k) (fourierRemainder q β a m (k + 1) t) t := by
  have hd : HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q t) t := by
    rw [iteratedDeriv_succ]
    exact ((contDiffOn_iteratedDeriv_isOpen isOpen_Ioi hq k).differentiableOn (by simp)
      |>.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hsum : HasDerivAt (fun t => ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)
      (∑ s ∈ range m, fourierPowerDerivative (β s) (a s) (k + 1) t) t :=
    HasDerivAt.fun_sum fun s _ => hasDerivAt_fourierPowerDerivative (β s) (a s) k ht
  unfold fourierRemainder
  exact hd.fun_sub hsum

/-- The normalization of the power model agrees with the coefficients of the given expansion. -/
private lemma fourierRemainder_zero (q : ℝ → ℂ) (β : ℕ → ℝ) (a : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    fourierRemainder q β a m 0 t = q t - ∑ s ∈ range m, t ^ (β s - 1) • a s := by
  simp [fourierRemainder, fourierPowerDerivative]

/-- At the final derivative order, all the subtracted power models are integrable above one. -/
private lemma integrableOn_fourierPowerDerivative_Ioi_one {β : ℝ} (a : ℂ) {k : ℕ}
    (hk : 0 < k) (hβ : β ≤ k) :
    IntegrableOn (fourierPowerDerivative β a k) (Ioi 1) := by
  rcases hβ.lt_or_eq with hβ | rfl
  · have hs : β - 1 - k < -1 := by linarith
    have := (integrableOn_Ioi_rpow_of_lt hs (show (0 : ℝ) < 1 from one_pos)).smul_const a
    have hi : IntegrableOn
        (fun t : ℝ => (((descPochhammer ℝ k).eval (β - 1) : ℝ) : ℂ) * (t ^ (β - 1 - k) • a))
        (Ioi 1) :=
      this.const_mul _
    refine hi.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [fourierPowerDerivative, Complex.real_smul]
  · have hk' : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [show fourierPowerDerivative (k : ℝ) a k = 0 by
      funext t
      simp only [fourierPowerDerivative, hk',
        descPochhammer_eval_natCast_of_lt (by omega : k - 1 < k), zero_smul, Pi.zero_apply] ]
    exact integrableOn_zero

/-- The exponentially regularized Fourier mode. -/
private def dampedFourierMode (ε x t : ℝ) : ℂ :=
  Complex.exp ((I * x - (ε : ℂ)) * (t : ℂ))

/-- The real exponential regularization is the damped complex mode. -/
private lemma dampedFourierMode_mul (ε x : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    dampedFourierMode ε x t * f t =
      Real.exp (-(ε * t)) • (fourierMode x t * f t) := by
  unfold dampedFourierMode fourierMode
  rw [Complex.real_smul, ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The norm of the damped mode equals the real exponential damping factor. -/
private lemma norm_dampedFourierMode (ε x t : ℝ) :
    ‖dampedFourierMode ε x t‖ = Real.exp (-(ε * t)) := by
  simp [dampedFourierMode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The derivative of the damped Fourier mode. -/
private lemma hasDerivAt_dampedFourierMode (ε x t : ℝ) :
    HasDerivAt (dampedFourierMode ε x) ((I * x - ε) * dampedFourierMode ε x t) t := by
  have he : HasDerivAt (fun t : ℝ => (I * x - (ε : ℂ)) * (t : ℂ))
      (I * x - (ε : ℂ)) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (I * x - ε)).comp_ofReal
  unfold dampedFourierMode
  exact he.cexp.congr_deriv (mul_comm _ _)

/-- The undamped Fourier mode does not change a bound in norm. -/
private lemma isBigO_fourierMode_mul (x : ℝ) {l : Filter ℝ} {f : ℝ → ℂ}
    {g : ℝ → ℝ} (h : f =O[l] g) : (fun t => fourierMode x t * f t) =O[l] g := by
  obtain ⟨C, hC⟩ := h.isBigOWith
  exact IsBigO.of_bound C (hC.bound.mono fun t ht => by
    simpa only [norm_mul, norm_fourierMode, one_mul] using ht)

/-- Power bounds at zero and infinity yield absolute convergence after damping. -/
private lemma integrableOn_dampedFourierMode_mul {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    {ρ : ℝ} (hρ : -1 < ρ) (hZero : f =O[𝓝[>] 0] fun t => t ^ ρ)
    (k : ℕ) (hTop : f =O[atTop] fun t => t ^ k) :
    IntegrableOn (fun t => dampedFourierMode ε x t * f t) (Ioi 0) := by
  simp_rw [dampedFourierMode_mul, ← neg_mul]
  have hc : ContinuousOn (fun t => fourierMode x t * f t) (Ioi 0) :=
    (by unfold fourierMode; fun_prop : Continuous (fourierMode x)).continuousOn.mul hf
  have hLocal : LocallyIntegrableOn (fun t => fourierMode x t * f t) (Ioi 0) :=
    hc.locallyIntegrableOn measurableSet_Ioi
  refine (integrableOn_exp_neg_smul_iff hρ (isBigO_fourierMode_mul x hZero)).mpr ⟨hLocal, ?_⟩
  have hCont : ContinuousOn (fun t => Real.exp (-ε * t) • (fourierMode x t * f t)) (Ici 1) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-ε * t)).continuousOn.smul
      (hc.mono (Ici_subset_Ioi.2 zero_lt_one))
  have hP : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-ε * t)) (Ioi 1) := by
    have H := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hε).mono_set (Ioi_subset_Ioi zero_le_one)
    simpa only [Real.rpow_one, Real.rpow_natCast] using H
  have hBound : (fun t => Real.exp (-ε * t) • (fourierMode x t * f t)) =O[atTop]
      fun t => t ^ k * Real.exp (-ε * t) := by
    obtain ⟨C, hC⟩ := hTop.isBigOWith
    refine IsBigO.of_bound C (hC.bound.mono fun t ht => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_fourierMode, one_mul,
      norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-ε * t) * (C * ‖t ^ k‖) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = _ := by ring
  exact ((hCont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    hBound ⟨Ioi 1, Ioi_mem_atTop _, hP⟩).mono_set Ioi_subset_Ici_self

/-- Damping makes the boundary product vanish at infinity under a polynomial bound. -/
private lemma tendsto_zero_dampedFourierMode_mul_atTop {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    {f : ℝ → ℂ} (k : ℕ) (hf : f =O[atTop] fun t => t ^ k) :
    Tendsto (fun t => dampedFourierMode ε x t * f t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.isBigOWith
  have hRef := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) ε hε).const_mul C
  have hRef' : Tendsto (fun t : ℝ => C * (t ^ k * Real.exp (-ε * t))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using hRef
  refine squeeze_zero_norm' ?_ hRef'
  filter_upwards [hC.bound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  rw [norm_mul, norm_dampedFourierMode, ← neg_mul]
  rw [Real.norm_of_nonneg (pow_nonneg ht0 _)] at ht
  calc
    _ ≤ Real.exp (-ε * t) * (C * t ^ k) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by ring

/-- A positive power bound at zero gives a zero right-hand limit. -/
private lemma tendsto_zero_of_isBigO_rpow_right {f : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : f =O[𝓝[>] 0] fun t => t ^ ρ) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.isBigOWith
  have hPow : Tendsto (fun t : ℝ => t ^ ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hρ.ne'] using
      ((Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto.mono_left nhdsWithin_le_nhds)
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hPow.const_mul C)
  filter_upwards [hC.bound, self_mem_nhdsWithin] with t ht ht0
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ t from ht0.out.le) _)] using ht

/-- Cutting a function off below zero preserves its interval integrability on the right. -/
private lemma intervalIntegrable_indicator_Ioi_zero {G : ℝ → ℂ} {T : ℝ}
    (hG : 0 < T → IntervalIntegrable G volume 0 T) :
    IntervalIntegrable ((Ioi (0 : ℝ)).indicator G) volume 0 T := by
  rcases le_or_gt T 0 with hT | hT
  · refine (intervalIntegrable_congr_uIoo ?_).mpr (intervalIntegrable_const (c := (0 : ℂ)))
    intro t ht
    rw [uIoo_of_ge hT] at ht
    exact indicator_of_notMem (not_lt.mpr ht.2.le) _
  · refine (intervalIntegrable_congr_uIoo (g := G) ?_).mpr (hG hT)
    intro t ht
    rw [uIoo_of_le hT.le] at ht
    exact indicator_of_mem ht.1 _

/-- If an oscillatory tail converges in the ordinary improper sense, the damped integral tends
to the sum of that tail and the finite initial integral. -/
private lemma tendsto_dampedFourierIntegral {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hf₀ : IntegrableOn f (Ioc 0 1)) (x : ℝ) {L : ℂ}
    (hL : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * f t) atTop (𝓝 L))
    (hAbs : ∀ ε > 0, IntegrableOn (fun t => dampedFourierMode ε x t * f t) (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), dampedFourierMode ε x t * f t) (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..1, fourierMode x t * f t) + L)) := by
  let G : ℝ → ℂ := fun t => fourierMode x t * f t
  let F : ℝ → ℂ := (Ioi (0 : ℝ)).indicator G
  have hc : ContinuousOn G (Ioi 0) :=
    (by unfold fourierMode; fun_prop : Continuous (fourierMode x)).continuousOn.mul hf
  have h1 : IntervalIntegrable G volume 0 1 := by
    have hi : IntegrableOn G (Ioc (0 : ℝ) 1) := by
      have hFexp : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) := hf₀
      have hGc : AEStronglyMeasurable G (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
      exact hFexp.mono hGc (Eventually.of_forall fun t => by
        simp only [G, norm_mul, norm_fourierMode, one_mul, le_rfl])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have h12 {T : ℝ} (hT : 1 ≤ T) : IntervalIntegrable G volume 1 T := by
    exact (hc.mono (by rw [uIcc_of_le hT]; exact fun _ ht => zero_lt_one.trans_le ht.1)
      ).intervalIntegrable
  have hF : ContinuousOn F (Ioi 0) :=
    hc.congr fun t ht => indicator_of_mem ht _
  have hFInt (T : ℝ) : IntervalIntegrable F volume 0 T := by
    refine intervalIntegrable_indicator_Ioi_zero ?_
    intro hT
    rcases le_or_gt T 1 with hT1 | hT1
    · apply h1.mono_set
      rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hT1
    · exact h1.trans (h12 hT1.le)
  have he (T : ℝ) (hT : 0 ≤ T) : (∫ t in (0 : ℝ)..T, F t) = ∫ t in (0 : ℝ)..T, G t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le hT] at ht
    exact indicator_of_mem ht.1 _
  have hF' : Tendsto (fun T => ∫ t in (0 : ℝ)..T, F t) atTop
      (𝓝 ((∫ t in (0 : ℝ)..1, G t) + L)) := by
    refine (hL.const_add _).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [he T (zero_le_one.trans hT), intervalIntegral.integral_add_adjacent_intervals h1 (h12 hT)]
  refine tendsto_abel_of_tendsto_intervalIntegral hF hFInt hF' (fun ε hε => ?_)
  have hg (t : ℝ) (ht : 0 < t) :
      Real.exp (-(ε * t)) • F t = dampedFourierMode ε x t * f t := by
    rw [show F t = G t from indicator_of_mem ht _, dampedFourierMode_mul]
  have hFi := (hAbs ε hε).congr_fun (fun t ht => (hg t ht).symm) measurableSet_Ioi
  have hLim := intervalIntegral_tendsto_integral_Ioi 0 hFi (tendsto_id (α := ℝ))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hg t ht)] at hLim
  exact hLim

/-- For sufficiently many derivatives of the remainder, the endpoint terms vanish at each
damped integration by parts. -/
private lemma dampedFourierIntegral_remainder_eq_const_mul {q : ℝ → ℂ}
    (hq : ContDiffOn ℝ ∞ q (Ioi 0)) {β : ℕ → ℝ} {a : ℕ → ℂ} {m k : ℕ}
    (hβ : (k : ℝ) < β m)
    (hZero : ∀ j ≤ k, fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ (β m - 1 - j))
    (hTop : ∀ j ≤ k, fourierRemainder q β a m j =O[atTop] fun t => t ^ k)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), dampedFourierMode ε x t * fourierRemainder q β a m 0 t) =
      (((ε : ℂ) - I * x)⁻¹) ^ k *
        (∫ t in Ioi (0 : ℝ), dampedFourierMode ε x t * fourierRemainder q β a m k t) := by
  let z : ℂ := (ε : ℂ) - I * x
  have hzRe : 0 < z.re := by simpa [z] using hε
  have hz : z ≠ 0 := by intro h; simp [h] at hzRe
  let R (j : ℕ) := fourierRemainder q β a m j
  let φ := dampedFourierMode ε x
  let J (j : ℕ) := ∫ t in Ioi (0 : ℝ), φ t * R j t
  have hCont (j : ℕ) : ContinuousOn (R j) (Ioi 0) :=
    fun t ht => (hasDerivAt_fourierRemainder hq β a m j ht).continuousAt.continuousWithinAt
  have hInt (j : ℕ) (hj : j ≤ k) : IntegrableOn (fun t => φ t * R j t) (Ioi 0) :=
    integrableOn_dampedFourierMode_mul hε x (hCont j)
      (by linarith [show (j : ℝ) ≤ k by exact_mod_cast hj]) (hZero j hj) k (hTop j hj)
  have hStep (j : ℕ) (hj : j < k) : J j = z⁻¹ * J (j + 1) := by
    have hu (t : ℝ) (_ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt φ (-z * φ t) t := by
      simpa only [z, neg_sub] using hasDerivAt_dampedFourierMode ε x t
    have hv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (R j) (R (j + 1) t) t :=
      hasDerivAt_fourierRemainder hq β a m j ht
    have hEnd : Tendsto (φ * R j) atTop (𝓝 0) :=
      tendsto_zero_dampedFourierMode_mul_atTop hε x k (hTop j hj.le)
    have hρ : 0 < β m - 1 - j := by
      have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      linarith
    have hMode : Tendsto φ (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      have hC : Continuous φ := by unfold φ dampedFourierMode; fun_prop
      simpa only [φ, dampedFourierMode, ofReal_zero, mul_zero, Complex.exp_zero] using
        (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    have hStart : Tendsto (φ * R j) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.mul_def, mul_zero] using
        hMode.mul (tendsto_zero_of_isBigO_rpow_right hρ (hZero j hj.le))
    have huV : IntegrableOn ((fun t => -z * φ t) * R j) (Ioi 0) := by
      have hprod : IntegrableOn (fun t => -z * (φ t * R j t)) (Ioi 0) :=
        (hInt j hj.le).const_mul (-z)
      exact hprod.congr_fun (fun t _ => by simp only [Pi.mul_def, mul_assoc]) measurableSet_Ioi
    have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv (hInt (j + 1) hj) huV hStart hEnd
    have he : J (j + 1) = z * J j := by
      simp_rw [mul_assoc, integral_const_mul, sub_self, zero_sub, neg_mul, neg_neg] at h
      exact h
    rw [he, inv_mul_cancel_left₀ hz]
  have hIter (j : ℕ) (hj : j ≤ k) : J 0 = z⁻¹ ^ j * J j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      rw [ih hj'.le, hStep j hj', pow_succ]
      ring
  exact hIter k le_rfl

/-- Uniform convergence of the oscillatory tails implies a uniform bound on their limits. -/
private lemma exists_norm_fourierTail_le {f : ℝ → ℂ}
    {x₀ : ℝ} {L : ℝ → ℂ}
    (hL : TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, fourierMode x t * f t) L atTop (Ici x₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ x₀, ‖L x‖ ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hL 1 zero_lt_one)
  let U := max T 1
  have hU : 1 ≤ U := le_max_right _ _
  let C := (∫ t in (1 : ℝ)..U, ‖f t‖) + 1
  have hMain (x : ℝ) : ‖∫ t in (1 : ℝ)..U, fourierMode x t * f t‖ ≤
      ∫ t in (1 : ℝ)..U, ‖f t‖ := by
    have := intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => fourierMode x t * f t) (μ := volume) hU
    simpa only [norm_mul, norm_fourierMode, one_mul] using this
  have hC : 0 ≤ C := by linarith [(norm_nonneg _).trans (hMain 0)]
  refine ⟨C, hC, fun x hx => ?_⟩
  have h := hT U (le_max_left _ _) x hx
  rw [dist_eq_norm] at h
  have hLx := norm_le_insert' (L x) (∫ t in (1 : ℝ)..U, fourierMode x t * f t)
  dsimp only [C]
  linarith [hMain x, hLx]

/-- Every positive-index power model is absolutely integrable after damping. -/
private lemma integrableOn_dampedFourierMode_mul_rpow {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x : ℝ) :
    IntegrableOn (fun t => dampedFourierMode ε x t * ((t ^ (β - 1) : ℝ) : ℂ)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => dampedFourierMode ε x t * ((t ^ (β - 1) : ℝ) : ℂ))
      (Ioi 0) := by
    have he : Continuous (dampedFourierMode ε x) := by unfold dampedFourierMode; fun_prop
    exact he.continuousOn.mul (continuous_ofReal.comp_continuousOn
      fun t ht => (Real.continuousAt_rpow_const t (β - 1) (Or.inl ht.ne')).continuousWithinAt)
  have hM := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1) (by linarith) one_pos hε
  refine hM.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_mul, norm_dampedFourierMode, norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg ht.le _), Real.rpow_one, ← neg_mul, mul_comm, le_rfl]

/-- A positive-index power model with a complex coefficient is integrable after damping. -/
private lemma integrableOn_dampedFourierMode_mul_power {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (x : ℝ) (a : ℂ) :
    IntegrableOn (fun t => dampedFourierMode ε x t * (t ^ (β - 1) • a)) (Ioi 0) := by
  have hi : IntegrableOn
      (fun t => dampedFourierMode ε x t * ((t ^ (β - 1) : ℝ) : ℂ) * a) (Ioi 0) :=
    (integrableOn_dampedFourierMode_mul_rpow hε hβ x).mul_const a
  exact hi.congr_fun (fun t _ => by simp only [Complex.real_smul, mul_assoc]) measurableSet_Ioi

/-- The order-`k` power tail has a convergent Fourier integral above one. -/
private lemma tendsto_fourierModel_tail {β : ℕ → ℝ} (a : ℕ → ℂ) {m k : ℕ} (hk : 0 < k)
    (hβ : ∀ s < m, β s ≤ k) (x : ℝ) :
    Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t *
      ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), fourierMode x t *
        ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)) := by
  apply intervalIntegral_tendsto_integral_Ioi 1 _ tendsto_id
  have hint : IntegrableOn (fun t => ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)
      (Ioi 1) := integrable_finsetSum _ fun s hs =>
    integrableOn_fourierPowerDerivative_Ioi_one (a s) hk (hβ s (mem_range.mp hs))
  have hcont : Continuous (fourierMode x) := by unfold fourierMode; fun_prop
  have hi : Integrable (fun t => ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)
      (volume.restrict (Ioi (1 : ℝ))) := hint
  exact hi.mono (hcont.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun t => by simp only [norm_mul, norm_fourierMode, one_mul, le_rfl])

/-- The remaining power terms and the differentiated amplitude have at most polynomial
growth at infinity. -/
private lemma isBigO_fourierRemainder_atTop {q : ℝ → ℂ} {β : ℕ → ℝ} {a : ℕ → ℂ}
    {m k : ℕ} (hβ : ∀ s < m, β s ≤ k)
    (hQ : ∀ j, iteratedDeriv j q =O[atTop] (fun _ : ℝ => (1 : ℝ))) (j : ℕ) :
    fourierRemainder q β a m j =O[atTop] fun t => t ^ k := by
  have hOne : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun t => t ^ k := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa only [norm_one, one_mul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)] using
      one_le_pow₀ ht
  have hSingle (s : ℕ) (hs : s ∈ range m) :
      fourierPowerDerivative (β s) (a s) j =O[atTop] fun t => t ^ k := by
    have hs' := hβ s (mem_range.mp hs)
    have hpow : (fun t : ℝ => t ^ (β s - 1 - j)) =O[atTop] fun t => t ^ k := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _),
        Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ht) _), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [Nat.cast_nonneg (α := ℝ) j])
    obtain ⟨C, hC⟩ := hpow.isBigOWith
    refine IsBigO.of_bound (‖(descPochhammer ℝ j).eval (β s - 1)‖ * (C * ‖a s‖)) ?_
    filter_upwards [hC.bound] with t ht
    simp only [fourierPowerDerivative, norm_smul]
    calc
      _ ≤ ‖(descPochhammer ℝ j).eval (β s - 1)‖ * (C * ‖t ^ k‖ * ‖a s‖) := by gcongr
      _ = _ := by ring
  unfold fourierRemainder
  exact ((hQ j).trans hOne).sub (IsBigO.fun_sum hSingle)

/-- The coefficient of the regularized Fourier power moment at positive frequency. -/
private def fourierPowerMoment (β : ℝ) (a : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((β : ℂ) * π * I / 2) * Real.Gamma β * (x ^ (-β) : ℝ) * a

/-- At each positive frequency the finite model has an Abel limit. -/
private lemma tendsto_damped_fourier_powers {β : ℕ → ℝ} (hβ : ∀ s, 0 < β s)
    (a : ℕ → ℂ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), dampedFourierMode ε x t *
      ∑ s ∈ range m, t ^ (β s - 1) • a s) (𝓝[>] 0)
      (𝓝 (∑ s ∈ range m, fourierPowerMoment (β s) (a s) x)) := by
  have hTerm (s : ℕ) :
      Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ),
        dampedFourierMode ε x t * (t ^ (β s - 1) • a s)) (𝓝[>] 0)
        (𝓝 (fourierPowerMoment (β s) (a s) x)) := by
    have := (tendsto_damped_fourier_power (hβ s) hx).mul_const (a s)
    refine this.congr' ?_
    exact Eventually.of_forall fun ε => by
      dsimp only
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← dampedFourierMode_mul ε x (fun u => ((u ^ (β s - 1) : ℝ) : ℂ)) t,
        Complex.real_smul, mul_assoc]
  refine (tendsto_finsetSum _ (fun s _ => hTerm s)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  intro s _
  exact integrableOn_dampedFourierMode_mul_power hε (hβ s) x (a s)

/-- At the final derivative order the model tail is absolutely integrable. The ordinary limit
of the remainder tail is therefore the limit of the original tail minus that model integral. -/
private lemma tendsto_fourierRemainder_tail {q : ℝ → ℂ} (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    {β : ℕ → ℝ} (a : ℕ → ℂ) {m k : ℕ} (hk : 0 < k) (hβ : ∀ s < m, β s ≤ k)
    (x : ℝ) {L : ℂ}
    (hL : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv k q t) atTop (𝓝 L)) :
    Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * fourierRemainder q β a m k t)
      atTop (𝓝 (L - ∫ t in Ioi (1 : ℝ), fourierMode x t *
        ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)) := by
  let Q : ℝ → ℂ := fun t => fourierMode x t * iteratedDeriv k q t
  let P : ℝ → ℂ := fun t => fourierMode x t * ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t
  have hMode : Continuous (fourierMode x) := by unfold fourierMode; fun_prop
  have hqc : ContinuousOn Q (Ioi 0) :=
    hMode.continuousOn.mul (contDiffOn_iteratedDeriv_isOpen isOpen_Ioi hq k).continuousOn
  have hpc : ContinuousOn P (Ioi 0) := by
    refine hMode.continuousOn.mul (continuousOn_finsetSum _ fun s _ t ht => ?_)
    exact (hasDerivAt_fourierPowerDerivative (β s) (a s) k ht).continuousAt.continuousWithinAt
  have hLp := tendsto_fourierModel_tail a hk hβ x
  refine (hL.sub hLp).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hsub : uIcc (1 : ℝ) T ⊆ Ioi 0 := by
    rw [uIcc_of_le hT]
    exact fun _ ht => zero_lt_one.trans_le ht.1
  have hQi : IntervalIntegrable Q volume 1 T := (hqc.mono hsub).intervalIntegrable
  have hPi : IntervalIntegrable P volume 1 T := (hpc.mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_sub hQi hPi]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Q, P, fourierRemainder, mul_sub]

/-- A common bound for the remainder limit follows from the uniform tail bound of the
differentiated amplitude and absolute integrability of the two residual pieces. -/
private lemma exists_norm_fourierRemainder_limit_le {q : ℝ → ℂ}
    {β : ℕ → ℝ} {a : ℕ → ℂ} {m k : ℕ}
    {x₀ : ℝ} {L : ℝ → ℂ}
    (hL : TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv k q t) L atTop (Ici x₀)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ≥ x₀,
      ‖(∫ t in (0 : ℝ)..1, fourierMode x t * fourierRemainder q β a m k t) +
        (L x - ∫ t in Ioi (1 : ℝ), fourierMode x t *
          ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)‖ ≤ B := by
  let P : ℝ → ℂ := fun t => ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_fourierTail_le hL
  let A := ∫ t in (0 : ℝ)..1, ‖fourierRemainder q β a m k t‖
  let D := ∫ t in Ioi (1 : ℝ), ‖P t‖
  have hA (x : ℝ) : ‖∫ t in (0 : ℝ)..1, fourierMode x t * fourierRemainder q β a m k t‖ ≤ A := by
    simpa only [A, norm_mul, norm_fourierMode, one_mul] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun t => fourierMode x t * fourierRemainder q β a m k t) zero_le_one
  have hD (x : ℝ) : ‖∫ t in Ioi (1 : ℝ), fourierMode x t * P t‖ ≤ D := by
    simpa only [D, norm_mul, norm_fourierMode, one_mul] using
      norm_integral_le_integral_norm (f := fun t => fourierMode x t * P t)
        (μ := volume.restrict (Ioi 1))
  refine ⟨A + (C + D), add_nonneg ((norm_nonneg _).trans (hA 0))
    (add_nonneg hC ((norm_nonneg _).trans (hD 0))), fun x hx => ?_⟩
  apply (norm_add_le _ _).trans
  exact add_le_add (hA x) ((norm_sub_le _ _).trans (add_le_add (hbound x hx) (hD x)))

/-- For a cut between two successive powers, the remainder in the undamped transform is
the transform of the last differentiated remainder times the inverse frequency power. -/
private lemma fourierWatson_cut_eq {q : ℝ → ℂ} (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    {β : ℕ → ℝ} (hβpos : ∀ s, 0 < β s) {a : ℕ → ℂ} {m k : ℕ} (hk : 0 < k)
    (hβle : ∀ s < m, β s ≤ k) (hβm : (k : ℝ) < β m)
    (hZeroQ : q =O[𝓝[>] 0] fun t => t ^ (β 0 - 1))
    (hTopQ : ∀ j, iteratedDeriv j q =O[atTop] (fun _ : ℝ => (1 : ℝ)))
    (hZero : ∀ j ≤ k, fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ (β m - 1 - j))
    {x : ℝ} (hx : 0 < x) {L Lk : ℂ}
    (hL : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * q t) atTop (𝓝 L))
    (hLk : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv k q t)
      atTop (𝓝 Lk)) :
    ((∫ t in (0 : ℝ)..1, fourierMode x t * q t) + L) -
      ∑ s ∈ range m, fourierPowerMoment (β s) (a s) x =
      (-(I * (x : ℂ)))⁻¹ ^ k *
        ((∫ t in (0 : ℝ)..1, fourierMode x t * fourierRemainder q β a m k t) +
          (Lk - ∫ t in Ioi (1 : ℝ), fourierMode x t *
            ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)) := by
  let R (j : ℕ) := fourierRemainder q β a m j
  let J (j : ℕ) (ε : ℝ) := ∫ t in Ioi (0 : ℝ), dampedFourierMode ε x t * R j t
  let M := (∫ t in (0 : ℝ)..1, fourierMode x t * R k t) +
    (Lk - ∫ t in Ioi (1 : ℝ), fourierMode x t *
      ∑ s ∈ range m, fourierPowerDerivative (β s) (a s) k t)
  have hTop := isBigO_fourierRemainder_atTop (a := a) hβle hTopQ
  have hc : ContinuousOn (R k) (Ioi 0) := fun t ht =>
    (hasDerivAt_fourierRemainder hq β a m k ht).continuousAt.continuousWithinAt
  have hδ : -1 < β m - 1 - k := by linarith
  have hJk : Tendsto (J k) (𝓝[>] 0) (𝓝 M) :=
    tendsto_dampedFourierIntegral hc
      (integrableOn_Ioc_of_isBigO_rpow hδ (hc.locallyIntegrableOn measurableSet_Ioi)
        (hZero k le_rfl))
      x (tendsto_fourierRemainder_tail hq a hk hβle x hLk) fun ε hε =>
        integrableOn_dampedFourierMode_mul hε x hc hδ (hZero k le_rfl) k (hTop k)
  have hq₀ : -1 < β 0 - 1 := by linarith [hβpos 0]
  have hqc := hq.continuousOn
  have hAbs (ε : ℝ) (hε : 0 < ε) : IntegrableOn (fun t => dampedFourierMode ε x t * q t) (Ioi 0) :=
    integrableOn_dampedFourierMode_mul hε x hqc hq₀ hZeroQ 0
      (by simpa only [iteratedDeriv_zero, pow_zero] using hTopQ 0)
  have hJq := tendsto_dampedFourierIntegral hqc
    (integrableOn_Ioc_of_isBigO_rpow hq₀ (hqc.locallyIntegrableOn measurableSet_Ioi) hZeroQ)
    x hL hAbs
  have hJ0 := (hJq.sub (tendsto_damped_fourier_powers hβpos a m hx)).congr' (f₂ := J 0) ?_
  · have hz : -(I * (x : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne'))
    have hlim : Tendsto (fun ε : ℝ => (((ε : ℂ) - I * x)⁻¹) ^ k) (𝓝[>] 0)
        (𝓝 ((-(I * (x : ℂ)))⁻¹ ^ k)) := by
      have h : ContinuousAt (fun ε : ℝ => (ε : ℂ) - I * x) 0 :=
        (continuous_ofReal.continuousAt (x := (0 : ℝ))).fun_sub
        (continuousAt_const (y := I * (x : ℂ)))
      have hi : ContinuousAt (fun ε : ℝ => ((ε : ℂ) - I * x)⁻¹ ^ k) 0 :=
        (h.inv₀ (by simpa only [ofReal_zero, zero_sub] using hz)).pow k
      simpa only [ofReal_zero, zero_sub, Pi.pow_apply, Pi.inv_apply] using
        hi.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hJ0 ((hlim.mul hJk).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (dampedFourierIntegral_remainder_eq_const_mul hq hβm hZero
      (fun j _ => hTop j) hε x).symm
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hModel : IntegrableOn (fun t => dampedFourierMode ε x t *
        ∑ s ∈ range m, t ^ (β s - 1) • a s) (Ioi 0) := by
      simp_rw [mul_sum]
      exact integrable_finsetSum _ fun s _ =>
        integrableOn_dampedFourierMode_mul_power hε (hβpos s) x (a s)
    rw [← integral_sub (hAbs ε hε) hModel]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [R, fourierRemainder_zero, mul_sub]

/-- At the selected cut the expansion error is `O(x^-k)`. -/
private lemma isBigO_fourierWatson_cut {q : ℝ → ℂ} (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    {β : ℕ → ℝ} (hβpos : ∀ s, 0 < β s) {a : ℕ → ℂ} {m k : ℕ} (hk : 0 < k)
    (hβle : ∀ s < m, β s ≤ k) (hβm : (k : ℝ) < β m)
    (hZeroQ : q =O[𝓝[>] 0] fun t => t ^ (β 0 - 1))
    (hTopQ : ∀ j, iteratedDeriv j q =O[atTop] (fun _ : ℝ => (1 : ℝ)))
    (hZero : ∀ j ≤ k, fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ (β m - 1 - j))
    {x₀ : ℝ} {L : ℕ → ℝ → ℂ}
    (hL : ∀ j, TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv j q t) (L j) atTop (Ici x₀)) :
    (fun x => ((∫ t in (0 : ℝ)..1, fourierMode x t * q t) + L 0 x) -
      ∑ s ∈ range m, fourierPowerMoment (β s) (a s) x) =O[atTop] fun x : ℝ => x ^ (-(k : ℝ)) := by
  obtain ⟨B, hB, hnorm⟩ := exists_norm_fourierRemainder_limit_le (β := β) (m := m) (a := a) (hL k)
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop x₀] with x hx hx₀
  have hL₀ : Tendsto (fun T => ∫ t in (1 : ℝ)..T, fourierMode x t * q t) atTop (𝓝 (L 0 x)) := by
    simpa only [iteratedDeriv_zero] using (hL 0).tendsto_at (show x ∈ Ici x₀ from hx₀)
  have he := fourierWatson_cut_eq hq hβpos hk hβle hβm hZeroQ hTopQ hZero hx hL₀
    ((hL k).tendsto_at (show x ∈ Ici x₀ from hx₀))
  rw [he, norm_mul, norm_pow, norm_inv, norm_neg, norm_mul, norm_I, one_mul, norm_real,
    Real.norm_of_nonneg hx.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hnorm x hx₀) (Real.rpow_nonneg hx.le _)

/-- A monotone sequence of positive endpoint powers is ordered by decay at infinity. -/
private lemma isBigO_neg_rpow_atTop {p q : ℝ} (h : p ≤ q) :
    (fun x : ℝ => x ^ (-q)) =O[atTop] fun x => x ^ (-p) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] using
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg h)

/-- The finite difference between two cuts is bounded by the first omitted power. -/
private lemma isBigO_fourierPowerMoment_sum_Ico {β : ℕ → ℝ} (hβ : Monotone β)
    (a : ℕ → ℂ) (N m : ℕ) :
    (fun x => ∑ s ∈ Ico N m, fourierPowerMoment (β s) (a s) x)
      =O[atTop] fun x : ℝ => x ^ (-β N) := by
  refine IsBigO.fun_sum fun s hs => ?_
  have h : (fun x => fourierPowerMoment (β s) (a s) x) =O[atTop]
      fun x : ℝ => x ^ (-β s) := by
    let C := ‖Complex.exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * a s‖
    refine IsBigO.of_bound C (Eventually.of_forall fun x => ?_)
    unfold fourierPowerMoment C
    rw [mul_right_comm _ _ (a s), norm_mul, norm_real]
  exact h.trans (isBigO_neg_rpow_atTop (hβ (mem_Ico.mp hs).1))

/-- Fourier analogue of Watson's lemma. A smooth amplitude on the positive half-line whose
derivatives have the termwise differentiated power expansion at zero has a Fourier expansion at
positive infinite frequency, provided its derivative-weighted Fourier tails converge uniformly
on a right half-line of frequencies. Each exponent `β s - 1` of the amplitude contributes the
factor `exp (β s * π * I / 2) * Γ (β s)` to the transform coefficient. -/
theorem hasAsymptoticExpansion_improperFourier_of_rpow_derivatives {q : ℝ → ℂ}
    (hq : ContDiffOn ℝ ∞ q (Ioi 0)) {β : ℕ → ℝ} (hβ0 : 0 < β 0)
    (hβmono : Monotone β) (hβtop : Tendsto β atTop atTop) {a : ℕ → ℂ}
    (hexp : ∀ j : ℕ, HasAsymptoticExpansion (𝓝[>] 0)
      (fun s (t : ℝ) => t ^ (β s - 1 - j))
      (fun s => (descPochhammer ℝ j).eval (β s - 1) • a s) (iteratedDeriv j q))
    {x₀ : ℝ} {L : ℕ → ℝ → ℂ}
    (hunif : ∀ j, TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, Complex.exp (I * x * t) * iteratedDeriv j q t) (L j) atTop (Ici x₀)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => x ^ (-β s))
      (fun s => Complex.exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * a s)
      (fun x => (∫ t in (0 : ℝ)..1, Complex.exp (I * x * t) * q t) + L 0 x) := by
  apply HasAsymptoticExpansion.of_isBigO
  intro N
  have hβpos s : 0 < β s := hβ0.trans_le (hβmono (Nat.zero_le s))
  have hZeroQ : q =O[𝓝[>] 0] fun t => t ^ (β 0 - 1) := by
    simpa only [iteratedDeriv_zero, range_zero, sum_empty, sub_zero, Nat.cast_zero] using
      (hexp 0).isBigO 0
  have hTopQ (j : ℕ) : iteratedDeriv j q =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine isBigO_of_tendsto_fourier_mul_and_deriv (x := x₀) (f' := iteratedDeriv (j + 1) q) ?_
      (contDiffOn_iteratedDeriv_isOpen isOpen_Ioi hq (j + 1)).continuousOn
      ((hunif j).tendsto_at (show x₀ ∈ Ici x₀ from le_rfl))
      ((hunif (j + 1)).tendsto_at (show x₀ ∈ Ici x₀ from le_rfl))
    intro t ht
    rw [iteratedDeriv_succ]
    have hs := (contDiffOn_iteratedDeriv_isOpen isOpen_Ioi hq j).differentiableOn (by simp)
    exact (hs.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  obtain ⟨k, hk⟩ := exists_nat_gt (β N)
  have hkpos : 0 < k := by exact_mod_cast (hβpos N).trans hk
  have hex : ∃ m, (k : ℝ) < β m := (hβtop.eventually (eventually_gt_atTop (k : ℝ))).exists
  classical
  let m := Nat.find hex
  have hβm : (k : ℝ) < β m := Nat.find_spec hex
  have hβle (s : ℕ) (hs : s < m) : β s ≤ k := not_lt.mp (Nat.find_min hex hs)
  have hNm : N ≤ m := le_of_not_gt fun h => (hβm.trans_le (hβmono h.le)).not_gt hk
  have hZero (j : ℕ) (_hj : j ≤ k) :
      fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ (β m - 1 - j) := by
    refine ((hexp j).isBigO m).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    simp only [fourierRemainder, fourierPowerDerivative, smul_smul, mul_comm]
  have hCut := (isBigO_fourierWatson_cut hq hβpos hkpos hβle hβm hZeroQ hTopQ hZero hunif).trans
    (isBigO_neg_rpow_atTop hk.le)
  refine (hCut.add (isBigO_fourierPowerMoment_sum_Ico hβmono a N m)).congr'
    (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change _ - (∑ s ∈ range m, fourierPowerMoment (β s) (a s) x) +
      (∑ s ∈ Ico N m, fourierPowerMoment (β s) (a s) x) = _
  rw [← sum_range_add_sum_Ico _ hNm, sub_add_eq_sub_sub, sub_add_cancel]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [fourierPowerMoment, Complex.real_smul]
  ring

/-- A first-order Taylor bound estimates the derivative by a difference over a short interval. -/
private lemma norm_deriv_le_difference_of_norm_iteratedDeriv_two_le {f : ℝ → ℂ}
    {t h C : ℝ} (hh : 0 < h) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (ht : 0 < t)
    (hC : ∀ y ∈ Icc t (t + h), ‖iteratedDeriv 2 f y‖ ≤ C) :
    h * ‖deriv f t‖ ≤ ‖f (t + h)‖ + ‖f t‖ + C * h ^ 2 := by
  have hsub : Icc t (t + h) ⊆ Ioi 0 := fun _ hy => ht.trans_le hy.1
  have hud := uniqueDiffOn_Icc (show t < t + h by linarith)
  have heq (j : ℕ) (y : ℝ) (hy : y ∈ Icc t (t + h)) :
      iteratedDerivWithin j f (Icc t (t + h)) y = iteratedDeriv j f y :=
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hf.contDiffAt (Ioi_mem_nhds (hsub hy))).of_le (by simp)) hy
  have he := taylor_mean_remainder_bound (n := 1)
    (((hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).mono hsub))
    (right_mem_Icc.mpr (by linarith : t ≤ t + h)) fun y hy => by rw [heq 2 y hy]; exact hC y hy
  have h' : ‖f (t + h) - (f t + h • deriv f t)‖ ≤ C * h ^ 2 := by
    simpa [taylorWithinEval_succ, heq 1 t (left_mem_Icc.mpr (by linarith : t ≤ t + h)),
      iteratedDeriv_one] using he
  have hnorm := norm_sub_le (f (t + h) - f t) (f (t + h) - (f t + h • deriv f t))
  rw [show f (t + h) - f t - (f (t + h) - (f t + h • deriv f t)) = h • deriv f t by abel,
    norm_smul, Real.norm_of_nonneg hh.le] at hnorm
  linarith [norm_sub_le (f (t + h)) (f t)]

/-- Real powers at two positive points within a factor of two are comparable. -/
private lemma rpow_le_const_mul_rpow_of_le_dilate {t y : ℝ} (ht : 0 < t)
    (hty : t ≤ y) (hy : y ≤ 2 * t) (p : ℝ) :
    y ^ p ≤ 2 ^ max p 0 * t ^ p := by
  rcases le_or_gt p 0 with hp | hp
  · rw [max_eq_right hp, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_nonpos ht hty hp
  · rw [max_eq_left hp.le, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    exact Real.rpow_le_rpow (ht.le.trans hty) hy hp.le

/-- The stronger vanishing power is bounded by the weaker one near zero. -/
private lemma isBigO_rpow_nhdsGT_zero_of_le_exponent {p q : ℝ} (hpq : p ≤ q) :
    (fun t : ℝ => t ^ q) =O[𝓝[>] 0] fun t => t ^ p := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] using
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hpq

/-- Balancing the zeroth and second derivative bounds controls the first derivative. -/
private lemma isBigO_deriv_rpow_of_isBigO_of_iteratedDeriv_two {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {b r : ℝ} (hr : 1 ≤ r)
    (h₀ : f =O[𝓝[>] 0] fun t => t ^ (b + r))
    (h₂ : iteratedDeriv 2 f =O[𝓝[>] 0] fun t => t ^ (b - r)) :
    deriv f =O[𝓝[>] 0] fun t => t ^ b := by
  obtain ⟨A, hA, h₀⟩ := h₀.exists_pos
  obtain ⟨B, hB, h₂⟩ := h₂.exists_pos
  obtain ⟨δ, hδ, hbounds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₀.bound.and h₂.bound)
  let K := A * (2 ^ max (b + r) 0 + 1) + B * 2 ^ max (b - r) 0
  refine IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos hδ))] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
  have htδ : 2 * t < δ := by linarith [ht.2.trans_le (min_le_right 1 (δ / 2))]
  let h := t ^ r
  have hh : 0 < h := Real.rpow_pos_of_pos ht0 _
  have hht : h ≤ t := by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hr
  have hlocal (y : ℝ) (hy : y ∈ Icc t (t + h)) :
      ‖f y‖ ≤ A * (2 ^ max (b + r) 0 * t ^ (b + r)) ∧
        ‖iteratedDeriv 2 f y‖ ≤ B * (2 ^ max (b - r) 0 * t ^ (b - r)) := by
    have hy2 : y ≤ 2 * t := hy.2.trans (by linarith)
    have hy₀ : 0 < y := ht0.trans_le hy.1
    have hb := hbounds (show y ∈ Ioo 0 δ from ⟨hy₀, hy2.trans_lt htδ⟩)
    simp only [Set.mem_ofPred, Real.norm_of_nonneg (Real.rpow_nonneg hy₀.le _)] at hb
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_left
      (rpow_le_const_mul_rpow_of_le_dilate ht0 hy.1 hy2 _) hA.le),
      hb.2.trans (mul_le_mul_of_nonneg_left
        (rpow_le_const_mul_rpow_of_le_dilate ht0 hy.1 hy2 _) hB.le)⟩
  have hft := (hbounds (show t ∈ Ioo 0 δ from ⟨ht0, by linarith⟩)).1
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at hft
  have hb := norm_deriv_le_difference_of_norm_iteratedDeriv_two_le hh hf ht0
    (fun y hy => (hlocal y hy).2)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  apply le_of_mul_le_mul_left _ hh
  calc
    h * ‖deriv f t‖ ≤ _ := hb
    _ ≤ A * (2 ^ max (b + r) 0 * t ^ (b + r)) + A * t ^ (b + r) +
        B * (2 ^ max (b - r) 0 * t ^ (b - r)) * h ^ 2 :=
      add_le_add (add_le_add
        (hlocal (t + h) (right_mem_Icc.mpr (by linarith))).1 hft) le_rfl
    _ = h * (K * t ^ b) := by
      rw [Real.rpow_add ht0, Real.rpow_sub ht0]
      dsimp only [K, h]
      field_simp [hh.ne']

/-- Subtracting a finite sum of power derivatives preserves smoothness on the half-line. -/
private lemma contDiffOn_fourierRemainder {q : ℝ → ℂ} (hq : ContDiffOn ℝ ∞ q (Ioi 0))
    (β : ℕ → ℝ) (a : ℕ → ℂ) (m j : ℕ) :
    ContDiffOn ℝ ∞ (fourierRemainder q β a m j) (Ioi 0) := by
  apply (contDiffOn_iteratedDeriv_isOpen isOpen_Ioi hq j).sub
  refine ContDiffOn.sum fun s _ => ?_
  change ContDiffOn ℝ ∞ (fun t =>
    (descPochhammer ℝ j).eval (β s - 1) • (t ^ (β s - 1 - j) • a s)) (Ioi 0)
  have he : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ (β s - 1 - j)) (Ioi 0) :=
    fun t ht => ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt)
  exact (he.smul contDiffOn_const).const_smul _

/-- A model derivative is bounded by each weaker power at zero. -/
private lemma isBigO_fourierPowerDerivative_nhdsGT_zero {β p : ℝ} (a : ℂ) (j : ℕ)
    (hp : p ≤ β - 1 - j) :
    fourierPowerDerivative β a j =O[𝓝[>] 0] fun t => t ^ p := by
  refine (IsBigO.of_bound (‖(descPochhammer ℝ j).eval (β - 1)‖ * ‖a‖)
    (g := fun t => t ^ (β - 1 - j)) (Eventually.of_forall fun t : ℝ => ?_)).trans
    (isBigO_rpow_nhdsGT_zero_of_le_exponent hp)
  simp only [fourierPowerDerivative, norm_smul]
  exact le_of_eq (by ring)

/-- At a fixed derivative order, all finite residuals have a common power bound at zero. -/
private lemma exists_isBigO_fourierRemainder_nhdsGT_zero {q : ℝ → ℂ}
    {β : ℕ → ℝ} (hβ : Monotone β) (a : ℕ → ℂ)
    (hQ : ∀ j, ∃ d : ℝ, iteratedDeriv j q =O[𝓝[>] 0] fun t => t ^ d) (j : ℕ) :
    ∃ d : ℝ, ∀ m, fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ d := by
  obtain ⟨d, hd⟩ := hQ j
  refine ⟨min d (β 0 - 1 - j), fun m => ?_⟩
  refine (hd.trans (isBigO_rpow_nhdsGT_zero_of_le_exponent (min_le_left _ _))).sub ?_
  refine IsBigO.fun_sum fun s _ => isBigO_fourierPowerDerivative_nhdsGT_zero (a s) j ?_
  linarith [hβ (Nat.zero_le s), min_le_right d (β 0 - 1 - j)]

/-- Taking sufficiently many terms gives arbitrarily strong decay of each fixed derivative. -/
private lemma eventually_isBigO_fourierRemainder_of_rpow_expansion {q : ℝ → ℂ}
    (hq : ContDiffOn ℝ ∞ q (Ioi 0)) {β : ℕ → ℝ} (hβ : Monotone β)
    (hβtop : Tendsto β atTop atTop) {a : ℕ → ℂ}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun s (t : ℝ) => t ^ (β s - 1)) a q)
    (hQ : ∀ j, ∃ d : ℝ, iteratedDeriv j q =O[𝓝[>] 0] fun t => t ^ d) :
    ∀ j (b : ℝ), ∀ᶠ m in atTop,
      fourierRemainder q β a m j =O[𝓝[>] 0] fun t => t ^ b := by
  intro j
  induction j with
  | zero =>
    intro b
    filter_upwards [hβtop.eventually (eventually_ge_atTop (b + 1))] with m hm
    refine ((hexp.isBigO m).trans
      (isBigO_rpow_nhdsGT_zero_of_le_exponent (by linarith : b ≤ β m - 1))).congr'
      (Eventually.of_forall fun t => (fourierRemainder_zero q β a m t).symm) EventuallyEq.rfl
  | succ j ih =>
    intro b
    obtain ⟨d, hd⟩ := exists_isBigO_fourierRemainder_nhdsGT_zero hβ a hQ (j + 2)
    let r := max 1 (b - d)
    filter_upwards [ih (b + r)] with m hm
    have hc := contDiffOn_fourierRemainder hq β a m j
    have h₁ : deriv (fourierRemainder q β a m j) =ᶠ[𝓝[>] 0] fourierRemainder q β a m (j + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hasDerivAt_fourierRemainder hq β a m j ht).deriv
    have h₂ : iteratedDeriv 2 (fourierRemainder q β a m j) =ᶠ[𝓝[>] 0]
        fourierRemainder q β a m (j + 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      calc
        deriv (deriv (fourierRemainder q β a m j)) t =
            deriv (fourierRemainder q β a m (j + 1)) t := by
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with u hu
          exact (hasDerivAt_fourierRemainder hq β a m j hu).deriv
        _ = _ := (hasDerivAt_fourierRemainder hq β a m (j + 1) ht).deriv
    have hd' : b - r ≤ d := by linarith [le_max_right 1 (b - d)]
    exact (isBigO_deriv_rpow_of_isBigO_of_iteratedDeriv_two hc (le_max_left _ _) hm
      (((hd m).trans (isBigO_rpow_nhdsGT_zero_of_le_exponent hd')).congr' h₂.symm
        EventuallyEq.rfl)).congr' h₁ EventuallyEq.rfl

/-- A power expansion can be differentiated termwise if all derivatives of the amplitude
have power bounds at zero and the exponents tend to infinity. -/
theorem HasAsymptoticExpansion.iteratedDeriv_rpow_of_isBigO {q : ℝ → ℂ}
    (hq : ContDiffOn ℝ ∞ q (Ioi 0)) {β : ℕ → ℝ} (hβ : Monotone β)
    (hβtop : Tendsto β atTop atTop) {a : ℕ → ℂ}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun s (t : ℝ) => t ^ (β s - 1)) a q)
    (hQ : ∀ j, ∃ d : ℝ, iteratedDeriv j q =O[𝓝[>] 0] fun t => t ^ d) (j : ℕ) :
    HasAsymptoticExpansion (𝓝[>] 0) (fun s (t : ℝ) => t ^ (β s - 1 - j))
      (fun s => (descPochhammer ℝ j).eval (β s - 1) • a s) (iteratedDeriv j q) := by
  apply HasAsymptoticExpansion.of_isBigO
  intro N
  obtain ⟨m, hm, hNm⟩ := ((eventually_isBigO_fourierRemainder_of_rpow_expansion hq hβ hβtop
    hexp hQ j (β N - 1 - j)).and (eventually_ge_atTop N)).exists
  have hTail : (fun t => ∑ s ∈ Ico N m, fourierPowerDerivative (β s) (a s) j t)
      =O[𝓝[>] 0] fun t => t ^ (β N - 1 - j) := by
    refine IsBigO.fun_sum fun s hs => isBigO_fourierPowerDerivative_nhdsGT_zero (a s) j ?_
    linarith [hβ (mem_Ico.mp hs).1]
  refine (hm.add hTail).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  simp only [fourierRemainder, ← sum_range_add_sum_Ico _ hNm, sub_add_eq_sub_sub,
    sub_add_cancel]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [fourierPowerDerivative, smul_smul, mul_comm]

/-- A continuous amplitude with finite one-sided endpoint limits is interval-integrable. -/
private lemma intervalIntegrable_of_tendsto_endpoints {q : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hq : ContinuousOn q (Ioo 0 B)) {A C : ℂ}
    (hA : Tendsto q (𝓝[>] 0) (𝓝 A)) (hC : Tendsto q (𝓝[<] B) (𝓝 C)) :
    IntervalIntegrable q volume 0 B := by
  let Q := extendFrom (Ioo 0 B) q
  have hQ : ContinuousOn Q (Icc 0 B) := continuousOn_Icc_extendFrom_Ioo hq hA hC
  refine (intervalIntegrable_congr_uIoo (g := Q) ?_).mpr ?_
  · rw [uIoo_of_lt hB]
    exact fun t ht => (extendFrom_extends hq t ht).symm
  · rw [← uIcc_of_le hB.le] at hQ
    exact hQ.intervalIntegrable

/-- Integration by parts with a vanishing left endpoint and a finite right endpoint. -/
private lemma integral_fourier_eq_endpoint_add_deriv {q : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 B)) {A C : ℂ}
    (h0 : Tendsto q (𝓝[>] 0) (𝓝 0)) (hBq : Tendsto q (𝓝[<] B) (𝓝 A))
    (h0d : Tendsto (deriv q) (𝓝[>] 0) (𝓝 0)) (hBd : Tendsto (deriv q) (𝓝[<] B) (𝓝 C))
    {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioo 0 B, fourierMode x t * q t) =
      -(I / x) * (fourierMode x B * A) + (I / x) *
        (∫ t in Ioo 0 B, fourierMode x t * deriv q t) := by
  let Q := extendFrom (Ioo 0 B) q
  have hQc : ContinuousOn Q (uIcc 0 B) := by
    rw [Set.uIcc_of_le hB.le]
    exact continuousOn_Icc_extendFrom_Ioo hq.continuousOn h0 hBq
  have hQ0 : Q 0 = 0 := by
    apply extendFrom_eq
    · rw [closure_Ioo hB.ne]; exact left_mem_Icc.mpr hB.le
    · rwa [nhdsWithin_Ioo_eq_nhdsGT hB]
  have hQB : Q B = A := by
    apply extendFrom_eq
    · rw [closure_Ioo hB.ne]; exact right_mem_Icc.mpr hB.le
    · rwa [nhdsWithin_Ioo_eq_nhdsLT hB]
  have hQd (t : ℝ) (ht : t ∈ Ioo (min 0 B) (max 0 B)) : HasDerivAt Q (deriv q t) t := by
    have ht' : t ∈ Ioo 0 B := by simpa only [min_eq_left hB.le, max_eq_right hB.le] using ht
    refine ((hq.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds ht'.1 ht'.2)).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact extendFrom_extends hq.continuousOn s hs
  have hu : Continuous (fourierMode x) := by unfold fourierMode; fun_prop
  have hdu : Continuous (fun t => I * (x : ℂ) * fourierMode x t) := hu.const_mul _
  have hqi := intervalIntegrable_of_tendsto_endpoints hB
    (hq.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).continuousOn h0d hBd
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu.continuousOn hQc (fun t _ => hasDerivAt_fourierMode x t) hQd
    (hdu.intervalIntegrable 0 B) hqi
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hQB, hQ0, mul_zero, sub_zero,
    intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo] at hibp
  have he : (∫ t in Ioo 0 B, fourierMode x t * Q t) =
      ∫ t in Ioo 0 B, fourierMode x t * q t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [show Q t = q t from extendFrom_extends hq.continuousOn t ht]
  rw [he] at hibp
  field_simp [ofReal_ne_zero.mpr hx.ne']
  linear_combination (-I) * hibp + ((∫ t in Ioo 0 B, fourierMode x t * q t) * x) * I_sq

/-- Repeated integration by parts at the regular right endpoint. -/
private lemma fourierIntegral_right_partial_sum {q : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 B)) {L : ℕ → ℂ}
    (h0 : ∀ j, Tendsto (iteratedDeriv j q) (𝓝[>] 0) (𝓝 0))
    (hL : ∀ j, Tendsto (iteratedDeriv j q) (𝓝[<] B) (𝓝 (L j))) {x : ℝ} (hx : 0 < x)
    (k : ℕ) :
    (∫ t in Ioo 0 B, fourierMode x t * q t) =
      -fourierMode x B * (∑ j ∈ range k, L j * (I / x) ^ (j + 1)) +
        (I / x) ^ k * (∫ t in Ioo 0 B, fourierMode x t * iteratedDeriv k q t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : ContDiffOn ℝ ∞ (iteratedDeriv k q) (Ioo 0 B) :=
      contDiffOn_iteratedDeriv_isOpen isOpen_Ioo hq k
    rw [ih, sum_range_succ, integral_fourier_eq_endpoint_add_deriv hB hC (h0 k) (hL k)
      (by rw [← iteratedDeriv_succ]; exact h0 (k + 1))
      (by rw [← iteratedDeriv_succ]; exact hL (k + 1)) hx, ← iteratedDeriv_succ, pow_succ]
    ring

/-- The truncated right endpoint expansion has the first omitted-order error. -/
private lemma isBigO_fourierIntegral_right {q : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 B)) {L : ℕ → ℂ}
    (h0 : ∀ j, Tendsto (iteratedDeriv j q) (𝓝[>] 0) (𝓝 0))
    (hL : ∀ j, Tendsto (iteratedDeriv j q) (𝓝[<] B) (𝓝 (L j))) (M : ℕ) :
    (fun x : ℝ => (∫ t in Ioo 0 B, fourierMode x t * q t) +
      fourierMode x B * (∑ j ∈ range M, L j * (I / x) ^ (j + 1))) =O[atTop]
      fun x : ℝ => x ^ (-((M : ℝ) + 1)) := by
  let C := ∫ t in Ioo 0 B, ‖iteratedDeriv (M + 1) q t‖
  refine IsBigO.of_bound (‖L M‖ + C) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have he := fourierIntegral_right_partial_sum hB hq h0 hL hx (M + 1)
  have he' : (∫ t in Ioo 0 B, fourierMode x t * q t) +
      fourierMode x B * (∑ j ∈ range M, L j * (I / x) ^ (j + 1)) =
      (I / x : ℂ) ^ (M + 1) *
        ((∫ t in Ioo 0 B, fourierMode x t * iteratedDeriv (M + 1) q t) -
          fourierMode x B * L M) := by
    rw [he, sum_range_succ]
    ring
  have hnorm : ‖∫ t in Ioo 0 B, fourierMode x t * iteratedDeriv (M + 1) q t‖ ≤ C := by
    simpa only [C, norm_mul, norm_fourierMode, one_mul] using
      norm_integral_le_integral_norm
        (f := fun t => fourierMode x t * iteratedDeriv (M + 1) q t)
        (μ := volume.restrict (Ioo 0 B))
  rw [he', norm_mul, norm_pow, norm_div, norm_I, norm_real, Real.norm_of_nonneg hx.le,
    one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx.le,
    Nat.cast_add, Nat.cast_one, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), mul_comm _ (x ^ _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.rpow_nonneg hx.le _)
  rw [norm_mul, norm_fourierMode, one_mul, add_comm]
  exact add_le_add_right hnorm _

/-- Equality on a right neighborhood of an endpoint gives equality of the derivatives there. -/
private lemma iteratedDeriv_eventuallyEq_nhdsGT {f g : ℝ → ℂ} {a : ℝ}
    (h : f =ᶠ[𝓝[>] a] g) (j : ℕ) :
    iteratedDeriv j f =ᶠ[𝓝[>] a] iteratedDeriv j g := by
  obtain ⟨b, hb, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he hs

/-- Equality on a left neighborhood of an endpoint gives equality of the derivatives there. -/
private lemma iteratedDeriv_eventuallyEq_nhdsLT {f g : ℝ → ℂ} {a : ℝ}
    (h : f =ᶠ[𝓝[<] a] g) (j : ℕ) :
    iteratedDeriv j f =ᶠ[𝓝[<] a] iteratedDeriv j g := by
  obtain ⟨b, hb, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hb] with t ht
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact he hs

/-- Split the amplitude into one part supported near zero and another supported near the
right endpoint. The two parts agree with the amplitude in neighborhoods of their endpoints. -/
private lemma exists_fourierEndpoint_split {q : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hq : ContDiffOn ℝ ∞ q (Ioo 0 B)) :
    ∃ Q R : ℝ → ℂ, ContDiffOn ℝ ∞ Q (Ioi 0) ∧ ContDiffOn ℝ ∞ R (Ioo 0 B) ∧
      Q =ᶠ[𝓝[>] 0] q ∧ R =ᶠ[𝓝[>] 0] 0 ∧ R =ᶠ[𝓝[<] B] q ∧
      (∀ t ≥ min B 1, Q t = 0) ∧ EqOn q (fun t => Q t + R t) (Ioo 0 B) := by
  let ρ := min B 1 / 3
  have hρ : 0 < ρ := div_pos (lt_min hB zero_lt_one) (by norm_num)
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hχ : χ.rOut < min B 1 := by
    change 2 * ρ < min B 1
    rw [show min B 1 = ρ * 3 by dsimp [ρ]; ring]
    linarith
  have hχ0 (t : ℝ) (ht : χ.rOut ≤ t) : χ t = 0 := by
    refine χ.zero_of_le_dist ?_
    have ht0 : 0 ≤ t := (show 0 ≤ χ.rOut by dsimp [χ]; positivity).trans ht
    simpa only [dist_zero_right, Real.norm_of_nonneg ht0] using ht
  let Q : ℝ → ℂ := fun t => if t < B then χ t • q t else 0
  let R : ℝ → ℂ := fun t => (1 - χ t) • q t
  have hQzero (t : ℝ) (ht : χ.rOut ≤ t) : Q t = 0 := by
    simp [Q, hχ0 t ht]
  have hQc : ContDiffOn ℝ ∞ Q (Ioi 0) := by
    intro t ht
    rcases lt_or_ge t B with h | h
    · have hcont := χ.contDiffAt.smul (hq.contDiffAt (Ioo_mem_nhds ht h))
      refine (hcont.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [Q, show y < B from hy]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [Ioi_mem_nhds ((hχ.trans_le (min_le_left _ _)).trans_le h)] with y hy
      exact hQzero y hy.le
  refine ⟨Q, R, hQc, (contDiffOn_const.sub χ.contDiff.contDiffOn).smul hq, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [χ.eventuallyEq_one.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hB]
      with t ht htB
    simp [Q, htB.2, ht]
  · filter_upwards [χ.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with t ht
    simp [R, ht]
  · filter_upwards [Ioo_mem_nhdsLT (hχ.trans_le (min_le_left _ _))] with t ht
    simp [R, hχ0 t ht.1.le]
  · intro t ht
    exact hQzero t (hχ.le.trans ht)
  · intro t ht
    simp only [Q, R, ite_eq_left ht.2, ← add_smul, add_sub_cancel, one_smul]

/-- Every derivative of the left piece has an eventually zero Fourier tail. -/
private lemma tendstoUniformlyOn_fourierTail_zero {Q : ℝ → ℂ}
    (hQ : ∀ t ≥ 1, Q t = 0) (j : ℕ) :
    TendstoUniformlyOn (fun (T x : ℝ) =>
      ∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv j Q t) 0 atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT x hx
  have he : (∫ t in (1 : ℝ)..T, fourierMode x t * iteratedDeriv j Q t) = 0 := by
    rw [intervalIntegral.integral_of_le hT]
    refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun t ht => ?_).trans
      (by simp)
    have hz : iteratedDeriv j Q t = 0 := by
      have hh : Q =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact hQ s hs.le
      rw [hh.iteratedDeriv_eq, iteratedDeriv_const]
      simp
    rw [hz, mul_zero]
  simpa only [he, Pi.zero_apply, dist_self] using hε

/-- The left Fourier piece has the power expansion of the original amplitude. -/
private lemma hasAsymptoticExpansion_fourierEndpoint_left {q Q : ℝ → ℂ} {B : ℝ}
    (hQc : ContDiffOn ℝ ∞ Q (Ioi 0)) (hQ : ∀ t ≥ min B 1, Q t = 0)
    (he : Q =ᶠ[𝓝[>] 0] q) {β : ℕ → ℝ} (hβ0 : 0 < β 0) (hβ : Monotone β)
    (hβtop : Tendsto β atTop atTop) {a : ℕ → ℂ}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun s (t : ℝ) => t ^ (β s - 1)) a q)
    (hQd : ∀ j, ∃ d : ℝ, iteratedDeriv j q =O[𝓝[>] 0] fun t => t ^ d) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => x ^ (-β s))
      (fun s => Complex.exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * a s)
      (fun x => ∫ t in Ioo 0 B, fourierMode x t * Q t) := by
  have hQexp := hexp.congr' he.symm
  have hQd' (j : ℕ) : ∃ d : ℝ, iteratedDeriv j Q =O[𝓝[>] 0] fun t => t ^ d := by
    obtain ⟨d, hd⟩ := hQd j
    exact ⟨d, hd.congr' (iteratedDeriv_eventuallyEq_nhdsGT he j).symm EventuallyEq.rfl⟩
  have hFull := hasAsymptoticExpansion_improperFourier_of_rpow_derivatives hQc
    hβ0 hβ hβtop (hQexp.iteratedDeriv_rpow_of_isBigO hQc hβ hβtop hQd')
    (L := fun _ _ => 0) (fun j => tendstoUniformlyOn_fourierTail_zero (fun t ht =>
      hQ t ((min_le_right B 1).trans ht)) j)
  refine hFull.congr' (Eventually.of_forall fun x => ?_)
  simp only [add_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hf (C : ℝ) (hC : min B 1 ≤ C) :
      (∫ t in Ioo 0 C, fourierMode x t * Q t) = ∫ t in Ioi 0, fourierMode x t * Q t := by
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioo_subset_Ioi_self ?_
    intro t ht
    have hCt : C ≤ t := le_of_not_gt fun h => ht.2 ⟨ht.1, h⟩
    rw [hQ t (hC.trans hCt), mul_zero]
  exact (hf 1 (min_le_right _ _)).trans (hf B (min_le_left _ _)).symm

/-- A unit-modulus Fourier kernel preserves integrability of an amplitude. -/
private lemma integrableOn_fourierMode_mul {q : ℝ → ℂ} {S : Set ℝ}
    (hq : IntegrableOn q S) (x : ℝ) :
    IntegrableOn (fun t => fourierMode x t * q t) S := by
  have he : Continuous (fourierMode x) := by unfold fourierMode; fun_prop
  exact Integrable.mono hq (he.aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (Eventually.of_forall fun t => by simp only [norm_mul, norm_fourierMode, one_mul, le_rfl])

/-- The finite integral splits as the sum of the two localized integrals. -/
private lemma fourierIntegral_split_eq {q Q R : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hQc : ContDiffOn ℝ ∞ Q (Ioi 0)) (hRc : ContDiffOn ℝ ∞ R (Ioo 0 B))
    (hQ : ∀ t ≥ min B 1, Q t = 0) {L : ℂ}
    (hR0 : Tendsto R (𝓝[>] 0) (𝓝 0)) (hRB : Tendsto R (𝓝[<] B) (𝓝 L))
    (he : EqOn q (fun t => Q t + R t) (Ioo 0 B))
    {ρ : ℝ} (hρ : -1 < ρ) (hQb : Q =O[𝓝[>] 0] fun t => t ^ ρ) (x : ℝ) :
    (∫ t in Ioo 0 B, fourierMode x t * q t) =
      (∫ t in Ioo 0 B, fourierMode x t * Q t) + ∫ t in Ioo 0 B, fourierMode x t * R t := by
  have hQi₀ := integrableOn_Ioc_of_isBigO_rpow hρ
    (hQc.continuousOn.locallyIntegrableOn measurableSet_Ioi) hQb
  have hQi₁ : IntegrableOn Q (Ioi (1 : ℝ)) := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioi
    exact (hQ t ((min_le_right B 1).trans ht.le)).symm
  have hQi : IntegrableOn Q (Ioi 0) := by
    rw [show Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t 1 with ht1 | ht1
        · exact Or.inl ⟨ht, ht1⟩
        · exact Or.inr ht1
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact zero_lt_one.trans ht]
    exact hQi₀.union hQi₁
  have hRi : IntegrableOn R (Ioo 0 B) :=
    (intervalIntegrable_of_tendsto_endpoints hB hRc.continuousOn hR0 hRB).1.mono_set
      Ioo_subset_Ioc_self
  rw [← integral_add (integrableOn_fourierMode_mul (hQi.mono_set Ioo_subset_Ioi_self) x)
    (integrableOn_fourierMode_mul hRi x)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [he ht, mul_add]

/-- The Fourier integral over a finite interval has a power expansion at its singular left
endpoint and an integer-power expansion at its regular right endpoint. The left expansion
may be differentiated when every derivative has a power bound at zero. The right expansion
uses the finite derivative limits. -/
theorem isBigO_fourierIntegral_sub_endpoint_expansions {q : ℝ → ℂ} {B : ℝ}
    (hB : 0 < B) (hq : ContDiffOn ℝ ∞ q (Ioo 0 B)) {β : ℕ → ℝ} (hβ0 : 0 < β 0)
    (hβ : Monotone β) (hβtop : Tendsto β atTop atTop) {a : ℕ → ℂ}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun s (t : ℝ) => t ^ (β s - 1)) a q)
    (hqd : ∀ j, ∃ d : ℝ, iteratedDeriv j q =O[𝓝[>] 0] fun t => t ^ d) {L : ℕ → ℂ}
    (hL : ∀ j, Tendsto (iteratedDeriv j q) (𝓝[<] B) (𝓝 (L j))) (N M : ℕ) :
    (fun x : ℝ => (∫ t in Ioo 0 B, exp (I * x * t) * q t) -
        (∑ s ∈ range N, (x ^ (-β s)) •
          (exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * a s)) +
        exp (I * x * B) * (∑ s ∈ range M, L s * (I / x) ^ (s + 1))) =O[atTop]
      fun x : ℝ => x ^ (-β N) + x ^ (-((M : ℝ) + 1)) := by
  obtain ⟨Q, R, hQc, hRc, hQe, hR₀, hRB, hQt, he⟩ := exists_fourierEndpoint_split hB hq
  have h0 (j : ℕ) : Tendsto (iteratedDeriv j R) (𝓝[>] 0) (𝓝 0) := by
    refine (show Tendsto (iteratedDeriv j (0 : ℝ → ℂ)) (𝓝[>] 0) (𝓝 0) from ?_).congr'
      (iteratedDeriv_eventuallyEq_nhdsGT hR₀ j).symm
    have he : iteratedDeriv j (0 : ℝ → ℂ) = fun _ => 0 := by
      funext t
      change iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) t = 0
      simp
    rw [he]
    exact tendsto_const_nhds
  have hL' (j : ℕ) : Tendsto (iteratedDeriv j R) (𝓝[<] B) (𝓝 (L j)) :=
    (hL j).congr' (iteratedDeriv_eventuallyEq_nhdsLT hRB j).symm
  have hLeft := (hasAsymptoticExpansion_fourierEndpoint_left hQc hQt hQe
    hβ0 hβ hβtop hexp hqd).isBigO N
  have hRight := isBigO_fourierIntegral_right hB hRc h0 hL' M
  have hQb : Q =O[𝓝[>] 0] fun t => t ^ (β 0 - 1) := by
    simpa only [Finset.range_zero, sum_empty, sub_zero] using (hexp.congr' hQe.symm).isBigO 0
  have hSplit (x : ℝ) := fourierIntegral_split_eq hB hQc hRc hQt
    (by simpa only [iteratedDeriv_zero] using h0 0)
    (by simpa only [iteratedDeriv_zero] using hL' 0)
    he (by linarith : -1 < β 0 - 1) hQb x
  have hO (p r : ℝ) : (fun x : ℝ => x ^ p) =O[atTop] fun x : ℝ => x ^ p + x ^ r := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have hp := Real.rpow_nonneg hx p
    have hr := Real.rpow_nonneg hx r
    simp only [one_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (add_nonneg hp hr)]
    linarith
  have hRight' := hRight.trans ((hO (-((M : ℝ) + 1)) (-β N)).congr'
    EventuallyEq.rfl (Eventually.of_forall fun x => add_comm _ _))
  refine ((hLeft.trans (hO (-β N) (-((M : ℝ) + 1)))).add hRight').congr'
    (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change _ + _ =
    (∫ t in Ioo 0 B, fourierMode x t * q t) -
        (∑ s ∈ range N, (x ^ (-β s)) •
          (exp ((β s : ℂ) * π * I / 2) * Real.Gamma (β s) * a s)) +
        fourierMode x B * (∑ s ∈ range M, L s * (I / x) ^ (s + 1))
  rw [hSplit x]
  abel

end Asymptotics
