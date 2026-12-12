/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.IncrementSeries
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.ExpIntegrals.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Generalized sine and cosine integrals

The generalized sine and cosine integrals of DLMF §8.21 and their tails, the incomplete Gamma
representation of the tails, and their analytic dependence on the parameter.

## Main definitions

* `genSinIntOnLog`, `genCosIntOnLog`: the lower generalized sine and cosine integrals on the
  logarithmic plane, away from their parameter poles.
* `genSinIntTailOnLog`, `genCosIntTailOnLog`: the upper generalized integrals, entire in `a`.
* `genSinInt`, `genCosInt`, `genSinIntTail`, `genCosIntTail`: the principal branches for
  nonzero `z`.

## Main results

* `genUpperTrig_gamma`: the incomplete Gamma representation DLMF 8.21.1.
* `gamma_rotated_oscillatory_integral`: DLMF 8.21.3.
* `genSinIntTail_horizontal_integral`: DLMF 8.21.4.
* `genSinInt_parameter_analytic`, `genSinInt_parameter_residue`, `genCosInt_parameter_analytic`,
  `genCosInt_parameter_residue`, `differentiable_genSinIntTailOnLog_parameter`,
  `differentiable_genCosIntTailOnLog_parameter`: analytic dependence on the parameter.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- The generalized sine integral `si(a, z) = ∫₀^z t^{a-1} sin t dt` (DLMF §8.21) on the
logarithmic plane, by its series `z^a ∑_k (-1)^k z^{2k+1}/((2k+a+1)(2k+1)!)` at `z = e^w` with
`z^a = e^{aw}`. The series is the integral for `Re a > -1`; at the parameter poles
`a = -1, -3, -5, …` the vanishing denominator makes the corresponding term the junk value `0`. -/
@[expose]
def genSinIntOnLog (a w : ℂ) : ℂ :=
  exp (a*w)*∑' k : ℕ, (-1 : ℂ)^k*exp ((2*k+1 : ℂ)*w)/((2*k+a+1)*(2*k+1).factorial)

/-- The generalized cosine integral `ci(a, z) = ∫₀^z t^{a-1} cos t dt` (DLMF §8.21) on the
logarithmic plane, by its series `z^a ∑_k (-1)^k z^{2k}/((2k+a)(2k)!)` at `z = e^w` with
`z^a = e^{aw}`. The series is the integral for `Re a > 0`; at the parameter poles
`a = 0, -2, -4, …` the vanishing denominator makes the corresponding term the junk value `0`. -/
@[expose]
def genCosIntOnLog (a w : ℂ) : ℂ :=
  exp (a*w)*∑' k : ℕ, (-1 : ℂ)^k*exp ((2*k : ℂ)*w)/((2*k+a)*(2*k).factorial)

/-- The generalized upper sine integral `Si(a, z) = ∫_z^∞ t^{a-1} sin t dt` (DLMF §8.21) on the
logarithmic plane, through
`Si(a, z) = (e^{πia/2} Γ(a, z e^{-πi/2}) - e^{-πia/2} Γ(a, z e^{πi/2}))/(2i)` at
`z = e^w`, with `Γ(a, ·)` continued to the shifted sheets (`upperIncompleteGammaOnLog`).
It is entire in `a`. -/
@[expose]
def genSinIntTailOnLog (a w : ℂ) : ℂ :=
  (exp (π*I*a/2)*upperIncompleteGammaOnLog a (w-π*I/2)-exp (-π*I*a/2)*upperIncompleteGammaOnLog a
      (w+π*I/2))/(2*I)

/-- The generalized upper cosine integral `Ci(a, z) = ∫_z^∞ t^{a-1} cos t dt` (DLMF §8.21) on the
logarithmic plane, through
`Ci(a, z) = (e^{πia/2} Γ(a, z e^{-πi/2}) + e^{-πia/2} Γ(a, z e^{πi/2}))/2` at
`z = e^w`, with `Γ(a, ·)` continued to the shifted sheets (`upperIncompleteGammaOnLog`).
It is entire in `a`. -/
@[expose]
def genCosIntTailOnLog (a w : ℂ) : ℂ :=
  (exp (π*I*a/2)*upperIncompleteGammaOnLog a (w-π*I/2)+exp
      (-π*I*a/2)*upperIncompleteGammaOnLog a (w+π*I/2))/2

/-- `si(a, z)` (DLMF §8.21) on the principal branch, `genSinIntOnLog a (log z)` with the
principal logarithm. At `z = 0` Mathlib's `log 0 = 0` gives the junk value at `z = 1`. -/
@[expose]
def genSinInt (a z : ℂ) : ℂ :=
  genSinIntOnLog a (log z)

/-- `ci(a, z)` (DLMF §8.21) on the principal branch, `genCosIntOnLog a (log z)` with the
principal logarithm. At `z = 0` Mathlib's `log 0 = 0` gives the junk value at `z = 1`. -/
@[expose]
def genCosInt (a z : ℂ) : ℂ :=
  genCosIntOnLog a (log z)

/-- `Si(a, z)` (DLMF §8.21) on the principal branch, `genSinIntTailOnLog a (log z)` with the
principal logarithm. At `z = 0` Mathlib's `log 0 = 0` gives the junk value at `z = 1`. -/
@[expose]
def genSinIntTail (a z : ℂ) : ℂ :=
  genSinIntTailOnLog a (log z)

/-- `Ci(a, z)` (DLMF §8.21) on the principal branch, `genCosIntTailOnLog a (log z)` with the
principal logarithm. At `z = 0` Mathlib's `log 0 = 0` gives the junk value at `z = 1`. -/
@[expose]
def genCosIntTail (a z : ℂ) : ℂ :=
  genCosIntTailOnLog a (log z)

/-- DLMF 8.21.1 for the upper functions: for every complex `a`, `w` and `ε = ±1`,
`Ci(a, z) + εi Si(a, z) = e^{επia/2} Γ(a, z e^{-επi/2})` at `z = e^w`, with all functions on the
logarithmic plane. -/
@[dlmf 8.21.E1]
theorem genUpperTrig_gamma (a w : ℂ) {ε : ℝ} (hε : ε=1 ∨ ε = -1) :
    genCosIntTailOnLog a w+ε*I*genSinIntTailOnLog a w=exp (ε*π*I*a/2)*upperIncompleteGammaOnLog a
        (w-ε*π*I/2) := by
  rcases hε with rfl | rfl <;>
    simp only [genCosIntTailOnLog,genSinIntTailOnLog,Complex.ofReal_one,Complex.ofReal_neg,
      neg_mul,one_mul]
  all_goals field_simp; ring_nf

/-- Differentiability of the indicated parameterized function: `Differentiable ℂ (fun a =>
genSinIntTailOnLog a w)`. -/
theorem differentiable_genSinIntTailOnLog_parameter (w : ℂ) :
    Differentiable ℂ (fun a => genSinIntTailOnLog a w) := by
  have h1 := differentiable_upperIncompleteGammaOnLog_parameter (w-π*I/2)
  have h2 := differentiable_upperIncompleteGammaOnLog_parameter (w+π*I/2)
  exact (((by fun_prop : Differentiable ℂ fun a : ℂ => exp (π*I*a/2)).mul h1).sub
    ((by fun_prop : Differentiable ℂ fun a : ℂ => exp (-π*I*a/2)).mul h2)).div_const (2*I)

/-- Differentiability of the indicated parameterized function: `Differentiable ℂ (fun a =>
genCosIntTailOnLog a w)`. -/
theorem differentiable_genCosIntTailOnLog_parameter (w : ℂ) :
    Differentiable ℂ (fun a => genCosIntTailOnLog a w) := by
  have h1 := differentiable_upperIncompleteGammaOnLog_parameter (w-π*I/2)
  have h2 := differentiable_upperIncompleteGammaOnLog_parameter (w+π*I/2)
  exact (((by fun_prop : Differentiable ℂ fun a : ℂ => exp (π*I*a/2)).mul h1).add
    ((by fun_prop : Differentiable ℂ fun a : ℂ => exp (-π*I*a/2)).mul h2)).div_const 2

/-- Factorial decay controls the generalized trigonometric coefficients for every parameter;
totalized exceptional terms affect only finitely many coefficients. -/
theorem summable_genTrig_coeff (a z : ℂ) (ε : ℕ) :
    Summable (fun n : ℕ => (-1:ℂ)^n*z^(2*n+ε)/((2*n+ε).factorial*((2*n+ε:ℕ)+a))) := by
  have hd : Function.Injective (fun n : ℕ => 2*n+ε) := by intro n m h; dsimp only at h; omega
  apply Summable.of_norm_bounded_eventually_nat
    ((Real.summable_pow_div_factorial ‖z‖).comp_injective hd)
  obtain ⟨N,hN⟩ := exists_nat_gt (1+|a.re|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnr : (N:ℝ)≤n := by exact_mod_cast hn
  have he0 : (0:ℝ)≤ε := by positivity
  have hb : 1≤‖((2*n+ε:ℕ):ℂ)+a‖ := by
    calc
      1 ≤ (((2*n+ε:ℕ):ℂ)+a).re := by
        rw [add_re,Complex.natCast_re]
        push_cast
        linarith [le_abs_self (-a.re),abs_neg a.re]
      _ ≤ ‖((2*n+ε:ℕ):ℂ)+a‖ := Complex.re_le_norm _
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast]
  calc
    ‖z‖^(2*n+ε)/((2*n+ε).factorial*‖((2*n+ε:ℕ):ℂ)+a‖)
      ≤ ‖z‖^(2*n+ε)/((2*n+ε).factorial*1) := by gcongr
    _ = _ := by simp only [Function.comp_apply,mul_one]

/-- Terms of the generalized trigonometric series, with a finite set of indices removed. -/
@[expose]
noncomputable def GeneralizedTrigIntegrals.trigTerm (z : ℂ) (ε : ℕ) (s : Finset ℕ)
    (k : ℕ) (a : ℂ) : ℂ :=
  if k ∈ s then 0 else (-1:ℂ)^k*z^(2*k+ε)/(((2*k+ε).factorial : ℂ)*(((2*k+ε:ℕ):ℂ)+a))

/-- Summability of the modified trigonometric series for every parameter. -/
theorem GeneralizedTrigIntegrals.summable_trigTerm (z : ℂ) (ε : ℕ) (s : Finset ℕ) (a : ℂ) :
    Summable (fun k => GeneralizedTrigIntegrals.trigTerm z ε s k a) := by
  have h := (summable_genTrig_coeff a z ε).indicator ((↑s : Set ℕ)ᶜ)
  refine h.congr fun k => ?_
  simp only [GeneralizedTrigIntegrals.trigTerm, Set.indicator, Set.mem_compl_iff, Finset.mem_coe]
  split_ifs <;> rfl

/-- The modified trigonometric series is analytic in the parameter at every point which is
not a pole of a retained term. -/
theorem GeneralizedTrigIntegrals.trigTerm_analyticAt (z : ℂ) (ε : ℕ) (s : Finset ℕ) {a₀ : ℂ}
    (ha : ∀ k ∉ s, ((2*k+ε:ℕ):ℂ)+a₀ ≠ 0) :
    AnalyticAt ℂ (fun a => ∑' k, GeneralizedTrigIntegrals.trigTerm z ε s k a) a₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  obtain ⟨K, hK⟩ := exists_nat_gt (‖a₀‖+1)
  have hsplit : (fun a => ∑' k, GeneralizedTrigIntegrals.trigTerm z ε s k a) = fun a =>
      (∑ k ∈ Finset.range K, GeneralizedTrigIntegrals.trigTerm z ε s k a) + ∑' j,
          GeneralizedTrigIntegrals.trigTerm z ε s (j+K) a := by
    funext a; exact ((GeneralizedTrigIntegrals.summable_trigTerm z ε s
        a).sum_add_tsum_nat_add K).symm
  rw [hsplit]
  -- each term is differentiable where its denominator does not vanish
  have hterm : ∀ k, ∀ a, (k ∉ s → ((2*k+ε:ℕ):ℂ)+a ≠ 0) →
      DifferentiableAt ℂ (fun a => GeneralizedTrigIntegrals.trigTerm z ε s k a) a := by
    intro k a h
    unfold GeneralizedTrigIntegrals.trigTerm
    by_cases hk : k ∈ s
    · simp only [hk, ite_true]; exact differentiableAt_const _
    · simp only [hk, ite_false]
      refine (differentiableAt_const _).div ((differentiableAt_const _).mul
        ((differentiableAt_const _).add differentiableAt_id)) ?_
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (h hk)
  have hfin : ∀ᶠ a in 𝓝 a₀, ∀ k ∈ Finset.range K,
      DifferentiableAt ℂ (fun a => GeneralizedTrigIntegrals.trigTerm z ε s k a) a := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hk : k ∈ s
    · exact Eventually.of_forall fun a => hterm k a (fun h => absurd hk h)
    · have hc : ContinuousAt (fun a : ℂ => ((2*k+ε:ℕ):ℂ)+a) a₀ := by fun_prop
      filter_upwards [hc.eventually_ne (ha k hk)] with a ha'
      exact hterm k a fun _ => ha'
  -- the tail is a locally uniform limit on the ball of radius 1/2
  have htail : DifferentiableOn ℂ (fun a => ∑' j, GeneralizedTrigIntegrals.trigTerm z ε s (j+K) a)
      (Metric.ball a₀ (1/2)) := by
    have hinj : Function.Injective (fun j : ℕ => 2*(j+K)+ε) := by
      intro i j h; dsimp only at h; omega
    have hlow : ∀ j : ℕ, ∀ a ∈ Metric.ball a₀ (1/2), 1 ≤ ‖((2*(j+K)+ε:ℕ):ℂ)+a‖ := by
      intro j a ha'
      have h1 : ‖a‖ ≤ ‖a₀‖ + 1/2 := by
        have := norm_le_norm_add_norm_sub' a a₀
        rw [Metric.mem_ball, dist_eq_norm] at ha'; linarith
      have h2 : (((2*(j+K)+ε:ℕ):ℂ)+a).re ≤ ‖((2*(j+K)+ε:ℕ):ℂ)+a‖ := Complex.re_le_norm _
      have h3 : -‖a‖ ≤ a.re := by have := Complex.abs_re_le_norm a; rw [abs_le] at this; linarith
      rw [add_re, Complex.natCast_re] at h2
      have : (2*K:ℝ) ≤ ((2*(j+K)+ε : ℕ):ℝ) := by push_cast;
                                                 linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j),
        (Nat.cast_nonneg ε : (0:ℝ) ≤ ε), (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      linarith [norm_nonneg a₀]
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial ‖z‖).comp_injective hinj)
      (fun j a ha' => (hterm (j+K) a fun _ h0 => by
        have := hlow j a ha'; rw [h0, norm_zero] at this; linarith).differentiableWithinAt)
      Metric.isOpen_ball fun j a ha' => ?_
    unfold GeneralizedTrigIntegrals.trigTerm
    split_ifs
    · simp only [norm_zero, Function.comp_apply]; positivity
    · simp only [Function.comp_apply, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, Complex.norm_natCast]
      have hl := hlow j a ha'
      have hf : (0:ℝ) < ((2*(j+K)+ε).factorial : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hf]
      calc ‖z‖^(2*(j+K)+ε) * ((2*(j+K)+ε).factorial : ℝ)
          = ‖z‖^(2*(j+K)+ε) * ((2*(j+K)+ε).factorial : ℝ) * 1 := by ring
        _ ≤ ‖z‖^(2*(j+K)+ε) * (((2*(j+K)+ε).factorial : ℝ) * ‖((2*(j+K)+ε:ℕ):ℂ)+a‖) := by
          rw [← mul_assoc]; gcongr
  have htail' : ∀ᶠ a in 𝓝 a₀,
      DifferentiableAt ℂ (fun a => ∑' j, GeneralizedTrigIntegrals.trigTerm z ε s (j+K) a) a := by
    filter_upwards [Metric.ball_mem_nhds a₀ (by norm_num : (0:ℝ) < 1/2)] with a ha'
    exact htail.differentiableAt (Metric.isOpen_ball.mem_nhds ha')
  filter_upwards [hfin, htail'] with a h1 h2
  exact (DifferentiableAt.fun_sum fun k hk => h1 k hk).add h2

/-- The lower sine series in terms of `GeneralizedTrigIntegrals.trigTerm`. -/
theorem GeneralizedTrigIntegrals.genSinIntOnLog_eq (b w : ℂ) :
    genSinIntOnLog b w = exp (b*w)*∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) 1 ∅ k b := by
  unfold genSinIntOnLog GeneralizedTrigIntegrals.trigTerm
  congr 1; refine tsum_congr fun k => ?_
  simp only [Finset.notMem_empty, ite_false]
  rw [show (2*k+1:ℂ)*w = ((2*k+1:ℕ):ℂ)*w by push_cast; ring, exp_nat_mul]
  push_cast; ring

/-- The lower cosine series in terms of `GeneralizedTrigIntegrals.trigTerm`. -/
theorem GeneralizedTrigIntegrals.genCosIntOnLog_eq (b w : ℂ) :
    genCosIntOnLog b w = exp (b*w)*∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) 0 ∅ k b := by
  unfold genCosIntOnLog GeneralizedTrigIntegrals.trigTerm
  congr 1; refine tsum_congr fun k => ?_
  simp only [Finset.notMem_empty, ite_false]
  rw [show (2*k:ℂ)*w = ((2*k:ℕ):ℂ)*w by push_cast; ring, exp_nat_mul]
  push_cast; ring_nf

/-- Residue of the modified series at the pole `a = -(2n+ε)`. -/
theorem GeneralizedTrigIntegrals.trig_residue (w : ℂ) (ε n : ℕ) :
    Tendsto (fun a : ℂ =>
        (a+((2*n+ε:ℕ):ℂ))*(exp (a*w)*∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε ∅ k a))
      (𝓝[≠] (-((2*n+ε:ℕ):ℂ))) (𝓝 ((-1 : ℂ)^n/(2*n+ε).factorial)) := by
  set d : ℂ := ((2*n+ε:ℕ):ℂ)
  have hR := (GeneralizedTrigIntegrals.trigTerm_analyticAt (exp w) ε {n} (a₀ := -d) (fun k hk => by
    have hk' : k ≠ n := by simpa using hk
    simp only [d]; intro h
    have : ((2*k+ε:ℕ):ℂ) = ((2*n+ε:ℕ):ℂ) := by linear_combination h
    have := Nat.cast_injective this; omega)).continuousAt
  have hsplit : ∀ a, ∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε ∅ k a =
      (∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε {n} k a) +
        (-1:ℂ)^n*(exp w)^(2*n+ε)/(((2*n+ε).factorial : ℂ)*(d+a)) := by
    intro a
    rw [← (hasSum_ite_eq n ((-1:ℂ)^n*(exp w)^(2*n+ε)/(((2*n+ε).factorial : ℂ)*(d+a)))).tsum_eq,
      ← Summable.tsum_add (GeneralizedTrigIntegrals.summable_trigTerm _ _ _ _)
          (hasSum_ite_eq _ _).summable]
    refine tsum_congr fun k => ?_
    unfold GeneralizedTrigIntegrals.trigTerm
    by_cases hk : k = n
    · subst hk; simp [d]
    · simp [hk]
  have hlim : Tendsto (fun a : ℂ =>
      exp (a*w)*((a+d)*(∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε {n} k a) +
      (-1:ℂ)^n*(exp w)^(2*n+ε)/((2*n+ε).factorial : ℂ))) (𝓝 (-d))
      (𝓝 (exp (-d*w)*((-d+d)*(∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε {n} k (-d)) +
        (-1:ℂ)^n*(exp w)^(2*n+ε)/((2*n+ε).factorial : ℂ)))) := by
    refine ((continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt.tendsto).mul
      ((((continuous_id.add continuous_const).continuousAt.tendsto).mul hR.tendsto).add
          tendsto_const_nhds)
  have hval : exp (-d*w)*((-d+d)*(∑' k, GeneralizedTrigIntegrals.trigTerm (exp w) ε {n} k (-d)) +
      (-1:ℂ)^n*(exp w)^(2*n+ε)/((2*n+ε).factorial : ℂ)) = (-1 : ℂ)^n/(2*n+ε).factorial := by
    have : exp (-d*w)*(exp w)^(2*n+ε) = 1 := by
      rw [← exp_nat_mul, ← Complex.exp_add, show -d*w + ((2*n+ε:ℕ):ℂ)*w = 0 by simp only [d]; ring,
        Complex.exp_zero]
    rw [neg_add_cancel, zero_mul, zero_add]
    linear_combination ((-1:ℂ)^n/((2*n+ε).factorial : ℂ))*this
  rw [hval] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have had : d+a ≠ 0 := by
    intro h; apply ha; simp only [Set.mem_singleton_iff]; linear_combination h
  rw [hsplit a]
  field_simp
  ring

/-- The function `(fun b => genSinIntOnLog b w)` is analytic over `ℂ` at `a`. -/
theorem genSinInt_parameter_analytic {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n+1)) (w : ℂ) :
    AnalyticAt ℂ (fun b => genSinIntOnLog b w) a := by
  simp_rw [GeneralizedTrigIntegrals.genSinIntOnLog_eq]
  refine (analyticAt_cexp.comp ((analyticAt_id).mul analyticAt_const)).mul
    (GeneralizedTrigIntegrals.trigTerm_analyticAt (exp w) 1 ∅ fun k _ h => ha k ?_)
  push_cast at h; linear_combination h

/-- The function `(fun b => genCosIntOnLog b w)` is analytic over `ℂ` at `a`. -/
theorem genCosInt_parameter_analytic {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n : ℂ)) (w : ℂ) :
    AnalyticAt ℂ (fun b => genCosIntOnLog b w) a := by
  simp_rw [GeneralizedTrigIntegrals.genCosIntOnLog_eq]
  refine (analyticAt_cexp.comp ((analyticAt_id).mul analyticAt_const)).mul
    (GeneralizedTrigIntegrals.trigTerm_analyticAt (exp w) 0 ∅ fun k _ h => ha k ?_)
  push_cast at h; linear_combination h

/-- The map `(fun a : ℂ => (a+(2*n+1))*genSinIntOnLog a w)` tends to `(𝓝 ((-1 :
ℂ)^n/(2*n+1).factorial))` along `(𝓝[≠] (-(2*n+1 : ℂ)))`. -/
theorem genSinInt_parameter_residue (n : ℕ) (w : ℂ) :
    Tendsto (fun a : ℂ => (a+(2*n+1))*genSinIntOnLog a w) (𝓝[≠] (-(2*n+1 : ℂ)))
        (𝓝 ((-1 : ℂ)^n/(2*n+1).factorial)) := by
  have h := GeneralizedTrigIntegrals.trig_residue w 1 n
  push_cast at h
  simp_rw [GeneralizedTrigIntegrals.genSinIntOnLog_eq]
  exact h

/-- The map `(fun a : ℂ => (a+2*n)*genCosIntOnLog a w)` tends to `(𝓝 ((-1 :
ℂ)^n/(2*n).factorial))` along `(𝓝[≠] (-(2*n : ℂ)))`. -/
theorem genCosInt_parameter_residue (n : ℕ) (w : ℂ) :
    Tendsto (fun a : ℂ => (a+2*n)*genCosIntOnLog a w) (𝓝[≠] (-(2*n : ℂ)))
        (𝓝 ((-1 : ℂ)^n/(2*n).factorial)) := by
  have h := GeneralizedTrigIntegrals.trig_residue w 0 n
  push_cast at h
  simp_rw [GeneralizedTrigIntegrals.genCosIntOnLog_eq]
  simpa using h

/-- `Γ(a, ε i (z+t)) → 0` along horizontal rays when `re a < 1`. -/
theorem tendsto_upperIncompleteGamma_mul_I_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ) {ε : ℝ}
    (hε : ε=1 ∨ ε = -1) :
    Tendsto (fun t : ℝ => upperIncompleteGamma a (ε*I*(z+t))) atTop (𝓝 0) := by
  have hβ : |-ε*(π/4)| < π/2 := by
    rcases hε with rfl | rfl <;> simp [abs_of_pos (by positivity : (0:ℝ) < π/4)] <;>
        linarith [Real.pi_pos]
  have hr := tendsto_mul_I_add_ofReal_rotSectorAtTop z hε
  have hU := (tendsto_kummerU_rotSectorAtTop (a := 1-a) (1-a) (by simp; linarith)
      (by norm_num) hβ).comp hr
  have hU' := hU.norm.mul_const (Real.exp (ε*z.im))
  rw [norm_zero, zero_mul] at hU'
  refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hU'
  rw [upperIncompleteGamma, norm_mul, Complex.norm_exp, Function.comp_apply, mul_comm]
  apply le_of_eq
  congr 2
  rcases hε with rfl | rfl <;> simp

/-- A quarter turn down on the logarithmic plane. -/
theorem exp_sub_pi_I_half (w : ℂ) : exp (w-π*I/2) = -I*exp w := by
  rw [Complex.exp_sub, show (π:ℂ)*I/2 = (π/2:ℂ)*I by ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  field_simp

/-- A quarter turn up on the logarithmic plane. -/
theorem exp_add_pi_I_half (w : ℂ) : exp (w+π*I/2) = I*exp w := by
  rw [Complex.exp_add, show (π:ℂ)*I/2 = (π/2:ℂ)*I by ring, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- Derivatives of the generalized sine and cosine tails on the logarithmic plane. -/
theorem hasDerivAt_genTrigTailOnLog (a w : ℂ) :
    HasDerivAt (genSinIntTailOnLog a) (-exp (a*w)*sin (exp w)) w ∧
    HasDerivAt (genCosIntTailOnLog a) (-exp (a*w)*cos (exp w)) w := by
  have h1 := ((hasDerivAt_upperIncompleteGammaOnLog a (w-π*I/2)).comp w
      ((hasDerivAt_id w).sub_const _)).const_mul
    (exp (π*I*a/2))
  have h2 := ((hasDerivAt_upperIncompleteGammaOnLog a (w+π*I/2)).comp w
      ((hasDerivAt_id w).add_const _)).const_mul
    (exp (-π*I*a/2))
  have e1 : exp (π*I*a/2)*exp (a*(w-π*I/2)-exp (w-π*I/2)) = exp (a*w)*exp (I*exp w) := by
    rw [exp_sub_pi_I_half, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have e2 : exp (-π*I*a/2)*exp (a*(w+π*I/2)-exp (w+π*I/2)) = exp (a*w)*exp (-(I*exp w)) := by
    rw [exp_add_pi_I_half, ← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have hs : sin (exp w) = (exp (-(exp w)*I)-exp (exp w*I))*I/2 := rfl
  have hc : cos (exp w) = (exp (exp w*I)+exp (-(exp w)*I))/2 := rfl
  constructor
  · refine ((h1.sub h2).div_const (2*I)).congr_deriv ?_
    simp only [mul_one]
    rw [hs, mul_neg, mul_neg, e1, e2]
    field_simp
    ring_nf; rw [I_sq]; ring
  · refine ((h1.add h2).div_const 2).congr_deriv ?_
    simp only [mul_one]
    rw [hc, mul_neg, mul_neg, e1, e2]
    ring_nf

/-- Derivatives of the principal generalized sine and cosine tails on the slit plane. -/
theorem hasDerivAt_genTrigTail (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (genSinIntTail a) (-z^(a-1)*sin z) z ∧
    HasDerivAt (genCosIntTail a) (-z^(a-1)*cos z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hl := Complex.hasDerivAt_log hz
  have hp : exp (a*log z)*z⁻¹ = z^(a-1) := by
    rw [cpow_sub _ _ hz0, cpow_one, cpow_def_of_ne_zero hz0, mul_comm a, div_eq_mul_inv]
  obtain ⟨hS, hC⟩ := hasDerivAt_genTrigTailOnLog a (log z)
  constructor
  · refine (hS.comp z hl).congr_deriv ?_
    rw [Complex.exp_log hz0, ← hp]; ring
  · refine (hC.comp z hl).congr_deriv ?_
    rw [Complex.exp_log hz0, ← hp]; ring

/-- Away from the cut the generalized tails are combinations of principal upper Gamma values. -/
theorem genTrigTail_eq_upperIncompleteGamma (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genSinIntTail a z = (exp (π*I*a/2)*upperIncompleteGamma a (-I*z)-exp
        (-π*I*a/2)*upperIncompleteGamma
        a (I*z))/(2*I) ∧
    genCosIntTail a z = (exp (π*I*a/2)*upperIncompleteGamma a (-I*z)+exp
        (-π*I*a/2)*upperIncompleteGamma
        a (I*z))/2 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hm : upperIncompleteGammaOnLog a (log z-π*I/2) = upperIncompleteGamma a (-I*z) := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma, exp_sub_pi_I_half, Complex.exp_log hz0]
    · simp [Complex.log_im]; linarith [Real.pi_pos]
    · simp [Complex.log_im]; linarith [Real.pi_pos]
  have hp : upperIncompleteGammaOnLog a (log z+π*I/2) = upperIncompleteGamma a (I*z) := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma, exp_add_pi_I_half, Complex.exp_log hz0]
    · simp [Complex.log_im]; linarith [Real.pi_pos]
    · simp [Complex.log_im]; linarith [Real.pi_pos]
  simp only [genSinIntTail, genCosIntTail, genSinIntTailOnLog, genCosIntTailOnLog, hm, hp]
  exact ⟨trivial, trivial⟩

/-- Both generalized tails tend to zero along horizontal rays when `re a < 1`. -/
theorem tendsto_genTrigTail_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun t : ℝ => genSinIntTail a (z+t)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => genCosIntTail a (z+t)) atTop (𝓝 0) := by
  have hm := (tendsto_upperIncompleteGamma_mul_I_add_ofReal ha z (ε := -1) (Or.inr rfl)).const_mul
      (exp (π*I*a/2))
  have hp := (tendsto_upperIncompleteGamma_mul_I_add_ofReal ha z (ε := 1) (Or.inl rfl)).const_mul
      (exp (-π*I*a/2))
  rw [mul_zero] at hm hp
  constructor
  · have h := (hm.sub hp).div_const (2*I)
    rw [sub_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_re_add_ofReal_pos z] with t ht
    rw [(genTrigTail_eq_upperIncompleteGamma a ht).1]; push_cast; ring_nf
  · have h := (hm.add hp).div_const 2
    rw [add_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_re_add_ofReal_pos z] with t ht
    rw [(genTrigTail_eq_upperIncompleteGamma a ht).2]; push_cast; ring_nf

/-- `∫₀^R t^{a-1} e^{iεt} dt = (-iε)^{-a} (Γ(a) - Γ(a, -iεR))` for `R > 0`. -/
theorem GeneralizedTrigIntegrals.integral_rpow_mul_exp_I {a : ℂ} (ha0 : 0 < a.re) {ε : ℝ}
    (hε : ε=1 ∨ ε = -1)
    {R : ℝ} (hR : 0 < R) :
    (∫ t in (0:ℝ)..R, (t : ℂ)^(a-1)*exp (ε*I*t)) =
      (-(ε*I))^(-a) * (Gamma a - upperIncompleteGamma a (-(ε*I)*R)) := by
  have ha' : ∀ k : ℕ, a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hG0 := Gamma_ne_zero ha'
  have hc0 : (-(ε*I) : ℂ) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp
  have hw0 : (-(ε*I)*R : ℂ) ≠ 0 := mul_ne_zero hc0 (ofReal_ne_zero.mpr hR.ne')
  -- change of variables t = R s
  have hsub : (∫ t in (0:ℝ)..R, (t : ℂ)^(a-1)*exp (ε*I*t)) =
      R * ∫ s in (0:ℝ)..1, ((R*s : ℝ) : ℂ)^(a-1)*exp (ε*I*((R*s : ℝ) : ℂ)) := by
    have := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => (t : ℂ)^(a-1)*exp (ε*I*t)) (c := R) hR.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at this
    rw [this, Complex.real_smul, ← mul_assoc, ofReal_inv,
        mul_inv_cancel₀ (ofReal_ne_zero.mpr hR.ne'),
      one_mul]
  have hpt : ∀ s ∈ Set.uIcc (0:ℝ) 1, ((R*s : ℝ) : ℂ)^(a-1)*exp (ε*I*((R*s : ℝ) : ℂ)) =
      (R:ℂ)^(a-1) * ((s:ℂ)^(a-1)*exp (-(-(ε*I)*R)*s)) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hR.le hs.1]
    ring_nf
  rw [hsub, intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hsc := tricomiIncompleteGamma_integral ha0 (-(ε*I)*R)
  have hQ := regularizedIncompleteGammaQ_eq ha' hw0
  rw [regularizedIncompleteGammaQ, regularizedGamma, hsc] at hQ
  have hpow : (-(ε*I)*(R:ℂ))^a = (-(ε*I))^a * (R:ℂ)^a := by
    rw [mul_comm, ofReal_mul_cpow_of_pos hR hc0, mul_comm]
  rw [hpow] at hQ
  have hRa : (R:ℂ) * (R:ℂ)^(a-1) = (R:ℂ)^a := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hR.ne'), cpow_one, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hR.ne')]
  have hca : (-(ε*I))^(-a) * (-(ε*I))^a = 1 := by
    have : (-(ε*I) : ℂ)^a ≠ 0 := by rw [cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
    rw [cpow_neg, inv_mul_cancel₀ this]
  set J := ∫ (x : ℝ) in (0:ℝ)..1, (x:ℂ) ^ (a - 1) * exp (-(-(ε * I) * R) * x)
  have hU : upperIncompleteGamma a (-(ε*I)*R) = Gamma a - (-(ε*I))^a * (R:ℂ)^a * J := by
    rw [eq_div_iff hG0] at hQ
    have e : (1 - (-(ε*I))^a * (R:ℂ)^a * (1 / Gamma a * J)) * Gamma a =
        Gamma a - (-(ε*I))^a * (R:ℂ)^a * J := by field_simp
    linear_combination -hQ + e
  rw [hU]
  linear_combination J * hRa - (R:ℂ)^a * J * hca

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (t : ℂ)^(a-1)*exp
(ε*I*t)) 0 (exp (ε*π*I*a/2)*Gamma a)`. -/
@[dlmf 8.21.E3]
theorem gamma_rotated_oscillatory_integral {a : ℂ} (ha0 : 0 < a.re) (ha1 : a.re < 1) {ε : ℝ}
    (hε : ε=1 ∨ ε = -1) :
    HasIntegralAtTop (fun t : ℝ => (t : ℂ)^(a-1)*exp (ε*I*t)) 0 (exp (ε*π*I*a/2)*Gamma a) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hT := tendsto_upperIncompleteGamma_mul_I_add_ofReal ha1 0 hε'
  have hc : (-(ε*I) : ℂ)^(-a) = exp (ε*π*I*a/2) := by
    have hc0 : (-(ε*I) : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
    rw [cpow_def_of_ne_zero hc0]
    rcases hε with rfl | rfl
    · simp only [ofReal_one, one_mul, log_neg_I]; congr 1; ring
    · simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, neg_neg, log_I]; congr 1; ring
  have hL := ((tendsto_const_nhds (x := Gamma a)).sub hT).const_mul ((-(ε*I) : ℂ)^(-a))
  rw [sub_zero, hc] at hL
  refine ⟨fun R _ => ?_, hL.congr' ?_⟩
  · have hp : -1 < (a - 1).re := by simp; linarith
    exact (intervalIntegral.intervalIntegrable_cpow' hp).mul_continuousOn
      (by fun_prop : ContinuousOn (fun t : ℝ => exp (ε * I * t)) (uIcc 0 R))
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [GeneralizedTrigIntegrals.integral_rpow_mul_exp_I ha0 hε hR, hc]
    congr 3
    push_cast; ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => (z+t)^(a-1)*sin (z+t))
0 (genSinIntTail a z)`. -/
@[dlmf 8.21.E4]
theorem genSinIntTail_horizontal_integral {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => (z+t)^(a-1)*sin (z+t)) 0 (genSinIntTail a z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => -genSinIntTail a (z+t)) ((z+t)^(a-1)*sin (z+t)) t := by
    intro t ht
    refine (hasDerivAt_comp_add_ofReal (g := fun w => -genSinIntTail a w)
      (hasDerivAt_genTrigTail a (add_ofReal_mem_slitPlane hz ht)).1.neg).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun t : ℝ => (z+t)^(a-1)*sin (z+t)) (Ici 0) := by
    refine ContinuousOn.mul (fun t ht => ?_) (by fun_prop)
    exact ((continuousAt_const.add continuous_ofReal.continuousAt).cpow continuousAt_const
      (add_ofReal_mem_slitPlane hz ht)).continuousWithinAt
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc
      (tendsto_genTrigTail_add_ofReal ha z).1.neg
  simpa using h

end DLMF.Confluent
end
