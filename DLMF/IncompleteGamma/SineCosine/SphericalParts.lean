/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.SineCosine.GammaRepresentations
public import DLMF.Bessel.Basic.Definitions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.Bessel.SphericalSeriesTools
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.ExpIntegrals.AnalyticProperties
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Spherical series of generalized sine and cosine integrals

The spherical Bessel series of the generalized sine and cosine integrals and the generalized
auxiliary functions with their oscillatory integrals (DLMF 8.21.16–8.21.23).

## Main definitions

* `generalizedSinIntegralAuxiliaryF`, `generalizedSinIntegralAuxiliaryG`: the generalized auxiliary
  functions of DLMF 8.21.18 and
  8.21.19.

## Main results

* `genSinInt_spherical_series`, `genCosInt_spherical_series`: the spherical Bessel series
  DLMF 8.21.16 and 8.21.17.
* `genSinIntTail_eq_auxiliary`, `genCosIntTail_eq_auxiliary`: the upper integrals through the
  auxiliary
  functions, DLMF 8.21.20 and 8.21.21.
* `generalizedSinIntegralAuxiliaryF_oscillatory_integral`,
  `generalizedSinIntegralAuxiliaryG_oscillatory_integral`: DLMF 8.21.22 and
  8.21.23.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- The entire part of the generalized sine integral, `∑ (-1)^k z^{2k+1}/((2k+1+a)(2k+1)!)`:
its Euler image `z H' + a H` is `sin z`. -/
theorem gsSph_sin_part {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n+1)) :
    let h : ℕ → ℂ → ℂ := fun k w => (-1 : ℂ)^k*w^(2*k+1)/((2*k+a+1)*(2*k+1).factorial)
    Differentiable ℂ (fun w => ∑' k, h k w) ∧
      ∀ w, w * deriv (fun w => ∑' k, h k w) w + a * ∑' k, h k w = sin w := by
  intro h
  have hne : ∀ k : ℕ, (2*k+a+1 : ℂ) ≠ 0 := fun k e => ha k (by linear_combination e)
  have hf : ∀ k w, HasDerivAt (h k) ((-1 : ℂ)^k*((2*k+1:ℕ) * w^(2*k))/
      ((2*k+a+1)*(2*k+1).factorial)) w := fun k w => by
    have := ((hasDerivAt_pow (2*k+1) w).const_mul ((-1:ℂ)^k)).div_const
      ((2*k+a+1)*(2*k+1).factorial)
    simpa using this
  have hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, ‖w‖ < R → ‖h n w‖ ≤ u n := by
    intro R
    refine ⟨fun k => ‖(2*k+a+1 : ℂ)⁻¹‖ * (|R|^(2*k+1)/(2*k+1).factorial), ?_, fun k w hw => ?_⟩
    · have hd : Function.Injective (fun n : ℕ => 2*n+1) := by intro n m e; dsimp at e; omega
      refine Summable.of_norm_bounded_eventually_nat
        ((Real.summable_pow_div_factorial |R|).comp_injective hd) ?_
      filter_upwards [eventually_ge_atTop ⌈‖a‖⌉₊] with k hk
      have hk' : ‖a‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have h1 : 1 ≤ ‖(2*k+a+1 : ℂ)‖ := by
        have := norm_sub_norm_le ((2*k+1 : ℂ)) (-a)
        rw [show (2*k+1:ℂ) - -a = 2*k+a+1 by ring, norm_neg,
          show (2*k+1:ℂ) = ((2*k+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast] at this
        push_cast at this; linarith
      have hp : 0 ≤ |R|^(2*k+1)/((2*k+1).factorial : ℝ) := by positivity
      rw [Real.norm_of_nonneg (by positivity), norm_inv]
      simp only [Function.comp_apply]
      calc ‖(2*k+a+1 : ℂ)‖⁻¹ * (|R|^(2*k+1)/((2*k+1).factorial : ℝ))
          ≤ 1 * (|R|^(2*k+1)/((2*k+1).factorial : ℝ)) := by
            gcongr; exact inv_le_one_of_one_le₀ h1
        _ = _ := one_mul _
    · have hw' : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
      simp only [h, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      rw [div_eq_mul_inv, mul_inv, norm_inv]
      calc ‖w‖^(2*k+1) * (‖(2*k+a+1 : ℂ)‖⁻¹ * ((2*k+1).factorial : ℝ)⁻¹)
          ≤ |R|^(2*k+1) * (‖(2*k+a+1 : ℂ)‖⁻¹ * ((2*k+1).factorial : ℝ)⁻¹) := by gcongr
        _ = _ := by ring
  obtain ⟨hD, hS⟩ := Bessel.SphericalSeries.euler_hasSum a hf hb
  refine ⟨hD, fun w => (hS w).unique ?_⟩
  refine (Complex.hasSum_sin w).congr_fun fun k => ?_
  have hf' : ((2*k+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [h]
  field_simp [hne k]
  push_cast
  ring

/-- The entire part of the generalized cosine integral, `∑ (-1)^k z^{2k}/((2k+a)(2k)!)`:
its Euler image `z H' + a H` is `cos z`. -/
theorem gsSph_cos_part {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n : ℂ)) :
    let h : ℕ → ℂ → ℂ := fun k w => (-1 : ℂ)^k*w^(2*k)/((2*k+a)*(2*k).factorial)
    Differentiable ℂ (fun w => ∑' k, h k w) ∧
      ∀ w, w * deriv (fun w => ∑' k, h k w) w + a * ∑' k, h k w = cos w := by
  intro h
  have hne : ∀ k : ℕ, (2*k+a : ℂ) ≠ 0 := fun k e => ha k (by linear_combination e)
  have hf : ∀ k w, HasDerivAt (h k) ((-1 : ℂ)^k*((2*k:ℕ) * w^(2*k-1))/
      ((2*k+a)*(2*k).factorial)) w := fun k w => by
    have := ((hasDerivAt_pow (2*k) w).const_mul ((-1:ℂ)^k)).div_const
      ((2*k+a)*(2*k).factorial)
    simpa using this
  have hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, ‖w‖ < R → ‖h n w‖ ≤ u n := by
    intro R
    refine ⟨fun k => ‖(2*k+a : ℂ)⁻¹‖ * (|R|^(2*k)/(2*k).factorial), ?_, fun k w hw => ?_⟩
    · have hd : Function.Injective (fun n : ℕ => 2*n) := by intro n m e; dsimp at e; omega
      refine Summable.of_norm_bounded_eventually_nat
        ((Real.summable_pow_div_factorial |R|).comp_injective hd) ?_
      filter_upwards [eventually_ge_atTop (⌈‖a‖⌉₊+1)] with k hk
      have hk' : ‖a‖ + 1 ≤ 2*k := by
        have := (Nat.le_ceil ‖a‖).trans (by exact_mod_cast (Nat.le_of_succ_le hk) : (⌈‖a‖⌉₊:ℝ) ≤ k)
        have h1 : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_of_lt hk)
        linarith
      have h1 : 1 ≤ ‖(2*k+a : ℂ)‖ := by
        have := norm_sub_norm_le ((2*k : ℂ)) (-a)
        rw [show (2*k:ℂ) - -a = 2*k+a by ring, norm_neg,
          show (2*k:ℂ) = ((2*k:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast] at this
        push_cast at this; linarith
      rw [Real.norm_of_nonneg (by positivity), norm_inv]
      simp only [Function.comp_apply]
      calc ‖(2*k+a : ℂ)‖⁻¹ * (|R|^(2*k)/((2*k).factorial : ℝ))
          ≤ 1 * (|R|^(2*k)/((2*k).factorial : ℝ)) := by
            gcongr; exact inv_le_one_of_one_le₀ h1
        _ = _ := one_mul _
    · have hw' : ‖w‖ ≤ |R| := hw.le.trans (le_abs_self R)
      simp only [h, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      rw [div_eq_mul_inv, mul_inv, norm_inv]
      calc ‖w‖^(2*k) * (‖(2*k+a : ℂ)‖⁻¹ * ((2*k).factorial : ℝ)⁻¹)
          ≤ |R|^(2*k) * (‖(2*k+a : ℂ)‖⁻¹ * ((2*k).factorial : ℝ)⁻¹) := by gcongr
        _ = _ := by ring
  obtain ⟨hD, hS⟩ := Bessel.SphericalSeries.euler_hasSum a hf hb
  refine ⟨hD, fun w => (hS w).unique ?_⟩
  refine (Complex.hasSum_cos w).congr_fun fun k => ?_
  have hf' : ((2*k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [h]
  rcases k with _ | k
  · have ha0 : a ≠ 0 := by simpa using hne 0
    simp; field_simp [ha0]
  · have hp : w * w^(2*(k+1)-1) = w^(2*(k+1)) := by
      rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*(k+1) = 2*k+1+1 by ring, pow_succ]; ring
    field_simp [hne (k+1)]
    rw [div_eq_iff (hne (k+1))]
    push_cast at hp ⊢
    linear_combination (2*((k:ℂ)+1)) * hp

/-- The series with terms `(fun k : ℕ => z^a*(2*k+3/2 : ℂ)*pochhammer (1-a/2) k/pochhammer (1/2+a/2)
(k+1)*Bessel.sphericalJ (2*k+1) z)` converges to `(genSinInt a z)`. -/
@[dlmf 8.21.E16]
theorem genSinInt_spherical_series {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n+1)) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ =>
        z^a*(2*k+3/2 : ℂ)*pochhammer (1-a/2) k/pochhammer (1/2+a/2)
            (k+1)*Bessel.sphericalJ (2*k+1) z)
        (genSinInt a z) := by
  obtain ⟨hHd, hHL⟩ := gsSph_sin_part ha
  set H : ℂ → ℂ := fun w => ∑' k : ℕ, (-1 : ℂ)^k*w^(2*k+1)/((2*k+a+1)*(2*k+1).factorial) with hH
  have hQ : ∀ k : ℕ, (1/2+a/2+k : ℂ) ≠ 0 := fun k e => ha k (by linear_combination 2*e)
  have hQk : ∀ k : ℕ, pochhammer (1/2+a/2) k ≠ 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pochhammer_succ]; exact mul_ne_zero ih (hQ k)
  set c : ℕ → ℂ := fun k => (2*k+3/2 : ℂ)*pochhammer (1-a/2) k/pochhammer (1/2+a/2) (k+1) with hc
  set e : ℕ → ℂ := fun k => pochhammer (1-a/2) k/pochhammer (1/2+a/2) k with he
  clear_value c e
  have hratio := Bessel.SphericalSeries.eventually_norm_add_le (1-a/2) (1/2+a/2)
  have hratio2 := Bessel.SphericalSeries.eventually_norm_add_le (1-a/2) (1/2+a/2+1)
  have he_r : ∀ᶠ k in atTop, ‖e (k+1)‖ ≤ 2 * ‖e k‖ := by
    filter_upwards [hratio] with k hk
    simp only [he, pochhammer_succ]
    rw [mul_div_mul_comm, norm_mul, norm_div]
    have hq := norm_pos_iff.mpr (hQ k)
    rw [mul_comm, show (1/2+a/2+k : ℂ) = 1/2+a/2+(k:ℂ) from rfl]
    have hb : ‖(1-a/2+k : ℂ)‖/‖(1/2+a/2+k : ℂ)‖ ≤ 2 := by rw [div_le_iff₀ hq]; linarith
    exact mul_le_mul_of_nonneg_right (by rw [norm_div]; exact hb) (by positivity)
  have hc_r : ∀ᶠ k in atTop, ‖c (k+1)‖ ≤ 6 * ‖c k‖ := by
    filter_upwards [hratio2] with k hk
    have hq := norm_pos_iff.mpr (hQ (k+1))
    have e1 : c (k+1) = c k * ((2*k+7/2)/(2*k+3/2)) * ((1-a/2+k)/(1/2+a/2+(k+1:ℕ))) := by
      have h32 : (2*(k:ℂ)+3/2) ≠ 0 := by
        have : (0:ℝ) < 2*k+3/2 := by positivity
        have h' : ((2*k+3/2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
        push_cast at h'; exact h'
      have hQ1 : (1/2+a/2+((k:ℂ)+1)) ≠ 0 := by have := hQ (k+1); push_cast at this; exact this
      have hQ0 := hQ k
      simp only [hc, pochhammer_succ]
      push_cast
      generalize pochhammer (1-a/2) k = P
      have hQk' := hQk k
      generalize pochhammer (1/2+a/2) k = Q at hQk' ⊢
      generalize (1/2+a/2+(k:ℂ)) = u at hQ0 ⊢
      generalize (1/2+a/2+((k:ℂ)+1)) = v at hQ1 ⊢
      generalize (2*(k:ℂ)+3/2) = t at h32 ⊢
      field_simp
      ring
    rw [e1, norm_mul, norm_mul, norm_div, norm_div]
    have h1 : ‖(2*k+7/2 : ℂ)‖ ≤ 3 * ‖(2*k+3/2 : ℂ)‖ := by
      rw [show (2*k+7/2 : ℂ) = ((2*k+7/2 : ℝ) : ℂ) by push_cast; ring,
        show (2*k+3/2 : ℂ) = ((2*k+3/2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h2 : ‖(1-a/2+k : ℂ)‖ ≤ 2 * ‖(1/2+a/2+(k+1:ℕ) : ℂ)‖ := by
      push_cast; rw [show (1/2+a/2+((k:ℂ)+1)) = 1/2+a/2+1+(k:ℂ) by ring]; exact hk
    have hp1 : 0 < ‖(2*k+3/2 : ℂ)‖ := by
      rw [show (2*k+3/2 : ℂ) = ((2*k+3/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      positivity
    have hq' : 0 < ‖(1/2+a/2+(k+1:ℕ) : ℂ)‖ := by push_cast at hq ⊢; exact hq
    calc ‖c k‖ * (‖(2*k+7/2 : ℂ)‖/‖(2*k+3/2 : ℂ)‖) *
          (‖(1-a/2+k : ℂ)‖/‖(1/2+a/2+(k+1:ℕ) : ℂ)‖) ≤ ‖c k‖ * 3 * 2 := by
          gcongr
          · rw [div_le_iff₀ hp1]; linarith
          · rw [div_le_iff₀ hq']; linarith
      _ = 6 * ‖c k‖ := by ring
  have hL : ∀ k w, w * (c k * (((((2*k:ℕ):ℂ)+1) * Bessel.sphericalJ (2*k) w - (((2*k:ℕ):ℂ)+2) *
      Bessel.sphericalJ (2*k+2) w) / (2*((2*k:ℕ):ℂ)+3))) + a * (c k * Bessel.sphericalJ (2*k+1) w) =
      w * (e k * Bessel.sphericalJ (2*k) w) - w * (e (k+1) * Bessel.sphericalJ (2*(k+1)) w) := by
    intro k w
    have hr := Bessel.SphericalSeries.sphericalJ_recurrence (2*k) w
    have h3 : (2*((2*k:ℕ):ℂ)+3) ≠ 0 := by
      have : (0:ℝ) < 2*((2*k:ℕ):ℝ)+3 := by positivity
      have h' : ((2*((2*k:ℕ):ℝ)+3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
      push_cast at h' ⊢; exact h'
    have hJ : Bessel.sphericalJ (2*k+1) w = w *
        (Bessel.sphericalJ (2*k) w + Bessel.sphericalJ (2*k+2) w) /
        (2*((2*k:ℕ):ℂ)+3) := by rw [eq_div_iff h3]; linear_combination -hr
    simp only [hc, he, pochhammer_succ]
    rw [hJ, show 2*(k+1) = 2*k+2 by ring]
    have hQk' := hQk k
    have hQ' := hQ k
    push_cast at h3 ⊢
    generalize pochhammer (1-a/2) k = P
    generalize pochhammer (1/2+a/2) k = Q at hQk' ⊢
    generalize hu : (1/2+a/2+(k:ℂ)) = u at hQ' ⊢
    generalize ht : (2*(2*(k:ℂ))+3) = t at h3 ⊢
    field_simp
    subst hu ht
    ring
  have hpar : ∀ m : ℕ, a + m = 0 → iteratedDeriv m
      (fun w => ∑' n, c n * Bessel.sphericalJ (2*n+1) w - H w) 0 = 0 := by
    intro m hm
    have hodd : ∀ w, (∑' n, c n * Bessel.sphericalJ (2*n+1) (-w) - H (-w)) =
        (-1) * (∑' n, c n * Bessel.sphericalJ (2*n+1) w - H w) := by
      intro w
      have h1 : ∑' n, c n * Bessel.sphericalJ (2*n+1) (-w) = -∑' n, c n *
          Bessel.sphericalJ (2*n+1) w := by
        rw [← tsum_neg]; congr 1; funext n
        rw [Bessel.sphericalJ_neg, pow_succ, pow_mul]; simp
      have h2 : H (-w) = -H w := by
        simp only [hH]; rw [← tsum_neg]; congr 1; funext k
        rw [neg_pow w, pow_succ (-1:ℂ) (2*k), pow_mul]; simp; ring
      rw [h1, h2]; ring
    have hp := Bessel.SphericalSeries.iteratedDeriv_parity
      (D := fun w => ∑' n, c n * Bessel.sphericalJ (2*n+1) w - H w) hodd m
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      rw [← two_mul, pow_mul, neg_one_sq, one_pow] at hp
      rw [← two_mul]
      have : (1 - (-1) : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hp).resolve_left this
    · exact absurd (by rw [hr] at hm; push_cast at hm; linear_combination hm) (ha r)
  have key := Bessel.SphericalSeries.hasSum_of_euler
      (f := fun k w => c k * Bessel.sphericalJ (2*k+1) w)
    (f' := fun k w => c k * (((((2*k:ℕ):ℂ)+1) * Bessel.sphericalJ (2*k) w - (((2*k:ℕ):ℂ)+2) *
      Bessel.sphericalJ (2*k+2) w) / (2*((2*k:ℕ):ℂ)+3)))
    (g := fun k w => w * (e k * Bessel.sphericalJ (2*k) w)) (F := H) a
    (fun k w => (Bessel.SphericalSeries.hasDerivAt_sphericalJ_succ (2*k) w).const_mul (c k))
    hL
    (fun w => by simpa using
                   (Bessel.SphericalSeries.tendsto_coeff_mul_sphericalJ e he_r 0 w).const_mul w)
    (Bessel.SphericalSeries.bound_coeff_mul_sphericalJ c hc_r 1)
    hHd (fun w => by
      rw [hHL w]; simp [he, pochhammer_zero, ← Bessel.SphericalSeries.mul_sphericalJ_zero])
    hpar z
  -- conclude
  have hG := genSinInt_hasSum (a := a) hz
  have hval : genSinInt a z = z^a * H z := by
    rw [hH, ← tsum_mul_left]
    refine hG.tsum_eq.symm.trans ?_
    exact tsum_congr (fun k => by ring)
  rw [hval]
  convert key.mul_left (z^a) using 1
  funext k; simp only [hc]; ring

/-- The series with terms `(fun k : ℕ => z^a*(2*k+1/2 : ℂ)*pochhammer (1/2-a/2) k/pochhammer (a/2)
(k+1)*Bessel.sphericalJ (2*k) z)` converges to `(genCosInt a z)`. -/
@[dlmf 8.21.E17]
theorem genCosInt_spherical_series {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(2*n : ℂ)) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ =>
        z^a*(2*k+1/2 : ℂ)*pochhammer (1/2-a/2) k/pochhammer (a/2) (k+1)*Bessel.sphericalJ (2*k) z)
        (genCosInt a z) := by
  obtain ⟨hHd, hHL⟩ := gsSph_cos_part ha
  set H : ℂ → ℂ := fun w => ∑' k : ℕ, (-1 : ℂ)^k*w^(2*k)/((2*k+a)*(2*k).factorial) with hH
  have hQ : ∀ k : ℕ, (a/2+k : ℂ) ≠ 0 := fun k e => ha k (by linear_combination 2*e)
  have hQk : ∀ k : ℕ, pochhammer (a/2) k ≠ 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pochhammer_succ]; exact mul_ne_zero ih (hQ k)
  set c : ℕ → ℂ := fun k => (2*k+1/2 : ℂ)*pochhammer (1/2-a/2) k/pochhammer (a/2) (k+1) with hc
  set e : ℕ → ℂ := fun k => pochhammer (1/2-a/2) k/pochhammer (a/2) k with he
  clear_value c e
  have hratio := Bessel.SphericalSeries.eventually_norm_add_le (1/2-a/2) (a/2)
  have hratio2 := Bessel.SphericalSeries.eventually_norm_add_le (1/2-a/2) (a/2+1)
  have he_r : ∀ᶠ k in atTop, ‖e (k+1)‖ ≤ 2 * ‖e k‖ := by
    filter_upwards [hratio] with k hk
    simp only [he, pochhammer_succ]
    rw [mul_div_mul_comm, norm_mul, norm_div]
    have hq := norm_pos_iff.mpr (hQ k)
    rw [mul_comm]
    have hb : ‖(1/2-a/2+k : ℂ)‖/‖(a/2+k : ℂ)‖ ≤ 2 := by rw [div_le_iff₀ hq]; linarith
    exact mul_le_mul_of_nonneg_right (by rw [norm_div]; exact hb) (by positivity)
  have hc_r : ∀ᶠ k in atTop, ‖c (k+1)‖ ≤ 10 * ‖c k‖ := by
    filter_upwards [hratio2] with k hk
    have hq := norm_pos_iff.mpr (hQ (k+1))
    have e1 : c (k+1) = c k * ((2*k+5/2)/(2*k+1/2)) * ((1/2-a/2+k)/(a/2+(k+1:ℕ))) := by
      have h32 : (2*(k:ℂ)+1/2) ≠ 0 := by
        have : (0:ℝ) < 2*k+1/2 := by positivity
        have h' : ((2*k+1/2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
        push_cast at h'; exact h'
      have hQ1 : (a/2+((k:ℂ)+1)) ≠ 0 := by have := hQ (k+1); push_cast at this; exact this
      have hQ0 := hQ k
      simp only [hc, pochhammer_succ]
      push_cast
      generalize pochhammer (1/2-a/2) k = P
      have hQk' := hQk k
      generalize pochhammer (a/2) k = Q at hQk' ⊢
      generalize (a/2+(k:ℂ)) = u at hQ0 ⊢
      generalize (a/2+((k:ℂ)+1)) = v at hQ1 ⊢
      generalize (2*(k:ℂ)+1/2) = t at h32 ⊢
      field_simp
      ring
    rw [e1, norm_mul, norm_mul, norm_div, norm_div]
    have h1 : ‖(2*k+5/2 : ℂ)‖ ≤ 5 * ‖(2*k+1/2 : ℂ)‖ := by
      rw [show (2*k+5/2 : ℂ) = ((2*k+5/2 : ℝ) : ℂ) by push_cast; ring,
        show (2*k+1/2 : ℂ) = ((2*k+1/2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h2 : ‖(1/2-a/2+k : ℂ)‖ ≤ 2 * ‖(a/2+(k+1:ℕ) : ℂ)‖ := by
      push_cast; rw [show (a/2+((k:ℂ)+1)) = a/2+1+(k:ℂ) by ring]; exact hk
    have hp1 : 0 < ‖(2*k+1/2 : ℂ)‖ := by
      rw [show (2*k+1/2 : ℂ) = ((2*k+1/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      positivity
    have hq' : 0 < ‖(a/2+(k+1:ℕ) : ℂ)‖ := by push_cast at hq ⊢; exact hq
    calc ‖c k‖ * (‖(2*k+5/2 : ℂ)‖/‖(2*k+1/2 : ℂ)‖) *
          (‖(1/2-a/2+k : ℂ)‖/‖(a/2+(k+1:ℕ) : ℂ)‖) ≤ ‖c k‖ * 5 * 2 := by
          gcongr
          · rw [div_le_iff₀ hp1]; linarith
          · rw [div_le_iff₀ hq']; linarith
      _ = 10 * ‖c k‖ := by ring
  set f' : ℕ → ℂ → ℂ := fun k w => c k * deriv (Bessel.sphericalJ (2*k)) w with hf'
  have hdj0 := Bessel.SphericalSeries.hasDerivAt_sphericalJ_zero
  have hdj : ∀ k w, HasDerivAt (Bessel.sphericalJ (2*k)) (deriv (Bessel.sphericalJ (2*k)) w) w := by
    intro k w
    rcases k with _ | k
    · exact (hdj0 w).differentiableAt.hasDerivAt
    · rw [show 2*(k+1) = (2*k+1)+1 by ring]
      exact (Bessel.SphericalSeries.hasDerivAt_sphericalJ_succ (2*k+1)
          w).differentiableAt.hasDerivAt
  have hL : ∀ k w, w * f' k w + a * (c k * Bessel.sphericalJ (2*k) w) =
      (if k = 0 then cos w else w * (e k * Bessel.sphericalJ (2*k-1) w)) -
      (if k+1 = 0 then cos w else w * (e (k+1) * Bessel.sphericalJ (2*(k+1)-1) w)) := by
    intro k w
    simp only [hf']
    rcases k with _ | k
    · rw [(hdj0 w).deriv]
      simp only [ite_true, one_ne_zero, ite_false,
        mul_zero, zero_add, show 2*(0+1)-1 = 1 by rfl]
      rw [← Bessel.SphericalSeries.sphericalJ_zero_sub]
      have hQ0 := hQ 0
      have ha0 : a ≠ 0 := by have := ha 0; simpa using this
      simp only [hc, he, pochhammer_succ, pochhammer_zero]
      push_cast
      field_simp
      have hinv := mul_inv_cancel₀ ha0
      linear_combination (Bessel.sphericalJ 0 w - w * Bessel.sphericalJ 1 w) * hinv
    · rw [show 2*(k+1) = (2*k+1)+1 by ring,
                                        (Bessel.SphericalSeries.hasDerivAt_sphericalJ_succ
                                        (2*k+1) w).deriv]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [show 2*k+1+1-1 = 2*k+1 by omega, show 2*(k+1+1)-1 = 2*k+1+2 by omega]
      have hr := Bessel.SphericalSeries.sphericalJ_recurrence (2*k+1) w
      have h3 : (2*((2*k+1:ℕ):ℂ)+3) ≠ 0 := by
        have : (0:ℝ) < 2*((2*k+1:ℕ):ℝ)+3 := by positivity
        have h' : ((2*((2*k+1:ℕ):ℝ)+3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
        push_cast at h' ⊢; exact h'
      have hJ : Bessel.sphericalJ (2*k+1+1) w = w *
          (Bessel.sphericalJ (2*k+1) w + Bessel.sphericalJ (2*k+1+2) w) /
          (2*((2*k+1:ℕ):ℂ)+3) := by rw [eq_div_iff h3]; linear_combination -hr
      simp only [hc, he, pochhammer_succ]
      rw [hJ]
      have hQk' := hQk k
      have hQ' := hQ k
      have hQ'' : (a/2+((k:ℂ)+1)) ≠ 0 := by have := hQ (k+1); push_cast at this; exact this
      push_cast at h3 ⊢
      generalize pochhammer (1/2-a/2) k = P
      generalize pochhammer (a/2) k = Q at hQk' ⊢
      generalize hu : (a/2+(k:ℂ)) = u at hQ' ⊢
      generalize hv : (a/2+((k:ℂ)+1)) = v at hQ'' ⊢
      generalize ht : (2*(2*(k:ℂ)+1)+3) = t at h3 ⊢
      field_simp
      subst hu hv ht
      ring
  have hpar : ∀ m : ℕ, a + m = 0 → iteratedDeriv m
      (fun w => ∑' n, c n * Bessel.sphericalJ (2*n) w - H w) 0 = 0 := by
    intro m hm
    have hev : ∀ w, (∑' n, c n * Bessel.sphericalJ (2*n) (-w) - H (-w)) =
        1 * (∑' n, c n * Bessel.sphericalJ (2*n) w - H w) := by
      intro w
      have h1 : ∑' n, c n * Bessel.sphericalJ (2*n) (-w) = ∑' n, c n *
          Bessel.sphericalJ (2*n) w := by
        congr 1; funext n
        rw [Bessel.sphericalJ_neg, pow_mul]; simp
      have h2 : H (-w) = H w := by
        simp only [hH]; congr 1; funext k
        rw [neg_pow w, pow_mul (-1:ℂ)]; simp
      rw [h1, h2]; ring
    have hp := Bessel.SphericalSeries.iteratedDeriv_parity
      (D := fun w => ∑' n, c n * Bessel.sphericalJ (2*n) w - H w) hev m
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact absurd (by rw [hr] at hm; push_cast at hm; linear_combination hm) (ha r)
    · subst hr
      rw [pow_succ, pow_mul, neg_one_sq, one_pow] at hp
      have : ((1:ℂ) * (-1) - 1) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hp).resolve_left this
  have hg : ∀ w, Tendsto (fun k => if k = 0 then cos w else
      w * (e k * Bessel.sphericalJ (2*k-1) w)) atTop (𝓝 0) := by
    intro w
    rw [← tendsto_add_atTop_iff_nat 1]
    have he_r' : ∀ᶠ k in atTop, ‖e (k+1+1)‖ ≤ 2 * ‖e (k+1)‖ :=
      (tendsto_add_atTop_nat 1).eventually he_r
    have := (Bessel.SphericalSeries.tendsto_coeff_mul_sphericalJ (fun k => e (k+1)) he_r'
        1 w).const_mul w
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    simp [show 2*(k+1)-1 = 2*k+1 by omega]
  have key := Bessel.SphericalSeries.hasSum_of_euler
      (f := fun k w => c k * Bessel.sphericalJ (2*k) w)
    (f' := f') (F := H) a
    (fun k w => (hdj k w).const_mul (c k)) hL hg
    (Bessel.SphericalSeries.bound_coeff_mul_sphericalJ c hc_r 0)
    hHd (fun w => by rw [hHL w]; simp)
    hpar z
  have hG := genCosInt_hasSum (a := a) hz
  have hval : genCosInt a z = z^a * H z := by
    rw [hH, ← tsum_mul_left]
    refine hG.tsum_eq.symm.trans ?_
    exact tsum_congr (fun k => by ring)
  rw [hval]
  convert key.mul_left (z^a) using 1
  funext k; simp only [hc]; ring

/-- The auxiliary function `f(a, z) = Si(a, z) cos z - Ci(a, z) sin z` of DLMF 8.21.18, for all
complex `a` and `z`. -/
@[expose,
  dlmf 8.21.E18]
def generalizedSinIntegralAuxiliaryF (a z : ℂ) : ℂ :=
  genSinIntTail a z*cos z-genCosIntTail a z*sin z

/-- The auxiliary function `g(a, z) = Si(a, z) sin z + Ci(a, z) cos z` of DLMF 8.21.19, for all
complex `a` and `z`. -/
@[expose,
  dlmf 8.21.E19]
def generalizedSinIntegralAuxiliaryG (a z : ℂ) : ℂ :=
  genSinIntTail a z*sin z+genCosIntTail a z*cos z

/-- DLMF 8.21.20: `Si(a, z) = f(a, z) cos z + g(a, z) sin z` for all complex `a` and `z`, with the
auxiliary functions `f = generalizedSinIntegralAuxiliaryF` and
`g = generalizedSinIntegralAuxiliaryG`. -/
@[dlmf 8.21.E20]
theorem genSinIntTail_eq_auxiliary (a z : ℂ) :
    genSinIntTail a z=generalizedSinIntegralAuxiliaryF a z*cos z+generalizedSinIntegralAuxiliaryG a
        z*sin z := by
  unfold generalizedSinIntegralAuxiliaryF generalizedSinIntegralAuxiliaryG
  have h := Complex.sin_sq_add_cos_sq z
  linear_combination -genSinIntTail a z*h

/-- DLMF 8.21.21: `Ci(a, z) = -f(a, z) sin z + g(a, z) cos z` for all complex `a` and `z`. -/
@[dlmf 8.21.E21]
theorem genCosIntTail_eq_auxiliary (a z : ℂ) :
    genCosIntTail a z = -generalizedSinIntegralAuxiliaryF a z*sin z+generalizedSinIntegralAuxiliaryG
        a z*cos z := by
  unfold generalizedSinIntegralAuxiliaryF generalizedSinIntegralAuxiliaryG
  have h := Complex.sin_sq_add_cos_sq z
  linear_combination -genCosIntTail a z*h

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => sin t*(t+z)^(a-1)) 0
(generalizedSinIntegralAuxiliaryF a z)`. -/
@[dlmf 8.21.E22]
theorem generalizedSinIntegralAuxiliaryF_oscillatory_integral {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz :
    z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => sin t*(t+z)^(a-1)) 0 (generalizedSinIntegralAuxiliaryF a z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => -cos z*genSinIntTail a (z+t)+sin z*genCosIntTail a (z+t))
      (sin t*(t+z)^(a-1)) t := by
    intro t ht
    obtain ⟨hS, hC⟩ := hasDerivAt_genTrigTail a (add_ofReal_mem_slitPlane hz ht)
    refine (hasDerivAt_comp_add_ofReal
        (g := fun w => -cos z*genSinIntTail a w+sin z*genCosIntTail a w)
      ((hS.const_mul _).add (hC.const_mul _))).congr_deriv ?_
    have hs : sin (t:ℂ) = sin (z+t)*cos z-cos (z+t)*sin z := by rw [← Complex.sin_sub]; ring_nf
    rw [hs, add_comm (t:ℂ) z]
    ring
  have hc : ContinuousOn (fun t : ℝ => sin t*(t+z)^(a-1)) (Ici 0) := by
    refine ContinuousOn.mul (by fun_prop) (fun t ht => ?_)
    have := add_ofReal_mem_slitPlane hz ht
    rw [add_comm] at this
    exact ((continuous_ofReal.continuousAt.add continuousAt_const).cpow continuousAt_const
      this).continuousWithinAt
  have hl : Tendsto (fun t : ℝ => -cos z*genSinIntTail a (z+t)+sin z*genCosIntTail a (z+t))
      atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := tendsto_genTrigTail_add_ofReal ha z
    simpa using (h1.const_mul (-cos z)).add (h2.const_mul (sin z))
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
  convert h using 1
  simp [generalizedSinIntegralAuxiliaryF]; ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => cos t*(t+z)^(a-1)) 0
(generalizedSinIntegralAuxiliaryG a z)`. -/
@[dlmf 8.21.E23]
theorem generalizedSinIntegralAuxiliaryG_oscillatory_integral {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz :
    z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => cos t*(t+z)^(a-1)) 0 (generalizedSinIntegralAuxiliaryG a z) := by
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t : ℝ => -sin z*genSinIntTail a (z+t)-cos z*genCosIntTail a (z+t))
      (cos t*(t+z)^(a-1)) t := by
    intro t ht
    obtain ⟨hS, hC⟩ := hasDerivAt_genTrigTail a (add_ofReal_mem_slitPlane hz ht)
    refine (hasDerivAt_comp_add_ofReal
        (g := fun w => -sin z*genSinIntTail a w-cos z*genCosIntTail a w)
      ((hS.const_mul _).sub (hC.const_mul _))).congr_deriv ?_
    have hs : cos (t:ℂ) = cos (z+t)*cos z+sin (z+t)*sin z := by rw [← Complex.cos_sub]; ring_nf
    rw [hs, add_comm (t:ℂ) z]
    ring
  have hc : ContinuousOn (fun t : ℝ => cos t*(t+z)^(a-1)) (Ici 0) := by
    refine ContinuousOn.mul (by fun_prop) (fun t ht => ?_)
    have := add_ofReal_mem_slitPlane hz ht
    rw [add_comm] at this
    exact ((continuous_ofReal.continuousAt.add continuousAt_const).cpow continuousAt_const
      this).continuousWithinAt
  have hl : Tendsto (fun t : ℝ => -sin z*genSinIntTail a (z+t)-cos z*genCosIntTail a (z+t))
      atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := tendsto_genTrigTail_add_ofReal ha z
    simpa using (h1.const_mul (-sin z)).sub (h2.const_mul (cos z))
  have h := hasIntegralAtTop_of_hasDerivAt_of_tendsto hd hc hl
  convert h using 1
  simp [generalizedSinIntegralAuxiliaryG]; ring

end DLMF.Confluent

end
