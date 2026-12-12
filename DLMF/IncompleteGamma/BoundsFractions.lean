/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria
public import DLMFMathlib.Analysis.ContinuedFraction.Convergence
import DLMF.IncompleteGamma.BoundTools
import DLMF.IncompleteGamma.FractionTools
import DLMF.IncompleteGamma.RealIntegrals
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Continued fractions and inequalities, DLMF §§8.9–8.10

Continued-fraction representations of `γ*(a,z)` and `Γ(a,z)` (DLMF §8.9) and the real
inequalities for the incomplete Gamma functions in DLMF §8.10.

## Main definitions

* `Real.upperGammaTheta`: the first-order remainder ratio of DLMF 8.10.3.
* `Real.upperGammaPade`: the finite Legendre convergents `A_n`, `B_n` of DLMF 8.10.5.
* `Real.upperGammaCa`, `Real.upperGammaDa`: the constants `c_a`, `d_a` of DLMF 8.10.9.
* `Real.gammaPAlpha`, `Real.gammaPBeta`: the bounding constants `α_a`, `β_a` of DLMF 8.10.12,
  with the continuous value of `α_a` at `a = 1`.

## Main results

* `tricomiIncompleteGamma_continuedFraction`, `upperIncompleteGamma_continuedFraction_complex`: the
  continued fractions DLMF 8.9.1 and 8.9.2.
* `upperIncompleteGamma_bound_le_one`, `upperIncompleteGamma_bound_ge_one`,
  `lowerIncompleteGamma_bound_ge`, `lowerIncompleteGamma_bound_le`: the elementary bounds DLMF
  8.10.1 and 8.10.2.
* `Real.upperGammaTheta_identity`, `Real.upperGammaTheta_bounds`: DLMF 8.10.3 and 8.10.4.
* `Real.upperGammaPade_bounds`, `Real.upperGammaPade_first`: DLMF 8.10.5 and 8.10.6.
* `incompleteGamma_positive_exponential_integral`: DLMF 8.10.7.
* `incompleteGamma_positive_exponential_bounds`, `incompleteGamma_positive_exponential_limit`:
  DLMF 8.10.8 for `a > 0` and its limit at `a = 0`.
* `upperIncompleteGamma_power_bounds`, `upperIncompleteGamma_power_bounds_zero_limit`: DLMF 8.10.10.
* `regularizedGamma_exponential_bounds`,
  `regularizedGamma_exponential_bounds_strict`: Alzer's bounds DLMF 8.10.11.
* `regularizedIncompleteGammaQ_diagonal_bounds`: DLMF 8.10.13.

## Implementation notes

DLMF 8.9.2 for complex `a` (namespace `LegendreFractionComplex`) uses the parabola theorem
with axis `√z`: far-out tails converge uniformly in `a`, Vitali's theorem gives a holomorphic
tail limit, and the identity theorem carries the limit relation from real `a < 1` to all `a`.
At `a ∈ {1, 2, …}` the fraction terminates.

The integral in DLMF 8.10.8 needs `a > 0`; the boundary case `a = 0` is stated separately as
a limit. At `x = 0` the scaled form of DLMF 8.10.10 uses its limiting value `0`. The strict
form of 8.10.11 excludes the automatic equality at `x = 0`.
-/

public noncomputable section
open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- DLMF 8.9.1: for `a ∉ {-1, -2, …}` and every complex `z`,
`Γ(a+1) e^z γ*(a, z) = 1/(1 - z/(a+1 + z/(a+2 - (a+1)z/(a+3 + 2z/(a+4 - ⋯)))))`, with partial
numerators `1, -z, z, -(a+1)z, 2z, -(a+2)z, …` and partial denominators `1, a+1, a+2, …`. -/
@[dlmf 8.9.E1]
theorem tricomiIncompleteGamma_continuedFraction {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n+1)) (z : ℂ) :
    HasContinuedFraction
        (fun k => if k=0 then 1 else if Odd k then -(if k=1 then 1 else ((k-1 : ℕ)/2 : ℂ)+a)*z else
        ((k : ℕ)/2 : ℂ)*z) (fun k => if k=0 then 1 else a+k)
        (Gamma (a+1)*exp z*tricomiIncompleteGamma a z) := by
  have hc : ∀ k : ℕ, a + 1 ≠ -k := fun k h => ha k (by linear_combination h)
  have hval : Gamma (a + 1) * exp z * tricomiIncompleteGamma a z = kummerM 1 (a + 1) z := by
    rw [tricomiIncompleteGamma, kummerM_eq_mul_regularizedHGFun hc,
      show Gamma (a + 1) * exp z * (exp (-z) * regularizedHGFun {1} {a + 1} z) =
        Gamma (a + 1) * regularizedHGFun {1} {a + 1} z * (exp z * exp (-z)) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hval]
  set A : ℕ → ℂ := (fun k => if k=0 then 1 else if Odd k then
      -(if k=1 then 1 else ((k-1 : ℕ)/2 : ℂ)+a)*z else ((k : ℕ)/2 : ℂ)*z) with hAdef
  have hA0 : A 0 = 1 := by simp [A]
  have hA1 : A 1 = -z := by simp [A]
  have hAo : ∀ m ≥ 1, A (2 * m + 1) = -(m + a) * z := by
    intro m hm
    simp only [A, show 2 * m + 1 ≠ 0 by omega, ↓reduceIte, odd_two_mul_add_one,
      show 2 * m + 1 ≠ 1 by omega, Nat.add_sub_cancel]
    push_cast; ring
  have hAe : ∀ m ≥ 1, A (2 * m) = m * z := by
    intro m hm
    have : ¬ Odd (2 * m) := by simp
    simp only [A, show 2 * m ≠ 0 by omega, ↓reduceIte, this]
    push_cast; ring
  by_cases hz : z = 0
  · subst hz
    unfold DLMF.Core.HasContinuedFraction
    rw [kummerM_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [IncompleteGammaFractions.continuedFractionTail_freeze (by simp [A]) hn, hA0]
    simp
  · refine (IncompleteGammaFractions.hasContinuedFraction_iff ?_ _).mpr ?_
    · intro k _
      exact IncompleteGammaFractions.gammaStar_A_ne ha hz hA0 hA1 hAo hAe k
    exact IncompleteGammaFractions.gammaStar_tendsto ha hz hA0 hA1 hAo hAe (by simp)
      (fun k hk => by simp [show k ≠ 0 by omega])

namespace LegendreFractionComplex

open GenContFract

/-- One step of the parabola theorem: for `‖ω‖ = 1`, `c = Re ω > 0` and `Re (ω t) ≥ -c/2`, the
number `1 + t` is nonzero and `‖x/(1 + t)‖ ≤ 2‖x‖/c`. -/
theorem norm_div_one_add_le {ω x t : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (ht : -(ω.re / 2) ≤ (ω * t).re) :
    1 + t ≠ 0 ∧ ω.re / 2 ≤ ‖1 + t‖ ∧ ‖x / (1 + t)‖ ≤ 2 * ‖x‖ / ω.re := by
  have hre : ω.re / 2 ≤ (ω * (1 + t)).re := by
    rw [mul_add, mul_one, add_re]; linarith
  have hn : ω.re / 2 ≤ ‖1 + t‖ := by
    calc ω.re / 2 ≤ (ω * (1 + t)).re := hre
      _ ≤ ‖ω * (1 + t)‖ := re_le_norm _
      _ = ‖1 + t‖ := by rw [norm_mul, hω, one_mul]
  have hu : 1 + t ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
  refine ⟨hu, hn, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hu)]
  calc ‖x‖ = 2 * ‖x‖ / ω.re * (ω.re / 2) := by field_simp
    _ ≤ 2 * ‖x‖ / ω.re * ‖1 + t‖ := by gcongr

/-- The parabola theorem's invariant half-plane: if `‖x‖ - Re (ω² x) ≤ c²/2` and
`Re (ω t) ≥ -c/2`, with `c = Re ω > 0` and `‖ω‖ = 1`, then `Re (ω x/(1 + t)) ≥ -c/2`. -/
theorem re_mul_div_one_add_ge {ω x t : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re)
    (hx : ‖x‖ - (ω ^ 2 * x).re ≤ ω.re ^ 2 / 2) (ht : -(ω.re / 2) ≤ (ω * t).re) :
    -(ω.re / 2) ≤ (ω * (x / (1 + t))).re := by
  set c := ω.re with hcdef
  set w := ω * (1 + t) with hw
  have hwre : c / 2 ≤ w.re := by rw [hw, mul_add, mul_one, add_re]; linarith
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hwre; linarith
  have hdisk : ‖(c : ℂ) - w‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
    nlinarith
  set y := ω ^ 2 * x with hy
  have hny : ‖y‖ = ‖x‖ := by rw [hy, norm_mul, norm_pow, hω, one_pow, one_mul]
  have he : ω * (x / (1 + t)) = (y + y * ((c : ℂ) / w - 1)) / c := by
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    rw [hy, hw]
    have h1 : (1 + t) ≠ 0 := fun h0 => hw0 (by rw [hw, h0, mul_zero])
    have hω0 : ω ≠ 0 := fun h0 => by rw [h0, norm_zero] at hω; exact zero_ne_one hω
    field_simp
    ring
  have hb : ‖(c : ℂ) / w - 1‖ ≤ 1 := by
    rw [show (c : ℂ) / w - 1 = ((c : ℂ) - w) / w by field_simp, norm_div,
      div_le_one (norm_pos_iff.mpr hw0)]
    exact hdisk
  have hlow : -‖y‖ ≤ (y * ((c : ℂ) / w - 1)).re := by
    have := neg_abs_le (y * ((c : ℂ) / w - 1)).re
    have h2 := abs_re_le_norm (y * ((c : ℂ) / w - 1))
    rw [norm_mul] at h2
    nlinarith [norm_nonneg y]
  rw [he, div_ofReal_re, add_re, le_div_iff₀ hc]
  rw [hny] at hlow
  nlinarith

/-- The parabola condition `‖x‖ - Re (ω² x) ≤ (Re ω)²/2`. -/
@[expose]
def Parabola (ω x : ℂ) : Prop := ‖x‖ - (ω ^ 2 * x).re ≤ ω.re ^ 2 / 2

/-- **Value region of a continued fraction with elements in a parabola.** Let `‖ω‖ = 1`,
`c = Re ω > 0`, `b_k = 1`, and let `a_k` satisfy the parabola condition for `k ≥ 1`. Then every
denominator is nonzero, the convergents are bounded by `2‖a₀‖/c`, bounded below by
`‖a₀‖/(1 + 2‖a₁‖/c)` from the first one on, and lie in `Re (ω f) ≥ -c/2` when `a₀` satisfies the
parabola condition too. -/
theorem ofFun_parabola_bound {ω : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re) {a : ℕ → ℂ}
    (ha : ∀ k, 1 ≤ k → Parabola ω (a k)) (n : ℕ) :
    (ofFun 0 a (fun _ => 1)).dens n ≠ 0 ∧ ‖(ofFun 0 a (fun _ => 1)).convs n‖ ≤ 2 * ‖a 0‖ / ω.re ∧
      (Parabola ω (a 0) → -(ω.re / 2) ≤ (ω * (ofFun 0 a (fun _ => 1)).convs n).re) ∧
      (1 ≤ n → ‖a 0‖ ≤ (1 + 2 * ‖a 1‖ / ω.re) * ‖(ofFun 0 a (fun _ => 1)).convs n‖) := by
  rcases n with _ | N
  · refine ⟨by rw [ofFun_dens_zero]; exact one_ne_zero, ?_, fun _ => ?_, fun h => by omega⟩
    · change ‖(ofFun 0 a (fun _ => 1)).nums 0 / (ofFun 0 a (fun _ => 1)).dens 0‖ ≤ _
      rw [ofFun_nums_zero, zero_div, norm_zero]; positivity
    · change _ ≤ (ω * ((ofFun 0 a (fun _ => 1)).nums 0 / (ofFun 0 a (fun _ => 1)).dens 0)).re
      rw [ofFun_nums_zero, zero_div, mul_zero, zero_re]; linarith
  set w := backwardSolution a (fun _ => (1 : ℂ)) N
  have hrec : ∀ k ≤ N, w k = 1 * w (k + 1) + a (k + 1) * w (k + 2) :=
    backwardSolution_rec (a := a) (b := fun _ => (1 : ℂ)) N
  have key : ∀ j ≤ N, w (N - j + 1) ≠ 0 ∧
      -(ω.re / 2) ≤ (ω * (a (N - j + 1) * w (N - j + 2) / w (N - j + 1))).re ∧
      ‖a (N - j + 1) * w (N - j + 2) / w (N - j + 1)‖ ≤ 2 * ‖a (N - j + 1)‖ / ω.re := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 : w (N + 1) = 1 := backwardSolution_succ N
      have e2 : w (N + 2) = 0 := backwardSolution_succ_succ N
      simp only [Nat.sub_zero, e1, e2, mul_zero, zero_div, norm_zero]
      refine ⟨one_ne_zero, by simp; linarith, by positivity⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, -⟩ := ih (by omega)
      set k := N - (j + 1) with hk
      have hk1 : N - j = k + 1 := by omega
      rw [hk1] at h1 h2
      have e := hrec (k + 1) (by omega)
      obtain ⟨hu, -, -⟩ := norm_div_one_add_le (x := a (k + 1)) hω hc h2
      have hq : w (k + 1) / w (k + 1 + 1) = 1 + a (k + 1 + 1) * w (k + 1 + 2) / w (k + 1 + 1) := by
        rw [e]; field_simp
      have hw1 : w (k + 1) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hq; exact hu hq.symm
      have ht : a (k + 1) * w (k + 2) / w (k + 1) =
          a (k + 1) / (1 + a (k + 1 + 1) * w (k + 1 + 2) / w (k + 1 + 1)) := by
        rw [← hq]; field_simp
      rw [ht]
      exact ⟨hw1, re_mul_div_one_add_ge hω hc (ha (k + 1) (by omega)) h2,
        (norm_div_one_add_le hω hc h2).2.2⟩
  obtain ⟨h1, h2, h3⟩ := key N le_rfl
  simp only [Nat.sub_self, zero_add] at h1 h2 h3
  obtain ⟨hu, -, hn⟩ := norm_div_one_add_le (x := a 0) hω hc h2
  have e0 := hrec 0 (Nat.zero_le _)
  have hq : w 0 / w 1 = 1 + a 1 * w 2 / w 1 := by rw [e0]; field_simp
  have hw0 : w 0 ≠ 0 := by intro h0; rw [h0, zero_div] at hq; exact hu hq.symm
  obtain ⟨hd, hnum⟩ := ofFun_continuants_of_backward (h := 0) (a := a) (b := fun _ => (1 : ℂ)) N
    hrec (backwardSolution_succ N) (backwardSolution_succ_succ N)
  have hconv : (ofFun 0 a (fun _ => 1)).convs (N + 1) = a 0 / (1 + a 1 * w 2 / w 1) := by
    change (ofFun 0 a (fun _ => 1)).nums (N + 1) / (ofFun 0 a (fun _ => 1)).dens (N + 1) = _
    rw [hd, hnum, ← hq]; field_simp; ring
  refine ⟨by rw [hd]; exact hw0, by rw [hconv]; exact hn, fun h0 => ?_, fun _ => ?_⟩
  · rw [hconv]; exact re_mul_div_one_add_ge hω hc h0 h2
  · rw [hconv, norm_div]
    have hle : ‖1 + a 1 * w 2 / w 1‖ ≤ 1 + 2 * ‖a 1‖ / ω.re :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [mul_div_assoc', le_div_iff₀ (norm_pos_iff.mpr hu)]
    have := norm_nonneg (a 0)
    nlinarith

/-- A limit of convergents in the parabola region stays in the closed half-plane. -/
theorem re_mul_limit_ge {ω : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re) {a : ℕ → ℂ}
    (ha : ∀ k, Parabola ω (a k)) {t : ℂ}
    (ht : Tendsto (ofFun 0 a (fun _ => 1)).convs atTop (𝓝 t)) : -(ω.re / 2) ≤ (ω * t).re := by
  have hc' : Continuous fun u : ℂ => (ω * u).re := by fun_prop
  exact ge_of_tendsto ((hc'.tendsto t).comp ht)
    (Eventually.of_forall fun n => (ofFun_parabola_bound hω hc (fun k _ => ha k) n).2.2.1 (ha 0))

/-- **Tails of a convergent fraction in a parabola.** If all `a_k` (`k ≥ 1`) satisfy the
parabola condition, no `a_k` vanishes and `a₀/(1 + a₁/(1 + ⋯))` converges, then every tail
`a_s/(1 + a_{s+1}/(1 + ⋯))` converges. -/
theorem exists_tendsto_tail {ω : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re) {a : ℕ → ℂ}
    (ha : ∀ k, 1 ≤ k → Parabola ω (a k)) (ha0 : ∀ k, a k ≠ 0) {v : ℂ}
    (hv : Tendsto (ofFun 0 a (fun _ => 1)).convs atTop (𝓝 v)) (s : ℕ) :
    ∃ u, Tendsto (ofFun 0 (fun k => a (k + s)) (fun _ => 1)).convs atTop (𝓝 u) := by
  induction s with
  | zero => exact ⟨v, by simpa using hv⟩
  | succ s ih =>
    obtain ⟨u, hu⟩ := ih
    have hpar : ∀ k, 1 ≤ k → Parabola ω (a (k + s)) := fun k hk => ha _ (by omega)
    have hlow : ‖a (0 + s)‖ / (1 + 2 * ‖a (1 + s)‖ / ω.re) ≤ ‖u‖ := by
      refine ge_of_tendsto (continuous_norm.tendsto u |>.comp hu) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h := (ofFun_parabola_bound hω hc hpar n).2.2.2 hn
      rw [div_le_iff₀ (by positivity)]
      change _ ≤ ‖(ofFun 0 (fun k => a (k + s)) fun _ => 1).convs n‖ * _
      rw [mul_comm]
      simpa using h
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlow
      have : 0 < ‖a (0 + s)‖ / (1 + 2 * ‖a (1 + s)‖ / ω.re) :=
        div_pos (norm_pos_iff.mpr (ha0 _)) (by positivity)
      linarith
    have h := tendsto_ofFun_tail_convs (a := fun k => a (k + s)) (b := fun _ => (1 : ℂ)) hu0 hu
    have e : (fun k => a (k + 1 + s)) = fun k => a (k + (s + 1)) :=
      funext fun k => congrArg a (by ring)
    exact ⟨_, by rw [← e]; exact h⟩

/-- **Going up from a tail in a parabola.** If every `a_k` satisfies the parabola condition and
the tail starting at `s` converges, then `a₀/(1 + a₁/(1 + ⋯))` converges. -/
theorem exists_tendsto_of_tail {ω : ℂ} (hω : ‖ω‖ = 1) (hc : 0 < ω.re) {a : ℕ → ℂ}
    (ha : ∀ k, Parabola ω (a k)) (s : ℕ)
    (hs : ∃ t, Tendsto (ofFun 0 (fun k => a (k + s)) (fun _ => 1)).convs atTop (𝓝 t)) :
    ∃ v, Tendsto (ofFun 0 a (fun _ => 1)).convs atTop (𝓝 v) := by
  induction s with
  | zero => obtain ⟨t, ht⟩ := hs; exact ⟨t, by simpa using ht⟩
  | succ s ih =>
    refine ih ?_
    obtain ⟨t, ht⟩ := hs
    have ea : (fun k => (fun k => a (k + s)) (k + 1)) = fun k => a (k + (s + 1)) :=
      funext fun k => congrArg a (by omega)
    have hreg := re_mul_limit_ge hω hc (fun k => ha (k + (s + 1))) ht
    obtain ⟨hu, -, -⟩ := norm_div_one_add_le (x := (1 : ℂ)) hω hc hreg
    have hD : ∀ᶠ N in atTop,
        (ofFun 0 (fun k => (fun k => a (k + s)) (k + 1)) (fun _ => (1 : ℂ))).dens N ≠ 0 := by
      rw [ea]
      exact Eventually.of_forall fun n =>
        (ofFun_parabola_bound hω hc (fun k _ => ha (k + (s + 1))) n).1
    exact ⟨_, (tendsto_ofFun_convs_of_tail_succ (a := fun k => a (k + s))
      (b := fun _ => (1 : ℂ)) hD (by rw [ea]; exact ht) hu).1⟩

section Compose

variable {a b : ℕ → ℂ} {J : ℕ} {τ : ℂ}

/-- **Limit through a convergent tail.** If the tail at `J + 1` converges to `τ` with eventually
nonzero denominators and `B_{J+1} + B_J τ ≠ 0`, then the fraction converges to
`(A_{J+1} + A_J τ)/(B_{J+1} + B_J τ)`. -/
theorem tendsto_convs_of_tail_compose
    (hD : ∀ᶠ n in atTop,
      (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).dens n ≠ 0)
    (hT : Tendsto (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).convs atTop
      (𝓝 τ))
    (hden : (ofFun 0 a b).dens (J + 1) + (ofFun 0 a b).dens J * τ ≠ 0) :
    Tendsto (ofFun 0 a b).convs atTop (𝓝 (((ofFun 0 a b).nums (J + 1) +
      (ofFun 0 a b).nums J * τ) / ((ofFun 0 a b).dens (J + 1) + (ofFun 0 a b).dens J * τ))) := by
  set g := ofFun 0 a b
  set T := ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))
  have hlim : Tendsto (fun n => (g.nums (J + 1) + g.nums J * T.convs n) /
      (g.dens (J + 1) + g.dens J * T.convs n)) atTop
      (𝓝 ((g.nums (J + 1) + g.nums J * τ) / (g.dens (J + 1) + g.dens J * τ))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hT)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hT)) hden
  show Tendsto (fun n => g.convs n) atTop _
  rw [← tendsto_add_atTop_iff_nat (J + 1)]
  refine hlim.congr' ?_
  filter_upwards [hD] with n hn
  obtain ⟨c1, c2⟩ := ofFun_continuants_compose 0 a b J n
  change _ = g.nums (n + (J + 1)) / g.dens (n + (J + 1))
  rw [add_comm n (J + 1), c1, c2]
  change (g.nums (J + 1) + g.nums J * (T.nums n / T.dens n)) /
    (g.dens (J + 1) + g.dens J * (T.nums n / T.dens n)) = _
  have e1 : g.nums (J + 1) + g.nums J * (T.nums n / T.dens n) =
      (g.nums (J + 1) * T.dens n + g.nums J * T.nums n) / T.dens n := by
    field_simp
  have e2 : g.dens (J + 1) + g.dens J * (T.nums n / T.dens n) =
      (g.dens (J + 1) * T.dens n + g.dens J * T.nums n) / T.dens n := by
    field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hn]

/-- **The limit relation through a convergent tail.** If the tail at `J + 1` converges to `τ`
and the fraction converges to `v`, both with eventually nonzero denominators, then
`A_{J+1} + A_J τ = v (B_{J+1} + B_J τ)`. -/
theorem nums_add_eq_mul_of_tail_compose
    (hD : ∀ᶠ n in atTop,
      (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).dens n ≠ 0)
    (hT : Tendsto (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).convs atTop
      (𝓝 τ)) {v : ℂ} (hv : Tendsto (ofFun 0 a b).convs atTop (𝓝 v))
    (hgD : ∀ᶠ n in atTop, (ofFun 0 a b).dens n ≠ 0) :
    (ofFun 0 a b).nums (J + 1) + (ofFun 0 a b).nums J * τ =
      v * ((ofFun 0 a b).dens (J + 1) + (ofFun 0 a b).dens J * τ) := by
  set g := ofFun 0 a b with hg
  set T := ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1))) with hTdef
  have h1 : Tendsto (fun n => g.nums (J + 1) + g.nums J * T.convs n) atTop
      (𝓝 (g.nums (J + 1) + g.nums J * τ)) := tendsto_const_nhds.add (tendsto_const_nhds.mul hT)
  have hv' : Tendsto (fun n => g.convs (J + 1 + n)) atTop (𝓝 v) :=
    hv.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      fun n => ⟨n, by omega⟩)
  have h2 : Tendsto (fun n => g.convs (J + 1 + n) * (g.dens (J + 1) + g.dens J * T.convs n))
      atTop (𝓝 (v * (g.dens (J + 1) + g.dens J * τ))) :=
    hv'.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hT))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hgD' : ∀ᶠ n in atTop, g.dens (J + 1 + n) ≠ 0 :=
    (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      fun n => ⟨n, by omega⟩ : Tendsto (fun n => J + 1 + n) atTop atTop).eventually hgD
  filter_upwards [hD, hgD'] with n hn hgn
  obtain ⟨c1, c2⟩ := ofFun_continuants_compose 0 a b J n
  rw [← hg, ← hTdef] at c1 c2
  have hD' : g.dens (J + 1) + g.dens J * T.convs n = g.dens (J + 1 + n) / T.dens n := by
    rw [c2]; change _ + _ * (T.nums n / T.dens n) = _; field_simp
  have hN' : g.nums (J + 1) + g.nums J * T.convs n = g.nums (J + 1 + n) / T.dens n := by
    rw [c1]; change _ + _ * (T.nums n / T.dens n) = _; field_simp
  rw [hD', hN']
  change g.nums (J + 1 + n) / g.dens (J + 1 + n) * _ = _
  field_simp

/-- **Nonvanishing through the determinant.** If `A_{J+1} + A_J τ = v (B_{J+1} + B_J τ)` and
`a_0, …, a_J ≠ 0`, then `B_{J+1} + B_J τ ≠ 0`. -/
theorem dens_add_ne_zero (ha : ∀ k ≤ J, a k ≠ 0) {v : ℂ}
    (h : (ofFun 0 a b).nums (J + 1) + (ofFun 0 a b).nums J * τ =
      v * ((ofFun 0 a b).dens (J + 1) + (ofFun 0 a b).dens J * τ)) :
    (ofFun 0 a b).dens (J + 1) + (ofFun 0 a b).dens J * τ ≠ 0 := by
  intro h0
  rw [h0, mul_zero] at h
  refine mul_ne_zero (pow_ne_zero J (by norm_num : (-1 : ℂ) ≠ 0)) (Finset.prod_ne_zero_iff.mpr
    fun k hk => ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ?_
  rw [← ofFun_determinant (h := (0 : ℂ)) (a := a) (b := b) J]
  linear_combination (ofFun 0 a b).dens J * h - (ofFun 0 a b).nums J * h0

end Compose

/-! ### Legendre's fraction for complex `a` -/

/-- The partial numerators `1 - a, 1, 2 - a, 2, …` (index `k ≥ 1`) of Legendre's fraction
DLMF 8.9.2, before division by `z`. -/
@[expose]
def num (a : ℂ) (k : ℕ) : ℂ := if Odd k then (((k + 1) / 2 : ℕ) : ℂ) - a else ((k / 2 : ℕ) : ℂ)

/-- The partial numerators `z⁻¹, (1 - a)/z, 1/z, (2 - a)/z, …` of DLMF 8.9.2. -/
@[expose]
def elem (a z : ℂ) (k : ℕ) : ℂ := if k = 0 then z⁻¹ else num a k / z

/-- The rotation `ω = √z/|√z|` of the parabola theorem for `z` in the slit plane. -/
@[expose]
def rot (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ) / (‖z ^ (2⁻¹ : ℂ)‖ : ℂ)

/-- `ω` has modulus one. -/
theorem norm_rot {z : ℂ} (hz : z ∈ slitPlane) : ‖rot z‖ = 1 := by
  have h := IncompleteGammaFractions.re_sqrt_pos hz
  have h0 : z ^ (2⁻¹ : ℂ) ≠ 0 := fun h0 => by rw [h0, zero_re] at h; exact lt_irrefl _ h
  rw [rot, norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h0)]

/-- `Re ω > 0` on the slit plane. -/
theorem re_rot_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (rot z).re := by
  have h := IncompleteGammaFractions.re_sqrt_pos hz
  rw [rot, div_ofReal_re]
  exact div_pos h (lt_of_lt_of_le h (re_le_norm _))

/-- `ω² (r/z) = r/|z|`. -/
theorem rot_sq_mul_div {z : ℂ} (hz : z ∈ slitPlane) (r : ℂ) : rot z ^ 2 * (r / z) = r / ‖z‖ := by
  have hz0 := slitPlane_ne_zero hz
  have hs : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := cpow_ofNat_inv_pow z 2
  have hn : (‖z ^ (2⁻¹ : ℂ)‖ : ℂ) ^ 2 = ‖z‖ := by
    rw [← ofReal_pow, ← norm_pow, hs]
  have hn0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  rw [rot, div_pow, hs, hn]
  field_simp

/-- The parabola condition for `r/z` reads `‖r‖ - Re r ≤ |z| c²/2`. -/
theorem parabola_div {z : ℂ} (hz : z ∈ slitPlane) {r : ℂ}
    (hr : ‖r‖ - r.re ≤ ‖z‖ * (rot z).re ^ 2 / 2) : Parabola (rot z) (r / z) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  rw [Parabola, rot_sq_mul_div hz, div_ofReal_re, norm_div, ← sub_div, div_le_iff₀ hz0]
  linarith

/-- Nonnegative multiples of `1/z` satisfy the parabola condition. -/
theorem parabola_div_ofReal {z : ℂ} (hz : z ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    Parabola (rot z) ((x : ℂ) / z) := by
  refine parabola_div hz ?_
  rw [norm_real, Real.norm_of_nonneg hx, ofReal_re, sub_self]
  have := re_rot_pos hz
  positivity

/-- `‖r‖ - Re r ≤ (Im r)²/Re r` when `Re r > 0`. -/
theorem norm_sub_re_le {r : ℂ} (hr : 0 < r.re) : ‖r‖ - r.re ≤ r.im ^ 2 / r.re := by
  have hn : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hge : r.re ≤ ‖r‖ := re_le_norm r
  rw [le_div_iff₀ hr]
  nlinarith

/-- Far enough out, the numerators of Legendre's fraction satisfy the parabola condition,
uniformly for `‖a‖ < R`. -/
theorem parabola_elem {z : ℂ} (hz : z ∈ slitPlane) {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ < R)
    {J : ℕ} (hJ : R + 2 * R ^ 2 / (‖z‖ * (rot z).re ^ 2) < ((J : ℝ) + 1) / 2) (j : ℕ) :
    Parabola (rot z) (elem a z (j + (J + 1))) := by
  have hk : R + 2 * R ^ 2 / (‖z‖ * (rot z).re ^ 2) < ((j + (J + 1) : ℕ) : ℝ) / 2 := by
    push_cast; linarith [j.cast_nonneg (α := ℝ)]
  have hk0 : j + (J + 1) ≠ 0 := by omega
  generalize j + (J + 1) = k at hk hk0 ⊢
  simp only [elem, hk0, ↓reduceIte, num]
  split_ifs with ho
  · obtain ⟨i, rfl⟩ := ho
    have e : ((2 * i + 1 + 1) / 2 : ℕ) = i + 1 := by omega
    rw [e]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
    have hc := re_rot_pos hz
    set M := ‖z‖ * (rot z).re ^ 2
    have hMpos : 0 < M := by positivity
    have hre : (((i + 1 : ℕ) : ℂ) - a).re = (i + 1 : ℝ) - a.re := by simp
    have him : (((i + 1 : ℕ) : ℂ) - a).im = -a.im := by simp
    have hare : a.re ≤ ‖a‖ := re_le_norm a
    have haim : |a.im| ≤ ‖a‖ := abs_im_le_norm a
    have hk' : R + 2 * R ^ 2 / M < (i : ℝ) + 1 := by push_cast at hk; linarith
    have : 2 * R ^ 2 / M < (i + 1 : ℝ) - a.re := by linarith
    have hq : 0 < 2 * R ^ 2 / M := by positivity
    refine parabola_div hz ?_
    refine (norm_sub_re_le (by rw [hre]; linarith)).trans ?_
    rw [hre, him, neg_sq, div_le_iff₀ (by linarith)]
    have h1 : a.im ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (haim.trans ha.le) 2
    have h2 : R ^ 2 = M / 2 * (2 * R ^ 2 / M) := by field_simp
    nlinarith
  · have h := parabola_div_ofReal hz (Nat.cast_nonneg (k / 2))
    push_cast at h
    exact h

/-- Points of `(-1/2, 0) ⊂ ℝ` accumulate at `-1/4` in `ℂ`. -/
theorem frequently_ofReal_Ioo :
    ∃ᶠ w in 𝓝[≠] (-1 / 4 : ℂ), w ∈ (fun x : ℝ => (x : ℂ)) '' Ioo (-1 / 2) 0 := by
  have e : ((-1 / 4 : ℝ) : ℂ) = -1 / 4 := by push_cast; ring
  rw [← e]
  have h : ∀ᶠ x in 𝓝[≠] (-1 / 4 : ℝ), x ∈ Ioo (-1 / 2 : ℝ) 0 :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  exact (Complex.tendsto_ofReal_nhdsNE _).frequently (h.frequently.mono fun x hx => ⟨x, hx, rfl⟩)

/-- Legendre's numerators at real `a` are the real `legendreNumerator`s. -/
private theorem num_ofReal (x : ℝ) (k : ℕ) :
    num x k = (IncompleteGammaFractions.legendreNumerator x k : ℂ) := by
  unfold num IncompleteGammaFractions.legendreNumerator
  rcases Nat.even_or_odd k with he | ho
  · have h1 : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    have h2 : ¬ k % 2 = 1 := by rw [Nat.even_iff] at he; omega
    simp [h1, h2]
  · have h2 : k % 2 = 1 := Nat.odd_iff.mp ho
    have e : (k + 1) / 2 = k / 2 + 1 := by omega
    simp only [ho, ↓reduceIte, h2, e]
    push_cast; ring

/-- For real `a < 1` all numerators `k ≥ 1` satisfy the parabola condition. -/
private theorem parabola_elem_ofReal {z : ℂ} (hz : z ∈ slitPlane) {x : ℝ} (hx : x < 1) {k : ℕ}
    (hk : 1 ≤ k) : Parabola (rot z) (elem x z k) := by
  simp only [elem, show k ≠ 0 by omega, ↓reduceIte, num_ofReal]
  exact parabola_div_ofReal hz (IncompleteGammaFractions.legendreNumerator_pos hx hk).le

/-- For real `a < 1` no numerator vanishes. -/
private theorem elem_ne_zero_ofReal {z : ℂ} (hz : z ∈ slitPlane) {x : ℝ} (hx : x < 1) (k : ℕ) :
    elem x z k ≠ 0 := by
  have hz0 := slitPlane_ne_zero hz
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [elem, hz0]
  · simp only [elem, show k ≠ 0 by omega, ↓reduceIte, num_ofReal]
    exact div_ne_zero (ofReal_ne_zero.mpr
      (IncompleteGammaFractions.legendreNumerator_pos hx hk).ne') hz0

/-- DLMF 8.9.2 for real `a < 1` (from `IncompleteGammaFractions.formA_tendsto`). -/
private theorem tendsto_ofReal {z : ℂ} (hz : z ∈ slitPlane) {x : ℝ} (hx : x < 1) :
    Tendsto (ofFun 0 (elem x z) (fun _ => 1)).convs atTop
      (𝓝 (z ^ (-(x : ℂ)) * exp z * upperIncompleteGamma x z)) := by
  have hz0 := slitPlane_ne_zero hz
  have h := IncompleteGammaFractions.formA_tendsto hx z⁻¹ hz (a := elem x z) (by simp [elem])
    (fun k hk => by simp only [elem, show k ≠ 0 by omega, ↓reduceIte, num_ofReal])
  have hval : z⁻¹ * IncompleteGammaFractions.normalizedTarget x z =
      z ^ (-(x : ℂ)) * exp z * upperIncompleteGamma x z := by
    rw [IncompleteGammaFractions.normalizedTarget, cpow_sub _ _ hz0, cpow_one, cpow_neg]
    field_simp
  rwa [hval] at h

/-- Each numerator is an entire function of `a`. -/
theorem differentiable_elem (z : ℂ) (k : ℕ) : Differentiable ℂ (fun a => elem a z k) := by
  unfold elem num
  split_ifs <;> fun_prop

/-- **Vitali's theorem for the tails.** Far enough out, the tails of Legendre's fraction
converge for every `a` with `‖a‖ < R`, to a holomorphic function of `a`. -/
theorem exists_tail_limit {z : ℂ} (hz : z ∈ slitPlane) {R : ℝ} (hR : 1 ≤ R) {J : ℕ}
    (hJ : R + 2 * R ^ 2 / (‖z‖ * (rot z).re ^ 2) < ((J : ℝ) + 1) / 2) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (Metric.ball 0 R) ∧ ∀ a ∈ Metric.ball (0 : ℂ) R,
      Tendsto (ofFun 0 (fun k => elem a z (k + (J + 1))) (fun _ => 1)).convs atTop
        (𝓝 (q a)) := by
  have hω := norm_rot hz
  have hc := re_rot_pos hz
  set F : ℕ → ℂ → ℂ := fun n a =>
    (ofFun 0 (fun k => elem a z (k + (J + 1))) (fun _ => 1)).convs n
  have hpar : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ k, Parabola (rot z) (elem a z (k + (J + 1))) :=
    fun a ha => parabola_elem hz (by linarith) (by simpa using ha) hJ
  have hF : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball 0 R) := fun n =>
    ofFun_convs_differentiableOn (h := fun _ => 0) (a := fun k a => elem a z (k + (J + 1)))
      (b := fun _ _ => 1) (differentiableOn_const 0)
      (fun k => (differentiable_elem z _).differentiableOn) (fun _ => differentiableOn_const 1) n
      (fun a ha => (ofFun_parabola_bound hω hc (fun k _ => hpar a ha k) n).1)
  have hb : TauCeti.IsLocallyBoundedOn F (Metric.ball 0 R) :=
    IncompleteGammaFractions.isLocallyBoundedOn (β := fun a => 2 * ‖elem a z (0 + (J + 1))‖ /
      (rot z).re)
      (((differentiable_elem z _).continuous.norm.const_smul (2 : ℝ)).div_const _).continuousOn
      (fun n a ha => (ofFun_parabola_bound hω hc (fun k _ => hpar a ha k) n).2.1)
  set A : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ioo (-1 / 2) 0
  have hAΩ : A ⊆ Metric.ball 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have h0 : (-1 / 4 : ℂ) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith
  have hacc : AccPt (-1 / 4 : ℂ) (𝓟 A) :=
    accPt_iff_frequently_nhdsNE.mpr frequently_ofReal_Ioo
  obtain ⟨q, hq, -, hconv⟩ := TauCeti.vitali_of_tendsto Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hF hb hAΩ h0 hacc
    (g := fun a => limUnder atTop (fun n => F n a)) (by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : x < 1 := by linarith [hx.2]
      obtain ⟨u, hu⟩ := exists_tendsto_tail hω hc (fun k hk => parabola_elem_ofReal hz hx1 hk)
        (elem_ne_zero_ofReal hz hx1) (tendsto_ofReal hz hx1) (J + 1)
      exact tendsto_nhds_limUnder ⟨u, hu⟩)
  exact ⟨q, hq, fun a ha => hconv.tendsto_at ha⟩

/-- The value `z^{-a} e^z Γ(a, z)` of DLMF 8.9.2. -/
@[expose]
def target (a z : ℂ) : ℂ := z ^ (-a) * exp z * upperIncompleteGamma a z

/-- The value `z^{-a} e^z Γ(a, z)` is an entire function of `a`. -/
theorem differentiable_target {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ (fun a => target a z) :=
  ((differentiable_id.neg.const_cpow (Or.inl hz)).mul_const (exp z)).mul
    (differentiable_upperIncompleteGamma_parameter hz)

/-- The index `J` beyond which the tails satisfy the parabola condition for `‖a‖ < R`. -/
theorem exists_index (z : ℂ) (R : ℝ) :
    ∃ J : ℕ, R + 2 * R ^ 2 / (‖z‖ * (rot z).re ^ 2) < ((J : ℝ) + 1) / 2 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (R + 2 * R ^ 2 / (‖z‖ * (rot z).re ^ 2)))
  exact ⟨J, by linarith⟩

/-- **The limit relation on the parameter disc.** With the tail limit `q` of
`exists_tail_limit`, `A_{J+1} + A_J q(a) = z^{-a} e^z Γ(a, z) (B_{J+1} + B_J q(a))` for every
`‖a‖ < R`, where `A`, `B` are the continuants of Legendre's fraction. -/
theorem nums_add_eq_target_mul {z : ℂ} (hz : z ∈ slitPlane) {R : ℝ} (hR : 1 ≤ R) {J : ℕ}
    {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 R)) (hT : ∀ a ∈ Metric.ball (0 : ℂ) R,
      Tendsto (ofFun 0 (fun k => elem a z (k + (J + 1))) (fun _ => 1)).convs atTop
        (𝓝 (q a))) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) R) :
    (ofFun 0 (elem a z) (fun _ => 1)).nums (J + 1) +
        (ofFun 0 (elem a z) (fun _ => 1)).nums J * q a =
      target a z * ((ofFun 0 (elem a z) (fun _ => 1)).dens (J + 1) +
        (ofFun 0 (elem a z) (fun _ => 1)).dens J * q a) := by
  have hω := norm_rot hz
  have hc := re_rot_pos hz
  have hz0 := slitPlane_ne_zero hz
  have hcont := ofFun_continuants_differentiableOn (Ω := Metric.ball (0 : ℂ) R)
    (h := fun _ => 0) (a := fun k a => elem a z k) (b := fun _ _ => 1) (differentiableOn_const 0)
    (fun k => (differentiable_elem z k).differentiableOn) (fun _ => differentiableOn_const 1)
  have hd := fun n => (hcont n).1
  have hn := fun n => (hcont n).2
  set G : ℂ → ℂ := fun a => (ofFun 0 (elem a z) (fun _ => 1)).nums (J + 1) +
      (ofFun 0 (elem a z) (fun _ => 1)).nums J * q a -
      target a z * ((ofFun 0 (elem a z) (fun _ => 1)).dens (J + 1) +
        (ofFun 0 (elem a z) (fun _ => 1)).dens J * q a) with hGdef
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 R) :=
    ((hn (J + 1)).add ((hn J).mul hq)).sub ((differentiable_target hz0).differentiableOn.mul
      ((hd (J + 1)).add ((hd J).mul hq)))
  have hreal : ∀ w ∈ (fun x : ℝ => (x : ℂ)) '' Ioo (-1 / 2) 0, G w = 0 := by
    rintro _ ⟨x, hxI, rfl⟩
    have hx1 : x < 1 := by linarith [hxI.2]
    have hxB : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hxI.1, hxI.2]
    have h := nums_add_eq_mul_of_tail_compose (a := elem x z) (b := fun _ => 1) (J := J)
      (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
        (fun k hk => parabola_elem_ofReal hz hx1 (k := k + (J + 1)) (by omega)) m).1)
      (hT _ hxB) (tendsto_ofReal hz hx1)
      (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
        (fun k hk => parabola_elem_ofReal hz hx1 hk) m).1)
    simp only [hGdef, target]
    rw [h, sub_self]
  have hG0 := (hGd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (by rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith : (-1 / 4 : ℂ) ∈ _)
    (frequently_ofReal_Ioo.mono hreal)
  have := hG0 ha
  simp only [hGdef, Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-- Off `a ∈ {1, 2, …}` no numerator `k ≥ 1` vanishes. -/
theorem num_ne_zero {a : ℂ} (ha : ∀ j : ℕ, a ≠ j + 1) {k : ℕ} (hk : 1 ≤ k) : num a k ≠ 0 := by
  unfold num
  split_ifs with ho
  · intro h
    apply ha ((k + 1) / 2 - 1)
    have h1 : 1 ≤ (k + 1) / 2 := by omega
    rw [Nat.cast_sub h1] at *
    push_cast
    linear_combination -h
  · have : 1 ≤ k / 2 := by
      rcases Nat.even_or_odd k with he | ho'
      · obtain ⟨i, rfl⟩ := he; omega
      · exact absurd ho' ho
    exact_mod_cast (by omega : k / 2 ≠ 0)

/-- Off `a ∈ {1, 2, …}` no partial numerator vanishes. -/
theorem elem_ne_zero {a z : ℂ} (hz : z ≠ 0) (ha : ∀ j : ℕ, a ≠ j + 1) (k : ℕ) :
    elem a z k ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [elem, hz]
  · simp only [elem, show k ≠ 0 by omega, ↓reduceIte]
    exact div_ne_zero (num_ne_zero ha hk) hz

/-- DLMF 8.9.2 for complex `a` off the positive integers, in Mathlib's convergents. -/
theorem tendsto_of_ne {a z : ℂ} (hz : z ∈ slitPlane) (ha : ∀ j : ℕ, a ≠ j + 1) :
    Tendsto (ofFun 0 (elem a z) (fun _ => 1)).convs atTop (𝓝 (target a z)) := by
  have hω := norm_rot hz
  have hc := re_rot_pos hz
  have hz0 := slitPlane_ne_zero hz
  set R : ℝ := ‖a‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J, hJ⟩ := exists_index z R
  obtain ⟨q, hq, hT⟩ := exists_tail_limit hz hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel := nums_add_eq_target_mul hz hR hq hT haB
  set g := ofFun 0 (elem a z) (fun _ => 1)
  have hD := dens_add_ne_zero (fun k _ => elem_ne_zero hz0 ha k) hrel
  have hpar := parabola_elem hz (by linarith) (by simpa using haB) hJ
  have h := tendsto_convs_of_tail_compose (a := elem a z) (b := fun _ => 1) (J := J)
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc (fun k _ => hpar k) m).1)
    (hT a haB) hD
  rwa [hrel, mul_div_cancel_right₀ _ hD] at h

/-! ### Terminating fractions: `a` a positive integer -/

/-- The project's convergents freeze at the first vanishing partial numerator `a_p`. -/
theorem continuedFractionTail_eq_of_eq_zero {A B : ℕ → ℂ} {p : ℕ} (hp1 : 1 ≤ p)
    (hA : ∀ k, 1 ≤ k → k < p → A k ≠ 0) (hp : A p = 0) {N : ℕ} (hN : p ≤ N) :
    DLMF.Core.continuedFractionTail A B 0 N = (ofFun 0 A B).convs p := by
  have hlow : ∀ n ≤ p, DLMF.Core.continuedFractionContinuants A B 0 n =
      ((ofFun 0 A B).nums n, (ofFun 0 A B).dens n, false) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | n
      · simp [DLMF.Core.continuedFractionContinuants, ofFun_nums_zero, ofFun_dens_zero]
      · simp [DLMF.Core.continuedFractionContinuants, ofFun_nums_one, ofFun_dens_one]
      · have h1 := ih (n + 1) (by omega) (by omega)
        have h0 := ih n (by omega) (by omega)
        have han : A (n + 1) ≠ 0 := hA (n + 1) (by omega) (by omega)
        rw [DLMF.Core.continuedFractionContinuants, h1, h0, ofFun_nums_add_two, ofFun_dens_add_two]
        simp [han, GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen]
  have hhigh : ∀ i, (DLMF.Core.continuedFractionContinuants A B 0 (p + i)).1 =
      (ofFun 0 A B).nums p ∧
      (DLMF.Core.continuedFractionContinuants A B 0 (p + i)).2.1 = (ofFun 0 A B).dens p ∧
      (1 ≤ i → (DLMF.Core.continuedFractionContinuants A B 0 (p + i)).2.2 = true) := by
    intro i
    induction i with
    | zero => rw [add_zero, hlow p le_rfl]; exact ⟨rfl, rfl, fun h => by omega⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨m, hm⟩ : ∃ m, p + i = m + 1 := ⟨p + i - 1, by omega⟩
      rw [show p + (i + 1) = m + 2 by omega, DLMF.Core.continuedFractionContinuants]
      rw [hm] at h1 h2 h3
      have hcond : (DLMF.Core.continuedFractionContinuants A B 0 (m + 1)).2.2 = true ∨
          A (0 + m + 1) = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · right; rw [show 0 + m + 1 = p by omega]; exact hp
        · left; exact h3 hi
      simp only [hcond, ↓reduceIte]
      exact ⟨h1, h2, fun _ => by simp⟩
  obtain ⟨i, rfl⟩ : ∃ i, N = p + i := ⟨N - p, by omega⟩
  obtain ⟨h1, h2, -⟩ := hhigh i
  rw [DLMF.Core.continuedFractionTail, h1, h2]
  rfl

/-- With `a₀ = 0` all numerator continuants vanish. -/
theorem ofFun_nums_eq_zero {a b : ℕ → ℂ} (ha : a 0 = 0) (n : ℕ) : (ofFun 0 a b).nums n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rfl
    · rw [ofFun_nums_one, ha, mul_zero, add_zero]
    · rw [ofFun_nums_add_two, ih (n + 1) (by omega), ih n (by omega)]; ring

/-- The denominator continuants do not depend on `a₀`. -/
theorem ofFun_dens_congr {a a' b : ℕ → ℂ} (ha : ∀ k, 1 ≤ k → a k = a' k) (n : ℕ) :
    (ofFun 0 a b).dens n = (ofFun 0 a' b).dens n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_dens_zero, ofFun_dens_zero]
    · rw [ofFun_dens_one, ofFun_dens_one]
    · rw [ofFun_dens_add_two, ofFun_dens_add_two, ih (n + 1) (by omega), ih n (by omega),
        ha (n + 1) (by omega)]

/-- At `a = j + 1` the numerators beyond the vanishing one are positive multiples of `1/z`. -/
theorem elem_nat_eq (j : ℕ) (z : ℂ) {k : ℕ} (hk : 2 * j + 2 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ elem ((j : ℂ) + 1) z k = (m : ℂ) / z := by
  simp only [elem, show k ≠ 0 by omega, ↓reduceIte, num]
  split_ifs with ho
  · obtain ⟨i, rfl⟩ := ho
    refine ⟨(2 * i + 1 + 1) / 2 - (j + 1), by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  · exact ⟨k / 2, by omega, rfl⟩

/-- At `a = j + 1` the numerators before index `2j + 1` are nonzero. -/
theorem elem_nat_ne_zero (j : ℕ) {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : k < 2 * j + 1) :
    elem ((j : ℂ) + 1) z k ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [elem, hz]
  simp only [elem, show k ≠ 0 by omega, ↓reduceIte, num]
  refine div_ne_zero ?_ hz
  split_ifs with ho
  · intro h
    have h' : (((k + 1) / 2 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by push_cast; linear_combination h
    have := Nat.cast_injective h'
    omega
  · have : 1 ≤ k / 2 := by
      rcases Nat.even_or_odd k with he | ho'
      · obtain ⟨i, rfl⟩ := he; omega
      · exact absurd ho' ho
    exact_mod_cast (by omega : k / 2 ≠ 0)

/-- At `a = j + 1` the numerator of index `2j + 1` vanishes. -/
theorem elem_nat_zero (j : ℕ) (z : ℂ) : elem ((j : ℂ) + 1) z (2 * j + 1) = 0 := by
  simp only [elem, show 2 * j + 1 ≠ 0 by omega, ↓reduceIte, num, odd_two_mul_add_one,
    show (2 * j + 1 + 1) / 2 = j + 1 by omega]
  push_cast; ring

/-- At `a = j + 1`, the fraction after the vanishing numerator `a_{2j+1}`, closed at index
`r + 1` by a tail limit `τ`, has `B'_{r+1} + B'_r τ ≠ 0` (all its later numerators are positive
multiples of `1/z`, so the parabola theorem and the determinant formula apply). -/
theorem tail_dens_add_ne_zero (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (r : ℕ) {τ : ℂ}
    (hT : Tendsto (ofFun 0 (fun k => elem ((j : ℂ) + 1) z (k + (2 * j + 1 + r + 1)))
      (fun _ => 1)).convs atTop (𝓝 τ)) :
    (ofFun 0 (fun k => elem ((j : ℂ) + 1) z (k + (2 * j + 1))) (fun _ => 1)).dens (r + 1) +
      (ofFun 0 (fun k => elem ((j : ℂ) + 1) z (k + (2 * j + 1))) (fun _ => 1)).dens r * τ ≠ 0 := by
  have hω := norm_rot hz
  have hc := re_rot_pos hz
  set Wa : ℕ → ℂ := fun k => if k = 0 then z⁻¹ else elem ((j : ℂ) + 1) z (k + (2 * j + 1))
    with hWa
  have hWnat : ∀ k, ∃ m : ℕ, 1 ≤ m ∧ Wa k = (m : ℂ) / z := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, le_rfl, by simp [hWa]⟩
    · simp only [hWa, show k ≠ 0 by omega, ↓reduceIte]
      exact elem_nat_eq j z (by omega)
  have hWpar : ∀ k, Parabola (rot z) (Wa k) := by
    intro k
    obtain ⟨m, -, hm⟩ := hWnat k
    rw [hm]
    exact_mod_cast parabola_div_ofReal hz (Nat.cast_nonneg m)
  have hWne : ∀ k, Wa k ≠ 0 := by
    intro k
    obtain ⟨m, hm1, hm⟩ := hWnat k
    rw [hm]
    exact div_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (slitPlane_ne_zero hz)
  have hWdens : ∀ n, (ofFun 0 Wa (fun _ => (1 : ℂ))).dens n =
      (ofFun 0 (fun k => elem ((j : ℂ) + 1) z (k + (2 * j + 1))) (fun _ => 1)).dens n :=
    ofFun_dens_congr (fun k hk => by simp [hWa, show k ≠ 0 by omega])
  have hWtail : (fun k => Wa (k + (r + 1))) = fun k => elem ((j : ℂ) + 1) z
      (k + (2 * j + 1 + r + 1)) := by
    funext k
    simp only [hWa, show k + (r + 1) ≠ 0 by omega, ↓reduceIte]
    congr 1
    omega
  have hTW : Tendsto (ofFun 0 (fun k => Wa (k + (r + 1))) (fun _ => (1 : ℂ))).convs atTop
      (𝓝 τ) := by
    rw [hWtail]; exact hT
  obtain ⟨w, hw⟩ := exists_tendsto_of_tail hω hc hWpar (r + 1) ⟨τ, hTW⟩
  have hWrel := nums_add_eq_mul_of_tail_compose (a := Wa) (b := fun _ => 1) (J := r)
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc
      (fun k _ => hWpar (k + (r + 1))) m).1) hTW hw
    (Eventually.of_forall fun m => (ofFun_parabola_bound hω hc (fun k _ => hWpar k) m).1)
  have := dens_add_ne_zero (fun k _ => hWne k) hWrel
  rwa [hWdens, hWdens] at this

/-- DLMF 8.9.2 at `a = j + 1`: the terminating fraction, the convergent before the vanishing
numerator `a_{2j+1}`, equals `z^{-a} e^z Γ(a, z)`. -/
theorem convs_nat_eq_target (j : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (ofFun 0 (elem ((j : ℂ) + 1) z) (fun _ => 1)).convs (2 * j + 1) = target ((j : ℂ) + 1) z := by
  have hz0 := slitPlane_ne_zero hz
  set a : ℂ := (j : ℂ) + 1 with hadef
  set R : ℝ := ‖a‖ + 1 with hRdef
  have hR : 1 ≤ R := by linarith [norm_nonneg a]
  obtain ⟨J, hJ⟩ := exists_index z R
  obtain ⟨q, hq, hT⟩ := exists_tail_limit hz hR hJ
  have haB : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hrel := nums_add_eq_target_mul hz hR hq hT haB
  have hna : ‖a‖ = j + 1 := by
    rw [hadef, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hJp : 2 * j + 1 ≤ J := by
    rw [hRdef, hna] at hJ
    have h0 : 0 ≤ 2 * ((j : ℝ) + 1 + 1) ^ 2 / (‖z‖ * (rot z).re ^ 2) := by positivity
    have : (2 * j + 1 : ℝ) < J := by linarith
    exact_mod_cast this.le
  obtain ⟨r, rfl⟩ : ∃ r, J = 2 * j + 1 + r := ⟨J - (2 * j + 1), by omega⟩
  set g := ofFun 0 (elem a z) (fun _ => (1 : ℂ))
  set T' := ofFun 0 (fun k => elem a z (k + (2 * j + 1))) (fun _ => (1 : ℂ)) with hT'
  have hT'n : ∀ n, T'.nums n = 0 := ofFun_nums_eq_zero (by simp [elem_nat_zero, hadef])
  have hcomp : ∀ n, g.nums (2 * j + 1 + n) = g.nums (2 * j + 1) * T'.dens n ∧
      g.dens (2 * j + 1 + n) = g.dens (2 * j + 1) * T'.dens n := by
    intro n
    obtain ⟨c1, c2⟩ := ofFun_continuants_compose 0 (elem a z) (fun _ => (1 : ℂ)) (2 * j) n
    change g.nums (2 * j + 1 + n) = g.nums (2 * j + 1) * T'.dens n + g.nums (2 * j) * T'.nums n
      at c1
    change g.dens (2 * j + 1 + n) = g.dens (2 * j + 1) * T'.dens n + g.dens (2 * j) * T'.nums n
      at c2
    rw [hT'n, mul_zero, add_zero] at c1 c2
    exact ⟨c1, c2⟩
  have hE0 := tail_dens_add_ne_zero j hz r (hT a haB)
  obtain ⟨h1, h1'⟩ := hcomp (r + 1)
  obtain ⟨h0, h0'⟩ := hcomp r
  rw [← add_assoc] at h1 h1'
  rw [h1, h0, h1', h0'] at hrel
  have hnum : g.nums (2 * j + 1) = target a z * g.dens (2 * j + 1) :=
    mul_right_cancel₀ hE0 (by linear_combination hrel)
  have hd0 : g.dens (2 * j + 1) ≠ 0 := by
    simpa using dens_add_ne_zero (J := 2 * j) (τ := 0)
      (fun k hk => elem_nat_ne_zero j hz0 (by omega)) (by simpa using hnum)
  change g.nums (2 * j + 1) / g.dens (2 * j + 1) = _
  rw [hnum, mul_div_cancel_right₀ _ hd0]

/-- DLMF 8.9.2 for every complex `a`, in the project's continued-fraction convention. -/
theorem hasContinuedFraction (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DLMF.Core.HasContinuedFraction (elem a z) (fun _ => 1) (target a z) := by
  by_cases ha : ∀ j : ℕ, a ≠ j + 1
  · exact (IncompleteGammaFractions.hasContinuedFraction_iff
      (fun k _ => elem_ne_zero (slitPlane_ne_zero hz) ha k) _).mpr (tendsto_of_ne hz ha)
  push Not at ha
  obtain ⟨j, rfl⟩ := ha
  unfold DLMF.Core.HasContinuedFraction
  rw [← convs_nat_eq_target j hz]
  refine tendsto_atTop_of_eventually_const (i₀ := 2 * j + 1) fun N hN => ?_
  exact continuedFractionTail_eq_of_eq_zero (by omega)
    (fun k _ hk => elem_nat_ne_zero j (slitPlane_ne_zero hz) hk) (elem_nat_zero j z) hN

end LegendreFractionComplex

/-- DLMF 8.9.2: for every complex `a` and `z` in the slit plane,
`z^{-a} e^z Γ(a, z)` is the continued fraction with partial numerators
`z⁻¹, (1-a)/z, 1/z, (2-a)/z, 2/z, …` and all partial denominators `1`, with the principal
power. -/
@[dlmf 8.9.E2]
theorem upperIncompleteGamma_continuedFraction_complex (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasContinuedFraction
        (fun k => if k=0 then z⁻¹ else (if Odd k then ((k+1)/2 : ℕ)-a else ((k/2 : ℕ) : ℂ))/z)
        (fun _ => 1) (z^(-a)*exp z*upperIncompleteGamma a z) :=
  LegendreFractionComplex.hasContinuedFraction a hz

/-- DLMF 8.10.1: for `a ≤ 1` and `x > 0`, `x^{1-a} e^x Γ(a, x) ≤ 1`. -/
@[dlmf 8.10.E1]
theorem upperIncompleteGamma_bound_le_one {a x : ℝ} (ha1 : a ≤ 1) (hx : 0 < x) :
    x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re ≤ 1 := by
  have h := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_le ha1 hx
  have e : x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) = 1 := by
    rw [show x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) =
        (x^(1-a)*x^(a-1))*(Real.exp x*Real.exp (-x)) by ring,
      ← Real.rpow_add hx, ← Real.exp_add]; simp
  calc _ ≤ x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) := by gcongr
    _ = 1 := e

/-- DLMF 8.10.1: for `a ≥ 1` and `x > 0`, `x^{1-a} e^x Γ(a, x) ≥ 1`. -/
@[dlmf 8.10.E1]
theorem upperIncompleteGamma_bound_ge_one {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) :
    1 ≤ x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re := by
  have h := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_ge ha hx
  have e : x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) = 1 := by
    rw [show x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) =
        (x^(1-a)*x^(a-1))*(Real.exp x*Real.exp (-x)) by ring,
      ← Real.rpow_add hx, ← Real.exp_add]; simp
  calc (1:ℝ) = x^(1-a)*Real.exp x*(x^(a-1)*Real.exp (-x)) := e.symm
    _ ≤ _ := by gcongr

/-- The first-order real incomplete-Gamma remainder ratio. -/
@[expose,
  dlmf 8.10.E3]
def Real.upperGammaTheta (a x : ℝ) : ℝ :=
  if a=1 then 1 else (x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re-1)*x/(a-1)

/-- DLMF 8.10.3: for `x > 0`, `x^{1-a} e^x Γ(a, x) = 1 + (a-1) x⁻¹ θ(a, x)`, with
`θ = Real.upperGammaTheta`. -/
@[dlmf 8.10.E3]
theorem Real.upperGammaTheta_identity {a x : ℝ} (hx : 0 < x) :
    x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re=1+(a-1)/x*Real.upperGammaTheta a x := by
  rw [Real.upperGammaTheta]
  split_ifs with h
  · subst h
    rw [ofReal_one, upperIncompleteGamma_one, ← ofReal_neg, ← ofReal_exp, ofReal_re, sub_self,
      Real.rpow_zero, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  · have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

/-- The remainder ratio tends to one in DLMF §8.10. -/
theorem Real.upperGammaTheta_limit (a : ℝ) :
    Tendsto (Real.upperGammaTheta a) atTop (𝓝 1) := by
  by_cases ha : a = 1
  · subst ha
    exact tendsto_const_nhds.congr fun x => by simp [Real.upperGammaTheta]
  have ha1 : (a:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h := hasAsymptoticExpansion_upperIncompleteGamma (a:ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    smul_eq_mul] at h
  set D : ℝ → ℂ := fun x => upperIncompleteGamma a x - (exp (-(x:ℂ)) * (x:ℂ)^((a:ℂ)-1-((0:ℕ):ℂ)) *
    pochhammer (1-a) 0 + exp (-(x:ℂ)) * (x:ℂ)^((a:ℂ)-1-((1:ℕ):ℂ)) * ((-1)^1*pochhammer (1-a) 1))
  have hf := (isBigO_refl (fun x : ℝ => (x:ℂ)^(2-(a:ℂ))*exp (x:ℂ)) atTop).mul h
  -- the comparison function tends to zero
  have hg : Tendsto (fun x : ℝ =>
      (x:ℂ)^(2-(a:ℂ))*exp (x:ℂ)*(exp (-(x:ℂ))*(x:ℂ)^((a:ℂ)-1-((2:ℕ):ℂ))))
      atTop (𝓝 0) := by
    have he : (fun x : ℝ => (x:ℂ)^(2-(a:ℂ))*exp (x:ℂ)*(exp (-(x:ℂ))*(x:ℂ)^((a:ℂ)-1-((2:ℕ):ℂ))))
        =ᶠ[atTop] fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
      have hee : exp (x:ℂ) * exp (-(x:ℂ)) = 1 := by rw [← Complex.exp_add]; simp
      rw [show (x:ℂ)^(2-(a:ℂ))*exp (x:ℂ)*(exp (-(x:ℂ))*(x:ℂ)^((a:ℂ)-1-((2:ℕ):ℂ))) =
        (exp (x:ℂ) * exp (-(x:ℂ))) * ((x:ℂ)^(2-(a:ℂ))*(x:ℂ)^((a:ℂ)-1-((2:ℕ):ℂ))) by ring,
        hee, one_mul, ← cpow_add _ _ hx0, show 2-(a:ℂ)+((a:ℂ)-1-((2:ℕ):ℂ)) = -1 by push_cast; ring,
        cpow_neg_one, ofReal_inv]
    refine Tendsto.congr' he.symm ?_
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have hf0 := hf.trans_tendsto hg
  -- relate to θ
  refine (((Complex.continuous_re.tendsto _).comp hf0).div_const (a-1) |>.const_add 1).congr'
      ?_ |>.mono_right ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply, D]
    have hc : (x:ℂ)^(2-(a:ℂ))*cexp x = ((x^(2-a)*Real.exp x : ℝ):ℂ) := by
      rw [ofReal_mul, ofReal_cpow hx.le, ofReal_exp]; push_cast; ring
    have hsum : exp (-(x:ℂ)) * (x:ℂ)^((a:ℂ)-1-((0:ℕ):ℂ)) * pochhammer (1-a) 0 +
        exp (-(x:ℂ)) * (x:ℂ)^((a:ℂ)-1-((1:ℕ):ℂ)) * ((-1)^1*pochhammer (1-a) 1) =
        ((Real.exp (-x) * x^(a-1) - Real.exp (-x) * x^(a-2) * (1-a) : ℝ) : ℂ) := by
      push_cast
      rw [ofReal_cpow hx.le, ofReal_cpow hx.le]
      simp [pochhammer]
      ring_nf
    rw [hc, hsum, re_ofReal_mul, sub_re, ofReal_re, Real.upperGammaTheta]
    simp only [ha, ↓reduceIte]
    set u := x^(1-a) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hx _
    have e1 : x^(2-a) = x*u := by
      rw [hu, show 2-a = 1 + (1-a) by ring, Real.rpow_add hx, Real.rpow_one]
    have e2 : x^(a-1) = u⁻¹ := by
      rw [hu, ← Real.rpow_neg hx.le]; ring_nf
    have e3 : x^(a-2) = u⁻¹*x⁻¹ := by
      rw [hu, ← Real.rpow_neg hx.le, ← Real.rpow_neg_one, ← Real.rpow_add hx]; ring_nf
    have hee : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [e1, e2, e3]
    field_simp
    linear_combination (-(x-(1-a))) * hee
  · simp

/-- DLMF 8.10.4: for `a ≤ 2` and `x > 0`, `0 < θ(a, x) ≤ 1`. -/
@[dlmf 8.10.E4]
theorem Real.upperGammaTheta_bounds {a x : ℝ} (ha : a ≤ 2) (hx : 0 < x) :
    0 < Real.upperGammaTheta a x ∧ Real.upperGammaTheta a x ≤ 1 := by
  by_cases h1 : a = 1
  · simp [Real.upperGammaTheta, h1]
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hrec := upperIncompleteGamma_add_one ((a:ℂ)-1) hx0
  rw [sub_add_cancel] at hrec
  have e : ((x:ℂ)^((a:ℂ)-1)*exp (-(x:ℂ))).re = x^(a-1)*Real.exp (-x) := by
    rw [show (a:ℂ)-1 = ((a-1:ℝ):ℂ) by push_cast; ring, ← ofReal_cpow hx.le, ← ofReal_neg,
      ← ofReal_exp, ← ofReal_mul, ofReal_re]
  have hre : (upperIncompleteGamma a x).re = (a-1)*(upperIncompleteGamma ((a-1:ℝ):ℂ) x).re +
      x^(a-1)*Real.exp (-x) := by
    rw [hrec, add_re, e]; push_cast
    simp [Complex.mul_re]
  have hθ : Real.upperGammaTheta a x =
      x^(2-a)*Real.exp x*(upperIncompleteGamma ((a-1:ℝ):ℂ) x).re := by
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr h1
    simp only [Real.upperGammaTheta, h1, ↓reduceIte]
    rw [hre]
    have hu : x^(1-a)*x^(a-1) = 1 := by rw [← Real.rpow_add hx]; simp
    have hv : x^(2-a) = x^(1-a)*x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
    have hee : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [hv]
    field_simp
    linear_combination Real.exp x*Real.exp (-x)*hu + hee
  have hle := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_le (a := a-1) (by linarith) hx
  have hpos := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_pos (a := a-1) hx
      (IncompleteGammaRealIntegrals.integrableOn_rpow_exp_of_le_one (by linarith) hx)
  rw [hθ]
  refine ⟨by positivity, ?_⟩
  calc x^(2-a)*Real.exp x*(upperIncompleteGamma ((a-1:ℝ):ℂ) x).re ≤
         x^(2-a)*Real.exp x*(x^(a-1-1)*Real.exp (-x)) := by
        gcongr
    _ = 1 := by
      rw [show x^(2-a)*Real.exp x*(x^(a-1-1)*Real.exp (-x)) =
          (x^(2-a)*x^(a-1-1))*(Real.exp x*Real.exp (-x)) by ring,
        ← Real.rpow_add hx, ← Real.exp_add]; ring_nf; simp

/-- Finite Legendre convergents giving A_n and B_n. -/
@[expose]
def Real.upperGammaPade (upper : Bool) (n : ℕ) (a x : ℝ) : ℝ :=
  (continuedFractionTail
      (fun k => if k=0 then x else if Odd k then ((k+1)/2 : ℕ)-a else ((k/2 : ℕ) : ℝ))
      (fun k => if Even k then (x : ℂ) else 1) 0 (2*n+if upper then 1 else 0)).re

/-- DLMF 8.10.5: for `a < 1`, `x > 0` and `n ≥ 1`, the scaled upper incomplete Gamma function
`x^{1-a} e^x Γ(a, x)` lies strictly between the lower and upper Padé-type bounds
`upperGammaPade false n a x` and `upperGammaPade true n a x`. -/
@[dlmf 8.10.E5]
theorem Real.upperGammaPade_bounds {a x : ℝ} (ha : a < 1) (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    Real.upperGammaPade false n a x < x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re ∧
        x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re < Real.upperGammaPade true n a x := by
  have key : ∀ (u : Bool), Real.upperGammaPade u n a x =
      (GenContFract.ofFun 0 (IncompleteGammaFractions.padeNumerator a x)
          (DLMF.Statistical.LegendreGammaContinuedFraction.denominator x)).convs
        (2*n+if u then 1 else 0) := by
    intro u
    rw [Real.upperGammaPade,
        IncompleteGammaFractions.continuedFractionTail_ofReal
            (a := IncompleteGammaFractions.padeNumerator a x)
      (b := DLMF.Statistical.LegendreGammaContinuedFraction.denominator x)
      (fun k => ?_) (fun k => ?_)
      (fun k _ => (IncompleteGammaFractions.padeNumerator_pos ha hx k).ne'), ofReal_re]
    · simp only [IncompleteGammaFractions.padeNumerator,
        DLMF.Statistical.LegendreGammaContinuedFraction.numerator]
      rcases Nat.even_or_odd k with hk | hk
      · have h2 : k % 2 = 0 := Nat.even_iff.mp hk
        have : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
        split_ifs <;> simp_all
      · have h2 : k % 2 = 1 := Nat.odd_iff.mp hk
        split_ifs with h0
        · simp_all
        · have : (k + 1) / 2 = k / 2 + 1 := by omega
          rw [this]; push_cast; ring
    · simp only [DLMF.Statistical.LegendreGammaContinuedFraction.denominator]
      rcases Nat.even_or_odd k with hk | hk
      · simp [hk, Nat.even_iff.mp hk]
      · have h1 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        have h2 : ¬ k % 2 = 0 := by have := Nat.odd_iff.mp hk; omega
        simp [h1, h2]
  rw [key, key]
  exact ⟨IncompleteGammaFractions.pade_lt ha hx hn, by
      simpa using IncompleteGammaFractions.lt_pade ha hx n⟩

/-- DLMF 8.10.6: the first two pairs of bounds of 8.10.5, for `a < 1` and `x > 0`:
`x/(x+1-a)`, `(x+1)/(x+2-a)`, `x(x+3-a)/(x² + 2(2-a)x + (1-a)(2-a))` and
`(x² + (5-a)x + 2)/(x² + 2(3-a)x + (2-a)(3-a))`. -/
@[dlmf 8.10.E6]
theorem Real.upperGammaPade_first {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    Real.upperGammaPade false 1 a x=x/(x+1-a) ∧ Real.upperGammaPade true 1 a x=(x+1)/(x+2-a) ∧
        Real.upperGammaPade false 2 a x=x*(x+3-a)/(x^2+2*(2-a)*x+(1-a)*(2-a)) ∧
        Real.upperGammaPade true 2 a x=(x^2+(5-a)*x+2)/(x^2+2*(3-a)*x+(2-a)*(3-a)) := by
  have h1 : (1:ℂ) - (a:ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
  have h2 : (2:ℂ) - (a:ℂ) ≠ 0 := by
    rw [← ofReal_ofNat, ← ofReal_sub, ofReal_ne_zero]; linarith
  have hc : ∀ r : ℝ, 0 < r → (r:ℂ) ≠ 0 := fun r hr => ofReal_ne_zero.mpr hr.ne'
  have d1 := hc (x+1-a) (by linarith)
  have d2 := hc (x+2-a) (by linarith)
  have d3 := hc (x^2+2*(2-a)*x+(1-a)*(2-a)) (by nlinarith)
  have d4 := hc (x^2+2*(3-a)*x+(2-a)*(3-a)) (by nlinarith)
  have hx0 := hc x hx
  push_cast at d1 d2 d3 d4
  simp only [Real.upperGammaPade, continuedFractionTail]
  simp [continuedFractionContinuants.eq_def, GenContFract.nextConts, GenContFract.nextNum,
      GenContFract.nextDen, h1, h2,
    show ¬ Odd 2 by decide, show Odd 3 by decide, show ¬ Odd 4 by decide, show Odd 1 by decide,
    show Even 2 by decide, show ¬ Even 3 by decide, show Even 4 by decide, show ¬ Even 1 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_re (x/(x+1-a))]; congr 1; push_cast; ring_nf
  · rw [← Complex.ofReal_re ((x+1)/(x+2-a))]; congr 1; push_cast
    rw [div_eq_div_iff (by rw [show (x:ℂ)*(x+(1-a))+x = x*(x+2-a) by ring];
                           exact mul_ne_zero hx0 d2) d2]
    ring
  · rw [← Complex.ofReal_re (x*(x+3-a)/(x^2+2*(2-a)*x+(1-a)*(2-a)))]; congr 1; push_cast
    rw [div_eq_div_iff (by
                          rw [show (x:ℂ)*(x+(1-a))+x+(2-a)*(x+(1-a)) =
                            x^2+2*(2-a)*x+(1-a)*(2-a) by ring]; exact d3) d3]
    ring
  · rw [← Complex.ofReal_re ((x^2+(5-a)*x+2)/(x^2+2*(3-a)*x+(2-a)*(3-a)))]; congr 1; push_cast
    rw [div_eq_div_iff (by
                          rw [show (x:ℂ)*(x*(x+(1-a))+x+(2-a)*(x+(1-a)))+2*(x*(x+(1-a))+x) =
                            x*(x^2+2*(3-a)*x+(2-a)*(3-a)) by ring]; exact mul_ne_zero hx0 d4) d4]
    ring

/-- DLMF 8.10.7: for `Re a > 0` and `x > 0`, `∫₀^x t^{a-1} e^t dt = Γ(a) x^a γ*(a, -x)`. -/
@[dlmf 8.10.E7]
theorem incompleteGamma_positive_exponential_integral {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, (t : ℂ)^(a-1)*exp t)=Gamma a*(x : ℂ)^a*tricomiIncompleteGamma a (-x) := by
  have hG : Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  rw [tricomiIncompleteGamma_integral ha, ← mul_assoc, mul_assoc (Gamma a),
      mul_comm ((x:ℂ)^a), ← mul_assoc,
    mul_one_div_cancel hG, one_mul]
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => (t : ℂ)^(a-1)*exp t) hx.ne'
  simp only [mul_zero, mul_one] at hsub
  have hJ : (∫ s in (0:ℝ)..1, ((x * s : ℝ) : ℂ)^(a-1)*exp ((x * s : ℝ) : ℂ)) =
      (x:ℂ)^(a-1) * ∫ t in (0:ℝ)..1, (t : ℂ)^(a-1)*exp (- -(x:ℂ)*t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := by
      rw [Set.uIcc_of_le zero_le_one] at hs; exact hs.1
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hx.le hs0, neg_neg]; ring
  rw [hJ] at hsub
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have ha1 : (x:ℂ)^a = (x:ℂ) * (x:ℂ)^(a-1) := by
    conv_lhs => rw [show a = 1 + (a-1) by ring, cpow_add _ _ hx0, cpow_one]
  rw [ha1, mul_assoc, hsub, Complex.real_smul, ← mul_assoc, ofReal_inv,
      mul_inv_cancel₀ hx0, one_mul]

/-- A function continuous on `[0,∞)`, vanishing at `0`, with positive derivative on `(0,∞)`
is positive on `(0,∞)`. -/
theorem IncompleteGammaBounds.pos_of_hasDerivAt {f f' : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hp : ∀ x, 0 < x → 0 < f' x) (h0 : f 0 = 0)
    {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm : StrictMonoOn f (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0) hc
    (fun y hy => by rw [interior_Ici] at hy; rw [(hd y hy).deriv]; exact hp y hy)
  have := hm self_mem_Ici (mem_Ici.mpr hx.le) hx
  rwa [h0] at this

/-- At `x`, the function `(fun x : ℝ => x^a*Real.exp x)` has derivative `((a/x+1)*(x^a*Real.exp
x))`. -/
theorem IncompleteGammaBounds.hasDerivAt_rpow_mul_exp {a x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x^a*Real.exp x) ((a/x+1)*(x^a*Real.exp x)) x := by
  have h := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul (Real.hasDerivAt_exp x))
  convert h using 1
  rw [Real.rpow_sub hx, Real.rpow_one]; field_simp

/-- The function `(fun x : ℝ => x^a*Real.exp x)` is continuous. -/
theorem IncompleteGammaBounds.continuous_rpow_mul_exp {a : ℝ} (ha : 0 < a) :
    Continuous (fun x : ℝ => x^a*Real.exp x) :=
  (Real.continuous_rpow_const ha.le).mul Real.continuous_exp

/-- Integrability between the indicated endpoints: `IntervalIntegrable (fun t : ℝ =>
t^(a-1)*Real.exp t) volume u v`. -/
theorem IncompleteGammaBounds.intervalIntegrable_rpow_mul_exp {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => t^(a-1)*Real.exp t) volume u v :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
    Real.continuous_exp.continuousOn

/-- The function `(fun x : ℝ => ∫ t in (0:ℝ)..x, t^(a-1)*Real.exp t)` is continuous. -/
theorem IncompleteGammaBounds.continuous_primitive_rpow_mul_exp {a : ℝ} (ha : 0 < a) :
    Continuous (fun x : ℝ => ∫ t in (0:ℝ)..x, t^(a-1)*Real.exp t) :=
  intervalIntegral.continuous_primitive (IncompleteGammaBounds.intervalIntegrable_rpow_mul_exp ha) 0

/-- At `x`, the function `(fun x : ℝ => ∫ t in (0:ℝ)..x, t^(a-1)*Real.exp t)` has derivative
`(x^(a-1)*Real.exp x)`. -/
theorem IncompleteGammaBounds.hasDerivAt_primitive_rpow_mul_exp {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => ∫ t in (0:ℝ)..x, t^(a-1)*Real.exp t) (x^(a-1)*Real.exp x) x := by
  have hcont : ContinuousOn (fun t : ℝ => t^(a-1)*Real.exp t) (Ioi 0) := fun t ht =>
    ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))).mul
      Real.continuous_exp.continuousAt).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
      (IncompleteGammaBounds.intervalIntegrable_rpow_mul_exp ha 0 x)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))

/-- The bounds behind DLMF 8.10.8–8.10.9: for `a, x > 0`, with
`S = a x^{-a} e^{-x} ∫₀^x t^{a-1} e^t dt`, one has `(a+1)(a+2) - x < (a+1)(a+2+x) S` and
`S < (a+1)/(a+1+x)`. -/
theorem IncompleteGammaBounds.positive_exponential_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (a+1)*(a+2)-x < ((a+1)*(a+2+x))*(a*x^(-a)*Real.exp (-x)*(∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp t))
        ∧ a*x^(-a)*Real.exp (-x)*(∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp t) < (a+1)/(a+1+x) := by
  set P : ℝ → ℝ := fun x => x^a*Real.exp x with hPdef
  set G : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, t^(a-1)*Real.exp t with hGdef
  have hP := fun y (hy : 0 < y) => IncompleteGammaBounds.hasDerivAt_rpow_mul_exp (a := a) hy
  have hG := fun y (hy : 0 < y) => IncompleteGammaBounds.hasDerivAt_primitive_rpow_mul_exp ha hy
  have hGd : ∀ y, 0 < y → y^(a-1)*Real.exp y = P y / y := by
    intro y hy; simp only [P]; rw [Real.rpow_sub hy, Real.rpow_one]; ring
  have hPc : Continuous P := IncompleteGammaBounds.continuous_rpow_mul_exp ha
  have hGc : Continuous G := IncompleteGammaBounds.continuous_primitive_rpow_mul_exp ha
  have hP0 : P 0 = 0 := by simp [P, Real.zero_rpow ha.ne']
  have hG0 : G 0 = 0 := by simp [G]
  have hPpos : ∀ y, 0 < y → 0 < P y := fun y hy => by simp only [P]; positivity
  -- k = P - aG
  have hk : ∀ y, 0 < y → 0 < P y - a*G y := by
    intro y hy
    refine IncompleteGammaBounds.pos_of_hasDerivAt (f := fun y => P y - a*G y) (f' := P)
      (hPc.sub (continuous_const.mul hGc)).continuousOn (fun z hz => ?_) hPpos
      (by simp [hP0, hG0]) hy
    convert (hP z hz).sub ((hG z hz).const_mul a) using 1
    rw [hGd z hz]; field_simp; ring
  -- m1 = xP - (a+1)k
  have hm1 : ∀ y, 0 < y → 0 < y*P y - (a+1)*(P y - a*G y) := by
    intro y hy
    refine IncompleteGammaBounds.pos_of_hasDerivAt (f := fun y => y*P y - (a+1)*(P y - a*G y))
      (f' := fun y => y * P y)
      ((continuous_id.mul hPc).sub (continuous_const.mul
        (hPc.sub (continuous_const.mul hGc)))).continuousOn (fun z hz => ?_)
      (fun z hz => mul_pos hz (hPpos z hz)) (by simp [hP0, hG0]) hy
    convert ((hasDerivAt_id z).mul (hP z hz)).sub
      (((hP z hz).sub ((hG z hz).const_mul a)).const_mul (a+1)) using 1
    · funext y; simp only [Pi.sub_apply, Pi.mul_apply, id, P, G]
    · rw [hGd z hz]; simp only [id]; field_simp; ring
  -- m = a(a+1)(a+2+x)G - ((a+1)(a+2)-x)P
  have hm : 0 < a*(a+1)*(a+2+x)*G x - ((a+1)*(a+2)-x)*P x := by
    refine IncompleteGammaBounds.pos_of_hasDerivAt
        (f := fun y => a*(a+1)*(a+2+y)*G y - ((a+1)*(a+2)-y)*P y)
      (f' := fun y => y*P y - (a+1)*(P y - a*G y))
      (((continuous_const.mul (continuous_const.add continuous_id)).mul hGc).sub
        ((continuous_const.sub continuous_id).mul hPc)).continuousOn (fun z hz => ?_)
      hm1 (by simp [hP0, hG0]) hx
    convert ((((hasDerivAt_id z).const_add (a+2)).const_mul (a*(a+1))).mul (hG z hz)).sub
      (((hasDerivAt_id z).const_sub ((a+1)*(a+2))).mul (hP z hz)) using 1
    · funext y; simp only [Pi.sub_apply, Pi.mul_apply, id, P, G]
    · rw [hGd z hz]; simp only [id]; field_simp; ring
  -- h = (a+1)P - a(a+1+x)G
  have hh : 0 < (a+1)*P x - a*(a+1+x)*G x := by
    refine IncompleteGammaBounds.pos_of_hasDerivAt (f := fun y => (a+1)*P y - a*(a+1+y)*G y)
      (f' := fun y => P y - a*G y)
      ((continuous_const.mul hPc).sub ((continuous_const.mul
        (continuous_const.add continuous_id)).mul hGc)).continuousOn (fun z hz => ?_)
      hk (by simp [hP0, hG0]) hx
    convert ((hP z hz).const_mul (a+1)).sub
      ((((hasDerivAt_id z).const_add (a+1)).const_mul a).mul (hG z hz)) using 1
    · funext y; simp only [Pi.sub_apply, Pi.mul_apply, id, P, G]
    · rw [hGd z hz]; simp only [id]; field_simp; ring
  have hF : a*x^(-a)*Real.exp (-x)*(∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp t) = a*G x/P x := by
    simp only [P, G]; rw [Real.rpow_neg hx.le, Real.exp_neg]; field_simp
  rw [hF]
  have hPx := hPpos x hx
  constructor
  · rw [← mul_div_assoc, lt_div_iff₀ hPx]; nlinarith
  · rw [div_lt_div_iff₀ hPx (by linarith)]; nlinarith

/-- The integral needs a>0; the a=0 boundary is acquired separately as a limit. -/
@[dlmf 8.10.E8]
theorem incompleteGamma_positive_exponential_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (a+1)*(a+2)-x < ((a+1)*(a+2+x))*(a*x^(-a)*Real.exp (-x)*(∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp t))
        ∧ a*x^(-a)*Real.exp (-x)*(∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp t) < (a+1)/(a+1+x) :=
  IncompleteGammaBounds.positive_exponential_bounds ha hx

/-- The map `(fun a : ℝ => (exp (-x : ℂ)*Gamma (a+1)*tricomiIncompleteGamma a (-x)).re)` tends to
`(𝓝 (Real.exp (-x)))` along `(𝓝[>] 0)`. -/
@[dlmf 8.10.E8]
theorem incompleteGamma_positive_exponential_limit {x : ℝ} :
    Tendsto (fun a : ℝ => (exp (-x : ℂ)*Gamma (a+1)*tricomiIncompleteGamma a (-x)).re) (𝓝[>] 0)
        (𝓝 (Real.exp (-x))) := by
  have h0 : tricomiIncompleteGamma 0 (-x) = 1 := by
    have := tricomiIncompleteGamma_neg_nat 0 (-(x:ℂ)); simpa using this
  have hG : ContinuousAt (fun a : ℝ => Gamma (a+1)) 0 := by
    have hd : DifferentiableAt ℂ Gamma ((0:ℝ)+1) := by
      refine Complex.differentiableAt_Gamma _ fun m => ?_
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact hd.continuousAt.comp (f := fun a : ℝ => (a:ℂ)+1) (by fun_prop)
  have hc : ContinuousAt
      (fun a : ℝ => (exp (-x : ℂ)*Gamma (a+1)*tricomiIncompleteGamma a (-x)).re) 0 := by
    refine Complex.continuous_re.continuousAt.comp ?_
    exact (continuousAt_const.mul hG).mul
      ((continuous_tricomiIncompleteGamma_param _).comp continuous_ofReal).continuousAt
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  convert this using 2
  simp only [ofReal_zero, zero_add, Complex.Gamma_one, h0, mul_one]
  rw [← ofReal_neg, ← ofReal_exp, ofReal_re]

/-- Constant c_a. -/
@[expose,
  dlmf 8.10.E9]
def Real.upperGammaCa (a : ℝ) : ℝ :=
  Real.Gamma (1+a)^(1/(a-1))

/-- Constant d_a. -/
@[expose,
  dlmf 8.10.E9]
def Real.upperGammaDa (a : ℝ) : ℝ :=
  Real.Gamma (1+a)^(-1/a)

/-- At x=0 the displayed scaled formula uses its zero limit. -/
@[dlmf 8.10.E10]
theorem upperIncompleteGamma_power_bounds {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) :
    x/(2*a)*((1+2/x)^a-1) < x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re ∧
        x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re ≤
        x/(a*Real.upperGammaCa a)*((1+Real.upperGammaCa a/x)^a-1) := by
  have hnp : ∀ k : ℕ, (a:ℂ) ≠ -k := by
    intro k h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have h := lowerIncompleteGamma_add_upperIncompleteGamma hnp hx'
  rw [lowerIncompleteGamma_ofReal ha hx] at h
  have hu : (upperIncompleteGamma a x).re = Real.Gamma a - TauCeti.lowerIncompleteGamma a x := by
    have : upperIncompleteGamma a x =
        ((Real.Gamma a - TauCeti.lowerIncompleteGamma a x : ℝ) : ℂ) := by
      rw [ofReal_sub, ← Complex.Gamma_ofReal]; linear_combination h
    rw [this, ofReal_re]
  have key : ∀ l : ℝ, 0 < l → x/(a*l)*((1+l/x)^a-1) =
      x^(1-a)*Real.exp x*(Real.exp (-x)*(((x+l)^a - x^a)/(a*l))) := by
    intro l hl
    have hxl : 0 < x + l := by linarith
    have h1 : 1 + l/x = (x+l)/x := by field_simp
    have h2 : x^(1-a) = x / x^a := by rw [Real.rpow_sub hx, Real.rpow_one]
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have : 0 < x^a := Real.rpow_pos_of_pos hx _
    rw [h1, Real.div_rpow hxl.le hx.le, h2, mul_assoc (x / x^a), ← mul_assoc (Real.exp x), h3,
      one_mul]
    field_simp
  have hP : 0 < x^(1-a)*Real.exp x := by positivity
  rw [hu]
  constructor
  · rw [mul_comm 2 a, key 2 two_pos]
    exact mul_lt_mul_of_pos_left (IncompleteGammaBounds.upper_gt ha ha1 hx) hP
  · rw [Real.upperGammaCa]
    have hc : 0 < Real.Gamma (1+a)^(1/(a-1)) :=
      Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _
    rw [key _ hc]
    exact (mul_lt_mul_of_pos_left (IncompleteGammaBounds.upper_lt ha ha1 hx) hP).le

/-- The map `(fun x : ℝ => x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re)` tends to `(𝓝 0)` along
`(𝓝[>] 0)`. -/
@[dlmf 8.10.E10]
theorem upperIncompleteGamma_power_bounds_zero_limit {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun x : ℝ => x^(1-a)*Real.exp x*(upperIncompleteGamma a x).re) (𝓝[>] 0) (𝓝 0) := by
  have hnp : ∀ k : ℕ, (a:ℂ) ≠ -k := by
    intro k h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hc : ContinuousAt
      (fun x : ℝ => x^(1-a)*Real.exp x*(Real.Gamma a - TauCeti.lowerIncompleteGamma a x)) 0 := by
    have h1 : ContinuousAt (fun x : ℝ => x^(1-a)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    exact (h1.mul Real.continuous_exp.continuousAt).mul
      (continuousAt_const.sub (TauCeti.continuous_lowerIncompleteGamma a).continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.zero_rpow (by linarith), zero_mul, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have h := lowerIncompleteGamma_add_upperIncompleteGamma hnp hx'
  rw [lowerIncompleteGamma_ofReal ha hx] at h
  have hu : upperIncompleteGamma a x =
      ((Real.Gamma a - TauCeti.lowerIncompleteGamma a x : ℝ) : ℂ) := by
    rw [ofReal_sub, ← Complex.Gamma_ofReal]; linear_combination h
  rw [hu, ofReal_re]

/-- Lower bounding constant α_a, with its continuous value at a=1. -/
@[expose,
  dlmf 8.10.E12]
def Real.gammaPAlpha (a : ℝ) : ℝ :=
  if a < 1 then 1 else Real.upperGammaDa a

/-- Upper bounding constant β_a. -/
@[expose,
  dlmf 8.10.E12]
def Real.gammaPBeta (a : ℝ) : ℝ :=
  if a < 1 then Real.upperGammaDa a else 1

/-- Alzer's strict bounds behind DLMF 8.10.11 (helper for the two tagged statements). -/
theorem IncompleteGammaBounds.exponential_bounds_strict {a x : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) (hx : 0 < x) :
    (1-Real.exp (-Real.gammaPAlpha a*x))^a < (regularizedGamma a x).re ∧
        (regularizedGamma a x).re < (1-Real.exp (-Real.gammaPBeta a*x))^a := by
  rw [IncompleteGammaBounds.re_regularizedGamma_ofReal ha hx.le]
  have hγ : 0 < Real.Gamma (1+a)^(-1/a) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _
  rcases lt_or_gt_of_ne ha1 with h | h
  · simp only [Real.gammaPAlpha, Real.gammaPBeta, h, ↓reduceIte, Real.upperGammaDa, neg_mul]
    refine ⟨?_, IncompleteGammaBounds.regGamma_lt_pow ha hγ
        (IncompleteGammaBounds.leftPropagation_alzerConst_lt_one ha h) hx⟩
    simpa using IncompleteGammaBounds.pow_lt_regGamma ha one_pos
        (IncompleteGammaBounds.leftPropagation_one_lt_one h) hx
  · simp only [Real.gammaPAlpha, Real.gammaPBeta, not_lt.mpr h.le, ↓reduceIte, Real.upperGammaDa,
      neg_mul]
    refine ⟨IncompleteGammaBounds.pow_lt_regGamma ha hγ
        (IncompleteGammaBounds.leftPropagation_alzerConst_gt_one h) hx, ?_⟩
    simpa using IncompleteGammaBounds.regGamma_lt_pow ha one_pos
        (IncompleteGammaBounds.leftPropagation_one_gt_one h) hx

/-- DLMF 8.10.11: for `a > 0` and `x ≥ 0`, `(1 - e^{-α x})^a ≤ P(a, x) ≤ (1 - e^{-β x})^a`, with
`α = Real.gammaPAlpha a` and `β = Real.gammaPBeta a`. -/
@[dlmf 8.10.E11]
theorem regularizedGamma_exponential_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1-Real.exp (-Real.gammaPAlpha a*x))^a ≤ (regularizedGamma a x).re ∧
        (regularizedGamma a x).re ≤ (1-Real.exp (-Real.gammaPBeta a*x))^a := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    rw [IncompleteGammaBounds.re_regularizedGamma_ofReal ha le_rfl]
    simp [Real.zero_rpow ha.ne']
  by_cases ha1 : a = 1
  · subst ha1
    rw [IncompleteGammaBounds.re_regularizedGamma_ofReal ha hx,
        TauCeti.regularizedGamma_one hx]
    simp [Real.gammaPAlpha, Real.gammaPBeta, Real.upperGammaDa, one_add_one_eq_two]
  · have := IncompleteGammaBounds.exponential_bounds_strict ha ha1 h0
    exact ⟨this.1.le, this.2.le⟩

/-- The source equality condition excludes the automatic equality at x=0. -/
@[dlmf 8.10.E11]
theorem regularizedGamma_exponential_bounds_strict {a x : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) (hx : 0 < x) :
    (1-Real.exp (-Real.gammaPAlpha a*x))^a < (regularizedGamma a x).re ∧
        (regularizedGamma a x).re < (1-Real.exp (-Real.gammaPBeta a*x))^a :=
  IncompleteGammaBounds.exponential_bounds_strict ha ha1 hx

/-- DLMF 8.10.13: for `n ≥ 1`, `Q(n, n) < 1/2 < Q(n, n - 1)`. -/
@[dlmf 8.10.E13]
theorem regularizedIncompleteGammaQ_diagonal_bounds {n : ℕ} (hn : 1 ≤ n) :
    (regularizedIncompleteGammaQ n n).re < 1/2 ∧ 1/2 <
        (regularizedIncompleteGammaQ n (n-1 : ℕ)).re := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hG := Real.Gamma_pos_of_pos hn0
  have e1 : (n:ℂ) = ((n:ℝ):ℂ) := (ofReal_natCast n).symm
  have e2 : ((n-1:ℕ):ℂ) = (((n-1:ℕ):ℝ):ℂ) := (ofReal_natCast _).symm
  rw [e1, e2, IncompleteGammaBounds.re_regularizedIncompleteGammaQ_ofReal hn0 hn0.le,
      IncompleteGammaBounds.re_regularizedIncompleteGammaQ_ofReal hn0 (Nat.cast_nonneg _)]
  constructor
  · have := IncompleteGammaBounds.Gamma_lt_two_lower_self hn0
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hG]; linarith
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hG]
    rcases Nat.lt_or_ge 1 n with h | h
    · have h1 : (1:ℝ) < n := by exact_mod_cast h
      have := IncompleteGammaBounds.two_lower_mode_lt_Gamma h1
      rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    · have : n = 1 := le_antisymm h hn
      subst this
      simp only [Nat.sub_self, Nat.cast_zero,
          TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl]
      norm_num [Real.Gamma_one]

end DLMF.Confluent
