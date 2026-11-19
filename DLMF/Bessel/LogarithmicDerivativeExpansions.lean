/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LogarithmicMonodromy
import DLMF.Core.SectorLimits
import DLMFMathlib.Analysis.Complex.StripDerivatives

/-!
# Differentiated lifted Hankel expansions

Olver, *Asymptotics and Special Functions*, Chapter 7, §5,
pp. 239–241, synopsis O-7.07. Partial sums include the exact exponential
prefactor. Differentiating in the logarithmic coordinate supplies one factor
`exp(w)` relative to differentiating in the original argument.
A fixed-radius Cauchy estimate controls the derivative of the normalized entire remainder
on a strictly narrower horizontal strip.
-/

public noncomputable section

open Complex Filter Asymptotics Set DLMF.Core
open scoped Real Topology

namespace DLMF.Bessel

/-- Termwise differentiated Hankel expansions on the full lifted sectors, to every finite
order. The `j=0` and `j=1` estimates give both the original and first derivative expansions.
Olver, Chapter 7, §5, pp. 239–241, synopsis O-7.07. -/
theorem isBigO_hankelOnLog_derivative_remainder (ν : ℂ) (first : Bool) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < 3 * π / 2) (N j : ℕ) (hj : j ≤ 1) :
    let sign : ℂ := if first then 1 else -1
    let H := if first then hankelH1OnLog ν else hankelH2OnLog ν
    IsBigO (comap (fun w : ℂ => w - sign * I * π / 2) (logSector (3 * π / 2 - δ)))
      (fun w => iteratedDeriv j (fun v => H v - hankelOnLogPartialSum ν first N v) w)
      (fun w : ℂ => exp (((j : ℂ) - N - 1 / 2) * w +
        sign * I * (exp w - ν * π / 2 - π / 4))) := by
  let sign : ℂ := if first then 1 else -1
  let H : ℂ → ℂ := if first then hankelH1OnLog ν else hankelH2OnLog ν
  let R : ℂ → ℂ := fun w => H w - hankelOnLogPartialSum ν first N w
  let χ : ℂ → ℂ := fun w => exp w - ν * π / 2 - π / 4
  let E : ℂ → ℂ := fun w => exp ((-(N : ℂ) - 1 / 2) * w + sign * I * χ w)
  let g : ℂ → ℂ := fun w => exp (((N : ℂ) + 1 / 2) * w - sign * I * χ w)
  let f : ℂ → ℂ := fun w => g w * R w
  let center := (sign * I * π / 2).im
  let l : ℝ → Filter ℂ := fun d =>
    comap (fun w : ℂ => w - sign * I * π / 2) (DLMF.Core.logSector (3 * π / 2 - d))
  have hs : sign = 1 ∨ sign = -1 := by cases first <;> simp [sign]
  have hre (w : ℂ) : (w - sign * I * π / 2).re = w.re := by
    rcases hs with hs | hs <;> rw [hs] <;> simp
  have hl (d : ℝ) : l d = comap (fun w : ℂ => w.re) atTop ⊓
      𝓟 {w : ℂ | |w.im - center| ≤ 3 * π / 2 - d} := by
    dsimp only [l, DLMF.Core.logSector]
    rw [comap_inf, comap_comap, comap_principal]
    simp only [Function.comp_def, hre]
    rw [show (fun w : ℂ => Real.exp w.re) = Real.exp ∘ re by rfl,
      ← comap_comap, Real.comap_exp_atTop]
    rfl
  have hR (d : ℝ) (hd : 0 < d) (hdπ : d < 3 * π / 2) : R =O[l d] E := by
    simpa only [R, H, E, χ, l, sign, ite_apply] using isBigO_hankelOnLog_remainder ν first hd hdπ N
  have hcancel (w : ℂ) : g w * E w = 1 := by
    dsimp only [g, E]
    rw [← exp_add, show (((N : ℂ) + 1 / 2) * w - sign * I * χ w) +
      ((-(N : ℂ) - 1 / 2) * w + sign * I * χ w) = 0 by ring, exp_zero]
  have hfO : f =O[l (δ / 2)] (fun _ : ℂ => (1 : ℝ)) := by
    have h := ((isBigO_refl g (l (δ / 2))).mul
      (hR (δ / 2) (by positivity) (by linarith)))
    have h' : f =O[l (δ / 2)] (fun _ : ℂ => (1 : ℂ)) := h.congr_right hcancel
    simpa using h'
  have hJ : Differentiable ℂ (besselJOnLog ν) := by
    intro w
    simpa only [Function.comp_def, id_eq] using
      ((analyticOnNhd_cylinderOnLog.1 (ν, w) (mem_univ _)).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hY : Differentiable ℂ (besselYOnLog ν) := by
    intro w
    simpa only [Function.comp_def, id_eq] using
      ((analyticOnNhd_cylinderOnLog.2.1 (ν, w) (mem_univ _)).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hH : Differentiable ℂ (fun w => H w) := by
    cases first <;> simp only [H, Bool.false_eq_true, ↓reduceIte,
      hankelH1OnLog, hankelH2OnLog] <;> fun_prop
  have hP : Differentiable ℂ (fun w => hankelOnLogPartialSum ν first N w) := by
    simp_rw [hankelOnLogPartialSum_def]
    fun_prop
  have hRdiff : Differentiable ℂ R := hH.sub hP
  have hfdiff : Differentiable ℂ f := by dsimp only [f, g, χ]; fun_prop
  have hdf : deriv f =O[l δ] (fun _ : ℂ => (1 : ℝ)) := by
    rw [hl] at hfO ⊢
    exact Complex.isBigO_deriv_one_halfStrip (R₀ := 0) (by linarith)
      hfdiff.differentiableOn hfO
  have hg (w : ℂ) : HasDerivAt g
      (((N : ℂ) + 1 / 2 - sign * I * exp w) * g w) w := by
    have hχ : HasDerivAt χ (exp w) w := by
      simpa only [χ] using ((hasDerivAt_exp w).sub_const (ν * π / 2)).sub_const ((π : ℂ) / 4)
    have harg := ((hasDerivAt_id w).const_mul ((N : ℂ) + 1 / 2)).sub
      (hχ.const_mul (sign * I))
    simpa only [g, Pi.sub_apply, id_eq, mul_one, one_mul, mul_comm] using harg.cexp
  have hD (w : ℂ) : deriv R w = E w * deriv f w - ((N : ℂ) + 1 / 2) * R w +
      sign * I * (exp w * R w) := by
    have hd : deriv f w = (((N : ℂ) + 1 / 2 - sign * I * exp w) * g w) * R w +
        g w * deriv R w := ((hg w).mul (hRdiff w).hasDerivAt).deriv
    rw [hd]
    linear_combination -(deriv R w + ((N : ℂ) + 1 / 2 - sign * I * exp w) * R w) *
      hcancel w
  have hnonneg : ∀ᶠ w : ℂ in l δ, 0 ≤ w.re := by
    rw [hl]
    exact (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop 0)
  have hEO : E =O[l δ] (fun w => exp w * E w) := by
    apply IsBigO.of_bound 1
    filter_upwards [hnonneg] with w hw
    rw [one_mul, norm_mul, norm_exp w]
    nlinarith [Real.one_le_exp_iff.mpr hw, norm_nonneg (E w)]
  have hsmall := (hR δ hδ hδπ).trans hEO
  have hmain : (fun w => E w * deriv f w) =O[l δ] (fun w => exp w * E w) := by
    have hdf' : deriv f =O[l δ] (fun _ : ℂ => (1 : ℂ)) := by simpa using hdf
    have h := (isBigO_refl E (l δ)).mul hdf'
    have h' : (fun w => E w * deriv f w) =O[l δ] E := by simpa using h
    exact h'.trans hEO
  have hlarge := (isBigO_refl (fun w : ℂ => exp w) (l δ)).mul (hR δ hδ hδπ)
  have hderiv : deriv R =O[l δ] (fun w => exp w * E w) :=
    ((hmain.sub (hsmall.const_mul_left ((N : ℂ) + 1 / 2))).add
      (hlarge.const_mul_left (sign * I))).congr_left fun w => (hD w).symm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_sub, R, H, E, χ, l, sign] using
      hR δ hδ hδπ
  · have hscale (w : ℂ) : exp w * E w =
        exp (((1 : ℂ) - N - 1 / 2) * w + sign * I * χ w) := by
      dsimp only [E]
      rw [← exp_add]
      congr 1
      ring
    simpa only [iteratedDeriv_one, Nat.cast_one, R, H, χ, l, sign] using
      hderiv.congr_right hscale


end DLMF.Bessel
