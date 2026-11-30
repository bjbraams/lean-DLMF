/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.LogarithmicEndpoint
import DLMFMathlib.Analysis.Complex.LogLimits
import DLMF.Hypergeometric.Basic.CutPlane

/-!
# The zero-excess logarithmic limit at one

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 4, Theorem 4.11,
equation (4.61). Reciprocal gamma factors retain the limit also at exceptional upper
parameters; the source's ordinary statement follows by multiplication by `Γ(a+b)`.

The full complex logarithmic connection supplies the nonexceptional case. At an exceptional
upper parameter, Mathlib gives infinite convergence radius for the terminating regularized
series. The analytic identity theorem identifies that entire series with the continuation,
and its continuity makes the logarithmic coefficient zero.

## Main results

* `tendsto_regularizedGaussHypergeometric_div_log_left_one`: The zero-excess regularized Gauss
  function has logarithmic coefficient `-1/(Γ(a)Γ(b))` at one
-/

public noncomputable section

open Complex Filter
open scoped Topology

namespace DLMF.Hypergeometric

/-- The zero-excess regularized Gauss function has logarithmic coefficient
`-1/(Γ(a)Γ(b))` at one. Duverney Theorem 4.11, (4.61).
The reciprocal-gamma formulation includes exceptional upper parameters. -/
theorem tendsto_regularizedGaussHypergeometric_div_log_left_one (a b : ℂ) :
    Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b (a + b) x /
      (Real.log (1 - x) : ℂ)) (𝓝[<] 1) (𝓝 (-(Gamma a * Gamma b)⁻¹)) := by
  have hm : Tendsto (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (𝓝[<] 1) (𝓝[slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) 1 := by fun_prop
      convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)) using 1
      norm_num
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx)
  have hfinite (hr : (regularizedGaussHGFunSeries a b (a + b)).radius = ⊤)
      (hprod : Gamma a * Gamma b = 0) :
      Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b (a + b) x /
        (Real.log (1 - x) : ℂ)) (𝓝[<] 1) (𝓝 (-(Gamma a * Gamma b)⁻¹)) := by
    have hp := (regularizedGaussHGFunSeries a b (a + b)).hasFPowerSeriesOnBall
      (by rw [hr]; exact ENNReal.zero_lt_top)
    have hEntire (z : ℂ) : AnalyticAt ℂ (regularizedGaussHGFun a b (a + b)) z :=
      hp.analyticAt_of_mem (by rw [hr]; simp)
    have heq := regularizedGaussHypergeometric_unique
      (f := regularizedGaussHGFun a b (a + b)) (fun z _ => hEntire z) (fun _ _ => rfl)
    have hfun : Tendsto (fun x : ℝ => regularizedGaussHGFun a b (a + b) x)
        (𝓝[<] 1) (𝓝 (regularizedGaussHGFun a b (a + b) 1)) :=
      (((hEntire 1).continuousAt.tendsto.comp (continuous_ofReal.tendsto 1)).mono_left
        nhdsWithin_le_nhds)
    have hinv := Complex.continuousAt_inv_log_zero.tendsto.comp
      (hm.mono_right nhdsWithin_le_nhds)
    have ht := hfun.mul hinv
    simp only [log_zero, inv_zero, mul_zero] at ht
    rw [hprod, inv_zero, neg_zero]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hcut : (x : ℂ) ∈ cutPlane := by
      rw [mem_cutPlane, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx)
    dsimp only [Function.comp_apply]
    rw [heq hcut, ← Complex.ofReal_log (sub_pos.mpr hx).le, div_eq_mul_inv]
  by_cases hreg : (∀ n : ℕ, a ≠ -(n : ℂ)) ∧ (∀ n : ℕ, b ≠ -(n : ℂ))
  · have hh := (tendsto_regularizedGaussHypergeometric_div_log_one_sub hreg.1 hreg.2).comp hm
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    dsimp only [Function.comp_apply]
    have hlog : log (1 - (x : ℂ)) = (Real.log (1 - x) : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
        (Complex.ofReal_log (sub_pos.mpr hx).le).symm
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel, hlog]
  · have hup : ∃ j ∈ ({a, b} : Multiset ℂ), ∃ n : ℕ, j = -(n : ℂ) := by
      rcases not_and_or.mp hreg with ha | hb
      · push Not at ha
        obtain ⟨n, hn⟩ := ha
        exact ⟨a, by simp, n, hn⟩
      · push Not at hb
        obtain ⟨n, hn⟩ := hb
        exact ⟨b, by simp, n, hn⟩
    obtain ⟨j, hj, n, hn⟩ := hup
    apply hfinite
    · exact radius_regularizedHGFunSeries_eq_top_of_finite
        (a := {a, b}) (b := {a + b}) hj hn
    · have hmem : j = a ∨ j = b := by simpa using hj
      rcases hmem with ha | hb
      · rw [← ha, hn, Complex.Gamma_neg_nat_eq_zero, zero_mul]
      · rw [← hb, hn, Complex.Gamma_neg_nat_eq_zero, mul_zero]

end DLMF.Hypergeometric
