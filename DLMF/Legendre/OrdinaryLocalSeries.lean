/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Functions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.Legendre.Associated.QuadraticFerrers
import DLMF.Hypergeometric.LogarithmicEndpoint
import DLMF.Hypergeometric.QuadraticConnections
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Ordinary Legendre series at zero and at the logarithmic endpoint

Temme, *Special Functions* (1996), Chapter 8, equations (8.15)–(8.23),
pages 198–200. The degree is genuinely complex. The endpoint series covers its
entire slit disk, including points outside the lens where both original Gauss
power series converge. The zero-centered identity specializes the proved half-sum quadratic
connection formula of DLMF 15.8.25; differentiating its even and odd factors gives the
derivative at zero without excluding zeros of reciprocal Gamma factors.
-/

public noncomputable section

open Complex Filter DLMF.Hypergeometric
open scoped Topology
open scoped Real

namespace DLMF.Legendre

/-- The even/odd zero-centered expansion of the Legendre function for every complex degree.
Gamma quotients are interpreted as products of entire reciprocal Gamma values.
Temme (8.15)–(8.17). -/
theorem legendreP_eq_even_add_odd_hypergeometric (ν : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    legendreP ν z =
      (Real.sqrt π : ℂ) / (Gamma ((1 - ν) / 2) * Gamma (1 + ν / 2)) *
        ordinaryHypergeometric (-ν / 2) ((ν + 1) / 2) (1 / 2) (z ^ 2) -
      2 * (Real.sqrt π : ℂ) / (Gamma (-ν / 2) * Gamma ((ν + 1) / 2)) * z *
        ordinaryHypergeometric ((1 - ν) / 2) ((ν + 2) / 2) (3 / 2) (z ^ 2) := by
  have hc : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro he
    have := congrArg Complex.re he
    simp only [one_re, neg_re, natCast_re] at this
    linarith
  have ht : ‖(1 - z) / 2‖ < 1 := by
    rw [norm_div, norm_ofNat]
    have : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
    linarith
  have hw : 1 - 2 * ((1 - z) / 2) = z := by ring
  have hh := quadratic_connection_half_sum (a := -ν) (b := ν + 1)
    (by simpa only [show (-ν + (ν + 1) + 1) / 2 = 1 by ring] using hc) ht
    (by rw [hw, norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num))
  have hsqrt := Complex.Gamma_one_half_eq_sqrt
  have hhalf : Gamma (-1 / 2 : ℂ) = -2 * Real.sqrt π := by
    have hh := Complex.Gamma_add_one (-1 / 2) (by norm_num : (-1 / 2 : ℂ) ≠ 0)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hsqrt] at hh
    linear_combination 2 * hh
  rw [show (-ν + (ν + 1) + 1) / 2 = 1 by ring, hw, Gamma_one,
    hsqrt, hhalf] at hh
  rw [legendreP, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ ht,
    regularizedGaussHypergeometricFun_eq_div_Gamma hc, Gamma_one, div_one, hh]
  rw [show (-ν + 1) / 2 = (1 - ν) / 2 by ring,
    show -ν / 2 = -(ν / 2) by ring,
    show (ν + 1 + 1) / 2 = (ν + 2) / 2 by ring]
  have harg : (ν + 2) / 2 = 1 + ν / 2 := by ring
  rw [harg]
  ring

/-- The ordinary complex derivative at zero, including all exceptional Gamma parameters.
Temme (8.17). -/
theorem deriv_legendreP_zero (ν : ℂ) :
    deriv (legendreP ν) 0 =
      -2 * (Real.sqrt π : ℂ) / (Gamma (-ν / 2) * Gamma ((ν + 1) / 2)) := by
  have hcomp (a b c : ℂ) :
      HasDerivAt (fun w : ℂ => ordinaryHypergeometric a b c (w ^ 2)) 0 0 := by
    have hf := (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := c)
      (z := 0) (by simp)).differentiableAt.hasDerivAt
    convert hf.comp_of_eq 0 (hasDerivAt_pow 2 (0 : ℂ)) (by simp) using 1 <;>
      norm_num [Function.comp_def]
  have hE : legendreP ν =ᶠ[𝓝 0] fun z : ℂ =>
      (Real.sqrt π : ℂ) / (Gamma ((1 - ν) / 2) * Gamma (1 + ν / 2)) *
        ordinaryHypergeometric (-ν / 2) ((ν + 1) / 2) (1 / 2) (z ^ 2) -
      2 * (Real.sqrt π : ℂ) / (Gamma (-ν / 2) * Gamma ((ν + 1) / 2)) * z *
        ordinaryHypergeometric ((1 - ν) / 2) ((ν + 2) / 2) (3 / 2) (z ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    exact legendreP_eq_even_add_odd_hypergeometric ν (by simpa using hz)
  rw [hE.deriv_eq]
  have hd := ((hcomp (-ν / 2) ((ν + 1) / 2) (1 / 2)).const_mul
      ((Real.sqrt π : ℂ) / (Gamma ((1 - ν) / 2) * Gamma (1 + ν / 2)))).fun_sub
    (((hasDerivAt_id (0 : ℂ)).const_mul
      (2 * (Real.sqrt π : ℂ) / (Gamma (-ν / 2) * Gamma ((ν + 1) / 2)))).fun_mul
      (hcomp ((1 - ν) / 2) ((ν + 2) / 2) (3 / 2)))
  convert hd.deriv using 1 <;> simp [ordinaryHypergeometric_zero, neg_div]

/-- The full logarithmic endpoint expansion for every nonintegral complex degree.
The whole slit disk `|1+z|<2`, `1+z∈slitPlane` is included.
Temme (8.18)–(8.23). -/
theorem hasSum_legendreP_logarithmic_endpoint {ν z : ℂ}
    (hν : ∀ k : ℤ, ν ≠ k) (hz : ‖1 + z‖ < 2) (hcut : 1 + z ∈ slitPlane) :
    HasSum (fun n : ℕ =>
      (Gamma (-ν) * Gamma (ν + 1))⁻¹ * pochhammer (-ν) n * pochhammer (ν + 1) n /
        (n.factorial : ℂ) ^ 2 *
          (2 * digamma (n + 1) - digamma ((n : ℂ) - ν) - digamma (n + ν + 1) -
            log ((1 + z) / 2)) * ((1 + z) / 2) ^ n) (legendreP ν z) := by
  have ha : ∀ k : ℕ, -ν ≠ -(k : ℂ) := fun k hk =>
    hν k (by exact_mod_cast neg_injective hk)
  have hb : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ) := fun k hk =>
    hν (-((k : ℤ) + 1)) (by push_cast; linear_combination hk)
  have hw : ‖(1 + z) / 2‖ < 1 := by rw [norm_div, norm_ofNat]; linarith
  have hs : (1 + z) / 2 ∈ slitPlane := by
    exact TauCeti.div_ofReal_mem_slitPlane hcut (by norm_num : (0 : ℝ) < 2)
  have hh := hasSum_regularizedGaussHypergeometric_zero_balanced_one_sub ha hb hw hs
  rw [show -ν + (ν + 1) = 1 by ring,
    show 1 - (1 + z) / 2 = (1 - z) / 2 by ring] at hh
  convert hh using 1
  · funext n
    rw [show (n : ℂ) - ν = -ν + n by ring, show (n : ℂ) + ν + 1 = ν + 1 + n by ring]
  · rfl

end DLMF.Legendre
