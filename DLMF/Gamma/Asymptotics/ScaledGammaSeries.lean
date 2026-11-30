/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Asymptotics.Stirling
public import DLMF.Gamma.Basic.ScaledGamma
import DLMF.Gamma.ComplexBinet

import DLMFMathlib.Analysis.Asymptotics.RamifiedPowerSeries
import DLMFMathlib.Analysis.Asymptotics.ExponentialPowerSeries

/-!
# The complete positive-axis series of the scaled Gamma function

On the positive real axis, the principal scaled Gamma function is the exponential of
Binet's integral. Its inverse-power asymptotic series has the canonical recursive Stirling
coefficients `stirlingG` (DLMF 5.11.3–5.11.4) at every order.

`hasAsymptoticPowerSeries_scaledGamma_ofReal` combines the proved Bernoulli expansion of
Binet's integral, its formal exponential identity, and the analytic-composition API in
`DLMFMathlib`. All principal-power normalizations are retained.
-/

public noncomputable section

open Complex Filter PowerSeries Asymptotics
open scoped Topology

namespace DLMF.Gamma

/-- The scaled Gamma function on the positive real axis has the complete inverse-power
series with canonical Stirling coefficients. -/
theorem hasAsymptoticPowerSeries_scaledGamma_ofReal :
    HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹)
      (mk stirlingG) (fun t : ℝ => scaledGamma t) := by
  have hw : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hmap :
    PowerSeries.map Complex.ofRealHom
      (X * mk (fun n : ℕ => (bernoulli (n + 2) : ℝ) / ((n + 1) * (n + 2)))) =
      mk (fun n : ℕ => if n = 0 then 0 else
        (bernoulli (n + 1) : ℂ) / ((n : ℂ) * (n + 1))) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [coeff_map, coeff_succ_X_mul, coeff_mk, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      simp only [map_div₀, map_mul, map_add, map_natCast, map_ofNat, map_ratCast, map_one]
      ring
  have h := hasAsymptoticPowerSeries_binetIntegral.ofReal
  have hzero : constantCoeff (PowerSeries.map Complex.ofRealHom
      (X * mk (fun n : ℕ => (bernoulli (n + 2) : ℝ) / ((n + 1) * (n + 2))))) = 0 := by simp
  have he := h.exp (by simpa only [ofReal_inv] using hw) hzero
  rw [hmap, ← stirlingG_series_eq_exp] at he
  have hf : HasAsymptoticPowerSeries atTop (fun t : ℝ => (t : ℂ)⁻¹)
      (mk stirlingG) (fun t : ℝ => Complex.exp (binetIntegral t)) := by
    simpa only [ofReal_inv, Complex.exp_eq_exp_ℂ] using he
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (scaledGamma_ofReal_eq_exp_binetIntegral ht).symm

end DLMF.Gamma
