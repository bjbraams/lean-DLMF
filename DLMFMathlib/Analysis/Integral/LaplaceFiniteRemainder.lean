/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.Integral.RepeatedIntegrationByParts

/-!
# Exact Laplace integration-by-parts remainders

Olver, *Asymptotics and Special Functions*, Chapter 3, §§1–2, pp. 66–70. Repeated
integration by parts against `exp (-x t)` on `[0, b]` gives an exact boundary sum and
remainder, with the upper-endpoint terms retained; letting `b → ∞` gives the half-line
expansion as an ordinary improper limit. Both are derived from
`intervalIntegral.integral_cexp_mul_eq_sum_add`.

## Main results

* `intervalIntegral.integral_exp_neg_mul_eq_sum_add`: the finite-interval formula.
* `intervalIntegral.tendsto_integral_exp_neg_mul_of_derivatives`: the half-line limit.
-/

public noncomputable section

open MeasureTheory Set Complex Filter Finset
open scoped Topology

namespace intervalIntegral

/-- For successive derivatives `D 0, …, D N` on `[0, b]` and `x > 0`,
`∫₀ᵇ e^{-xt} D₀ = ∑_{k<N} (D_k(0) - e^{-xb} D_k(b)) / x^{k+1} + x^{-N} ∫₀ᵇ e^{-xt} D_N`.
Olver, Chapter 3, §§1–2, pp. 66–70. -/
theorem integral_exp_neg_mul_eq_sum_add {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (D : ℕ → ℝ → ℂ) (N : ℕ)
    (hD : ∀ k ≤ N, ContinuousOn (D k) (Icc 0 b))
    (hd : ∀ k < N, ∀ t ∈ Icc 0 b,
      HasDerivWithinAt (D k) (D (k + 1) t) (Icc 0 b) t) :
    (∫ t in (0 : ℝ)..b, exp (-x * t) * D 0 t) =
      ∑ k ∈ range N, (D k 0 - exp (-x * b) * D k b) / (x : ℂ) ^ (k + 1) +
        (x : ℂ)⁻¹ ^ N * ∫ t in (0 : ℝ)..b, exp (-x * t) * D N t := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [integral_cexp_mul_eq_sum_add hb (neg_ne_zero.mpr hx0) D N hD hd, neg_inv, neg_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, inv_pow]
  field_simp
  ring

/-- If `e^{-xb} D_k(b) → 0` for `k < N` and the remainder integrals converge to `L`, then
`∫₀ᵇ e^{-xt} D₀ → ∑_{k<N} D_k(0) / x^{k+1} + x^{-N} L` as `b → ∞`; the final remainder may
converge conditionally. Olver, Chapter 3, §§1–2, pp. 66–70. -/
theorem tendsto_integral_exp_neg_mul_of_derivatives {x : ℝ} (hx : 0 < x)
    (D : ℕ → ℝ → ℂ) (N : ℕ)
    (hD : ∀ k ≤ N, ContinuousOn (D k) (Set.Ici 0))
    (hd : ∀ k < N, ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (D k) (D (k + 1) t) (Set.Ici 0) t)
    (hend : ∀ k < N, Tendsto (fun b : ℝ => exp (-x * b) * D k b) atTop (𝓝 0))
    {L : ℂ} (hrem : Tendsto (fun b : ℝ =>
      ∫ t in (0 : ℝ)..b, exp (-x * t) * D N t) atTop (𝓝 L)) :
    Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, exp (-x * t) * D 0 t) atTop
      (𝓝 (∑ k ∈ range N, D k 0 / (x : ℂ) ^ (k + 1) + (x : ℂ)⁻¹ ^ N * L)) := by
  have hlim : Tendsto (fun b : ℝ => ∑ k ∈ range N,
      (D k 0 - exp (-x * b) * D k b) / (x : ℂ) ^ (k + 1) +
        (x : ℂ)⁻¹ ^ N * ∫ t in (0 : ℝ)..b, exp (-x * t) * D N t) atTop
      (𝓝 (∑ k ∈ range N, D k 0 / (x : ℂ) ^ (k + 1) + (x : ℂ)⁻¹ ^ N * L)) := by
    refine (tendsto_finsetSum _ fun k hk => ?_).add (hrem.const_mul _)
    simpa using ((hend k (Finset.mem_range.mp hk)).const_sub (D k 0)).div_const
      ((x : ℂ) ^ (k + 1))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  exact (integral_exp_neg_mul_eq_sum_add hb hx D N
    (fun k hk => (hD k hk).mono Icc_subset_Ici_self)
    (fun k hk t ht => (hd k hk t (Icc_subset_Ici_self ht)).mono Icc_subset_Ici_self)).symm

end intervalIntegral
