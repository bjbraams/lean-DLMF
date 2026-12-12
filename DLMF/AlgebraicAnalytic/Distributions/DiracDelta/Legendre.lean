/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.FourierSeries
import DLMF.OrthogonalPolynomials.LegendreSeries
import Mathlib.Analysis.PSeries
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
public import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds

/-!
# Legendre series for the Dirac delta

Decay of the Legendre coefficients yields `tendsto_legendre_kernel` at interior points
of the interval in DLMF §1.17(iii).
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions

namespace DLMF.AlgebraicAnalytic

/-! ### Legendre series of test functions

Helpers for DLMF 1.17.22: Legendre coefficients of a smooth function decay like `k⁻²`
(integrate by parts against Legendre's equation), so its Legendre series converges uniformly. -/

namespace LegendreKernel

open DLMF.OrthogonalPolynomials

/-- Legendre's operator `(Lψ)(x) = (1 - x²) ψ''(x) - 2x ψ'(x) = ((1 - x²) ψ')'(x)`. -/
def legendreOperator (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 - (x : ℂ) ^ 2) * deriv (deriv ψ) x - 2 * x * deriv ψ x

/-- Legendre's operator maps smooth functions to smooth functions. -/
theorem contDiff_legendreOperator {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (legendreOperator ψ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv ψ)) := by
    simpa [Function.iterate_succ_apply'] using hψ.iterate_deriv 2
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  unfold legendreOperator
  exact ((contDiff_const.sub (hc.pow 2)).mul h2).sub ((contDiff_const.mul hc).mul h1)

/-- `P_k` is entire. -/
theorem analyticOnNhd_legendrePolynomialP (k : ℕ) :
    AnalyticOnNhd ℂ (legendrePolynomialP k) univ :=
  analyticOnNhd_jacobiPolynomialP 0 0 k

/-- The real derivative of `x ↦ P_k(x)`. -/
theorem hasDerivAt_legendrePolynomialP (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => legendrePolynomialP k y) (deriv (legendrePolynomialP k) x) x :=
  ((analyticOnNhd_legendrePolynomialP k) x (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal

/-- `x ↦ P_k'(x)` is continuous on `ℝ`. -/
theorem continuous_deriv_legendrePolynomialP (k : ℕ) :
    Continuous fun x : ℝ => deriv (legendrePolynomialP k) x :=
  (differentiableOn_univ.mp
    (analyticOnNhd_legendrePolynomialP k).deriv.differentiableOn).continuous.comp
      continuous_ofReal

/-- The derivative of `(1 - x²) P_k'(x)` (Legendre's equation in self-adjoint form). -/
theorem hasDerivAt_legendreFlux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * deriv (legendrePolynomialP k) y)
      (-((k : ℂ) * (k + 1)) * legendrePolynomialP k x) x := by
  have hd := ((analyticOnNhd_legendrePolynomialP k).deriv x
    (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal
  have hw : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (((hasDerivAt_id (x : ℂ)).pow 2).const_sub 1).comp_ofReal
    simpa using this
  convert hw.mul hd using 1
  linear_combination (-1 : ℂ) * legendre_differential_equation k x

/-- The derivative of `(1 - x²) ψ'(x)` is `Lψ`. -/
theorem hasDerivAt_flux {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * deriv ψ y) (legendreOperator ψ x) x := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := by simpa using hψ.iterate_deriv 1
  have hd := (h1.differentiable (by simp) x).hasDerivAt
  have hw : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) ^ 2) (-(2 * (x : ℂ))) x := by
    have := (((hasDerivAt_id (x : ℂ)).pow 2).const_sub 1).comp_ofReal
    simpa using this
  convert hw.mul hd using 1
  unfold legendreOperator
  ring

/-- Self-adjointness of Legendre's operator against `P_k`:
`k (k + 1) ∫₋₁¹ ψ P_k = -∫₋₁¹ (Lψ) P_k`. -/
theorem integral_legendreOperator_mul {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : ℕ) :
    ((k : ℂ) * (k + 1)) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x =
      -∫ x in (-1 : ℝ)..1, legendreOperator ψ x * legendrePolynomialP k x := by
  have h := integral_mul_deriv_flux_eq (a := -1) (b := 1)
    (fun x => (hψ.differentiable (by simp) x).hasDerivAt) (hasDerivAt_legendrePolynomialP k)
    (hasDerivAt_flux hψ) (hasDerivAt_legendreFlux k) (hψ.continuous_deriv (by simp))
    (continuous_deriv_legendrePolynomialP k) (contDiff_legendreOperator hψ).continuous
    (continuous_const.mul (continuous_legendrePolynomialP_ofReal k)) (fun x => by ring)
    (by simp)
  have e1 : ∫ x in (-1 : ℝ)..1, ψ x * (-((k : ℂ) * (k + 1)) * legendrePolynomialP k x) =
      -((k : ℂ) * (k + 1)) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have e2 : ∫ x in (-1 : ℝ)..1, legendrePolynomialP k x * legendreOperator ψ x =
      ∫ x in (-1 : ℝ)..1, legendreOperator ψ x * legendrePolynomialP k x := by
    congr 1; ext x; ring
  rw [e1, e2] at h
  linear_combination -h

/-- `|∫₋₁¹ g P_k| ≤ ∫₋₁¹ |g|`, from `|P_k| ≤ 1` on `[-1, 1]`. -/
theorem norm_integral_mul_legendrePolynomialP_le {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) :
    ‖∫ x in (-1 : ℝ)..1, g x * legendrePolynomialP k x‖ ≤ ∫ x in (-1 : ℝ)..1, ‖g x‖ := by
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
    (hg.norm.intervalIntegrable _ _)
  filter_upwards [] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_legendrePolynomialP_le_one k (abs_le.mpr ⟨hx.1.le, hx.2⟩))

/-- The Legendre coefficients of a smooth function decay like `k⁻²` and are absolutely
summable. -/
theorem summable_norm_legendreCoeff {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Summable fun k : ℕ =>
      ‖((k : ℂ) + 1 / 2) * ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x‖ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left
      (∫ x in (-1 : ℝ)..1, ‖legendreOperator (legendreOperator ψ) x‖)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [norm_norm]
  set A := ∫ x in (-1 : ℝ)..1, ‖legendreOperator (legendreOperator ψ) x‖
  set I := ∫ x in (-1 : ℝ)..1, ψ x * legendrePolynomialP k x
  have hL := contDiff_legendreOperator hψ
  have h2 : ((k : ℂ) * (k + 1)) ^ 2 * I =
      ∫ x in (-1 : ℝ)..1, legendreOperator (legendreOperator ψ) x * legendrePolynomialP k x := by
    rw [sq, mul_assoc, integral_legendreOperator_mul hψ, mul_neg,
      integral_legendreOperator_mul hL, neg_neg]
  have hb := norm_integral_mul_legendrePolynomialP_le (contDiff_legendreOperator hL).continuous k
  rw [← h2, norm_mul, norm_pow, norm_mul] at hb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1 : ‖((k : ℂ) + 1)‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [Complex.norm_natCast, hn1] at hb
  have hc : ‖((k : ℂ) + 1 / 2) * I‖ = (k + 1 / 2) * ‖I‖ := by
    rw [norm_mul]
    congr 1
    have : ((k : ℂ) + 1 / 2) = ((k + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  have hpos : 0 < ((k : ℝ) * (k + 1)) ^ 2 := by positivity
  have hI : ‖I‖ ≤ A / ((k : ℝ) * (k + 1)) ^ 2 := by
    rw [le_div_iff₀ hpos]
    linarith
  calc (k + 1 / 2) * ‖I‖ ≤ (k + 1 / 2) * (A / ((k : ℝ) * (k + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ A * ((k : ℝ) ^ 2)⁻¹ := by
        rw [mul_div_assoc', div_le_iff₀ hpos]
        have hk2 : (k + 1 / 2 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (k + 1)) ^ 2 := by
          rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          nlinarith
        calc (k + 1 / 2) * A ≤ (((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) * (k + 1)) ^ 2) * A :=
              mul_le_mul_of_nonneg_right hk2 hA
          _ = _ := by ring

/-- The tested Legendre kernel is the partial sum of the Legendre series at `a`. -/
theorem integral_legendre_kernel_mul {φ : ℝ → ℂ} (hφ : Continuous φ) (a : ℝ) (N : ℕ) :
    ∫ x in Ioo (-1 : ℝ) 1, (∑ k ∈ Finset.range N,
      ((k : ℂ) + 1 / 2) * legendrePolynomialP k x * legendrePolynomialP k a) * φ x =
      ∑ k ∈ Finset.range N,
        ((k : ℂ) + 1 / 2) * (∫ x in (-1 : ℝ)..1, φ x * legendrePolynomialP k x) *
          legendrePolynomialP k a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    exact (((continuous_const.mul (continuous_legendrePolynomialP_ofReal k)).mul
      continuous_const).mul hφ).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_comm, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  congr 1; ext x; ring

end LegendreKernel

/-- DLMF 1.17.22: `δ(x - a) = Σ_k (k + ½) P_k(x) P_k(a)` on `(-1, 1)` (Legendre polynomials
`legendrePolynomialP`), as the limit of the partial sums tested against test functions. -/
@[dlmf 1.17.E22]
theorem tendsto_legendre_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioo (-1) 1) φ) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∫ x in Ioo (-1 : ℝ) 1, (∑ k ∈ Finset.range N,
      ((k : ℂ) + 1 / 2) * DLMF.OrthogonalPolynomials.legendrePolynomialP k x *
        DLMF.OrthogonalPolynomials.legendrePolynomialP k a) * φ x) atTop (𝓝 (φ a)) := by
  simp_rw [LegendreKernel.integral_legendre_kernel_mul hφ.1.continuous a]
  have hs := LegendreKernel.summable_norm_legendreCoeff hφ.1
  simp only [← DLMF.OrthogonalPolynomials.legendreCoeff_def] at hs ⊢
  exact (DLMF.OrthogonalPolynomials.tendstoUniformlyOn_sum_legendreCoeff_of_summable_norm
    hφ.1.continuous.continuousOn hs).tendsto_at (Ioo_subset_Icc_self ha)

end DLMF.AlgebraicAnalytic
