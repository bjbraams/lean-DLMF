/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Topology.JordanCurve.Interval

public import DLMF.AlgebraicAnalytic.Complex.JordanCauchy
public import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
import DLMFMathlib.Analysis.Calculus.Deriv.Polar
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Calculus.PiecewiseC1Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Curve.Integrability
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
public import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Complex numbers, differentiation, integration and conformal maps (DLMF §1.9(i)–(iv))

Arguments and phases, differentiation, contour integration and Möbius maps.

## Main results

* `arg_eq_arctan_of_re_pos_of_im_nonneg` and the three other quadrant formulas: DLMF 1.9.5–1.9.6.
* `isPhase_arg`, `isPhase_iff`: the phases of `z` (DLMF 1.9.7).
* `IsPhase.conj`, `IsPhase.mul`, `IsPhase.div`: DLMF 1.9.13, 1.9.18, 1.9.20 for general phases.
* `div_eq_mul_conj_div`, `pow_eq_sum_choose`: DLMF 1.9.16, 1.9.21.
* `cos_add_sin_mul_I_zpow`: De Moivre's theorem for `n ∈ ℤ` and complex `θ` (DLMF 1.9.22).
* `abs_norm_sub_norm_le_norm_add_le`: the triangle inequality (DLMF 1.9.23).
* `hasDerivAt_re_im_of_hasDerivAt`, `differentiableAt_of_cauchyRiemann`: the Cauchy–Riemann
  equations and their converse (DLMF 1.9.25, §1.9(ii)).
* `harmonic_polar`: Laplace's equation in polar coordinates (DLMF 1.9.27).
* `IsSimpleClosedContour.jordan`, `IsSimpleClosedContour.contourIntegral_eq_zero`,
  `IsSimpleClosedContour.cauchy_integral_formula`,
  `IsSimpleClosedContour.cauchyIntegralFormula_iteratedDeriv`: the Jordan curve theorem,
  Cauchy's theorem and Cauchy's integral formulas (§1.9(iii), 1.9.29–1.9.31).
* `windingNumber_eq_intCast`, `IsSimpleClosedContour.windingNumber_eq_one_or_neg_one`,
  `windingNumber_eq_zero_of_mem_contourExterior`: winding numbers (DLMF 1.9.32, §1.9(iii)).
* `hasBasis_nhds_infty`, `extAdd_infty`, `extMul_infty`, `extDiv_infty`, `extDiv_zero`: the
  point at infinity (DLMF 1.9.35–1.9.39).
* `mobiusExt_neg_div`, `hasDerivAt_mobiusMap`, `derivAtInfty_mobiusMap`, `mobiusMap_mobiusMap_inv`,
  `mobiusExt_bijective`, `crossRatio_mobiusMap`: bilinear transformations (DLMF 1.9.41–1.9.45).

-/

public noncomputable section

open Complex Filter Set Metric MeasureTheory
open scoped Topology OnePoint ComplexConjugate

namespace DLMF.AlgebraicAnalytic

/-! ## §1.9(i) Complex numbers -/

/-- In the right half-plane `ℜz > 0` the principal argument is `arctan(ℑz/ℜz)`. -/
private lemma arg_eq_arctan_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    arg z = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- DLMF 1.9.5–1.9.6, first quadrant: for `x > 0`, `y ≥ 0`, `ph z = ω = arctan |y/x|`. -/
@[dlmf 1.9.E5, dlmf 1.9.E6]
theorem arg_eq_arctan_of_re_pos_of_im_nonneg {z : ℂ} (hx : 0 < z.re) (hy : 0 ≤ z.im) :
    arg z = Real.arctan |z.im / z.re| := by
  rw [arg_eq_arctan_div_of_re_pos hx, abs_of_nonneg (div_nonneg hy hx.le)]

/-- DLMF 1.9.5–1.9.6, fourth quadrant: for `x > 0`, `y < 0`, `ph z = -ω`. -/
@[dlmf 1.9.E5, dlmf 1.9.E6]
theorem arg_eq_neg_arctan_of_re_pos_of_im_neg {z : ℂ} (hx : 0 < z.re) (hy : z.im < 0) :
    arg z = -Real.arctan |z.im / z.re| := by
  rw [arg_eq_arctan_div_of_re_pos hx, abs_of_neg (div_neg_of_neg_of_pos hy hx),
      Real.arctan_neg, neg_neg]

/-- DLMF 1.9.5–1.9.6, second quadrant: for `x < 0`, `y ≥ 0`, `ph z = π - ω` (on the negative
real axis this is Lean's single-valued choice `π`). -/
@[dlmf 1.9.E5, dlmf 1.9.E6]
theorem arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg {z : ℂ} (hx : z.re < 0) (hy : 0 ≤ z.im) :
    arg z = Real.pi - Real.arctan |z.im / z.re| := by
  have hn : 0 < (-z).re := by simpa using hx
  have h := arg_eq_arctan_div_of_re_pos hn
  simp only [neg_re, neg_im, neg_div_neg_eq] at h
  rcases hy.lt_or_eq with hy | hy
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos hy] at h
    rw [abs_of_neg (div_neg_of_pos_of_neg hy hx), Real.arctan_neg]
    linarith
  · rw [← hy, zero_div, abs_zero, Real.arctan_zero, sub_zero]
    exact arg_eq_pi_iff.mpr ⟨hx, hy.symm⟩

/-- DLMF 1.9.5–1.9.6, third quadrant: for `x < 0`, `y < 0`, `ph z = -π + ω`. -/
@[dlmf 1.9.E5, dlmf 1.9.E6]
theorem arg_eq_neg_pi_add_arctan_of_re_neg_of_im_neg {z : ℂ} (hx : z.re < 0) (hy : z.im < 0) :
    arg z = -Real.pi + Real.arctan |z.im / z.re| := by
  have hn : 0 < (-z).re := by simpa using hx
  have h := arg_eq_arctan_div_of_re_pos hn
  simp only [neg_re, neg_im, neg_div_neg_eq] at h
  rw [arg_neg_eq_arg_add_pi_of_im_neg hy] at h
  rw [abs_of_pos (div_pos_of_neg_of_neg hy hx)]
  linarith

/-- DLMF 1.9.7: the principal value `arg z` is a phase of `z` (`z = |z| e^{i arg z}`). -/
@[dlmf 1.9.E7]
theorem isPhase_arg (z : ℂ) : IsPhase z (arg z) := (norm_mul_exp_arg_mul_I z).symm

/-- DLMF 1.9.7: for `z ≠ 0` the phases of `z` are exactly `ph z = arg z + 2nπ`, `n ∈ ℤ`. -/
@[dlmf 1.9.E7]
theorem isPhase_iff {z : ℂ} (hz : z ≠ 0) {θ : ℝ} :
    IsPhase z θ ↔ ∃ n : ℤ, θ = arg z + 2 * n * Real.pi := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hz' := norm_mul_exp_arg_mul_I z
  constructor
  · intro h
    have he : exp (θ * I) = exp (arg z * I) := by
      apply mul_left_cancel₀ hn
      rw [hz', ← h]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · rintro ⟨n, rfl⟩
    unfold IsPhase
    conv_lhs => rw [← hz']
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩

/-- DLMF 1.9.13 (general phases): if `θ` is a phase of `z` then `-θ` is a phase of `z̄`. (For
principal values, `arg z̄ = -arg z` fails on the negative real axis; Mathlib's
`Complex.arg_conj`.) -/
@[dlmf 1.9.E13]
theorem IsPhase.conj {z : ℂ} {θ : ℝ} (h : IsPhase z θ) : IsPhase (conj z) (-θ) := by
  unfold IsPhase at h ⊢
  rw [norm_conj]
  conv_lhs => rw [h]
  rw [map_mul, Complex.conj_ofReal, ← exp_conj]
  congr 2
  simp [map_mul]

/-- DLMF 1.9.18 (general phases): `ph(z₁z₂) = ph z₁ + ph z₂`. -/
@[dlmf 1.9.E18]
theorem IsPhase.mul {z₁ z₂ : ℂ} {θ₁ θ₂ : ℝ} (h₁ : IsPhase z₁ θ₁) (h₂ : IsPhase z₂ θ₂) :
    IsPhase (z₁ * z₂) (θ₁ + θ₂) := by
  unfold IsPhase at *
  rw [norm_mul]
  conv_lhs => rw [h₁, h₂]
  push_cast
  rw [add_mul, exp_add]
  ring

/-- DLMF 1.9.20 (general phases): `ph(z₁/z₂) = ph z₁ - ph z₂` (for `z₂ = 0` both sides are
degenerate: `z₁/0 = 0` in Lean and every angle is a phase of `0`). -/
@[dlmf 1.9.E20]
theorem IsPhase.div {z₁ z₂ : ℂ} {θ₁ θ₂ : ℝ} (h₁ : IsPhase z₁ θ₁) (h₂ : IsPhase z₂ θ₂) :
    IsPhase (z₁ / z₂) (θ₁ - θ₂) := by
  unfold IsPhase at *
  rw [norm_div]
  conv_lhs => rw [h₁, h₂]
  push_cast
  rw [sub_mul, exp_sub]
  field_simp

/-- DLMF 1.9.16: `z₁/z₂ = z₁ z̄₂/|z₂|² = (x₁x₂ + y₁y₂ + i(x₂y₁ - x₁y₂))/(x₂² + y₂²)`. No
hypothesis is needed in Lean (for `z₂ = 0` all three expressions are `0`); DLMF assumes
`z₂ ≠ 0`. -/
@[dlmf 1.9.E16]
theorem div_eq_mul_conj_div (z₁ z₂ : ℂ) :
    z₁ / z₂ = z₁ * conj z₂ / (‖z₂‖ ^ 2 : ℝ) ∧
      z₁ / z₂ = (z₁.re * z₂.re + z₁.im * z₂.im + I * (z₂.re * z₁.im - z₁.re * z₂.im)) /
        (z₂.re ^ 2 + z₂.im ^ 2 : ℝ) := by
  have h1 : z₁ / z₂ = z₁ * conj z₂ / (‖z₂‖ ^ 2 : ℝ) := by
    rw [div_eq_mul_inv, inv_def, Complex.sq_norm, Complex.ofReal_inv]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Complex.sq_norm, normSq_apply]
  congr 1
  · apply Complex.ext <;> simp; ring
  · push_cast; ring

/-- Split a finite complex sum into its even and odd indices. -/
private lemma sum_range_even_odd (f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f k =
      (∑ k ∈ Finset.range ((N + 1) / 2), f (2 * k)) +
        ∑ k ∈ Finset.range (N / 2), f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.mod_two_eq_zero_or_one N with hN | hN
    · have h₁ : (N + 1) / 2 = N / 2 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : 2 * (N / 2) = N := by omega
      simp only [Finset.sum_range_succ, ih, h₁, h₂, h₃]
      ring
    · have h₁ : (N + 1) / 2 = N / 2 + 1 := by omega
      have h₂ : (N + 1 + 1) / 2 = N / 2 + 1 := by omega
      have h₃ : 2 * (N / 2) + 1 = N := by omega
      simp only [Finset.sum_range_succ, ih, h₁, h₂, h₃]
      ring

/-- DLMF 1.9.21: the real and imaginary parts of `zⁿ`, `z = x + iy`:
`zⁿ = (xⁿ - C(n,2) x^{n-2} y² + C(n,4) x^{n-4} y⁴ - ⋯) + i(C(n,1) x^{n-1} y - C(n,3) x^{n-3} y³
+ ⋯)`. -/
@[dlmf 1.9.E21]
theorem pow_eq_sum_choose (z : ℂ) (n : ℕ) :
    z ^ n = ((∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * n.choose (2 * k) * z.re ^ (n - 2 * k) * z.im ^ (2 * k) : ℝ) : ℂ) +
      I * ((∑ k ∈ Finset.range ((n + 1) / 2),
        (-1 : ℝ) ^ k * n.choose (2 * k + 1) * z.re ^ (n - (2 * k + 1)) * z.im ^ (2 * k + 1) :
          ℝ) : ℂ) := by
  have hz : z = (z.im : ℂ) * I + (z.re : ℂ) := by apply Complex.ext <;> simp
  conv_lhs => rw [hz, add_pow, sum_range_even_odd]
  have heven : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [heven]
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow, show I ^ (2 * k) = (-1 : ℂ) ^ k by rw [pow_mul, I_sq]]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow, show I ^ (2 * k + 1) = (-1 : ℂ) ^ k * I by
      rw [pow_add, pow_mul, I_sq, pow_one]]
    ring

/-- DLMF 1.9.22 (De Moivre's theorem): `cos nθ + i sin nθ = (cos θ + i sin θ)ⁿ` for `n ∈ ℤ`.
Stronger than DLMF: `θ` may be complex. -/
@[dlmf 1.9.E22]
theorem cos_add_sin_mul_I_zpow (θ : ℂ) (n : ℤ) :
    cos (n * θ) + I * sin (n * θ) = (cos θ + I * sin θ) ^ n := by
  rw [mul_comm I, mul_comm I, cos_add_sin_I, cos_add_sin_I, ← exp_int_mul, mul_assoc]

/-- DLMF 1.9.23 (triangle inequality): `||z₁| - |z₂|| ≤ |z₁ + z₂| ≤ |z₁| + |z₂|`. -/
@[dlmf 1.9.E23]
theorem abs_norm_sub_norm_le_norm_add_le (z₁ z₂ : ℂ) :
    |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ + z₂‖ ∧ ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := by
  refine ⟨?_, norm_add_le z₁ z₂⟩
  simpa [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le z₁ (-z₂)

/-! ## §1.9(ii) Differentiation -/

/-- DLMF 1.9.25 (Cauchy–Riemann equations): if `f'(z)` exists at `z = x + iy` and
`f = u + iv`, then the partial derivatives of `u(x, y) = ℜf(x + iy)` and `v(x, y) = ℑf(x + iy)`
exist at `(x, y)` with `∂u/∂x = ∂v/∂y = ℜf'(z)` and `∂u/∂y = -∂v/∂x = -ℑf'(z)`. -/
@[dlmf 1.9.E25]
theorem hasDerivAt_re_im_of_hasDerivAt {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' (x + y * I)) :
    HasDerivAt (fun t : ℝ => (f (t + y * I)).re) f'.re x ∧
      HasDerivAt (fun t : ℝ => (f (x + t * I)).im) f'.re y ∧
      HasDerivAt (fun t : ℝ => (f (x + t * I)).re) (-f'.im) y ∧
      HasDerivAt (fun t : ℝ => (f (t + y * I)).im) f'.im x := by
  have hx : HasDerivAt (fun t : ℝ => f (t + y * I)) f' x := by
    have hγ : HasDerivAt (fun t : ℝ => (t : ℂ) + y * I) 1 x :=
      (Complex.ofRealCLM.hasDerivAt).add_const _
    exact (hf.comp x hγ).congr_deriv (mul_one f')
  have hy : HasDerivAt (fun t : ℝ => f (x + t * I)) (f' * I) y := by
    have hγ : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const I).const_add (x : ℂ)
    exact hf.comp y hγ
  have hre := fun {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)
  have him := fun {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hre hx).congr_deriv (by simp)
  · exact (him hy).congr_deriv (by simp)
  · exact (hre hy).congr_deriv (by simp)
  · exact (him hx).congr_deriv (by simp)

/-- DLMF §1.9(ii) (converse of the Cauchy–Riemann equations): if at `z = x + iy` the partial
derivatives of `u = ℜf` and `v = ℑf` (as functions of `(x, y) ∈ ℝ²`) exist in a neighbourhood,
are continuous at `(x, y)` and satisfy 1.9.25 there, then `f` is complex differentiable at `z`.
Formalized with the real Fréchet derivative: if `f` is real `C¹` near `z` and its real
derivative at `z` is complex linear (`Df(z) i = i Df(z) 1`, which is 1.9.25), then `f` is
complex differentiable at `z`. -/
@[dlmf 1.9.ii]
theorem differentiableAt_of_cauchyRiemann {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 1 f z) (hcr : fderiv ℝ f z I = I * fderiv ℝ f z 1) :
    DifferentiableAt ℂ f z := by
  -- Mathlib's Cauchy–Riemann criterion only needs real differentiability.
  exact differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨hf.differentiableAt (by norm_num), by simpa only [smul_eq_mul] using hcr⟩

/-- DLMF 1.9.27 (Laplace's equation in polar coordinates): if `u` is harmonic at
`z = r e^{iθ}`, `r > 0`, then `U(ρ, φ) = u(ρ e^{iφ})` satisfies
`∂²U/∂r² + r⁻¹ ∂U/∂r + r⁻² ∂²U/∂θ² = 0` at `(r, θ)`. -/
@[dlmf 1.9.E27]
theorem harmonic_polar {u : ℂ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hu : InnerProductSpace.HarmonicAt u (r * exp (θ * I))) :
    deriv (deriv fun ρ : ℝ => u (ρ * exp (θ * I))) r +
        r⁻¹ * deriv (fun ρ : ℝ => u (ρ * exp (θ * I))) r +
        (r ^ 2)⁻¹ * deriv (deriv fun φ : ℝ => u (r * exp (φ * I))) θ = 0 := by
  have he (t : ℝ) : ((Real.cos t : ℂ) * 1 + (Real.sin t : ℂ) * I) = exp (t * I) := by
    simp [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
      mul_one]
  have hf : ContDiffAt ℝ 2 u (r • (Real.cos θ • (1 : ℂ) + Real.sin θ • I)) := by
    simpa only [Complex.real_smul, he] using hu.1
  have hp := hf.secondFDeriv_polar hr.ne'
  have hz := hu.2.self_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hz
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  have hp' : fderiv ℝ (fderiv ℝ u) (r * exp (θ * I)) 1 1 +
        fderiv ℝ (fderiv ℝ u) (r * exp (θ * I)) I I =
      deriv (deriv fun ρ : ℝ => u (ρ * exp (θ * I))) r +
        deriv (fun ρ : ℝ => u (ρ * exp (θ * I))) r / r +
        deriv (deriv fun φ : ℝ => u (r * exp (φ * I))) θ / r ^ 2 := by
    simpa only [Complex.real_smul, he] using hp
  simpa only [div_eq_mul_inv, mul_comm, Pi.zero_apply] using hp'.symm.trans hz

/-! ## §1.9(iii) Integration -/

/-- DLMF §1.9(iii) (Jordan curve theorem): a simple closed contour `C` divides `ℂ` into two open
domains, the bounded interior and the unbounded exterior, that have `C` as common boundary.
TauCeti proves the inside is connected
(`TauCeti.IsJordanCurve.isConnected_filledHull_sdiff`), the outside is connected
(`TauCeti.isConnected_compl_filledHull`) and their frontiers are the curve. -/
@[dlmf 1.9.iii]
theorem IsSimpleClosedContour.jordan {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsSimpleClosedContour γ a b) :
    IsOpen (contourInterior γ a b) ∧ IsConnected (contourInterior γ a b) ∧
      Bornology.IsBounded (contourInterior γ a b) ∧
      IsOpen (contourExterior γ a b) ∧ IsConnected (contourExterior γ a b) ∧
      ¬ Bornology.IsBounded (contourExterior γ a b) ∧
      (γ '' Icc a b)ᶜ = contourInterior γ a b ∪ contourExterior γ a b ∧
      frontier (contourInterior γ a b) = γ '' Icc a b ∧
      frontier (contourExterior γ a b) = γ '' Icc a b := by
  have hac := hγ.2.1.absolutelyContinuousOnInterval
  have hC := TauCeti.isJordanCurve_image_Icc hγ.1
    (by simpa only [uIcc_of_le hγ.1.le] using hac.continuousOn) hγ.2.2.1 hγ.2.2.2
  have hbound := TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  refine ⟨?_, hC.isConnected_filledHull_sdiff, hbound.subset sdiff_subset, ?_,
    TauCeti.isConnected_compl_filledHull hrank hC.isCompact.isBounded, ?_, ?_,
    hC.frontier_filledHull_sdiff, ?_⟩
  · simpa only [contourInterior, ← hC.interior_filledHull] using
      (isOpen_interior : IsOpen (interior (TauCeti.filledHull (γ '' Icc a b))))
  · exact hC.isCompact.isClosed.isClosed_filledHull.isOpen_compl
  · intro h
    exact NormedSpace.unbounded_univ ℝ ℂ
      (by simpa only [contourExterior, union_compl_self] using hbound.union h)
  · dsimp only [contourInterior, contourExterior]
    ext z
    have hsub : z ∈ γ '' Icc a b → z ∈ TauCeti.filledHull (γ '' Icc a b) :=
      fun hz => TauCeti.subset_filledHull hz
    simp only [mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  · simpa only [contourExterior, frontier_compl] using hC.frontier_filledHull

/-- The contour integral of a divided difference splits into two integrals of powers of
the Cauchy kernel, provided the contour avoids the center. -/
private lemma contourIntegral_dslope_div_pow {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hoff : z₀ ∉ γ '' uIcc a b)
    (hcf : ContinuousOn f (γ '' uIcc a b)) (n : ℕ) :
    contourIntegral γ a b (fun z => dslope f z₀ z / (z - z₀) ^ n) =
      contourIntegral γ a b (fun z => f z / (z - z₀) ^ (n + 1)) -
      f z₀ * contourIntegral γ a b (fun z => ((z - z₀) ^ (n + 1))⁻¹) := by
  have hden (z : ℂ) (hz : z ∈ γ '' uIcc a b) : (z - z₀) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hoff))
  have hcont : Continuous fun z : ℂ => (z - z₀) ^ (n + 1) := by fun_prop
  have hq : ContinuousOn (fun z => f z / (z - z₀) ^ (n + 1)) (γ '' uIcc a b) :=
    hcf.div hcont.continuousOn hden
  have hp : ContinuousOn (fun z => f z₀ * ((z - z₀) ^ (n + 1))⁻¹) (γ '' uIcc a b) :=
    continuousOn_const.mul (hcont.continuousOn.inv₀ hden)
  have hfactor :
      f z₀ * (∫ t in a..b, deriv γ t • ((γ t - z₀) ^ (n + 1))⁻¹) =
        ∫ t in a..b, deriv γ t • (f z₀ * ((γ t - z₀) ^ (n + 1))⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [smul_eq_mul, mul_left_comm (f z₀)]
  rw [contourIntegral_def, contourIntegral_def, contourIntegral_def, hfactor,
    ← intervalIntegral.integral_sub (hγ.intervalIntegrable_deriv_smul_comp hq)
      (hγ.intervalIntegrable_deriv_smul_comp hp)]
  apply intervalIntegral.integral_congr
  intro t ht
  have hne := ne_of_mem_of_not_mem (mem_image_of_mem γ ht) hoff
  simp only [dslope_of_ne _ hne, slope_def_field, smul_eq_mul, div_eq_mul_inv, pow_succ,
    mul_inv_rev]
  ring

/-- DLMF 1.9.30 (Cauchy's integral formula): if `f` is continuous within and on a simple closed
contour `C`, analytic within `C`, `C` is described in the positive sense and `z₀` lies within
`C`, then `f(z₀) = (2πi)⁻¹ ∫_C f(z)/(z - z₀) dz`. -/
@[dlmf 1.9.E30]
theorem IsSimpleClosedContour.cauchy_integral_formula {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hc : ContinuousOn f (contourInterior γ a b ∪ γ '' Icc a b))
    (hd : DifferentiableOn ℂ f (contourInterior γ a b)) (hz₀ : z₀ ∈ contourInterior γ a b) :
    f z₀ = (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (fun z => f z / (z - z₀)) := by
  have hinterior := hγ.jordan.1.mem_nhds hz₀
  have hclosed := mem_of_superset hinterior (subset_union_left (t := γ '' Icc a b))
  have hds := (continuousOn_dslope hclosed).2 ⟨hc, hd.differentiableAt hinterior⟩
  have hzero := hγ.contourIntegral_eq_zero hds ((Complex.differentiableOn_dslope hinterior).2 hd)
  have hoff : z₀ ∉ γ '' uIcc a b := by
    rw [uIcc_of_le hγ.1.le]
    exact hz₀.2
  have hcf : ContinuousOn f (γ '' uIcc a b) := by
    rw [uIcc_of_le hγ.1.le]
    exact hc.mono subset_union_right
  have hsplit := contourIntegral_dslope_div_pow hγ.2.1 hoff hcf 0
  simp only [pow_zero, div_one, zero_add, pow_one] at hsplit
  have hw := hγ.2.1.absolutelyContinuousOnInterval.windingNumber_eq_integral hoff
  rw [hpos z₀ hz₀] at hw
  have hkernel : (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (fun z => (z - z₀)⁻¹) = 1 := by
    simpa [contourIntegral_def, smul_eq_mul, mul_comm] using hw.symm
  rw [hsplit, sub_eq_zero] at hzero
  rw [hzero, mul_left_comm, hkernel, mul_one]

/-- Powers of the Cauchy kernel of order at least two have a primitive off the center. -/
theorem contourIntegral_inv_pow_succ_eq_zero {γ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hcl : γ a = γ b) (hoff : z₀ ∉ γ '' uIcc a b)
    (n : ℕ) : contourIntegral γ a b (fun z => ((z - z₀) ^ (n + 2))⁻¹) = 0 := by
  let F : ℂ → ℂ := fun z => -((n + 1 : ℂ)⁻¹) * ((z - z₀) ^ (n + 1))⁻¹
  have hne (z : ℂ) (hz : z ∈ ({z₀} : Set ℂ)ᶜ) : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  have him : MapsTo γ (uIcc a b) ({z₀} : Set ℂ)ᶜ :=
    fun t ht => ne_of_mem_of_not_mem (mem_image_of_mem γ ht) hoff
  have hF : AnalyticOnNhd ℂ F ({z₀} : Set ℂ)ᶜ := by
    intro z hz
    exact analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).pow (n + 1)).inv
      (pow_ne_zero _ (hne z hz)))
  have hderiv (z : ℂ) (hz : z ∈ ({z₀} : Set ℂ)ᶜ) :
      deriv F z = ((z - z₀) ^ (n + 2))⁻¹ := by
    have h := ((((hasDerivAt_id z).sub_const z₀).pow (n + 1)).inv
      (pow_ne_zero _ (hne z hz))).const_mul (-((n + 1 : ℂ)⁻¹))
    have h' : deriv F z = -(n + 1 : ℂ)⁻¹ *
        (-((n + 1 : ℂ) * (z - z₀) ^ n) / ((z - z₀) ^ (n + 1)) ^ 2) := by
      simpa only [F, id_eq, Nat.add_one_sub_one, mul_one, Nat.cast_add, Nat.cast_one,
        Pi.pow_apply, Pi.inv_apply] using h.deriv
    rw [h']
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [pow_succ (z - z₀) (n + 1), pow_succ (z - z₀) n]
    field_simp [hne z hz, hn]
  rw [contourIntegral_def]
  calc
    (∫ t in a..b, deriv γ t • ((γ t - z₀) ^ (n + 2))⁻¹) =
        ∫ t in a..b, deriv γ t • deriv F (γ t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [hderiv _ (him ht)]
    _ = F (γ b) - F (γ a) := hγ.integral_deriv_smul_deriv_comp
      isClosed_singleton.isOpen_compl
      (hF.contDiffOn isClosed_singleton.isOpen_compl.uniqueDiffOn) him
    _ = 0 := by rw [hcl, sub_self]

/-- DLMF 1.9.31 (Cauchy's integral formula for derivatives): under the hypotheses of 1.9.30,
`f⁽ⁿ⁾(z₀) = n!/(2πi) ∫_C f(z)/(z - z₀)^{n+1} dz`, `n = 1, 2, …` (also `n = 0`). -/
@[dlmf 1.9.E31]
theorem IsSimpleClosedContour.cauchyIntegralFormula_iteratedDeriv {γ : ℝ → ℂ} {a b : ℝ}
    {f : ℂ → ℂ} {z₀ : ℂ} (hγ : IsSimpleClosedContour γ a b) (hpos : IsPositivelyOriented γ a b)
    (hc : ContinuousOn f (contourInterior γ a b ∪ γ '' Icc a b))
    (hd : DifferentiableOn ℂ f (contourInterior γ a b)) (hz₀ : z₀ ∈ contourInterior γ a b)
    (n : ℕ) :
    iteratedDeriv n f z₀ =
      n.factorial / (2 * Real.pi * I) *
        contourIntegral γ a b (fun z => f z / (z - z₀) ^ (n + 1)) := by
  have hinterior := hγ.jordan.1.mem_nhds hz₀
  have hclosed := mem_of_superset hinterior (subset_union_left (t := γ '' Icc a b))
  have hoff : z₀ ∉ γ '' uIcc a b := by
    rw [uIcc_of_le hγ.1.le]
    exact hz₀.2
  induction n generalizing f with
  | zero =>
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_div, zero_add, pow_one]
      using hγ.cauchy_integral_formula hpos hc hd hz₀
  | succ n ih =>
    have hda := hd.differentiableAt hinterior
    have ha := hd.analyticAt hinterior
    have hc' := (continuousOn_dslope hclosed).2 ⟨hc, hda⟩
    have hd' := (Complex.differentiableOn_dslope hinterior).2 hd
    have hcf : ContinuousOn f (γ '' uIcc a b) := by
      rw [uIcc_of_le hγ.1.le]
      exact hc.mono subset_union_right
    have hsplit := contourIntegral_dslope_div_pow hγ.2.1 hoff hcf (n + 1)
    rw [contourIntegral_inv_pow_succ_eq_zero hγ.2.1 hγ.2.2.1 hoff n, mul_zero, sub_zero] at hsplit
    rw [← ha.succ_smul_iteratedDeriv_dslope_same n, ih hc' hd', hsplit, Nat.factorial_succ,
      nsmul_eq_mul, Nat.cast_mul]
    ring

/-- DLMF 1.9.32: for a closed contour `C` and `z₀ ∉ C`, `(2πi)⁻¹ ∫_C dz/(z - z₀)` is an integer,
the winding number `𝒩(C, z₀)` (Tau Ceti's `TauCeti.Contour.windingNumber`, which equals this
integral off the curve). -/
@[dlmf 1.9.E32]
theorem windingNumber_eq_intCast {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hcl : γ a = γ b) {z₀ : ℂ} (hz₀ : z₀ ∉ γ '' uIcc a b) :
    ∃ n : ℤ, TauCeti.Contour.windingNumber γ a b z₀ = n ∧
      (2 * Real.pi * I)⁻¹ * contourIntegral γ a b (fun z => (z - z₀)⁻¹) = n := by
  -- TauCeti supplies both integrality and the ordinary integral formula for this contour.
  have hac : AbsolutelyContinuousOnInterval γ a b :=
    TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval hγ
  obtain ⟨n, hn⟩ := hac.exists_int_windingNumber hcl hz₀
  refine ⟨n, hn, ?_⟩
  rw [hac.windingNumber_eq_integral hz₀] at hn
  simpa [DLMF.AlgebraicAnalytic.contourIntegral, smul_eq_mul, mul_comm] using hn

/-- DLMF §1.9(iii) (winding number of a simple closed contour): the winding number of a simple
closed contour is constant, equal to `1` or to `-1`, on its interior; the positive sense
(`IsPositivelyOriented`) is the case `1`. -/
@[dlmf 1.9.iii]
theorem IsSimpleClosedContour.windingNumber_eq_one_or_neg_one {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsSimpleClosedContour γ a b) :
    (∀ z ∈ contourInterior γ a b, TauCeti.Contour.windingNumber γ a b z = 1) ∨
      ∀ z ∈ contourInterior γ a b, TauCeti.Contour.windingNumber γ a b z = -1 := by
  have hac := hγ.2.1.absolutelyContinuousOnInterval
  rcases hac.jordanSign_eq_one_or_neg_one hγ.1 hγ.2.2.1 hγ.2.2.2 with hs | hs
  · left
    intro z hz
    rw [hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hγ.1 hγ.2.2.1 hγ.2.2.2
      (by simpa only [uIcc_of_le hγ.1.le, contourInterior] using hz), hs]
    norm_num
  · right
    intro z hz
    rw [hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hγ.1 hγ.2.2.1 hγ.2.2.2
      (by simpa only [uIcc_of_le hγ.1.le, contourInterior] using hz), hs]
    norm_num

/-- DLMF §1.9(iii) (winding number outside a closed contour): `𝒩(C, z₀) = 0` for `z₀` in the
exterior of a closed contour. From Tau Ceti's
`TauCeti.IsPiecewiseC1On.windingNumber_eq_zero_of_unbounded_component`. -/
@[dlmf 1.9.iii]
theorem windingNumber_eq_zero_of_mem_contourExterior {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hcl : γ a = γ b) {z₀ : ℂ}
    (hz₀ : z₀ ∈ contourExterior γ a b) : TauCeti.Contour.windingNumber γ a b z₀ = 0 := by
  refine hγ.windingNumber_eq_zero_of_unbounded_component hcl ?_
  rw [uIcc_of_le hab]
  rw [contourExterior, Set.mem_compl_iff, TauCeti.mem_filledHull_iff] at hz₀
  exact hz₀

/-! ## §1.9(iv) Conformal mapping -/

/-- DLMF 1.9.35: the sets `S_r = {z | |z| > 1/r} ∪ {∞}`, `0 < r < ∞`, form a basis of
neighbourhoods of `∞` in the extended plane `OnePoint ℂ`. -/
@[dlmf 1.9.E35]
theorem hasBasis_nhds_infty :
    (𝓝 (∞ : OnePoint ℂ)).HasBasis (fun r : ℝ => 0 < r)
      (fun r => ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / r < ‖z‖} ∪ {∞}) := by
  have hb : (Bornology.cobounded ℂ).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {z : ℂ | 1 / r < ‖z‖}) := by
    refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).to_hasBasis
      (fun R _ => ?_) (fun r _ => ?_)
    · refine ⟨1 / (|R| + 1), by positivity, fun z hz => ?_⟩
      simp only [Set.mem_ofPred_eq, one_div_one_div] at hz
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using
        (lt_of_le_of_lt (le_abs_self R) (lt_trans (lt_add_one _) hz))
    · exact ⟨1 / r, trivial, by simp only [Set.compl_ofPred, Metric.closedBall,
        dist_zero_right, not_le]; exact Set.Subset.rfl⟩
  rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact]
  exact (hb.map ((↑) : ℂ → OnePoint ℂ)).sup_pure ∞

/-- DLMF 1.9.36: `∞ ± z = ∞`. -/
@[dlmf 1.9.E36]
theorem extAdd_infty (z : ℂ) : extAdd ∞ z = ∞ ∧ extAdd ∞ (-z) = ∞ := ⟨rfl, rfl⟩

/-- DLMF 1.9.37: `∞ · z = ∞` for `z ≠ 0`. -/
@[dlmf 1.9.E37]
theorem extMul_infty (z : ℂ) : extMul ∞ z = ∞ := rfl

/-- DLMF 1.9.38: `z/∞ = 0`. -/
@[dlmf 1.9.E38]
theorem extDiv_infty (z : ℂ) : extDiv z ∞ = ((0 : ℂ) : OnePoint ℂ) := rfl

/-- DLMF 1.9.39: `z/0 = ∞` (DLMF assumes `z ≠ 0`). -/
@[dlmf 1.9.E39]
theorem extDiv_zero (z : ℂ) : extDiv z ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [extDiv]

/-- DLMF §1.9(iv): the linear transformation `f(z) = az + b`, `a ≠ 0`, has `f'(z) = a` and maps
`ℂ` bijectively (and conformally, `f' ≠ 0`) onto `ℂ`. -/
@[dlmf 1.9.iv]
theorem linear_hasDerivAt_bijective {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    HasDerivAt (fun w => a * w + b) a z ∧ Function.Bijective (fun w => a * w + b) := by
  refine ⟨by simpa using ((hasDerivAt_id z).const_mul a).add_const b, ?_, ?_⟩
  · intro w₁ w₂ h
    simpa [ha] using h
  · intro w
    exact ⟨(w - b) / a, by field_simp; ring⟩

/-- DLMF 1.9.41: `f(-d/c) = ∞` and `f(∞) = a/c` for the bilinear transformation with `c ≠ 0`. -/
@[dlmf 1.9.E41]
theorem mobiusExt_neg_div (a b : ℂ) {c : ℂ} (d : ℂ) (hc : c ≠ 0) :
    mobiusExt a b c d ((-d / c : ℂ) : OnePoint ℂ) = ∞ ∧
      mobiusExt a b c d ∞ = ((a / c : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, by simp [mobiusExt, hc]⟩
  have : c * (-d / c) + d = 0 := by field_simp; ring
  simp [mobiusExt, this]

/-- DLMF 1.9.42: `f'(z) = (ad - bc)/(cz + d)²` for `z ≠ -d/c`. -/
@[dlmf 1.9.E42]
theorem hasDerivAt_mobiusMap (a b c d : ℂ) {z : ℂ} (hz : c * z + d ≠ 0) :
    HasDerivAt (mobiusMap a b c d) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have h1 : HasDerivAt (fun w => a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  have h2 : HasDerivAt (fun w => c * w + d) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).add_const d
  have h := h1.div h2 hz
  rw [show (a * (c * z + d) - (a * z + b) * c) / (c * z + d) ^ 2 =
    (a * d - b * c) / (c * z + d) ^ 2 by ring] at h
  exact h

/-- The Möbius map evaluated at `1/z`, with the value `a/c` filled in at `z = 0`, is
`z ↦ (a + bz)/(c + dz)` (both sides use Lean's `x / 0 = 0`). -/
private lemma update_mobiusMap_inv_eq (a b c d : ℂ) :
    Function.update (fun z => mobiusMap a b c d z⁻¹) 0 (a / c) =
      fun z => (a + b * z) / (c + d * z) := by
  funext z
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Function.update_of_ne hz, mobiusMap]
    by_cases h : c + d * z = 0
    · have h' : c * z⁻¹ + d = 0 := by
        rw [show c * z⁻¹ + d = (c + d * z) / z by field_simp, h, zero_div]
      rw [h, h', div_zero, div_zero]
    · rw [show a * z⁻¹ + b = (a + b * z) / z by field_simp,
        show c * z⁻¹ + d = (c + d * z) / z by field_simp]
      field_simp

/-- DLMF 1.9.43: `f'(∞) = (bc - ad)/c²` for the bilinear transformation with `c ≠ 0`, where
`f'(∞) = g'(0)` for `g(z) = f(1/z)`, `g(0) = f(∞) = a/c`. The transformation is analytic at
`∞`. -/
@[dlmf 1.9.E43]
theorem derivAtInfty_mobiusMap (a b : ℂ) {c : ℂ} (d : ℂ) (hc : c ≠ 0) :
    AnalyticAtInfty (mobiusMap a b c d) (a / c) ∧
      derivAtInfty (mobiusMap a b c d) (a / c) = (b * c - a * d) / c ^ 2 := by
  have hh : HasDerivAt (fun z : ℂ => (a + b * z) / (c + d * z)) ((b * c - a * d) / c ^ 2) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => a + b * w) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_add a
    have h2 : HasDerivAt (fun w : ℂ => c + d * w) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul d).const_add c
    convert h1.div h2 (by simpa using hc) using 1
    simp
  refine ⟨?_, ?_⟩
  · unfold AnalyticAtInfty
    rw [update_mobiusMap_inv_eq]
    have : AnalyticAt ℂ (fun z : ℂ => a + b * z) 0 := by fun_prop
    have h2 : AnalyticAt ℂ (fun z : ℂ => c + d * z) 0 := by fun_prop
    exact this.div h2 (by simpa using hc)
  · unfold derivAtInfty
    rw [update_mobiusMap_inv_eq]
    exact hh.deriv

/-- DLMF 1.9.44: the inverse of the bilinear transformation 1.9.40 is `z = (dw - b)/(-cw + a)`:
if `ad - bc ≠ 0` and `-cw + a ≠ 0`, then `f((dw - b)/(-cw + a)) = w`. -/
@[dlmf 1.9.E44]
theorem mobiusMap_mobiusMap_inv {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {w : ℂ}
    (hw : -c * w + a ≠ 0) : mobiusMap a b c d (mobiusMap d (-b) (-c) a w) = w := by
  unfold mobiusMap
  have e1 : a * ((d * w + -b) / (-c * w + a)) + b = (a * d - b * c) * w / (-c * w + a) := by
    rw [mul_div_assoc', div_add' _ _ _ hw]; congr 1; ring
  have e2 : c * ((d * w + -b) / (-c * w + a)) + d = (a * d - b * c) / (-c * w + a) := by
    rw [mul_div_assoc', div_add' _ _ _ hw]; congr 1; ring
  rw [e1, e2, div_div_div_cancel_right₀ hw, mul_div_cancel_left₀ w hdet]

/-- The inverse fractional-linear map cancels its forward map on the one-point compactification. -/
private lemma mobiusExt_leftInv {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) :
    Function.LeftInverse (mobiusExt d (-b) (-c) a) (mobiusExt a b c d) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    have hh : -(c * (a / c)) + a = 0 := by field_simp; ring
    simp [mobiusExt, hc, hh]
  | coe z =>
    by_cases hz : c * z + d = 0
    · have hz' : d / (-c) = z := by
        apply (div_eq_iff (neg_ne_zero.mpr hc)).2
        linear_combination hz
      simp [mobiusExt, hz, hc, hz']
    · have hden : -c * mobiusMap a b c d z + a ≠ 0 := by
        have he : -c * mobiusMap a b c d z + a = (a * d - b * c) / (c * z + d) := by
          unfold mobiusMap
          field_simp
          ring
        rw [he]
        exact div_ne_zero hdet hz
      simp only [mobiusExt, hz, ite_false, hden]
      have hd' : d * a - (-b) * (-c) ≠ 0 := by
        simpa only [neg_mul_neg, mul_comm] using hdet
      have hz' : -(-c) * z + d ≠ 0 := by simpa using hz
      have he := mobiusMap_mobiusMap_inv (a := d) (b := -b) (c := -c) (d := a) (w := z) hd' hz'
      simpa only [neg_neg] using congrArg (fun w : ℂ => (w : OnePoint ℂ)) he

/-- DLMF §1.9(iv): the bilinear transformation 1.9.40 (`ad - bc ≠ 0`, `c ≠ 0`) is a one-to-one
mapping of `ℂ ∪ {∞}` onto itself; its inverse is the transformation of 1.9.44. -/
@[dlmf 1.9.iv]
theorem mobiusExt_bijective {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) :
    Function.Bijective (mobiusExt a b c d) ∧
      Function.LeftInverse (mobiusExt d (-b) (-c) a) (mobiusExt a b c d) := by
  have hl := mobiusExt_leftInv hdet hc
  have hr := mobiusExt_leftInv (a := d) (b := -b) (c := -c) (d := a)
    (by simpa only [neg_mul_neg, mul_comm] using hdet)
    (neg_ne_zero.mpr hc)
  refine ⟨⟨hl.injective, ?_⟩, hl⟩
  intro z
  refine ⟨mobiusExt d (-b) (-c) a z, ?_⟩
  simpa only [neg_neg] using hr z

/-- DLMF 1.9.45: the cross ratio is invariant under bilinear transformations (for four finite
points with finite images, `ad - bc ≠ 0`). -/
@[dlmf 1.9.E45]
theorem crossRatio_mobiusMap {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0) (h₃ : c * z₃ + d ≠ 0) (h₄ : c * z₄ + d ≠ 0) :
    crossRatio (mobiusMap a b c d z₁) (mobiusMap a b c d z₂) (mobiusMap a b c d z₃)
      (mobiusMap a b c d z₄) = crossRatio z₁ z₂ z₃ z₄ := by
  have key : ∀ {u v : ℂ}, c * u + d ≠ 0 → c * v + d ≠ 0 →
      mobiusMap a b c d u - mobiusMap a b c d v = (a * d - b * c) * (u - v) /
        ((c * u + d) * (c * v + d)) := by
    intro u v hu hv
    unfold mobiusMap
    rw [div_sub_div _ _ hu hv]
    congr 1
    ring
  unfold crossRatio
  rw [key h₁ h₂, key h₃ h₄, key h₁ h₄, key h₃ h₂]
  by_cases h14 : z₁ - z₄ = 0
  · simp [h14]
  by_cases h32 : z₃ - z₂ = 0
  · simp [h32]
  field_simp

end DLMF.AlgebraicAnalytic
