/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexKernels
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral

import Carlson.TwoVariable.R.ElementaryValues
import Carlson.TwoVariable.Reduction
import DLMF.EllipticIntegrals.LegendrePrincipalValue
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMF.JacobiElliptic.SpecialValues.RealAndHalfPeriods
import DLMF.Elliptic.JacobiIdentities
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.Elliptic.ThirdKind
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Elliptic.Complete
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Complete elliptic integrals and the first and second kinds

The complete-integral special cases and the values and limits of `F` and `E`
follow DLMF §19.6. Principal powers retain the slit-plane condition on `1 - k²`
where required, and totalized exceptional values remain explicit.

## Main results

* `completeEllipticPi_sq_self`.
* `incompleteEllipticE_special`.
* `tendsto_incompleteEllipticE_div`.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology
open DLMF.Core
open DLMF.JacobiElliptic

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### §19.6(i) Complete elliptic integrals -/

/-- The complementary modulus of `k = 0` is `k' = 1`. -/
private lemma jacobiComodulus_zero : jacobiComodulus 0 = 1 := by simp [jacobiComodulus]

/-- The complementary modulus of `k = 1` is `k' = 0`. -/
private lemma jacobiComodulus_one : jacobiComodulus 1 = 0 := by simp [jacobiComodulus]



/-- For `|φ| < π/2`, `cos φ > 0`. -/
private lemma cos_pos_of_abs_lt_pi_div_two {φ : ℝ} (hφ : |φ| < π / 2) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ], by linarith [le_abs_self φ]⟩

/-- `∫₀^φ sec θ dθ = arsinh(tan φ)` for `|φ| < π/2`. -/
private lemma integral_inv_cos_eq_arsinh_tan {φ : ℝ} (hφ : |φ| < π / 2) :
    ∫ θ in (0 : ℝ)..φ, (Real.cos θ)⁻¹ = Real.arsinh (Real.tan φ) := by
  have hsub : ∀ θ ∈ uIcc (0 : ℝ) φ, |θ| < π / 2 := by
    intro θ hθ
    rcases le_total 0 φ with h | h
    · rw [uIcc_of_le h] at hθ
      rw [abs_lt] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
    · rw [uIcc_of_ge h] at hθ
      rw [abs_lt] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) φ,
      HasDerivAt (fun θ => Real.arsinh (Real.tan θ)) (Real.cos θ)⁻¹ θ := by
    intro θ hθ
    have hc := cos_pos_of_abs_lt_pi_div_two (hsub θ hθ)
    have h := (Real.hasDerivAt_arsinh (Real.tan θ)).comp θ (Real.hasDerivAt_tan hc.ne')
    refine h.congr_deriv ?_
    have h1 : 1 + Real.tan θ ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (inv_nonneg.2 hc.le)]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun θ hθ =>
      (cos_pos_of_abs_lt_pi_div_two (hsub θ hθ)).ne'

/-- `Re cos z = cos(Re z) cosh(Im z)`. -/
private lemma re_cos_eq_cos_mul_cosh (z : ℂ) : (Complex.cos z).re = Real.cos z.re *
    Real.cosh z.im := by
  conv_lhs => rw [← Complex.re_add_im z, Complex.cos_add_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]

/-- DLMF 19.6.1: `K(0) = E(0) = K'(1) = E'(1) = π/2`. -/
@[dlmf 19.6.E1]
theorem completeElliptic_eq_pi_div_two :
    completeEllipticK 0 = π / 2 ∧ completeEllipticE 0 = π / 2 ∧ complementaryEllipticK 1 = π / 2 ∧
      complementaryEllipticE 1 = π / 2 := by
  have hE0 : completeEllipticE 0 = π / 2 := by
    rw [completeEllipticE_eq_integral]; simp
  refine ⟨by simp [completeEllipticK], hE0, ?_, ?_⟩
  · rw [(complementaryEllipticK_of_re_pos (k := 1) (Or.inl (by simp))).1,
        completeEllipticK_jacobiComodulusk]
    simp [completeEllipticKPrime]
  · rw [(complementaryEllipticK_of_re_pos (k := 1) (Or.inl (by simp))).2, jacobiComodulus_one, hE0]

/-- DLMF 19.6.1: `E(1) = E'(0) = 1`. -/
@[dlmf 19.6.E1]
theorem completeElliptic_eq_one : completeEllipticE 1 = 1 ∧ complementaryEllipticE 0 = 1 := by
  have h1 : completeEllipticE 1 = 1 := by
    rw [completeEllipticE_eq_ofReal (m := 1) (by simp) le_rfl,
        DLMF.Elliptic.Real.completeEllipticEOfParameter_one,
      ofReal_one]
  refine ⟨h1, ?_⟩
  rw [(complementaryEllipticK_of_re_pos (k := 0) (Or.inr (by simp))).2, jacobiComodulus_zero, h1]

/-- DLMF 19.6.1: `K(1) = ∞`, as `|K(k)| → ∞` for `k → 1-`. -/
@[dlmf 19.6.E1]
theorem tendsto_norm_completeEllipticK_one' :
    Tendsto (fun k : ℝ => ‖completeEllipticK k‖) (𝓝[<] 1) atTop :=
  tendsto_norm_completeEllipticK_one

/-- DLMF 19.6.1: `K'(0) = ∞`, as `|K'(k)| → ∞` for `k → 0+`. -/
@[dlmf 19.6.E1]
theorem tendsto_norm_complementaryEllipticK_zero :
    Tendsto (fun k : ℝ => ‖complementaryEllipticK k‖) (𝓝[>] 0) atTop := by
  refine tendsto_norm_completeEllipticKPrime_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [(complementaryEllipticK_of_re_pos (k := k) (Or.inl (by simpa using hk))).1,
    completeEllipticK_jacobiComodulusk]

/-- `Δ(θ) = (1 - k² sin²θ)^{1/2}` for real `θ`. -/
abbrev ellipticDelta (k : ℂ) (θ : ℝ) : ℂ := (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ)

/-- `Δ² = 1 - k² sin²θ`. -/
theorem ellipticDelta_sq (k : ℂ) (θ : ℝ) :
    ellipticDelta k θ ^ 2 = 1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2 := by
  rw [ellipticDelta, sq, cpow_half_mul_cpow_half]

/-- `Δ ≠ 0` in the principal domain. -/
theorem ellipticDelta_ne_zero {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) (θ : ℝ) :
    ellipticDelta k θ ≠ 0 := by
  have h := one_sub_sq_mul_sin_sq_mem_slitPlane hk θ
  rw [ellipticDelta, Ne, cpow_eq_zero_iff]; exact fun h' => slitPlane_ne_zero h h'.1

/-- `(1 - k² sin²θ)^{-1/2} = Δ⁻¹`. -/
private lemma one_sub_sq_mul_sin_sq_cpow_neg_half {k : ℂ} (θ : ℝ) :
    (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) = (ellipticDelta k θ)⁻¹ := by
  rw [cpow_neg]

/-- `Δ′ = -k² sin θ cos θ / Δ`. -/
theorem hasDerivAt_ellipticDelta {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) (θ : ℝ) :
    HasDerivAt (ellipticDelta k)
      (-(k ^ 2 * Real.sin θ * Real.cos θ) * (ellipticDelta k θ)⁻¹) θ := by
  have hb : HasDerivAt (fun θ : ℝ => 1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2)
      (-(k ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ := by
    have := ((Real.hasDerivAt_sin θ).ofReal_comp.pow 2).const_mul (k ^ 2) |>.const_sub 1
    convert this using 1; push_cast; ring
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ))
    (one_sub_sq_mul_sin_sq_mem_slitPlane hk θ)).hasDerivAt.comp θ hb
  refine h.congr_deriv ?_
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, one_sub_sq_mul_sin_sq_cpow_neg_half]
  ring

/-- `Δ` is continuous in the principal domain. -/
theorem continuous_ellipticDelta {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) :
    Continuous (ellipticDelta k) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ellipticDelta hk θ).continuousAt

/-- `∫₀^φ Δ⁻³ dθ = (E(φ, k) - k² sin φ cos φ/Δ(φ))/k′²` for real `φ`. -/
theorem integral_inv_ellipticDelta_cube {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..φ, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      (incompleteEllipticE φ k - k ^ 2 * Real.sin φ * Real.cos φ / ellipticDelta k φ) /
        (1 - k ^ 2) := by
  have hk0 : (1 - k ^ 2) ≠ 0 := slitPlane_ne_zero hk
  set A : ℝ → ℂ := fun θ => ((∫ x in (0 : ℝ)..θ, ellipticDelta k x) -
    k ^ 2 * ((Real.sin θ : ℂ) * Real.cos θ / ellipticDelta k θ)) / (1 - k ^ 2) with hA
  have hd : ∀ θ : ℝ, HasDerivAt A ((1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) θ := by
    intro θ
    have hΔ := hasDerivAt_ellipticDelta hk θ
    have hΔ0 := ellipticDelta_ne_zero hk θ
    have hI := ((continuous_ellipticDelta hk).integral_hasStrictDerivAt 0 θ).hasDerivAt
    have hs := (Real.hasDerivAt_sin θ).ofReal_comp
    have hc := (Real.hasDerivAt_cos θ).ofReal_comp
    have h := ((hI.sub (((hs.mul hc).div hΔ hΔ0).const_mul (k ^ 2))).div_const (1 - k ^ 2))
    refine h.congr_deriv ?_
    rw [one_sub_sq_mul_sin_sq_cpow_neg_half, ← ellipticDelta_sq]
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    have h2 := ellipticDelta_sq k θ
    simp only [Pi.mul_apply, ofReal_neg]
    field_simp
    linear_combination (ellipticDelta k θ ^ 2 + (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) +
      k ^ 2 * ((Real.sin θ : ℂ) ^ 2 - (Real.cos θ : ℂ) ^ 2)) * h2 - k ^ 2 * hsc
  have hfun : (fun θ : ℝ => (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) =
      fun θ => (ellipticDelta k θ ^ 2)⁻¹ * (ellipticDelta k θ)⁻¹ := by
    funext θ; rw [one_sub_sq_mul_sin_sq_cpow_neg_half, ellipticDelta_sq]
  have hcont : Continuous fun θ => (ellipticDelta k θ ^ 2)⁻¹ * (ellipticDelta k θ)⁻¹ := by
    have := continuous_ellipticDelta hk
    exact ((this.pow 2).inv₀ fun θ => pow_ne_zero 2 (ellipticDelta_ne_zero hk θ)).mul
      (this.inv₀ (ellipticDelta_ne_zero hk))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (by rw [hfun]; exact hcont.intervalIntegrable _ _)]
  simp only [hA, intervalIntegral.integral_same, Real.sin_zero, ofReal_zero, zero_mul, zero_div,
    mul_zero, sub_zero, incompleteEllipticE_ofReal_eq_integral]
  ring

/-- `∫₀^φ sec²θ Δ⁻¹ dθ = F(φ, k) - (E(φ, k) - Δ(φ) tan φ)/k′²` for real `|φ| < π/2`. -/
lemma SpecialCaseIntegrals.integral_sec_sq_mul_inv_ellipticDelta {k : ℂ}
    (hk : 1 - k ^ 2 ∈ slitPlane) {φ : ℝ} (hφ : |φ| < π / 2) :
    ∫ θ in (0 : ℝ)..φ, (1 - 1 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      incompleteEllipticF φ k - (incompleteEllipticE φ k - ellipticDelta k φ * Real.tan φ) /
          (1 - k ^ 2) := by
  have hk0 : (1 - k ^ 2) ≠ 0 := slitPlane_ne_zero hk
  have hsub : ∀ θ ∈ uIcc (0 : ℝ) φ, Real.cos θ ≠ 0 := by
    intro θ hθ
    refine (Real.cos_pos_of_mem_Ioo ?_).ne'
    rcases le_total 0 φ with h | h
    · rw [uIcc_of_le h] at hθ
      rw [abs_lt] at hφ; constructor <;> linarith [hθ.1, hθ.2]
    · rw [uIcc_of_ge h] at hθ
      rw [abs_lt] at hφ; constructor <;> linarith [hθ.1, hθ.2]
  set B : ℝ → ℂ := fun θ => (∫ x in (0 : ℝ)..θ, (ellipticDelta k x)⁻¹) -
    ((∫ x in (0 : ℝ)..θ, ellipticDelta k x) - ellipticDelta k θ * ((Real.sin θ : ℂ) / Real.cos θ)) /
      (1 - k ^ 2) with hB
  have hcΔi : Continuous fun θ => (ellipticDelta k θ)⁻¹ :=
    (continuous_ellipticDelta hk).inv₀ (ellipticDelta_ne_zero hk)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) φ, HasDerivAt B ((1 - 1 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) θ := by
    intro θ hθ
    have hc0 : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hsub θ hθ
    have hΔ := hasDerivAt_ellipticDelta hk θ
    have hΔ0 := ellipticDelta_ne_zero hk θ
    have hI := ((continuous_ellipticDelta hk).integral_hasStrictDerivAt 0 θ).hasDerivAt
    have hJ := (hcΔi.integral_hasStrictDerivAt 0 θ).hasDerivAt
    have hs := (Real.hasDerivAt_sin θ).ofReal_comp
    have hc := (Real.hasDerivAt_cos θ).ofReal_comp
    have h := hJ.sub ((hI.sub (hΔ.mul (hs.div hc hc0))).div_const (1 - k ^ 2))
    refine h.congr_deriv ?_
    rw [one_sub_sq_mul_sin_sq_cpow_neg_half]
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    have h2 := ellipticDelta_sq k θ
    have h1 : (1 - 1 * (Real.sin θ : ℂ) ^ 2) = (Real.cos θ : ℂ) ^ 2 := by
      linear_combination -hsc
    rw [h1]
    simp only [ofReal_neg, Pi.div_apply]
    field_simp
    linear_combination (Real.sin θ : ℂ) ^ 2 * h2 +
      (1 - k ^ 2 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) * hsc
  have hint : IntervalIntegrable (fun θ : ℝ => (1 - 1 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) MeasureTheory.volume 0 φ := by
    have hfun : (fun θ : ℝ => (1 - 1 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) =
        fun θ => ((Real.cos θ : ℂ) ^ 2)⁻¹ * (ellipticDelta k θ)⁻¹ := by
      funext θ
      rw [one_sub_sq_mul_sin_sq_cpow_neg_half]
      have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq θ
      congr 2; linear_combination -hsc
    rw [hfun]
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ hcΔi.continuousOn
    exact ContinuousOn.inv₀ (by fun_prop) fun θ hθ => pow_ne_zero 2 (by exact_mod_cast hsub θ hθ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [hB, intervalIntegral.integral_same, Real.sin_zero, Real.cos_zero, ofReal_zero,
    ofReal_one, zero_div, mul_zero, sub_zero, incompleteEllipticE_ofReal_eq_integral,
    incompleteEllipticF_ofReal_eq_integral, one_sub_sq_mul_sin_sq_cpow_neg_half,
        Real.tan_eq_sin_div_cos, ofReal_div]

/-- For real `φ`, `Π(φ, α², k)` is the interval integral when `1 - α² sin²θ` is bounded away from
`0`. -/
theorem incompleteEllipticPi_ofReal_eq_integral_of_norm_ge {φ : ℝ} {α2 k : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - α2 * (Real.sin (t * φ) : ℂ) ^ 2‖) :
    incompleteEllipticPi φ α2 k = ∫ θ in (0 : ℝ)..φ, (1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [incompleteEllipticPi_eq_primitive hδ (fun t ht => by
    rw [← ofReal_mul, ← ofReal_sin]; exact h t ht), primitive_ofReal]
  simp only [← Complex.ofReal_sin]


/-- DLMF 19.6.2: `Π(k², k) = E(k)/k'²` (DLMF: `k² < 1`; here the principal domain
`1 - k² ∈ ℂ \ (-∞, 0]`). -/
@[dlmf 19.6.E2]
theorem completeEllipticPi_sq_self {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) :
    completeEllipticPi (k ^ 2) k = completeEllipticE k / (1 - k ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := Complex.exists_pos_le_norm_one_sub_mul_sin_sq hk
  rw [completeEllipticPi, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticPi_ofReal_eq_integral_of_norm_ge hδ (fun t _ => h _),
        integral_inv_ellipticDelta_cube hk, completeEllipticE]
  simp

/-- DLMF 19.6.11 for complex `k` with `1 - k² ∈ ℂ \ (-∞, 0]` and real `|φ| < π/2`: the third kind
at `α² = k²` and at `α² = 1` in terms of `F` and `E`,
`Π(φ, k², k) = (E(φ, k) - k² sin φ cos φ / Δ)/k'²` and
`Π(φ, 1, k) = F(φ, k) - (E(φ, k) - Δ tan φ)/k'²`, with `Δ = (1 - k² sin²φ)^{1/2}` and
`k'² = 1 - k²`. -/
theorem incompleteEllipticPi_special_k' {φ : ℝ} (hφ : |φ| < π / 2) {k : ℂ}
    (hk : 1 - k ^ 2 ∈ slitPlane) :
    incompleteEllipticPi φ (k ^ 2) k = (incompleteEllipticE φ k - k ^ 2 * Real.sin φ * Real.cos φ /
        (1 - k ^ 2 * (Real.sin φ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) / (1 - k ^ 2) ∧
      incompleteEllipticPi φ 1 k = incompleteEllipticF φ k - (incompleteEllipticE φ k -
        (1 - k ^ 2 * (Real.sin φ : ℂ) ^ 2) ^ (1 / 2 : ℂ) * Real.tan φ) / (1 - k ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := Complex.exists_pos_le_norm_one_sub_mul_sin_sq hk
  refine ⟨by rw [incompleteEllipticPi_ofReal_eq_integral_of_norm_ge hδ (fun t _ => h _),
               integral_inv_ellipticDelta_cube hk], ?_⟩
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ], by linarith [le_abs_self φ]⟩
  have hcθ : ∀ t ∈ Icc (0 : ℝ) 1, Real.cos φ ≤ Real.cos (t * φ) := by
    intro t ht
    rw [← Real.cos_abs (t * φ), ← Real.cos_abs φ]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [incompleteEllipticPi_ofReal_eq_integral_of_norm_ge (δ := Real.cos φ ^ 2) (by positivity),
      SpecialCaseIntegrals.integral_sec_sq_mul_inv_ellipticDelta hk hφ]
  intro t ht
  have : (1 - 1 * (Real.sin (t * φ) : ℂ) ^ 2) = ((Real.cos (t * φ) ^ 2 : ℝ) : ℂ) := by
    have h1 : (Real.sin (t * φ) : ℂ) ^ 2 + (Real.cos (t * φ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (t * φ)
    rw [ofReal_pow]
    linear_combination -h1
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := hcθ t ht
  nlinarith

/-- `1 + k sin²θ > 0` for `k² < 1`. -/
private lemma one_add_mul_sin_sq_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    0 < 1 + k * Real.sin θ ^ 2 := by
  have hk1 : 0 < 1 + k := by nlinarith
  have h1 := Real.sin_sq_le_one θ
  have h2 := sq_nonneg (Real.sin θ)
  rcases h2.lt_or_eq with h2 | h2
  · nlinarith [mul_pos hk1 h2]
  · rw [← h2]; norm_num

/-- `∫₀^{π/2} (1 - k sin²θ)/((1 + k sin²θ)√(1 - k² sin²θ)) dθ = π/(2(1 + k))` for `k² < 1`,
from the primitive `arctan((1 + k) tan θ/Δ)/(1 + k)`. -/
private lemma integral_one_sub_mul_sin_sq_div_one_add_mul_sin_sq {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), (1 - k * Real.sin θ ^ 2) /
      ((1 + k * Real.sin θ ^ 2) * √(1 - k ^ 2 * Real.sin θ ^ 2)) = π / (2 * (1 + k)) := by
  have hk1 : 0 < 1 + k := by nlinarith
  have hD : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := fun θ => by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  have hP := one_add_mul_sin_sq_pos hk
  set h : ℝ → ℝ := fun θ => (1 - k * Real.sin θ ^ 2) /
      ((1 + k * Real.sin θ ^ 2) * √(1 - k ^ 2 * Real.sin θ ^ 2)) with hh
  have hcont : Continuous h := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_
    exact mul_ne_zero (hP θ).ne' (Real.sqrt_pos.mpr (hD θ)).ne'
  set G : ℝ → ℝ := fun θ => Real.arctan ((1 + k) * Real.tan θ /
      √(1 - k ^ 2 * Real.sin θ ^ 2)) / (1 + k) with hG
  have hderiv : ∀ θ ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt G (h θ) θ := by
    intro θ hθ
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsq := Real.sqrt_pos.mpr (hD θ)
    have hΔ : HasDerivAt (fun θ => √(1 - k ^ 2 * Real.sin θ ^ 2))
        (-(k ^ 2 * (2 * Real.sin θ * Real.cos θ)) / (2 * √(1 - k ^ 2 * Real.sin θ ^ 2))) θ := by
      have := ((((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2)).const_sub 1).sqrt (hD θ).ne'
      convert this using 1
      simp
    have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hc.ne'
    have hw := ((htan.const_mul (1 + k)).div hΔ hsq.ne').arctan
    have := hw.div_const (1 + k)
    refine this.congr_deriv ?_
    simp only [Pi.div_apply, hh]
    rw [Real.tan_eq_sin_div_cos]
    have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hsq2 := Real.sq_sqrt (hD θ).le
    have := hP θ
    field_simp
    rw [hsq2, hsc]
    ring
  have hint : ∀ b ∈ Ioo 0 (π / 2), ∫ θ in (0 : ℝ)..b, h θ = G b := by
    intro b hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => hderiv θ ?_)
      (hcont.intervalIntegrable _ _)]
    · simp [hG]
    · rw [uIcc_of_le hb.1.le] at hθ
      exact ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hb.2⟩
  have hL : Tendsto (fun b => ∫ θ in (0 : ℝ)..b, h θ) (𝓝[<] (π / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(π / 2), h θ)) :=
    ((intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).tendsto
      _).mono_left nhdsWithin_le_nhds
  have hR : Tendsto G (𝓝[<] (π / 2)) (𝓝 (π / 2 / (1 + k))) := by
    have hΔ : Tendsto (fun θ => (1 + k) / √(1 - k ^ 2 * Real.sin θ ^ 2)) (𝓝[<] (π / 2))
        (𝓝 ((1 + k) / √(1 - k ^ 2 * Real.sin (π / 2) ^ 2))) := by
      refine (Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds
      exact continuous_const.div (by fun_prop) fun θ => (Real.sqrt_pos.mpr (hD θ)).ne'
    have hw := Real.tendsto_tan_pi_div_two.atTop_mul_pos
      (div_pos hk1 (Real.sqrt_pos.mpr (hD _))) hΔ
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hw).div_const (1 + k)
    refine this.congr fun θ => ?_
    simp only [hG, Function.comp_apply]
    congr 2
    ring
  have hev : (fun b => ∫ θ in (0 : ℝ)..b, h θ) =ᶠ[𝓝[<] (π / 2)] G := by
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < π / 2)] with b hb using hint b hb
  rw [tendsto_nhds_unique (hL.congr' hev) hR]
  field_simp

/-- DLMF 19.6.2: `Π(-k, k) = π/(4(1 + k)) + K(k)/2` for real `k` with `k² < 1`. -/
@[dlmf 19.6.E2]
theorem completeEllipticPi_neg_self {k : ℝ} (hk : k ^ 2 < 1) :
    completeEllipticPi (-k) k = π / (4 * (1 + k)) + completeEllipticK k / 2 := by
  have hk1 : -k < 1 := by nlinarith
  have hD : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := fun θ => by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  have hc1 : Continuous fun θ : ℝ => (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun θ => Or.inl (hD θ).ne'
  have hc2 : Continuous fun θ : ℝ => (1 - k * Real.sin θ ^ 2) /
      ((1 + k * Real.sin θ ^ 2) * √(1 - k ^ 2 * Real.sin θ ^ 2)) := by
    exact Continuous.div (by fun_prop) (by fun_prop) fun θ =>
      mul_ne_zero (one_add_mul_sin_sq_pos hk θ).ne' (Real.sqrt_pos.mpr (hD θ)).ne'
  rw [completeEllipticPi, show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_neg,
    incompleteEllipticPi_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk.le hk1,
        completeEllipticK_ofReal hk]
  have e : DLMF.Elliptic.Real.incompleteEllipticPiOfParameter (π / 2) (-k) (k ^ 2) =
      ∫ θ in (0 : ℝ)..(π / 2), ((1 / 2) * (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) +
        (1 / 2) * ((1 - k * Real.sin θ ^ 2) /
          ((1 + k * Real.sin θ ^ 2) * √(1 - k ^ 2 * Real.sin θ ^ 2)))) := by
    rw [DLMF.Elliptic.Real.incompleteEllipticPiOfParameter]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [DLMF.Elliptic.piIntegrand]
    rw [Real.rpow_neg (hD θ).le, ← Real.sqrt_eq_rpow]
    have := one_add_mul_sin_sq_pos hk θ
    have := Real.sqrt_pos.mpr (hD θ)
    rw [show 1 - -k * Real.sin θ ^ 2 = 1 + k * Real.sin θ ^ 2 by ring]
    field_simp
    ring
  rw [e, intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_mul_sin_sq_div_one_add_mul_sin_sq hk,
    ← DLMF.Elliptic.Real.completeEllipticKOfParameter]
  have h1k : (1 + (k : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr (by nlinarith)
  push_cast
  field_simp
  ring

/-- DLMF 19.6.13 (first relation): `Π(φ, 0, k) = F(φ, k)` for all complex `φ`, `k`. -/
@[dlmf 19.6.E13]
theorem incompleteEllipticPi_zero (φ k : ℂ) : incompleteEllipticPi φ 0 k =
    incompleteEllipticF φ k := by
  rw [incompleteEllipticPi_eq_primitive (δ := 1) one_pos (fun t _ => by simp),
      incompleteEllipticF]
  simp

/-- DLMF 19.6.3: `Π(α², 0) = π/(2√(1 - α²))` for real `α² < 1`, and `Π(0, k) = K(k)`. -/
@[dlmf 19.6.E3]
theorem completeEllipticPi_special {α2 : ℝ} (hα : α2 < 1) (k : ℂ) :
    completeEllipticPi α2 0 = π / (2 * Real.sqrt (1 - α2)) ∧ completeEllipticPi 0 k =
        completeEllipticK k := by
  constructor
  · rw [completeEllipticPi, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
      incompleteEllipticPi_eq_ofReal (m := 0) (by simp) zero_le_one hα,
      ← DLMF.Elliptic.Real.completeEllipticPiOfParameter,
          DLMF.Elliptic.Real.completeEllipticPiOfParameter_param_zero hα]
    push_cast; ring
  · rw [completeEllipticPi, incompleteEllipticPi_zero, completeEllipticK_eq_incompleteEllipticF]

/-- On real characteristics below one and real modulus with `k²<1`, the real part
of the complex complete integral is the real integral in parameter `k²`. -/
private lemma completeEllipticPi_re_ofReal {n k : ℝ} (hn : n < 1) (hk : k ^ 2 < 1) :
    (completeEllipticPi n k).re = DLMF.Elliptic.Real.completeEllipticPiOfParameter n (k ^ 2) := by
  rw [completeEllipticPi, show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticPi_eq_ofReal (m:=k ^ 2) (by push_cast; rfl) hk.le hn, ofReal_re]
  rfl

/-- DLMF 19.6.4: for real `k` with `k² < 1`, `Π(α², k) → +∞` as `α² → 1-`; for real
`α² < 1`, `Π(α², k) → +∞` as `k² → 1-` (`∞ · sign(1 - α²)`; the case `α² > 1` is in 19.6.6). -/
@[dlmf 19.6.E4]
theorem tendsto_completeEllipticPi {k α2 : ℝ} (hk : k ^ 2 < 1) (hα : α2 < 1) :
    Tendsto (fun a : ℝ => (completeEllipticPi a k).re) (𝓝[<] 1) atTop ∧
      Tendsto (fun k : ℝ => (completeEllipticPi α2 k).re) (𝓝[<] 1) atTop := by
  constructor
  · have hs : Tendsto (fun a : ℝ => 1 - a) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : Tendsto (fun a : ℝ => 1 - a) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        change a < 1 at ha
        exact sub_pos.mpr ha
    have hpow := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 2 : ℝ) < 0)).comp hs
    have hlim := hpow.const_mul_atTop (by positivity : (0 : ℝ) < π / 2)
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with a (ha : a < 1)
    rw [completeEllipticPi_re_ofReal ha hk]
    have hb := DLMF.Elliptic.Real.completeEllipticPiOfParameter_param_zero_le ha (sq_nonneg k) hk
    rw [DLMF.Elliptic.Real.completeEllipticPiOfParameter_param_zero ha] at hb
    convert hb using 1
    dsimp only [Function.comp_def]
    rw [show (-1 / 2 : ℝ)=-(1 / 2) by norm_num, Real.rpow_neg (by linarith : 0 ≤ 1 - a),
                                        ←Real.sqrt_eq_rpow]
    ring
  · let c : ℝ := min 1 ((1 - α2)⁻¹)
    have hc : 0 < c := lt_min zero_lt_one (inv_pos.mpr (sub_pos.mpr hα))
    have hlim := tendsto_norm_completeEllipticK_one.const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    rw [completeEllipticPi_re_ofReal hα hr2, completeEllipticK_ofReal hr2, Complex.norm_real,
      Real.norm_of_nonneg (DLMF.Elliptic.Real.completeEllipticKOfParameter_pos hr2).le]
    exact DLMF.Elliptic.Real.completeEllipticPiOfParameter_ge_min_mul_completeEllipticKOfParameter
        hα hr2

/-- DLMF 19.6.5: for real `1 < α²` and real `k` with `k² < 1`, the Cauchy principal
value satisfies `Π(α², k) = K(k) - Π(k²/α², k)`. -/
@[dlmf 19.6.E5]
theorem completeEllipticPi_of_one_lt {α2 k : ℝ} (hα : 1 < α2) (hk : k ^ 2 < 1) :
    completeEllipticPi α2 k = completeEllipticK k - completeEllipticPi (k ^ 2 / α2 : ℝ) k := by
  have hslit : 1 - (k : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have hω : k ^ 2 / α2 < 1 := (div_lt_one (by linarith : 0 < α2)).mpr (by linarith)
  have hP := completeEllipticPi_eq_symmetricEllipticRF_add_RJ hslit
    (show α2 ≠ 1 by linarith)
  have hQ := completeEllipticPi_eq_symmetricEllipticRF_add_RJ hslit hω.ne
  have H := symmetricEllipticRJ_complete_reciprocal_parameter hk hα
  have hK : completeEllipticK k = symmetricEllipticRF 0 (1 - (k : ℂ) ^ 2) 1 := by
    rw [completeEllipticK_eq_incompleteEllipticF,
      show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
      incompleteEllipticF_ofReal_eq_integral,
      ← symmetricEllipticRF_csc_sq_eq_integral (by positivity) le_rfl (k : ℂ)]
    norm_num [csc_sq_pi_div_two]
  push_cast at H
  rw [hP, hQ, hK]
  push_cast
  linear_combination (1 / 3 : ℂ) * H

/-- DLMF 19.6.6: for real `1 < α²` (Cauchy principal values), `Π(α², 0) = 0`;
for real `k` with `k² < 1`, `Π(α², k) → K(k) - E(k)/k'²` as `α² → 1+`; and for `1 < α²`,
`Π(α², k) → -∞` as `k² → 1-`. -/
@[dlmf 19.6.E6]
theorem completeEllipticPi_of_one_lt_special {α2 k : ℝ} (hα : 1 < α2) (hk : k ^ 2 < 1) :
    completeEllipticPi α2 0 = 0 ∧
      Tendsto (fun a : ℝ => completeEllipticPi a k) (𝓝[>] 1)
        (𝓝 (completeEllipticK k - completeEllipticE k / (1 - k ^ 2))) ∧
      Tendsto (fun k : ℝ => (completeEllipticPi α2 k).re) (𝓝[<] 1) atBot := by
  have hα0 : 0 < α2 := by linarith
  have hslit : 1 - (k : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  constructor
  · have H := completeEllipticPi_of_one_lt hα (k := 0) (by norm_num)
    norm_num only [zero_pow (by decide : 2 ≠ 0), zero_div, ofReal_zero] at H
    rw [(completeEllipticPi_special (α2 := 0) zero_lt_one 0).2, sub_self] at H
    exact H
  constructor
  · have hC := continuousAt_completeEllipticPi_characteristic hslit hk
    have hq : Tendsto (fun a : ℝ => k ^ 2 / a) (𝓝[>] 1) (𝓝 (k ^ 2)) := by
      have H : ContinuousAt (fun a : ℝ => k ^ 2 / a) 1 := by fun_prop (disch := norm_num)
      simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    have hvalue : completeEllipticPi (k ^ 2 : ℝ) k =
        completeEllipticE k / (1 - k ^ 2 : ℝ) := by
      simpa only [ofReal_pow, ofReal_sub, ofReal_one] using completeEllipticPi_sq_self hslit
    have H := (tendsto_const_nhds (x := completeEllipticK k)).sub (hC.tendsto.comp hq)
    rw [hvalue] at H
    simp only [ofReal_sub, ofReal_pow, ofReal_one] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (completeEllipticPi_of_one_lt ha hk).symm
  · have hKlim : Tendsto (fun k : ℝ => (completeEllipticK k).re) (𝓝[<] 1) atTop := by
      apply tendsto_norm_completeEllipticK_one.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
      have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
      rw [completeEllipticK_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk2.le,
        Complex.norm_real, Real.norm_of_nonneg
          (DLMF.Elliptic.Real.completeEllipticKOfParameter_pos hk2).le, ofReal_re]
    have H := (tendsto_atBot_add_const_right _ (π / 2)
      (tendsto_neg_atTop_atBot.comp hKlim)).const_mul_atBot (inv_pos.mpr hα0)
    refine tendsto_atBot_mono' _ ?_ H
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    have hn : k ^ 2 / α2 < 1 := (div_lt_one hα0).mpr (by linarith)
    have hP := ThirdKindBounds.completeEllipticPiOfParameter_ge_add (sq_nonneg k) hk2 hα
    have hE := ThirdKindBounds.completeEllipticEOfParameter_le_pi_div_two (sq_nonneg k) hk2
    change (completeEllipticPi α2 k).re ≤ α2⁻¹ * (-(completeEllipticK k).re + π / 2)
    rw [completeEllipticPi_of_one_lt hα hk2, sub_re,
      completeEllipticPi_re_ofReal hn hk2,
      completeEllipticK_eq_ofReal (m := k ^ 2) (by push_cast; rfl) hk2.le, ofReal_re]
    have HE := mul_le_mul_of_nonneg_left hE (inv_pos.mpr hα0).le
    simp only [one_div] at hP
    nlinarith

/-! ### §19.6(ii) `F(φ, k)` -/

/-- DLMF 19.6.7: `F(0, k) = 0`, `F(φ, 0) = φ` and `F(π/2, k) = K(k)` for all complex `φ`, `k`. -/
@[dlmf 19.6.E7]
theorem incompleteEllipticF_special (φ k : ℂ) :
    incompleteEllipticF 0 k = 0 ∧ incompleteEllipticF φ 0 = φ ∧ incompleteEllipticF (π / 2) k =
        completeEllipticK k := by
  refine ⟨by simp [incompleteEllipticF, primitive_eq_integral], by simp [incompleteEllipticF,
    primitive_eq_integral], (completeEllipticK_eq_incompleteEllipticF k).symm⟩

/-- For real `|φ| < π/2`, `F(φ, 1) = ∫₀^φ sec θ dθ = gd⁻¹(φ)` (DLMF 19.6.8, second equality, with
DLMF's definition 4.23.41 of `gd⁻¹`). -/
@[dlmf 19.6.E8]
theorem incompleteEllipticF_one_eq_integral_sec {φ : ℝ} (hφ : |φ| < π / 2) :
    incompleteEllipticF φ 1 = ((∫ θ in (0 : ℝ)..φ, (Real.cos θ)⁻¹ : ℝ) : ℂ) := by
  rw [incompleteEllipticF_eq_ofReal (m := 1) (by simp) le_rfl,
      DLMF.Elliptic.Real.incompleteEllipticFOfParameter]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hθ' : |θ| < π / 2 := by
    rcases le_total 0 φ with h | h
    · rw [uIcc_of_le h] at hθ
      rw [abs_lt] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
    · rw [uIcc_of_ge h] at hθ
      rw [abs_lt] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le θ],
    by linarith [le_abs_self θ]⟩
  rw [one_mul, ← Real.cos_sq', Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hc.le]

/-- DLMF 19.6.8: `F(φ, 1) = (sin φ) R_C(1, cos²φ) = gd⁻¹(φ) = arsinh(tan φ)` for
real `|φ| < π/2`. -/
@[dlmf 19.6.E8]
theorem incompleteEllipticF_one {φ : ℝ} (hφ : |φ| < π / 2) :
    incompleteEllipticF φ 1 = Real.sin φ * symmetricEllipticRC 1 ((Real.cos φ : ℂ) ^ 2) ∧
      incompleteEllipticF φ 1 = (Real.arsinh (Real.tan φ) : ℂ) := by
  have h2 : incompleteEllipticF φ 1 = (Real.arsinh (Real.tan φ) : ℂ) := by
    rw [incompleteEllipticF_one_eq_integral_sec hφ, integral_inv_cos_eq_arsinh_tan hφ]
  refine ⟨?_, h2⟩
  have hc := cos_pos_of_abs_lt_pi_div_two hφ
  set c := Real.cos φ
  have hl : 0 < c ^ 2 := by positivity
  have hx : ((1 + Real.tan φ ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
    apply ofReal_mem_slitPlane.2; positivity
  have hRC := Carlson.TwoVariable.carlsonRC_mul_of_pos hl hx one_mem_slitPlane
  have e1 : ((c ^ 2 : ℝ) : ℂ) * ((1 + Real.tan φ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, Real.tan_eq_sin_div_cos]
    have : c ^ 2 * (1 + (Real.sin φ / c) ^ 2) = 1 := by
      field_simp; linarith [Real.sin_sq_add_cos_sq φ]
    rw [this, ofReal_one]
  have e2 : ((c ^ 2 : ℝ) : ℂ) * 1 = (c : ℂ) ^ 2 := by push_cast; ring
  rw [e1, e2] at hRC
  have e3 : ((c ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hl.le,
      Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
  rw [symmetricEllipticRC_eq_carlsonRC one_mem_slitPlane (by
      rw [← ofReal_pow]; exact ofReal_mem_slitPlane.2 hl), hRC, e3, h2,
    Carlson.TwoVariable.arsinh_eq_mul_carlsonRC (Real.tan φ), Real.tan_eq_sin_div_cos]
  push_cast
  rw [show ((c : ℝ) : ℂ) = Complex.cos φ from Complex.ofReal_cos φ]
  ring

/-- DLMF 19.6.7: `F(π/2, 1) = ∞`, as `|F(φ, 1)| → ∞` for real `φ → π/2-`; and
`lim_{φ→0} F(φ, k)/φ = 1`. -/
@[dlmf 19.6.E7]
theorem incompleteEllipticF_limits (k : ℂ) :
    Tendsto (fun φ : ℝ => ‖incompleteEllipticF φ 1‖) (𝓝[<] (π / 2)) atTop ∧
      Tendsto (fun φ : ℂ => incompleteEllipticF φ k / φ) (𝓝[≠] 0) (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · have hA : Tendsto (fun φ : ℝ => Real.arsinh (Real.tan φ)) (𝓝[<] (π / 2)) atTop := by
      have hB : Tendsto Real.arsinh atTop atTop := by
        refine tendsto_atTop_atTop.2 fun b => ⟨Real.sinh b, fun x hx => ?_⟩
        rw [← Real.arsinh_sinh b]; exact Real.arsinh_le_arsinh.2 hx
      exact hB.comp Real.tendsto_tan_pi_div_two
    refine tendsto_atTop_mono' _ ?_ hA
    have hmem : Ioo (0 : ℝ) (π / 2) ∈ 𝓝[<] (π / 2) := Ioo_mem_nhdsLT (by positivity)
    filter_upwards [hmem] with φ hφ
    have habs : |φ| < π / 2 := by rw [abs_of_pos hφ.1]; exact hφ.2
    rw [(incompleteEllipticF_one habs).2, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  · have := Complex.tendsto_integral_mul_comp_mul_div
      (Complex.eventually_continuousAt_one_sub_mul_sin_sq_cpow (k ^ 2) (-(1 / 2)))
    simpa [incompleteEllipticF, primitive_eq_integral] using this

/-! ### §19.6(iii) `E(φ, k)` -/

/-- DLMF 19.6.9: `E(0, k) = 0`, `E(φ, 0) = φ`, `E(π/2, k) = E(k)` for all complex `φ`, `k`. -/
@[dlmf 19.6.E9]
theorem incompleteEllipticE_special (φ k : ℂ) :
    incompleteEllipticE 0 k = 0 ∧ incompleteEllipticE φ 0 = φ ∧ incompleteEllipticE (π / 2) k =
        completeEllipticE k :=
  ⟨by simp [incompleteEllipticE, primitive_eq_integral], by
        simp [incompleteEllipticE, primitive_eq_integral], rfl⟩

/-- DLMF 19.6.9: `E(φ, 1) = sin φ` for real `|φ| ≤ π/2` (for larger real `φ`, `E(φ, 1)` is
`∫₀^φ |cos θ| dθ ≠ sin φ`: the printed identity holds on DLMF's principal range); in particular
`E(π/2, 1) = 1`. -/
@[dlmf 19.6.E9]
theorem incompleteEllipticE_one {φ : ℝ} (hφ : |φ| ≤ π / 2) : incompleteEllipticE φ 1 =
    Real.sin φ := by
  rw [incompleteEllipticE_eq_ofReal (m := 1) (by simp) le_rfl,
      DLMF.Elliptic.Real.incompleteEllipticEOfParameter]
  have h : ∀ θ ∈ uIcc (0 : ℝ) φ, (1 - 1 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) = Real.cos θ := by
    intro θ hθ
    have hθ' : |θ| ≤ π / 2 := by
      rcases le_total 0 φ with h | h
      · rw [uIcc_of_le h] at hθ
        rw [abs_le] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
      · rw [uIcc_of_ge h] at hθ
        rw [abs_le] at hφ ⊢; constructor <;> linarith [hθ.1, hθ.2]
    rw [one_mul, ← Real.cos_sq', ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩)]
  rw [intervalIntegral.integral_congr h, integral_cos]
  simp

/-- DLMF 19.6.9: `E(π/2, 1) = 1`. -/
@[dlmf 19.6.E9]
theorem incompleteEllipticE_pi_div_two_one : incompleteEllipticE (π / 2) 1 = 1 := by
  have h := incompleteEllipticE_one (φ := π / 2) (by rw [abs_of_pos (by positivity)])
  rw [show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, h, Real.sin_pi_div_two,
    ofReal_one]

/-- DLMF 19.6.9 for complex amplitude: `E(φ, 1) = sin φ` when `|Re φ| < π/2`. -/
@[dlmf 19.6.E9]
theorem incompleteEllipticE_one_complex {φ : ℂ} (hφ : |φ.re| < π / 2) :
    incompleteEllipticE φ 1 = Complex.sin φ := by
  have hpt : ∀ t ∈ uIcc (0 : ℝ) 1,
      φ * (1 - (1 : ℂ) ^ 2 * Complex.sin (t * φ) ^ 2) ^ (1 / 2 : ℂ) = Complex.cos (t * φ) * φ := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hre : 0 < (Complex.cos (t * φ)).re := by
      rw [re_cos_eq_cos_mul_cosh]
      refine mul_pos (Real.cos_pos_of_mem_Ioo ?_) (Real.cosh_pos _)
      have : (t * φ : ℂ).re = t * φ.re := by simp
      rw [this]
      have h1 : |t * φ.re| ≤ |φ.re| := by
        rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      constructor <;> linarith [neg_abs_le (t * φ.re), le_abs_self (t * φ.re)]
    rw [one_pow, one_mul, ← Complex.cos_sq', show (1 / 2 : ℂ) = 2⁻¹ by norm_num,
      sq_cpow_two_inv hre, mul_comm]
  rw [incompleteEllipticE, primitive_eq_integral, intervalIntegral.integral_congr hpt]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.sin (s * φ)) (Complex.cos (t * φ) * φ) t := by
    intro t _
    have h : HasDerivAt (fun z : ℂ => Complex.sin (z * φ)) (Complex.cos (t * φ) * φ) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const φ).csin
    exact h.comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => Complex.cos (s * φ) * φ).intervalIntegrable _ _)]
  simp

/-- DLMF 19.6.10: `lim_{φ→0} E(φ, k)/φ = 1`. -/
@[dlmf 19.6.E10]
theorem tendsto_incompleteEllipticE_div (k : ℂ) :
    Tendsto (fun φ : ℂ => incompleteEllipticE φ k / φ) (𝓝[≠] 0) (𝓝 1) := by
  have := Complex.tendsto_integral_mul_comp_mul_div
      (Complex.eventually_continuousAt_one_sub_mul_sin_sq_cpow (k ^ 2) (1/2))
  simpa [incompleteEllipticE, primitive_eq_integral] using this

/-! ### §19.6(iv) `Π(φ, α², k)` -/

end DLMF.EllipticIntegrals
