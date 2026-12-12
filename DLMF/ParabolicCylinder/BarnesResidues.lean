/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.IntegralTools
import DLMF.ParabolicCylinder.Integrals.Representations
import DLMF.ParabolicCylinder.ContourTools
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.WronskiansAndConnections
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.Gamma.VerticalBounds
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Residue sums and Gamma bounds for the parabolic cylinder Barnes integrals

The residue sums, the Barnes integrand and its Gamma bounds, and the shift of the line of
integration across a single pole, used for the Barnes integrals DLMF 12.5.8–12.5.9.

## Main definitions

* `parabolicCylinderBarnesResidue`, `parabolicCylinderBarnesResidueSum`: the residues of the right
  pole family and their
  finite sum over the poles crossed by the line `Re t = c`.
* `CylinderBarnesContinuation.integrand`: the Barnes integrand `Γ(t) Γ(A - 2t) 2^t z^{2t}` with
  `A = a + 1/2`.

## Main results

* `CylinderBarnesContinuation.Gamma_bound_strip`: a uniform bound for `Γ` on a vertical strip
  `0 < c₁ ≤ Re w ≤ c₂`.

* `CylinderBarnesContinuation.shift_none`, `CylinderBarnesContinuation.shift_one`: moving the
  line across no pole or across a single pole.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- Residue at the right-pole family t=(A+n)/2; the minus one half Jacobian is retained. -/
@[expose]
def parabolicCylinderBarnesResidue (second : Bool) (a z : ℂ) (n : ℕ) : ℂ :=
  let A:=if second then 1/2-a else a+1/2; let r:=(A+n)/2;
      (-1)^(n+1)/(2*(n.factorial:ℂ))*Gamma r*2^r*z^(A+n)*(if second then cos (π*r) else 1)

/-- The finite set of right-family poles crossed by replacing a separating contour with the vertical
line Re t=c. -/
@[expose]
def parabolicCylinderBarnesResidueSum (second : Bool) (a z : ℂ) (c : ℝ) : ℂ :=
  let A:=if second then 1/2-a else a+1/2; ∑ n ∈ Finset.range ((⌈2*c-A.re⌉:ℤ).toNat),
      parabolicCylinderBarnesResidue second a z n

/-- Uniform vertical bounds for `Γ` on a strip `|Re w| ≤ X`: with the factor `|sin(π Re w)|`
for all heights, and without it for `|Im w| ≥ 1`. -/
theorem CylinderBarnesContinuation.Gamma_bound (X : ℝ) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ ∀ x ∈ Icc (-X) X, ∀ y : ℝ,
      ‖Gamma (x + I*y)‖ * |Real.sin (π*x)| ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2) ∧
      (1 ≤ |y| → ‖Gamma (x + I*y)‖ ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2)) := by
  obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le (X+1)
  set C0 : ℝ := max C 0
  refine ⟨4*π*C0, K, by positivity, fun x hx y => ?_⟩
  set E : ℝ := Real.exp (π*|y|/2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (π*|y|) = E*E := by rw [hE, ← Real.exp_add]; ring_nf
  have hEi : Real.exp (-(π*|y|)/2) = E⁻¹ := by rw [hE, ← Real.exp_neg]; ring_nf
  have hP : 0 ≤ (1+|y|)^K := by positivity
  have h1 : ‖(Gamma (1 - (x + I*y)))⁻¹‖ ≤ C0 * (1+|y|)^K * E := by
    have := hC (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
    rw [show ((1-x:ℝ):ℂ) + I*((-y:ℝ):ℂ) = 1 - (x + I*y) by push_cast; ring, abs_neg] at this
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  have h2 := (Complex.BarnesResidue.norm_Gamma_mul_sin_le (x + I*y)).trans
      (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  have hw : (π:ℂ)*(x + I*y) = ((π*x:ℝ):ℂ) + ((π*y:ℝ):ℂ)*I := by push_cast; ring
  rw [hw] at h2
  have hcosh : E*E/2 ≤ Real.cosh (π*y) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq, ← hE2]
    have := Real.exp_pos (-(π*|y|)); linarith
  have hG0 := norm_nonneg (Gamma (x + I*y))
  constructor
  · have hs := Complex.BarnesResidue.abs_sin_mul_cosh_le_norm_sin (π*x) (π*y)
    have h3 : ‖Gamma (x + I*y)‖ * |Real.sin (π*x)| * (E*E/2) ≤ π * (C0 * (1+|y|)^K * E) := by
      refine le_trans ?_ h2
      rw [mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_left hcosh (abs_nonneg _)).trans hs
    rw [hEi]
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have e : π * (C0 * (1+|y|)^K * E) / (E*E/2) = 2*(π*C0*(1+|y|)^K*E⁻¹) := by field_simp
    have : 0 ≤ π*C0*(1+|y|)^K*E⁻¹ := by positivity
    rw [e]; linarith
  · intro hy
    have hs := Complex.BarnesResidue.abs_sinh_le_norm_sin (π*x) (π*y)
    have hsinh : E*E/4 ≤ |Real.sinh (π*y)| := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq, ← hE2]
      have hu : π ≤ π*|y| := by nlinarith [Real.pi_pos]
      have h4 := Real.add_one_le_exp (π*|y|)
      have h5 : Real.exp (-(π*|y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      nlinarith [Real.pi_gt_three]
    have h3 : ‖Gamma (x + I*y)‖ * (E*E/4) ≤ π * (C0 * (1+|y|)^K * E) := by
      refine le_trans ?_ h2
      gcongr
      exact hsinh.trans hs
    rw [hEi]
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans (le_of_eq ?_)
    field_simp

/-- Vertical bound for `Γ` on a line `Re w = x` missing the poles. -/
theorem CylinderBarnesContinuation.Gamma_bound_point {x : ℝ} (hx : ∀ n : ℕ, x ≠ -n) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖Gamma (x + I*y)‖ ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2) := by
  by_cases hx0 : 0 < x
  · obtain ⟨C, K, h⟩ := DLMF.Gamma.exists_norm_Gamma_le hx0
    exact ⟨C, K, (norm_nonneg _).trans (by simpa using h 0), h⟩
  · push Not at hx0
    have hs := Complex.BarnesResidue.real_sin_ne_zero hx0 hx
    have hs0 : 0 < |Real.sin (π*x)| := abs_pos.mpr hs
    obtain ⟨C, K, hC0, h⟩ := CylinderBarnesContinuation.Gamma_bound |x|
    refine ⟨C / |Real.sin (π*x)|, K, by positivity, fun y => ?_⟩
    have := (h x ⟨neg_abs_le x, le_abs_self x⟩ y).1
    rw [← le_div_iff₀ hs0] at this
    refine this.trans (le_of_eq ?_)
    field_simp

/-- `|Γ(x+iy)| ≤ Γ(x)/Γ(x') |Γ(x'+iy)|` for `0 < x ≤ x'`. -/
theorem CylinderBarnesContinuation.norm_Gamma_le_ratio {x x' : ℝ} (hx : 0 < x)
    (hxx : x ≤ x') (y : ℝ) :
    ‖Gamma (x + I*y)‖ ≤ Real.Gamma x / Real.Gamma x' * ‖Gamma (x' + I*y)‖ := by
  have hx' : 0 < x' := hx.trans_le hxx
  have h1 := DLMF.Gamma.norm_Gamma_sq_eq hx y
  have h2 := DLMF.Gamma.norm_Gamma_sq_eq hx' y
  have hP := DLMF.Gamma.gammaVertProd_anti hx hxx y
  have hP1 := DLMF.Gamma.one_le_gammaVertProd x' y
  have hG' := Real.Gamma_pos_of_pos hx'
  have hG := Real.Gamma_pos_of_pos hx
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, h1, h2]
  calc Real.Gamma x ^ 2 / DLMF.Gamma.gammaVertProd x y
      ≤ Real.Gamma x ^ 2 / DLMF.Gamma.gammaVertProd x' y :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hP
    _ = _ := by field_simp

/-- Uniform vertical bound for `Γ` on a strip `0 < c₁ ≤ Re w ≤ c₂`. -/
theorem CylinderBarnesContinuation.Gamma_bound_strip {c₁ c₂ : ℝ} (hc : 0 < c₁) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧ ∀ x ∈ Icc c₁ c₂, ∀ y : ℝ,
      ‖Gamma (x + I*y)‖ ≤ C * (1+|y|)^K * Real.exp (-(π*|y|)/2) := by
  by_cases h12 : c₁ ≤ c₂
  · have hc2 : 0 < c₂ := hc.trans_le h12
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn
      (f := Real.Gamma) (fun x hx => (Real.differentiableAt_Gamma (fun m h => by
        have : (0:ℝ) < x := hc.trans_le hx.1
        linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])).continuousAt.continuousWithinAt)
    obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_Gamma_le hc2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
    have hG2 := Real.Gamma_pos_of_pos hc2
    refine ⟨|G| / Real.Gamma c₂ * C, K, by positivity, fun x hx y => ?_⟩
    refine (CylinderBarnesContinuation.norm_Gamma_le_ratio (hc.trans_le hx.1) hx.2 y).trans ?_
    have hGx : Real.Gamma x ≤ |G| := by
      have := hG x hx; rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    calc Real.Gamma x / Real.Gamma c₂ * ‖Gamma (c₂ + I*y)‖
        ≤ |G| / Real.Gamma c₂ * (C * (1+|y|)^K * Real.exp (-(π*|y|)/2)) := by
          gcongr
          exact hC y
      _ = _ := by ring
  · exact ⟨0, 0, le_rfl, fun x hx => absurd (hx.1.trans hx.2) h12⟩

/-- The Barnes integrand `Γ(t) Γ(A-2t) 2^t z^{2t}` of DLMF 12.5.8 with `A = a + 1/2`. -/
@[expose]
def CylinderBarnesContinuation.integrand (A z t : ℂ) : ℂ := Gamma t *
    Gamma (A - 2*t) * 2^t * z^(2*t)

/-- The Barnes integrand with `A = 1/2 + a` on the line `ℜt = c` is the integrand of DLMF 12.5.8. -/
theorem CylinderBarnesContinuation.integrand_eq_barnesIntegrand (a z : ℂ) (c y : ℝ) :
    CylinderBarnesContinuation.integrand (1/2+1*a) z (c + y*I) =
    CylinderIntegrals.barnesIntegrand a z c y := by
  unfold CylinderBarnesContinuation.integrand CylinderIntegrals.barnesIntegrand; ring_nf

/-- Pointwise bound for the Barnes integrand from vertical bounds of the two Gamma factors. -/
theorem CylinderBarnesContinuation.norm_integrand_le {A z : ℂ} (hz : z ≠ 0) (x y : ℝ)
    {C1 C2 : ℝ} {K1 K2 : ℕ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (g1 : ‖Gamma (x + I*y)‖ ≤ C1 * (1+|y|)^K1 * Real.exp (-(π*|y|)/2))
    (g2 : ‖Gamma ((A.re - 2*x : ℝ) + I*(A.im - 2*y : ℝ))‖ ≤
      C2 * (1+|A.im - 2*y|)^K2 * Real.exp (-(π*|A.im - 2*y|)/2)) :
    ‖CylinderBarnesContinuation.integrand A z (x + y*I)‖ ≤ C1 * C2 * (2*(1+|A.im|))^K2 *
        Real.exp (π*|A.im|/2) *
      (2:ℝ)^x * ‖z‖^(2*x) * ((1+|y|)^(K1+K2) * Real.exp (-((3*π/2 - 2*|arg z|)*|y|))) := by
  have e1 : (x:ℂ)+y*I = x + I*y := by ring
  have e2 : A-2*((x:ℂ)+y*I) = ((A.re - 2*x : ℝ) : ℂ) + I*((A.im - 2*y : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hp : (1 + |A.im - 2*y|)^K2 ≤ (2*(1+|A.im|))^K2 * (1+|y|)^K2 := by
    rw [← mul_pow]; gcongr
    have := abs_sub (A.im) (2*y); rw [abs_mul, abs_two] at this
    nlinarith [abs_nonneg A.im, abs_nonneg y]
  have he : Real.exp (-(π * |A.im - 2*y|) / 2) ≤ Real.exp (π*|A.im|/2) * Real.exp (-(π*|y|)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := abs_sub_abs_le_abs_sub (2*y) (A.im)
    rw [abs_mul, abs_two, abs_sub_comm] at this
    nlinarith [Real.pi_pos]
  have h2t : ‖(2:ℂ)^((x:ℂ)+y*I)‖ = (2:ℝ)^x := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_cast, norm_cpow_eq_rpow_re_of_pos (by norm_num)]; simp
  have hz2 := CylinderIntegrals.norm_cpow_two_mul_le hz x y
  unfold CylinderBarnesContinuation.integrand
  rw [norm_mul, norm_mul, norm_mul, h2t, e2]
  rw [e1] at hz2 ⊢
  rw [← e1] at g1 hz2 ⊢
  calc ‖Gamma ((x:ℂ)+y*I)‖ * ‖Gamma (((A.re - 2*x : ℝ) : ℂ) + I*((A.im - 2*y : ℝ) : ℂ))‖ *
        (2:ℝ)^x * ‖z^(2*((x:ℂ)+y*I))‖
      ≤ (C1 * (1 + |y|)^K1 * Real.exp (-(π*|y|)/2)) *
          (C2 * ((2*(1+|A.im|))^K2 * (1+|y|)^K2) * (Real.exp (π*|A.im|/2) * Real.exp (-(π*|y|)))) *
          (2:ℝ)^x * (‖z‖^(2*x) * Real.exp (2*|arg z| *|y|)) := by
        gcongr
        exact g2.trans (by gcongr)
    _ = C1 * C2 * (2*(1+|A.im|))^K2 * Real.exp (π*|A.im|/2) * (2:ℝ)^x * ‖z‖^(2*x) *
          ((1+|y|)^(K1+K2) *
          (Real.exp (-(π*|y|)/2) * Real.exp (-(π*|y|)) * Real.exp (2*|arg z| *|y|))) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (CylinderBarnesContinuation.integrand A z) t`. -/
theorem CylinderBarnesContinuation.integrand_differentiableAt {A z t : ℂ} (hz : z ≠ 0)
    (ht : 0 < t.re)
    (hA : ∀ m : ℕ, A - 2*t ≠ -m) : DifferentiableAt ℂ
        (CylinderBarnesContinuation.integrand A z) t := by
  have ht' : ∀ m : ℕ, t ≠ -m := fun m h => by
    rw [h] at ht; simp at ht; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  unfold CylinderBarnesContinuation.integrand
  refine (((differentiableAt_Gamma t ht').mul ((differentiableAt_Gamma _ hA).comp t
    (by fun_prop))).mul (differentiableAt_id.const_cpow (Or.inl two_ne_zero))).mul
    ((differentiableAt_id.const_mul 2).const_cpow (Or.inl hz))

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (fun A => CylinderBarnesContinuation.integrand A z t) A`. -/
theorem CylinderBarnesContinuation.integrand_differentiableAt_param {A z t : ℂ}
    (hA : ∀ m : ℕ, A - 2*t ≠ -m) :
    DifferentiableAt ℂ (fun A => CylinderBarnesContinuation.integrand A z t) A := by
  unfold CylinderBarnesContinuation.integrand
  exact (((differentiableAt_const _).mul ((differentiableAt_Gamma _ hA).comp A
    (by fun_prop))).mul (differentiableAt_const _)).mul (differentiableAt_const _)

/-- If `2x ≠ ℜA + n` for all `n`, the points `x + iy` are not poles of `Γ(A - 2t)`. -/
theorem CylinderBarnesContinuation.ne_pole {A : ℂ} {x : ℝ} (hav : ∀ n : ℕ, 2*x ≠ A.re + n) (y : ℝ) :
    ∀ m : ℕ, A - 2*((x:ℂ)+y*I) ≠ -m := fun m h => by
  have := congrArg re h; simp at this; exact hav m (by linarith)

/-- Continuity of the indicated function:
`Continuous fun y : ℝ => CylinderBarnesContinuation.integrand A z (c + y*I)`. -/
theorem CylinderBarnesContinuation.continuous_integrand {A z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c)
    (hav : ∀ n : ℕ, 2*c ≠ A.re + n) : Continuous fun y : ℝ =>
        CylinderBarnesContinuation.integrand A z (c + y*I) :=
  continuous_iff_continuousAt.mpr fun y => by
    have h := (CylinderBarnesContinuation.integrand_differentiableAt hz (by simp [hc])
        (CylinderBarnesContinuation.ne_pole hav y)).continuousAt
    exact h.comp (f := fun y : ℝ => (c:ℂ) + y*I) (by fun_prop)

/-- The Barnes integrand is integrable on every line `Re t = c > 0` missing the poles. -/
theorem CylinderBarnesContinuation.integrable_integrand {A z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c : ℝ} (hc : 0 < c)
    (hav : ∀ n : ℕ, 2*c ≠ A.re + n) : Integrable fun y : ℝ =>
        CylinderBarnesContinuation.integrand A z (c + y*I) := by
  obtain ⟨C1, K1, h1⟩ := DLMF.Gamma.exists_norm_Gamma_le hc
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (by simpa using h1 0)
  obtain ⟨C2, K2, hC2, h2⟩ := CylinderBarnesContinuation.Gamma_bound_point (x := A.re - 2*c)
    (fun n h => hav n (by linarith))
  refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (c := 3*π/2 - 2*|arg z|)
    (by linarith) (K1+K2)).const_mul _).mono'
        (CylinderBarnesContinuation.continuous_integrand hz0 hc hav).aestronglyMeasurable
    (Eventually.of_forall fun y =>
        CylinderBarnesContinuation.norm_integrand_le hz0 c y hC1 hC2 (h1 y) (h2 _))

/-- `‖z‖^{2x} ≤ ‖z‖^{2c₁} + ‖z‖^{2c₂}` on `[c₁, c₂]`. -/
theorem CylinderBarnesContinuation.rpow_le {r : ℝ} (hr : 0 < r) {c₁ c₂ x : ℝ} (hx : x ∈ Icc c₁ c₂) :
    r^(2*x) ≤ r^(2*c₁) + r^(2*c₂) := by
  rcases le_total 1 r with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_le h1 (show 2*x ≤ 2*c₂ by linarith [hx.2])
    linarith [Real.rpow_nonneg hr.le (2*c₁)]
  · have := Real.rpow_le_rpow_of_exponent_ge hr h1 (show 2*c₁ ≤ 2*x by linarith [hx.1])
    linarith [Real.rpow_nonneg hr.le (2*c₂)]

open scoped Interval in
/-- Horizontal cross-sections of the Barnes integrand vanish at `±i∞`. -/
theorem CylinderBarnesContinuation.integrand_horizontal {A z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c₁ c₂ : ℝ}
    (hc : 0 < c₁) (h12 : c₁ ≤ c₂) :
    Tendsto (fun T : ℝ => ∫ x in c₁..c₂,
        CylinderBarnesContinuation.integrand A z (x + T*I)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => ∫ x in c₁..c₂, CylinderBarnesContinuation.integrand A z (x + T*I))
        atBot (𝓝 0) := by
  obtain ⟨C1, K1, hC1, h1⟩ := CylinderBarnesContinuation.Gamma_bound_strip (c₂ := c₂) hc
  obtain ⟨C2, K2, hC2, h2⟩ := CylinderBarnesContinuation.Gamma_bound (|A.re| + 2*c₂)
  set b : ℝ := 3*π/2 - 2*|arg z|
  have hb : 0 < b := by simp only [b]; linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set M : ℝ := C1 * C2 * (2*(1+|A.im|))^K2 * Real.exp (π*|A.im|/2) * (2:ℝ)^c₂ *
    (‖z‖^(2*c₁) + ‖z‖^(2*c₂))
  have hM : 0 ≤ M := by positivity
  have key : ∀ T : ℝ, 1 ≤ |A.im - 2*T| → ‖∫ x in c₁..c₂,
      CylinderBarnesContinuation.integrand A z (x + T*I)‖ ≤
      (c₂ - c₁) * (M * ((1 + |T|) ^ (K1+K2) * Real.exp (-(b * |T|)))) := by
    intro T hT
    have hpt : ∀ x ∈ Ι c₁ c₂, ‖CylinderBarnesContinuation.integrand A z (x + T*I)‖ ≤
        M * ((1 + |T|) ^ (K1+K2) * Real.exp (-(b * |T|))) := by
      intro x hx
      rw [uIoc_of_le h12] at hx
      have hxI : x ∈ Icc c₁ c₂ := ⟨hx.1.le, hx.2⟩
      have hX : A.re - 2*x ∈ Icc (-(|A.re| + 2*c₂)) (|A.re| + 2*c₂) := by
        constructor <;> linarith [abs_le.mp (le_refl |A.re|), le_abs_self A.re, neg_abs_le A.re,
          hxI.1, hxI.2]
      refine (CylinderBarnesContinuation.norm_integrand_le hz0 x T hC1 hC2 (h1 x hxI T)
          ((h2 _ hX _).2 hT)).trans ?_
      have h2x : (2:ℝ)^x ≤ (2:ℝ)^c₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxI.2
      have hzx := CylinderBarnesContinuation.rpow_le hzn hxI
      simp only [M, b]
      gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr h12)] at this
    linarith
  have hlim := Complex.BarnesResidue.tendsto_one_add_pow_mul_exp_neg hb (K1+K2)
  have l1 := ((hlim.comp tendsto_abs_atTop_atTop).const_mul M).const_mul (c₂ - c₁)
  have l2 := ((hlim.comp tendsto_abs_atBot_atTop).const_mul M).const_mul (c₂ - c₁)
  simp only [mul_zero] at l1 l2
  constructor
  · refine squeeze_zero_norm' ?_ l1
    filter_upwards [eventually_ge_atTop (|A.im| + 1)] with T hT
    exact key T (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [le_abs_self A.im, abs_nonneg A.im])]
      linarith [le_abs_self A.im, abs_nonneg A.im])
  · refine squeeze_zero_norm' ?_ l2
    filter_upwards [eventually_le_atBot (-(|A.im| + 1))] with T hT
    exact key T (by
      rw [abs_of_nonneg (by linarith [neg_abs_le A.im, abs_nonneg A.im])]
      linarith [neg_abs_le A.im, abs_nonneg A.im])

/-- Shifting the Barnes line when no pole `t = (A+n)/2` lies in the closed strip. -/
theorem CylinderBarnesContinuation.shift_none {A z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c₁ c₂ : ℝ}
    (hc : 0 < c₁) (h12 : c₁ < c₂) (hno : ∀ n : ℕ, (A.re + n)/2 ∉ Icc c₁ c₂) :
    (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₂ + y*I)) = ∫ y : ℝ,
        CylinderBarnesContinuation.integrand A z (c₁ + y*I) := by
  have hav : ∀ c ∈ Icc c₁ c₂, ∀ n : ℕ, 2*c ≠ A.re + n := fun c hcI n h =>
    hno n (by rw [show (A.re + n)/2 = c by linarith]; exact hcI)
  obtain ⟨ht, hb⟩ := CylinderBarnesContinuation.integrand_horizontal (A := A) hz0 hz hc h12.le
  refine Complex.BarnesResidue.vertical_shift_of_differentiableOn h12 (fun t htS => ?_)
    (CylinderBarnesContinuation.integrable_integrand hz0 hz hc (hav c₁ ⟨le_rfl, h12.le⟩))
    (CylinderBarnesContinuation.integrable_integrand hz0 hz (hc.trans h12)
        (hav c₂ ⟨h12.le, le_rfl⟩)) ht hb
  have htS' : t.re ∈ Icc c₁ c₂ := htS
  refine (CylinderBarnesContinuation.integrand_differentiableAt hz0 (hc.trans_le htS'.1) fun m h =>
      ?_).differentiableWithinAt
  have := congrArg re h; simp at this
  exact hno m (by rw [show (A.re + m)/2 = t.re by linarith]; exact htS')

/-- The residue of the Barnes integrand at `t = (A+n)/2` (with the `-1/2` Jacobian). -/
@[expose]
def CylinderBarnesContinuation.residue (A z : ℂ) (n : ℕ) : ℂ :=
  (-1)^(n+1)/(2*(n.factorial:ℂ)) * Gamma ((A+n)/2) * 2^((A+n)/2) * z^(A+n)

/-- The removable-singularity form `(t - (A+n)/2) F(t)`. -/
@[expose]
def CylinderBarnesContinuation.removableIntegrand (A z : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  -(1/2) * Gamma t * Gamma (A - 2*t + n + 1) / (∏ j ∈ Finset.range n, (A - 2*t + j)) *
    2^t * z^(2*t)

/-- The removable integrand at the pole `t = (A + n)/2` takes the residue value. -/
theorem CylinderBarnesContinuation.removableIntegrand_pole (A z : ℂ) (n : ℕ) :
    CylinderBarnesContinuation.removableIntegrand A z n ((A+n)/2) =
    CylinderBarnesContinuation.residue A z n := by
  unfold CylinderBarnesContinuation.removableIntegrand CylinderBarnesContinuation.residue
  have h1 : A - 2*((A+n)/2) + n + 1 = 1 := by ring
  have h2 : ∏ j ∈ Finset.range n, (A - 2*((A+n)/2) + j) = (-1)^n * n.factorial := by
    rw [← Complex.BarnesResidue.prod_sub_nat]; exact Finset.prod_congr rfl fun j _ => by ring
  have h3 : (2:ℂ)*((A+n)/2) = A + n := by ring
  rw [h1, h2, h3, Gamma_one]
  have hinv : ((-1:ℂ)^n)⁻¹ = (-1)^n := by rw [← inv_pow, inv_neg, inv_one]
  rw [show -(1/2:ℂ) * Gamma ((A+n)/2) * 1 / ((-1)^n * (n.factorial:ℂ)) =
    -(1/2) * Gamma ((A+n)/2) * ((-1)^n)⁻¹ *
        (n.factorial:ℂ)⁻¹ by rw [div_eq_mul_inv, mul_inv]; ring, hinv]
  ring

/-- `φ(t)/(t - p) = F(t)` away from the pole `p = (A+n)/2` and from the poles of index `< n`. -/
theorem CylinderBarnesContinuation.removableIntegrand_div {A z t : ℂ} {n : ℕ} (ht : t ≠ (A+n)/2)
    (hj : ∀ j : ℕ, j < n → A - 2*t + j ≠ 0) :
    CylinderBarnesContinuation.removableIntegrand A z n t / (t - (A+n)/2) =
        CylinderBarnesContinuation.integrand A z t := by
  have hn : A - 2*t + n ≠ 0 := fun h => ht (by linear_combination -h/2)
  have hall : ∀ j : ℕ, j ≤ n → A - 2*t + j ≠ 0 := fun j hjn => by
    rcases lt_or_eq_of_le hjn with h | rfl
    · exact hj j h
    · exact hn
  have hG := Complex.BarnesResidue.Gamma_add_nat_succ (A - 2*t) n hall
  rw [Finset.prod_range_succ] at hG
  have hP : ∏ j ∈ Finset.range n, (A - 2*t + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj' => hj j (Finset.mem_range.mp hj')
  have hd : t - (A+n)/2 ≠ 0 := sub_ne_zero.mpr ht
  unfold CylinderBarnesContinuation.removableIntegrand CylinderBarnesContinuation.integrand
  rw [hG, show A - 2*t + (n:ℂ) = -2*(t - (A+n)/2) by ring]
  have hd' : 2*t - (A+n) ≠ 0 := fun h => hd (by linear_combination h/2)
  field_simp

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (CylinderBarnesContinuation.removableIntegrand A z n) t`. -/
theorem CylinderBarnesContinuation.removableIntegrand_differentiableAt {A z t : ℂ} {n : ℕ}
    (hz : z ≠ 0) (ht : 0 < t.re)
    (hA : ∀ m : ℕ, A - 2*t + n + 1 ≠ -m) (hj : ∀ j : ℕ, j < n → A - 2*t + j ≠ 0) :
    DifferentiableAt ℂ (CylinderBarnesContinuation.removableIntegrand A z n) t := by
  have ht' : ∀ m : ℕ, t ≠ -m := fun m h => by
    rw [h] at ht; simp at ht; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have hP : ∏ j ∈ Finset.range n, (A - 2*t + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj' => hj j (Finset.mem_range.mp hj')
  unfold CylinderBarnesContinuation.removableIntegrand
  refine ((((((differentiableAt_const _).mul (differentiableAt_Gamma t ht')).mul
    ((differentiableAt_Gamma _ hA).comp t (by fun_prop))).div
    (by fun_prop) hP)).mul
    (differentiableAt_id.const_cpow (Or.inl two_ne_zero))).mul
    ((differentiableAt_id.const_mul 2).const_cpow (Or.inl hz))

/-- Shifting the Barnes line across exactly one pole `t = (A+n)/2`. -/
theorem CylinderBarnesContinuation.shift_one {A z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c₁ c₂ : ℝ}
    (hc : 0 < c₁) {n : ℕ} (hn₁ : c₁ < (A.re + n)/2) (hn₂ : (A.re + n)/2 < c₂)
    (hno : ∀ m : ℕ, m ≠ n → (A.re + m)/2 ∉ Icc c₁ c₂) :
    (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₂ + y*I)) -
        (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₁ + y*I)) =
      2*π*CylinderBarnesContinuation.residue A z n := by
  have h12 : c₁ < c₂ := hn₁.trans hn₂
  set p : ℂ := (A+n)/2 with hp
  have hpre : p.re = (A.re + n)/2 := by simp [hp]
  have hpim : p.im = A.im/2 := by simp [hp]
  -- poles of index `≠ n` are off the strip
  have hj : ∀ t : ℂ, t.re ∈ Icc c₁ c₂ → ∀ j : ℕ, j < n → A - 2*t + j ≠ 0 := by
    intro t htS j hjn h
    have := congrArg re h; simp at this
    exact hno j hjn.ne (by rw [show (A.re + j)/2 = t.re by linarith]; exact htS)
  have hdiv : ∀ t : ℂ, t.re ∈ Icc c₁ c₂ → t ≠ p →
      CylinderBarnesContinuation.removableIntegrand A z n t / (t - p) =
      CylinderBarnesContinuation.integrand A z t :=
    fun t htS htp => CylinderBarnesContinuation.removableIntegrand_div htp (hj t htS)
  have hav : ∀ c ∈ Icc c₁ c₂, c ≠ (A.re + n)/2 → ∀ m : ℕ, 2*c ≠ A.re + m := by
    intro c hcI hcn m h
    by_cases hm : m = n
    · subst hm; exact hcn (by linarith)
    · exact hno m hm (by rw [show (A.re + m)/2 = c by linarith]; exact hcI)
  have hline : ∀ c ∈ Icc c₁ c₂, c ≠ (A.re + n)/2 →
      (fun y : ℝ => CylinderBarnesContinuation.removableIntegrand A z n (c + y*I) / (c + y*I - p)) =
        fun y : ℝ => CylinderBarnesContinuation.integrand A z (c + y*I) := by
    intro c hcI hcn
    funext y
    exact hdiv _ (by simpa using hcI) (fun h => hcn (by
      have := congrArg re h; simp at this; rw [this, hpre]))
  have h1I : c₁ ∈ Icc c₁ c₂ := ⟨le_rfl, h12.le⟩
  have h2I : c₂ ∈ Icc c₁ c₂ := ⟨h12.le, le_rfl⟩
  have hn1 : c₁ ≠ (A.re + n)/2 := hn₁.ne
  have hn2 : c₂ ≠ (A.re + n)/2 := hn₂.ne'
  obtain ⟨ht, hb⟩ := CylinderBarnesContinuation.integrand_horizontal (A := A) hz0 hz hc h12.le
  have hH : ∀ T : ℝ, T ≠ A.im/2 →
      (∫ x in c₁..c₂, CylinderBarnesContinuation.removableIntegrand A z n (x + T*I) /
      (x + T*I - p)) =
      ∫ x in c₁..c₂, CylinderBarnesContinuation.integrand A z (x + T*I) := by
    intro T hT
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h12.le] at hx
    exact hdiv _ (by simpa using hx) (fun h => hT (by
      have := congrArg im h; simp at this; rw [this, hpim]))
  have hΦ : DifferentiableOn ℂ (CylinderBarnesContinuation.removableIntegrand A z n)
      (re ⁻¹' Icc c₁ c₂) := by
    intro t htS
    have htS' : t.re ∈ Icc c₁ c₂ := htS
    refine (CylinderBarnesContinuation.removableIntegrand_differentiableAt hz0 (hc.trans_le htS'.1)
        (fun m h => ?_)
      (hj t htS')).differentiableWithinAt
    have := congrArg re h; simp at this
    exact hno (n+1+m) (by omega) (by
      rw [show (A.re + ((n+1+m : ℕ) : ℝ))/2 = t.re by push_cast; linarith]; exact htS')
  have key := Complex.BarnesResidue.vertical_shift (p := p)
    (by rw [hpre]; exact hn₁) (by rw [hpre]; exact hn₂) hΦ
    (by rw [hline c₁ h1I hn1];
        exact CylinderBarnesContinuation.integrable_integrand hz0 hz hc (hav c₁ h1I hn1))
    (by rw [hline c₂ h2I hn2];
        exact CylinderBarnesContinuation.integrable_integrand hz0 hz (hc.trans h12)
          (hav c₂ h2I hn2))
    (ht.congr' (by
      filter_upwards [eventually_gt_atTop (A.im/2)] with T hT
      exact (hH T hT.ne').symm))
    (hb.congr' (by
      filter_upwards [eventually_lt_atBot (A.im/2)] with T hT
      exact (hH T hT.ne).symm))
  rw [hline c₁ h1I hn1, hline c₂ h2I hn2, hp,
      CylinderBarnesContinuation.removableIntegrand_pole] at key
  exact key

/-- The number of poles `t = (A+n)/2` to the left of the line `Re t = c`. -/
@[expose]
def CylinderBarnesContinuation.poleCount (A : ℂ) (c : ℝ) : ℕ := (⌈2*c - A.re⌉).toNat

/-- `n` is below the number of poles of `Γ(A - 2t)` to the left of `ℜt = c` iff `(ℜA + n)/2 < c`. -/
theorem CylinderBarnesContinuation.lt_poleCount {A : ℂ} {c : ℝ} {n : ℕ} : n <
    CylinderBarnesContinuation.poleCount A c ↔ (A.re + n)/2 < c := by
  unfold CylinderBarnesContinuation.poleCount
  rw [Int.lt_toNat, Int.lt_ceil]
  push_cast
  constructor <;> intro h <;> linarith

/-- The number of poles to the left of `ℜt = c` is monotone in `c`. -/
theorem CylinderBarnesContinuation.poleCount_mono {A : ℂ} {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    CylinderBarnesContinuation.poleCount A c₁ ≤ CylinderBarnesContinuation.poleCount A c₂ := by
  unfold CylinderBarnesContinuation.poleCount
  exact Int.toNat_le_toNat (Int.ceil_mono (by linarith))

end DLMF.Confluent
