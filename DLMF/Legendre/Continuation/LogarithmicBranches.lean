/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.IntegralRepresentations.Exterior
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMF.Legendre.Toroidal
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Hypergeometric.ParameterHolomorphy
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.Algebra.Module.Cardinality
public import DLMF.Legendre.Continuation.BoundaryValues

/-!
# Boundary values and transport of associated Legendre functions

The boundary values of `P^μ_ν` and `𝑸^μ_ν` on either side of the cut `(-1, 1)` and their
relation to the Ferrers functions (DLMF §14.23), the Legendre transport along paths, and the
`ζ`-form of `𝑸^μ_ν`. The boundary function, the continuation of the Ferrers functions into the
unit disk and the upper boundary value of `P^μ_ν` live in
`DLMF.Legendre.Continuation.BoundaryValues`.

## Main definitions

* `IsLegendreTransport`, `legendreTransport`: continuation of value and derivative along a path
  by the first-order system, and its endpoint value.
* `legendreEllipsePath`, `legendreEllipseContinued`: half-circuits of the confocal ellipse and
  the continued value along them.

## Main results

* `associatedP_boundary_lower`: DLMF 14.23.1 from below.
* `olverQ_boundary_upper`, `olverQ_boundary_lower`: DLMF 14.23.2.
* `olverQ_boundary_hypergeometric_upper`, `olverQ_boundary_hypergeometric_lower`: DLMF 14.23.3.
* `ferrersP_boundary_inverse_upper`, `ferrersP_boundary_inverse_lower`: DLMF 14.23.4.
* `ferrersQ_boundary_average`: DLMF 14.23.5.
* `ferrersQ_boundary_inverse_upper`, `ferrersQ_boundary_inverse_lower`: DLMF 14.23.6.
* `conicalQHat_boundary`: DLMF 14.23.7, corrected.
* `legendreTransport_exists`, `legendreTransport_unique`: existence of the transport on a
  compact path avoiding `±1`, and uniqueness.
* `OlverQZetaForm.olverQ_eq_rhs`: the `ζ`-form of `𝑸^μ_ν`, the complex continuation of DLMF 14.19.3.

## Implementation notes

**Correction.** DLMF 14.23.7 as printed, with second factor `e^{-3μπi/2}`, is false. With
DLMF's own conventions 14.20.2 and 14.23.1–14.23.6 the second factor is `e^{μπi/2}`; then the
two terms are complex conjugates and the right side is real, as `𝖰̂` is. The standing
assumptions `τ ≥ 0`, `μ ≥ 0` of §14.20 are not needed (stronger than DLMF).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat ComplexConjugate

namespace DLMF.Legendre

/-- For `s = ±1`, `ν + μ` not a negative integer and `|z| < 1`, `olverQSide s ν μ z = olverQSideHyp
s ν μ z`, by analytic continuation from `(-1, 1)`. -/
theorem olverQSide_eq_hyp {s : ℝ} (hs : s = 1 ∨ s = -1) {ν μ : ℂ} (h : LegendreQRegular ν μ)
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) : olverQSide s ν μ z = olverQSideHyp s ν μ z := by
  have hR : AnalyticOnNhd ℂ (olverQSide s ν μ) (Metric.ball (0:ℂ) 1) := fun w hw =>
    analyticAt_const.mul ((ferrersQCont_analytic ν μ w hw).sub
      (analyticAt_const.mul (ferrersPCont_analytic ν μ w hw)))
  have h0 : ((0:ℝ):ℂ) ∈ Metric.ball (0:ℂ) 1 := by simp
  refine hR.eqOn_of_preconnected_of_frequently_eq (olverQSideHyp_analytic s ν μ)
    (convex_ball _ _).isPreconnected h0 ?_ hz
  have ht := Complex.tendsto_ofReal_nhdsNE 0
  apply ht.frequently
  have hI : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine Filter.Eventually.frequently (nhdsWithin_le_nhds (Filter.mem_of_superset hI ?_))
  intro y hy
  exact olverQSide_eq_hyp_real hs h hy

/-- For `s = ±1`, `|z| < 1` and `s · Im z > 0`, `𝑸^μ_ν(z) = olverQSideHyp s ν μ z` (the
representation of DLMF 14.23.3), for all `ν, μ`. -/
theorem olverQ_eq_olverQSideHyp {s : ℝ} (hs : s = 1 ∨ s = -1) (ν μ : ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) (him : 0 < s*z.im) :
    olverQ ν μ z = olverQSideHyp s ν μ z := by
  have hz1 : z-1 ∈ slitPlane := Or.inr (by
    intro h0; simp at h0; rw [h0] at him; simp at him)
  refine apply_eq_of_continuous_of_eq_off_countable (f := fun μ => olverQ ν μ z)
    (g := fun μ => olverQSideHyp s ν μ z) (differentiable_olverQ_order ν z hz1).continuous
    (continuous_olverQSideHyp_order s ν hz) (S := range fun n : ℕ => -((n:ℂ)+1)-ν)
    (countable_range _) (fun μ' hμ' => ?_) μ
  have hreg : LegendreQRegular ν μ' := fun n hn => hμ' ⟨n, by linear_combination -hn⟩
  show olverQ ν μ' z = olverQSideHyp s ν μ' z
  rw [olverQ_eq_olverQSide hs hreg hz him, olverQSide_eq_hyp hs hreg hz]

/-- Boundary values of `𝑸^μ_ν` in hypergeometric form (DLMF 14.23.3), for all parameters. -/
lemma olverQ_boundary_value_hypergeometric (ν μ : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(s:ℂ)*I*ε)) (𝓝[>] (0:ℝ)) (𝓝 (olverQSideHyp s ν μ x)) := by
  have hxD : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨hx.1, hx.2⟩
  have hz : Tendsto (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+(s:ℂ)*I*ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (olverQSideHyp_analytic s ν μ _ hxD).continuousAt.tendsto.comp hz
  refine hlim.congr' ?_
  have hD : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), (x:ℂ)+(s:ℂ)*I*ε ∈ Metric.ball (0:ℂ) 1 :=
    hz.eventually (Metric.isOpen_ball.mem_nhds hxD)
  filter_upwards [hD, self_mem_nhdsWithin] with ε hεD hε
  have him : 0 < s*((x:ℂ)+(s:ℂ)*I*ε).im := by
    have : ((x:ℂ)+(s:ℂ)*I*ε).im = s*ε := by simp
    rw [this]
    rcases hs with rfl | rfl <;> simp <;> exact hε
  exact (olverQ_eq_olverQSideHyp hs ν μ hεD him).symm

/-- DLMF 14.23.2 (upper side): when `ν + μ` is not a negative integer and `-1 < x < 1`, `𝑸^μ_ν(x +
iε) → e^{μπi/2} (𝖰^μ_ν(x) - (πi/2) 𝖯^μ_ν(x))/Γ(ν+μ+1)` as `ε → 0⁺`. -/
@[dlmf 14.23.E2]
theorem olverQ_boundary_upper (ν μ : ℂ) (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp ((1:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*(ferrersQ ν μ x-(1:ℂ)*π*I/2*ferrersP ν μ x))) := by
  simpa only [ofReal_one] using olverQ_boundary_value ν μ hr 1 (Or.inl rfl) hx

/-- DLMF 14.23.4 (upper side): for `-1 < x < 1`, `𝖯^μ_ν(x) = e^{μπi/2} P^μ_ν(x + i0)`, the boundary
value being taken from above the cut. -/
@[dlmf 14.23.E4]
theorem ferrersP_boundary_inverse_upper (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ν μ x=exp ((1:ℂ)*μ*π*I/2)*legendreBoundary (associatedP ν μ) 1 x := by
  rw [legendreBoundary, (associatedP_boundary_value ν μ 1 (Or.inl rfl) hx).limUnder_eq, ← mul_assoc,
    ← exp_add]
  push_cast; ring_nf; rw [exp_zero, one_mul]

/-- DLMF 14.23.6 (upper side): when `ν + μ` is not a negative integer and `-1 < x < 1`, `𝖰^μ_ν(x) =
e^{-μπi/2} Γ(ν+μ+1) 𝑸^μ_ν(x + i0) + (πi/2) e^{μπi/2} P^μ_ν(x + i0)`. -/
@[dlmf 14.23.E6]
theorem ferrersQ_boundary_inverse_upper {ν μ : ℂ} (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ ν μ x=exp (-(1:ℂ)*μ*π*I/2)*Gamma (ν+μ+1)*legendreBoundary (olverQ ν μ) 1
        x+(1:ℂ)*π*I/2*exp ((1:ℂ)*μ*π*I/2)*legendreBoundary (associatedP ν μ) 1 x := by
  have hG1 : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero (fun n he => hr n (by linear_combination he))
  have hG : Gamma (ν+μ+1)*(Gamma (ν+μ+1))⁻¹ = 1 := mul_inv_cancel₀ hG1
  have hAB : exp (-(1:ℂ)*μ*π*I/2)*exp ((1:ℂ)*μ*π*I/2) = 1 := by
    rw [← exp_add, show -(1:ℂ)*μ*π*I/2+(1:ℂ)*μ*π*I/2 = 0 by ring, exp_zero]
  rw [legendreBoundary, legendreBoundary,
      (olverQ_boundary_value ν μ hr 1 (Or.inl rfl) hx).limUnder_eq,
    (associatedP_boundary_value ν μ 1 (Or.inl rfl) hx).limUnder_eq]
  simp only [ofReal_one, div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hAB
  linear_combination (-ferrersQ ν μ x)*hAB - (exp (-(1:ℂ)*μ*π*I*2⁻¹)*exp ((1:ℂ)*μ*π*I*2⁻¹)*
    (ferrersQ ν μ x-π*I/2*ferrersP ν μ x))*hG

/-- DLMF 14.23.3 (upper side): for `-1 < x < 1`, `𝑸^μ_ν(x + iε)` tends as `ε → 0⁺` to `e^{-νπi/2}
π^{3/2} (1-x²)^{μ/2}/2^{ν+1} (x 𝐅((μ-ν+1)/2, (ν+μ+2)/2; 3/2; x²)/(Γ((ν-μ+1)/2) Γ((ν+μ+1)/2)) - i
𝐅((μ-ν)/2, (ν+μ+1)/2; 1/2; x²)/(Γ((ν-μ+2)/2) Γ((ν+μ+2)/2)))`. -/
@[dlmf 14.23.E3]
theorem olverQ_boundary_hypergeometric_upper (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp (-(1:ℂ)*ν*π*I/2)*(π:ℂ)^(3/2:ℂ)*(1-x^2:ℂ)^(μ/2)/2^(ν+1)*
          (x*regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2)
        (x^2)/(Gamma ((ν-μ+1)/2)*Gamma ((ν+μ+1)/2))-(1:ℂ)*I*regularizedGaussHypergeometric
            ((μ-ν)/2) ((ν+μ+1)/2)
        (1/2) (x^2)/(Gamma ((ν-μ+2)/2)*Gamma ((ν+μ+2)/2))))) := by
  have h := olverQ_boundary_value_hypergeometric ν μ 1 (Or.inl rfl) hx
  simp only [olverQSideHyp, ofReal_one] at h
  simpa only [div_eq_mul_inv, mul_inv] using h

/-- DLMF 14.23.1 (lower side): for `-1 < x < 1`, `P^μ_ν(x - iε) → e^{μπi/2} 𝖯^μ_ν(x)` as `ε →
0⁺`. -/
@[dlmf 14.23.E1]
theorem associatedP_boundary_lower (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => associatedP ν μ (x+(-1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp (-(-1:ℂ)*μ*π*I/2)*ferrersP ν μ x)) := by
  have h := associatedP_boundary_value ν μ (-1) (Or.inr rfl) hx
  simpa only [ofReal_neg, ofReal_one] using h

/-- DLMF 14.23.2 (lower side): when `ν + μ` is not a negative integer and `-1 < x < 1`, `𝑸^μ_ν(x -
iε) → e^{-μπi/2} (𝖰^μ_ν(x) + (πi/2) 𝖯^μ_ν(x))/Γ(ν+μ+1)` as `ε → 0⁺`. -/
@[dlmf 14.23.E2]
theorem olverQ_boundary_lower (ν μ : ℂ) (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(-1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp ((-1:ℂ)*μ*π*I/2)/Gamma (ν+μ+1)*(ferrersQ ν μ x-(-1:ℂ)*π*I/2*ferrersP ν μ x))) := by
  simpa only [ofReal_neg, ofReal_one] using olverQ_boundary_value ν μ hr (-1) (Or.inr rfl) hx

/-- DLMF 14.23.4 (lower side): for `-1 < x < 1`, `𝖯^μ_ν(x) = e^{-μπi/2} P^μ_ν(x - i0)`, the boundary
value being taken from below the cut. -/
@[dlmf 14.23.E4]
theorem ferrersP_boundary_inverse_lower (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ν μ x=exp ((-1:ℂ)*μ*π*I/2)*legendreBoundary (associatedP ν μ) (-1) x := by
  rw [legendreBoundary,
      (associatedP_boundary_value ν μ (-1) (Or.inr rfl) hx).limUnder_eq, ← mul_assoc,
    ← exp_add]
  push_cast; ring_nf; rw [exp_zero, one_mul]

/-- DLMF 14.23.6 (lower side): when `ν + μ` is not a negative integer and `-1 < x < 1`, `𝖰^μ_ν(x) =
e^{μπi/2} Γ(ν+μ+1) 𝑸^μ_ν(x - i0) - (πi/2) e^{-μπi/2} P^μ_ν(x - i0)`. -/
@[dlmf 14.23.E6]
theorem ferrersQ_boundary_inverse_lower {ν μ : ℂ} (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ ν μ x=exp (-(-1:ℂ)*μ*π*I/2)*Gamma (ν+μ+1)*legendreBoundary (olverQ ν μ) (-1)
        x+(-1:ℂ)*π*I/2*exp ((-1:ℂ)*μ*π*I/2)*legendreBoundary (associatedP ν μ) (-1) x := by
  have hG1 : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero (fun n he => hr n (by linear_combination he))
  have hG : Gamma (ν+μ+1)*(Gamma (ν+μ+1))⁻¹ = 1 := mul_inv_cancel₀ hG1
  have hAB : exp (-(-1:ℂ)*μ*π*I/2)*exp ((-1:ℂ)*μ*π*I/2) = 1 := by
    rw [← exp_add, show -(-1:ℂ)*μ*π*I/2+(-1:ℂ)*μ*π*I/2 = 0 by ring, exp_zero]
  rw [legendreBoundary, legendreBoundary,
      (olverQ_boundary_value ν μ hr (-1) (Or.inr rfl) hx).limUnder_eq,
    (associatedP_boundary_value ν μ (-1) (Or.inr rfl) hx).limUnder_eq]
  simp only [ofReal_neg, ofReal_one, div_eq_mul_inv]
  simp only [div_eq_mul_inv] at hAB
  linear_combination (-ferrersQ ν μ x)*hAB - (exp (-(-1:ℂ)*μ*π*I*2⁻¹)*exp ((-1:ℂ)*μ*π*I*2⁻¹)*
    (ferrersQ ν μ x+π*I/2*ferrersP ν μ x))*hG

/-- DLMF 14.23.3 (lower side): for `-1 < x < 1`, `𝑸^μ_ν(x - iε)` tends as `ε → 0⁺` to `e^{νπi/2}
π^{3/2} (1-x²)^{μ/2}/2^{ν+1} (x 𝐅((μ-ν+1)/2, (ν+μ+2)/2; 3/2; x²)/(Γ((ν-μ+1)/2) Γ((ν+μ+1)/2)) + i
𝐅((μ-ν)/2, (ν+μ+1)/2; 1/2; x²)/(Γ((ν-μ+2)/2) Γ((ν+μ+2)/2)))`. -/
@[dlmf 14.23.E3]
theorem olverQ_boundary_hypergeometric_lower (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun ε : ℝ => olverQ ν μ (x+(-1:ℂ)*I*ε)) (𝓝[>] (0:ℝ))
        (𝓝 (exp (-(-1:ℂ)*ν*π*I/2)*(π:ℂ)^(3/2:ℂ)*(1-x^2:ℂ)^(μ/2)/2^(ν+1)*
          (x*regularizedGaussHypergeometric ((μ-ν+1)/2) ((ν+μ+2)/2) (3/2)
        (x^2)/(Gamma ((ν-μ+1)/2)*Gamma
            ((ν+μ+1)/2))-(-1:ℂ)*I*regularizedGaussHypergeometric ((μ-ν)/2)
        ((ν+μ+1)/2) (1/2) (x^2)/(Gamma ((ν-μ+2)/2)*Gamma ((ν+μ+2)/2))))) := by
  have h := olverQ_boundary_value_hypergeometric ν μ (-1) (Or.inr rfl) hx
  simp only [olverQSideHyp, ofReal_neg, ofReal_one] at h
  simpa only [div_eq_mul_inv, mul_inv] using h

/-- DLMF 14.23.5: when `ν + μ` is not a negative integer and `-1 < x < 1`, `𝖰^μ_ν(x) = (Γ(ν+μ+1)/2)
(e^{-μπi/2} 𝑸^μ_ν(x + i0) + e^{μπi/2} 𝑸^μ_ν(x - i0))`. -/
@[dlmf 14.23.E5]
theorem ferrersQ_boundary_average {ν μ : ℂ} (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ ν μ x=Gamma
        (ν+μ+1)/2*(exp (-μ*π*I/2)*legendreBoundary (olverQ ν μ) 1 x+exp (μ*π*I/2)*legendreBoundary
        (olverQ ν μ) (-1) x) := by
  have hG1 : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero (fun n he => hr n (by linear_combination he))
  have hG : Gamma (ν+μ+1)*(Gamma (ν+μ+1))⁻¹ = 1 := mul_inv_cancel₀ hG1
  have hXY : exp (μ*π*I/2)*exp (-μ*π*I/2) = 1 := by
    rw [← exp_add, show μ*π*I/2+(-μ)*π*I/2 = 0 by ring, exp_zero]
  rw [legendreBoundary, legendreBoundary,
      (olverQ_boundary_value ν μ hr 1 (Or.inl rfl) hx).limUnder_eq,
    (olverQ_boundary_value ν μ hr (-1) (Or.inr rfl) hx).limUnder_eq]
  simp only [ofReal_neg, ofReal_one, one_mul, neg_mul]
  rw [show -(μ*π*I)/2 = -μ*π*I/2 by ring]
  simp only [div_eq_mul_inv] at hXY ⊢
  linear_combination (-ferrersQ ν μ x)*hXY - (exp (μ*π*I*2⁻¹)*exp (-μ*π*I*2⁻¹)*ferrersQ ν μ x)*hG

/-- The conical Ferrers function `𝖯^{-μ}_{-1/2+iτ}` is unchanged by `τ ↦ -τ`
(degree reflection `ν ↦ -ν-1`). -/
theorem ferrersP_conical_neg_tau (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP (-1/2-I*τ) (-μ) x = ferrersP (-1/2+I*τ) (-μ) x := by
  have hz : ‖(1-(x:ℂ))/2‖ < 1 := by
    rw [show (1-(x:ℂ))/2=(((1-x)/2:ℝ):ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  unfold ferrersP
  rw [regularizedGaussHypergeometric_symm _ _ _ (mem_cutPlane_of_norm_lt_one hz)]
  ring_nf

/-- conicalQHat boundary.

Corrected statement: DLMF 14.23.7 as printed, with second factor `e^{-3μπi/2}`, is false.
With DLMF's own conventions 14.20.2 and 14.23.1–14.23.6 (which `legendreBoundary` and
`associatedQ` follow), the second factor is `e^{μπi/2}`; then the two terms are complex
conjugates and the right side is real, as `Q̂` is. Checked independently with mpmath.
Stronger than DLMF: the standing assumptions `τ ≥ 0`, `μ ≥ 0` of §14.20 are not needed. -/
@[dlmf 14.23.E7]
theorem conicalQHat_boundary {τ μ : ℝ} (hex : τ ≠ 0 ∨ ∀ n : ℕ, μ ≠ n+1/2) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    conicalQHat τ μ x=1/2*exp (3*μ*π*I/2)*legendreBoundary (associatedQ (-1/2+I*τ) (-μ)) (-1)
        x+1/2*exp (μ*π*I/2)*legendreBoundary (associatedQ (-1/2-I*τ) (-μ)) 1 x := by
  have hreg : ∀ σ : ℂ, (σ = I ∨ σ = -I) → LegendreQRegular (-1/2+σ*τ) (-μ) := by
    intro σ hσ n hn
    rcases hex with h | h
    · have := congrArg Complex.im hn
      rcases hσ with rfl | rfl <;> simp at this <;> exact h this
    · have := congrArg Complex.re hn
      rcases hσ with rfl | rfl <;> simp at this <;> exact h n (by linarith)
  have hr₁ : LegendreQRegular (-1/2+I*τ) (-μ) := hreg I (Or.inl rfl)
  have hr₂ : LegendreQRegular (-1/2-I*τ) (-μ) := by
    simpa [sub_eq_add_neg] using hreg (-I) (Or.inr rfl)
  -- boundary values of `Q^{-μ}_ν` from DLMF 14.23.2
  have hb : ∀ ν : ℂ, LegendreQRegular ν (-μ) → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      legendreBoundary (associatedQ ν (-μ)) s x =
        exp ((-μ:ℂ)*π*I)*exp
            ((s:ℂ)*(-μ)*π*I/2)*(ferrersQ ν (-μ) x-(s:ℂ)*π*I/2*ferrersP ν (-μ) x) := by
    intro ν hr s hs
    have hG : Gamma (ν+(-μ)+1) ≠ 0 := Gamma_ne_zero (fun n he => hr n (by linear_combination he))
    have h := (olverQ_boundary_value ν (-μ) hr s hs hx).const_mul
      (exp ((-μ:ℂ)*π*I)*Gamma (ν+(-μ)+1))
    unfold legendreBoundary associatedQ
    rw [h.limUnder_eq]
    field_simp
  rw [hb _ hr₁ (-1) (Or.inr rfl), hb _ hr₂ 1 (Or.inl rfl), ferrersP_conical_neg_tau τ μ hx]
  have hQ : ferrersQ (-1/2-I*τ) (-μ) x = conj (ferrersQ (-1/2+I*τ) (-μ) x) := by
    rw [ferrersQ_conj _ _ hx]; congr 1 <;> simp [map_div₀, map_ofNat, sub_eq_add_neg]
  rw [hQ]
  unfold conicalQHat conicalP
  set q := ferrersQ (-1/2+I*τ) (-μ) x
  set p := ferrersP (-1/2+I*τ) (-μ) x
  have hre : (((exp (μ*π*I)*q).re : ℝ) : ℂ) = (exp (μ*π*I)*q + conj (exp (μ*π*I)*q))/2 := by
    rw [add_conj]; push_cast; ring
  have hc : conj (exp ((μ:ℂ)*π*I)) = exp (-(μ*π*I)) := by
    rw [← exp_conj]; simp
  rw [hre, map_mul, hc, ofReal_sin, Complex.sin]
  -- express every exponential as a power of `w = e^{μπi/2}`
  have hw : exp ((μ:ℂ)*π*I/2) ≠ 0 := exp_ne_zero _
  have k1 : exp ((μ:ℂ)*π*I) = exp (μ*π*I/2)^2 := by rw [← exp_nat_mul]; ring_nf
  have k2 : exp (-((μ:ℂ)*π*I)) = (exp (μ*π*I/2)^2)⁻¹ := by rw [exp_neg, k1]
  have k3 : exp (3*(μ:ℂ)*π*I/2) = exp (μ*π*I/2)^3 := by rw [← exp_nat_mul]; ring_nf
  have k4 : exp ((-μ:ℂ)*π*I) = (exp (μ*π*I/2)^2)⁻¹ := by rw [← k2]; ring_nf
  have k5 : exp (((-1:ℝ):ℂ)*(-μ)*π*I/2) = exp (μ*π*I/2) := by push_cast; ring_nf
  have k6 : exp (((1:ℝ):ℂ)*(-μ)*π*I/2) = (exp (μ*π*I/2))⁻¹ := by rw [← exp_neg]; push_cast; ring_nf
  rw [k3, k4, k5, k6, show ((μ*π:ℝ):ℂ) = μ*π by push_cast; ring, k1,
    show -((μ:ℂ)*π)*I = -(μ*π*I) by ring, k2]
  push_cast
  field_simp
  ring

/-- Continuation of the value and complex derivative along a path, by its first-order differential
system. -/
@[expose]
def IsLegendreTransport (ν μ : ℂ) (γ : ℝ → ℂ) (a b : ℂ) (u v : ℝ → ℂ) : Prop :=
  u 0=a ∧ v 0=b ∧ ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt u (deriv γ t*v t) (Icc 0 1) t ∧
      HasDerivWithinAt v (deriv γ
      t*(2*γ t*v t-(ν*(ν+1)-μ^2/(1-(γ t)^2))*u t)/(1-(γ t)^2)) (Icc 0 1) t

/-- The defining property of `IsLegendreTransport`. -/
theorem isLegendreTransport_iff (ν μ : ℂ) (γ : ℝ → ℂ) (a b : ℂ) (u v : ℝ → ℂ) :
    IsLegendreTransport ν μ γ a b u v ↔
      u 0=a ∧ v 0=b ∧ ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1,
          HasDerivWithinAt u (deriv γ t*v t) (Icc 0 1) t ∧
          HasDerivWithinAt v (deriv γ
          t*(2*γ t*v t-(ν*(ν+1)-μ^2/(1-(γ t)^2))*u t)/(1-(γ t)^2)) (Icc 0 1) t := Iff.rfl

/-- Endpoint value of the continued solution; existence and endpoint uniqueness are not consequences
of choice. -/
@[expose]
def legendreTransport (ν μ : ℂ) (γ : ℝ → ℂ) (a b : ℂ) : ℂ :=
  let uv:=Classical.epsilon (fun p : (ℝ → ℂ) × (ℝ → ℂ) => IsLegendreTransport ν μ γ a b p.1 p.2);
      uv.1 1

/-- The defining equation of `legendreTransport`. -/
theorem legendreTransport_def (ν μ : ℂ) (γ : ℝ → ℂ) (a b : ℂ) :
    legendreTransport ν μ γ a b =
      let uv:=Classical.epsilon
        (fun p : (ℝ → ℂ) × (ℝ → ℂ) => IsLegendreTransport ν μ γ a b p.1 p.2);
          uv.1 1 := rfl

/-- Existence on a compact path avoiding both regular singular points. -/
theorem legendreTransport_exists (ν μ a b : ℂ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 1 ∧ γ t ≠ -1) :
    ∃ u v : ℝ → ℂ, IsLegendreTransport ν μ γ a b u v := by
  have hγc : Continuous γ := hγ.continuous
  have hγ'c : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hne : ∀ t ∈ Icc (0:ℝ) 1, 1 - γ t ^ 2 ≠ 0 := fun t ht h0 => by
    have : (1 - γ t) * (1 + γ t) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact (hreg t ht).1 (by linear_combination -h)
    · exact (hreg t ht).2 (by linear_combination h)
  have hden : ContinuousOn (fun t => 1 - γ t ^ 2) (Icc 0 1) := by fun_prop
  obtain ⟨u, v, hu0, hv0, huv⟩ := ODE.exists_linear_system_Icc (E := ℂ) (𝕜 := ℂ) zero_le_one
    (a₁₁ := fun _ => 0) (a₁₂ := deriv γ)
    (a₂₁ := fun t => -(deriv γ t * (ν*(ν+1) - μ^2/(1 - γ t ^ 2))) / (1 - γ t ^ 2))
    (a₂₂ := fun t => deriv γ t * (2 * γ t) / (1 - γ t ^ 2))
    continuousOn_const hγ'c.continuousOn
    (((hγ'c.continuousOn.mul (continuousOn_const.sub
      (continuousOn_const.div hden hne))).neg).div hden hne)
    ((hγ'c.continuousOn.mul (continuousOn_const.mul hγc.continuousOn)).div hden hne) a b
  refine ⟨u, v, hu0, hv0, fun t ht => (huv t ht).1.continuousWithinAt,
    fun t ht => (huv t ht).2.continuousWithinAt, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := huv t ht
  refine ⟨h1.congr_deriv (by simp), h2.congr_deriv ?_⟩
  have := hne t ht
  simp only [smul_eq_mul]; field_simp; ring

/-- Uniqueness of Legendre transports with given initial data. -/
theorem isLegendreTransport_unique {ν μ a b : ℂ} {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 1 ∧ γ t ≠ -1) {u v u₁ v₁ : ℝ → ℂ}
    (h : IsLegendreTransport ν μ γ a b u v) (h₁ : IsLegendreTransport ν μ γ a b u₁ v₁) :
    EqOn u u₁ (Icc 0 1) ∧ EqOn v v₁ (Icc 0 1) := by
  obtain ⟨hu0, hv0, -, -, hd⟩ := h
  obtain ⟨hu0', hv0', -, -, hd'⟩ := h₁
  have hγc : Continuous γ := hγ.continuous
  have hγ'c : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hne : ∀ t ∈ Icc (0:ℝ) 1, 1 - γ t ^ 2 ≠ 0 := fun t ht h0 => by
    have : (1 - γ t) * (1 + γ t) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact (hreg t ht).1 (by linear_combination -h)
    · exact (hreg t ht).2 (by linear_combination h)
  have hden : ContinuousOn (fun t => 1 - γ t ^ 2) (Icc 0 1) := by fun_prop
  refine ODE.eqOn_Icc_of_linear_system (𝕜 := ℂ) (t₀ := 0) ⟨le_rfl, zero_le_one⟩
    (a₁₁ := fun _ => 0) (a₁₂ := deriv γ)
    (a₂₁ := fun t => -(deriv γ t * (ν*(ν+1) - μ^2/(1 - γ t ^ 2))) / (1 - γ t ^ 2))
    (a₂₂ := fun t => deriv γ t * (2 * γ t) / (1 - γ t ^ 2))
    continuousOn_const hγ'c.continuousOn ?_ ?_ (fun t ht => ?_) (fun t ht => ?_)
    (by rw [hu0, hu0']) (by rw [hv0, hv0'])
  · refine ContinuousOn.div ?_ hden hne
    refine (hγ'c.continuousOn.mul (continuousOn_const.sub
      (continuousOn_const.div hden hne))).neg
  · exact (hγ'c.continuousOn.mul (continuousOn_const.mul hγc.continuousOn)).div hden hne
  · obtain ⟨h1, h2⟩ := hd t ht
    refine ⟨h1.congr_deriv (by simp), h2.congr_deriv ?_⟩
    have := hne t ht
    simp only [smul_eq_mul]; field_simp; ring
  · obtain ⟨h1, h2⟩ := hd' t ht
    refine ⟨h1.congr_deriv (by simp), h2.congr_deriv ?_⟩
    have := hne t ht
    simp only [smul_eq_mul]; field_simp; ring

/-- Uniqueness identifies the actual analytic continuation, independently of the chosen solution. -/
theorem legendreTransport_unique (ν μ a b : ℂ) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ 1 ∧ γ t ≠ -1) {u v : ℝ → ℂ}
    (huv : IsLegendreTransport ν μ γ a b u v) :
    legendreTransport ν μ γ a b=u 1 := by
  have hex : ∃ p : (ℝ → ℂ) × (ℝ → ℂ), IsLegendreTransport ν μ γ a b p.1 p.2 := ⟨(u, v), huv⟩
  have hs := Classical.epsilon_spec hex
  exact (isLegendreTransport_unique hγ hreg hs huv).1 ⟨zero_le_one, le_rfl⟩

/-! ### The `ζ`-form of `𝑸^μ_ν` (used for DLMF 14.24.2 and in `FourierTools`) -/

/-- The right side of the `ζ`-form of `𝑸^μ_ν`:
`√π (1-w²)^μ w^{ν+1} 𝐅(μ+1/2, ν+μ+1; ν+3/2; w²)`. -/
@[expose]
def OlverQZetaForm.rhs (ν μ w : ℂ) : ℂ :=
  Real.sqrt π * (1 - w^2)^μ * w^(ν+1) * regularizedGaussHypergeometric (μ+1/2) (ν+μ+1) (ν+3/2) (w^2)

/-- `OlverQZetaForm.rhs ν μ` is analytic at `w` when `w ∉ (-∞, 0]` and `1 - w² ∉ (-∞, 0]`. -/
theorem OlverQZetaForm.rhs_analyticAt (ν μ : ℂ) {w : ℂ} (hw : w ∈ slitPlane)
    (hw2 : 1 - w^2 ∈ slitPlane) :
    AnalyticAt ℂ (OlverQZetaForm.rhs ν μ) w := by
  have hF : AnalyticAt ℂ
      (fun w : ℂ => regularizedGaussHypergeometric (μ+1/2) (ν+μ+1) (ν+3/2) (w^2)) w :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ (show w^2 ∈ cutPlane from hw2)).comp_of_eq
      (f := fun w : ℂ => w^2) (by fun_prop) rfl
  have h1 : AnalyticAt ℂ (fun w : ℂ => (1 - w^2)^μ) w :=
    (analyticAt_const.sub (analyticAt_id.pow 2)).cpow analyticAt_const hw2
  have h2 : AnalyticAt ℂ (fun w : ℂ => w^(ν+1)) w := analyticAt_id.cpow analyticAt_const hw
  exact ((analyticAt_const.mul h1).mul h2).mul hF

/-- `1 - w² ∈ slitPlane` for `|w| < 1`. -/
theorem OlverQZetaForm.one_sub_sq_mem {w : ℂ} (hw : ‖w‖ < 1) : 1 - w^2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have : (w^2).re ≤ ‖w‖^2 := by rw [← norm_pow]; exact re_le_norm _
  simp only [sub_re, one_re]
  nlinarith [norm_nonneg w]

/-- The `ζ`-form of `𝑸^μ_ν` (the complex continuation of DLMF 14.19.3):
`𝑸^μ_ν(z) = √π (1-ζ²)^μ ζ^{ν+1} 𝐅(μ+1/2, ν+μ+1; ν+3/2; ζ²)`, `ζ = z - √(z²-1)`, on `ℂ ∖ (-∞, 1]`. -/
theorem OlverQZetaForm.olverQ_eq_rhs (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    olverQ ν μ z = OlverQZetaForm.rhs ν μ (ExteriorIntegral.invJoukowski z) := by
  set D : Set ℂ := {w : ℂ | w-1 ∈ slitPlane}
  have hg : AnalyticOnNhd ℂ (fun w => OlverQZetaForm.rhs ν μ (ExteriorIntegral.invJoukowski w))
      D := fun w hw =>
    (OlverQZetaForm.rhs_analyticAt ν μ (ExteriorIntegral.invJoukowski_mem_slitPlane hw)
      (OlverQZetaForm.one_sub_sq_mem (ExteriorIntegral.norm_invJoukowski_lt_one hw))).comp
          (ExteriorIntegral.invJoukowski_analyticAt hw)
  have h2 : ((2 : ℝ) : ℂ) ∈ D := by show ((2 : ℝ) : ℂ) - 1 ∈ slitPlane; norm_num
  refine (olverQ_analytic ν μ).eqOn_of_preconnected_of_frequently_eq hg
    Complex.isPreconnected_setOf_sub_one_mem_slitPlane h2 ?_ hz
  have ht := Complex.tendsto_ofReal_nhdsNE 2
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with t ht
  have ht1 : (1:ℝ) < t := ht
  set ξ := Real.arcosh t with hξ
  have hξ0 : 0 < ξ := Real.arcosh_pos ht1
  have hc : Real.cosh ξ = t := Real.cosh_arcosh ht1.le
  have hζ : ExteriorIntegral.invJoukowski t = ((Real.exp (-ξ) : ℝ) : ℂ) := by
    rw [ExteriorIntegral.invJoukowski_real ht1, Real.exp_neg, hξ, Real.exp_arcosh ht1.le,
      Real.add_sqrt_self_sq_sub_one_inv ht1.le]
  have key := toroidalQ_hypergeometric (ν+1/2) μ hξ0
  rw [hc, show ν+1/2-1/2 = ν by ring] at key
  show olverQ ν μ t = OlverQZetaForm.rhs ν μ (ExteriorIntegral.invJoukowski t)
  rw [key, hζ, OlverQZetaForm.rhs]
  have he2 : ((Real.exp (-ξ) : ℝ) : ℂ)^2 = ((Real.exp (-2*ξ) : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hpow : ((Real.exp (-ξ) : ℝ) : ℂ)^(ν+1) = (exp ((ν+1/2+1/2)*ξ))⁻¹ := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← ofReal_log (Real.exp_pos _).le,
      Real.log_exp, ← exp_neg]
    congr 1; push_cast; ring
  rw [he2, hpow, show ν+1/2+μ+1/2 = ν+μ+1 by ring, show ν+1/2+1 = ν+3/2 by ring]
  ring

/-- Half-circuits of the confocal ellipse, with inherited path orientation. -/
@[expose]
def legendreEllipsePath (z : ℂ) (s : ℤ) (t : ℝ) : ℂ :=
  let q:=z+exp ((log (z-1)+log (z+1))/2); (q*exp (s*π*I*t)+q⁻¹*exp (-s*π*I*t))/2

/-- The defining equation of `legendreEllipsePath`. -/
theorem legendreEllipsePath_def (z : ℂ) (s : ℤ) (t : ℝ) :
    legendreEllipsePath z s t =
      let q:=z+exp ((log (z-1)+log (z+1))/2); (q*exp (s*π*I*t)+q⁻¹*exp (-s*π*I*t))/2 := rfl

/-- The value obtained by continuing the solution `F` of the associated Legendre equation (with its
derivative at `z`) along `s` half-circuits of the confocal ellipse through `z`. -/
@[expose]
def legendreEllipseContinued (F : ℂ → ℂ) (ν μ z : ℂ) (s : ℤ) : ℂ :=
  legendreTransport ν μ (legendreEllipsePath z s) (F z) (deriv F z)

/-- The defining equation of `legendreEllipseContinued`. -/
theorem legendreEllipseContinued_def (F : ℂ → ℂ) (ν μ z : ℂ) (s : ℤ) :
    legendreEllipseContinued F ν μ z s =
      legendreTransport ν μ (legendreEllipsePath z s) (F z) (deriv F z) := rfl

end DLMF.Legendre
end
