/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.Trigonometric
public import DLMFMathlib.NumberTheory.EulerPolynomials
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import DLMFMathlib.Analysis.Complex.TrigonometricProducts
import DLMFMathlib.NumberTheory.EulerNumbers
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Complex trigonometric inequalities

Sign conventions and inequalities for the complex trigonometric functions (DLMF §4.18), the
secant series (DLMF §4.19) and the general solutions of the differential equations of
DLMF §4.20.

## Main definitions

* `trigRealSign`: the real sign, including zero, used in branch and table formulas.
* `IsTrigLinearSolution`: the differential equation DLMF 4.20.9.

## Main results

* `cos_le_sinc_le_one`, `sine_parabolic_bounds`, `norm_sin_le_sinh_norm`,
  `Trigonometric.unit_disc_bounds`: inequalities (DLMF 4.18.3–4.18.10).
* `hasSum_sec_euler`: the secant series (DLMF 4.19.5).
* `Trigonometric.linear_ode_general`, `Trigonometric.energy_ode_general`,
  `Trigonometric.riccati_ode_general`: general solutions of DLMF 4.20.12–4.20.14, including the
  singular constant solutions.

## Implementation notes

The general solutions of the energy and Riccati equations include constant solutions that DLMF
omits.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-- `√(1 - 1/x²) = √(x² - 1)/x` for real `x > 1`. -/
lemma Trigonometric.sqrt_inverse {x:ℝ} (hx:1<x) :
    Real.sqrt (1-x⁻¹^2)=Real.sqrt (x^2-1)/x := by
  have hx0 : 0<x := lt_trans zero_lt_one hx
  have hs : 0<x^2-1 := by nlinarith
  have hi : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  have hip : 0<x⁻¹ := inv_pos.mpr hx0
  have hsi : 0≤1-x⁻¹^2 := by nlinarith
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hx0.le)).mp
  rw [Real.sq_sqrt hsi,div_pow,Real.sq_sqrt hs.le]
  field_simp

/-- `|sin z|² = sin² (Re z) + sinh² (Im z)` for every complex `z`. -/
lemma Trigonometric.norm_sq_sin (z : ℂ) : ‖Complex.sin
    z‖^2=(Real.sin z.re)^2+(Real.sinh z.im)^2 := by
  rw [Complex.sq_norm]
  conv_lhs => rw [← Complex.re_add_im z,Complex.sin_add_mul_I]
  simp [Complex.normSq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  linear_combination (Real.sinh z.im)^2*(Real.sin_sq_add_cos_sq z.re) +
      (Real.sin z.re)^2*(Real.cosh_sq_sub_sinh_sq z.im)

/-- `|cos z|² = cos² (Re z) + sinh² (Im z)` for every complex `z`. -/
lemma Trigonometric.norm_sq_cos (z : ℂ) : ‖Complex.cos
    z‖^2=(Real.cos z.re)^2+(Real.sinh z.im)^2 := by
  rw [Complex.sq_norm]
  conv_lhs => rw [← Complex.re_add_im z,Complex.cos_add_mul_I]
  simp [Complex.normSq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  linear_combination (Real.sinh z.im)^2*(Real.sin_sq_add_cos_sq z.re) +
      (Real.cos z.re)^2*(Real.cosh_sq_sub_sinh_sq z.im)

/-- Real sign, including zero, used in the DLMF branch and table formulas. -/
@[expose]
def trigRealSign (x : ℝ) : ℝ := if 0<x then 1 else if x<0 then -1 else 0

/-- The defining equation of `trigRealSign`. -/
theorem trigRealSign_def (x : ℝ) :
    trigRealSign x = if 0<x then 1 else if x<0 then -1 else 0 := rfl

/-- DLMF 4.18.E3: cos le sinc le one. -/
@[dlmf 4.18.E3]
theorem cos_le_sinc_le_one {x : ℝ} (hx : 0≤x) (hπ : x≤π) :
    Real.cos x ≤ Real.sinc x ∧ Real.sinc x≤1 := by
  refine ⟨?_,Real.sinc_le_one x⟩
  by_cases h : x<π/2
  · exact Real.cos_le_sinc (by rwa [abs_of_nonneg hx])
  · have hcos : Real.cos x≤0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt h) (by linarith [Real.pi_pos])
    have hsinc : 0≤Real.sinc x := by
      by_cases hx0 : x=0
      · simp [hx0]
      · rw [Real.sinc_of_ne_zero hx0]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hπ) hx
    exact hcos.trans hsinc

/-- The cubic Taylor bound gives the parabolic lower bound on the left half. -/
private lemma pi_mul_mul_one_sub_lt_sin_pi_mul {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1/2) :
    π * (x * (1 - x)) < Real.sin (π * x) := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have hu : 0 < π * x := mul_pos hp hx
  have hc := Real.sin_gt_sub_cube hu
  have h6 : π * x * π ≤ 6 := by nlinarith
  have hb : (π * x)^3 / 6 ≤ π * x^2 := by
    have := mul_le_mul_of_nonneg_left h6 (sq_nonneg (π * x))
    have e1 : (π * x)^3 / 6 = (π * x)^2 * (π * x * π) / (6 * π) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- Chord bound for sine on `[0, π/4]`. -/
private lemma chord_mul_le_sin {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ π/4) :
    2 * Real.sqrt 2 / π * w ≤ Real.sin w := by
  have hp := Real.pi_pos
  set t := w / (π/4) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hw
  have hc := (strictConcaveOn_sin_Icc.concaveOn).2 (show (0:ℝ) ∈ Icc 0 π by simp; linarith)
    (show π/4 ∈ Icc 0 π by simp; constructor <;> linarith) (show 0 ≤ 1 - t by linarith) ht0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hc
  have he : t * (π/4) = w := by rw [ht]; field_simp
  rw [he] at hc
  have : 2 * Real.sqrt 2 / π * w = t * (Real.sqrt 2 / 2) := by rw [ht]; field_simp; ring
  linarith

/-- The parabolic upper bound for `sin (π x)`. -/
private lemma sin_pi_mul_le_four_mul_mul_one_sub {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Real.sin (π * x) ≤ 4 * (x * (1 - x)) := by
  have hp := Real.pi_pos
  set v := π * x - π / 2 with hv
  have hsv : Real.sin (π * x) = Real.cos v := by
    rw [hv, Real.cos_sub_pi_div_two]
  have habs : |v| ≤ π / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  set w := |v| / 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hwπ : w ≤ π / 4 := by rw [hw]; linarith
  have hch := chord_mul_le_sin hw0 hwπ
  have hs2 : Real.sin (v/2) ^ 2 = Real.sin w ^ 2 := by
    rw [hw]
    rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have hcos : Real.cos v = 1 - 2 * Real.sin (v/2) ^ 2 := by
    have h2 := Real.sin_sq_add_cos_sq (v/2)
    rw [show v = 2 * (v/2) by ring, Real.cos_two_mul]
    rw [show 2 * (v/2) / 2 = v/2 by ring]
    linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlow : (2 * Real.sqrt 2 / π * w)^2 ≤ Real.sin w ^ 2 := by
    have h0 : 0 ≤ 2 * Real.sqrt 2 / π * w := by positivity
    nlinarith
  have hval : (2 * Real.sqrt 2 / π * w)^2 = 2 * v^2 / π^2 := by
    rw [hw, mul_pow, div_pow, mul_pow, hsq, div_pow, sq_abs]; field_simp
  rw [hsv, hcos, hs2]
  have : 4 * (x * (1 - x)) = 1 - 4 * v^2 / π^2 := by rw [hv]; field_simp; ring
  rw [this]
  have : 2 * v^2 / π^2 ≤ Real.sin w ^ 2 := hval ▸ hlow
  have e : 4 * v^2 / π^2 = 2 * (2 * v^2 / π^2) := by ring
  rw [e]
  linarith

/-- DLMF 4.18.E4: sine parabolic bounds. -/
@[dlmf 4.18.E4]
theorem sine_parabolic_bounds {x : ℝ} (hx : 0<x) (h1 : x<1) :
    π < Real.sin (π*x)/(x*(1-x)) ∧ Real.sin (π*x)/(x*(1-x))≤4 := by
  have hd : 0 < x * (1 - x) := mul_pos hx (by linarith)
  constructor
  · rw [lt_div_iff₀ hd]
    rcases le_or_gt x (1/2) with h | h
    · exact pi_mul_mul_one_sub_lt_sin_pi_mul hx h
    · have := pi_mul_mul_one_sub_lt_sin_pi_mul (x := 1 - x) (by linarith) (by linarith)
      rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub] at this
      linarith [show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
  · rw [div_le_iff₀ hd]
    linarith [sin_pi_mul_le_four_mul_mul_one_sub hx h1]

/-- DLMF 4.18.E5: sinh im le norm sin le cosh im. -/
@[dlmf 4.18.E5]
theorem sinh_im_le_norm_sin_le_cosh_im (z : ℂ) :
    |Real.sinh z.im| ≤ ‖Complex.sin z‖ ∧ ‖Complex.sin z‖≤Real.cosh z.im := by
  have hn:=Trigonometric.norm_sq_sin z
  have hc:=Real.cosh_sq_sub_sinh_sq z.im
  have hs:=Real.sin_sq_add_cos_sq z.re
  have hp:=norm_nonneg (Complex.sin z)
  have hcp:=Real.cosh_pos z.im
  have ha:=abs_nonneg (Real.sinh z.im)
  have hasq:=sq_abs (Real.sinh z.im)
  constructor <;> nlinarith [sq_nonneg (Real.sin z.re),sq_nonneg (Real.cos z.re)]

/-- DLMF 4.18.E6: sinh im le norm cos le cosh im. -/
@[dlmf 4.18.E6]
theorem sinh_im_le_norm_cos_le_cosh_im (z : ℂ) :
    |Real.sinh z.im| ≤ ‖Complex.cos z‖ ∧ ‖Complex.cos z‖≤Real.cosh z.im := by
  have hn:=Trigonometric.norm_sq_cos z
  have hc:=Real.cosh_sq_sub_sinh_sq z.im
  have hs:=Real.sin_sq_add_cos_sq z.re
  have hp:=norm_nonneg (Complex.cos z)
  have hcp:=Real.cosh_pos z.im
  have ha:=abs_nonneg (Real.sinh z.im)
  have hasq:=sq_abs (Real.sinh z.im)
  constructor <;> nlinarith [sq_nonneg (Real.sin z.re),sq_nonneg (Real.cos z.re)]

/-- DLMF 4.18.E7: norm csc le csch im. -/
@[dlmf 4.18.E7]
theorem norm_csc_le_csch_im {z : ℂ} (hz : z.im≠0) :
    ‖csc z‖ ≤ (Real.sinh |z.im|)⁻¹ := by
  rw [csc,norm_inv]
  have hpos : 0 < |Real.sinh z.im| := abs_pos.mpr (Real.sinh_ne_zero.mpr hz)
  have h := (sinh_im_le_norm_sin_le_cosh_im z).1
  have habs : Real.sinh |z.im|=|Real.sinh z.im| := by
    rcases le_or_gt 0 z.im with hp|hn
    · rw [abs_of_nonneg hp,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hp)]
    · rw [abs_of_neg hn,Real.sinh_neg,abs_of_neg (Real.sinh_neg_iff.mpr hn)]
  rw [habs]
  exact inv_anti₀ hpos h

/-- DLMF 4.18.E8: norm cos le cosh norm. -/
@[dlmf 4.18.E8]
theorem norm_cos_le_cosh_norm (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh ‖z‖ := by
  apply (Complex.hasSum_cos z).norm_le_of_bounded (Real.hasSum_cosh ‖z‖)
  intro n
  simp [norm_pow]

/-- DLMF 4.18.E9: norm sin le sinh norm. -/
@[dlmf 4.18.E9]
theorem norm_sin_le_sinh_norm (z : ℂ) : ‖Complex.sin z‖ ≤ Real.sinh ‖z‖ := by
  apply (Complex.hasSum_sin z).norm_le_of_bounded (Real.hasSum_sinh ‖z‖)
  intro n
  simp [norm_pow]

/-- DLMF 4.18.E10: trig unit disc bounds. -/
@[dlmf 4.18.E10]
theorem Trigonometric.unit_disc_bounds {z : ℂ} (hz : ‖z‖<1) :
    ‖Complex.cos z‖<2 ∧ ‖Complex.sin z‖≤(6/5:ℝ)*‖z‖ := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hn := norm_nonneg z
  constructor
  · refine (norm_cos_le_cosh_norm z).trans_lt ?_
    have hm : Real.cosh ‖z‖ ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh]; simp [abs_of_nonneg hn]; linarith
    refine hm.trans_lt ?_
    rw [Real.cosh_eq, Real.exp_neg]
    have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  · have hs : HasSum (fun n : ℕ => ‖z‖ * (1:ℝ)^(2*n+1)/(2*n+1).factorial) (‖z‖*Real.sinh 1) := by
      simpa [div_eq_mul_inv] using (Real.hasSum_sinh 1).mul_left ‖z‖
    have hb : ‖Complex.sin z‖ ≤ ‖z‖*Real.sinh 1 := by
      apply (Complex.hasSum_sin z).norm_le_of_bounded hs
      intro n
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast,
        one_mul, mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [pow_succ]
      calc ‖z‖ ^ (2*n) * ‖z‖ ≤ 1 * ‖z‖ := by
            gcongr; exact pow_le_one₀ hn hz.le
        _ = ‖z‖ := one_mul _
    refine hb.trans ?_
    rw [mul_comm]
    gcongr
    rw [Real.sinh_eq, Real.exp_neg]
    have : (0.3678794 : ℝ) < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    linarith

/-- The cosine has no zeros in the open disk of radius `π/2`. -/
private lemma cos_ne_zero_of_norm_lt_pi_div_two {z : ℂ} (hz : ‖z‖ < π/2) : Complex.cos z ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hn : ‖z‖ = |2*(k:ℝ)+1| * π / 2 := by
    rw [hk, show (2*(k:ℂ)+1)*π/2 = ((((2*k+1:ℝ))*π/2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  have h1 : (1:ℝ) ≤ |2*(k:ℝ)+1| := by
    have : (1:ℤ) ≤ |2*k+1| := by rcases abs_cases (2*k+1) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact_mod_cast this
  rw [hn] at hz
  nlinarith [Real.pi_pos]

/-- DLMF 4.19.E5: hasSum sec euler. -/
@[dlmf 4.19.E5]
theorem hasSum_sec_euler {z : ℂ} (hz : ‖z‖<π/2) :
    HasSum (fun n : ℕ => (-1:ℂ)^n*(eulerNumber (2*n):ℂ)*z^(2*n)/(2*n)!) (sec z) := by
  let c : ℕ → ℂ := fun m => if Even m then (-1:ℂ)^(m/2)*(eulerNumber m:ℂ)/(m)! else 0
  have hconv : ∀ w : ℂ, (fun m => c m * w^m) =
      fun m => if Even m then (fun n : ℕ => (-1:ℂ)^n*(eulerNumber (2*n):ℂ)*w^(2*n)/(2*n)!) (m/2)
        else 0 := by
    intro w; funext m
    by_cases hm : Even m
    · obtain ⟨k, rfl⟩ := hm
      simp only [c, show k + k = 2*k by ring, even_two_mul, ite_true,
        Nat.mul_div_cancel_left k two_pos]
      ring
    · simp [c, hm]
  have hf : DifferentiableOn ℂ sec (Metric.ball 0 (π/2)) := by
    intro w hw
    have hw' : ‖w‖ < π/2 := by simpa using hw
    exact ((Complex.differentiableAt_cos).inv
        (cos_ne_zero_of_norm_lt_pi_div_two hw')).differentiableWithinAt
  have hsmall : ∀ w : ℂ, ‖w‖ < 1/2 → HasSum (fun m => c m * w^m) (sec w) := by
    intro w hw
    rw [hconv]
    exact Complex.hasSum_ite_even_iff.mpr (Polynomial.hasSum_eulerNumber_sec hw)
  have h := Complex.hasSum_pow_of_differentiableOn_ball (by norm_num) hf hsmall hz
  rw [hconv] at h
  exact Complex.hasSum_ite_even_iff.mp h

/-- Solutions of `f' = c f` on a preconnected open set are multiples of `exp (c z)`. -/
private lemma exists_eq_mul_exp_of_hasDerivAt_eq_mul {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ z∈U, HasDerivAt f (c*f z) z) : ∃ C : ℂ, ∀ z∈U, f z = C*Complex.exp (c*z) := by
  have hk : ∀ z∈U, HasDerivAt (fun z => f z*Complex.exp (-(c*z))) 0 z := by
    intro z hz
    have he : HasDerivAt (fun z => Complex.exp (-(c*z))) (Complex.exp (-(c*z))*(-c)) z := by
      have := ((hasDerivAt_id z).const_mul c).neg.cexp
      simpa using this
    have := (hf z hz).mul he
    convert this using 1; ring
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hc
    (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hk z hz).deriv)
  refine ⟨C, fun z hz => ?_⟩
  have := hC z hz
  rw [← this, mul_assoc, ← Complex.exp_add]; simp

/-- On a preconnected open set, a product of analytic functions vanishes only if a factor does. -/
private lemma eqOn_zero_or_eqOn_zero_of_mul_eq_zero {U : Set ℂ} (hc : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀∈U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsOpen U)
    (h : ∀ z∈U, f z*g z=0) : (∀ z∈U, f z=0) ∨ (∀ z∈U, g z=0) := by
  have hev : (f*g) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU.mem_nhds hz₀] with z hz using h z hz
  have htop : analyticOrderAt (f*g) z₀ = ⊤ := analyticOrderAt_eq_top.mpr hev
  rw [analyticOrderAt_mul (hf z₀ hz₀) (hg z₀ hz₀)] at htop
  rcases WithTop.add_eq_top.mp htop with h1 | h1
  · left
    exact fun z hz => (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz₀
      (analyticOrderAt_eq_top.mp h1)) hz
  · right
    exact fun z hz => (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz₀
      (analyticOrderAt_eq_top.mp h1)) hz

/-- An analytic solution of `g' = h g` vanishing at one point vanishes identically. -/
private lemma eqOn_zero_of_deriv_eq_mul {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {g h : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hd : ∀ z∈U, deriv g z=h z*g z) {z₀ : ℂ} (hz₀ : z₀∈U) (h0 : g z₀=0) :
    ∀ z∈U, g z=0 := by
  have hev : deriv g =ᶠ[𝓝 z₀] h*g := by
    filter_upwards [hU.mem_nhds hz₀] with z hz using hd z hz
  have h1 := (hg z₀ hz₀).analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at h1
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (hh z₀ hz₀) (hg z₀ hz₀)] at h1
  have htop : analyticOrderAt g z₀ = ⊤ := by
    generalize analyticOrderAt g z₀ = n at h1
    generalize analyticOrderAt h z₀ = m at h1
    cases n with
    | top => rfl
    | coe n =>
      exfalso
      cases m with
      | top => simp at h1
      | coe m =>
        have : ((m + n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) := by push_cast; exact h1
        have := Nat.cast_injective this
        omega
  exact fun z hz => (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz₀
    (analyticOrderAt_eq_top.mp htop)) hz

/-- DLMF 4.20.E12: trig linear ode general. -/
@[dlmf 4.20.E12]
theorem Trigonometric.linear_ode_general {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {a : ℂ} (ha : a≠0) {w : ℂ→ℂ} (hw : AnalyticOnNhd ℂ w U)
        (h : ∀ z∈U, deriv (deriv w) z+a^2*w z=0) :
    ∃ A B : ℂ,∀ z∈U,w z=A*Complex.cos (a*z)+B*Complex.sin (a*z) := by
  have hw' := hw.deriv
  have d0 : ∀ z∈U, HasDerivAt w (deriv w z) z := fun z hz => (hw z hz).differentiableAt.hasDerivAt
  have d1 : ∀ z∈U, HasDerivAt (deriv w) (-(a^2*w z)) z := fun z hz => by
    have := (hw' z hz).differentiableAt.hasDerivAt
    rwa [show deriv (deriv w) z = -(a^2*w z) by linear_combination h z hz] at this
  obtain ⟨C₁, hC₁⟩ := exists_eq_mul_exp_of_hasDerivAt_eq_mul hU hc
      (f := fun z => deriv w z + I*a*w z) (c := I*a)
    (fun z hz => by
      convert (d1 z hz).add ((d0 z hz).const_mul (I*a)) using 1
      linear_combination (a^2)*(w z)*Complex.I_sq)
  obtain ⟨C₂, hC₂⟩ := exists_eq_mul_exp_of_hasDerivAt_eq_mul hU hc
      (f := fun z => deriv w z - I*a*w z) (c := -(I*a))
    (fun z hz => by
      convert (d1 z hz).sub ((d0 z hz).const_mul (I*a)) using 1
      linear_combination (a^2)*(w z)*Complex.I_sq)
  refine ⟨(C₁-C₂)/(2*I*a), (C₁+C₂)/(2*a), fun z hz => ?_⟩
  have e1 := hC₁ z hz
  have e2 := hC₂ z hz
  have hI : I ≠ 0 := Complex.I_ne_zero
  have ex1 : Complex.exp (I*a*z) = Complex.cos (a*z) + Complex.sin (a*z)*I := by
    rw [← Complex.exp_mul_I]; ring_nf
  have ex2 : Complex.exp (-(I*a)*z) = Complex.cos (a*z) - Complex.sin (a*z)*I := by
    rw [show -(I*a)*z = -(a*z)*I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [ex1] at e1; rw [ex2] at e2
  field_simp
  linear_combination e1 - e2

/-- Every point of the unit "circle" `p^2+q^2=1` is `(cos c, sin c)` for some complex `c`. -/
private lemma exists_cos_eq_sin_eq_of_sq_add_sq_eq_one {p q : ℂ} (h : p^2+q^2=1) :
    ∃ c : ℂ, Complex.cos c=p ∧ Complex.sin c=q := by
  have hpq : (p+I*q)*(p-I*q) = 1 := by linear_combination h - q^2*Complex.I_sq
  have hne : p+I*q ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  refine ⟨-I*Complex.log (p+I*q), ?_⟩
  have e1 : Complex.exp ((-I*Complex.log (p+I*q))*I) = p+I*q := by
    rw [show (-I*Complex.log (p+I*q))*I = -(I*I)*Complex.log (p+I*q) by ring, Complex.I_mul_I,
      neg_neg, one_mul, Complex.exp_log hne]
  have e2 : Complex.exp (-(-I*Complex.log (p+I*q))*I) = p-I*q := by
    rw [show -(-I*Complex.log (p+I*q))*I = -((-I*Complex.log (p+I*q))*I) by ring,
      Complex.exp_neg, e1]
    exact (eq_comm.mp (eq_inv_of_mul_eq_one_right hpq))
  rw [Complex.exp_mul_I] at e1
  rw [show -(-I*Complex.log (p+I*q))*I = (-(-I*Complex.log (p+I*q)))*I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg] at e2
  constructor
  · linear_combination (e1 + e2)/2
  · have hI : I ≠ 0 := Complex.I_ne_zero
    have : Complex.sin (-I*Complex.log (p+I*q)) * (2*I) = q*(2*I) := by
      linear_combination (e1 - e2)
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hI) this

/-- The energy equation has the displayed sine family and two singular constant solutions. -/
@[dlmf 4.20.E13]
theorem Trigonometric.energy_ode_general {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hne : U.Nonempty)
    {a : ℂ} (ha : a≠0) {w : ℂ→ℂ} (hw : AnalyticOnNhd ℂ w U)
        (h : ∀ z∈U, (deriv w z)^2+a^2*(w z)^2=1) :
    (∃ c : ℂ,∀ z∈U,w z=Complex.sin (a*z+c)/a) ∨
      (∀ z∈U,w z=a⁻¹) ∨ (∀ z∈U,w z= -a⁻¹) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hw' := hw.deriv
  have hw'' := hw'.deriv
  have hprod : ∀ z∈U, deriv w z*(deriv (deriv w) z+a^2*w z)=0 := by
    intro z hz
    have d0 := (hw z hz).differentiableAt.hasDerivAt
    have d1 := (hw' z hz).differentiableAt.hasDerivAt
    have hE := (d1.pow 2).add ((d0.pow 2).const_mul (a^2))
    have hE0 : HasDerivAt (fun z => (deriv w z)^2+a^2*(w z)^2) 0 z := by
      apply (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz] with y hy using h y hy
    have := hE.unique hE0
    simp only [Nat.cast_ofNat] at this
    linear_combination this/2
  rcases eqOn_zero_or_eqOn_zero_of_mul_eq_zero hc hz₀ hw'
      (hw''.add (analyticOnNhd_const.mul hw)) hU hprod
    with h0 | h0
  · right
    obtain ⟨k, hk⟩ := hU.exists_is_const_of_deriv_eq_zero hc hw.differentiableOn
      (fun z hz => h0 z hz)
    have hk2 : (a*k-1)*(a*k+1) = 0 := by
      have := h z₀ hz₀; rw [h0 z₀ hz₀, hk z₀ hz₀] at this; linear_combination this
    rcases mul_eq_zero.mp hk2 with e | e
    · left; intro z hz; rw [hk z hz]; field_simp; linear_combination e
    · right; intro z hz; rw [hk z hz]; field_simp; linear_combination e
  · left
    obtain ⟨A, B, hAB⟩ := Trigonometric.linear_ode_general hU hc ha hw
      (fun z hz => by simpa using h0 z hz)
    have hder : ∀ z∈U, deriv w z = a*(-A*Complex.sin (a*z)+B*Complex.cos (a*z)) := by
      intro z hz
      have heq : w =ᶠ[𝓝 z] fun z => A*Complex.cos (a*z)+B*Complex.sin (a*z) := by
        filter_upwards [hU.mem_nhds hz] with y hy using hAB y hy
      rw [heq.deriv_eq]
      have := (((hasDerivAt_id z).const_mul a).ccos.const_mul A).add
        (((hasDerivAt_id z).const_mul a).csin.const_mul B)
      have e : ((fun y => A * Complex.cos (a * id y)) + fun y => B * Complex.sin (a * id y)) =
          fun z => A*Complex.cos (a*z)+B*Complex.sin (a*z) := by ext; simp
      rw [e] at this
      rw [this.deriv]; simp; ring
    have hn : (a*B)^2+(a*A)^2 = 1 := by
      have := h z₀ hz₀
      rw [hder z₀ hz₀, hAB z₀ hz₀] at this
      linear_combination this - a^2*(A^2+B^2)*Complex.sin_sq_add_cos_sq (a*z₀)
    obtain ⟨c, hc1, hc2⟩ := exists_cos_eq_sin_eq_of_sq_add_sq_eq_one hn
    refine ⟨c, fun z hz => ?_⟩
    rw [hAB z hz, Complex.sin_add, hc1, hc2]
    field_simp
    ring

/-- The Riccati equation has the displayed tangent family and two omitted constant solutions. -/
@[dlmf 4.20.E14]
theorem Trigonometric.riccati_ode_general {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hne : U.Nonempty)
    {a : ℂ} (ha : a≠0) {w : ℂ→ℂ} (hw : AnalyticOnNhd ℂ w U) (h : ∀ z∈U,deriv w z-a^2*(w z)^2=1) :
    (∃ c : ℂ,∀ z∈U,Complex.cos (a*z+c)≠0 ∧ w z=Complex.tan (a*z+c)/a) ∨
      (∀ z∈U,w z=I/a) ∨ (∀ z∈U,w z= -I/a) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hI : I ≠ 0 := Complex.I_ne_zero
  have hd : ∀ z∈U, HasDerivAt w ((1-I*a*w z)*(1+I*a*w z)) z := by
    intro z hz
    have := (hw z hz).differentiableAt.hasDerivAt
    convert this using 1
    linear_combination (-(h z hz)) - a^2*(w z)^2*Complex.I_sq
  have hg1 : AnalyticOnNhd ℂ (fun z => 1-I*a*w z) U :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul hw)
  have hg2 : AnalyticOnNhd ℂ (fun z => 1+I*a*w z) U :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul hw)
  have dg1 : ∀ z∈U, HasDerivAt (fun z => 1-I*a*w z) ((-I*a*(1+I*a*w z))*(1-I*a*w z)) z := by
    intro z hz
    convert ((hd z hz).const_mul (I*a)).const_sub 1 using 1; ring
  have dg2 : ∀ z∈U, HasDerivAt (fun z => 1+I*a*w z) ((I*a*(1-I*a*w z))*(1+I*a*w z)) z := by
    intro z hz
    convert ((hd z hz).const_mul (I*a)).const_add 1 using 1; ring
  by_cases h1 : ∃ z∈U, 1-I*a*w z = 0
  · right; right
    obtain ⟨z₁, hz₁, h1⟩ := h1
    have := eqOn_zero_of_deriv_eq_mul hU hc hg1
      ((analyticOnNhd_const.mul hg2) : AnalyticOnNhd ℂ (fun z => -I*a*(1+I*a*w z)) U)
      (fun z hz => (dg1 z hz).deriv) hz₁ h1
    intro z hz
    have e := this z hz
    field_simp
    linear_combination I*e + (a*w z)*Complex.I_sq
  by_cases h2 : ∃ z∈U, 1+I*a*w z = 0
  · right; left
    obtain ⟨z₁, hz₁, h2⟩ := h2
    have := eqOn_zero_of_deriv_eq_mul hU hc hg2
      ((analyticOnNhd_const.mul hg1) : AnalyticOnNhd ℂ (fun z => I*a*(1-I*a*w z)) U)
      (fun z hz => (dg2 z hz).deriv) hz₁ h2
    intro z hz
    have e := this z hz
    field_simp
    linear_combination (-I)*e + (a*w z)*Complex.I_sq
  left
  push Not at h1 h2
  have dq : ∀ z∈U, HasDerivAt (fun z => (1+I*a*w z)/(1-I*a*w z))
      ((2*I*a)*((1+I*a*w z)/(1-I*a*w z))) z := by
    intro z hz
    convert (dg2 z hz).div (dg1 z hz) (h1 z hz) using 1
    field_simp
    ring
  obtain ⟨C, hC⟩ := exists_eq_mul_exp_of_hasDerivAt_eq_mul hU hc dq
  have hC0 : C ≠ 0 := by
    intro h0
    have := hC z₀ hz₀
    rw [h0, zero_mul, div_eq_zero_iff] at this
    rcases this with e | e
    · exact h2 z₀ hz₀ e
    · exact h1 z₀ hz₀ e
  refine ⟨Complex.log C/(2*I), fun z hz => ?_⟩
  set θ := a*z+Complex.log C/(2*I)
  have hE : (Complex.cos θ + Complex.sin θ*I)^2 = C*Complex.exp (2*I*a*z) := by
    rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_log hC0, ← Complex.exp_add]
    congr 1
    simp only [θ]; field_simp; ring_nf
  have key := hC z hz
  rw [← hE, div_eq_iff (h1 z hz)] at key
  have hsc := Complex.sin_sq_add_cos_sq θ
  have hu : (Complex.cos θ + Complex.sin θ*I)*(Complex.cos θ - Complex.sin θ*I) = 1 := by
    linear_combination hsc - (Complex.sin θ)^2*Complex.I_sq
  have hu0 : Complex.cos θ + Complex.sin θ*I ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have main : (2*I*(Complex.cos θ + Complex.sin θ*I))*(a*w z*Complex.cos θ -
      Complex.sin θ) = 0 := by
    have hP1 : 1 + (Complex.cos θ + Complex.sin θ*I)^2 =
        2*Complex.cos θ*(Complex.cos θ + Complex.sin θ*I) := by
      linear_combination -hsc + (Complex.sin θ)^2*Complex.I_sq
    have hP2 : 1 - (Complex.cos θ + Complex.sin θ*I)^2 =
        -2*Complex.sin θ*I*(Complex.cos θ + Complex.sin θ*I) := by
      linear_combination -hsc + (Complex.sin θ)^2*Complex.I_sq
    linear_combination key - hP2 - I*a*w z*hP1
  have m2 := (mul_eq_zero.mp main).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hI) hu0)
  have hcos : Complex.cos θ ≠ 0 := by
    intro h0
    rw [h0] at m2 hsc
    have : Complex.sin θ = 0 := by linear_combination -m2
    rw [this] at hsc; norm_num at hsc
  refine ⟨hcos, ?_⟩
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination m2

/-- The linear oscillator equation, with a nonzero complex frequency. -/
@[expose,
  dlmf 4.20.E9]
def IsTrigLinearSolution (a : ℂ) (w : ℂ→ℂ) (U : Set ℂ) : Prop :=
  ∀ z∈U,deriv (deriv w) z+a^2*w z=0

end DLMF.Elementary
end
