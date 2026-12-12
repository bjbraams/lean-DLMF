/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMF.Legendre.Basic.Associated
import DLMFMathlib.Analysis.ODE.SturmCount
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMF.Legendre.Associated.Wronskians
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Topology.Algebra.Polynomial
import DLMFMathlib.Analysis.Calculus.Deriv.Sign
public import DLMF.Legendre.SturmComparison

/-!
# Zero counts of Ferrers functions by Sturm comparison

The real zero counts of DLMF §14.16(ii). The Ferrers functions of real parameters satisfy the
self-adjoint equation `((1-x²)y')' + (ν(ν+1) - μ²/(1-x²)) y = 0` on `(-1, 1)`
(`LegendreSturm.ferrersP_solution`), so the Sturm comparison theorems for Legendre-type
equations in `DLMF.Legendre.SturmComparison` apply, with the polynomial cases as comparison
functions.

## Main definitions

* `LegendreSturm.polynomialConst`: the normalizing constant `B` of the polynomial case.

## Main results

* `LegendreSturm.ferrersP_polynomial`: the polynomial cases
  `𝖯^{-m}_{m+j}(x) = B (1-x²)^{m/2} C_j^{(m+1/2)}(x)`.
* `LegendreSturm.ferrersP_solution`: the real form of the associated Legendre equation.
* `LegendreSturm.ferrersP_simple`, `LegendreSturm.ferrersP_near_one`: zeros of `𝖯^{-m}_ν` are
  simple, and there are none near `1`.
* `LegendreSturm.ferrersP_neg_order_zero_count`: `𝖯^{-m}_ν` (`m ≥ 0`, `ν ≥ -1/2`) has exactly
  `max(⌈ν - m⌉, 0)` zeros in `(-1, 1)` (DLMF §14.16(ii)).

## Implementation notes

The comparison functions are the polynomial cases, obtained from DLMF 14.3.1 and Euler's
transformation 15.8.1, whose zeros are those of the Gegenbauer polynomial
(`ultrasphericalPolynomial_zeros_Ioo`, DLMF §18.16(i)). Simplicity of the zeros follows from the
Wronskians DLMF 14.2.3–14.2.4. The zero count needs no continuity in the parameters. Helper names
live in the namespace `LegendreSturm`.
-/

public noncomputable section

open Set Filter Topology

namespace DLMF.Legendre

section Ferrers

open Complex DLMF.Hypergeometric DLMF.OrthogonalPolynomials
open scoped Real Nat

/-- The normalizing constant in `𝖯^{-m}_{m+j} = B (1-x²)^{m/2} C_j^{(m+1/2)}`. -/
@[expose]
noncomputable def LegendreSturm.polynomialConst (m : ℝ) (j : ℕ) : ℝ :=
  j ! / (2 ^ m * Real.Gamma (m + 1) * (ascPochhammer ℝ j).eval (2 * m + 1))

/-- The defining equation of `polynomialConst`. -/
theorem LegendreSturm.polynomialConst_def (m : ℝ) (j : ℕ) :
    polynomialConst m j = j ! / (2 ^ m * Real.Gamma (m + 1) * (ascPochhammer ℝ j).eval (2 * m + 1))
      :=
  rfl

/-- The normalizing constant of the polynomial case is positive. -/
theorem LegendreSturm.polynomialConst_pos {m : ℝ} (hm : 0 ≤ m) (j : ℕ) : 0 <
    LegendreSturm.polynomialConst m j := by
  unfold LegendreSturm.polynomialConst
  have h1 : 0 < (ascPochhammer ℝ j).eval (2 * m + 1) := ascPochhammer_pos _ _ (by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < m + 1 by linarith)
  have h3 : (0:ℝ) < 2 ^ m := Real.rpow_pos_of_pos (by norm_num) m
  positivity

/-- **Polynomial case.** `𝖯^{-m}_{m+j}(x) = B (1-x²)^{m/2} C_j^{(m+1/2)}(x)` for `m ≥ 0`. -/
theorem LegendreSturm.ferrersP_polynomial {m : ℝ} (hm : 0 ≤ m) (j : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x =
      ((LegendreSturm.polynomialConst m j * (1 - x ^ 2) ^ (m / 2) *
        (ultrasphericalRealPolynomial (m + 1 / 2) j).eval x : ℝ) : ℂ) := by
  have ht : ((1:ℂ) - x) / 2 ∈ cutPlane := by
    rw [mem_cutPlane, show (1:ℂ) - (1 - (x:ℂ)) / 2 = (((1 + x) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Or.inl (by simp only [ofReal_re]; linarith [hx.1])
  have htn : ‖((1:ℂ) - x) / 2‖ < 1 := by
    rw [show ((1:ℂ) - x) / 2 = (((1 - x) / 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hc : ∀ k : ℕ, (1 : ℂ) + m ≠ -(k : ℂ) := fun k h => by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hU := eval_ultrasphericalRealPolynomial (show -1/2 < m + 1/2 by linarith) j x
  unfold ultrasphericalPolynomial at hU
  unfold ferrersP
  rw [regularizedGaussHypergeometric_euler _ _ _ ht,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ htn]
  have e1 : (1:ℂ) - ((-m:ℝ):ℂ) - (((m + j:ℝ):ℂ) + 1) - -((m + j:ℝ):ℂ) = ((-(-m):ℝ):ℂ) := by
    push_cast; ring
  have e2 : (1:ℂ) - ((-m:ℝ):ℂ) - (((m + j:ℝ):ℂ) + 1) = -(j:ℂ) := by push_cast; ring
  have e3 : (1:ℂ) - ((-m:ℝ):ℂ) - -((m + j:ℝ):ℂ) = (j:ℂ) + 2 * ((m + 1/2 : ℝ) : ℂ) := by
    push_cast; ring
  have e4 : (1:ℂ) - ((-m:ℝ):ℂ) = ((m + 1/2 : ℝ) : ℂ) + 1/2 := by push_cast; ring
  rw [e1, e2, e3, e4, regularizedGaussHypergeometricFun_eq_div_Gamma
      (by rw [← e4]; push_cast; simpa [sub_neg_eq_add] using hc)]
  have hg := ferrers_quadratic_gauge ((-m:ℝ):ℂ) hx
  rw [show (1:ℂ) - (1 - (x:ℂ)) / 2 = (1 + (x:ℂ)) / 2 by ring]
  rw [show 2 * ((m + 1/2 : ℝ) : ℂ) = ((2 * m + 1 : ℝ) : ℂ) by push_cast; ring,
    pochhammer_ofReal_eq_eval] at hU
  have hpoch : 0 < (ascPochhammer ℝ j).eval (2 * m + 1) := ascPochhammer_pos _ _ (by linarith)
  have hF : ₂F₁ (-(j:ℂ)) ((j:ℂ) + ((2 * m + 1 : ℝ) : ℂ)) (((m + 1/2 : ℝ) : ℂ) + 1/2)
      ((1 - (x:ℂ)) / 2) = (((ultrasphericalRealPolynomial (m + 1 / 2) j).eval x : ℝ) : ℂ) * j ! /
        (((ascPochhammer ℝ j).eval (2 * m + 1) : ℝ) : ℂ) := by
    rw [hU]
    have : (((ascPochhammer ℝ j).eval (2 * m + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpoch.ne'
    have hj : ((j ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp
  rw [show (2 : ℂ) * ((m + 1/2 : ℝ) : ℂ) = ((2 * m + 1 : ℝ) : ℂ) by push_cast; ring, hF,
    show ((- -m : ℝ) : ℂ) = -((-m : ℝ) : ℂ) by push_cast; ring, ← mul_assoc, hg,
    show (1:ℂ) - (x:ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show -((-m : ℝ) : ℂ) / 2 = ((m / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by nlinarith [hx.1, hx.2] : (0:ℝ) ≤ 1 - x ^ 2),
    show ((m + 1/2 : ℝ) : ℂ) + 1/2 = ((m + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ← ofReal_cpow (by norm_num : (0:ℝ) ≤ 2)]
  unfold LegendreSturm.polynomialConst
  have h2 := Real.Gamma_pos_of_pos (show 0 < m + 1 by linarith)
  have h3 : (0:ℝ) < 2 ^ m := Real.rpow_pos_of_pos (by norm_num) m
  rw [Real.rpow_neg (by norm_num)]
  push_cast
  field_simp

/-- Real form of the associated Legendre equation for the real parts of `𝖯^μ_ν`. -/
theorem LegendreSturm.ferrersP_solution (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t => (ferrersP ν μ t).re) (deriv (ferrersP ν μ) x).re x ∧
    HasDerivAt (fun t => (1 - t ^ 2) * (deriv (ferrersP ν μ) t).re)
      (-((ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2)) * (ferrersP ν μ x).re)) x := by
  obtain ⟨hd, f2, hf2, heq⟩ := ferrersP_isFerrersSolution ν μ x hx
  have hre : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' x → HasDerivAt (fun t => (g t).re) g'.re x :=
    fun h => by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
      simpa only [Function.comp_def, Complex.reCLM_apply] using h1
  refine ⟨hre hd.hasDerivAt, ?_⟩
  have h2 := ((hasDerivAt_id x).pow 2).const_sub 1 |>.mul (hre hf2)
  convert h2 using 1
  · funext t; simp
  have := congrArg Complex.re heq
  have e1 : (1 - (x:ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((ν:ℂ) * ((ν:ℂ) + 1) - (μ:ℂ) ^ 2 / (1 - (x:ℂ) ^ 2)) =
      ((ν * (ν + 1) - μ ^ 2 / (1 - x ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e2, e1, show (2:ℂ) * x = ((2 * x : ℝ) : ℂ) by push_cast; ring] at this
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at this
  simp only [id, Nat.cast_ofNat, Pi.pow_apply]
  norm_num
  linarith [this]

/-- A real-valued `𝖯^μ_ν` agrees with its real part, together with its derivative. -/
theorem LegendreSturm.ferrersP_real_data (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ν μ x = ((ferrersP ν μ x).re : ℂ) ∧
      deriv (ferrersP ν μ) x = ((deriv (ferrersP ν μ) x).re : ℂ) := by
  have hd := ((ferrersP_isFerrersSolution ν μ) x hx).1
  have hreal : ∀ᶠ y in 𝓝 x, (ferrersP ν μ y).im = 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => ferrersP_real ν μ hy
  have him : HasDerivAt (fun y => (ferrersP ν μ y).im) (deriv (ferrersP ν μ) x).im x := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
    simpa only [Function.comp_def, Complex.imCLM_apply] using h1
  have him0 : HasDerivAt (fun y => (ferrersP ν μ y).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hreal.mono fun y hy => hy)
  have h0 : (deriv (ferrersP ν μ) x).im = 0 := him.unique him0
  exact ⟨Complex.ext (by simp) (by simpa using ferrersP_real ν μ hx),
    Complex.ext (by simp) (by simp [h0])⟩

/-- The zeros of `𝖯^{-m}_ν` in `(-1, 1)` are simple (`m ≥ 0`, `ν ≥ -1/2`), by the Wronskians
DLMF 14.2.4 (with `𝖰^{-m}_ν`) and 14.2.3 (with `𝖯^{-m}_ν(-x)`). -/
theorem LegendreSturm.ferrersP_simple {ν m : ℝ} (hm : 0 ≤ m) (hν : -1/2 ≤ ν) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) (h0 : (ferrersP ν (-m : ℝ) x).re = 0) :
    (deriv (ferrersP ν (-m : ℝ)) x).re ≠ 0 := by
  intro h1
  obtain ⟨e0, e1⟩ := LegendreSturm.ferrersP_real_data ν (-m) hx
  rw [h0] at e0
  rw [h1] at e1
  simp only [Complex.ofReal_zero] at e0 e1
  have hx2 : (1 - (x:ℂ) ^ 2) ≠ 0 := by
    rw [show (1 - (x:ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (show (1 - x ^ 2) ≠ 0 by nlinarith [hx.1, hx.2])
  have hG2 : Gamma ((ν:ℂ) + m + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  by_cases hr : LegendreQRegular (ν:ℂ) ((-m:ℝ):ℂ)
  · have hW := wronskian_ferrersP_ferrersQ _ _ hr hx
    rw [ODE.wronskian, e0, e1] at hW
    simp only [zero_mul, mul_zero, sub_zero] at hW
    have hG1 : Gamma ((ν:ℂ) + ((-m:ℝ):ℂ) + 1) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun n hn => hr n ?_
      linear_combination hn
    have hG2' : Gamma ((ν:ℂ) - ((-m:ℝ):ℂ) + 1) ≠ 0 := by
      rw [show (ν:ℂ) - ((-m:ℝ):ℂ) + 1 = (ν:ℂ) + m + 1 by push_cast; ring]; exact hG2
    exact (div_ne_zero hG1 (mul_ne_zero hG2' hx2)) hW.symm
  · simp only [LegendreQRegular, not_forall, not_not] at hr
    obtain ⟨n, hn⟩ := hr
    have hW := wronskian_ferrersP_neg_order_reflection (ν:ℂ) (m:ℂ) hx
    rw [show -(m:ℂ) = ((-m:ℝ):ℂ) by push_cast; ring, ODE.wronskian, e0, e1] at hW
    simp only [zero_mul, mul_zero, sub_zero] at hW
    have hG1 : Gamma ((m:ℂ) - ν) ≠ 0 := by
      rw [show (m:ℂ) - ν = ((n + 1 : ℕ) : ℂ) by push_cast at hn ⊢; linear_combination -hn]
      exact Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    exact (div_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hG1 hG2) hx2)) hW.symm

/-- `((1+x)/(1-x))^{-m/2} ≤ (1-x²)^{m/2}` for `0 ≤ x < 1`, `m ≥ 0`. -/
theorem LegendreSturm.rpow_le {m x : ℝ} (hm : 0 ≤ m) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ((1 + x) / (1 - x)) ^ (-m / 2) ≤ (1 - x ^ 2) ^ (m / 2) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  rw [Real.rpow_def_of_pos (div_pos h1 h2), Real.rpow_def_of_pos (by nlinarith),
    Real.log_div h1.ne' h2.ne', show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
    Real.log_mul h2.ne' h1.ne']
  have : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Near `x = 1`, `𝖯^{-m}_ν` (`m ≥ 0`) has no zeros and is `O((1-x²)^{m/2})`. -/
theorem LegendreSturm.ferrersP_near_one (ν : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ s₀ < 1, ∃ M, ∀ x ∈ Ioo s₀ 1, (ferrersP ν (-m : ℝ) x).re ≠ 0 ∧
      |(ferrersP ν (-m : ℝ) x).re| ≤ M * (1 - x ^ 2) ^ (m / 2) := by
  set g : ℝ → ℂ := fun x => regularizedGaussHypergeometric ((ν:ℂ) + 1) (-(ν:ℂ)) (1 - ((-m:ℝ):ℂ))
    ((1 - (x:ℂ)) / 2) with hg
  have h0c : (0:ℂ) ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by simp)
  have hcont : ContinuousAt g 1 := by
    have h1 : ContinuousAt (fun x : ℝ => (1 - (x:ℂ)) / 2) 1 := by fun_prop
    have h2 : ((1:ℂ) - ((1:ℝ):ℂ)) / 2 = 0 := by simp
    have h3 := (analyticOnNhd_regularizedGaussHypergeometric ((ν:ℂ) + 1) (-(ν:ℂ)) (1 - ((-m:ℝ):ℂ)) 0
      h0c).continuousAt
    exact h3.comp_of_eq h1 h2
  have hc : ∀ k : ℕ, (1:ℂ) - ((-m:ℝ):ℂ) ≠ -(k:ℂ) := fun k h => by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hg1 : g 1 = ((Real.Gamma (1 + m))⁻¹ : ℝ) := by
    simp only [hg, ofReal_one, sub_self, zero_div]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ (by simp),
      regularizedGaussHypergeometricFun_eq_div_Gamma hc, ordinaryHypergeometric_zero,
      show (1:ℂ) - ((-m:ℝ):ℂ) = ((1 + m : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    push_cast; ring
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 + m by linarith)
  have hre1 : 0 < (g 1).re := by rw [hg1, ofReal_re]; positivity
  have hev : ∀ᶠ x in 𝓝 (1:ℝ), 0 < (g x).re ∧ ‖g x‖ < ‖g 1‖ + 1 := by
    have t1 := (Complex.continuous_re.continuousAt.comp hcont).eventually (lt_mem_nhds
      (show (g 1).re / 2 < (g 1).re by linarith))
    have t2 := (continuous_norm.continuousAt.comp hcont).eventually (gt_mem_nhds
      (show ‖g 1‖ < ‖g 1‖ + 1 by linarith))
    filter_upwards [t1, t2] with x h1 h2
    exact ⟨by simp only [Function.comp] at h1; linarith, h2⟩
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds hev)
  refine ⟨max l 0, max_lt hl (by norm_num), ‖g 1‖ + 1, fun x hx => ?_⟩
  have hxl : x ∈ Ioo l 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩
  have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx.1)
  obtain ⟨hgr, hgn⟩ := hsub hxl
  have hpos : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith [hx.2])
  have hrep : (ferrersP ν (-m : ℝ) x).re = ((1 + x) / (1 - x)) ^ (-m / 2) * (g x).re := by
    simp only [ferrersP, hg]
    rw [show ((-m:ℝ):ℂ) / 2 = ((-m / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hpos,
      re_ofReal_mul]
  have hr : 0 < ((1 + x) / (1 - x)) ^ (-m / 2) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith [hx.2])) _
  refine ⟨by rw [hrep]; exact (mul_pos hr hgr).ne', ?_⟩
  rw [hrep, abs_mul, abs_of_pos hr]
  have hle := LegendreSturm.rpow_le hm hx0 hx.2
  have hq : 0 ≤ (1 - x ^ 2) ^ (m / 2) := Real.rpow_nonneg (by nlinarith [hx.2]) _
  calc ((1 + x) / (1 - x)) ^ (-m / 2) * |(g x).re| ≤ (1 - x ^ 2) ^ (m / 2) * (‖g 1‖ + 1) :=
        mul_le_mul hle ((Complex.abs_re_le_norm _).trans hgn.le) (abs_nonneg _) hq
    _ = (‖g 1‖ + 1) * (1 - x ^ 2) ^ (m / 2) := by ring

/-- Zeros, boundedness and the behaviour at `1` of the polynomial case `𝖯^{-m}_{m+j}`. -/
theorem LegendreSturm.polynomial_data {m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    ∃ e : Fin j → ℝ, StrictMono e ∧ (∀ i, e i ∈ Ioo (-1:ℝ) 1) ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, (ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re = 0 ↔
        ∃ i, x = e i) ∧
      (∃ K > 0, ∀ x ∈ Ioo (-1:ℝ) 1,
        (1 - x ^ 2) * (ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re ^ 2 ≤ K * (1 - x) ∧
        (1 - x ^ 2) * (ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re ^ 2 ≤ K * (1 + x)) ∧
      (∃ s₀ < 1, ∃ c > 0, ∀ x ∈ Ioo s₀ 1,
        c * (1 - x ^ 2) ^ (m / 2) ≤ |(ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re|) := by
  obtain ⟨e, he, heI, hz⟩ := ultrasphericalPolynomial_zeros_Ioo (lam := m + 1/2) (by linarith)
    (by linarith) j
  set P := ultrasphericalRealPolynomial (m + 1 / 2) j with hP
  set B := LegendreSturm.polynomialConst m j with hB
  have hB0 : 0 < B := LegendreSturm.polynomialConst_pos hm j
  have hval : ∀ x ∈ Ioo (-1:ℝ) 1, (ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re =
      B * (1 - x ^ 2) ^ (m / 2) * P.eval x := fun x hx => by
    rw [LegendreSturm.ferrersP_polynomial hm j hx, ofReal_re]
  have hrp : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < (1 - x ^ 2) ^ (m / 2) := fun x hx =>
    Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _
  have hr1 : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) ^ (m / 2) ≤ 1 := fun x hx =>
    Real.rpow_le_one (by nlinarith [hx.1, hx.2]) (by nlinarith) (by linarith)
  have hPz : ∀ x : ℝ, P.eval x = 0 ↔ ∃ i, x = e i := fun x => by
    rw [← ofReal_eq_zero, eval_ultrasphericalRealPolynomial (by linarith), hz]
    simp only [ofReal_inj]
  refine ⟨e, he, heI, fun x hx => ?_, ?_, ?_⟩
  · rw [hval x hx, mul_eq_zero, or_iff_right (mul_pos hB0 (hrp x hx)).ne', hPz]
  · obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (P.continuous.continuousOn (s := Icc (-1:ℝ) 1))
    refine ⟨2 * B ^ 2 * Mp ^ 2 + 1, by positivity, fun x hx => ?_⟩
    have hM := hMp x (Ioo_subset_Icc_self hx)
    rw [Real.norm_eq_abs] at hM
    have hsq : (ferrersP ((m + j : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re ^ 2 ≤ B ^ 2 * Mp ^ 2 := by
      rw [hval x hx, mul_pow, mul_pow]
      have h1 : ((1 - x ^ 2) ^ (m / 2)) ^ 2 ≤ 1 := by
        have := hr1 x hx; have := hrp x hx; nlinarith
      have h2 : P.eval x ^ 2 ≤ Mp ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
      have h3 : 0 ≤ ((1 - x ^ 2) ^ (m / 2)) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ P.eval x ^ 2 := sq_nonneg _
      have := mul_le_mul h1 h2 h4 zero_le_one
      nlinarith [sq_nonneg B]
    have hp : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hm1 := mul_le_mul_of_nonneg_left hsq hp
    have hBM : 0 ≤ B ^ 2 * Mp ^ 2 := by positivity
    have e1 : 1 - x ^ 2 ≤ 2 * (1 - x) := by nlinarith [hx.1, hx.2]
    have e2 : 1 - x ^ 2 ≤ 2 * (1 + x) := by nlinarith [hx.1, hx.2]
    have f1 := mul_le_mul_of_nonneg_right e1 hBM
    have f2 := mul_le_mul_of_nonneg_right e2 hBM
    constructor <;> nlinarith [hx.1, hx.2]
  · have hP1 : P.eval 1 ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ := (hPz 1).1 h
      have := (heI i).2; linarith
    have hev : ∀ᶠ x in 𝓝 (1:ℝ), |P.eval 1| / 2 < |P.eval x| :=
      (continuous_abs.continuousAt.comp P.continuous.continuousAt).eventually
        (lt_mem_nhds (show |P.eval 1| / 2 < |P.eval 1| by
          have := abs_pos.mpr hP1; linarith))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds hev)
    refine ⟨max l (-1), max_lt hl (by norm_num), B * (|P.eval 1| / 2),
      mul_pos hB0 (by have := abs_pos.mpr hP1; linarith), fun x hx => ?_⟩
    have hxI : x ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩
    have hxl : |P.eval 1| / 2 < |P.eval x| := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩
    rw [hval x hxI, abs_mul, abs_mul, abs_of_pos hB0, abs_of_pos (hrp x hxI)]
    have := hrp x hxI
    nlinarith [mul_le_mul_of_nonneg_left hxl.le (mul_pos hB0 this).le]

/-- **Zero count of `𝖯^{-m}_ν`** (DLMF 14.16(ii)). For `m ≥ 0` and `ν ≥ -1/2`, the Ferrers
function `𝖯^{-m}_ν` has exactly `max(⌈ν - m⌉, 0)` zeros in `(-1, 1)`. With
`k = max(⌈ν - m⌉, 0)`, the count is squeezed between Sturm comparisons with the polynomial cases
of degrees `m + k - 1` and `m + k`. -/
theorem LegendreSturm.ferrersP_neg_order_zero_count {ν m : ℝ} (hm : 0 ≤ m) (hν : -1/2 ≤ ν) :
    {x | x ∈ Ioo (-1:ℝ) 1 ∧ (ferrersP ν (-m : ℝ) x).re = 0}.Finite ∧
      {x | x ∈ Ioo (-1:ℝ) 1 ∧ (ferrersP ν (-m : ℝ) x).re = 0}.ncard =
        (max ⌈ν - m⌉ 0).toNat := by
  set Z := {x | x ∈ Ioo (-1:ℝ) 1 ∧ (ferrersP ν (-m : ℝ) x).re = 0} with hZ
  set k := (max ⌈ν - m⌉ 0).toNat with hk
  have hkz : (k : ℤ) = max ⌈ν - m⌉ 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hkr : ν - m ≤ k := by
    have h1 : (⌈ν - m⌉ : ℝ) ≤ k := by exact_mod_cast hkz ▸ le_max_left _ _
    exact (Int.le_ceil _).trans h1
  set q : ℝ → ℝ → ℝ := fun a x => a * (a + 1) - (-m) ^ 2 / (1 - x ^ 2) with hq
  have hsol : ∀ a : ℝ, IsLegendreTypeSolution (q a) (fun x => (ferrersP a (-m : ℝ) x).re)
      (fun x => (deriv (ferrersP a (-m : ℝ)) x).re) := fun a x hx =>
          LegendreSturm.ferrersP_solution a (-m) hx
  have hqlt : ∀ a b : ℝ, -1/2 ≤ a → a < b → ∀ x ∈ Ioo (-1:ℝ) 1, q a x < q b x := by
    intro a b ha hab x _
    simp only [hq]
    nlinarith
  -- the upper bound, by comparison with the polynomial case of degree `m + k`
  obtain ⟨e, he, heI, hez, ⟨K, hK, hKb⟩, ⟨s₁, hs₁, c, hc, hcb⟩⟩ :=
      LegendreSturm.polynomial_data hm k
  have hupper : Z.Finite ∧ Z.ncard ≤ k := by
    rcases eq_or_lt_of_le (show ν ≤ m + k by linarith) with heq | hlt
    · have hc : (ν : ℂ) = ((m + k : ℝ) : ℂ) := by rw [heq]
      have hZe : Z = range e := by
        ext x
        simp only [hZ, mem_ofPred_eq, mem_range, hc]
        constructor
        · rintro ⟨hx, h0⟩
          obtain ⟨i, rfl⟩ := (hez x hx).1 h0
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨heI i, (hez _ (heI i)).2 ⟨i, rfl⟩⟩
      rw [hZe]
      refine ⟨finite_range e, ?_⟩
      rw [ncard_range_of_injective he.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    · obtain ⟨s₀, hs₀, M, hM⟩ := LegendreSturm.ferrersP_near_one ν hm
      set t := max (max s₀ s₁) 0 with ht
      have ht1 : t < 1 := max_lt (max_lt hs₀ hs₁) (by norm_num)
      have htI : ∀ x ∈ Ioo t 1, x ∈ Ioo (-1:ℝ) 1 ∧ x ∈ Ioo s₀ 1 ∧ x ∈ Ioo s₁ 1 := by
        intro x hx
        have a1 := le_max_left (max s₀ s₁) 0
        have a2 := le_max_right (max s₀ s₁) 0
        have a3 := le_max_left s₀ s₁
        have a4 := le_max_right s₀ s₁
        exact ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hx.1], hx.2⟩⟩
      refine LegendreSturm.upper_count (hsol ν) (hsol (m + k)) (hqlt ν (m + k) hν hlt) (e := e)
        (fun x hx h0 => (hez x hx).1 h0) (fun x hx h0 => LegendreSturm.ferrersP_simple hm hν hx h0)
        hs₀ (fun x hx => (hM x hx).1) ht1 hK (C := |M| / c) (fun x hx => ?_)
        (fun x hx => (hKb x (htI x hx).1).1)
      obtain ⟨hxI, hx0, hx1⟩ := htI x hx
      have h1 := (hM x hx0).2
      have h2 := hcb x hx1
      have hr : 0 ≤ (1 - x ^ 2) ^ (m / 2) := Real.rpow_nonneg (by nlinarith [hxI.1, hxI.2]) _
      have h3 : |(ferrersP ν (-m : ℝ) x).re| ≤ |M| * (1 - x ^ 2) ^ (m / 2) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_abs_self M) hr)
      calc |(ferrersP ν (-m : ℝ) x).re| ≤ |M| * (1 - x ^ 2) ^ (m / 2) := h3
        _ = |M| / c * (c * (1 - x ^ 2) ^ (m / 2)) := by field_simp
        _ ≤ |M| / c * |(ferrersP ((m + k : ℝ) : ℂ) ((-m : ℝ) : ℂ) x).re| :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg _) hc.le)
  -- the lower bound, by comparison with the polynomial case of degree `m + k - 1`
  refine ⟨hupper.1, le_antisymm hupper.2 ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; exact Nat.zero_le _
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hkpos
  rw [zero_add] at hj
  have hνj : m + j < ν := by
    have h1 : ⌈ν - m⌉ = (k : ℤ) := by
      rw [hkz]; refine (max_eq_left ?_).symm
      by_contra h; push Not at h
      have : max ⌈ν - m⌉ 0 = 0 := max_eq_right h.le
      rw [this] at hkz; omega
    have h2 := Int.ceil_lt_add_one (ν - m)
    rw [h1, hj] at h2
    push_cast at h2
    linarith
  obtain ⟨e', he', heI', hez', ⟨K', hK', hKb'⟩, -⟩ := LegendreSturm.polynomial_data hm j
  obtain ⟨cz, hcz, hczZ⟩ := LegendreSturm.lower_count (hsol ν) (hsol (m + j))
    (hqlt (m + j) ν (by have := (j.cast_nonneg : (0:ℝ) ≤ j); linarith) hνj) he' heI' hez'
    (s₀ := 0) (s₀' := 0) (by norm_num) (by norm_num) hK'
    (fun x hx => (hKb' x ⟨by linarith [hx.1], hx.2⟩).1)
    (fun x hx => (hKb' x ⟨hx.1, by linarith [hx.2]⟩).2)
  have hsub : range cz ⊆ Z := by
    rintro _ ⟨i, rfl⟩; exact hczZ i
  have := ncard_le_ncard hsub hupper.1
  rwa [ncard_range_of_injective hcz.injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← hj] at this

end Ferrers

end DLMF.Legendre
