/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Buchholz
public import DLMF.Confluent.Basic.Whittaker
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Confluent.Continuation
import DLMF.Bessel.NeumannSeries
import Mathlib.Analysis.Complex.TaylorSeries
import DLMFMathlib.Analysis.Complex.TaylorParameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Confluent.Regularized
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.ExponentialBounds
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# The Whittaker–Bessel generating function

Analyticity and derivatives of the generating function of the Whittaker–Buchholz expansion.

## Main results

* `differentiableOn_whittakerBesselGenerating`: the generating function of DLMF 13.24.3 is
  holomorphic in `t` on the unit disc.
* `whittakerBesselGenerating_deriv_z`: `∂_z G(μ,z,t) = -(coth t - 1/t)/2 · G(μ,z,t)`.

-/

public noncomputable section

open Complex Filter
open scoped Real Topology Nat
open DLMF.Hypergeometric DLMF.Bessel

namespace DLMF.Confluent

/-- `sinh t / t`, extended by `1` at the origin, stays within distance `sinh 1 - 1 < 1` of `1`
on the unit disc. -/
theorem norm_dslope_sinh_sub_one_le {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖dslope sinh 0 t - 1‖ ≤ Real.sinh 1 - 1 := by
  have hreal : HasSum (fun n : ℕ => (1 : ℝ) / ((2 * (n + 1) + 1)! : ℝ)) (Real.sinh 1 - 1) := by
    have h := Real.hasSum_sinh 1
    simp only [one_pow] at h
    have := (hasSum_nat_add_iff' 1).mpr h
    simpa using this
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [dslope_same, (Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero, sub_self, norm_zero]
    exact hreal.nonneg fun n => by positivity
  · have hs := (Complex.hasSum_sinh t).div_const t
    have hs' : HasSum (fun n : ℕ => t ^ (2 * n) / ((2 * n + 1)! : ℂ)) (dslope sinh 0 t) := by
      rw [dslope_of_ne _ ht0, slope_def_field, Complex.sinh_zero, sub_zero, sub_zero]
      refine hs.congr_fun fun n => ?_
      rw [pow_succ]; field_simp
    have h1 := (hasSum_nat_add_iff' 1).mpr hs'
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, zero_add,
      Nat.factorial_one, Nat.cast_one, div_one] at h1
    refine h1.norm_le_of_bounded hreal fun n => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) ht

/-- `sinh 1 < 2`. -/
theorem real_sinh_one_lt_two : Real.sinh 1 < 2 := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_pos (-1)
  linarith

/-- The function `t/sinh t`, extended by `1` at `t = 0`. -/
private noncomputable def whittakerBesselBase (t : ℂ) : ℂ := if t=0 then 1 else t/sinh t

/-- On the unit disc, `coth t - 1/t` and `t/sinh t` are holomorphic and `t/sinh t` lies in the slit
plane. -/
private lemma whittakerBessel_core_analytic :
    DifferentiableOn ℂ (fun t : ℂ => cosh t/sinh t-t⁻¹) (Metric.ball 0 1) ∧
    DifferentiableOn ℂ whittakerBesselBase (Metric.ball 0 1) ∧
    ∀ t : ℂ, ‖t‖ < 1 → whittakerBesselBase t ∈ slitPlane := by
  set S : ℂ → ℂ := dslope sinh 0 with hS
  set h : ℂ → ℂ := fun t => t * cosh t - sinh t with hh
  set E : ℂ → ℂ := dslope (dslope h 0) 0 with hE
  have hhd : Differentiable ℂ h := by
    simp only [hh]; fun_prop
  have hSd : Differentiable ℂ S := fun x =>
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn x (Set.mem_univ x)).differentiableAt
      Filter.univ_mem
  have hE1 : Differentiable ℂ (dslope h 0) := fun x =>
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hhd.differentiableOn x
      (Set.mem_univ x)).differentiableAt Filter.univ_mem
  have hEd : Differentiable ℂ E := fun x =>
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hE1.differentiableOn x
      (Set.mem_univ x)).differentiableAt Filter.univ_mem
  have hS_ne : ∀ x : ℂ, x ≠ 0 → S x = sinh x / x := fun x hx => by
    rw [hS, dslope_of_ne _ hx, slope_def_field, Complex.sinh_zero, sub_zero, sub_zero]
  have hS0 : S 0 = 1 := by
    rw [hS, dslope_same, (Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero]
  have hh0 : h 0 = 0 := by simp [hh]
  have hh'0 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (1 * cosh 0 + 0 * sinh 0 - cosh 0) 0 :=
      ((hasDerivAt_id 0).mul (Complex.hasDerivAt_cosh 0)).sub (Complex.hasDerivAt_sinh 0)
    rw [hd.deriv]; ring
  have hE_ne : ∀ x : ℂ, x ≠ 0 → E x = h x / x ^ 2 := fun x hx => by
    rw [hE, dslope_of_ne _ hx, slope_def_field, dslope_same, hh'0, dslope_of_ne _ hx,
      slope_def_field, hh0]
    field_simp
    ring
  have hE0 : E 0 = 0 := by
    have hodd : ∀ x : ℂ, x ≠ 0 → E (-x) = -E x := fun x hx => by
      rw [hE_ne x hx, hE_ne (-x) (neg_ne_zero.mpr hx)]
      simp only [hh, Complex.cosh_neg, Complex.sinh_neg]
      ring
    have h1 : Tendsto E (𝓝[≠] 0) (𝓝 (E 0)) := (hEd 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    have h2 : Tendsto (fun x => E (-x)) (𝓝[≠] 0) (𝓝 (E 0)) := by
      have hn : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0 : ℂ))
      exact ((hEd 0).continuousAt.tendsto.comp hn).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun x => E (-x)) (𝓝[≠] 0) (𝓝 (-E 0)) := by
      refine h1.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hodd x hx).symm
    have := tendsto_nhds_unique h2 h3
    linear_combination this / 2
  have hSb : ∀ x : ℂ, ‖x‖ < 1 → ‖S x - 1‖ < 1 := fun x hx =>
    (norm_dslope_sinh_sub_one_le hx.le).trans_lt (by linarith [real_sinh_one_lt_two])
  have hSre : ∀ x : ℂ, ‖x‖ < 1 → 0 < (S x).re := fun x hx => by
    have h1 := hSb x hx
    have h2 := Complex.abs_re_le_norm (S x - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [abs_le.mp (h2.trans h1.le), neg_abs_le ((S x).re - 1)]
  have hSne : ∀ x : ℂ, ‖x‖ < 1 → S x ≠ 0 := fun x hx h0 => by
    have := hSre x hx; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hslit : ∀ x : ℂ, ‖x‖ < 1 → 1 / S x ∈ slitPlane := fun x hx => by
    rw [mem_slitPlane_iff, one_div, Complex.inv_re]
    exact Or.inl (div_pos (hSre x hx) (Complex.normSq_pos.mpr (hSne x hx)))
  have hball : ∀ x ∈ Metric.ball (0 : ℂ) 1, ‖x‖ < 1 := fun x hx => by simpa using hx

  have hAeq : Set.EqOn (fun t : ℂ => cosh t/sinh t-t⁻¹)
      (fun t => E t/S t) (Metric.ball 0 1) := by
    intro t ht
    have ht' := hball t ht
    change cosh t/sinh t-t⁻¹=E t/S t
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hE0,hS0]
    · rw [hE_ne t ht0,hS_ne t ht0]
      have hsh : sinh t ≠ 0 := fun h0 => hSne t ht' (by rw [hS_ne t ht0,h0,zero_div])
      simp only [hh]
      field_simp
  have hBeq : Set.EqOn whittakerBesselBase (fun t => 1/S t) (Metric.ball 0 1) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [whittakerBesselBase,hS0]
    · simp only [whittakerBesselBase,ht0,↓reduceIte,hS_ne t ht0]
      field_simp
  have hAd : DifferentiableOn ℂ (fun t => E t/S t) (Metric.ball 0 1) :=
    fun t ht => ((hEd t).div (hSd t) (hSne t (hball t ht))).differentiableWithinAt
  have hBd : DifferentiableOn ℂ (fun t => 1/S t) (Metric.ball 0 1) :=
    fun t ht => ((differentiableAt_const _).div (hSd t)
      (hSne t (hball t ht))).differentiableWithinAt
  refine ⟨hAd.congr hAeq,hBd.congr hBeq,?_⟩
  intro t ht
  rw [hBeq (by simpa using ht)]
  exact hslit t ht

/-- The generating function of DLMF 13.24.3 is `exp(-(z/2)(coth t - 1/t)) (t/sinh t)^{1-2μ}`. -/
private lemma whittakerBesselGenerating_eq_core (μ z t : ℂ) :
    whittakerBesselGenerating μ z t=
      exp (-z/2*(cosh t/sinh t-t⁻¹))*whittakerBesselBase t^(1-2*μ) := by
  by_cases ht : t=0
  · simp [whittakerBesselGenerating,whittakerBesselBase,ht]
  · simp [whittakerBesselGenerating,whittakerBesselBase,ht]

/-- The generating function of DLMF 13.24.3 is holomorphic in `t` on the unit disc. -/
theorem differentiableOn_whittakerBesselGenerating (μ z : ℂ) :
    DifferentiableOn ℂ (whittakerBesselGenerating μ z) (Metric.ball 0 1) := by
  have h := whittakerBessel_core_analytic
  have hf : DifferentiableOn ℂ (fun t : ℂ =>
      exp (-z/2*(cosh t/sinh t-t⁻¹))*whittakerBesselBase t^(1-2*μ)) (Metric.ball 0 1) := by
    intro t ht
    have hA := h.1.differentiableAt (Metric.isOpen_ball.mem_nhds ht)
    have hB := h.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds ht)
    exact (((hA.const_mul _).cexp).mul (hB.cpow (differentiableAt_const _)
      (h.2.2 t (by simpa using ht)))).differentiableWithinAt
  exact hf.congr fun t _ => whittakerBesselGenerating_eq_core μ z t

/-- The generating function of DLMF 13.24.3 is jointly continuous in `(z, t)` for `|t| < 1`. -/
theorem continuousAt_whittakerBesselGenerating_uncurry (μ : ℂ) {z t : ℂ} (ht : ‖t‖ < 1) :
    ContinuousAt (fun p : ℂ × ℂ => whittakerBesselGenerating μ p.1 p.2) (z,t) := by
  have ht' : t ∈ Metric.ball (0:ℂ) 1 := by simpa using ht
  have h := whittakerBessel_core_analytic
  have hA : ContinuousAt (fun p : ℂ × ℂ => cosh p.2/sinh p.2-p.2⁻¹) (z,t) :=
    (h.1.differentiableAt (Metric.isOpen_ball.mem_nhds ht')).continuousAt.comp (x:=(z, t))
        continuousAt_snd
  have hBc : ContinuousAt whittakerBesselBase t :=
    (h.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds ht')).continuousAt
  have hB : ContinuousAt (fun p : ℂ × ℂ => whittakerBesselBase p.2) (z,t) :=
    hBc.comp (g:=whittakerBesselBase) (f:=fun p : ℂ × ℂ => p.2) (x:=(z,t)) continuousAt_snd
  have hf : ContinuousAt (fun p : ℂ × ℂ =>
      exp (-p.1/2*(cosh p.2/sinh p.2-p.2⁻¹))*whittakerBesselBase p.2^(1-2*μ)) (z,t) :=
    (((continuousAt_fst.neg.div_const 2).mul hA).cexp).mul
      (hB.cpow continuousAt_const (h.2.2 t ht))
  exact hf.congr (Eventually.of_forall fun p => (whittakerBesselGenerating_eq_core μ p.1 p.2).symm)

/-- For `0 < |t| < 1`, `t/sinh t` lies in the slit plane. -/
private lemma whittakerBessel_base_mem_slit {t : ℂ} (ht : t ≠ 0) (hsmall : ‖t‖ < 1) :
    t/sinh t ∈ slitPlane := by
  have hbd := (norm_dslope_sinh_sub_one_le hsmall.le).trans_lt
    (show Real.sinh 1-1 < 1 by linarith [real_sinh_one_lt_two])
  have h1 := Complex.abs_re_le_norm (dslope sinh 0 t-1)
  rw [Complex.sub_re,Complex.one_re] at h1
  have hS : 0 < (dslope sinh 0 t).re := by linarith [neg_abs_le ((dslope sinh 0 t).re-1)]
  have hSn : dslope sinh 0 t ≠ 0 := fun h0 => by simp [h0] at hS
  have hEq : dslope sinh 0 t=sinh t/t := by
    rw [dslope_of_ne _ ht,slope_def_field,sinh_zero,sub_zero,sub_zero]
  have hBase : t/sinh t=(dslope sinh 0 t)⁻¹ := by rw [hEq,inv_div]
  rw [hBase,mem_slitPlane_iff,inv_re]
  exact Or.inl (div_pos hS (normSq_pos.mpr hSn))

/-- The `z`-derivative of the generating function is `-(coth t - 1/t)/2` times the function. -/
theorem whittakerBesselGenerating_hasDerivAt_z (μ z t : ℂ) :
    HasDerivAt (fun w => whittakerBesselGenerating μ w t)
      (-(cosh t/sinh t-t⁻¹)/2*whittakerBesselGenerating μ z t) z := by
  by_cases ht : t=0
  · subst t
    simpa [whittakerBesselGenerating] using hasDerivAt_const z (1:ℂ)
  · have h := (((hasDerivAt_id' z).const_mul (-(cosh t/sinh t-t⁻¹)/2)).cexp).mul_const
      ((t/sinh t)^(1-2*μ))
    convert h using 1
    · funext w
      simp only [whittakerBesselGenerating,ht,↓reduceIte]
      congr 2; ring
    · simp only [whittakerBesselGenerating,ht,↓reduceIte]
      have he : -(cosh t/sinh t-t⁻¹)/2*z = -z/2*(cosh t/sinh t-t⁻¹) := by ring
      rw [he]
      ring

/-- `∂_z G(μ,z,t) = -(coth t - 1/t)/2 · G(μ,z,t)`. -/
theorem whittakerBesselGenerating_deriv_z (μ z t : ℂ) :
    deriv (fun w => whittakerBesselGenerating μ w t) z =
      -(cosh t/sinh t-t⁻¹)/2*whittakerBesselGenerating μ z t :=
  (whittakerBesselGenerating_hasDerivAt_z μ z t).deriv

/-- `∂_z² G(μ,z,t) = (coth t - 1/t)²/4 · G(μ,z,t)`. -/
theorem whittakerBesselGenerating_iteratedDeriv_two_z (μ z t : ℂ) :
    iteratedDeriv 2 (fun w => whittakerBesselGenerating μ w t) z =
      (cosh t/sinh t-t⁻¹)^2/4*whittakerBesselGenerating μ z t := by
  have he : deriv (fun w => whittakerBesselGenerating μ w t) =
      fun w => -(cosh t/sinh t-t⁻¹)/2*whittakerBesselGenerating μ w t :=
    funext fun w => whittakerBesselGenerating_deriv_z μ w t
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  rw [((whittakerBesselGenerating_hasDerivAt_z μ z t).const_mul
    (-(cosh t/sinh t-t⁻¹)/2)).deriv]
  ring

/-- For `0 < |t| < 1`, the `t`-derivative of the generating function satisfies a first-order PDE
linking it to its `z`-derivatives. -/
theorem whittakerBesselGenerating_hasDerivAt_t {μ z t : ℂ} (ht : t ≠ 0) (hsmall : ‖t‖ < 1) :
    HasDerivAt (whittakerBesselGenerating μ z)
      (2*z*iteratedDeriv 2 (fun w => whittakerBesselGenerating μ w t) z -
        2*z/t*deriv (fun w => whittakerBesselGenerating μ w t) z -
        2*(2*μ-1)*deriv (fun w => whittakerBesselGenerating μ w t) z -
        z/2*whittakerBesselGenerating μ z t) t := by
  have hbase := whittakerBessel_base_mem_slit ht hsmall
  have hbase0 := slitPlane_ne_zero hbase
  have hsh : sinh t ≠ 0 := fun h0 => hbase0 (by rw [h0,div_zero])
  have hquot := (Complex.hasDerivAt_cosh t).div (Complex.hasDerivAt_sinh t) hsh
  have hexp := ((hquot.sub ((hasDerivAt_id' t).inv ht)).const_mul (-z/2)).cexp
  have hpow := ((hasDerivAt_id' t).div (Complex.hasDerivAt_sinh t) hsh).cpow_const
    (c:=1-2*μ) hbase
  have h := hexp.mul hpow
  have heq : whittakerBesselGenerating μ z =ᶠ[𝓝 t]
      fun v => exp (-z/2*(cosh v/sinh v-v⁻¹))*(v/sinh v)^(1-2*μ) := by
    filter_upwards [eventually_ne_nhds ht] with v hv
    simp [whittakerBesselGenerating,hv]
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  rw [whittakerBesselGenerating_deriv_z,whittakerBesselGenerating_iteratedDeriv_two_z]
  simp only [whittakerBesselGenerating,ht,↓reduceIte,Pi.div_apply,Pi.sub_apply,Pi.inv_apply]
  rw [Complex.cpow_sub (1-2*μ) 1 hbase0,Complex.cpow_one]
  generalize exp (-z/2*(cosh t/sinh t-t⁻¹)) = E
  generalize (t/sinh t)^(1-2*μ) = P
  field_simp [ht,hsh]
  ring_nf

/-- The `j`-th `z`-derivative `(-(coth t - 1/t)/2)^j G(μ,z,t)` of the generating function. -/
@[expose] noncomputable def whittakerBesselGeneratingDerivZ (μ : ℂ) (j : ℕ) (z t : ℂ) : ℂ :=
  (-(cosh t/sinh t-t⁻¹)/2)^j*whittakerBesselGenerating μ z t

/-- The `s`-th Taylor coefficient at `t = 0` of the `j`-th `z`-derivative of the generating
function. -/
@[expose] noncomputable def whittakerBesselTaylorCoeffDerivZ (μ : ℂ) (j : ℕ) (z : ℂ) (s : ℕ) : ℂ :=
  iteratedDeriv s (whittakerBesselGeneratingDerivZ μ j z) 0/s.factorial

/-- Each `z`-derivative of the generating function is holomorphic in `t` on the unit disc. -/
private lemma whittakerBesselGeneratingDerivZ_t_diff (μ : ℂ) (j : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (whittakerBesselGeneratingDerivZ μ j z) (Metric.ball 0 1) := by
  exact ((((whittakerBessel_core_analytic.1.neg).div_const 2).pow j).mul
    (differentiableOn_whittakerBesselGenerating μ z))

/-- Each `z`-derivative of the generating function is jointly continuous in `(z, t)` for `|t| < 1`.
-/
private lemma whittakerBesselGeneratingDerivZ_joint_cont (μ : ℂ) (j : ℕ) {z t : ℂ} (ht : ‖t‖ < 1) :
    ContinuousAt (fun p : ℂ × ℂ => whittakerBesselGeneratingDerivZ μ j p.1 p.2) (z,t) := by
  have ht' : t ∈ Metric.ball (0:ℂ) 1 := by simpa using ht
  have hA : ContinuousAt (fun p : ℂ × ℂ => cosh p.2/sinh p.2-p.2⁻¹) (z,t) :=
    (whittakerBessel_core_analytic.1.differentiableAt
      (Metric.isOpen_ball.mem_nhds ht')).continuousAt.comp (x:=(z,t)) continuousAt_snd
  exact (((hA.neg.div_const 2).pow j).mul (continuousAt_whittakerBesselGenerating_uncurry μ ht))

/-- Differentiating `whittakerBesselGeneratingDerivZ μ j` in `z` gives
`whittakerBesselGeneratingDerivZ μ (j+1)`. -/
private lemma whittakerBesselGeneratingDerivZ_z_deriv (μ : ℂ) (j : ℕ) (z t : ℂ) :
    HasDerivAt (fun w => whittakerBesselGeneratingDerivZ μ j w t) (whittakerBesselGeneratingDerivZ μ
        (j+1) z t) z := by
  convert (whittakerBesselGenerating_hasDerivAt_z μ z t).const_mul
    ((-(cosh t/sinh t-t⁻¹)/2)^j) using 1
  · rfl
  · simp only [whittakerBesselGeneratingDerivZ,pow_succ]
    ring

/-- The Taylor coefficients commute with `z`-differentiation: `∂_z D_j(s) = D_{j+1}(s)`. -/
lemma hasDerivAt_whittakerBesselTaylorCoeffDerivZ (μ : ℂ) (j s : ℕ) (z : ℂ) :
    HasDerivAt (fun w => whittakerBesselTaylorCoeffDerivZ μ j w s) (whittakerBesselTaylorCoeffDerivZ
        μ (j+1) z s) z := by
  have hdt (j : ℕ) (z : ℂ) : DifferentiableOn ℂ (whittakerBesselGeneratingDerivZ μ j z)
      (Metric.closedBall 0 (1/2)) := by
    apply (whittakerBesselGeneratingDerivZ_t_diff μ j z).mono
    intro t ht
    have ht' : ‖t‖ ≤ 1/2 := by simpa using ht
    simpa using (show ‖t‖ < 1 by linarith)
  have h := Complex.hasDerivAt_iteratedDeriv_param (G:=whittakerBesselGeneratingDerivZ μ j)
    (Gz:=whittakerBesselGeneratingDerivZ μ (j+1)) (r:=1/2) (by norm_num)
    (fun z t ht => whittakerBesselGeneratingDerivZ_joint_cont μ j (by rw [ht];norm_num))
    (fun z t ht => whittakerBesselGeneratingDerivZ_joint_cont μ (j+1) (by rw [ht];norm_num))
    (hdt j) (hdt (j+1)) (fun z t _ => whittakerBesselGeneratingDerivZ_z_deriv μ j z t) s z
  exact h.div_const _

/-- On a closed disc in `z`, the Taylor coefficients `D_j(s)` grow at most like `M 2^s`. -/
lemma whittakerBesselTaylorCoeffDerivZ_uniform_bound (μ : ℂ) (j : ℕ) (R : ℝ) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0:ℂ) R,∀ s : ℕ,
      ‖whittakerBesselTaylorCoeffDerivZ μ j z s‖ ≤ M*2^s := by
  have hdt (z : ℂ) : DifferentiableOn ℂ (whittakerBesselGeneratingDerivZ μ j z)
      (Metric.closedBall 0 (1/2)) := by
    apply (whittakerBesselGeneratingDerivZ_t_diff μ j z).mono
    intro t ht
    have ht' : ‖t‖ ≤ 1/2 := by simpa using ht
    simpa using (show ‖t‖ < 1 by linarith)
  obtain ⟨M,hM,hbd⟩ := Complex.exists_uniform_norm_taylorCoeff_le
      (G:=whittakerBesselGeneratingDerivZ μ j)
    (r:=1/2) (by norm_num)
    (fun z t ht => whittakerBesselGeneratingDerivZ_joint_cont μ j (by rw [ht];norm_num)) hdt 0 R
  refine ⟨M,hM,fun z hz s => ?_⟩
  have h := hbd z hz s
  simpa only [whittakerBesselTaylorCoeffDerivZ,one_div,inv_pow,div_inv_eq_mul] using h

/-- Each `z`-derivative of the generating function is analytic in `t` for `|t| < 1`. -/
private lemma whittakerBesselGeneratingDerivZ_analyticAt (μ : ℂ) (j : ℕ) (z : ℂ) {t : ℂ} (ht : ‖t‖ <
    1) :
    AnalyticAt ℂ (whittakerBesselGeneratingDerivZ μ j z) t :=
  (whittakerBesselGeneratingDerivZ_t_diff μ j z).analyticOnNhd Metric.isOpen_ball t (by simpa using
      ht)

/-- The zeroth `z`-derivative is the generating function itself. -/
lemma whittakerBesselGeneratingDerivZ_zero (μ z : ℂ) : whittakerBesselGeneratingDerivZ μ 0
    z=whittakerBesselGenerating μ z := by
  funext t
  simp [whittakerBesselGeneratingDerivZ]

/-- `(t f)^{(n+1)}(0) = (n+1) f^{(n)}(0)` for `f` analytic at `0`. -/
lemma BuchholzExpansion.iteratedDeriv_id_mul_zero {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun t : ℂ => t*f t) 0 = (n+1)*iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (f:=fun t:ℂ=>t) (g:=f) contDiffAt_id hf.contDiffAt]
  simp only [iteratedDeriv_fun_id_zero,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp [show 1 < n+1+1 by omega]

/-- The PDE of the generating function in the form `t ∂_t G + 2z D₁ = 2z t D₂ - 2(2μ-1) t D₁ - (z/2)
t D₀`. -/
private lemma whittakerBesselGenerating_pde {μ z t : ℂ} (ht : ‖t‖ < 1) :
    t*deriv (whittakerBesselGenerating μ z) t+2*z*whittakerBesselGeneratingDerivZ μ 1 z t =
      2*z*(t*whittakerBesselGeneratingDerivZ μ 2 z t)-2*(2*μ-1)*(t*whittakerBesselGeneratingDerivZ μ
          1 z t)-
        z/2*(t*whittakerBesselGeneratingDerivZ μ 0 z t) := by
  by_cases ht0 : t=0
  · subst t
    simp [whittakerBesselGeneratingDerivZ]
  · rw [(whittakerBesselGenerating_hasDerivAt_t ht0 ht).deriv,
      whittakerBesselGenerating_deriv_z,whittakerBesselGenerating_iteratedDeriv_two_z]
    simp only [whittakerBesselGeneratingDerivZ,pow_zero,pow_one,one_mul]
    field_simp
    ring

/-- The recurrence for the Taylor coefficients `D_j(s)` obtained from the generating-function PDE.
-/
lemma whittakerBesselTaylorCoeffDerivZ_recurrence (μ z : ℂ) (s : ℕ) :
    (s+1)*whittakerBesselTaylorCoeffDerivZ μ 0 z (s+1)+2*z*whittakerBesselTaylorCoeffDerivZ μ 1 z
        (s+1) =
      2*z*whittakerBesselTaylorCoeffDerivZ μ 2 z s-2*(2*μ-1)*whittakerBesselTaylorCoeffDerivZ μ 1 z
          s-
        z/2*whittakerBesselTaylorCoeffDerivZ μ 0 z s := by
  let G := whittakerBesselGenerating μ z
  have hG : AnalyticAt ℂ G 0 := by
    exact (differentiableOn_whittakerBesselGenerating μ z).analyticOnNhd
        Metric.isOpen_ball 0 (by simp)
  have hF (j : ℕ) : AnalyticAt ℂ (whittakerBesselGeneratingDerivZ μ j z) 0 :=
    whittakerBesselGeneratingDerivZ_analyticAt μ j z (by simp)
  have hX (j : ℕ) : AnalyticAt ℂ (fun t : ℂ => t*whittakerBesselGeneratingDerivZ μ j z t) 0 :=
    analyticAt_id.mul (hF j)
  have he : (fun t : ℂ => t*deriv G t+2*z*whittakerBesselGeneratingDerivZ μ 1 z t) =ᶠ[𝓝 0]
      (fun t : ℂ => 2*z*(t*whittakerBesselGeneratingDerivZ μ 2 z
          t)-2*(2*μ-1)*(t*whittakerBesselGeneratingDerivZ μ 1 z t)-
        z/2*(t*whittakerBesselGeneratingDerivZ μ 0 z t)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with t ht
    exact whittakerBesselGenerating_pde (by simpa using ht)
  have h := he.iteratedDeriv_eq (s+1)
  have hL1 : AnalyticAt ℂ (fun t : ℂ => t*deriv G t) 0 := analyticAt_id.mul hG.deriv
  have hL2 : AnalyticAt ℂ (fun t : ℂ => 2*z*whittakerBesselGeneratingDerivZ μ 1 z t) 0 :=
    analyticAt_const.mul (hF 1)
  have hR1 : AnalyticAt ℂ (fun t : ℂ => 2*z*(t*whittakerBesselGeneratingDerivZ μ 2 z t)) 0 :=
    analyticAt_const.mul (hX 2)
  have hR2 : AnalyticAt ℂ (fun t : ℂ => 2*(2*μ-1)*(t*whittakerBesselGeneratingDerivZ μ 1 z t)) 0 :=
    analyticAt_const.mul (hX 1)
  have hR3 : AnalyticAt ℂ (fun t : ℂ => z/2*(t*whittakerBesselGeneratingDerivZ μ 0 z t)) 0 :=
    analyticAt_const.mul (hX 0)
  rw [iteratedDeriv_fun_add hL1.contDiffAt hL2.contDiffAt] at h
  change _ = iteratedDeriv (s+1)
    (((fun t : ℂ => 2*z*(t*whittakerBesselGeneratingDerivZ μ 2 z t)) -
      (fun t : ℂ => 2*(2*μ-1)*(t*whittakerBesselGeneratingDerivZ μ 1 z t))) -
      (fun t : ℂ => z/2*(t*whittakerBesselGeneratingDerivZ μ 0 z t))) 0 at h
  rw [iteratedDeriv_sub (hR1.sub hR2).contDiffAt hR3.contDiffAt,
    iteratedDeriv_sub hR1.contDiffAt hR2.contDiffAt] at h
  simp only [iteratedDeriv_const_mul_field] at h
  rw [BuchholzExpansion.iteratedDeriv_id_mul_zero hG.deriv,
    BuchholzExpansion.iteratedDeriv_id_mul_zero (hF 2),
        BuchholzExpansion.iteratedDeriv_id_mul_zero (hF 1),
    BuchholzExpansion.iteratedDeriv_id_mul_zero (hF 0)] at h
  simp only [←iteratedDeriv_succ'] at h
  dsimp only [G] at h
  rw [←whittakerBesselGeneratingDerivZ_zero μ z] at h
  dsimp only [whittakerBesselTaylorCoeffDerivZ]
  have hfac : (s.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hs : (s+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination 2*h

end DLMF.Confluent
