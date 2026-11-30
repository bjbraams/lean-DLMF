/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
public import DLMF.Zeta.Basic.Hurwitz
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import DLMFMathlib.Analysis.Complex.PuncturedHalfPlane
import DLMF.Zeta.HermiteIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import DLMF.Zeta.Riemann
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Gamma.IntegralRepresentations.HankelAndGaussian
import DLMF.Zeta.Basic.HurwitzProperties
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The Hurwitz zeta function: integral representations

Integral representations of the Hurwitz zeta function, DLMF §25.11(vii): the Laplace-type
integral 25.11.25, the sawtooth integral 25.11.26, the Bernoulli-remainder integrals
25.11.27–25.11.28 (with the case `a = 1`, DLMF 25.5.7) and Hermite's formula 25.11.29.

## Main definitions

* `binetIntegrand`: the integrand of DLMF 25.11.27.

## Main results

* `hurwitzZetaComplex_eq_integral`: the Laplace-type integral DLMF 25.11.25.
* `tendsto_hurwitzZeta_sawtooth_integral`: the sawtooth integral DLMF 25.11.26.
* `hurwitzZetaComplex_eq_integral_bernoulli`, `hurwitzZetaComplex_eq_integral_bernoulli_sub`:
  DLMF 25.11.27–25.11.28.
* `riemannZeta_eq_half_add_bernoulli_integral`: DLMF 25.5.7, the case `a = 1` of 25.11.28.
* `hurwitzZetaComplex_hermite`: Hermite's formula DLMF 25.11.29.

## Implementation notes

Statements use DLMF's `ζ(s, a)` in the form `DLMF.Zeta.hurwitzZetaComplex s a` for complex
`a`. Conditionally convergent improper integrals are stated as limits of `∫_0^X` as `X → ∞`.

## Upstream results

The integrability of the Gamma kernel `x^{σ-1} e^{-βx}` on `(0, ∞)` is
`TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi` (`TauCeti.MeasureTheory.Integral.RpowLaplace`).
-/

public section

open Complex Filter Set MeasureTheory HurwitzZeta Asymptotics
open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta

open DLMF.Hypergeometric (pochhammer)

/-! ### §25.11(vii) Integral representations -/

/-- **Laplace-type integral** (DLMF 25.11.25):
`ζ(s,a) = (1/Γ(s)) ∫_0^∞ x^{s-1} e^{-ax}/(1 - e^{-x}) dx` for `Re s > 1`, complex `Re a > 0`.
(Real `0 < a ≤ 1` with Mathlib's function:
`DLMF.Gamma.Gamma_mul_hurwitzZeta_eq_integral`.) -/
@[dlmf 25.11.E25]
theorem hurwitzZetaComplex_eq_integral {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) :
    hurwitzZetaComplex s a = 1 / Gamma s *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (1 - cexp (-(x : ℂ))) := by
  have ha' : ∀ m : ℕ, a ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h := hasSum_lerch_lerchIntegral (z := 1) (by linarith) ha (Or.inr ⟨by simp, hs⟩)
  simp only [one_pow, lerchIntegral, one_mul] at h
  refine (hasSum_hurwitzZetaComplex hs ha').unique ?_
  rw [one_div]
  exact h.congr_fun fun n => by rw [add_comm]

/-- `B̃₂` is continuous. -/
private lemma continuous_periodicBernoulli_two : Continuous (periodicBernoulli 2) := by
  have : periodicBernoulli 2 = periodizedBernoulli 2 ∘ ((↑) : ℝ → UnitAddCircle) := by
    funext x; exact DLMF.BernoulliEuler.periodicBernoulliB_eq_periodizedBernoulli 2 x
  rw [this]; exact (periodizedBernoulli.continuous (by norm_num)).comp continuous_quotient_mk'

/-- `B̃₂' = 2 B̃₁ = 2({x} - 1/2)` off the integers. -/
private lemma hasDerivAt_periodicBernoulli_two {x : ℝ} (hx : x ∉ range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (periodicBernoulli 2) (2 * (Int.fract x - 1 / 2)) x := by
  set m := ⌊x⌋
  have hlt : (m : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (fun h => hx ⟨m, h⟩)
  have hlt2 : x < m + 1 := Int.lt_floor_add_one x
  have heq : periodicBernoulli 2 =ᶠ[𝓝 x] (fun y => bernoulliFun 2 (y - m)) := by
    filter_upwards [Ioo_mem_nhds hlt hlt2] with y hy
    rw [periodicBernoulli, Int.fract, Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩]
  have hd := (hasDerivAt_bernoulliFun 2 (x - m)).comp x ((hasDerivAt_id x).sub_const (m : ℝ))
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  convert hd using 1
  · funext y; simp
  · rw [show Int.fract x = x - m from rfl]; simp [bernoulliFun_one]

/-- A bounded measurable function divided by `(x+a)^w`, `Re w ≥ 0`, `a > 0`, is interval
integrable on `[0, X]`. -/
private lemma intervalIntegrable_bdd_div_add_cpow {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 ≤ w.re) {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fun x : ℝ => ((g x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w) volume 0 X := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
  refine Measure.integrableOn_of_bounded (M := C * a ^ (-w.re)) (by simp)
    ((Complex.measurable_ofReal.comp hg).div ((Complex.measurable_ofReal.comp
      (measurable_id.add_const a)).pow_const w)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxa : 0 < x + a := by linarith [hx.1]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hxa,
    div_eq_mul_inv, ← Real.rpow_neg hxa.le]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine mul_le_mul (hC x) ?_ (by positivity) hC0
  exact Real.rpow_le_rpow_of_nonpos ha (by linarith [hx.1]) (by linarith)

/-- The sawtooth integral of DLMF 25.11.26 over `[-a, 0]`, where `x - ⌊x⌋ = x + 1`, for
`-1 < Re s < 0` and `0 < a ≤ 1`: it is integrable with value
`a^{1-s}/(1-s) - (1/2 - a) a^{-s}/s`. -/
private lemma sawtooth_integral_neg_param_zero {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun x : ℝ =>
        ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)) volume (-a) 0 ∧
      ∫ x in (-a)..0, ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1) =
        (a : ℂ) ^ (1 - s) / (1 - s) - (1 / 2 - a) * (a : ℂ) ^ (-s) / s := by
  have hsz : s ≠ 0 := by rintro rfl; simp at hs0
  set f : ℝ → ℂ := fun x => ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)
  set h : ℝ → ℂ := fun y => (y : ℂ) ^ (-s) + (1 / 2 - a) * (y : ℂ) ^ (-s - 1)
  have hh1 : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s)) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hh2 : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hhI : IntervalIntegrable h volume 0 a := hh1.add (hh2.const_mul _)
  have hfh : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (-a) 0 → f x = h (x + a) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx0 hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx' : x < 0 := lt_of_le_of_ne hx.2 hx0
    have hxa : 0 < x + a := by linarith [hx.1]
    have hfr : Int.fract x = x + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hx.1], by linarith, -1, by push_cast; ring⟩
    have hy0 : ((x + a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxa.ne'
    simp only [f, h, hfr]
    rw [show -s = 1 - (s + 1) by ring, show 1 - (s + 1) - 1 = -(s + 1) by ring,
      cpow_sub _ _ hy0, cpow_one, cpow_neg]
    push_cast
    field_simp
    ring
  have hfI0 : IntervalIntegrable f volume (-a) 0 := by
    have := hhI.comp_add_right a
    simp only [zero_sub, sub_self] at this
    refine this.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hfh] with x hx hxm using (hx hxm).symm
  have hint0 : ∫ x in (-a)..0, f x =
      (a : ℂ) ^ (1 - s) / (1 - s) - (1 / 2 - a) * (a : ℂ) ^ (-s) / s := by
    rw [intervalIntegral.integral_congr_ae hfh, intervalIntegral.integral_comp_add_right h a]
    simp only [neg_add_cancel, zero_add]
    rw [intervalIntegral.integral_add hh1 (hh2.const_mul _), intervalIntegral.integral_const_mul,
      integral_cpow (Or.inl (by simp; linarith)), integral_cpow (Or.inl (by simp; linarith))]
    have h1 : -s + 1 ≠ 0 := by
      intro h0; have := congrArg re h0; simp at this; linarith
    have h2 : -s - 1 + 1 ≠ 0 := by rw [sub_add_cancel]; exact neg_ne_zero.mpr hsz
    rw [ofReal_zero, zero_cpow h1, zero_cpow h2, show -s - 1 + 1 = -s by ring,
      show -s + 1 = 1 - s by ring]
    have h3 : (1 : ℂ) - s ≠ 0 := by rw [← show -s + 1 = 1 - s by ring]; exact h1
    field_simp
    ring
  exact ⟨hfI0, hint0⟩

/-- Integration by parts in the sawtooth integral of DLMF 25.11.26 on `[0, X]`, `X ≥ 0`, against
the antiderivative `(B̃₂(x) - B₂)/(x + a)^{s+1}` of `2(x - ⌊x⌋ - 1/2)`, for `-1 < Re s` and
`a > 0`. -/
private lemma sawtooth_integral_zero_eq_parts {s : ℂ} (hs1 : -1 < s.re) {a : ℝ} (ha0 : 0 < a)
    (X : ℝ) (hX : 0 ≤ X) :
    ∫ x in (0 : ℝ)..X, ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1) =
      ((periodicBernoulli 2 X - bernoulli 2 : ℝ) : ℂ) / (((X + a : ℝ)) : ℂ) ^ (s + 1) / 2 +
        (s + 1) / 2 * ∫ x in (0 : ℝ)..X,
          ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2) := by
  set f : ℝ → ℂ := fun x => ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)
  set g : ℝ → ℂ := fun x =>
    ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2)
  set F : ℝ → ℂ := fun x =>
    ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)
  obtain ⟨C2, hC2⟩ := exists_abs_periodicBernoulli_le 2
  have hb2 : ∀ x, |periodicBernoulli 2 x - (bernoulli 2 : ℝ)| ≤ C2 + |(bernoulli 2 : ℝ)| :=
    fun x => (abs_sub _ _).trans (by linarith [hC2 x])
  have hb1 : ∀ x : ℝ, |Int.fract x - 1 / 2| ≤ 1 := fun x => by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have hmf : Measurable fun x : ℝ => Int.fract x - 1 / 2 := measurable_fract.sub_const _
  have hmg : Measurable fun x : ℝ => periodicBernoulli 2 x - (bernoulli 2 : ℝ) :=
    (measurable_periodicBernoulli 2).sub_const _
  have hfI := intervalIntegrable_bdd_div_add_cpow hmf hb1 ha0 (w := s + 1) (by simp; linarith)
    hX
  have hgI := intervalIntegrable_bdd_div_add_cpow hmg hb2 ha0 (w := s + 2) (by simp; linarith)
    hX
  have hd := integral_eq_of_hasDerivAt_off_countable_of_le F
    (fun x => 2 * f x - (s + 1) * g x) hX (countable_range (Int.cast : ℤ → ℝ)) ?_ ?_
    ((hfI.const_mul 2).sub (hgI.const_mul _))
  · rw [intervalIntegral.integral_sub (hfI.const_mul 2) (hgI.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hd
    have hF0 : F 0 = 0 := by
      simp [F, periodicBernoulli]
    rw [hF0, sub_zero] at hd
    linear_combination hd / 2
  · refine ((Complex.continuous_ofReal.comp
      (continuous_periodicBernoulli_two.sub continuous_const)).continuousOn).div ?_ ?_
    · exact ContinuousOn.cpow_const (Complex.continuous_ofReal.comp
        (continuous_id.add continuous_const)).continuousOn fun x hx =>
          ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    · intro x hx
      exact cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (by linarith [hx.1] : x + a ≠ 0)))
  · intro x hx
    have hxa : 0 < x + a := by linarith [hx.1.1]
    have h1 := (hasDerivAt_periodicBernoulli_two hx.2).sub_const (bernoulli 2 : ℝ)
    have h1c := h1.ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => (((y + a : ℝ)) : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (((x + a : ℝ)) : ℂ) ^ (-(s + 1) - 1)) x := by
      have hlin : HasDerivAt (fun y : ℝ => (((y + a : ℝ)) : ℂ)) 1 x := by
        simpa using ((hasDerivAt_id x).add_const a).ofReal_comp
      have hc := (Complex.hasStrictDerivAt_cpow_const (c := -(s + 1))
        (ofReal_mem_slitPlane.mpr hxa)).hasDerivAt.comp x hlin
      rw [mul_one] at hc
      exact hc
    have := h1c.mul h2
    convert this using 1
    · funext y; simp only [F, Pi.mul_apply, div_eq_mul_inv, cpow_neg]
    · simp only [f, g]
      have hy0 : (((x + a : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hxa.ne'
      rw [show -(s + 1) - 1 = -(s + 2) by ring, cpow_neg, cpow_neg]
      push_cast
      ring

/-- **Sawtooth integral** (DLMF 25.11.26): `ζ(s,a) = -s ∫_{-a}^∞ (x - ⌊x⌋ - 1/2)/(x+a)^{s+1} dx`
for `-1 < Re s < 0`, `0 < a ≤ 1`; the integral converges conditionally at `∞` and is stated as the
limit of `∫_{-a}^X`. -/
@[dlmf 25.11.E26]
theorem tendsto_hurwitzZeta_sawtooth_integral {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun X : ℝ => -s * ∫ x in (-a)..X,
        ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)) atTop
      (𝓝 (hurwitzZeta (a : UnitAddCircle) s)) := by
  have hs1' : s ≠ 1 := by rintro rfl; norm_num at hs0
  have hsz : s ≠ 0 := by rintro rfl; simp at hs0
  obtain ⟨hfI0, hint0⟩ := sawtooth_integral_neg_param_zero hs1 hs0 ha0 ha1
  set f : ℝ → ℂ := fun x => ((Int.fract x - 1 / 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)
  set g : ℝ → ℂ := fun x =>
    ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2)
  set F : ℝ → ℂ := fun x =>
    ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)
  obtain ⟨C2, hC2⟩ := exists_abs_periodicBernoulli_le 2
  have hb2 : ∀ x, |periodicBernoulli 2 x - (bernoulli 2 : ℝ)| ≤ C2 + |(bernoulli 2 : ℝ)| :=
    fun x => (abs_sub _ _).trans (by linarith [hC2 x])
  have hb1 : ∀ x : ℝ, |Int.fract x - 1 / 2| ≤ 1 := fun x => by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have hmf : Measurable fun x : ℝ => Int.fract x - 1 / 2 := measurable_fract.sub_const _
  have hmg : Measurable fun x : ℝ => periodicBernoulli 2 x - (bernoulli 2 : ℝ) :=
    (measurable_periodicBernoulli 2).sub_const _
  have hparts : ∀ X : ℝ, 0 ≤ X → ∫ x in (0 : ℝ)..X, f x =
      F X / 2 + (s + 1) / 2 * ∫ x in (0 : ℝ)..X, g x :=
    fun X hX => sawtooth_integral_zero_eq_parts hs1 ha0 X hX
  -- limits
  have hgInt : IntegrableOn g (Ioi 0) :=
    integrableOn_bdd_div_add_cpow hmg hb2 (w := s + 2) (by simp; linarith) ha0 le_rfl
  set J := ∫ x in Ioi (0 : ℝ), g x
  have hlimJ : Tendsto (fun X : ℝ => ∫ x in (0 : ℝ)..X, g x) atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi 0 hgInt tendsto_id
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have ht : Tendsto (fun X : ℝ => (C2 + |(bernoulli 2 : ℝ)|) * (X + a) ^ (-(s.re + 1))) atTop
        (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (y := s.re + 1) (by linarith)).comp
        (tendsto_atTop_add_const_right _ a tendsto_id)).const_mul (C2 + |(bernoulli 2 : ℝ)|)
      simpa using this
    refine squeeze_zero_norm' ?_ ht
    · filter_upwards [eventually_ge_atTop 0] with X hX
      have hxa : 0 < X + a := by linarith
      simp only [F]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hxa,
        div_eq_mul_inv, ← Real.rpow_neg hxa.le]
      simp only [add_re, one_re]
      exact mul_le_mul_of_nonneg_right (hb2 X) (by positivity)
  have hlim : Tendsto (fun X : ℝ => -s * ((∫ x in (-a)..0, f x) +
      (F X / 2 + (s + 1) / 2 * ∫ x in (0 : ℝ)..X, g x))) atTop
      (𝓝 (-s * ((∫ x in (-a)..0, f x) + (0 / 2 + (s + 1) / 2 * J)))) :=
    (((hlimF.div_const 2).add (hlimJ.const_mul _)).const_add _).const_mul _
  have hval : -s * ((∫ x in (-a)..0, f x) + (0 / 2 + (s + 1) / 2 * J)) =
      hurwitzZeta (a : UnitAddCircle) s := by
    rw [← hurwitzZetaComplex_eq_hurwitzZeta ha0 ha1 hs1',
      hurwitzZetaComplex_eulerMaclaurin_two hs1' hs1 ha0, hint0]
    have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1')
    have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
    have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hpow : (a : ℂ) ^ (1 - s) = a * (a : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, cpow_add _ _ ha0', cpow_one]
    rw [hpow]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  have hfIX := intervalIntegrable_bdd_div_add_cpow hmf hb1 ha0 (w := s + 1) (by simp; linarith) hX
  rw [← intervalIntegral.integral_add_adjacent_intervals hfI0 hfIX, hparts X hX]

/-- `{Re s > c} \ {1}` is preconnected for `c < 1`. -/
private lemma isPreconnected_re_gt_diff_one {c : ℝ} (hc : c < 1) :
    IsPreconnected ({s : ℂ | c < s.re} \ {1}) := by
  exact Complex.isPreconnected_re_gt_sdiff_one hc

/-- Domination of the 25.11.27 integrand: for `x > 0` and `σ₁ ≤ Re s ≤ σ₂`,
`|β(x) x^{s-1} e^{-ax}| ≤ (x^{σ₁} + x^{σ₂-1}) e^{-Re a x}`. -/
private lemma norm_binetBeta_mul_cpow_mul_exp_le {s a : ℂ} {x σ₁ σ₂ : ℝ} (hx : 0 < x)
    (h1 : σ₁ ≤ s.re)
    (h2 : s.re ≤ σ₂) :
    ‖((DLMF.Gamma.binetBeta x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) * cexp (-(a * x))‖ ≤
      (x ^ σ₁ + x ^ (σ₂ - 1)) * Real.exp (-(a.re * x)) := by
  rw [mul_assoc, norm_mul, norm_cpow_mul_exp_neg hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (DLMF.Gamma.binetBeta_nonneg hx), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hb0 := DLMF.Gamma.binetBeta_nonneg hx
  have hp1 := Real.rpow_nonneg hx.le σ₁
  have hp2 := Real.rpow_nonneg hx.le (σ₂ - 1)
  have hp := Real.rpow_nonneg hx.le (s.re - 1)
  rcases le_or_gt x 1 with hx1 | hx1
  · have hb := DLMF.Gamma.binetBeta_le hx
    have e : x * x ^ (s.re - 1) = x ^ s.re := by
      conv_rhs => rw [show s.re = 1 + (s.re - 1) by ring]
      rw [Real.rpow_add hx, Real.rpow_one]
    have hle : x ^ s.re ≤ x ^ σ₁ := Real.rpow_le_rpow_of_exponent_ge hx hx1 h1
    nlinarith
  · have hb := DLMF.Gamma.binetBeta_le_half hx
    have hle : x ^ (s.re - 1) ≤ x ^ (σ₂ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    nlinarith

/-- The 25.11.27 integrand. -/
@[expose]
noncomputable def binetIntegrand (a s : ℂ) (x : ℝ) : ℂ :=
  ((DLMF.Gamma.binetBeta x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) * cexp (-(a * x))

/-- The defining formula of `binetIntegrand`. -/
theorem binetIntegrand_def (a s : ℂ) (x : ℝ) :
    binetIntegrand a s x =
      ((DLMF.Gamma.binetBeta x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) * cexp (-(a * x)) :=
  rfl

/-- The Binet integrand is a.e. strongly measurable on `(0, ∞)`. -/
private lemma aestronglyMeasurable_binetIntegrand (a s : ℂ) :
    AEStronglyMeasurable (binetIntegrand a s) (volume.restrict (Ioi 0)) := by
  have hb : AEStronglyMeasurable (fun x : ℝ => ((DLMF.Gamma.binetBeta x : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) :=
    (continuous_ofReal.comp_continuousOn DLMF.Gamma.continuousOn_binetBeta).aestronglyMeasurable
      measurableSet_Ioi
  have := hb.mul (aestronglyMeasurable_cpow_mul_exp_neg s a)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [binetIntegrand, Pi.mul_apply, mul_assoc]

/-- Integrability of the 25.11.27 integrand for `Re s > -1`, `Re a > 0`. -/
private lemma integrableOn_binetIntegrand {a s : ℂ} (ha : 0 < a.re) (hs : -1 < s.re) :
    IntegrableOn (binetIntegrand a s) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => (x ^ s.re + x ^ ((s.re + 1) - 1)) *
      Real.exp (-(a.re * x))) (Ioi 0) := by
    have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re + 1) (by linarith) ha
    have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re + 1) (by linarith) ha
    simp only [add_sub_cancel_right] at h1 h2 ⊢
    exact (h1.add h2).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  refine hg.mono' (aestronglyMeasurable_binetIntegrand a s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_binetBeta_mul_cpow_mul_exp_le hx le_rfl (by linarith)

/-- Holomorphy in `s` of the 25.11.27 integral on `Re s > -1`. -/
private lemma differentiableOn_integral_binetIntegrand {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun s => ∫ x in Ioi (0 : ℝ), binetIntegrand a s x)
      {s : ℂ | -1 < s.re} := by
  have hU : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const continuous_re
  refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0
    (fun s _ => aestronglyMeasurable_binetIntegrand a s) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold binetIntegrand
    exact ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).const_cpow
      (Or.inl hx0))).mul (differentiableAt_const _)
  · intro s₀ hs₀
    have hs₀' : -1 < s₀.re := hs₀
    set δ := (s₀.re + 1) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    refine ⟨Metric.ball s₀ δ, Metric.ball_mem_nhds _ hδ, fun x =>
      (x ^ (s₀.re - δ) + x ^ ((s₀.re + δ + 1) - 1)) * Real.exp (-(a.re * x)), ?_, ?_⟩
    · have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s₀.re - δ + 1)
        (by simp only [δ]; linarith) ha
      have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s₀.re + δ + 1)
        (by simp only [δ]; linarith) ha
      simp only [add_sub_cancel_right] at h1
      exact (h1.add h2).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := abs_re_le_norm (s - s₀)
      simp only [sub_re] at this
      exact norm_binetBeta_mul_cpow_mul_exp_le hx (by linarith [neg_abs_le (s.re - s₀.re)])
        (by linarith [le_abs_self (s.re - s₀.re)])

/-- 25.11.27 for `Re s > 1`, from 25.11.25 and two Gamma integrals. -/
private lemma integral_binetIntegrand_of_one_lt_re {a s : ℂ} (ha : 0 < a.re) (hs : 1 < s.re) :
    ∫ x in Ioi (0 : ℝ), binetIntegrand a s x =
      Gamma s * (hurwitzZetaComplex s a - a ^ (-s) / 2 - a ^ (1 - s) / (s - 1)) := by
  have ha' : ∀ m : ℕ, a ≠ -m := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set P : ℝ → ℂ := fun x => (x : ℂ) ^ ((s - 1) - 1) * cexp (-(a * x))
  set Q : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * cexp (-(a * x))
  have hP : IntegrableOn P (Ioi 0) := integrableOn_cpow_mul_exp_neg (by simp; linarith) ha
  have hQ : IntegrableOn Q (Ioi 0) := integrableOn_cpow_mul_exp_neg (by linarith) ha
  have hB := integrableOn_binetIntegrand ha (s := s) (by linarith)
  have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-((a + 1) * x)) /
      (1 - cexp (-(x : ℂ)))) (fun x => binetIntegrand a s x + P x - Q x / 2) (Ioi 0) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0 : ℝ) < x from hx))
    have hex : (Real.exp x : ℂ) - 1 ≠ 0 := by
      have := DLMF.Gamma.exp_sub_one_pos (show (0 : ℝ) < x from hx)
      exact_mod_cast this.ne'
    have h1 : 1 - cexp (-(x : ℂ)) ≠ 0 := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp]
      intro h; apply hex
      have he : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
      field_simp at h; linear_combination h
    simp only [binetIntegrand, DLMF.Gamma.binetBeta, P, Q]
    rw [cpow_sub (x := (x : ℂ)) (s - 1) 1 hx0, cpow_one]
    push_cast
    rw [show -((a + 1) * (x : ℂ)) = -(a * x) + -(x : ℂ) by ring, Complex.exp_add,
      Complex.exp_neg (x : ℂ), ← Complex.ofReal_exp]
    have he : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
    field_simp
    ring
  have h25 := hurwitzZetaComplex_eq_integral hs (a := a + 1) (by simp; linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_sub (f := fun x => binetIntegrand a s x + P x) (g := fun x => Q x / 2)
      (hB.add hP) (hQ.div_const 2), integral_add hB hP, integral_div] at h25
  have hPi : ∫ x in Ioi (0 : ℝ), P x = Gamma (s - 1) * a ^ (-(s - 1)) :=
    DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) ha
  have hQi : ∫ x in Ioi (0 : ℝ), Q x = Gamma s * a ^ (-s) :=
    DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi (by linarith) ha
  rw [hPi, hQi] at h25
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hG1 : Gamma s = (s - 1) * Gamma (s - 1) := by
    rw [← Complex.Gamma_add_one _ hs1']; ring_nf
  rw [hurwitzZetaComplex_eq_add_one hs1 ha', h25, hG1]
  rw [hG1] at hG
  have hG' : Gamma (s - 1) ≠ 0 := right_ne_zero_of_mul hG
  rw [show -(s - 1) = 1 - s by ring]
  field_simp
  ring

/-- **Integral with the Bernoulli generating function** (DLMF 25.11.27): for `Re s > -1`, `s ≠ 1`,
`Re a > 0`, `ζ(s,a) = a^{-s}/2 + a^{1-s}/(s-1) + (1/Γ(s)) ∫_0^∞ (1/(e^x-1) - 1/x + 1/2) x^{s-1}
e^{-ax} dx`. -/
@[dlmf 25.11.E27]
theorem hurwitzZetaComplex_eq_integral_bernoulli {s a : ℂ} (hs : s ≠ 1) (hs0 : -1 < s.re)
    (ha : 0 < a.re) :
    hurwitzZetaComplex s a = a ^ (-s) / 2 + a ^ (1 - s) / (s - 1) + 1 / Gamma s *
      ∫ x in Ioi (0 : ℝ), ((1 / (Real.exp x - 1) - 1 / x + 1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) *
        cexp (-(a * x)) := by
  change _ = _ + _ + 1 / Gamma s * ∫ x in Ioi (0 : ℝ), binetIntegrand a s x
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have han : ∀ n : ℕ, a + n ≠ 0 := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set W : Set ℂ := {t : ℂ | -1 < t.re} \ {1}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  set G : ℂ → ℂ := fun t => a ^ (-t) / 2 + a ^ (1 - t) / (t - 1) +
    1 / Gamma t * ∫ x in Ioi (0 : ℝ), binetIntegrand a t x
  have hF : DifferentiableOn ℂ (fun t => hurwitzZetaComplex t a) W := fun t ht =>
    (differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' ht.2 han).differentiableWithinAt
  have hG : DifferentiableOn ℂ G W := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2
    have hI := (differentiableOn_integral_binetIntegrand ha t ht.1).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds ht.1)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.add (DifferentiableAt.add ?_ ?_) ?_
    · exact ((differentiableAt_id.neg).const_cpow (Or.inl ha0)).div_const _
    · exact (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl ha0)).div
        (differentiableAt_id.sub_const 1) ht1
    · have h1 : DifferentiableAt ℂ (fun t : ℂ => 1 / Gamma t) t := by
        simpa only [one_div] using Complex.differentiable_one_div_Gamma t
      exact h1.mul hI
  have heq : EqOn (fun t => hurwitzZetaComplex t a) G W := by
    refine (hF.analyticOnNhd hW).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hW)
      (isPreconnected_re_gt_diff_one (by norm_num)) (show (2 : ℂ) ∈ W by norm_num [W]) ?_
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with t ht
    have hΓ : Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    simp only [G, integral_binetIntegrand_of_one_lt_re ha ht]
    field_simp
    ring
  exact heq ⟨hs0, hs⟩

/-- The bracket of DLMF 25.11.28, `1/(eˣ-1) - 1/x + 1/2 - ∑_{k=1}^n B_{2k}/(2k)! x^{2k-1}`. -/
private def bernoulliRemainder (n : ℕ) (x : ℝ) : ℝ :=
  1 / (Real.exp x - 1) - 1 / x + 1 / 2 -
    ∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℝ) / (2 * k)! * x ^ (2 * k - 1)

/-- The bracket of 25.11.28 is `O(x^{2n+1})` uniformly on `x > 0`. -/
private lemma abs_bernoulliRemainder_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |bernoulliRemainder n x| ≤ 2 * DLMF.Gamma.binetRemConst n * x ^ (2 * n + 1) := by
  have h := DLMF.Gamma.abs_binetBeta_div_sub_binetPoly_le n hx
  have heq : bernoulliRemainder n x =
      x * (DLMF.Gamma.binetBeta x / x - DLMF.Gamma.binetPoly n x) := by
    simp only [bernoulliRemainder, DLMF.Gamma.binetBeta, DLMF.Gamma.binetPoly, mul_sub,
      Finset.mul_sum]
    rw [mul_div_cancel₀ _ hx.ne']
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ]
    ring
  rw [heq, abs_mul, abs_of_pos hx, pow_succ]
  calc x * |DLMF.Gamma.binetBeta x / x - DLMF.Gamma.binetPoly n x|
      ≤ x * (2 * DLMF.Gamma.binetRemConst n * x ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left h hx.le
    _ = _ := by ring

/-- Domination of the 25.11.28 integrand on `σ₁ ≤ Re s ≤ σ₂`. -/
private lemma norm_bernoulliRemainder_mul_le (n : ℕ) {s a : ℂ} {x σ₁ σ₂ : ℝ} (hx : 0 < x)
    (h1 : σ₁ ≤ s.re) (h2 : s.re ≤ σ₂) :
    ‖((bernoulliRemainder n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) * cexp (-(a * x))‖ ≤
      2 * DLMF.Gamma.binetRemConst n * ((x ^ (σ₁ + (2 * n + 1) - 1) +
        x ^ (σ₂ + (2 * n + 1) - 1)) * Real.exp (-(a.re * x))) := by
  rw [mul_assoc, norm_mul, norm_cpow_mul_exp_neg hx, Complex.norm_real, Real.norm_eq_abs]
  have hR := abs_bernoulliRemainder_le n hx
  have hC : 0 ≤ 2 * DLMF.Gamma.binetRemConst n * x ^ (2 * n + 1) := (abs_nonneg _).trans hR
  have hp : x ^ (2 * n + 1) * x ^ (s.re - 1) = x ^ (s.re + (2 * n + 1) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; push_cast; ring_nf
  have hmono : x ^ (s.re + (2 * n + 1) - 1) ≤
      x ^ (σ₁ + (2 * n + 1) - 1) + x ^ (σ₂ + (2 * n + 1) - 1) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show σ₁ + (2 * n + 1) - 1 ≤
        s.re + (2 * n + 1) - 1 by linarith)
      linarith [Real.rpow_nonneg hx.le (σ₂ + (2 * n + 1) - 1)]
    · have := Real.rpow_le_rpow_of_exponent_le hx1.le (show s.re + (2 * n + 1) - 1 ≤
        σ₂ + (2 * n + 1) - 1 by linarith)
      linarith [Real.rpow_nonneg hx.le (σ₁ + (2 * n + 1) - 1)]
  have hS : 0 ≤ DLMF.Gamma.binetRemConst n := by
    have : 0 ≤ 2 * DLMF.Gamma.binetRemConst n * x ^ (2 * n + 1) := hC
    have hxp : 0 < x ^ (2 * n + 1) := by positivity
    nlinarith
  have he := Real.exp_pos (-(a.re * x))
  calc |bernoulliRemainder n x| * (x ^ (s.re - 1) * Real.exp (-(a.re * x)))
      ≤ 2 * DLMF.Gamma.binetRemConst n * x ^ (2 * n + 1) *
          (x ^ (s.re - 1) * Real.exp (-(a.re * x))) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = 2 * DLMF.Gamma.binetRemConst n * (x ^ (s.re + (2 * n + 1) - 1) *
          Real.exp (-(a.re * x))) := by rw [← hp]; ring
    _ ≤ _ := by gcongr

/-- The 25.11.28 integrand. -/
private def bernoulliRemainderIntegrand (n : ℕ) (a s : ℂ) (x : ℝ) : ℂ :=
  ((bernoulliRemainder n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) * cexp (-(a * x))

/-- The Bernoulli remainder integrand is almost everywhere strongly measurable. -/
private lemma aestronglyMeasurable_bernoulliRemainderIntegrand (n : ℕ) (a s : ℂ) :
    AEStronglyMeasurable (bernoulliRemainderIntegrand n a s) (volume.restrict (Ioi 0)) := by
  have hm : Measurable (bernoulliRemainder n) := by
    unfold bernoulliRemainder
    fun_prop
  have := (Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul
    (aestronglyMeasurable_cpow_mul_exp_neg s a) (μ := volume.restrict (Ioi 0))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [bernoulliRemainderIntegrand, Pi.mul_apply, Function.comp, mul_assoc]

/-- The Bernoulli remainder integrand is integrable on the positive half-line. -/
private lemma integrableOn_bernoulliRemainderIntegrand (n : ℕ) {a s : ℂ} (ha : 0 < a.re)
    (hs : -(2 * n + 1 : ℝ) < s.re) :
    IntegrableOn (bernoulliRemainderIntegrand n a s) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => 2 * DLMF.Gamma.binetRemConst n *
      ((x ^ (s.re + (2 * n + 1) - 1) + x ^ (s.re + (2 * n + 1) - 1)) *
        Real.exp (-(a.re * x)))) (Ioi 0) := by
    have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re + (2 * n + 1))
      (by linarith) ha
    refine IntegrableOn.congr_fun ((h1.add h1).const_mul (2 * DLMF.Gamma.binetRemConst n))
      (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  refine hg.mono' (aestronglyMeasurable_bernoulliRemainderIntegrand n a s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_bernoulliRemainder_mul_le n hx le_rfl le_rfl

/-- The Bernoulli remainder integral is holomorphic in its stated parameter domain. -/
private lemma differentiableOn_integral_bernoulliRemainderIntegrand (n : ℕ) {a : ℂ}
    (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun s => ∫ x in Ioi (0 : ℝ), bernoulliRemainderIntegrand n a s x)
      {s : ℂ | -(2 * n + 1 : ℝ) < s.re} := by
  have hU : IsOpen {s : ℂ | -(2 * n + 1 : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0
    (fun s _ => aestronglyMeasurable_bernoulliRemainderIntegrand n a s) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold bernoulliRemainderIntegrand
    exact ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).const_cpow
      (Or.inl hx0))).mul (differentiableAt_const _)
  · intro s₀ hs₀
    have hs₀' : -(2 * n + 1 : ℝ) < s₀.re := hs₀
    set δ := (s₀.re + (2 * n + 1)) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    refine ⟨Metric.ball s₀ δ, Metric.ball_mem_nhds _ hδ, fun x =>
      2 * DLMF.Gamma.binetRemConst n * ((x ^ ((s₀.re - δ) + (2 * n + 1) - 1) +
        x ^ ((s₀.re + δ) + (2 * n + 1) - 1)) * Real.exp (-(a.re * x))), ?_, ?_⟩
    · have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (s₀.re - δ) + (2 * n + 1))
        (by simp only [δ]; linarith) ha
      have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (s₀.re + δ) + (2 * n + 1))
        (by simp only [δ]; linarith) ha
      refine IntegrableOn.congr_fun ((h1.add h2).const_mul (2 * DLMF.Gamma.binetRemConst n))
        (fun x _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := abs_re_le_norm (s - s₀)
      simp only [sub_re] at this
      exact norm_bernoulliRemainder_mul_le n hx (by linarith [neg_abs_le (s.re - s₀.re)])
        (by linarith [le_abs_self (s.re - s₀.re)])

/-- 25.11.28 for `Re s > 1`, from 25.11.27 and Gamma integrals. -/
private lemma integral_bernoulliRemainderIntegrand_of_one_lt_re (n : ℕ) {a s : ℂ}
    (ha : 0 < a.re) (hs : 1 < s.re) :
    ∫ x in Ioi (0 : ℝ), bernoulliRemainderIntegrand n a s x =
      Gamma s * (hurwitzZetaComplex s a - a ^ (-s) / 2 - a ^ (1 - s) / (s - 1) -
        ∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℂ) / (2 * k)! * pochhammer s (2 * k - 1) *
          a ^ (1 - s - 2 * k)) := by
  set c : ℕ → ℂ := fun k => (bernoulli (2 * k) : ℂ) / (2 * k)!
  set P : ℕ → ℝ → ℂ := fun k x =>
    (x : ℂ) ^ ((s + ((2 * k - 1 : ℕ) : ℂ)) - 1) * cexp (-(a * x))
  have hP : ∀ k ∈ Finset.Icc 1 n, IntegrableOn (P k) (Ioi 0) := fun k _ =>
    integrableOn_cpow_mul_exp_neg (by simp; linarith) ha
  have hB := integrableOn_binetIntegrand ha (s := s) (by linarith)
  have heq : EqOn (bernoulliRemainderIntegrand n a s)
      (fun x => binetIntegrand a s x - ∑ k ∈ Finset.Icc 1 n, c k * P k x) (Ioi 0) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0 : ℝ) < x from hx))
    simp only [bernoulliRemainderIntegrand, bernoulliRemainder, binetIntegrand,
      DLMF.Gamma.binetBeta, P, c]
    push_cast
    rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (x : ℂ) ^ (s + ((2 * k - 1 : ℕ) : ℂ) - 1) =
        (x : ℂ) ^ (2 * k - 1) * (x : ℂ) ^ (s - 1) := by
      rw [show s + ((2 * k - 1 : ℕ) : ℂ) - 1 = (s - 1) + ((2 * k - 1 : ℕ) : ℂ) by ring,
        cpow_add _ _ hx0, cpow_natCast]
      ring
    rw [hpow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hB
    (integrable_finsetSum _ fun k hk => (hP k hk).const_mul (c k)), integral_finsetSum _
    fun k hk => (hP k hk).const_mul (c k), integral_binetIntegrand_of_one_lt_re ha hs]
  suffices hsum : ∑ k ∈ Finset.Icc 1 n, ∫ x in Ioi (0 : ℝ), c k * P k x =
      Gamma s * ∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℂ) / (2 * k)! *
          pochhammer s (2 * k - 1) *
        a ^ (1 - s - 2 * k) by
    rw [hsum]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [integral_const_mul, DLMF.Gamma.integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) ha,
    DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma (by linarith)]
  have hcast : ((2 * k - 1 : ℕ) : ℂ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, show -(s + (2 * (k : ℂ) - 1)) = 1 - s - 2 * k by ring]
  ring

/-- **Integral with `n` Bernoulli terms removed** (DLMF 25.11.28): for `Re s > -(2n+1)`, `s ≠ 1`,
`Re a > 0`. -/
@[dlmf 25.11.E28]
theorem hurwitzZetaComplex_eq_integral_bernoulli_sub (n : ℕ) {s a : ℂ} (hs : s ≠ 1)
    (hs0 : -(2 * n + 1 : ℝ) < s.re) (ha : 0 < a.re) :
    hurwitzZetaComplex s a = a ^ (-s) / 2 + a ^ (1 - s) / (s - 1) +
      (∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℂ) / (2 * k)! * pochhammer s (2 * k - 1) *
        a ^ (1 - s - 2 * k)) +
      1 / Gamma s * ∫ x in Ioi (0 : ℝ),
        ((1 / (Real.exp x - 1) - 1 / x + 1 / 2 -
          ∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℝ) / (2 * k)! * x ^ (2 * k - 1) : ℝ) : ℂ) *
          (x : ℂ) ^ (s - 1) * cexp (-(a * x)) := by
  change _ = _ + _ + _ + 1 / Gamma s * ∫ x in Ioi (0 : ℝ), bernoulliRemainderIntegrand n a s x
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have han : ∀ m : ℕ, a + m ≠ 0 := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  set W : Set ℂ := {t : ℂ | -(2 * n + 1 : ℝ) < t.re} \ {1}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  set G : ℂ → ℂ := fun t => a ^ (-t) / 2 + a ^ (1 - t) / (t - 1) +
    (∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℂ) / (2 * k)! * pochhammer t (2 * k - 1) *
      a ^ (1 - t - 2 * k)) +
    1 / Gamma t * ∫ x in Ioi (0 : ℝ), bernoulliRemainderIntegrand n a t x
  have hF : DifferentiableOn ℂ (fun t => hurwitzZetaComplex t a) W := fun t ht =>
    (differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' ht.2 han).differentiableWithinAt
  have hG : DifferentiableOn ℂ G W := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2
    have hI := (differentiableOn_integral_bernoulliRemainderIntegrand n ha t ht.1).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds ht.1)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.add (DifferentiableAt.add (DifferentiableAt.add ?_ ?_) ?_) ?_
    · exact ((differentiableAt_id.neg).const_cpow (Or.inl ha0)).div_const _
    · exact (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl ha0)).div
        (differentiableAt_id.sub_const 1) ht1
    · refine DifferentiableAt.fun_sum fun k _ => ?_
      refine ((differentiableAt_const _).mul ?_).mul
        ((((differentiableAt_const _).sub differentiableAt_id).sub_const _).const_cpow
          (Or.inl ha0))
      exact (Polynomial.differentiable _).differentiableAt
    · have h1 : DifferentiableAt ℂ (fun t : ℂ => 1 / Gamma t) t := by
        simpa only [one_div] using Complex.differentiable_one_div_Gamma t
      exact h1.mul hI
  have heq : EqOn (fun t => hurwitzZetaComplex t a) G W := by
    refine (hF.analyticOnNhd hW).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hW)
      (isPreconnected_re_gt_diff_one (by linarith)) (show (2 : ℂ) ∈ W by
        refine ⟨?_, by norm_num⟩
        show -(2 * n + 1 : ℝ) < (2 : ℂ).re
        simp only [re_ofNat]; linarith) ?_
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with t ht
    have hΓ : Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    simp only [G, integral_bernoulliRemainderIntegrand_of_one_lt_re n ha ht]
    field_simp
    ring
  exact heq ⟨hs0, hs⟩

/-- DLMF 25.5.7 for all `n`, `Re s > -(2n+1)`, `s ≠ 1`: the case `a = 1` of 25.11.28;
stronger than DLMF, which assumes `n ≥ 1`. -/
@[dlmf 25.5.E7 "stronger than DLMF: n = 0 allowed"]
theorem riemannZeta_eq_half_add_bernoulli_integral' {s : ℂ} {n : ℕ}
    (hs : -(2 * n + 1 : ℝ) < s.re) (hs1 : s ≠ 1) :
    IntegrableOn (fun x : ℝ => (1 / (cexp x - 1) - 1 / x + 1 / 2 -
        ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
          (x : ℂ) ^ (2 * m - 1)) * (x : ℂ) ^ (s - 1) / cexp x) (Ioi 0) ∧
      riemannZeta s = 1 / 2 + 1 / (s - 1) +
        ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
          (ascPochhammer ℂ (2 * m - 1)).eval s +
        1 / Gamma s * ∫ x in Ioi (0 : ℝ), (1 / (cexp x - 1) - 1 / x + 1 / 2 -
          ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
            (x : ℂ) ^ (2 * m - 1)) * (x : ℂ) ^ (s - 1) / cexp x := by
  have hI := integrableOn_bernoulliRemainderIntegrand n (a := 1) (by norm_num) hs
  have hv := hurwitzZetaComplex_eq_integral_bernoulli_sub n (a := 1) hs1 hs (by norm_num)
  have heq : EqOn (fun x : ℝ => (1 / (cexp x - 1) - 1 / x + 1 / 2 -
      ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
        (x : ℂ) ^ (2 * m - 1)) * (x : ℂ) ^ (s - 1) / cexp x)
      (bernoulliRemainderIntegrand n 1 s) (Ioi 0) := by
    intro x _
    simp only [bernoulliRemainderIntegrand, bernoulliRemainder, one_mul, Complex.exp_neg]
    push_cast
    rw [div_eq_mul_inv]
  refine ⟨hI.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← hurwitzZetaComplex_one hs1]
  change _ = _ + _ + _ + 1 / Gamma s * ∫ x in Ioi (0 : ℝ), ((1 / (Real.exp x - 1) - 1 / x + 1 / 2 -
      ∑ k ∈ Finset.Icc 1 n, (bernoulli (2 * k) : ℝ) / (2 * k)! * x ^ (2 * k - 1) : ℝ) : ℂ) *
      (x : ℂ) ^ (s - 1) * cexp (-(1 * x))
  rw [hv]
  simp only [one_cpow]
  ring_nf

/-- DLMF 25.5.7: for `n ≥ 1`, `Re s > -(2n+1)`, `s ≠ 1`,
`ζ(s) = ½ + 1/(s-1) + ∑_{m=1}^{n} (B_{2m}/(2m)!) (s)_{2m-1}
  + Γ(s)⁻¹ ∫₀^∞ (1/(eˣ-1) - 1/x + ½ - ∑_{m=1}^{n} (B_{2m}/(2m)!) x^{2m-1}) x^{s-1} e^{-x} dx`,
with the Pochhammer symbol `(s)_k = ascPochhammer ℂ k` evaluated at `s`. -/
@[dlmf 25.5.E7]
theorem riemannZeta_eq_half_add_bernoulli_integral {s : ℂ} {n : ℕ} (_hn : 1 ≤ n)
    (hs : -(2 * n + 1 : ℝ) < s.re) (hs1 : s ≠ 1) :
    IntegrableOn (fun x : ℝ => (1 / (cexp x - 1) - 1 / x + 1 / 2 -
        ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
          (x : ℂ) ^ (2 * m - 1)) * (x : ℂ) ^ (s - 1) / cexp x) (Ioi 0) ∧
      riemannZeta s = 1 / 2 + 1 / (s - 1) +
        ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
          (ascPochhammer ℂ (2 * m - 1)).eval s +
        1 / Gamma s * ∫ x in Ioi (0 : ℝ), (1 / (cexp x - 1) - 1 / x + 1 / 2 -
          ∑ m ∈ Finset.Icc (1 : ℕ) n, (bernoulli (2 * m) : ℂ) / (2 * m).factorial *
            (x : ℂ) ^ (2 * m - 1)) * (x : ℂ) ^ (s - 1) / cexp x :=
  riemannZeta_eq_half_add_bernoulli_integral' hs hs1

/-- **Hermite's formula** (DLMF 25.11.29): for `s ≠ 1` and `Re a > 0`,
`ζ(s,a) = a^{-s}/2 + a^{1-s}/(s-1) + 2 ∫_0^∞ sin(s arctan(x/a))/((a²+x²)^{s/2}(e^{2πx}-1)) dx`,
principal branches of `arctan` and of the power (for `Re a > 0`, `x > 0` the argument `x/a` avoids
the cuts of `arctan` and `a² + x²` avoids `(-∞, 0]`). -/
@[dlmf 25.11.E29]
theorem hurwitzZetaComplex_hermite {s a : ℂ} (hs : s ≠ 1) (ha : 0 < a.re) :
    hurwitzZetaComplex s a = a ^ (-s) / 2 + a ^ (1 - s) / (s - 1) +
      2 * ∫ x in Ioi (0 : ℝ), Complex.sin (s * Complex.arctan (x / a)) /
        ((a ^ 2 + (x : ℂ) ^ 2) ^ (s / 2) * (Real.exp (2 * π * x) - 1 : ℝ)) := by
  simpa only [HermiteIntegral.kernel, div_div] using
    HermiteIntegral.hurwitzZetaComplex_eq_kernel ha hs


end DLMF.Zeta

end
