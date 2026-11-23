/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Summability.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Fractional integration under absolute Fubini hypotheses

Andrews, Askey and Roy, *Special Functions*, Appendix B, §B.3, pp. 604–605.
The fractional integral of a power is evaluated through the beta integral.
The Riemann–Liouville semigroup and duality laws follow from absolute integrability
of their triangular kernels. For integrable data on a finite interval, the
semigroup law holds almost everywhere. Abel's half-integral inversion for
locally integrable data follows from the Lebesgue differentiation theorem.
-/

public noncomputable section

open MeasureTheory Filter Set Complex
open scoped Topology

namespace DLMF.AlgebraicAnalytic

/-- DLMF 1.15.50 for a single power (power rule): for `ℜα > 0`, `ℜμ > -1` and `x > 0`,
`I^α t^μ = Γ(μ+1)/Γ(μ+α+1) x^{μ+α}`. For `μ = k` this is the `k`-th term of 1.15.50,
`k!/Γ(k+α+1) x^{k+α}`; stronger than DLMF (complex `μ`). -/
@[dlmf 1.15.E50]
theorem fractionalIntegral_cpow {α μ : ℂ} (hα : 0 < α.re) (hμ : -1 < μ.re) {x : ℝ}
    (hx : 0 < x) :
    fractionalIntegral α (fun t => (t : ℂ) ^ μ) x =
      Complex.Gamma (μ + 1) / Complex.Gamma (μ + α + 1) * (x : ℂ) ^ (μ + α) := by
  unfold fractionalIntegral
  set g : ℝ → ℂ := fun t => ((x - t : ℝ) : ℂ) ^ (α - 1) * (t : ℂ) ^ μ with hg
  have hx0 : (0 : ℝ) ≤ x := hx.le
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : x • (∫ u in (0 : ℝ)..1, g (x * u)) = ∫ t in (0 : ℝ)..x, g t := by
    have := intervalIntegral.smul_integral_comp_mul_left g x (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at this
    exact this
  have h2 : (∫ u in (0 : ℝ)..1, g (x * u)) =
      (x : ℂ) ^ (α - 1 + μ) * Complex.betaIntegral (μ + 1) α := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [hg]
    have e1 : ((x - x * u : ℝ) : ℂ) = ((x * (1 - u) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hx0 (by linarith [hu.2]),
      Complex.mul_cpow_ofReal_nonneg hx0 hu.1, Complex.cpow_add _ _ hxc]
    push_cast
    ring_nf
  have h3 : (∫ t in (0 : ℝ)..x, g t) = (x : ℂ) ^ (μ + α) * Complex.betaIntegral (μ + 1) α := by
    rw [← h1, h2, Complex.real_smul, ← mul_assoc]
    congr 1
    have hp : (x : ℂ) ^ (μ + α) = x * (x : ℂ) ^ (α - 1 + μ) := by
      rw [show μ + α = 1 + (α - 1 + μ) by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]
    exact hp.symm
  rw [h3]
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := μ + 1) (t := α)
    (by simp; linarith) hα
  have hG : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hG2 : Complex.Gamma (μ + 1 + α) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e : μ + α + 1 = μ + 1 + α := by ring
  rw [e]
  field_simp
  linear_combination (-(x : ℂ) ^ (μ + α)) * hb

/-- The shifted Beta integral `∫_u^x (x-t)^{α-1} (t-u)^{β-1} dt = B(α,β) (x-u)^{α+β-1}`. -/
private lemma integral_cpow_mul_cpow_shift {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {u x : ℝ}
    (hux : u < x) :
    ∫ t in u..x, ((x - t : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        ((x - u : ℝ) : ℂ) ^ (α + β - 1) := by
  have h := fractionalIntegral_cpow (α := α) (μ := β - 1) hα (by simp; linarith)
    (sub_pos.mpr hux)
  unfold fractionalIntegral at h
  have hs := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ => (((x - u) - s : ℝ) : ℂ) ^ (α - 1) * (s : ℂ) ^ (β - 1)) u (a := u) (b := x)
  simp only [sub_self] at hs
  have he : (fun t : ℝ => ((x - t : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1)) =
      fun t => (((x - u) - (t - u) : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1) := by
    funext t; congr 3; ring
  rw [he, hs]
  have hg : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  rw [inv_mul_eq_iff_eq_mul₀ hg] at h
  rw [h, show β - 1 + 1 = β by ring, show β - 1 + α + 1 = α + β by ring,
    show β - 1 + α = α + β - 1 by ring]
  field_simp

/-- `∫₀^t (t - u)^{b-1} du = t^b/b` for `b > 0`, `t ≥ 0`. -/
private lemma integral_sub_rpow {b t : ℝ} (hb : 0 < b) :
    ∫ u in (0 : ℝ)..t, (t - u) ^ (b - 1) = t ^ b / b := by
  rw [intervalIntegral.integral_comp_sub_left (fun v => v ^ (b - 1)) t, sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hb.ne', sub_zero]

/-- `u ↦ (t - u)^{b-1}` is integrable on `(0, t]` for `b > 0`. -/
private lemma integrableOn_sub_rpow {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => (t - u) ^ (b - 1)) (Ioc 0 t) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := b - 1) (a := 0) (b := t)
    (by linarith)).comp_sub_left t
  rw [sub_self, sub_zero] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h.symm

/-- The integrand on the triangle where the inner integration variable is smaller. -/
private def fractionalTriangle (α β : ℂ) (f : ℝ → ℂ) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (if p.2 < p.1 then ((x - p.1 : ℝ) : ℂ) ^ (α - 1) *
    ((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) else 0) * f p.2

/-- The beta integral evaluates the convolution on any finite interval with an integrable
triangular kernel. -/
private theorem riemannLiouvilleIntegralFrom_comp_of_integrable {a x : ℝ} (hax : a ≤ x)
    {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (f : ℝ → ℂ)
    (hGi : Integrable (fractionalTriangle α β f x)
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x)))) :
    riemannLiouvilleIntegralFrom a α (riemannLiouvilleIntegralFrom a β f) x =
      riemannLiouvilleIntegralFrom a (α + β) f x := by
  rcases hax.eq_or_lt with rfl | hx
  · simp [riemannLiouvilleIntegralFrom]
  set μ : Measure ℝ := volume.restrict (Ioo a x) with hμ
  set G := fractionalTriangle α β f x with hG
  have hA : ∀ t ∈ Ioo a x, ∫ u, G (t, u) ∂μ =
      ((x - t : ℝ) : ℂ) ^ (α - 1) * ∫ u in a..t, ((t - u : ℝ) : ℂ) ^ (β - 1) * f u := by
    intro t ht
    have he : (fun u => G (t, u)) = (Iio t).indicator
        (fun u => ((x - t : ℝ) : ℂ) ^ (α - 1) * (((t - u : ℝ) : ℂ) ^ (β - 1) * f u)) := by
      funext u
      simp only [hG, fractionalTriangle, indicator, mem_Iio]
      split_ifs <;> ring
    rw [he, integral_indicator measurableSet_Iio, hμ,
      Measure.restrict_restrict measurableSet_Iio,
      show Iio t ∩ Ioo a x = Ioo a t by
        ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩,
      integral_const_mul, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hB : ∀ u ∈ Ioo a x, ∫ t, G (t, u) ∂μ =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        (((x - u : ℝ) : ℂ) ^ (α + β - 1) * f u) := by
    intro u hu
    have he : (fun t => G (t, u)) = (Ioi u).indicator
        (fun t => ((x - t : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1) * f u) := by
      funext t
      simp only [hG, fractionalTriangle, indicator, mem_Ioi]
      split_ifs <;> ring
    rw [he, integral_indicator measurableSet_Ioi, hμ,
      Measure.restrict_restrict measurableSet_Ioi, integral_mul_const,
      show Ioi u ∩ Ioo a x = Ioo u x by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hu.1.trans h1, h2⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      integral_cpow_mul_cpow_shift hα hβ hu.2]
    ring
  have hΓα : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hΓβ : Complex.Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ
  have hΓ : Complex.Gamma (α + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hL : ∫ t in a..x, ((x - t : ℝ) : ℂ) ^ (α - 1) * riemannLiouvilleIntegralFrom a β f t =
      (Complex.Gamma β)⁻¹ * ∫ t, ∫ u, G (t, u) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, hμ,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [← hμ, hA t ht, riemannLiouvilleIntegralFrom]
    ring
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun t u => G (t, u)) hGi
  have hR : ∫ u, ∫ t, G (t, u) ∂μ ∂μ = Complex.Gamma α * Complex.Gamma β /
      Complex.Gamma (α + β) * ∫ u in a..x, ((x - u : ℝ) : ℂ) ^ (α + β - 1) * f u := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
      hμ]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [← hμ, hB u hu]
  conv_lhs => rw [riemannLiouvilleIntegralFrom]
  rw [hL, hswap, hR]
  conv_rhs => rw [riemannLiouvilleIntegralFrom]
  field_simp

-- The original measurability hypothesis is retained in the public statement.
set_option linter.unusedVariables false in
/-- The fractional-integral semigroup law under the absolute Fubini hypothesis.
Andrews–Askey–Roy, *Special Functions*, Appendix B, §B.3, pp. 604–605
(synopsis AAR-B.2–B.3). All powers use the principal complex power of a
positive real base on the integration triangle. -/
theorem fractionalIntegral_fractionalIntegral_of_integrable
    {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ} (hx : 0 ≤ x)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 x)))
    (hFubini : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < x then
        ((x - p.1 : ℝ) : ℂ) ^ (α - 1) *
          ((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) * f p.2 else 0)) :
    fractionalIntegral α (fractionalIntegral β f) x = fractionalIntegral (α + β) f x := by
  have hGi : Integrable (fractionalTriangle α β f x)
      ((volume.restrict (Ioo 0 x)).prod (volume.restrict (Ioo 0 x))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hFubini.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    obtain ⟨⟨_, htx⟩, ⟨hu0, _⟩⟩ := hp
    by_cases h : p.2 < p.1
    · simp only [fractionalTriangle, hu0, h, htx, and_self, ↓reduceIte]
    · simp only [fractionalTriangle, h, false_and, and_false, ↓reduceIte, zero_mul]
  exact riemannLiouvilleIntegralFrom_comp_of_integrable hx hα hβ f hGi

/-- The real Beta kernel on a shifted interval, evaluated by the complex formula. -/
private lemma integral_rpow_mul_rpow_shift {A B u x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hux : u < x) :
    ∫ t in u..x, (x - t) ^ (A - 1) * (t - u) ^ (B - 1) =
      Real.Gamma A * Real.Gamma B / Real.Gamma (A + B) * (x - u) ^ (A + B - 1) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in u..x, ((x - t : ℝ) : ℂ) ^ ((A : ℂ) - 1) *
        ((t - u : ℝ) : ℂ) ^ ((B : ℂ) - 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hux.le fun t ht => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
        Complex.ofReal_cpow (sub_nonneg.mpr ht.1.le)]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by
      rw [integral_cpow_mul_cpow_shift (by simpa using hA) (by simpa using hB) hux]
      rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr hux.le)]
      simp only [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_div]

/-- Integrating the norm in the outer variable leaves a single positive power of the distance
to the endpoint, times the norm of the input. -/
private lemma integrable_fractionalTriangle_of_integrable_weight {a x : ℝ}
    {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {f : ℝ → ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u => (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    Integrable (fractionalTriangle α β f x)
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a x)
  let K (p : ℝ × ℝ) : ℂ := if p.2 < p.1 then
    ((x - p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) else 0
  have hK : Measurable K := by
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    fun_prop
  set C := Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re) with hC
  have hCpos : 0 < C := div_pos
    (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
    (Real.Gamma_pos_of_pos (add_pos hα hβ))
  have hsec (u : ℝ) (hu : u ∈ Ioo a x) :
      ∫ t, ‖fractionalTriangle α β f x (t, u)‖ ∂μ =
        C * ((x - u) ^ (α.re + β.re - 1) * ‖f u‖) := by
    let W (t : ℝ) := (x - t) ^ (α.re - 1) * (t - u) ^ (β.re - 1) * ‖f u‖
    calc
      _ = ∫ t, (Ioi u).indicator W t ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only [fractionalTriangle, Set.indicator, Set.mem_Ioi]
        split_ifs with h
        · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
            Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr h), sub_re, sub_re, one_re]
        · simp only [zero_mul, norm_zero]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioi]
        have hs : Ioi u ∩ Ioo a x = Ioo u x := by
          ext t
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hu.1.trans h.1, h.2⟩⟩⟩
        simp only [μ, Measure.restrict_restrict measurableSet_Ioi, hs, W, integral_mul_const]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
          integral_rpow_mul_rpow_shift hα hβ hu.2]
        ring
  apply (integrable_prod_iff' (hK.aestronglyMeasurable.mul hm.comp_snd)).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    by_cases hf : f u = 0
    · change Integrable (fun t => fractionalTriangle α β f x (t, u)) μ
      simp only [fractionalTriangle, hf, mul_zero, integrable_fun_zero]
    · have hn : Integrable (fun t => ‖fractionalTriangle α β f x (t, u)‖) μ := by
        apply Integrable.of_integral_ne_zero
        rw [hsec u hu]
        exact (mul_pos hCpos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
          (norm_pos_iff.mpr hf))).ne'
      refine hn.mono' ?_ (Eventually.of_forall fun _ => le_rfl)
      have hKu : Measurable (fun t : ℝ => K (t, u)) :=
        hK.comp (by fun_prop)
      change AEStronglyMeasurable (fun t => K (t, u) * f u) μ
      exact (hKu.mul measurable_const).aestronglyMeasurable
  · exact IntegrableOn.congr_fun (hw.const_mul C) (fun u hu => (hsec u hu).symm)
      measurableSet_Ioo

/-- Abel's inversion of a half-integral for locally integrable data.
Andrews–Askey–Roy, *Special Functions*, Appendix B, §B.3, pp. 604–605
(synopsis AAR-B.2–B.3). The derivative equality is necessarily almost everywhere. -/
theorem ae_hasDerivAt_fractionalIntegral_half_twice {f : ℝ → ℂ}
    (hf : ∀ b : ℝ, 0 < b → IntegrableOn f (Set.Icc 0 b)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi 0),
      HasDerivAt (fun y : ℝ => fractionalIntegral (1 / 2) (fractionalIntegral (1 / 2) f) y)
        (f x) x := by
  have hhalf : 0 < (1 / 2 : ℂ).re := by norm_num [div_re]
  have hprim (y : ℝ) (hy : 0 < y) :
      fractionalIntegral (1 / 2) (fractionalIntegral (1 / 2) f) y = ∫ t in 0..y, f t := by
    have hi := (hf y hy).mono_set Ioo_subset_Icc_self
    have hw : IntegrableOn (fun u => (y - u) ^ ((1 / 2 : ℂ).re + (1 / 2 : ℂ).re - 1) *
        ‖f u‖) (Ioo 0 y) := by
      change Integrable (fun u => (y - u) ^ ((1 / 2 : ℂ).re + (1 / 2 : ℂ).re - 1) *
        ‖f u‖) _
      norm_num [div_re]
      exact hi.norm
    have hc := riemannLiouvilleIntegralFrom_comp_of_integrable hy.le hhalf hhalf f
      (integrable_fractionalTriangle_of_integrable_weight hhalf hhalf hi.aestronglyMeasurable hw)
    have hadd : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [hadd] at hc
    simpa only [fractionalIntegral, riemannLiouvilleIntegralFrom, Complex.Gamma_one,
      inv_one, sub_self, cpow_zero, one_mul] using hc
  let g := (Ioi (0 : ℝ)).indicator f
  have hloc : LocallyIntegrable g volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.bddAbove
    let b := max R 1
    have hb : 0 < b := zero_lt_one.trans_le (le_max_right R 1)
    have hg₀ : IntegrableOn g (Iic 0) := by
      apply IntegrableOn.congr_fun integrableOn_zero ?_ measurableSet_Iic
      intro x hx
      exact (indicator_of_notMem (not_lt.mpr hx) _).symm
    have hg₁ : IntegrableOn g (Ioc 0 b) := by
      apply IntegrableOn.congr_fun ((hf b hb).mono_set Ioc_subset_Icc_self) ?_ measurableSet_Ioc
      intro x hx
      exact (indicator_of_mem hx.1 _).symm
    apply (hg₀.union hg₁).mono_set
    intro x hx
    by_cases hx₀ : x ≤ 0
    · exact Or.inl hx₀
    · exact Or.inr ⟨lt_of_not_ge hx₀, (hR hx).trans (le_max_left R 1)⟩
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hloc),
    ae_restrict_mem measurableSet_Ioi] with x hder hx
  have hd : HasDerivAt (fun y : ℝ => ∫ t in 0..y, g t) (f x) x := by
    simpa [g, indicator_of_mem hx] using hder 0
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [hprim y hy]
  exact intervalIntegral.integral_congr_Ioo_of_le hy.le fun t ht =>
    (indicator_of_mem ht.1 _).symm

/-- For an integrable function on a finite interval and `c > -1`, the weighted norm
with kernel `(x - u)^c` is integrable in `u < x` for almost every `x` in the interval. -/
private lemma ae_integrable_power_weight {a b c : ℝ} (hc : -1 < c)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun u => (x - u) ^ c * ‖f u‖) (Ioo a x) := by
  let μ := volume.restrict (Ioo a b)
  let K (p : ℝ × ℝ) : ℝ := if p.2 < p.1 then (p.1 - p.2) ^ c else 0
  let H (p : ℝ × ℝ) : ℝ := K p * ‖f p.2‖
  have hK : Measurable K := by
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    fun_prop
  have hK₀ (p : ℝ × ℝ) : 0 ≤ K p := by
    unfold K
    split_ifs with h
    · exact Real.rpow_nonneg (sub_pos.mpr h).le _
    · exact le_rfl
  have hH : AEStronglyMeasurable H (μ.prod μ) :=
    hK.aestronglyMeasurable.mul hf.norm.aestronglyMeasurable.comp_snd
  have hsec (u : ℝ) (hu : u ∈ Ioo a b) :
      ∫ x, H (x, u) ∂μ = (b - u) ^ (c + 1) / (c + 1) * ‖f u‖ := by
    have hC : Ioi u ∩ Ioo a b = Ioo u b := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hu.1.trans h.1, h.2⟩⟩⟩
    have hW : (fun x => H (x, u)) = (Ioi u).indicator (fun x => (x - u) ^ c * ‖f u‖) := by
      funext x
      by_cases hx : u < x <;> simp [H, K, hx]
    rw [hW, integral_indicator measurableSet_Ioi]
    simp only [μ, Measure.restrict_restrict measurableSet_Ioi, hC, integral_mul_const]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x ^ c), sub_self,
      integral_rpow (Or.inl hc),
      Real.zero_rpow (show c + 1 ≠ 0 by linarith), sub_zero]
  have hnorm (x u : ℝ) : ‖H (x, u)‖ = H (x, u) :=
    Real.norm_of_nonneg (mul_nonneg (hK₀ _) (norm_nonneg _))
  have hHi : Integrable H (μ.prod μ) := by
    apply (integrable_prod_iff' hH).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change Integrable (fun x => H (x, u)) μ
      by_cases hfu : f u = 0
      · simp [H, hfu]
      · apply Integrable.of_integral_ne_zero
        rw [hsec u hu]
        exact (mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) (by linarith))
          (norm_pos_iff.mpr hfu)).ne'
    · have hweight : Integrable (fun u =>
          (b - u) ^ (c + 1) / (c + 1) * ‖f u‖) μ := by
        have hbound := hf.norm.const_mul ((b - a) ^ (c + 1) / (c + 1))
        refine hbound.mono' ((by fun_prop : Measurable
          (fun u : ℝ => (b - u) ^ (c + 1) / (c + 1))).aestronglyMeasurable.mul
          hf.norm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hc₁ : 0 < c + 1 := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) hc₁.le) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (sub_le_sub_left hu.1.le _) hc₁.le)
          hc₁.le) (norm_nonneg _)
      refine hweight.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp_rw [hnorm, hsec u hu]
  filter_upwards [hHi.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxab
  have hW : (fun u => H (x, u)) = (Iio x).indicator (fun u => (x - u) ^ c * ‖f u‖) := by
    funext u
    by_cases hu : u < x <;> simp [H, K, hu]
  rw [hW, integrable_indicator_iff measurableSet_Iio] at hx
  have hC : Iio x ∩ Ioo a b = Ioo a x := by
    ext u
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, ⟨h.1, h.2.trans hxab.2⟩⟩⟩
  simpa only [IntegrableOn, μ, Measure.restrict_restrict measurableSet_Iio, hC] using hx

-- The original strict ordering of the endpoints is retained in the public statement.
set_option linter.unusedVariables false in
/-- The fractional semigroup law for arbitrary `L¹` data holds almost everywhere on a
finite interval. Andrews–Askey–Roy, *Special Functions*, §2.9, pp. 111–114
(synopsis AAR-2.9.1). Absolute Fubini integrability at almost every outer point
follows from the positive real parts and is not an extra hypothesis. -/
theorem ae_riemannLiouvilleIntegralFrom_riemannLiouvilleIntegralFrom
    {a b : ℝ} (hab : a < b) {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Icc a b)) :
    (fun x => riemannLiouvilleIntegralFrom a α (riemannLiouvilleIntegralFrom a β f) x)
      =ᵐ[volume.restrict (Set.Icc a b)] riemannLiouvilleIntegralFrom a (α + β) f := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hf' := hf.mono_set Ioo_subset_Icc_self
  have hpow : -1 < α.re + β.re - 1 := by linarith
  filter_upwards [ae_integrable_power_weight hpow hf', ae_restrict_mem measurableSet_Ioo]
    with x hx hxab
  have hfx : IntegrableOn f (Ioo a x) :=
    hf'.mono_set (Ioo_subset_Ioo_right hxab.2.le)
  exact riemannLiouvilleIntegralFrom_comp_of_integrable hxab.1.le hα hβ f
    (integrable_fractionalTriangle_of_integrable_weight hα hβ hfx.aestronglyMeasurable hx)

-- The original data and order hypotheses are retained in the public statement.
set_option linter.unusedVariables false in
/-- Left and right fractional integrals are dual under the actual triangular Fubini
hypothesis. Andrews–Askey–Roy, *Special Functions*, §2.9, pp. 111–114
(synopsis AAR-2.9.1). Both products are integrable; no positivity or conjugation
of the complex data is imposed. -/
theorem integral_riemannLiouvilleIntegralFrom_mul_eq
    {a b : ℝ} (hab : a < b) {α : ℂ} (hα : 0 < α.re) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Icc a b))
    (hFubini : IntegrableOn (fun p : ℝ × ℝ =>
      ((p.2 - p.1 : ℝ) : ℂ) ^ (α - 1) * f p.1 * g p.2)
      {p | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b}) :
    IntegrableOn (fun x => riemannLiouvilleIntegralFrom a α f x * g x) (Set.Icc a b) ∧
      IntegrableOn (fun x => f x * riemannLiouvilleIntegralUpper b α g x) (Set.Icc a b) ∧
      (∫ x : ℝ in a..b, riemannLiouvilleIntegralFrom a α f x * g x) =
        ∫ x : ℝ in a..b, f x * riemannLiouvilleIntegralUpper b α g x := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let G (p : ℝ × ℝ) : ℂ := if p.1 < p.2 then
    ((p.2 - p.1 : ℝ) : ℂ) ^ (α - 1) * f p.1 * g p.2 else 0
  have hm : MeasurableSet {p : ℝ × ℝ | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hi : Integrable G (μ.prod μ) := by
    have h := (integrable_indicator_iff hm).mpr hFubini
    rw [show μ = volume.restrict (Ioo a b) from rfl, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    refine (h.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    obtain ⟨⟨hp₁, _⟩, ⟨_, hp₂⟩⟩ := hp
    simp only [Set.indicator, Set.mem_ofPred_eq, hp₁, hp₂, true_and, and_true, G]
  let L (x : ℝ) := riemannLiouvilleIntegralFrom a α f x * g x
  let R (x : ℝ) := f x * riemannLiouvilleIntegralUpper b α g x
  have hL (x : ℝ) (hx : x ∈ Ioo a b) :
      L x = (Gamma α)⁻¹ * ∫ t : ℝ, G (t, x) ∂μ := by
    have hsec : (fun t : ℝ => G (t, x)) = (Iio x).indicator
        (fun t => ((x - t : ℝ) : ℂ) ^ (α - 1) * f t * g x) := by
      funext t
      simp only [G, Set.indicator, Set.mem_Iio]
    rw [hsec, integral_indicator measurableSet_Iio]
    have hs : Iio x ∩ Ioo a b = Ioo a x := by
      ext t
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, ⟨h.1, h.2.trans hx.2⟩⟩⟩
    simp only [μ, L, riemannLiouvilleIntegralFrom, Measure.restrict_restrict measurableSet_Iio,
      hs, intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    rw [integral_mul_const, mul_assoc]
  have hR (x : ℝ) (hx : x ∈ Ioo a b) :
      R x = (Gamma α)⁻¹ * ∫ t : ℝ, G (x, t) ∂μ := by
    have hsec : (fun t : ℝ => G (x, t)) = (Ioi x).indicator
        (fun t => f x * (((t - x : ℝ) : ℂ) ^ (α - 1) * g t)) := by
      funext t
      simp only [G, Set.indicator, Set.mem_Ioi]
      split_ifs <;> ring
    rw [hsec, integral_indicator measurableSet_Ioi]
    have hs : Ioi x ∩ Ioo a b = Ioo x b := by
      ext t
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hx.1.trans h.1, h.2⟩⟩⟩
    simp only [μ, R, riemannLiouvilleIntegralUpper, Measure.restrict_restrict measurableSet_Ioi,
      hs, intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo,
      integral_const_mul]
    ring
  have hLi : IntegrableOn L (Ioo a b) :=
    IntegrableOn.congr_fun (hi.integral_prod_right.const_mul _) (fun x hx => (hL x hx).symm)
      measurableSet_Ioo
  have hRi : IntegrableOn R (Ioo a b) :=
    IntegrableOn.congr_fun (hi.integral_prod_left.const_mul _) (fun x hx => (hR x hx).symm)
      measurableSet_Ioo
  refine ⟨(integrableOn_Icc_iff_integrableOn_Ioo).mpr hLi,
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hRi, ?_⟩
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  calc
    _ = (Gamma α)⁻¹ * ∫ x, ∫ t, G (t, x) ∂μ ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo hL
    _ = (Gamma α)⁻¹ * ∫ x, ∫ t, G (x, t) ∂μ ∂μ := by
      rw [← integral_integral_swap (f := fun x t => G (x, t)) hi]
    _ = _ := by
      rw [← integral_const_mul]
      exact (setIntegral_congr_fun measurableSet_Ioo hR).symm

end DLMF.AlgebraicAnalytic
