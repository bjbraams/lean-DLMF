/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Bessel.SturmZeros
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Fourier–Bessel convergence

Temme, *Special Functions* (1996), §9.8, (9.64)–(9.67), pp. 246–247. Positive zeros are completely
enumerated, with the first
zero at index zero. Partial sums are ordered; no absolute convergence is asserted.
-/

public noncomputable section
open Complex Filter MeasureTheory Set
open scoped Real Nat Topology
namespace DLMF.Bessel

/-- A complete increasing enumeration of the positive `J_ν` zeros, Temme
Theorem 9.3 and §9.8: `j` is strictly increasing, tends to `∞`, and its values are
exactly the positive zeros of `J_ν`; index `0` is the first positive zero. -/
@[expose]
def IsPositiveBesselZeroSequence (ν : ℝ) (j : ℕ → ℝ) : Prop :=
  StrictMono j ∧ Tendsto j atTop atTop ∧ (∀ n, 0 < j n ∧ besselJ ν (j n) = 0) ∧
    ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n, j n = x

/-- The defining ordering, completeness and positivity conditions of
`IsPositiveBesselZeroSequence`. -/
theorem isPositiveBesselZeroSequence_iff (ν : ℝ) (j : ℕ → ℝ) :
    IsPositiveBesselZeroSequence ν j ↔
      StrictMono j ∧ Tendsto j atTop atTop ∧ (∀ n, 0 < j n ∧ besselJ ν (j n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n, j n = x := Iff.rfl

/-- A sequence entry is positive, Temme Theorem 9.3. -/
theorem IsPositiveBesselZeroSequence.pos {ν : ℝ} {j : ℕ → ℝ}
    (hj : IsPositiveBesselZeroSequence ν j) (n : ℕ) : 0 < j n := hj.2.2.1 n |>.1

/-- A sequence entry is a zero, Temme Theorem 9.3. -/
theorem IsPositiveBesselZeroSequence.eq_zero {ν : ℝ} {j : ℕ → ℝ}
    (hj : IsPositiveBesselZeroSequence ν j) (n : ℕ) : besselJ ν (j n) = 0 := hj.2.2.1 n |>.2

/-- The Fourier–Bessel coefficient in Temme (9.64)–(9.65).
The integral formula is totalized; convergence theorems specify its integrability. -/
@[expose]
def fourierBesselCoefficient (ν : ℝ) (j : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  2 * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * f t * besselJ ν (j n * t)) /
    besselJ (ν + 1) (j n) ^ 2

/-- The coefficient's defining weighted integral, Temme (9.64)–(9.65). -/
theorem fourierBesselCoefficient_def (ν : ℝ) (j : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) :
    fourierBesselCoefficient ν j f n =
      2 * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * f t * besselJ ν (j n * t)) /
        besselJ (ν + 1) (j n) ^ 2 := rfl

/-- Dirichlet–Jordan convergence in the interior, Temme §9.8,
(9.64)–(9.67), pp. 246–247. -/
theorem tendsto_sum_fourierBesselCoefficient {ν : ℝ} (hν : -1 / 2 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    (f : ℝ → ℂ) (hf : IntegrableOn (fun t : ℝ => (Real.sqrt t : ℂ) * f t) (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hBV : ∃ δ : ℝ, 0 < δ ∧ BoundedVariationOn f (Set.Icc (x - δ) (x + δ)))
    (fm fp : ℂ) (hleft : Tendsto f (𝓝[<] x) (𝓝 fm))
    (hright : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      fourierBesselCoefficient ν j f n * besselJ ν (j n * x))
      atTop (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- On `(0, 1]`, `|J_μ(a t)| ≤ C t^μ` for fixed `a > 0`. -/
theorem FourierBesselPower.exists_norm_besselJ_le (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖besselJ (μ : ℂ) (((a * t : ℝ)) : ℂ)‖ ≤ C * t ^ μ := by
  have hG : Continuous fun t : ℝ =>
      regularizedHGFun (∅ : Multiset ℂ) {(μ : ℂ) + 1} (-((((a * t : ℝ)) : ℂ) ^ 2 / 4)) := by
    have hc : Continuous fun t : ℝ => ((μ : ℂ) + 1, -((((a * t : ℝ)) : ℂ) ^ 2 / 4)) := by
      fun_prop
    have h := continuous_regularized0F1.comp hc
    exact h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.continuousOn (s := Icc 0 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨(a / 2) ^ μ * M, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  rw [besselJ_eq_regularized, norm_mul,
    show (((a * t : ℝ)) : ℂ) / 2 = (((a / 2 * t : ℝ)) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) ht0.le]
  have := hM t ⟨ht0.le, ht.2⟩
  calc (a / 2) ^ μ * t ^ μ * _ ≤ (a / 2) ^ μ * t ^ μ * M :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (a / 2) ^ μ * M * t ^ μ := by ring

/-- `J_μ(a t)` is continuous in `t` at every `t > 0`. -/
theorem FourierBesselPower.continuousAt_besselJ (μ : ℂ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => besselJ μ ((a : ℂ) * t)) t := by
  have hs : (a : ℂ) * t ∈ slitPlane := by
    rw [← ofReal_mul]; exact Or.inl (by simpa using mul_pos ha ht)
  exact ContinuousAt.comp (g := besselJ μ) (f := fun t : ℝ => (a : ℂ) * t)
    (analyticAt_besselJ μ hs).continuousAt (by fun_prop)

/-- For `ν > -1/2` and `a > 0`, `∫₀¹ t · t^ν J_ν(a t) dt = J_{ν+1}(a)/a` (from
`(z^{ν+1} J_{ν+1}(z))' = z^{ν+1} J_ν(z)`, DLMF 10.6.6). -/
theorem FourierBesselPower.integral_eq {ν : ℝ} (hν : -1 / 2 < ν) {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * ((t ^ ν : ℝ) : ℂ) * besselJ ν ((a : ℂ) * t) =
      besselJ ((ν : ℂ) + 1) a / a := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hν1 : (ν : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set F : ℝ → ℂ := fun t => (a : ℂ) ^ (-(ν : ℂ) - 2) *
    (((a : ℂ) * t) ^ ((ν : ℂ) + 1) * besselJ ((ν : ℂ) + 1) ((a : ℂ) * t)) with hF
  set f : ℝ → ℂ := fun t => (t : ℂ) * ((t ^ ν : ℝ) : ℂ) * besselJ ν ((a : ℂ) * t) with hf
  have hpow : (a : ℂ) ^ (-(ν : ℂ) - 2) * (a : ℂ) ^ ((ν : ℂ) + 1) * a = 1 := by
    rw [← cpow_add _ _ haC, show -(ν : ℂ) - 2 + (ν + 1) = -1 by ring, cpow_neg_one,
      inv_mul_cancel₀ haC]
  -- derivative
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (f t) t := by
    have hat : 0 < a * t := mul_pos ha ht.1
    have h := (hasDerivAt_cpow_mul_besselJ_succ (ν : ℂ) hat).comp_ofReal
    have hd := (h.scomp t ((hasDerivAt_id' t).const_mul a)).const_mul
      ((a : ℂ) ^ (-(ν : ℂ) - 2))
    simp only [Function.comp_apply, Complex.real_smul, ofReal_mul, mul_one] at hd
    convert hd using 1
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    rw [mul_cpow_ofReal_nonneg ha.le ht.1.le, cpow_add _ _ ht0, cpow_one,
      ← ofReal_cpow ht.1.le]
    simp only [hf]
    linear_combination (-(t : ℂ) * ((t ^ ν : ℝ) : ℂ) * besselJ ν ((a : ℂ) * t)) * hpow
  -- bounds on `(0, 1]`
  obtain ⟨C₀, -, hJ₀⟩ := FourierBesselPower.exists_norm_besselJ_le ν ha
  obtain ⟨C₁, hC₁, hJ₁⟩ := FourierBesselPower.exists_norm_besselJ_le (ν + 1) ha
  have hcast (t : ℝ) : (((a * t : ℝ)) : ℂ) = (a : ℂ) * t := by push_cast; ring
  have hfbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖f t‖ ≤ C₀ * t ^ (2 * ν + 1) := by
    have h := hJ₀ t ht
    rw [hcast] at h
    simp only [hf, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le ν)]
    calc t * t ^ ν * ‖besselJ (ν : ℂ) ((a : ℂ) * t)‖ ≤ t * t ^ ν * (C₀ * t ^ ν) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg ht.1.le (Real.rpow_nonneg ht.1.le ν))
      _ = C₀ * t ^ (2 * ν + 1) := by
          rw [Real.rpow_add ht.1, Real.rpow_one, two_mul, Real.rpow_add ht.1]; ring
  have hFbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖F t‖ ≤ a ^ (-ν - 2) * a ^ (ν + 1) * C₁ * t ^ (2 * ν + 2) := by
    have h := hJ₁ t ht
    rw [hcast, show (((ν + 1 : ℝ)) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] at h
    have hat : 0 < a * t := mul_pos ha ht.1
    simp only [hF, norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos ha, ← hcast, norm_cpow_eq_rpow_re_of_pos hat]
    simp only [sub_re, neg_re, ofReal_re, add_re, one_re, re_ofNat]
    rw [Real.mul_rpow ha.le ht.1.le]
    calc a ^ (-ν - 2) * (a ^ (ν + 1) * t ^ (ν + 1) * ‖besselJ ((ν : ℂ) + 1) (((a * t : ℝ)) : ℂ)‖)
        ≤ a ^ (-ν - 2) * (a ^ (ν + 1) * t ^ (ν + 1) * (C₁ * t ^ (ν + 1))) := by
          rw [hcast]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
            (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg ht.1.le _)))
            (Real.rpow_nonneg ha.le _)
      _ = a ^ (-ν - 2) * a ^ (ν + 1) * C₁ * t ^ (2 * ν + 2) := by
          rw [show 2 * ν + 2 = (ν + 1) + (ν + 1) by ring, Real.rpow_add ht.1 (ν + 1) (ν + 1)]
          ring
  -- continuity
  have hfcont : ContinuousOn f (Ioc 0 1) := fun t ht =>
    ((continuous_ofReal.continuousAt.mul (continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const t ν (Or.inl ht.1.ne')))).mul
      (FourierBesselPower.continuousAt_besselJ (ν : ℂ) ha ht.1)).continuousWithinAt
  have hF0 : F 0 = 0 := by
    simp only [hF, ofReal_zero, mul_zero, zero_cpow hν1, zero_mul]
  have hFcont : ContinuousOn F (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      rw [ContinuousWithinAt, hF0]
      refine squeeze_zero_norm'
        (a := fun t => a ^ (-ν - 2) * a ^ (ν + 1) * C₁ * t ^ (2 * ν + 2)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rcases eq_or_lt_of_le hu.1 with h0 | hpos
        · subst h0; rw [hF0, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
        · exact hFbound u ⟨hpos, hu.2⟩
      · have hc := (Real.continuousAt_rpow_const 0 (2 * ν + 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at hc
        simpa using (hc.const_mul (a ^ (-ν - 2) * a ^ (ν + 1) * C₁)).mono_left
          nhdsWithin_le_nhds
    · have hs : (a : ℂ) * t ∈ slitPlane := by
        rw [← ofReal_mul]; exact Or.inl (by simpa using mul_pos ha hpos)
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.mul (ContinuousAt.mul ?_
        (FourierBesselPower.continuousAt_besselJ _ ha hpos))
      exact ContinuousAt.comp (g := fun z : ℂ => z ^ ((ν : ℂ) + 1))
        (f := fun t : ℝ => (a : ℂ) * t) (continuousAt_cpow_const hs) (by fun_prop)
  -- integrability
  have hfint : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (g := fun t => C₀ * t ^ (2 * ν + 1)) ?_
      (hfcont.aestronglyMeasurable measurableSet_Ioc) ?_
    · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := 2 * ν + 1) (by linarith)).const_mul C₀
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hfbound t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFcont hderiv hfint,
    hF0, sub_zero]
  simp only [hF, ofReal_one, mul_one]
  have hpow' : (a : ℂ) ^ (-(ν : ℂ) - 2) * (a : ℂ) ^ ((ν : ℂ) + 1) = (a : ℂ)⁻¹ := by
    rw [← cpow_add _ _ haC, show -(ν : ℂ) - 2 + (ν + 1) = -1 by ring, cpow_neg_one]
  rw [← mul_assoc, hpow', inv_mul_eq_div]

/-- Bounded variation of `t ↦ t^ν` near a point `x > 0`. -/
theorem FourierBesselPower.boundedVariationOn_rpow (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    BoundedVariationOn (fun t : ℝ => ((t ^ ν : ℝ) : ℂ)) (Icc (x - x / 2) (x + x / 2)) := by
  have hpos (y : ℝ) (hy : y ∈ Icc (x - x / 2) (x + x / 2)) : 0 < y := by linarith [hy.1]
  by_cases hν0 : 0 ≤ ν
  · have hmono : MonotoneOn (fun t : ℝ => t ^ ν) (Icc (x - x / 2) (x + x / 2)) :=
      fun a ha b _ hab => Real.rpow_le_rpow (hpos a ha).le hab hν0
    have hb := hmono.boundedVariationOn (C := (x + x / 2) ^ ν) fun y hy => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hpos y hy).le _)]
      exact Real.rpow_le_rpow (hpos y hy).le hy.2 hν0
    exact Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hb
  · have hmono : MonotoneOn (fun t : ℝ => -t ^ ν) (Icc (x - x / 2) (x + x / 2)) :=
      fun a ha b _ hab => neg_le_neg (Real.rpow_le_rpow_of_nonpos (hpos a ha) hab (by linarith))
    have hb := hmono.boundedVariationOn (C := (x - x / 2) ^ ν) fun y hy => by
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (hpos y hy).le _)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)
    have hL : LipschitzWith 1 (fun u : ℝ => ((-u : ℝ) : ℂ)) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, show -u - -v = v - u by ring, abs_sub_comm]
        simp
    have := hL.comp_boundedVariationOn hb
    simpa [Function.comp_def] using this

/-- The Fourier–Bessel expansion of a power, stronger than Temme (9.67), which assumes `ν > 0`:
for `ν > -1/2`, `x^ν = ∑_{n ≥ 0} 2 J_ν(j_n x) / (j_n J_{ν+1}(j_n))` for `0 < x < 1`. It is the
Fourier–Bessel series of `x^ν` (`tendsto_sum_fourierBesselCoefficient`), whose coefficients are
`2/(j_n J_{ν+1}(j_n))` since `(t^{ν+1} J_{ν+1}(t))' = t^{ν+1} J_ν(t)`; `ν = 0` is the classical
`1 = ∑ 2 J_0(j_n x)/(j_n J_1(j_n))`. -/
theorem tendsto_sum_besselJ_div_zero_mul_succ' {ν : ℝ} (hν : -1 / 2 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      2 * besselJ ν (j n * x) / (j n * besselJ (ν + 1) (j n)))
      atTop (𝓝 ((x ^ ν : ℝ) : ℂ)) := by
  set f : ℝ → ℂ := fun t => ((t ^ ν : ℝ) : ℂ) with hf
  have hxpos := hx.1
  have hfcont (t : ℝ) (ht : 0 < t) : ContinuousAt f t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t ν (Or.inl ht.ne'))
  have hint : IntegrableOn (fun t : ℝ => (Real.sqrt t : ℂ) * f t) (Set.Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine Integrable.mono' (g := fun t => t ^ (ν + 1 / 2)) ?_ ?_ ?_
    · have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := ν + 1 / 2) (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
      exact ((continuous_ofReal.comp Real.continuous_sqrt).continuousAt.mul
        (hfcont t ht.1)).continuousWithinAt
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => le_of_eq ?_
      simp only [hf, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
        abs_of_nonneg (Real.rpow_nonneg ht.1.le ν)]
      rw [Real.sqrt_eq_rpow, Real.rpow_add ht.1, mul_comm]
  have h := tendsto_sum_fourierBesselCoefficient hν j hj f hint hx
    ⟨x / 2, half_pos hxpos, FourierBesselPower.boundedVariationOn_rpow ν hxpos⟩ (f x) (f x)
    ((hfcont x hxpos).tendsto.mono_left nhdsWithin_le_nhds)
    ((hfcont x hxpos).tendsto.mono_left nhdsWithin_le_nhds)
  rw [add_self_div_two] at h
  refine h.congr fun N => Finset.sum_congr rfl fun n _ => ?_
  have hn := besselJ_succ_ne_zero_of_eq_zero (by linarith) (hj.pos n) (hj.eq_zero n)
  have ha : (j n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hj.pos n).ne'
  rw [fourierBesselCoefficient_def, FourierBesselPower.integral_eq hν (hj.pos n)]
  field_simp


/-- The Fourier–Bessel expansion of a power (Temme (9.67), p. 247): for `ν > 0`, the complete
increasing enumeration `j` of the positive zeros of `J_ν` and `0 < x < 1`,
`x^ν = ∑_{n ≥ 0} 2 J_ν(j_n x) / (j_n J_{ν+1}(j_n))`, the partial sums taken in order. The endpoint
`x = 1` is excluded, since every term vanishes there. -/
theorem tendsto_sum_besselJ_div_zero_mul_succ {ν : ℝ} (hν : 0 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      2 * besselJ ν (j n * x) / (j n * besselJ (ν + 1) (j n)))
      atTop (𝓝 ((x ^ ν : ℝ) : ℂ)) :=
  tendsto_sum_besselJ_div_zero_mul_succ' (by linarith) j hj hx

end DLMF.Bessel
