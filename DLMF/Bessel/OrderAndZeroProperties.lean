/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Bessel.RealPhase
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.DiniZeros
import DLMF.Bessel.PositiveZeroSequence
import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration
import DLMF.Bessel.LargeOrder
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.WronskianZeros
import DLMF.Bessel.OriginAsymptotics
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Bessel.PhaseOrder
import DLMFMathlib.Analysis.Complex.RealDeriv
import DLMF.Bessel.Zeros
import DLMF.Bessel.Basic.Equation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Order dependence and interlacing of cylinder zeros

Olver, *Asymptotics and Special Functions*, Chapter 7, Theorems 6.2–6.4,
7.1–7.2, pp. 245–249. Every zero enumeration here is complete and strictly
increasing, so the index starts at the first positive zero. The derivative is
complex differentiation of a fixed analytic branch; points on its cut are not
silently included as analytic points. Compactness in bounded orders and monotonicity
of the first zero give a zero-free interval uniform over orders bounded away from `-1`.
The complete ordered family of positive `J` zeros, monotone in the order on `(-1, ∞)`
(Theorems 6.3–6.4), is `DLMF.OrthogonalPolynomials.exists_positive_besselJ_zero_family`, proved
from the Jacobi zero angles.
The normalized power-series tail estimate also gives a uniform zero-free interval for
derivatives of positive orders bounded away from zero.
-/

public noncomputable section

open Complex Set Filter Metric
open scoped Topology ContDiff

namespace DLMF.Bessel

/-- A neighborhood of the positive origin is zero-free uniformly for orders bounded
away from `-1`. Olver, Chapter 7, Lemma 6.1, p. 246. -/
theorem exists_uniform_besselJ_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν x : ℝ, -1 + ε ≤ ν → 0 < x → x ≤ δ →
      besselJ ν x ≠ 0 := by
  let a : ℝ := min (-1 + ε) 0
  have ha : -1 < a := lt_min (by linarith) (by norm_num)
  let F : ℝ × ℝ → ℂ := fun p => regularizedHGFun (∅ : Multiset ℂ)
    {(p.2 : ℂ) + 1} (-((p.1 : ℂ) ^ 2 / 4))
  have hmap : Continuous (fun p : ℝ × ℝ =>
      ((p.2 : ℂ) + 1, -((p.1 : ℂ) ^ 2 / 4))) := by fun_prop
  have hc : Continuous F := by
    simpa only [F, Function.comp_def] using continuous_regularized0F1.comp hmap
  have hzero (ν : ℝ) (hν : ν ∈ Icc a 0) : F (0, ν) ≠ 0 := by
    have hG : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
      rw [← Gamma_ofReal]
      push_cast
      rfl
    have hG0 : Gamma ((ν : ℂ) + 1) ≠ 0 := by
      rw [hG]
      exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [hν.1])).ne'
    simpa [F, regularizedHGFun_zero, ← Multiset.empty_eq_zero,
      regularizedHGFunCoeff_empty] using inv_ne_zero hG0
  have he : ∀ᶠ x : ℝ in 𝓝 0, ∀ ν ∈ Icc a 0, F (x, ν) ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun ν hν => hc.continuousAt.eventually_ne (hzero ν hν))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp he
  let j : ℝ := sInf {x : ℝ | 0 < x ∧ besselJ 0 x = 0}
  have hj : 0 < j := (sInf_besselJ_zeros_spec (ν := 0) (by norm_num)).1.1
  refine ⟨min (d / 2) (j / 2), by positivity, ?_⟩
  intro ν x hν hx hxδ
  by_cases hν0 : ν ≤ 0
  · have hxball : x ∈ ball (0 : ℝ) d := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
      have hd' := (le_min_iff.mp hxδ).1
      linarith
    have hF := hball hxball ν ⟨(min_le_left _ _).trans hν, hν0⟩
    rw [besselJ_eq_regularized]
    apply mul_ne_zero _ hF
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => (by exact_mod_cast
      (div_pos hx (by norm_num : (0 : ℝ) < 2)).ne' : (x : ℂ) / 2 ≠ 0) h.1
  · have hnupos : 0 < ν := lt_of_not_ge hν0
    have hmon := besselJ_first_zero_lt (ν := 0) (μ := ν) (by norm_num) hnupos
    have hsmall : x < j := by
      have hxj := (le_min_iff.mp hxδ).2
      linarith
    have hpos := (sInf_besselJ_zeros_spec (ν := ν) (by linarith)).2 x
      ⟨hx, hsmall.trans hmon⟩
    intro hJ
    rw [hJ, zero_re] at hpos
    exact (lt_irrefl 0) hpos

/-- The infinity-normalized phase lies in its principal right-half-plane
interval near the origin, uniformly for orders bounded away from `-1`. -/
theorem exists_uniform_realHankelPhase_mem_Ioo {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : ℝ, -1 + ε ≤ ν → ∀ x ∈ Ioc (0 : ℝ) r,
      realHankelPhase ν x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨r, hr, hR⟩ := exists_uniform_besselJ_ne_zero hε
  let d := min r (Real.pi / 2)
  have hd : 0 < d := lt_min hr (by positivity)
  have hpos (ν x : ℝ) (hν : -1 + ε ≤ ν) (hx : x ∈ Ioc (0 : ℝ) d) :
      0 < Real.cos (realHankelPhase ν x) := by
    have hs := sInf_besselJ_zeros_spec (ν := ν) (by linarith : -1 < ν)
    have hlt : x < sInf {t : ℝ | 0 < t ∧ besselJ ν t = 0} := by
      by_contra hn
      have hB := ((not_lt.mp hn).trans hx.2).trans (min_le_left _ _)
      exact hR _ _ hν hs.1.1 hB hs.1.2
    rw [cos_realHankelPhase ν hx.1]
    exact div_pos (hs.2 x ⟨hx.1, hlt⟩) (norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx.1))
  refine ⟨d, hd, fun ν hν x hx => ?_⟩
  let f (ρ : ℝ) := realHankelPhase ρ x
  have href : f (1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    change realHankelPhase (1 / 2) x ∈ _
    rw [realHankelPhase_half hx.1]
    exact ⟨by linarith [hx.1], by linarith [hx.2.trans (min_le_right r (Real.pi / 2)),
      Real.pi_pos]⟩
  have hpos' (ρ : ℝ) (hρ : ρ ∈ uIcc ν (1 / 2)) : 0 < Real.cos (f ρ) :=
    hpos ρ x ((le_min hν (by linarith)).trans hρ.1) hx
  have hc : ContinuousOn f (uIcc ν (1 / 2)) :=
    (continuous_realHankelPhase_in_order hx.1).continuousOn
  have hI := intermediate_value_uIcc hc
  change f ν ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  constructor
  · by_contra hn
    have ht : -(Real.pi / 2) ∈ uIcc (f ν) (f (1 / 2)) :=
      ⟨(min_le_left _ _).trans (not_lt.mp hn), href.1.le.trans (le_max_right _ _)⟩
    obtain ⟨ρ, hρ, he⟩ := hI ht
    have h := hpos' ρ hρ
    rw [he, Real.cos_neg, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)
  · by_contra hn
    have ht : Real.pi / 2 ∈ uIcc (f ν) (f (1 / 2)) :=
      ⟨(min_le_right _ _).trans href.2.le, (not_lt.mp hn).trans (le_max_left _ _)⟩
    obtain ⟨ρ, hρ, he⟩ := hI ht
    have h := hpos' ρ hρ
    rw [he, Real.cos_pi_div_two] at h
    exact (lt_irrefl _ h)

/-- The normalized phase is on its principal right branch at sufficiently small
positive arguments of each order greater than `-1`. -/
theorem eventually_realHankelPhase_mem_Ioo {ν : ℝ} (hν : -1 < ν) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), realHankelPhase ν x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let ε := min (ν + 1) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  obtain ⟨r, hr, hR⟩ := exists_uniform_realHankelPhase_mem_Ioo hε (min_le_right _ _)
  have hν' : -1 + ε ≤ ν := by linarith [min_le_left (ν + 1) 1]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with x hx hxr
  exact hR ν hν' x ⟨hx, hxr.le⟩

/-- A branch interval for the negative Hankel phase near zero. -/
private theorem eventually_realHankelPhase_mem_Ioo_neg {ν : ℝ} (hν : -(1 / 2) < ν) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), realHankelPhase ν x ∈ Ioo (-(Real.pi / 2)) 0 := by
  filter_upwards [eventually_realHankelPhase_mem_Ioo (by linarith : -1 < ν),
    eventually_re_besselY_neg hν, self_mem_nhdsWithin] with x hx hY hx0
  have hx' : 0 < x := hx0
  have hs : Real.sin (realHankelPhase ν x) < 0 := by
    rw [sin_realHankelPhase ν hx']
    exact div_neg_of_neg_of_pos hY (norm_pos_iff.mpr (hankelH1_ne_zero_ofReal ν hx'))
  refine ⟨hx.1, ?_⟩
  by_contra h
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp h)
    (hx.2.le.trans (by linarith [Real.pi_pos]))
  exact hs.not_ge hn

/-- The complete positive `J` zeros occur at successive half-integer phase levels. -/
theorem realHankelPhase_eq_of_besselJ_positive_zeros {ν : ℝ} (hν : -1 < ν)
    (j : ℕ → ℝ) (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x)) :
    ∀ n, realHankelPhase ν (j n) = Real.pi / 2 + (n : ℝ) * Real.pi := by
  refine realHankelPhase_eq_of_ordered_zeros ν (Real.pi / 2) j hjpos hjmono hjrange ?_ ?_
  · intro x hx
    have h : (besselJ ν x = 0) ↔ Real.cos (realHankelPhase ν x) = 0 := by
      rw [cos_realHankelPhase ν hx, div_eq_zero_iff, or_iff_left
        (norm_ne_zero_iff.mpr (hankelH1_ne_zero_ofReal ν hx)), besselJ_ofReal_eq_re ν x hx]
      exact ofReal_eq_zero
    rw [h, ← neg_eq_zero, ← Real.sin_sub_pi_div_two, Real.sin_eq_zero_iff]
    exact exists_congr fun _ => ⟨by intro h; linarith, by intro h; linarith⟩
  · simpa only [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring] using
      eventually_realHankelPhase_mem_Ioo hν

/-- The complete positive `Y` zeros occur at successive integer phase levels. -/
theorem realHankelPhase_eq_of_besselY_positive_zeros {ν : ℝ} (hν : -(1 / 2) < ν)
    (y : ℕ → ℝ) (hypos : ∀ n, 0 < y n) (hymono : StrictMono y)
    (hyrange : ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x)) :
    ∀ n, realHankelPhase ν (y n) = (n : ℝ) * Real.pi := by
  intro n
  refine (realHankelPhase_eq_of_ordered_zeros ν 0 y hypos hymono hyrange ?_ ?_ n).trans ?_
  · intro x hx
    have h : (besselY ν x = 0) ↔ Real.sin (realHankelPhase ν x) = 0 := by
      rw [sin_realHankelPhase ν hx, div_eq_zero_iff, or_iff_left
        (norm_ne_zero_iff.mpr (hankelH1_ne_zero_ofReal ν hx)), besselY_ofReal_eq_re ν x hx]
      exact ofReal_eq_zero
    rw [h, Real.sin_eq_zero_iff]
    simp only [zero_add, eq_comm]
  · filter_upwards [eventually_realHankelPhase_mem_Ioo_neg hν] with x hx
    exact ⟨(by linarith [Real.pi_pos] : (0 : ℝ) - Real.pi ≤ -(Real.pi / 2)).trans_lt hx.1, hx.2⟩
  · exact zero_add _

/-- Derivatives are zero-free near the positive origin uniformly for orders bounded
away from zero. Olver, Chapter 7, Lemma 6.1, p. 246. -/
theorem exists_uniform_deriv_besselJ_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν x : ℝ, ε ≤ ν → 0 < x → x ≤ δ →
      deriv (besselJ ν) x ≠ 0 := by
  let F : ℝ → ℝ := fun x => (1 + x ^ 2 / (2 * ε)) * Real.exp (x ^ 2 / 4) - 1
  have hcF : Continuous F := by fun_prop
  have heF : ∀ᶠ x : ℝ in 𝓝 0, F x < 1 :=
    hcF.continuousAt.eventually_lt continuousAt_const (by norm_num [F])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp heF
  refine ⟨r / 2, by positivity, ?_⟩
  intro ν x hν hx hxδ hzero
  have hνpos : 0 < ν := hε.trans_le hν
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hν1 : (ν : ℂ) + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < ν + 1 := by linarith
    exact_mod_cast hpos.ne'
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl hx
  let v : ℂ := -((x : ℂ) ^ 2 / 4)
  let A : ℂ := Gamma ((ν : ℂ) + 1) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} v
  let B : ℂ := Gamma ((ν : ℂ) + 1 + 1) *
    regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + 1} v
  let c : ℝ := x ^ 2 / (2 * (ν + 1))
  have hcnonneg : 0 ≤ c := by dsimp [c]; positivity
  have hvnorm : ‖v‖ = x ^ 2 / 4 := by simp [v, norm_pow, Real.norm_of_nonneg hx.le]
  have hA : ‖1 - A‖ ≤ Real.exp (x ^ 2 / 4) - 1 := by
    simpa only [A, hvnorm, norm_sub_rev] using norm_Gamma_mul_regularized0F1_sub_one_le hνpos.le v
  have hB : ‖B‖ ≤ Real.exp (x ^ 2 / 4) := by
    simpa only [B, ofReal_add, ofReal_one, hvnorm] using
      norm_Gamma_mul_regularized0F1_le (ν := ν + 1) (by linarith) v
  have hd := (hasDerivAt_besselJ (ν := (ν : ℂ)) hslit).deriv
  rw [hzero, besselJ_eq_regularized, besselJ_eq_regularized,
    cpow_add _ _ (div_ne_zero hx0 two_ne_zero), cpow_one] at hd
  have hpref : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => div_ne_zero hx0 two_ne_zero h.1
  have hk : (ν : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} v =
      (x : ℂ) ^ 2 / 2 * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + 1} v := by
    dsimp only [v]
    linear_combination (norm := (field_simp [hx0, hpref]; ring))
      (-(x : ℂ) / (((x : ℂ) / 2) ^ (ν : ℂ))) * hd
  have hAB : (ν : ℂ) * A = (c : ℂ) * B := by
    dsimp only [A, B, c]
    rw [Gamma_add_one ((ν : ℂ) + 1) hν1]
    push_cast
    field_simp [hν1]
    linear_combination (2 : ℂ) * Gamma ((ν : ℂ) + 1) * hk
  have heq : (ν : ℂ) = (ν : ℂ) * (1 - A) + (c : ℂ) * B := by
    linear_combination hAB
  have hineq : ν ≤ ν * ‖1 - A‖ + c * ‖B‖ := by
    have hn := norm_add_le ((ν : ℂ) * (1 - A)) ((c : ℂ) * B)
    rw [← heq] at hn
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hνpos.le,
      Real.norm_of_nonneg hcnonneg] using hn
  have hc1 : c ≤ x ^ 2 / 2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc2 : x ^ 2 / 2 ≤ ν * (x ^ 2 / (2 * ε)) := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hν)]
  have hfinal : ν ≤ ν * F x := by
    calc
      ν ≤ ν * (Real.exp (x ^ 2 / 4) - 1) + c * Real.exp (x ^ 2 / 4) :=
        hineq.trans (add_le_add (mul_le_mul_of_nonneg_left hA hνpos.le)
          (mul_le_mul_of_nonneg_left hB hcnonneg))
      _ ≤ ν * (Real.exp (x ^ 2 / 4) - 1) +
          (ν * (x ^ 2 / (2 * ε))) * Real.exp (x ^ 2 / 4) := by
        gcongr
        exact hc1.trans hc2
      _ = ν * F x := by dsimp only [F]; ring
  have hxball : x ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  exact (lt_irrefl ν) (hfinal.trans_lt (mul_lt_of_lt_one_right hνpos (hball hxball)))

/-- For an order between `-1` and zero, exactly one pair of nonreal derivative zeros
lies on the imaginary axis; all other zeros of the derivative on the principal
analytic branch are real. Olver, Chapter 7, Theorem 6.2, p. 245. -/
theorem existsUnique_imaginary_deriv_besselJ_zero {ν : ℝ} (hν : -1 < ν) (hν' : ν < 0) :
    ∃ r : ℝ, 0 < r ∧ deriv (besselJ ν) (r * I) = 0 ∧
      deriv (besselJ ν) (-(r * I)) = 0 ∧
      (∀ s : ℝ, 0 < s → deriv (besselJ ν) (s * I) = 0 → s = r) ∧
      ∀ z ∈ slitPlane, deriv (besselJ ν) z = 0 →
        z.im = 0 ∨ z = r * I ∨ z = -(r * I) := by
  obtain ⟨s, ⟨hs, hroot⟩, huniq⟩ :=
    ImaginaryDerivativeZeros.existsUnique_positive_boundary_root hν hν'
  have hbridge : ∀ {z : ℂ}, z ∈ slitPlane →
      (diniNormalized ν 0 z = 0 ↔ deriv (besselJ ν) z = 0) :=
    diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero_of_mem_slitPlane ν
  let r : ℝ := 2 * Real.sqrt s
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrsq : r ^ 2 / 4 = s := by
    dsimp only [r]
    nlinarith [Real.sq_sqrt hs.le]
  have hslit (y : ℝ) (hy : y ≠ 0) : (y : ℂ) * I ∈ slitPlane := by
    right
    simpa using hy
  have hzero : deriv (besselJ ν) ((r : ℂ) * I) = 0 := by
    apply (hbridge (hslit r hr.ne')).mp
    rw [diniNormalized_mul_I, hrsq]
    exact hroot
  have hzeroneg : deriv (besselJ ν) (-((r : ℂ) * I)) = 0 := by
    have heq : -((r : ℂ) * I) = ((-r : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]
    apply (hbridge (hslit (-r) (neg_ne_zero.mpr hr.ne'))).mp
    rw [diniNormalized_mul_I, neg_sq, hrsq]
    exact hroot
  refine ⟨r, hr, hzero, hzeroneg, ?_, ?_⟩
  · intro y hy hyroot
    have hD := (hbridge (hslit y hy.ne')).mpr hyroot
    rw [diniNormalized_mul_I] at hD
    have heq := huniq (y ^ 2 / 4) ⟨by positivity, hD⟩
    nlinarith [sq_nonneg (y - r)]
  · intro z hz hzroot
    have hD := (hbridge hz).mpr hzroot
    rcases re_eq_zero_or_im_eq_zero_of_diniNormalized_eq_zero hν hD with hre | him
    · have him : z.im ≠ 0 := by
        intro h
        apply slitPlane_ne_zero hz
        exact Complex.ext (by simpa using hre) (by simpa using h)
      have hzI : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
      rw [hzI, diniNormalized_mul_I] at hD
      have heq := huniq (z.im ^ 2 / 4) ⟨by positivity, hD⟩
      have hsq : z.im ^ 2 = r ^ 2 := by linarith
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hp | hn
      · exact Or.inr (Or.inl (by rw [hzI, hp]))
      · exact Or.inr (Or.inr (by rw [hzI, hn]; push_cast; ring))
    · exact Or.inl him

/-- The positive derivative zeros form a complete ordered `C1` family for positive
order, and the first derivative zero exceeds the order. Olver, Chapter 7,
Theorems 6.3–6.4, p. 246. -/
theorem exists_positive_deriv_besselJ_zero_family :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, 0 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ deriv (besselJ ν) (j ν n) = 0) ∧
        ν < j ν 0 ∧
        ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi 0) := by
  let Y : ℝ → ℝ → ℝ := fun ν x => (diniNormalized ν 0 x).re
  let S : ℝ → Set ℝ := fun ν => {x | 0 < x ∧ Y ν x = 0}
  let j : ℝ → ℕ → ℝ := fun ν n => Set.nthLeast (S ν) n
  have hiff (ν : ℝ) (x : ℝ) (hx : 0 < x) : Y ν x = 0 ↔ deriv (besselJ ν) x = 0 := by
    constructor
    · intro hzero
      dsimp only [Y] at hzero
      apply (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν hx).mp
      rw [diniNormalized_ofReal_eq_re ν 0 x, hzero, ofReal_zero]
    · intro hzero
      have hz := (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν hx).mpr hzero
      exact congrArg Complex.re hz
  have hpoint (ν : ℝ) (hν : 0 < ν) : StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
      (∀ n : ℕ, 0 < j ν n ∧ deriv (besselJ ν) (j ν n) = 0) ∧ ν < j ν 0 ∧
      ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, j ν n = x := by
    obtain ⟨z, hz, hzlim, hzroot, hzbound, hzrange⟩ :=
      exists_strictMono_deriv_besselJ_positive_zeros hν
    have hset : S ν = range z := by
      ext x
      constructor
      · rintro ⟨hx, hzero⟩
        exact (hzrange x).mp ⟨hx, (hiff ν x hx).mp hzero⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(hzroot n).1, (hiff ν (z n) (hzroot n).1).mpr (hzroot n).2⟩
    have heq : j ν = z := by
      funext n
      dsimp only [j]
      rw [hset]
      exact hz.nthLeast_range n
    rw [heq]
    exact ⟨hz, hzlim, hzroot, hzbound, hzrange⟩
  have hc : ContDiff ℝ 1 (Function.uncurry Y) := Real.contDiff_diniNormalized 0 1
  have hs (ν : ℝ) (hν : ν ∈ Ioi (0 : ℝ)) (x : ℝ) (hzero : Y ν x = 0) :
      deriv (Y ν) x ≠ 0 := by
    have hνp : 0 < ν := hν
    dsimp only [Y] at hzero
    have hz : diniNormalized ν 0 x = 0 := by
      rw [diniNormalized_ofReal_eq_re ν 0 x, hzero, ofReal_zero]
    have hx : x ≠ 0 := by
      intro hxzero
      apply diniNormalized_zero_ne_zero_of_pos hν
      simpa only [hxzero, ofReal_zero] using hz
    exact Real.deriv_re_diniNormalized_ne_zero (by linarith : -1 < ν) (by simpa using hν.le) hx hz
  have hA (ν : ℝ) (hν : ν ∈ Ioi (0 : ℝ)) :
      ∃ η > 0, ∀ᶠ t in 𝓝 ν, ∀ x ∈ Ioc 0 η, Y t x ≠ 0 := by
    apply _root_.Real.exists_Ioc_eventually_ne_zero_of_ne hc.continuous
    intro hzero
    dsimp only [Y] at hzero
    apply diniNormalized_zero_ne_zero_of_pos hν
    rw [← ofReal_zero, diniNormalized_ofReal_eq_re ν 0 0, hzero, ofReal_zero]
  have hrank (n : ℕ) (ν : ℝ) (hν : ν ∈ Ioi (0 : ℝ)) :
      ∃ x ∈ S ν, (S ν ∩ Iio x).encard = n := by
    have hdata := hpoint ν hν
    have hset : S ν = range (j ν) := by
      ext x
      constructor
      · rintro ⟨hx, hzero⟩
        exact (hdata.2.2.2.2 x).mp ⟨hx, (hiff ν x hx).mp hzero⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(hdata.2.2.1 k).1,
          (hiff ν (j ν k) (hdata.2.2.1 k).1).mpr (hdata.2.2.1 k).2⟩
    rw [hset]
    exact ⟨j ν n, ⟨n, rfl⟩, hdata.1.encard_range_inter_Iio n⟩
  refine ⟨j, hpoint, fun n => ?_⟩
  exact _root_.Real.contDiffOn_nthLeast_zero (A := 0) isOpen_Ioi le_rfl hc.contDiffOn hs
    (by simpa only [zero_add] using hA) (hrank n)

/-- Every positive zero of `J_ν`, for real `ν > 0`, has a positive
derivative zero before it, by Rolle's theorem and continuity at the origin. -/
theorem exists_deriv_besselJ_zero_Ioo_of_eq_zero {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hJa : besselJ ν a = 0) :
    ∃ x : ℝ, x ∈ Ioo (0 : ℝ) a ∧ deriv (besselJ ν) x = 0 := by
  have hcont : ContinuousOn (fun t : ℝ => (besselJ ν t).re) (Icc 0 a) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact (continuous_re.continuousAt.comp
        ((continuousAt_besselJ_zero (ν := (ν : ℂ)) (by simpa using hν)).comp_of_eq
          (continuous_ofReal.continuousAt : ContinuousAt ofReal (0 : ℝ)) rfl)).continuousWithinAt
    · exact ((isRealBesselSolution_besselJ ν t hpos).1).continuousAt.continuousWithinAt
  have hJ0 : besselJ ν 0 = 0 := by
    rw [besselJ_apply_zero (by exact_mod_cast hν.ne')]
  obtain ⟨x, hx, hzero⟩ := exists_hasDerivAt_eq_zero ha hcont
    (by rw [ofReal_zero, hJ0, hJa])
    (fun t ht => (isRealBesselSolution_besselJ ν t ht.1).1)
  refine ⟨x, hx, ?_⟩
  rw [deriv_besselJ_ofReal_eq_re ν x hx.1, hzero, ofReal_zero]

/-- Ordered function and derivative zeros strictly interlace, including their first
members. Olver, Chapter 7, §6, p. 246. -/
theorem besselJ_deriv_positive_zeros_interlace {ν : ℝ} (hν : 0 < ν)
    (j d : ℕ → ℝ) (hj : StrictMono j) (hd : StrictMono d)
    (hJ : ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j n = x)
    (hD : ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, d n = x) :
    ∀ n : ℕ, d n < j n ∧ j n < d (n + 1) := by
  have hνm : -1 < ν := by linarith
  have hjpos (n : ℕ) := ((hJ (j n)).mpr ⟨n, rfl⟩).1
  have hjzero (n : ℕ) := ((hJ (j n)).mpr ⟨n, rfl⟩).2
  have hdpos (n : ℕ) := ((hD (d n)).mpr ⟨n, rfl⟩).1
  have hdzero (n : ℕ) := ((hD (d n)).mpr ⟨n, rfl⟩).2
  have hdini (n : ℕ) : diniNormalized ν 0 (d n) = 0 :=
    (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν (hdpos n)).mpr (hdzero n)
  have hjgap (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (j n) (j (n + 1))) :
      besselJ ν x ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := (hJ x).mp ⟨(hjpos n).trans hx.1, hzero⟩
    have hnm : n < m := hj.lt_iff_lt.mp (by rw [hm]; exact hx.1)
    have hmn : m < n + 1 := hj.lt_iff_lt.mp (by rw [hm]; exact hx.2)
    omega
  have hdgap (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (d n) (d (n + 1))) :
      diniNormalized ν 0 x ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := (hD x).mp ⟨(hdpos n).trans hx.1,
      (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν ((hdpos n).trans hx.1)).mp hzero⟩
    have hnm : n < m := hd.lt_iff_lt.mp (by rw [hm]; exact hx.1)
    have hmn : m < n + 1 := hd.lt_iff_lt.mp (by rw [hm]; exact hx.2)
    omega
  obtain ⟨x, hx, hzero⟩ := exists_deriv_besselJ_zero_Ioo_of_eq_zero hν (hjpos 0) (hjzero 0)
  obtain ⟨m, hm⟩ := (hD x).mp ⟨hx.1, hzero⟩
  have hfirst : d 0 < j 0 := by
    have hle := hd.monotone (Nat.zero_le m)
    rw [hm] at hle
    exact hle.trans_lt hx.2
  intro n
  induction n with
  | zero =>
    refine ⟨hfirst, ?_⟩
    by_contra hnot
    have hle : d (0 + 1) ≤ j 0 := le_of_not_gt hnot
    obtain ⟨y, hy, hzero⟩ := (existsUnique_besselJ_zero_between_diniZeros hνm (hdpos 0)
      (hd (Nat.lt_succ_self 0)) (hdini 0) (hdini (0 + 1)) (hdgap 0)).exists
    obtain ⟨k, hk⟩ := (hJ y).mp ⟨(hdpos 0).trans hy.1, hzero⟩
    have hmin := hj.monotone (Nat.zero_le k)
    rw [hk] at hmin
    exact (not_lt_of_ge hmin) (hy.2.trans_le hle)
  | succ n ih =>
    have hleft : d (n + 1) < j (n + 1) := by
      obtain ⟨y, hy, hzero⟩ := (existsUnique_diniZero_between_besselJ_zeros hνm (hjpos n)
        (hj (Nat.lt_succ_self n)) (hjzero n) (hjzero (n + 1)) (hjgap n)).exists
      obtain ⟨k, hk⟩ := (hD y).mp ⟨(hjpos n).trans hy.1,
        (diniNormalized_zero_eq_zero_iff_deriv_besselJ_eq_zero ν ((hjpos n).trans hy.1)).mp hzero⟩
      have hnk : n < k := hd.lt_iff_lt.mp (by rw [hk]; exact ih.1.trans hy.1)
      have hle := hd.monotone (Nat.succ_le_iff.mpr hnk)
      rw [hk] at hle
      exact hle.trans_lt hy.2
    refine ⟨hleft, ?_⟩
    by_contra hnot
    have hle : d (n + 1 + 1) ≤ j (n + 1) := le_of_not_gt hnot
    obtain ⟨y, hy, hzero⟩ := (existsUnique_besselJ_zero_between_diniZeros hνm (hdpos (n + 1))
      (hd (Nat.lt_succ_self (n + 1))) (hdini (n + 1)) (hdini (n + 1 + 1))
      (hdgap (n + 1))).exists
    exact hjgap n y ⟨ih.2.trans hy.1, hy.2.trans_le hle⟩ hzero

/-- Between consecutive positive zeros of one real cylinder function lies exactly
one zero of an independent real cylinder function. Olver, Chapter 7, Theorem 7.1,
p. 248. The coefficient determinant expresses their linear independence. -/
theorem existsUnique_cylinder_zero_between {ν A B C D a b : ℝ}
    (hindependent : A * D - B * C ≠ 0) (ha : 0 < a) (hab : a < b)
    (hleft : A * (besselJ ν a).re + B * (besselY ν a).re = 0)
    (hright : A * (besselJ ν b).re + B * (besselY ν b).re = 0)
    (hnext : ∀ x ∈ Ioo a b, A * (besselJ ν x).re + B * (besselY ν x).re ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ C * (besselJ ν x).re + D * (besselY ν x).re = 0 := by
  have hdiff (E F : ℝ) (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℝ (fun t : ℝ => E * (besselJ ν t).re + F * (besselY ν t).re) x := by
    have hs : (x : ℂ) ∈ slitPlane := Or.inl hx
    exact (((hasDerivAt_besselJ (ν := (ν : ℂ)) hs).real_of_complex.const_mul E).add
      ((hasDerivAt_besselY (ν : ℂ) hs).real_of_complex.const_mul F)).differentiableAt
  apply ODE.existsUnique_zero_Ioo_of_wronskian_ne_zero hab
    (fun x hx => hdiff A B x (ha.trans_le hx.1))
    (fun x hx => hdiff C D x (ha.trans_le hx.1)) _ hleft hright hnext
  intro x hx
  rw [Real.wronskian_cylinder_combination ν A B C D (ha.trans_le hx.1)]
  exact div_ne_zero (mul_ne_zero hindependent two_ne_zero)
    (mul_ne_zero Real.pi_ne_zero (ha.trans_le hx.1).ne')

/-- Local eventual nonvanishing of the second-kind Bessel function. -/
private theorem exists_eventually_besselY_ne_zero {ν : ℝ} (hν : -(1 / 2) < ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ ρ : ℝ in 𝓝 ν, ∀ x ∈ Ioc (0 : ℝ) d, besselY ρ x ≠ 0 := by
  let ε := min ((ν + 1) / 2) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  obtain ⟨r, hr, hR⟩ := exists_uniform_realHankelPhase_mem_Ioo hε (min_le_right _ _)
  have hνε : -1 + ε < ν := by linarith [min_le_left ((ν + 1) / 2) 1]
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 r ∧ realHankelPhase ν d < 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr),
      eventually_realHankelPhase_mem_Ioo_neg hν] with d hd hdr hθ
    exact ⟨⟨hd, hdr.le⟩, hθ.2⟩
  obtain ⟨d, hd, hθ⟩ := hev.exists
  refine ⟨d, hd.1, ?_⟩
  have hθev := ((continuous_realHankelPhase_in_order hd.1).tendsto ν).eventually
    (Iio_mem_nhds hθ)
  filter_upwards [Ioi_mem_nhds hνε, hθev] with ρ hρ hθρ
  intro x hx hzero
  have hρ' : -1 + ε < ρ := hρ
  have hxθ := hR ρ hρ'.le x ⟨hx.1, hx.2.trans hd.2⟩
  have hθx := ((strictMonoOn_realHankelPhase ρ).monotoneOn hx.1 hd.1 hx.2).trans_lt hθρ
  have hs := Real.sin_neg_of_neg_of_neg_pi_lt hθx (by linarith [hxθ.1, Real.pi_pos])
  rw [sin_realHankelPhase ρ hx.1, hzero, zero_re, zero_div] at hs
  exact (lt_irrefl _ hs)

/-- Real logarithmic-plane specialization of Bessel Y. -/
private theorem re_besselYOnLog_ofReal (ρ t : ℝ) :
    (besselYOnLog ρ t).re = (besselY ρ (Real.exp t)).re := by
  have ht := besselYOnLog_log (ρ : ℂ)
    (show (↑(Real.exp t) : ℂ) ∈ slitPlane from Or.inl (Real.exp_pos t))
  rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp] at ht
  exact congrArg Complex.re ht

/-- Smoothness of its real part in logarithmic coordinates. -/
private theorem contDiff_re_besselYOnLog (m : ℕ∞ω) :
    ContDiff ℝ m (fun p : ℝ × ℝ => (besselYOnLog p.1 p.2).re) := by
  have hc : ContDiff ℂ m (fun p : ℂ × ℂ => besselYOnLog p.1 p.2) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (analyticOnNhd_cylinderOnLog.2.1 p (mem_univ _)).contDiffAt
  have hmap : ContDiff ℝ m (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) :=
    (ofRealCLM.contDiff.comp contDiff_fst).prodMk (ofRealCLM.contDiff.comp contDiff_snd)
  exact reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp hmap)

/-- For real order, the real part of Bessel Y in log coordinates has only simple real zeros. -/
private theorem deriv_re_besselYOnLog_ne_zero (ρ t : ℝ)
    (hz : (besselYOnLog ρ t).re = 0) :
    deriv (fun s : ℝ => (besselYOnLog ρ s).re) t ≠ 0 := by
  let x := Real.exp t
  have hx : 0 < x := Real.exp_pos t
  have hz' : (besselY ρ x).re = 0 := (re_besselYOnLog_ofReal ρ t).symm.trans hz
  have hd := (hasDerivAt_besselY (ρ : ℂ) (z := (x : ℂ))
    (Or.inl hx)).differentiableAt.hasDerivAt.real_of_complex
  have hW := Real.wronskian_cylinder_combination ρ 1 0 0 1 hx
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, sub_zero, ODE.wronskian,
    hd.deriv, hz'] at hW
  have hD : (deriv (besselY ρ) x).re ≠ 0 := by
    intro he
    rw [he, mul_zero] at hW
    exact (div_ne_zero two_ne_zero (mul_ne_zero Real.pi_ne_zero hx.ne')) hW.symm
  have heq : (fun s : ℝ => (besselYOnLog ρ s).re) =
      (fun z : ℝ => (besselY ρ z).re) ∘ Real.exp := funext (re_besselYOnLog_ofReal ρ)
  rw [heq, (hd.comp t (Real.hasDerivAt_exp t)).deriv]
  exact mul_ne_zero hD hx.ne'

/-- The positive `Y` zeros form a complete ordered `C1` family increasing in the
order for `nu > -1/2`. Olver, Chapter 7, Theorem 7.2, pp. 248–249. -/
theorem exists_positive_besselY_zero_family :
    ∃ y : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -(1 / 2) < ν → StrictMono (y ν) ∧ Tendsto (y ν) atTop atTop ∧
        (∀ n : ℕ, 0 < y ν n ∧ besselY ν (y ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => y ν n) (Ioi (-(1 / 2))) ∧
        StrictMonoOn (fun ν => y ν n) (Ioi (-(1 / 2))) := by
  let S (ν : ℝ) : Set ℝ := {x | 0 < x ∧ besselY ν x = 0}
  let y (ν : ℝ) (n : ℕ) := Set.nthLeast (S ν) n
  have hpoint (ν : ℝ) : StrictMono (y ν) ∧ Tendsto (y ν) atTop atTop ∧
      (∀ n : ℕ, 0 < y ν n ∧ besselY ν (y ν n) = 0) ∧
      ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y ν n = x := by
    obtain ⟨z, hzpos, hzmono, hzlim, hzrange⟩ := Real.exists_strictMono_besselY_positive_zeros ν
    have hset : S ν = range z := by
      ext x
      constructor
      · rintro ⟨hx, hzero⟩
        exact (hzrange x hx).mp hzero
      · rintro ⟨n, rfl⟩
        exact ⟨hzpos n, (hzrange (z n) (hzpos n)).mpr ⟨n, rfl⟩⟩
    have heq : y ν = z := by
      funext n
      dsimp only [y]
      rw [hset]
      exact hzmono.nthLeast_range n
    rw [heq]
    exact ⟨hzmono, hzlim, fun n => ⟨hzpos n, (hzrange _ (hzpos n)).mpr ⟨n, rfl⟩⟩,
      fun x => ⟨fun hx => (hzrange x hx.1).mp hx.2,
        fun ⟨n, hnx⟩ => ⟨hnx ▸ hzpos n, (hzrange x (hnx ▸ hzpos n)).mpr ⟨n, hnx⟩⟩⟩⟩
  refine ⟨y, fun ν _ => hpoint ν, fun n => ⟨?_, ?_⟩⟩
  · intro ν hν
    have hν' : -(1 / 2 : ℝ) < ν := hν
    obtain ⟨d, hd, hN⟩ := exists_eventually_besselY_ne_zero hν'
    obtain ⟨r, hr, hN⟩ := Metric.eventually_nhds_iff.mp hN
    let Λ := Metric.ball ν r
    have hΛ : IsOpen Λ := Metric.isOpen_ball
    have hνΛ : ν ∈ Λ := Metric.mem_ball_self hr
    let F (ρ t : ℝ) := (besselYOnLog ρ t).re
    let A := Real.log (d / 2)
    let η := Real.log d - A
    have hη : 0 < η := sub_pos.mpr (Real.log_lt_log (half_pos hd) (half_lt_self hd))
    have hAd : A + η = Real.log d := by dsimp only [η]; ring
    have hz (ρ : ℝ) (hρ : ρ ∈ Λ) (t : ℝ) (ht : t ≤ Real.log d) : F ρ t ≠ 0 := by
      intro he
      have hte : Real.exp t ≤ d :=
        (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log hd)
      have he' := (re_besselYOnLog_ofReal ρ t).symm.trans he
      have htel := Real.exp_pos t
      apply hN hρ (Real.exp t) ⟨htel, hte⟩
      rw [besselY_ofReal_eq_re ρ _ htel, he', ofReal_zero]
    have hA (ρ : ℝ) (hρ : ρ ∈ Λ) :
        ∃ e > 0, ∀ᶠ q in 𝓝 ρ, ∀ t ∈ Ioc A (A + e), F q t ≠ 0 := by
      refine ⟨η, hη, ?_⟩
      filter_upwards [hΛ.mem_nhds hρ] with q hq t ht
      exact hz q hq t (ht.2.trans_eq hAd)
    have hmono (ρ : ℝ) : StrictMono (fun k : ℕ => Real.log (y ρ k)) := by
      intro i j hij
      exact Real.log_lt_log ((hpoint ρ).2.2.1 i).1 ((hpoint ρ).1 hij)
    have hset (ρ : ℝ) (hρ : ρ ∈ Λ) :
        {t : ℝ | A < t ∧ F ρ t = 0} = range (fun k : ℕ => Real.log (y ρ k)) := by
      ext t
      constructor
      · rintro ⟨_, ht⟩
        have hx := Real.exp_pos t
        have hy : besselY ρ (Real.exp t) = 0 := by
          have h := (re_besselYOnLog_ofReal ρ t).symm.trans ht
          rw [besselY_ofReal_eq_re ρ _ hx, h, ofReal_zero]
        obtain ⟨k, hk⟩ := ((hpoint ρ).2.2.2 _).mp ⟨hx, hy⟩
        exact ⟨k, by simp only [hk, Real.log_exp]⟩
      · rintro ⟨k, rfl⟩
        have hroot := (hpoint ρ).2.2.1 k
        have hf : F ρ (Real.log (y ρ k)) = 0 := by
          dsimp only [F]
          rw [re_besselYOnLog_ofReal, Real.exp_log hroot.1, hroot.2, zero_re]
        exact ⟨(by linarith : A < Real.log d).trans
          (lt_of_not_ge fun h => hz ρ hρ _ h hf), hf⟩
    have hrank (ρ : ℝ) (hρ : ρ ∈ Λ) :
        ∃ x ∈ {t : ℝ | A < t ∧ F ρ t = 0},
          ({t : ℝ | A < t ∧ F ρ t = 0} ∩ Iio x).encard = n := by
      rw [hset ρ hρ]
      exact ⟨_, ⟨n, rfl⟩, (hmono ρ).encard_range_inter_Iio n⟩
    have hLog := _root_.Real.contDiffOn_nthLeast_zero (Y := F) hΛ (m := 1) le_rfl
      (contDiff_re_besselYOnLog 1).contDiffOn
      (fun ρ _ t => deriv_re_besselYOnLog_ne_zero ρ t) hA hrank
    refine (((hLog.contDiffAt (hΛ.mem_nhds hνΛ)).exp).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hΛ.mem_nhds hνΛ] with ρ hρ
    rw [hset ρ hρ, (hmono ρ).nthLeast_range n, Real.exp_log ((hpoint ρ).2.2.1 n).1]
  · intro ν hν μ hμ hνμ
    have hν' : -(1 / 2 : ℝ) < ν := hν
    have hμ' : -(1 / 2 : ℝ) < μ := hμ
    have hphase (ρ : ℝ) (hρ : -(1 / 2) < ρ) :
        realHankelPhase ρ (y ρ n) = (n : ℝ) * Real.pi :=
      realHankelPhase_eq_of_besselY_positive_zeros hρ (y ρ)
        (fun k => ((hpoint ρ).2.2.1 k).1) (hpoint ρ).1
        (fun x hx => ⟨fun hz => ((hpoint ρ).2.2.2 x).mp ⟨hx, hz⟩,
          fun hz => (((hpoint ρ).2.2.2 x).mpr hz).2⟩) n
    have hlt := realHankelPhase_lt_of_lt hνμ ((hpoint ν).2.2.1 n).1
      (fun ρ hρ => eventually_realHankelPhase_mem_Ioo_neg (by linarith))
    rw [hphase ν hν', ← hphase μ hμ'] at hlt
    exact ((strictMonoOn_realHankelPhase μ).lt_iff_lt
      ((hpoint ν).2.2.1 n).1 ((hpoint μ).2.2.1 n).1).mp hlt

/-- If `J_ν` is positive before a positive zero and `Y_ν` is negative near the origin,
then an earlier positive zero of `Y_ν` exists. -/
theorem exists_besselY_zero_Ioo_of_re_besselJ_pos {ν b : ℝ} (hb : 0 < b) (hJb : besselJ ν b = 0)
    (hJpos : ∀ x ∈ Ioo 0 b, 0 < (besselJ ν x).re)
    (hnear : ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν x).re < 0) :
    ∃ x ∈ Ioo 0 b, besselY ν x = 0 := by
  have hd := (hasDerivAt_besselJ (ν := (ν : ℂ))
    (z := (b : ℂ)) (Or.inl hb)).differentiableAt.hasDerivAt.real_of_complex
  have hdle : (deriv (besselJ ν) b).re ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with x hx hx0
    rw [slope_def_field, hJb, zero_re, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hJpos x ⟨hx0, hx⟩).le (sub_nonpos.mpr hx.le)
  have hW := Real.wronskian_cylinder_combination ν 1 0 0 1 hb
  simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, sub_zero] at hW
  rw [ODE.wronskian, hd.deriv, hJb, zero_re, zero_mul, zero_sub] at hW
  have hYb : 0 < (besselY ν b).re := by
    by_contra hnot
    have hYle : (besselY ν b).re ≤ 0 := le_of_not_gt hnot
    have hprod : 0 ≤ (deriv (besselJ ν) b).re * (besselY ν b).re :=
      mul_nonneg_of_nonpos_of_nonpos hdle hYle
    have hpos : 0 < 2 / (Real.pi * b) := by positivity
    linarith [hW, hprod, hpos]
  have hapos_ev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨a, ha, hYa, hab⟩ := (hapos_ev.and
    (hnear.and (nhdsWithin_le_nhds (eventually_lt_nhds hb)))).exists
  have hapos : 0 < a := ha
  have hc : ContinuousOn (fun x : ℝ => (besselY ν x).re) (Icc a b) := by
    intro x hx
    exact ((hasDerivAt_besselY (ν : ℂ) (z := (x : ℂ))
      (Or.inl (hapos.trans_le hx.1))).real_of_complex).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc hab.le hc ⟨hYa.le, hYb.le⟩
  have hax : a < x := lt_of_le_of_ne hx.1 (by intro he; rw [← he] at hzero; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (by intro he; rw [he] at hzero; linarith)
  refine ⟨x, ⟨hapos.trans hax, hxb⟩, ?_⟩
  dsimp only at hzero
  rw [besselY_ofReal_eq_re ν x (hapos.trans hax), hzero, ofReal_zero]

/-- Two distinct positive zeros of `Y_ν` enclose a zero of `J_ν`, for every real order. -/
theorem exists_besselJ_zero_between_besselY_zeros (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hua : besselY ν a = 0) (hub : besselY ν b = 0) :
    ∃ x ∈ Ioo a b, besselJ ν x = 0 := by
  have hW (x : ℝ) (hx : 0 < x) :
      ODE.wronskian (fun t : ℝ => (besselY ν t).re) (fun t : ℝ => (besselJ ν t).re) x ≠ 0 := by
    have hw := Real.wronskian_cylinder_combination ν 0 1 1 0 hx
    simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, zero_sub] at hw
    rw [hw]
    exact div_ne_zero (by norm_num) (mul_ne_zero Real.pi_ne_zero hx.ne')
  obtain ⟨x, hx, hzero⟩ := ODE.exists_zero_Ioo_of_wronskian_ne_zero hab
    (fun x hx => ((hasDerivAt_besselY (ν : ℂ)
      (Or.inl (ha.trans_le hx.1))).real_of_complex).differentiableAt)
    (fun x hx => ((hasDerivAt_besselJ (ν := (ν : ℂ))
      (Or.inl (ha.trans_le hx.1))).real_of_complex).differentiableAt)
    (fun x hx => hW x (ha.trans_le hx.1))
    (by rw [hua, zero_re]) (by rw [hub, zero_re])
  refine ⟨x, hx, ?_⟩
  rw [besselJ_ofReal_eq_re ν x (ha.trans hx.1), hzero, ofReal_zero]

/-- Ordered `Y` and `J` zeros strictly interlace with `Y` first for `nu > -1/2`.
Olver, Chapter 7, Theorem 7.2, p. 248. -/
theorem besselY_besselJ_positive_zeros_interlace {ν : ℝ} (hν : -(1 / 2) < ν)
    (j y : ℕ → ℝ) (hj : StrictMono j) (hy : StrictMono y)
    (hJ : ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j n = x)
    (hY : ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y n = x) :
    ∀ n : ℕ, y n < j n ∧ j n < y (n + 1) := by
  have hnear := eventually_re_besselY_neg hν
  have hjpos (n : ℕ) := ((hJ (j n)).mpr ⟨n, rfl⟩).1
  have hjzero (n : ℕ) := ((hJ (j n)).mpr ⟨n, rfl⟩).2
  have hypos (n : ℕ) := ((hY (y n)).mpr ⟨n, rfl⟩).1
  have hyzero (n : ℕ) := ((hY (y n)).mpr ⟨n, rfl⟩).2
  have hjgap (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (j n) (j (n + 1))) :
      besselJ ν x ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := (hJ x).mp ⟨(hjpos n).trans hx.1, hzero⟩
    have hnm : n < m := hj.lt_iff_lt.mp (by rw [hm]; exact hx.1)
    have hmn : m < n + 1 := hj.lt_iff_lt.mp (by rw [hm]; exact hx.2)
    omega
  have hJpos (x : ℝ) (hx : x ∈ Ioo 0 (j 0)) : 0 < (besselJ ν x).re := by
    have hs := sInf_besselJ_zeros_spec (ν := ν) (by linarith)
    obtain ⟨k, hk⟩ := (hJ _).mp hs.1
    have hle := hj.monotone (Nat.zero_le k)
    rw [hk] at hle
    exact hs.2 x ⟨hx.1, hx.2.trans_le hle⟩
  obtain ⟨x, hx, hzero⟩ := exists_besselY_zero_Ioo_of_re_besselJ_pos
    (hjpos 0) (hjzero 0) hJpos hnear
  obtain ⟨m, hm⟩ := (hY x).mp ⟨hx.1, hzero⟩
  have hfirst : y 0 < j 0 := by
    have hle := hy.monotone (Nat.zero_le m)
    rw [hm] at hle
    exact hle.trans_lt hx.2
  intro n
  induction n with
  | zero =>
    refine ⟨hfirst, ?_⟩
    by_contra hnot
    have hle : y (0 + 1) ≤ j 0 := le_of_not_gt hnot
    obtain ⟨z, hz, hzero⟩ := exists_besselJ_zero_between_besselY_zeros ν (hypos 0)
      (hy (Nat.lt_succ_self 0)) (hyzero 0) (hyzero (0 + 1))
    obtain ⟨k, hk⟩ := (hJ z).mp ⟨(hypos 0).trans hz.1, hzero⟩
    have hmin := hj.monotone (Nat.zero_le k)
    rw [hk] at hmin
    exact (not_lt_of_ge hmin) (hz.2.trans_le hle)
  | succ n ih =>
    have hleft : y (n + 1) < j (n + 1) := by
      obtain ⟨z, hz, hzero⟩ := exists_besselY_zero_between_besselJ_zeros ν (hjpos n)
        (hj (Nat.lt_succ_self n)) (hjzero n) (hjzero (n + 1))
      obtain ⟨k, hk⟩ := (hY z).mp ⟨(hjpos n).trans hz.1, hzero⟩
      have hnk : n < k := hy.lt_iff_lt.mp (by rw [hk]; exact ih.1.trans hz.1)
      have hle := hy.monotone (Nat.succ_le_iff.mpr hnk)
      rw [hk] at hle
      exact hle.trans_lt hz.2
    refine ⟨hleft, ?_⟩
    by_contra hnot
    have hle : y (n + 1 + 1) ≤ j (n + 1) := le_of_not_gt hnot
    obtain ⟨z, hz, hzero⟩ := exists_besselJ_zero_between_besselY_zeros ν (hypos (n + 1))
      (hy (Nat.lt_succ_self (n + 1))) (hyzero (n + 1)) (hyzero (n + 1 + 1))
    exact hjgap n z ⟨ih.2.trans hz.1, hz.2.trans_le hle⟩ hzero


end DLMF.Bessel
