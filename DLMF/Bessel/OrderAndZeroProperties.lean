/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import DLMF.Bessel.DiniZeros
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import DLMF.Bessel.PositiveZeroSequence
import DLMFMathlib.Analysis.ODE.ContinuousZeroEnumeration
import DLMF.Bessel.LargeOrder
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.SturmZeros
import DLMFMathlib.Analysis.ODE.WronskianZeros
import DLMF.Bessel.OriginAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.Complex.RealDeriv
import DLMF.OrthogonalPolynomials.JacobiZeroAngles
import DLMF.OrthogonalPolynomials.JacobiBesselZeroLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Order dependence and interlacing of cylinder zeros

Olver, *Asymptotics and Special Functions*, Chapter 7, Theorems 6.2–6.4,
7.1–7.2, pp. 245–249. Every zero enumeration here is complete and strictly
increasing, so the index starts at the first positive zero. The derivative is
complex differentiation of a fixed analytic branch; points on its cut are not
silently included as analytic points. Compactness in bounded orders and monotonicity
of the first zero give a zero-free interval uniform over orders bounded away from `-1`.
Complete Jacobi zero angles and their indexed Bessel limit supply monotonicity throughout
orders greater than `-1`; analyticity of the normalized kernel rules out a constant interval.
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

/-- The positive `J` zeros form a complete ordered family that is `C1` and strictly
increasing in the order on `(-1,infinity)`. Olver, Chapter 7, Theorems 6.3–6.4,
p. 246, including the extension of monotonicity discussed there. -/
theorem exists_positive_besselJ_zero_family :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi (-1)) ∧
        StrictMonoOn (fun ν => j ν n) (Ioi (-1)) := by
  have hregular :
      ∃ j : ℝ → ℕ → ℝ,
        (∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
          (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
          ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
        ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi (-1)) := by
    let G (ν z : ℂ) := regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-((z / 2) ^ 2))
    let Y (ν x : ℝ) := (G ν x).re
    let S (ν : ℝ) := {x : ℝ | 0 < x ∧ Y ν x = 0}
    let j (ν : ℝ) (n : ℕ) := Set.nthLeast (S ν) n
    have hreal (ν x : ℝ) : G ν x = (Y ν x : ℂ) := by
      have h := regularized0F1_ofReal_eq_re (ν + 1) (-((x / 2) ^ 2))
      simpa only [G, Y, ofReal_add, ofReal_one, ofReal_neg, ofReal_pow, ofReal_div,
        ofReal_ofNat] using h
    have hiff (ν x : ℝ) (hx : 0 < x) : Y ν x = 0 ↔ besselJ ν x = 0 := by
      have hP : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero))
      rw [besselJ_eq_regularized,
        show -((x : ℂ) ^ 2 / 4) = -(((x : ℂ) / 2) ^ 2) by ring]
      have hG : G ν x = 0 ↔ Y ν x = 0 := by rw [hreal, ofReal_eq_zero]
      exact hG.symm.trans (mul_eq_zero_iff_left hP).symm
    have hpoint (ν : ℝ) : StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x := by
      obtain ⟨z, hz, hzlim, hzroot, hzrange⟩ := exists_strictMono_besselJ_positive_zeros ν
      have hset : S ν = range z := by
        ext x
        constructor
        · rintro ⟨hx, hzero⟩
          exact (hzrange x).mp ⟨hx,(hiff ν x hx).mp hzero⟩
        · rintro ⟨n, rfl⟩
          exact ⟨(hzroot n).1,(hiff ν (z n) (hzroot n).1).mpr (hzroot n).2⟩
      have heq : j ν = z := by
        funext n
        dsimp only [j]
        rw [hset]
        exact hz.nthLeast_range n
      rw [heq]
      exact ⟨hz, hzlim, hzroot, hzrange⟩
    have hc : ContDiff ℝ 1 (Function.uncurry Y) := by
      have hident (ν x : ℝ) : G ν x = diniNormalized ν 1 x - diniNormalized ν 0 x := by
        dsimp only [G]
        rw [diniNormalized_def, diniNormalized_def]
        simp only [ofReal_one, ofReal_zero]
        ring
      have heq : Function.uncurry Y = (fun p : ℝ × ℝ =>
          (diniNormalized p.1 1 p.2).re - (diniNormalized p.1 0 p.2).re) := by
        funext p
        dsimp only [Function.uncurry, Y]
        rw [hident]
        exact sub_re _ _
      rw [heq]
      exact (Real.contDiff_diniNormalized 1 1).sub (Real.contDiff_diniNormalized 0 1)
    have hzero0 (ν : ℝ) (hν : -1 < ν) : G ν 0 ≠ 0 := by
      have hΓ : Gamma ((ν : ℂ) + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
        simp only [add_re, ofReal_re, one_re]
        linarith [hν])
      simpa [G, regularizedHGFun_zero, regularizedHGFunCoeff_empty,
        -Multiset.empty_eq_zero] using inv_ne_zero hΓ
    have hs (ν : ℝ) (hν : ν ∈ Ioi (-1 : ℝ)) (x : ℝ) (hzero : Y ν x = 0) :
        deriv (Y ν) x ≠ 0 := by
      have hz : G ν x = 0 := by rw [hreal, hzero, ofReal_zero]
      have hx : (x : ℂ) ≠ 0 := by
        intro hxzero
        apply hzero0 ν hν
        simpa only [hxzero] using hz
      have hdne : deriv (G ν) (x : ℂ) ≠ 0 :=
        deriv_normalized_besselJ_ne_zero_of_eq_zero ν hx hz
      have han : AnalyticAt ℂ (G ν) (x : ℂ) :=
        (analyticAt_regularized0F1 ((ν : ℂ) + 1) (-(((x : ℂ) / 2) ^ 2))).comp_of_eq
          (((analyticAt_id.div_const).fun_pow 2).fun_neg) rfl
      have hd := han.differentiableAt.hasDerivAt
      have him : (deriv (G ν) (x : ℂ)).im = 0 :=
        hd.im_eq_zero_of_eventually_im_eq_zero (Eventually.of_forall fun t => by
          dsimp only
          rw [hreal]
          exact ofReal_im _)
      dsimp only [Y]
      rw [hd.real_of_complex.deriv]
      intro hre
      exact hdne (Complex.ext hre him)
    have hA (ν : ℝ) (hν : ν ∈ Ioi (-1 : ℝ)) :
        ∃ η > 0, ∀ᶠ t in 𝓝 ν, ∀ x ∈ Ioc 0 η, Y t x ≠ 0 := by
      apply _root_.Real.exists_Ioc_eventually_ne_zero_of_ne hc.continuous
      intro hzero
      apply hzero0 ν hν
      rw [← ofReal_zero, hreal, hzero, ofReal_zero]
    have hrank (n : ℕ) (ν : ℝ) :
        ∃ x ∈ S ν, (S ν ∩ Iio x).encard = n := by
      have hdata := hpoint ν
      have hset : S ν = range (j ν) := by
        ext x
        constructor
        · rintro ⟨hx, hzero⟩
          exact (hdata.2.2.2 x).mp ⟨hx,(hiff ν x hx).mp hzero⟩
        · rintro ⟨k, rfl⟩
          exact ⟨(hdata.2.2.1 k).1,(hiff ν (j ν k) (hdata.2.2.1 k).1).mpr
            (hdata.2.2.1 k).2⟩
      rw [hset]
      exact ⟨j ν n,⟨n, rfl⟩, hdata.1.encard_range_inter_Iio n⟩
    refine ⟨j, fun ν _ => hpoint ν, fun n => ?_⟩
    exact _root_.Real.contDiffOn_nthLeast_zero (A := 0) isOpen_Ioi le_rfl hc.contDiffOn hs
      (by simpa only [zero_add] using hA) (fun ν _ => hrank n ν)

  have hmonotone {j : ℝ → ℕ → ℝ}
      (hpoint : ∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) (k : ℕ) :
      MonotoneOn (fun ν => j ν k) (Ioi (-1)) := by
    classical
    have hindex (ν : ℝ) (hν : -1 < ν) :
        {t : ℝ | t ∈ Ioo 0 (j ν k) ∧ besselJ ν t = 0}.ncard = k := by
      have hdata := hpoint ν hν
      have hset : {t : ℝ | t ∈ Ioo 0 (j ν k) ∧ besselJ ν t = 0} =
          range (j ν) ∩ Iio (j ν k) := by
        ext t
        constructor
        · rintro ⟨ht, hzero⟩
          exact ⟨(hdata.2.2.2 t).mp ⟨ht.1, hzero⟩, ht.2⟩
        · rintro ⟨⟨m, rfl⟩, hlt⟩
          exact ⟨⟨(hdata.2.2.1 m).1, hlt⟩,(hdata.2.2.1 m).2⟩
      rw [hset, Set.ncard_def, hdata.1.encard_range_inter_Iio k]
      simp
    intro ν₁ hν₁ ν₂ hν₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    choose θ₁ hθ₁ hθ₁mem hθ₁root hθ₁rank using
      (fun m : ℕ => DLMF.OrthogonalPolynomials.exists_strictMono_jacobi_zero_angles
        hν₁ (by norm_num : (-1 : ℝ) < 0) m)
    choose θ₂ hθ₂ hθ₂mem hθ₂root hθ₂rank using
      (fun m : ℕ => DLMF.OrthogonalPolynomials.exists_strictMono_jacobi_zero_angles
        hν₂ (by norm_num : (-1 : ℝ) < 0) m)
    let t₁ (m : ℕ) : ℝ := if hm : k < m then θ₁ m ⟨k, hm⟩ else 0
    let t₂ (m : ℕ) : ℝ := if hm : k < m then θ₂ m ⟨k, hm⟩ else 0
    have ht₁ (m : ℕ) (hm : k < m) : t₁ m ∈ Ioo 0 Real.pi ∧
        DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₁ 0 m (Real.cos (t₁ m)) = 0 ∧
        {t : ℝ | t ∈ Ioo 0 (t₁ m) ∧
          DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₁ 0 m (Real.cos t) = 0}.ncard = k := by
      dsimp only [t₁]
      rw [dite_eq_left hm]
      exact ⟨hθ₁mem m ⟨k, hm⟩,(hθ₁root m _).mpr ⟨⟨k, hm⟩, rfl⟩,
        hθ₁rank m ⟨k, hm⟩⟩
    have ht₂ (m : ℕ) (hm : k < m) : t₂ m ∈ Ioo 0 Real.pi ∧
        DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₂ 0 m (Real.cos (t₂ m)) = 0 ∧
        {t : ℝ | t ∈ Ioo 0 (t₂ m) ∧
          DLMF.OrthogonalPolynomials.jacobiPolynomialP ν₂ 0 m (Real.cos t) = 0}.ncard = k := by
      dsimp only [t₂]
      rw [dite_eq_left hm]
      exact ⟨hθ₂mem m ⟨k, hm⟩,(hθ₂root m _).mpr ⟨⟨k, hm⟩, rfl⟩,
        hθ₂rank m ⟨k, hm⟩⟩
    have hlim₁ := DLMF.OrthogonalPolynomials.tendsto_degree_mul_jacobi_zero_angle
      hν₁ (by norm_num : (-1 : ℝ) < 0) k ht₁
      ((hpoint ν₁ hν₁).2.2.1 k).1 ((hpoint ν₁ hν₁).2.2.1 k).2 (hindex ν₁ hν₁)
    have hlim₂ := DLMF.OrthogonalPolynomials.tendsto_degree_mul_jacobi_zero_angle
      hν₂ (by norm_num : (-1 : ℝ) < 0) k ht₂
      ((hpoint ν₂ hν₂).2.2.1 k).1 ((hpoint ν₂ hν₂).2.2.1 k).2 (hindex ν₂ hν₂)
    apply le_of_tendsto_of_tendsto hlim₁ hlim₂
    filter_upwards [eventually_gt_atTop k] with m hm
    dsimp only [t₁, t₂]
    rw [dite_eq_left hm, dite_eq_left hm]
    apply mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
    exact (DLMF.OrthogonalPolynomials.lt_of_first_parameter_lt_of_jacobi_zero_angles
      hν₁ hlt (by norm_num : (-1 : ℝ) < 0) (hθ₁ m) (hθ₂ m) (hθ₁mem m) (hθ₂mem m)
      (fun i => (hθ₁root m _).mpr ⟨i, rfl⟩) (fun i => (hθ₂root m _).mpr ⟨i, rfl⟩)
      ⟨k, hm⟩).le

  have hstrict {j : ℝ → ℕ → ℝ}
      (hpoint : ∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x)
      (hmono : ∀ k, MonotoneOn (fun ν => j ν k) (Ioi (-1))) (k : ℕ) :
      StrictMonoOn (fun ν => j ν k) (Ioi (-1)) := by
    intro ν₁ hν₁ ν₂ hν₂ hlt
    have hle : j ν₁ k ≤ j ν₂ k := hmono k hν₁ hν₂ hlt.le
    by_contra! hbad
    have heq : j ν₁ k = j ν₂ k := le_antisymm hle hbad
    let x := j ν₁ k
    have hx : 0 < x := ((hpoint ν₁ hν₁).2.2.1 k).1
    let u : ℂ := -(((x : ℂ) / 2) ^ 2)
    let H (c : ℂ) := regularizedHGFun (∅ : Multiset ℂ) {c + 1} u
    have hinterval (ν : ℝ) (hν : ν ∈ Ioo ν₁ ν₂) : H ν = 0 := by
      have hνdom : -1 < ν := hν₁.trans hν.1
      have hlow := hmono k hν₁ hνdom hν.1.le
      have hhigh := hmono k hνdom hν₂ hν.2.le
      have hj : j ν k = x := by dsimp only [x];linarith [hlow, hhigh, heq]
      have hJ : besselJ ν x = 0 := by rw [← hj];exact ((hpoint ν hνdom).2.2.1 k).2
      rw [besselJ_eq_regularized,
        show -((x : ℂ) ^ 2 / 4) = -(((x : ℂ) / 2) ^ 2) by ring] at hJ
      have hP : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero))
      exact (mul_eq_zero.mp hJ).resolve_left hP
    have hH : AnalyticOnNhd ℂ H univ := by
      intro c _
      have hmap : AnalyticAt ℂ (fun w : ℂ => (w + 1, u)) c :=
        (analyticAt_id.fun_add analyticAt_const).prod analyticAt_const
      have h := (analyticOnNhd_regularized0F1 (c + 1, u) (mem_univ _)).comp_of_eq hmap rfl
      simpa only [H, Function.comp_def] using h
    let a : ℝ := (ν₁ + ν₂) / 2
    have ha : a ∈ Ioo ν₁ ν₂ := by dsimp only [a];constructor <;> linarith [hlt]
    have ht : Tendsto (fun ν : ℝ => (ν : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ν hν
        exact fun he => hν (ofReal_injective he)
    have hfreq : ∃ᶠ c in 𝓝[≠] (a : ℂ), H c = 0 := by
      apply ht.frequently
      apply Eventually.frequently
      have hev : ∀ᶠ ν : ℝ in 𝓝[≠] a, ν ∈ Ioo ν₁ ν₂ :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds ha.1 ha.2)
      exact hev.mono fun ν hν => hinterval ν hν
    have hall (c : ℂ) : H c = 0 :=
      hH.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
        (mem_univ (a : ℂ)) hfreq (mem_univ c)
    have hlim := tendsto_Gamma_mul_regularized0F1 u
    have hconst : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 1) := by
      apply hlim.congr
      intro ν
      have hz : regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} u = 0 := hall ν
      rw [hz, mul_zero]
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hconst)
  obtain ⟨j, hpoint, hc⟩ := hregular
  exact ⟨j, hpoint, fun k => ⟨hc k, hstrict hpoint (hmonotone hpoint) k⟩⟩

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
    obtain ⟨y, hy, hzero⟩ := (existsUnique_besselJ_zero_between_diniZeros' hνm (hdpos 0)
      (hd (Nat.lt_succ_self 0)) (hdini 0) (hdini (0 + 1)) (hdgap 0)).exists
    obtain ⟨k, hk⟩ := (hJ y).mp ⟨(hdpos 0).trans hy.1, hzero⟩
    have hmin := hj.monotone (Nat.zero_le k)
    rw [hk] at hmin
    exact (not_lt_of_ge hmin) (hy.2.trans_le hle)
  | succ n ih =>
    have hleft : d (n + 1) < j (n + 1) := by
      obtain ⟨y, hy, hzero⟩ := (existsUnique_diniZero_between_besselJ_zeros' hνm (hjpos n)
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
    obtain ⟨y, hy, hzero⟩ := (existsUnique_besselJ_zero_between_diniZeros' hνm (hdpos (n + 1))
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

/-- The positive `Y` zeros form a complete ordered `C1` family increasing in the
order for `nu > -1/2`. Olver, Chapter 7, Theorem 7.2, pp. 248–249. -/
theorem exists_positive_besselY_zero_family :
    ∃ y : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -(1 / 2) < ν → StrictMono (y ν) ∧ Tendsto (y ν) atTop atTop ∧
        (∀ n : ℕ, 0 < y ν n ∧ besselY ν (y ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => y ν n) (Ioi (-(1 / 2))) ∧
        StrictMonoOn (fun ν => y ν n) (Ioi (-(1 / 2))) := by
  sorry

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
