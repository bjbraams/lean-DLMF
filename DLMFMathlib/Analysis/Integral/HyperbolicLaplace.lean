/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DLMFMathlib.Analysis.SpecialFunctions.Pow.Decay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hyperbolic Laplace moments

Moment differentiation for the phase `cosh t` on the right half-plane, and the leading
Gaussian approximation when the Laplace parameter tends to positive infinity.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace MeasureTheory

/-- The moment of the hyperbolic Laplace kernel on the positive half-line. -/
@[expose]
def hyperbolicLaplaceMoment (w : ℝ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) ^ k * exp (-s * Real.cosh t) * w t

/-- A uniform integrand bound on a closed right half-plane. -/
private theorem norm_hyperbolicLaplaceIntegrand_le {w : ℝ → ℂ} (k : ℕ) {c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : c ≤ s.re) (t : ℝ) :
    ‖(Real.cosh t : ℂ) ^ k * exp (-s * Real.cosh t) * w t‖ ≤
      (k.factorial : ℝ) * (2 / c) ^ k * ‖w t‖ := by
  have ht := (Real.cosh_pos t).le
  have hE : Real.exp (-(s.re) * Real.cosh t) ≤ Real.exp (-c * Real.cosh t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) ht)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, mul_re, neg_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc Real.cosh t ^ k * Real.exp (-(s.re) * Real.cosh t) ≤
      Real.cosh t ^ k * Real.exp (-c * Real.cosh t) := by gcongr
    _ ≤ _ := (Real.pow_mul_exp_neg_le_mul_exp_neg_half k hc ht).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hc).le) ht)))

/-- Every hyperbolic Laplace moment of a continuous integrable amplitude is integrable. -/
theorem integrableOn_hyperbolicLaplaceIntegrand {w : ℝ → ℂ} (hw : Continuous w)
    (hi : IntegrableOn w (Ioi 0)) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (Real.cosh t : ℂ) ^ k * exp (-s * Real.cosh t) * w t) (Ioi 0) := by
  refine Integrable.mono' (hi.norm.const_mul ((k.factorial : ℝ) * (2 / s.re) ^ k)) ?_ ?_
  · exact (show Continuous (fun t : ℝ => (Real.cosh t : ℂ) ^ k *
        exp (-s * Real.cosh t) * w t) by fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (norm_hyperbolicLaplaceIntegrand_le k hs le_rfl)

/-- The complex derivative of the hyperbolic Laplace moment is the negative of the next moment. -/
theorem hasDerivAt_hyperbolicLaplaceMoment {w : ℝ → ℂ} (hw : Continuous w)
    (hi : IntegrableOn w (Ioi 0)) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (hyperbolicLaplaceMoment w k) (-hyperbolicLaplaceMoment w (k + 1) s) s := by
  let c : ℝ := s.re / 2
  have hc : 0 < c := by unfold c; positivity
  have hMem : {z : ℂ | c < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [c]; linarith)
  let F (z : ℂ) (t : ℝ) :=
    (Real.cosh t : ℂ) ^ k * exp (-z * Real.cosh t) * w t
  let F' (z : ℂ) (t : ℝ) :=
    -((Real.cosh t : ℂ) ^ (k + 1) * exp (-z * Real.cosh t) * w t)
  have hcF (z : ℂ) : Continuous (F z) := by unfold F; fun_prop
  have hcF' (z : ℂ) : Continuous (F' z) := by unfold F'; fun_prop
  have hInt : Integrable (F s) (volume.restrict (Ioi 0)) :=
    integrableOn_hyperbolicLaplaceIntegrand hw hi k hs
  have hBound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ {z : ℂ | c < z.re},
      ‖F' z t‖ ≤ ((k + 1).factorial : ℝ) * (2 / c) ^ (k + 1) * ‖w t‖ :=
    ae_of_all _ fun t z hz => by
      change c < z.re at hz
      simpa only [F', norm_neg] using norm_hyperbolicLaplaceIntegrand_le (k + 1) hc hz.le t
  have hDeriv : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ {z : ℂ | c < z.re},
      HasDerivAt (fun z => F z t) (F' z t) z := by
    refine ae_of_all _ fun t z _ => ?_
    have h := (((hasDerivAt_id z).neg.mul_const (Real.cosh t : ℂ)).cexp.const_mul
      ((Real.cosh t : ℂ) ^ k)).mul_const (w t)
    refine h.congr_deriv ?_
    simp only [F', Pi.neg_apply, id_eq, pow_succ]
    ring1
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hMem
    (Eventually.of_forall fun z => (hcF z).aestronglyMeasurable) hInt (hcF' s).aestronglyMeasurable
    hBound (hi.norm.const_mul _) hDeriv).2
  have hEq : (fun z => ∫ t in Ioi (0 : ℝ), F z t) = hyperbolicLaplaceMoment w k := rfl
  rw [hEq] at hD
  have he : (∫ t in Ioi (0 : ℝ), F' s t) = -hyperbolicLaplaceMoment w (k + 1) s := by
    simp only [F', integral_neg, hyperbolicLaplaceMoment]
  rwa [he] at hD

/-- A continuous function with exponential decay is bounded on the nonnegative half-line. -/
theorem exists_norm_le_nonneg_of_isBigO_exp_neg_half {w : ℝ → ℂ} (hw : Continuous w)
    (hdec : w =O[atTop] (fun t : ℝ => Real.exp (-t / 2))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ B := by
  obtain ⟨C, hC, hB⟩ := hdec.exists_nonneg
  obtain ⟨R, hR⟩ := eventually_atTop.1 hB.bound
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨max C B, hC.trans (le_max_left _ _), fun t ht => ?_⟩
  by_cases h : t ≤ max R 0
  · exact (hB t ⟨ht, h⟩).trans (le_max_right _ _)
  · refine (hR t ((le_max_left _ _).trans (le_of_not_ge h))).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by linarith))).trans
      (le_max_left _ _)

end MeasureTheory

namespace Real

/-- The hyperbolic cosine tends to infinity on the positive real axis. -/
private theorem tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  have h := Real.tendsto_exp_atTop.atTop_div_const (by norm_num : 0 < (2 : ℝ))
  refine tendsto_atTop_mono' _ ?_ h
  exact Eventually.of_forall fun x => by
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (by norm_num)

/-- The hyperbolic cosine bounds the absolute value of the hyperbolic sine. -/
theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have h' : (|Real.sinh x|) ^ 2 ≤ Real.cosh x ^ 2 := by rw [sq_abs]; linarith
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.cosh_pos x).le h'

/-- An exponential with a negative multiple of the hyperbolic cosine dominates its powers. -/
theorem tendsto_cosh_pow_mul_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.cosh t ^ k * Real.exp (-c * Real.cosh t)) atTop (𝓝 0) := by
  have hE : Tendsto (fun t : ℝ => Real.exp (-(c / 2) * Real.cosh t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (half_pos hc)).2 tendsto_cosh_atTop)).congr
        (fun t => by simp only [Function.comp_apply, neg_mul])
  apply squeeze_zero (fun t => by positivity)
    (fun t => Real.pow_mul_exp_neg_le_mul_exp_neg_half k hc (Real.cosh_pos t).le)
  simpa only [mul_zero] using hE.const_mul ((k.factorial : ℝ) * (2 / c) ^ k)

end Real

namespace MeasureTheory

/-- The hyperbolic cosine increment is twice the square of the hyperbolic half-angle sine. -/
private theorem cosh_sub_one_eq (t : ℝ) :
    Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
  conv => lhs; rw [show t = 2 * (t / 2) by ring1, Real.cosh_two_mul, Real.cosh_sq']
  ring1

/-- The rescaled hyperbolic cosine increment tends to the Gaussian exponent. -/
private theorem tendsto_mul_cosh_sub_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ => s * (Real.cosh (t / Real.sqrt s) - 1)) atTop (𝓝 (t ^ 2 / 2)) := by
  let u (s : ℝ) := t / (2 * Real.sqrt s)
  have hu : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    have H := (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2
      Real.tendsto_sqrt_atTop
    exact tendsto_const_nhds.div_atTop H
  have hu' : Tendsto u atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_ne_zero ht.ne' (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hs).ne')
  have hs : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hn : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), id x ≠ 0 := self_mem_nhdsWithin
    exact (isEquivalent_iff_tendsto_one hn).1 (Real.isEquivalent_sinh.mono nhdsWithin_le_nhds)
  have H := ((hs.comp hu').pow 2).const_mul (t ^ 2 / 2)
  rw [one_pow, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have ha := Real.sqrt_pos.mpr hs
  simp only [Function.comp_apply, u, cosh_sub_one_eq]
  rw [show t / Real.sqrt s / 2 = t / (2 * Real.sqrt s) by ring1]
  field_simp [ht.ne', ha.ne']
  rw [Real.sq_sqrt hs.le]

/-- The rescaled hyperbolic Laplace kernel is bounded by the Gaussian. -/
private theorem norm_rescaled_hyperbolicKernel_le {w : ℝ → ℂ} {B : ℝ}
    (hBW : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ B) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ‖Complex.exp (-(s : ℂ) * ((Real.cosh (t / Real.sqrt s) : ℂ) - 1)) *
        w (t / Real.sqrt s)‖ ≤ B * Real.exp (-(1 / 2) * t ^ 2) := by
  have hv : 0 ≤ t / Real.sqrt s := by positivity
  have hcosh : (t / Real.sqrt s) ^ 2 / 2 ≤ Real.cosh (t / Real.sqrt s) - 1 := by
    rw [cosh_sub_one_eq]
    have hle : t / Real.sqrt s / 2 ≤ Real.sinh (t / Real.sqrt s / 2) := by
      have H := Real.sinh_sub_id_strictMono.monotone
        (show 0 ≤ t / Real.sqrt s / 2 by positivity)
      simpa only [Real.sinh_zero, sub_zero, sub_nonneg] using H
    nlinarith [pow_le_pow_left₀ (show 0 ≤ t / Real.sqrt s / 2 by positivity) hle 2]
  have hsq : s * ((t / Real.sqrt s) ^ 2 / 2) = t ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hs.le]
    field_simp
  have hE := mul_le_mul_of_nonneg_left hcosh hs.le
  rw [hsq] at hE
  rw [norm_mul, Complex.norm_exp]
  have hR : (-(s : ℂ) * ((Real.cosh (t / Real.sqrt s) : ℂ) - 1)).re =
      -(s * (Real.cosh (t / Real.sqrt s) - 1)) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_neg, ← ofReal_mul, ofReal_re, neg_mul]
  rw [hR]
  rw [show -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) by ring1]
  rw [mul_comm B]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hBW _ hv)
    (norm_nonneg _) (Real.exp_pos _).le

/-- Rescaling the integration variable extracts the Laplace normalization. -/
private theorem integral_rescale_hyperbolicKernel (w : ℝ → ℂ) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) *
        ((Real.cosh (t / Real.sqrt s) : ℂ) - 1)) * w (t / Real.sqrt s)) =
      (Real.sqrt s : ℂ) * Complex.exp s *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * Real.cosh t) * w t := by
  let g (t : ℝ) := Complex.exp (-(s : ℂ) * ((Real.cosh t : ℂ) - 1)) * w t
  have hv := integral_comp_mul_right_Ioi g 0 (inv_pos.mpr (Real.sqrt_pos.mpr hs))
  simp only [zero_mul, inv_inv, Complex.real_smul] at hv
  calc
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * ((Real.cosh (t / Real.sqrt s) : ℂ) - 1)) *
        w (t / Real.sqrt s)) = ∫ t in Ioi (0 : ℝ), g (t * (Real.sqrt s)⁻¹) := by
      simp only [g, div_eq_mul_inv]
    _ = _ := hv
    _ = _ := by
      rw [mul_assoc]
      congr 1
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [g]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring1

/-- A continuous bounded amplitude has a Gaussian endpoint limit under
the hyperbolic Laplace transform. -/
theorem tendsto_sqrt_mul_exp_mul_integral_exp_neg_cosh {w : ℝ → ℂ} (hw : Continuous w)
    {B : ℝ} (hBW : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ B) :
    Tendsto (fun s : ℝ => (Real.sqrt s : ℂ) * Complex.exp s *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * Real.cosh t) * w t)
      atTop (𝓝 ((Real.sqrt (π * 2) / 2 : ℝ) * w 0)) := by
  let F (s t : ℝ) := Complex.exp (-(s : ℂ) * ((Real.cosh (t / Real.sqrt s) : ℂ) - 1)) *
    w (t / Real.sqrt s)
  let f (t : ℝ) := Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) * w 0
  have hDCT : Tendsto (fun s => ∫ t in Ioi (0 : ℝ), F s t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => B * Real.exp (-(1 / 2) * t ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s =>
        (show Continuous (F s) by unfold F; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_rescaled_hyperbolicKernel_le hBW hs (le_of_lt ht)
    · exact ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul B).integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hEt := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_mul_cosh_sub_one ht)).neg.cexp
      have hu : Tendsto (fun s : ℝ => t / Real.sqrt s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have hWt := hw.continuousAt.tendsto.comp hu
      simpa only [F, f, Function.comp_apply, ofReal_mul, ofReal_sub, ofReal_one, neg_mul] using
        hEt.mul hWt
  have hf : (∫ t in Ioi (0 : ℝ), f t) = (Real.sqrt (π * 2) / 2 : ℝ) * w 0 := by
    unfold f
    rw [integral_mul_const]
    have hEq : (fun t : ℝ => Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ))) =
        fun t => (Real.exp (-(1 / 2) * t ^ 2) : ℂ) := by
      funext t
      rw [ofReal_exp]
      congr 1
      push_cast
      ring1
    rw [hEq, integral_complex_ofReal, integral_gaussian_Ioi]
    norm_num
  rw [hf] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact integral_rescale_hyperbolicKernel w hs

end MeasureTheory
