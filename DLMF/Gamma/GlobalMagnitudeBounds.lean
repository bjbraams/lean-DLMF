/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Definitions
public import DLMFMathlib.Analysis.Complex.GlobalLogSineBounds
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DLMF.Gamma.ComplexBinet
import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMFMathlib.Analysis.Integral.CauchyBoundary
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Gamma magnitude bounds away from pole discs

Kristensson, *Second Order Differential Equations*, Appendix A, Lemmas A.3–A.4,
Corollary A.2 and the Binet remainder formula (A.6). These global magnitude estimates
allow arguments on both sides of the negative real axis; they do not replace sectorial
complex Gamma asymptotics. The normalized logarithm is TauCeti's `TauCeti.logGamma`.
The global bounds combine TauCeti's closed-sector Stirling estimate with Mathlib's
Gamma reflection formula, global sine comparisons and principal-logarithm shift bounds.
The unshifted primed theorem allows every positive pole separation radius.
For the logarithmic Binet formula, absolute integrability follows from the logarithmic
Bose kernel and the quadratic Cauchy resolvent. Holomorphic continuation of the real
Binet identity fixes the same branch throughout the right half-plane.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-- The logarithmic Stirling normalization is uniformly bounded on a right half-plane
separated from zero. -/
private theorem abs_log_norm_Gamma_sub_stirling_le_of_re_nonneg {z : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hz : ε ≤ ‖z‖) (hre : 0 ≤ z.re) :
    |Real.log ‖Complex.Gamma z‖ - (z.re - 1 / 2) * Real.log ‖z‖ +
      z.im * z.arg + z.re| ≤ |Real.log (2 * Real.pi) / 2| + 2 / ε := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hε.trans_le hz)
  have ha : |z.arg| ≤ π - π / 2 := by
    have h := abs_arg_le_pi_div_two_iff.mpr hre
    linarith
  -- TauCeti's sectorial Stirling estimate applies on the closed right half-plane.
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le
    (by positivity : 0 < π / 2) (by linarith [Real.pi_pos] : π / 2 < π) ha hz0
  simp only [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h
  have hb : 2 / ‖z‖ ≤ 2 / ε := by gcongr
  have hc := (abs_le.mp (h.trans hb))
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (Real.log (2 * π) / 2),
    neg_abs_le (Real.log (2 * π) / 2)]

/-- Away from all Gamma poles, its logarithmic Stirling normalization is uniformly bounded. -/
theorem exists_abs_log_norm_Gamma_sub_stirling_global_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, (∀ n : ℕ, ε < ‖z + n‖) →
      |Real.log ‖Complex.Gamma z‖ - (z.re - 1 / 2) * Real.log ‖z‖ +
        z.im * z.arg + z.re| ≤ K := by
  obtain ⟨c, C, hc, hcC, hsin⟩ :=
    Complex.exists_norm_sin_pi_mul_bounds_of_dist_int' hε
  let A := |Real.log (2 * π) / 2| + 2 / ε
  let L := |Real.log c| + |Real.log C|
  let K := |Real.log π| + L + A
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hK : 0 ≤ K := add_nonneg (add_nonneg (abs_nonneg _) hL) hA
  refine ⟨K, hK, fun z hz => ?_⟩
  have hzN : ε < ‖z‖ := by simpa only [Nat.cast_zero, add_zero] using hz 0
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hε.trans hzN)
  let B : ℂ → ℝ := fun w => Real.log ‖Complex.Gamma w‖ -
    (w.re - 1 / 2) * Real.log ‖w‖ + w.im * w.arg + w.re
  have hright {w : ℂ} (hw : ε ≤ ‖w‖) (hre : 0 ≤ w.re) : |B w| ≤ A :=
    abs_log_norm_Gamma_sub_stirling_le_of_re_nonneg hε hw hre
  by_cases hre : 0 ≤ z.re
  · exact (hright hzN.le hre).trans (by dsimp only [K]; linarith [abs_nonneg (Real.log π)])
  · have hleft : z.re < 0 := lt_of_not_ge hre
    have hdist (n : ℤ) : ε < ‖z - n‖ := by
      by_cases hn : n ≤ 0
      · let m := (-n).toNat
        have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn)
        have he : n = -(m : ℤ) := by omega
        simpa only [he, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add] using hz m
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_not_ge hn
        have hnorm : ‖z‖ ≤ ‖z - n‖ := by
          rw [Complex.norm_def, Complex.norm_def]
          apply Real.sqrt_le_sqrt
          simp only [Complex.normSq_apply, sub_re, sub_im, intCast_re,
            intCast_im, sub_zero]
          nlinarith [sq_nonneg (n : ℝ)]
        exact hzN.trans_le hnorm
    obtain ⟨hsl, hsu⟩ := hsin z hdist
    have hspos : 0 < ‖Complex.sin (π * z)‖ :=
      (mul_pos hc (Real.exp_pos _)).trans_le hsl
    have hloglo := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hsl
    have hloghi := Real.log_le_log hspos hsu
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hloglo
    rw [Real.log_mul (hc.trans_le hcC).ne' (Real.exp_ne_zero _), Real.log_exp] at hloghi
    have hslog : |Real.log ‖Complex.sin (π * z)‖ - π * abs z.im| ≤ L := by
      apply abs_le.mpr
      constructor <;> dsimp only [L] <;>
        linarith [neg_abs_le (Real.log c), le_abs_self (Real.log C),
          abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
    have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun n he => by
      have h := hz n
      rw [he, neg_add_cancel, norm_zero] at h
      linarith
    have hGn : Complex.Gamma (-z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      simpa only [neg_re] using neg_pos.mpr hleft)
    have hprod : ‖Complex.Gamma z‖ * ‖Complex.Gamma (-z)‖ =
        π / (‖z‖ * ‖Complex.sin (π * z)‖) := by
      have h := Complex.Gamma_mul_Gamma_one_sub z
      rw [show 1 - z = -z + 1 by ring, Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz0)] at h
      have hn := congrArg norm h
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        norm_neg] at hn
      apply (eq_div_iff (mul_ne_zero (norm_ne_zero_iff.mpr hz0) hspos.ne')).mpr
      calc
        _ = (‖Complex.Gamma z‖ * (‖z‖ * ‖Complex.Gamma (-z)‖)) *
            ‖Complex.sin (π * z)‖ := by ring
        _ = _ := by rw [hn]; exact div_mul_cancel₀ _ hspos.ne'
    have hlog := congrArg Real.log hprod
    rw [Real.log_mul (norm_ne_zero_iff.mpr hG) (norm_ne_zero_iff.mpr hGn),
      Real.log_div Real.pi_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hz0) hspos.ne'),
      Real.log_mul (norm_ne_zero_iff.mpr hz0) hspos.ne'] at hlog
    have hreflect : B z + B (-z) = Real.log π -
        (Real.log ‖Complex.sin (π * z)‖ - π * |z.im|) := by
      dsimp only [B]
      rw [norm_neg, neg_re, neg_im]
      have ha := Complex.im_mul_arg_sub_arg_neg z
      linarith
    have hbn : |B (-z)| ≤ A := hright (by simpa only [norm_neg] using hzN.le)
      (by simpa only [neg_re] using (neg_pos.mpr hleft).le)
    have hval : B z = Real.log π -
        (Real.log ‖Complex.sin (π * z)‖ - π * |z.im|) - B (-z) := by linarith
    have hbz : |B z| ≤ K := by
      rw [hval]
      exact ((abs_sub _ _).trans (_root_.add_le_add
        ((abs_sub _ _).trans (_root_.add_le_add le_rfl hslog)) hbn))
    exact hbz

/-- Global Stirling magnitude bounds for every positive pole separation radius; stronger
than Kristensson, which assumes `ε < 1/2`. -/
theorem exists_norm_Gamma_stirling_global_bounds' {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℕ, ε < ‖z + n‖) →
      c ≤ ‖Complex.Gamma z‖ * Real.exp
        (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ∧
      ‖Complex.Gamma z‖ * Real.exp
        (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ≤ C := by
  obtain ⟨K, hK, hbound⟩ := exists_abs_log_norm_Gamma_sub_stirling_global_le hε
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), fun z hz => ?_⟩
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun n he => by
    have h := hz n
    rw [he, neg_add_cancel, norm_zero] at h
    linarith
  have he : ‖Complex.Gamma z‖ * Real.exp
      (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) =
      Real.exp (Real.log ‖Complex.Gamma z‖ - (z.re - 1 / 2) * Real.log ‖z‖ +
        z.im * z.arg + z.re) := by
    rw [show Real.log ‖Complex.Gamma z‖ - (z.re - 1 / 2) * Real.log ‖z‖ +
      z.im * z.arg + z.re = Real.log ‖Complex.Gamma z‖ +
        (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) by ring,
      Real.exp_add (Real.log ‖Complex.Gamma z‖),
      Real.exp_log (norm_pos_iff.mpr hG)]
  rw [he]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp (hbound z hz)).1,
    Real.exp_le_exp.mpr (abs_le.mp (hbound z hz)).2⟩

-- The primed comparison allows every positive radius; retain the source range in this API.
set_option linter.unusedVariables false in
/-- Kristensson, Appendix A, Lemma A.3, pp. 170–172: global two-sided Stirling
magnitude bounds away from discs about the Gamma poles. The argument is principal. -/
theorem exists_norm_Gamma_stirling_global_bounds {ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℕ, ε < ‖z + n‖) →
      c ≤ ‖Complex.Gamma z‖ * Real.exp
        (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ∧
      ‖Complex.Gamma z‖ * Real.exp
        (-(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ≤ C := by
  exact exists_norm_Gamma_stirling_global_bounds' hε

/-- Kristensson, Appendix A, Corollary A.2, p. 172: the shifted Gamma magnitude
bound, with the power and exponential expressed in the original variable `z`. -/
theorem exists_norm_Gamma_add_stirling_global_bounds (α : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ, ε < ‖z‖ →
      (∀ n : ℕ, ε < ‖z + α + n‖) →
      c ≤ ‖Complex.Gamma (z + α)‖ * Real.exp
        (-(z.re + α.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ∧
      ‖Complex.Gamma (z + α)‖ * Real.exp
        (-(z.re + α.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) ≤ C := by
  obtain ⟨c0, C0, hc0, hcC, h0⟩ := exists_norm_Gamma_stirling_global_bounds' hε
  obtain ⟨L, hL, hlog⟩ := Complex.exists_abs_re_mul_log_sub_log_le α (α - 1 / 2) hε
  let M := L + |α.re| + π * |α.im|
  have hM : 0 ≤ M := add_nonneg (add_nonneg hL (abs_nonneg _))
    (mul_nonneg Real.pi_nonneg (abs_nonneg _))
  refine ⟨c0 * Real.exp (-M), C0 * Real.exp M,
    mul_pos hc0 (Real.exp_pos _),
    mul_le_mul hcC (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (hc0.le.trans hcC), fun z hz hza => ?_⟩
  obtain ⟨hlo, hhi⟩ := h0 (z + α) hza
  have hza0 : ε ≤ ‖z + α‖ := by
    simpa only [Nat.cast_zero, add_zero] using (hza 0).le
  let W := ((z + (α - 1 / 2)) * (Complex.log (z + α) - Complex.log z)).re -
    α.re - α.im * z.arg
  have hW : |W| ≤ M := by
    calc
      _ ≤ |((z + (α - 1 / 2)) * (Complex.log (z + α) - Complex.log z)).re - α.re| +
          |α.im * z.arg| := abs_sub _ _
      _ ≤ (L + |α.re|) + |α.im| * π := by
        rw [abs_mul]
        exact _root_.add_le_add
          ((abs_sub _ _).trans (_root_.add_le_add (hlog z hz.le hza0) le_rfl))
          (mul_le_mul_of_nonneg_left (abs_arg_le_pi z) (abs_nonneg _))
      _ = M := by dsimp only [M]; ring
  have he : ‖Complex.Gamma (z + α)‖ * Real.exp
      (-(z.re + α.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re) =
      (‖Complex.Gamma (z + α)‖ * Real.exp
        (-((z + α).re - 1 / 2) * Real.log ‖z + α‖ +
          (z + α).im * (z + α).arg + (z + α).re)) * Real.exp W := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [W]
    simp only [mul_re, add_re, sub_re, add_im, sub_im, log_re, log_im, div_re,
      div_im, re_ofNat, im_ofNat, one_re, one_im, normSq_ofNat]
    norm_num
    ring
  rw [he]
  exact ⟨mul_le_mul hlo (Real.exp_le_exp.mpr (abs_le.mp hW).1)
      (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    mul_le_mul hhi (Real.exp_le_exp.mpr (abs_le.mp hW).2)
      (Real.exp_pos _).le (hc0.le.trans hcC)⟩

/-- Kristensson, Appendix A, Lemma A.4, pp. 172–173: a Gamma ratio is comparable
in magnitude to `‖z‖^(Re α)` globally away from both families of pole discs. -/
theorem exists_norm_Gamma_add_div_Gamma_global_bounds (α : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : ℂ,
      (∀ n : ℕ, ε < ‖z + n‖) → (∀ n : ℕ, ε < ‖z + α + n‖) →
      c * ‖z‖ ^ α.re ≤ ‖Complex.Gamma (z + α) / Complex.Gamma z‖ ∧
        ‖Complex.Gamma (z + α) / Complex.Gamma z‖ ≤ C * ‖z‖ ^ α.re := by
  obtain ⟨c0, C0, hc0, hc0C, h0⟩ := exists_norm_Gamma_stirling_global_bounds' hε
  obtain ⟨cA, CA, hcA, hcAC, hA⟩ := exists_norm_Gamma_add_stirling_global_bounds α hε
  have hC0 : 0 < C0 := hc0.trans_le hc0C
  have hCA : 0 < CA := hcA.trans_le hcAC
  have hcc : cA / C0 ≤ CA / c0 := by
    exact (div_le_div_of_nonneg_right hcAC hC0.le).trans
      (div_le_div_of_nonneg_left hCA.le hc0 hc0C)
  refine ⟨cA / C0, CA / c0, div_pos hcA hC0, hcc, fun z hz hza => ?_⟩
  have hzN : ε < ‖z‖ := by simpa only [Nat.cast_zero, add_zero] using hz 0
  have hzpos : 0 < ‖z‖ := hε.trans hzN
  let E0 := -(z.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re
  let EA := -(z.re + α.re - 1 / 2) * Real.log ‖z‖ + z.im * z.arg + z.re
  let X := ‖Complex.Gamma z‖ * Real.exp E0
  let Y := ‖Complex.Gamma (z + α)‖ * Real.exp EA
  obtain ⟨hxlo, hxhi⟩ : c0 ≤ X ∧ X ≤ C0 := h0 z hz
  obtain ⟨hylo, hyhi⟩ : cA ≤ Y ∧ Y ≤ CA := hA z hzN hza
  have hX : 0 < X := hc0.trans_le hxlo
  have hY : 0 < Y := hcA.trans_le hylo
  have hG0 : ‖Complex.Gamma z‖ ≠ 0 := by
    intro h
    have he : X = 0 := by dsimp only [X]; rw [h, zero_mul]
    exact hX.ne' he
  have hexp : Real.exp E0 / Real.exp EA = ‖z‖ ^ α.re := by
    rw [← Real.exp_sub, Real.rpow_def_of_pos hzpos]
    congr 1
    dsimp only [E0, EA]
    ring
  have he : ‖Complex.Gamma (z + α) / Complex.Gamma z‖ =
      (Y / X) * ‖z‖ ^ α.re := by
    rw [← hexp, norm_div]
    dsimp only [X, Y]
    field_simp [hG0]
  have hdivlo : cA / C0 ≤ Y / X :=
    (div_le_div_iff₀ hC0 hX).mpr (mul_le_mul hylo hxhi hX.le hY.le)
  have hdivhi : Y / X ≤ CA / c0 :=
    (div_le_div_iff₀ hX hc0).mpr (mul_le_mul hyhi hxlo hc0.le hCA.le)
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hdivlo (Real.rpow_nonneg hzpos.le _),
    mul_le_mul_of_nonneg_right hdivhi (Real.rpow_nonneg hzpos.le _)⟩

/-- Kristensson, Appendix A, (A.6), p. 166: Binet's remainder as an absolutely
convergent logarithmic integral in the right half-plane. The logarithm of Gamma is
the branch real on the positive real axis. -/
theorem logGamma_stirling_remainder_eq_integral {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => z / (z ^ 2 + (t : ℂ) ^ 2) *
      (Real.log (1 / (1 - Real.exp (-2 * Real.pi * t))) : ℂ)) (Ioi 0) ∧
    TauCeti.logGamma z - (z - 1 / 2) * Complex.log z + z -
      (Real.log (2 * Real.pi) / 2 : ℝ) =
      (Real.pi : ℂ)⁻¹ * ∫ t : ℝ in Ioi 0,
        z / (z ^ 2 + (t : ℂ) ^ 2) *
          (Real.log (1 / (1 - Real.exp (-2 * Real.pi * t))) : ℂ) := by
  let g : ℝ → ℂ := fun t => ((-Real.log (1 - Real.exp (-2 * Real.pi * t)) : ℝ) : ℂ)
  let H : ℂ → ℂ := fun w => (w / Real.pi) *
    ∫ t in Ioi (0 : ℝ), g t / (w ^ 2 + (t : ℂ) ^ 2)
  have hg : IntegrableOn g (Ioi 0) := by
    simpa only [g, neg_mul] using!
      (Real.integrableOn_neg_log_one_sub_exp_neg_mul
        (by positivity : 0 < 2 * Real.pi)).ofReal (𝕜 := ℂ)
  have hgk {w : ℂ} (hw : w.re ≠ 0) :
      IntegrableOn (fun t : ℝ => g t / (w ^ 2 + (t : ℂ) ^ 2)) (Ioi 0) := by
    simpa only [IntegrableOn, smul_eq_mul, div_eq_mul_inv, mul_comm] using! hg.inv_sq_add_sq_smul hw
  have hH : DifferentiableOn ℂ H {w : ℂ | 0 < w.re} := by
    exact (differentiableOn_id.div_const (Real.pi : ℂ)).mul
      (MeasureTheory.differentiableOn_integral_div_sq_add_sq hg)
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hμ : AnalyticOnNhd ℂ binetMu {w : ℂ | 0 < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hs := mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableOn_binetMu w hs).differentiableAt
      (isOpen_slitPlane.mem_nhds hs)).differentiableWithinAt
  have hHr (x : ℝ) (hx : 0 < x) : binetMu x = H x := by
    have hr := log_Gamma_binet_log hx
    rw [log_Gamma_eq_add_binetIntegral hx] at hr
    have hb : binetIntegral x = -(x / Real.pi) * ∫ t in Ioi (0 : ℝ),
        Real.log (1 - Real.exp (-2 * Real.pi * t)) / (t ^ 2 + x ^ 2) := by
      linarith
    rw [binetMu_ofReal, binetMuReal_eq_binetIntegral hx, hb]
    dsimp only [H]
    rw [← integral_const_mul, ← integral_complex_ofReal, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [g]
    push_cast
    rw [add_comm ((x : ℂ) ^ 2) ((t : ℂ) ^ 2)]
    ring
  have hvalue : binetMu z = H z := by
    refine hμ.eqOn_of_preconnected_of_frequently_eq (hH.analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1, binetMu x = H x := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)] with x hx
      exact hHr x hx
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) :=
      continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by simpa using hx
    exact ht.frequently hev.frequently
  have hk (t : ℝ) : z * (g t / (z ^ 2 + (t : ℂ) ^ 2)) =
      z / (z ^ 2 + (t : ℂ) ^ 2) *
        (Real.log (1 / (1 - Real.exp (-2 * Real.pi * t))) : ℂ) := by
    simp only [one_div, Real.log_inv, g, ofReal_neg]
    ring
  refine ⟨IntegrableOn.congr_fun ((hgk hz.ne').const_mul z)
    (fun t _ => hk t) measurableSet_Ioi, ?_⟩
  rw [logGamma_eq_binetExponent (mem_slitPlane_iff.mpr (Or.inl hz)), binetExponent, hvalue]
  have hlog : log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
    simpa only [ofReal_mul, ofReal_ofNat] using
      (Complex.ofReal_log (by positivity : 0 ≤ 2 * Real.pi)).symm
  rw [hlog]
  have hi : (∫ t in Ioi (0 : ℝ), z / (z ^ 2 + (t : ℂ) ^ 2) *
      (Real.log (1 / (1 - Real.exp (-2 * Real.pi * t))) : ℂ)) =
      z * ∫ t in Ioi (0 : ℝ), g t / (z ^ 2 + (t : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => (hk t).symm)
  rw [hi]
  dsimp only [H]
  push_cast
  ring

end DLMF.Gamma
