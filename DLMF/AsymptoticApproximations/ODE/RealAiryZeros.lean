/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Zeros.RealAndAi
public import DLMF.AsymptoticApproximations.ODE.AiryEnvelopes
import DLMF.Airy.ModulusPhase.ReciprocalExpansionsCore
import DLMF.Airy.ModulusPhase.Representations
import DLMFMathlib.Analysis.Complex.AmplitudePhaseError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative zeros of real Airy perturbations

Only complete comparison brackets contained in the transformed interval are used.
The error controls are supplied explicitly; the variation controls in the real
turning-point theorem have exactly the required monotonicities. The Wronskian and
monotonicity of the modulus product give the derivative bound on the negative axis.
The arcsine correction then gives the unique zero and the phase displacement.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§6, (6.01)–(6.08), pp. 405–408.
-/

public noncomputable section

open DLMF.Airy Set Filter
open scoped Real Topology

namespace DLMF.AsymptoticApproximations.Real

namespace AiryEnvelope

/-- Exact normalized product of the Airy moduli at zero. -/
private theorem normalized_modulus_product_zero :
    Real.sqrt 3 * (π * airyModulus 0 * airyDerivModulus 0) = 2 := by
  have h := wronskian_airyReal 0
  rw [Airy.Real.airyAi_modulus_phase, Airy.Real.airyBi_modulus_phase,
    Airy.Real.airyAiDeriv_modulus_phase, Airy.Real.airyBiDeriv_modulus_phase,
    airyPhase_zero, airyDerivPhase_zero, show -π / 6 = -(π / 6) by ring,
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_six,
    Real.cos_pi_div_six] at h
  have hh : (π : ℝ) * (1 / π) = 1 := by field_simp [Real.pi_ne_zero]
  linear_combination 2 * π * h + 2 * hh

/-- The normalized sum of the derivative modulus and the absolute derivative of the modulus
is at most `√3` on the negative axis. Olver, Chapter 11, §6.2, p. 407. -/
private theorem pi_mul_modulus_add_abs_deriv_le {x : ℝ} (hx : x ≤ 0) :
    π * airyModulus x * (airyDerivModulus x + |deriv airyModulus x|) ≤ Real.sqrt 3 := by
  let P := π * airyModulus x * airyDerivModulus x
  let C := Airy.Real.airyAi x * Airy.Real.airyAiDeriv x +
    Airy.Real.airyBi x * Airy.Real.airyBiDeriv x
  let Q := π * |C|
  have hπ := Real.pi_pos
  have hM := airyModulus_pos x
  have hN := airyDerivModulus_pos x
  have h3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPbound : Real.sqrt 3 * P ≤ 2 := by
    have H := monotone_airy_modulus_product.monotoneOn hx (mem_Iic.mpr le_rfl) hx
    calc
      _ = (Real.sqrt 3 * π) * (airyModulus x * airyDerivModulus x) := by dsimp [P]; ring
      _ ≤ (Real.sqrt 3 * π) * (airyModulus 0 * airyDerivModulus 0) := by gcongr
      _ = _ := by linear_combination normalized_modulus_product_zero
  have hL : P ^ 2 = Q ^ 2 + 1 := by
    dsimp only [P, Q]
    rw [mul_pow, mul_pow, mul_pow, sq_abs, airyModulus_sq, airyDerivModulus_sq]
    have he := airy_lagrange x
    dsimp only [C]
    linear_combination he
  have hQbound : Real.sqrt 3 * Q ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg h3.le hQ) zero_le_one).1
    have H := pow_le_pow_left₀ (mul_nonneg h3.le hP) hPbound 2
    rw [mul_pow, hs, hL] at H
    rw [mul_pow, hs]
    nlinarith
  have H : P + Q ≤ Real.sqrt 3 := by
    apply (mul_le_mul_iff_right₀ h3).1
    nlinarith only [hPbound, hQbound, hs]
  rw [(hasDerivAt_airyModulus x).deriv, abs_div, abs_of_pos hM, mul_add]
  change P + (π * airyModulus x * (|C| / airyModulus x)) ≤ Real.sqrt 3
  convert H using 1
  dsimp only [Q]
  field_simp [hM.ne']

/-- The error in the value normalized by the Airy modulus. -/
private def relativeAiryError (W C : ℝ → ℝ) (v x : ℝ) : ℝ :=
  (W x - C (v * x)) / airyModulus (v * x)

/-- Derivative formula for the Airy error relative to its modulus. -/
private theorem hasDerivAt_relativeAiryError {W C : ℝ → ℝ} {v x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hC : DifferentiableAt ℝ C (v * x)) :
    HasDerivAt (relativeAiryError W C v)
      (((deriv W x - v * deriv C (v * x)) * airyModulus (v * x) -
        (W x - C (v * x)) * (v * deriv airyModulus (v * x))) / airyModulus (v * x) ^ 2) x := by
  have hlin := (hasDerivAt_id x).const_mul v
  have hmod := (hasDerivAt_airyModulus (v * x)).comp x hlin
  have hcomp := hC.hasDerivAt.comp x hlin
  have H := (hW.hasDerivAt.sub hcomp).div hmod (airyModulus_pos _).ne'
  apply H.congr_deriv
  rw [← (hasDerivAt_airyModulus (v * x)).deriv]
  simp only [Function.comp_apply, Pi.sub_apply, mul_one]
  ring

/-- Bound for the derivative of the relative Airy error. -/
private theorem abs_deriv_relativeAiryError_le {W C : ℝ → ℝ} {v x σ : ℝ}
    (hv : 0 < v) (hx : v * x ≤ 0) (hσ : 0 ≤ σ)
    (hW : DifferentiableAt ℝ W x) (hC : DifferentiableAt ℝ C (v * x))
    (h0 : |W x - C (v * x)| ≤ airyModulus (v * x) * σ)
    (h1 : |deriv W x - v * deriv C (v * x)| ≤ v * airyDerivModulus (v * x) * σ) :
    |deriv (relativeAiryError W C v) x| ≤
      v * (Real.sqrt 3 * σ) / (π * airyModulus (v * x) ^ 2) := by
  set z := v * x with hz
  set M := airyModulus z with hM
  set N := airyDerivModulus z with hN
  have hm := airyModulus_pos z
  have hn := airyDerivModulus_pos z
  have hπ := Real.pi_pos
  rw [(hasDerivAt_relativeAiryError hW hC).deriv, abs_div, abs_of_nonneg (sq_nonneg M)]
  apply le_trans (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg M))
  rw [abs_mul, abs_mul, abs_of_pos hm, abs_mul, abs_of_pos hv]
  have he : |deriv W x - v * deriv C z| * M + |W x - C z| * (v * |deriv airyModulus z|) ≤
      (v * N * σ) * M + (M * σ) * (v * |deriv airyModulus z|) := by
    gcongr
  refine (div_le_div_of_nonneg_right he (sq_nonneg M)).trans ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos hm) (mul_pos hπ (sq_pos_of_pos hm))]
  have hbd := pi_mul_modulus_add_abs_deriv_le hx
  have H := mul_le_mul_of_nonneg_right hbd (mul_nonneg (mul_nonneg hv.le hσ) (sq_nonneg M))
  convert H using 1 <;> ring

/-- Bound for the Airy error after division by the modulus. -/
private theorem abs_relativeAiryError_le {W C : ℝ → ℝ} {v x σ : ℝ}
    (h : |W x - C (v * x)| ≤ airyModulus (v * x) * σ) : |relativeAiryError W C v x| ≤ σ := by
  have hm := airyModulus_pos (v * x)
  rw [relativeAiryError, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm σ]
  exact h

/-- The angular error from the perturbation, with the sign suitable for its phase bracket. -/
private def phaseCorrectedError (W C : ℝ → ℝ) (v s x : ℝ) : ℝ :=
  Real.arcsin (s * relativeAiryError W C v x)

/-- Absolute bound for the phase correction. -/
private theorem abs_phaseCorrectedError_le {W C : ℝ → ℝ} {v s x σ : ℝ}
    (hs : |s| = 1) (hσ : σ < 1 / 2) (h0 : |W x - C (v * x)| ≤ airyModulus (v * x) * σ) :
    |phaseCorrectedError W C v s x| < π / 6 ∧
      |phaseCorrectedError W C v s x| ≤ π / 3 * σ := by
  have hu := abs_relativeAiryError_le h0
  have h : |s * relativeAiryError W C v x| ≤ σ := by simpa only [abs_mul, hs, one_mul] using hu
  have H := (Real.abs_arcsin_le_pi_div_three_mul (h.trans hσ.le)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  refine ⟨H.trans_lt ?_, H⟩
  calc
    _ < π / 3 * (1 / 2) := mul_lt_mul_of_pos_left hσ (by positivity)
    _ = _ := by ring

/-- Derivative formula for the phase correction. -/
private theorem hasDerivAt_phaseCorrectedError {W C : ℝ → ℝ} {v s x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hC : DifferentiableAt ℝ C (v * x))
    (hs : |s * relativeAiryError W C v x| < 1 / 2) :
    HasDerivAt (phaseCorrectedError W C v s)
      (s * deriv (relativeAiryError W C v) x /
        Real.sqrt (1 - (s * relativeAiryError W C v x) ^ 2)) x := by
  have hs' := abs_lt.mp hs
  have hδ := (hasDerivAt_relativeAiryError hW hC).differentiableAt.hasDerivAt.const_mul s
  have has := (Real.hasDerivAt_arcsin (by linarith [hs'.1]) (by linarith [hs'.2])).comp x hδ
  exact has.congr_deriv (by ring)

/-- Strict upper estimate on the absolute derivative of the correction. -/
private theorem abs_phaseCorrectedError_deriv_lt {W C : ℝ → ℝ} {v s x σ : ℝ}
    (hv : 0 < v) (hx : v * x ≤ 0) (hs : |s| = 1) (hσ : 0 ≤ σ) (hσ' : σ < 1 / 2)
    (hW : DifferentiableAt ℝ W x) (hC : DifferentiableAt ℝ C (v * x))
    (h0 : |W x - C (v * x)| ≤ airyModulus (v * x) * σ)
    (h1 : |deriv W x - v * deriv C (v * x)| ≤ v * airyDerivModulus (v * x) * σ) :
    |deriv (phaseCorrectedError W C v s) x| < v / (π * airyModulus (v * x) ^ 2) := by
  have H := abs_relativeAiryError_le h0
  have h : |s * relativeAiryError W C v x| < 1 / 2 := by
    rw [abs_mul, hs, one_mul]
    exact H.trans_lt hσ'
  have hp := Real.pi_pos
  have hm := airyModulus_pos (v * x)
  have hbd := abs_deriv_relativeAiryError_le hv hx hσ hW hC h0 h1
  let q := s * relativeAiryError W C v x
  have hq : q ^ 2 < 1 / 4 := by
    have H := (sq_lt_sq₀ (abs_nonneg q) (by norm_num)).2 h
    rw [sq_abs] at H
    nlinarith only [H]
  have hsq : 0 < 1 - q ^ 2 := by linarith
  have hsqrt := Real.sqrt_pos.mpr hsq
  have hcomp : Real.sqrt 3 * σ < Real.sqrt (1 - q ^ 2) := by
    have h3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
    refine (mul_lt_mul_of_pos_left hσ' h3).trans ?_
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hsq.le]
    nlinarith only [hq]
  rw [(hasDerivAt_phaseCorrectedError hW hC h).deriv, abs_div, abs_mul, hs, one_mul,
    abs_of_pos hsqrt, div_lt_iff₀ hsqrt]
  refine hbd.trans_lt ?_
  rw [div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcomp hv) (mul_pos hp (sq_pos_of_pos hm))

/-- Phase derivative after dilation of the Airy argument. -/
private theorem hasDerivAt_scaled_airyPhase (v x : ℝ) :
    HasDerivAt (fun t => airyPhase (v * t)) (-v / (π * airyModulus (v * x) ^ 2)) x := by
  apply ((hasDerivAt_airyPhase (v * x)).comp x ((hasDerivAt_id x).const_mul v)).congr_deriv
  ring

/-- The phase equation equivalent to a zero inside one Airy phase bracket. -/
private def phaseComparison (W C : ℝ → ℝ) (v s center x : ℝ) : ℝ :=
  airyPhase (v * x) - center - phaseCorrectedError W C v s x

/-- Equivalence between solution zeros and corrected phase zeros within a bracket. -/
private theorem zero_iff_phaseComparison_zero {W C : ℝ → ℝ} {v s center x σ : ℝ}
    (hs : |s| = 1) (hσ : σ < 1 / 2) (h0 : |W x - C (v * x)| ≤ airyModulus (v * x) * σ)
    (hphase : airyPhase (v * x) - center ∈ Icc (-(π / 2)) (π / 2))
    (hC : C (v * x) / airyModulus (v * x) = -s * Real.sin (airyPhase (v * x) - center)) :
    W x = 0 ↔ phaseComparison W C v s center x = 0 := by
  have hm := airyModulus_pos (v * x)
  have hs₀ : s ≠ 0 := by intro h; rw [h, abs_zero] at hs; norm_num at hs
  have hs₂ : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have he : W x / airyModulus (v * x) =
      C (v * x) / airyModulus (v * x) + relativeAiryError W C v x := by
    rw [relativeAiryError]
    ring
  have hform : s * (W x / airyModulus (v * x)) =
      s * relativeAiryError W C v x - Real.sin (airyPhase (v * x) - center) := by
    rw [he, hC]
    linear_combination -Real.sin (airyPhase (v * x) - center) * hs₂
  have hδ : |s * relativeAiryError W C v x| < 1 / 2 := by
    rw [abs_mul, hs, one_mul]
    exact (abs_relativeAiryError_le h0).trans_lt hσ
  calc
    _ ↔ s * (W x / airyModulus (v * x)) = 0 := by simp [hs₀, hm.ne']
    _ ↔ Real.sin (airyPhase (v * x) - center) = s * relativeAiryError W C v x := by
      rw [hform, sub_eq_zero, eq_comm]
    _ ↔ _ := by
      rw [phaseComparison, phaseCorrectedError, sub_eq_zero]
      constructor
      · intro H
        have H' := congrArg Real.arcsin H
        rwa [Real.arcsin_sin' hphase] at H'
      · intro H
        have H' := congrArg Real.sin H
        obtain ⟨hl, hr⟩ := abs_lt.mp hδ
        rwa [Real.sin_arcsin (by linarith) (by linarith)] at H'

/-- Strict decrease of the corrected phase on a comparison interval. -/
private theorem phaseComparison_strictAnti {W C σ : ℝ → ℝ} {v s center l r : ℝ}
    (hv : 0 < v) (hr : v * r ≤ 0) (hs : |s| = 1)
    (hW : ∀ t ∈ Icc l r, DifferentiableAt ℝ W t)
    (hC : ∀ t ∈ Icc l r, DifferentiableAt ℝ C (v * t))
    (hdata : ∀ t ∈ Icc l r, 0 ≤ σ t ∧ σ t < 1 / 2 ∧
      |W t - C (v * t)| ≤ airyModulus (v * t) * σ t ∧
      |deriv W t - v * deriv C (v * t)| ≤ v * airyDerivModulus (v * t) * σ t) :
    ContinuousOn (phaseComparison W C v s center) (Icc l r) ∧
      StrictAntiOn (phaseComparison W C v s center) (Icc l r) := by
  let F := phaseComparison W C v s center
  have hd {t : ℝ} (ht : t ∈ Icc l r) :
      HasDerivAt F (-v / (π * airyModulus (v * t) ^ 2) -
        deriv (phaseCorrectedError W C v s) t) t := by
    have H : |s * relativeAiryError W C v t| < 1 / 2 := by
      rw [abs_mul, hs, one_mul]
      exact (abs_relativeAiryError_le (hdata t ht).2.2.1).trans_lt (hdata t ht).2.1
    have hd := hasDerivAt_phaseCorrectedError (hW t ht) (hC t ht) H
    exact ((hasDerivAt_scaled_airyPhase v t).sub_const center).sub hd.differentiableAt.hasDerivAt
  have hc : ContinuousOn F (Icc l r) :=
    fun _ ht => (hd ht).continuousAt.continuousWithinAt
  refine ⟨hc, strictAntiOn_of_deriv_neg (convex_Icc _ _) hc ?_⟩
  intro t ht
  rw [interior_Icc] at ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hσ, hσ', h0, h1⟩ := hdata t ht'
  have hneg : v * t ≤ 0 := (mul_le_mul_of_nonneg_left ht.2.le hv.le).trans hr
  have H := abs_phaseCorrectedError_deriv_lt hv hneg hs hσ hσ' (hW t ht') (hC t ht') h0 h1
  rw [(hd ht').deriv, neg_div]
  have h := (abs_lt.mp H).1
  linarith

/-- Existence and uniqueness of a solution zero by phase comparison. -/
private theorem existsUnique_zero_of_phaseComparison {W C σ : ℝ → ℝ} {v s center l r : ℝ}
    (hv : 0 < v) (hlr : l < r) (hr : v * r ≤ 0) (hs : |s| = 1)
    (hW : ∀ t ∈ Icc l r, DifferentiableAt ℝ W t)
    (hC : ∀ t ∈ Icc l r, DifferentiableAt ℝ C (v * t))
    (hdata : ∀ t ∈ Icc l r, 0 ≤ σ t ∧ σ t < 1 / 2 ∧
      |W t - C (v * t)| ≤ airyModulus (v * t) * σ t ∧
      |deriv W t - v * deriv C (v * t)| ≤ v * airyDerivModulus (v * t) * σ t)
    (hphase : ∀ t ∈ Icc l r, airyPhase (v * t) - center ∈ Icc (-(π / 2)) (π / 2))
    (hleft : π / 6 < airyPhase (v * l) - center) (hright : airyPhase (v * r) - center < -(π / 6))
    (hCphase : ∀ t ∈ Icc l r, C (v * t) / airyModulus (v * t) =
      -s * Real.sin (airyPhase (v * t) - center)) :
    (∃! x, x ∈ Ioo l r ∧ W x = 0) ∧
      ∀ x ∈ Ioo l r, W x = 0 → |airyPhase (v * x) - center| ≤ π / 3 * σ x := by
  let F := phaseComparison W C v s center
  obtain ⟨hc, hmono⟩ := phaseComparison_strictAnti (center := center) hv hr hs hW hC hdata
  have hroot {t : ℝ} (ht : t ∈ Icc l r) : W t = 0 ↔ F t = 0 :=
    zero_iff_phaseComparison_zero hs (hdata t ht).2.1 (hdata t ht).2.2.1
      (hphase t ht) (hCphase t ht)
  have hl' : 0 < F l := by
    have ht := left_mem_Icc.mpr hlr.le
    have H := (abs_phaseCorrectedError_le hs (hdata l ht).2.1 (hdata l ht).2.2.1).1
    dsimp only [F, phaseComparison]
    linarith [(abs_lt.mp H).2]
  have hr' : F r < 0 := by
    have ht := right_mem_Icc.mpr hlr.le
    have H := (abs_phaseCorrectedError_le hs (hdata r ht).2.1 (hdata r ht).2.2.1).1
    dsimp only [F, phaseComparison]
    linarith [(abs_lt.mp H).1]
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc' hlr.le hc (show 0 ∈ Icc (F r) (F l) from
    ⟨hr'.le, hl'.le⟩)
  have hx' : x ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hl'.ne' (h ▸ hFx)),
      lt_of_le_of_ne hx.2 (fun h => hr'.ne (h ▸ hFx))⟩
  refine ⟨⟨x, ⟨hx', (hroot hx).2 hFx⟩, ?_⟩, ?_⟩
  · intro y hy
    have hy' := Ioo_subset_Icc_self hy.1
    exact hmono.injOn hy' hx (((hroot hy').1 hy.2).trans hFx.symm)
  · intro t ht hzero
    have ht' := Ioo_subset_Icc_self ht
    have H := (hroot ht').1 hzero
    have he : airyPhase (v * t) - center = phaseCorrectedError W C v s t := sub_eq_zero.mp H
    rw [he]
    exact (abs_phaseCorrectedError_le hs (hdata t ht').2.1 (hdata t ht').2.2.1).2

/-- Control the argument displacement by the Airy phase difference. -/
private theorem abs_sub_le_airyPhase_gap {x y r : ℝ} (hx : x ≤ r) (hy : y ≤ r) (hr : r ≤ 0) :
    |x - y| ≤ (π * airyModulus r ^ 2) * |airyPhase x - airyPhase y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (airyPhase x) (airyPhase y)]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.lt_or_eq with hxy | rfl
  · obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope airyPhase hxy continuous_airyPhase.continuousOn
      (fun z _ => (hasDerivAt_airyPhase z).differentiableAt.differentiableWithinAt)
    have htlt := ht.2.le.trans hy
    have H := monotone_airy_phase_deriv.monotoneOn (htlt.trans hr) hr htlt
    rw [ht', deriv_airyPhase] at H
    have hp : 0 < π * airyModulus r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (airyModulus_pos r))
    have hd := sub_pos.mpr hxy
    rw [div_le_iff₀ hd] at H
    have H' := mul_le_mul_of_nonneg_right H hp.le
    rw [show -(1 / (π * airyModulus r ^ 2)) * (y - x) * (π * airyModulus r ^ 2) =
        -(y - x) by field_simp [Real.pi_ne_zero, (airyModulus_pos r).ne']] at H'
    have hgap := monotone_airy_phase.antitoneOn (hx.trans hr) (hy.trans hr) hxy.le
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le), abs_of_nonneg (sub_nonneg.mpr hgap)]
    nlinarith only [H']
  · simp

/-- Place the Airy phase in the comparison bracket. -/
private theorem airyPhase_mem_comparison_bracket {v l r center : ℝ} (hv : 0 < v)
    (hr : v * r ≤ 0) (hleft : airyPhase (v * l) - center ≤ π / 2)
    (hright : -(π / 2) ≤ airyPhase (v * r) - center) :
    ∀ x ∈ Icc l r, airyPhase (v * x) - center ∈ Icc (-(π / 2)) (π / 2) := by
  intro x hx
  have h₁ := mul_le_mul_of_nonneg_left hx.1 hv.le
  have h₂ := mul_le_mul_of_nonneg_left hx.2 hv.le
  have hxn := h₂.trans hr
  exact ⟨hright.trans (sub_le_sub_right (monotone_airy_phase.antitoneOn hxn hr h₂) _),
    (sub_le_sub_right (monotone_airy_phase.antitoneOn (h₁.trans hxn) hxn h₁) _).trans hleft⟩

/-- Bound the displacement of a zero from its model location. -/
private theorem abs_zero_displacement_le {v x r center ζ σ : ℝ} (hv : 0 < v)
    (hx : x ≤ r) (hζ : ζ ≤ v * r) (hn : v * r ≤ 0) (hphase : airyPhase ζ = center)
    (hgap : |airyPhase (v * x) - center| ≤ π / 3 * σ) :
    |v * x - ζ| ≤ π ^ 2 / 3 * airyModulus (v * r) ^ 2 * σ := by
  have H := abs_sub_le_airyPhase_gap (mul_le_mul_of_nonneg_left hx hv.le) hζ hn
  rw [hphase] at H
  exact H.trans ((mul_le_mul_of_nonneg_left hgap (by positivity)).trans_eq (by ring))

/-- Formula for the Airy modulus on the oscillatory side of the transition. -/
private theorem modulus_of_le_transition {z : ℝ} (hz : z ≤ airyEnvCrit) :
    modulus z = airyModulus z ∧ derivativeModulus z = airyDerivModulus z := by
  simp [modulus_def, derivativeModulus_def, weight_of_le hz, airyModulus, airyDerivModulus]

/-- Value of the unadjusted phase at the transition. -/
private theorem rawPhase_at_transition : airyPhase airyEnvCrit = π / 4 :=
  transition_phase_and_signs.1

/-- Phase formula beyond the transition. -/
private theorem phase_of_transition_le {z : ℝ} (hz : airyEnvCrit ≤ z) :
    phase z = π / 4 := by
  rcases hz.eq_or_lt with rfl | hz
  · exact phase_properties.2.2.1
  · rw [phase_def, ite_eq_right hz.not_ge]

/-- Airy phase at a zero of Ai. -/
private theorem phase_airyAiZero {n : ℕ} (hn : 1 ≤ n) :
    airyPhase (airyAiZero n) = (n : ℝ) * π := by
  simpa only [airyAiZero, zero_add] using (phaseZeroData_airyAi.spec hn).2.2.2

/-- Airy phase at a zero of Bi. -/
private theorem phase_airyBiZero {n : ℕ} (hn : 1 ≤ n) :
    airyPhase (airyBiZero n) = (n : ℝ) * π - π / 2 := by
  have h := (phaseZeroData_airyBi.spec hn).2.2.2
  rw [← airyBiZero] at h
  linarith

/-- Recover the ordering of arguments from strict phase inequality. -/
private theorem lt_of_airyPhase_lt {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (h : airyPhase y < airyPhase x) : x < y := by
  by_contra! hxy
  exact (monotone_airy_phase.antitoneOn hy hx hxy).not_gt h

/-- Zeros of Ai lie below the transition. -/
private theorem airyAiZero_lt_transition {n : ℕ} (hn : 1 ≤ n) :
    airyAiZero n < airyEnvCrit := by
  apply lt_of_airyPhase_lt (airyAiZero_spec hn).1.le transition_properties.1.le
  rw [rawPhase_at_transition, phase_airyAiZero hn]
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

/-- Zeros of Bi lie below the transition. -/
private theorem airyBiZero_lt_transition {n : ℕ} (hn : 1 ≤ n) :
    airyBiZero n < airyEnvCrit := by
  apply lt_of_airyPhase_lt (airyBiZero_spec hn).1.le transition_properties.1.le
  rw [rawPhase_at_transition, phase_airyBiZero hn]
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

/-- The square root of two divided by two is at least one half. -/
private theorem half_le_sqrt_two_div_two : (1 : ℝ) / 2 ≤ Real.sqrt 2 / 2 := by
  have h : (1 : ℝ) ≤ Real.sqrt 2 := by
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    rw [← pow_two, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- Exclude zeros by comparing with Bi under an envelope error bound. -/
private theorem bi_ne_zero_of_envelope_error {z w σ : ℝ} (hz : airyEnvCrit ≤ z) (hσ : σ < 1 / 2)
    (h : |w - Airy.Real.airyBi z| ≤ weight z * modulus z * σ) : w ≠ 0 := by
  have hM := (modulus_properties.2.2 z).1
  have hE := zero_lt_one.trans_le (weight_properties.2.2 z)
  have H := (phase_representations z).2.1
  rw [phase_of_transition_le hz, Real.cos_pi_div_four] at H
  have he : Airy.Real.airyBi z = weight z * modulus z * (Real.sqrt 2 / 2) := by
    have H' := (div_eq_iff hE.ne').1 H
    linear_combination H'
  intro hw
  rw [hw, zero_sub, abs_neg, he, abs_of_nonneg (by positivity)] at h
  have h' := (mul_le_mul_iff_right₀ (mul_pos hE hM)).1 h
  exact (h'.trans_lt hσ).not_ge half_le_sqrt_two_div_two

/-- Exclude zeros by comparing with Ai under an envelope error bound. -/
private theorem ai_ne_zero_of_envelope_error {z w σ : ℝ} (hz : airyBiZero 1 ≤ z) (hσ : σ < 1 / 2)
    (h : |w - Airy.Real.airyAi z| ≤ (weight z)⁻¹ * modulus z * σ) : w ≠ 0 := by
  have hπ := Real.pi_pos
  have hp : phase z ∈ Icc (π / 4) (π / 2) := by
    by_cases hn : airyEnvCrit ≤ z
    · rw [phase_of_transition_le hn]
      exact ⟨le_rfl, by linarith⟩
    · have hzz : z ≤ airyEnvCrit := le_of_not_ge hn
      have hz0 := hzz.trans transition_properties.1.le
      rw [phase_def, ite_eq_left hzz]
      have hB := monotone_airy_phase.antitoneOn (airyBiZero_spec le_rfl).1.le hz0 hz
      have hC := monotone_airy_phase.antitoneOn hz0 transition_properties.1.le hzz
      rw [phase_airyBiZero (by norm_num)] at hB
      rw [rawPhase_at_transition] at hC
      exact ⟨hC, by simpa only [Nat.cast_one, one_mul, sub_half] using hB⟩
  have hM := (modulus_properties.2.2 z).1
  have hE := zero_lt_one.trans_le (weight_properties.2.2 z)
  have hp' : Real.sqrt 2 / 2 ≤ Real.sin (phase z) := by
    rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [hp.1], hp.2⟩ hp.1
  have hhalf := half_le_sqrt_two_div_two.trans hp'
  have H := (phase_representations z).1
  have he : Airy.Real.airyAi z = (weight z)⁻¹ * modulus z * Real.sin (phase z) := by
    apply (mul_left_cancel₀ hE.ne')
    rw [H]
    field_simp [hE.ne']
  intro hw
  rw [hw, zero_sub, abs_neg, he,
    abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hE.le) hM.le) (by linarith))] at h
  have h' := (mul_le_mul_iff_right₀ (mul_pos (inv_pos.mpr hE) hM)).1 h
  exact (h'.trans_lt hσ).not_ge hhalf

/-- Unique zero in a bracket with an explicit displacement bound. -/
private theorem existsUnique_zero_with_displacement {W C σ : ℝ → ℝ} {v s center l r ζ σbound : ℝ}
    (hv : 0 < v) (hlr : l < r) (hr : v * r ≤ airyEnvCrit) (hs : |s| = 1)
    (hζ : ζ ≤ v * r) (hcenter : airyPhase ζ = center)
    (hW : ∀ t ∈ Icc l r, DifferentiableAt ℝ W t)
    (hC : ∀ t ∈ Icc l r, DifferentiableAt ℝ C (v * t))
    (hdata : ∀ t ∈ Icc l r, 0 ≤ σ t ∧ σ t < 1 / 2 ∧
      |W t - C (v * t)| ≤ airyModulus (v * t) * σ t ∧
      |deriv W t - v * deriv C (v * t)| ≤ v * airyDerivModulus (v * t) * σ t)
    (hleft : airyPhase (v * l) - center = π / 2)
    (hright : airyPhase (v * r) - center ∈ Ico (-(π / 2)) (-(π / 6)))
    (hCphase : ∀ t ∈ Icc l r, C (v * t) / airyModulus (v * t) =
      -s * Real.sin (airyPhase (v * t) - center))
    (hσbound : ∀ t ∈ Icc l r, σ t ≤ σbound) :
    (∃! x, x ∈ Ioo l r ∧ W x = 0) ∧
      ∀ x ∈ Ioo l r, W x = 0 →
        |v * x - ζ| ≤ π ^ 2 / 3 * modulus (v * r) ^ 2 * σbound := by
  have hr' := hr.trans transition_properties.1.le
  have hphase := airyPhase_mem_comparison_bracket hv hr' hleft.le hright.1
  have hl' : π / 6 < airyPhase (v * l) - center := by rw [hleft]; linarith [Real.pi_pos]
  obtain ⟨hex, hgap⟩ := existsUnique_zero_of_phaseComparison hv hlr hr' hs hW hC hdata hphase
    hl' hright.2 hCphase
  refine ⟨hex, fun t ht hzero => ?_⟩
  rw [(modulus_of_le_transition hr).1]
  exact (abs_zero_displacement_le hv ht.2.le hζ hr' hcenter (hgap t ht hzero)).trans
    (mul_le_mul_of_nonneg_left (hσbound t (Ioo_subset_Icc_self ht)) (by positivity))

/-- Absolute value of the alternating sign factor. -/
private theorem neg_pow_neg_one_abs (n : ℕ) : |-((-1 : ℝ) ^ n)| = 1 := by
  simp [abs_pow]

/-- The square of an alternating sign is one. -/
private theorem neg_one_pow_sq (n : ℕ) : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
  rw [← pow_mul, mul_comm n, pow_mul]
  simp

/-- Signed sine representation of Bi relative to its zero phase. -/
private theorem bi_phase_signed_sin (z : ℝ) (n : ℕ) :
    Airy.Real.airyBi z / airyModulus z =
      -(-((-1 : ℝ) ^ n)) * Real.sin (airyPhase z - ((n : ℝ) * π - π / 2)) := by
  rw [Airy.Real.airyBi_modulus_phase, mul_div_cancel_left₀ _ (airyModulus_pos z).ne',
    show airyPhase z - ((n : ℝ) * π - π / 2) = airyPhase z + π / 2 - (n : ℝ) * π by ring,
    Real.sin_sub_nat_mul_pi, Real.sin_add_pi_div_two, neg_neg, ← mul_assoc, ← sq, neg_one_pow_sq,
    one_mul]

/-- Signed sine representation of Ai relative to its zero phase. -/
private theorem ai_phase_signed_sin (z : ℝ) (n : ℕ) :
    Airy.Real.airyAi z / airyModulus z = -(-((-1 : ℝ) ^ n)) *
      Real.sin (airyPhase z - (n : ℝ) * π) := by
  rw [Airy.Real.airyAi_modulus_phase, mul_div_cancel_left₀ _ (airyModulus_pos z).ne',
    Real.sin_sub_nat_mul_pi, neg_neg, ← mul_assoc, ← sq, neg_one_pow_sq, one_mul]

/-- Geometry of the phase bracket around a Bi zero. -/
private theorem bi_comparison_bracket_geometry {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) :
    let l := airyAiZero n / v
    let r := (if n = 1 then airyEnvCrit else airyAiZero (n - 1)) / v
    let center := (n : ℝ) * π - π / 2
    l < r ∧ v * r ≤ airyEnvCrit ∧ airyBiZero n ≤ v * r ∧
      airyPhase (airyBiZero n) = center ∧ airyPhase (v * l) - center = π / 2 ∧
      airyPhase (v * r) - center ∈ Ico (-(π / 2)) (-(π / 6)) := by
  intro l r center
  have hl : v * l = airyAiZero n := by
    dsimp only [l]
    rw [mul_div_cancel₀ _ hv.ne']
  have hr : v * r = if n = 1 then airyEnvCrit else airyAiZero (n - 1) := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ hv.ne']
  have hζ : airyPhase (airyBiZero n) = center := phase_airyBiZero hn
  have hleft : airyPhase (v * l) - center = π / 2 := by
    rw [hl, phase_airyAiZero hn]
    dsimp only [center]
    ring
  have hrCrit : v * r ≤ airyEnvCrit := by
    rw [hr]
    split
    · exact le_rfl
    · exact (airyAiZero_lt_transition (by omega)).le
  have hright : airyPhase (v * r) - center ∈ Ico (-(π / 2)) (-(π / 6)) := by
    rw [hr]
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1, rawPhase_at_transition]
      dsimp only [center]
      rw [hn1, Nat.cast_one, one_mul]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [ite_eq_right hn1, phase_airyAiZero (by omega), Nat.cast_sub hn, Nat.cast_one]
      dsimp only [center]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hr0 := hrCrit.trans transition_properties.1.le
  have hl0 : v * l ≤ 0 := by rw [hl]; exact (airyAiZero_spec hn).1.le
  refine ⟨(mul_lt_mul_iff_right₀ hv).1 (lt_of_airyPhase_lt hl0 hr0 ?_),
    hrCrit, ?_, hζ, hleft, hright⟩
  · linarith only [hleft, hright.2, Real.pi_pos]
  · apply (lt_of_airyPhase_lt (airyBiZero_spec hn).1.le hr0 ?_).le
    linarith only [hζ, hright.2, Real.pi_pos]

/-- Geometry of the phase bracket around an Ai zero. -/
private theorem ai_comparison_bracket_geometry {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) :
    let l := airyBiZero (n + 1) / v
    let r := airyBiZero n / v
    let center := (n : ℝ) * π
    l < r ∧ v * r ≤ airyEnvCrit ∧ airyAiZero n ≤ v * r ∧
      airyPhase (airyAiZero n) = center ∧ airyPhase (v * l) - center = π / 2 ∧
      airyPhase (v * r) - center ∈ Ico (-(π / 2)) (-(π / 6)) := by
  intro l r center
  have hl : v * l = airyBiZero (n + 1) := by
    dsimp only [l]
    rw [mul_div_cancel₀ _ hv.ne']
  have hr : v * r = airyBiZero n := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ hv.ne']
  have hn' : 1 ≤ n + 1 := by omega
  have hrCrit : v * r ≤ airyEnvCrit := by rw [hr]; exact (airyBiZero_lt_transition hn).le
  have hleft : airyPhase (v * l) - center = π / 2 := by
    rw [hl, phase_airyBiZero hn', Nat.cast_add, Nat.cast_one]
    dsimp only [center]
    ring
  have hright : airyPhase (v * r) - center = -(π / 2) := by
    rw [hr, phase_airyBiZero hn]
    dsimp only [center]
    ring
  have hl0 : v * l ≤ 0 := by rw [hl]; exact (airyBiZero_spec hn').1.le
  have hr0 : v * r ≤ 0 := hrCrit.trans transition_properties.1.le
  refine ⟨(mul_lt_mul_iff_right₀ hv).1 (lt_of_airyPhase_lt hl0 hr0 ?_), hrCrit, ?_,
    phase_airyAiZero hn, hleft, ⟨hright.ge, by rw [hright]; linarith [Real.pi_pos]⟩⟩
  · linarith only [hleft, hright, Real.pi_pos]
  · apply (lt_of_airyPhase_lt (airyAiZero_spec hn).1.le hr0 ?_).le
    have H : airyPhase (airyAiZero n) = center := phase_airyAiZero hn
    linarith only [H, hright, Real.pi_pos]


/-- Select Bi at index zero and Ai at index one. -/
private def comparisonComponent (k : Fin 2) : ℝ → ℝ :=
  if k = 0 then DLMF.Airy.Real.airyBi else DLMF.Airy.Real.airyAi

/-- Derivative of the selected Airy component. -/
private theorem hasDerivAt_comparisonComponent (k : Fin 2) (z : ℝ) :
    HasDerivAt (comparisonComponent k)
      ((if k = 0 then DLMF.Airy.Real.airyBiDeriv else DLMF.Airy.Real.airyAiDeriv) z) z := by
  by_cases hk : k = 0
  · simpa only [comparisonComponent, ite_eq_left hk] using Airy.Real.hasDerivAt_airyBi z
  · simpa only [comparisonComponent, ite_eq_right hk] using Airy.Real.hasDerivAt_airyAi z

end AiryEnvelope

open AiryEnvelope

-- The error envelopes alone give the comparison, with the turning-point hypotheses retained.
set_option linter.unusedVariables false in
/-- Airy error controls smaller than one half give zero-free regions, exactly
one zero in each complete comparison bracket, and the explicit source displacement
bounds. Index zero denotes the `Bi` approximation, index one the `Ai` approximation.
Olver, Chapter 11, §6, pp. 405–408. -/
theorem airy_perturbation_zeros_and_displacement
    {a b : EReal} (ha : a < 0) (hb : 0 < b) {u : ℝ} (hu : 0 < u)
    {ψ : ℝ → ℝ} {W σ : Fin 2 → ℝ → ℝ}
    (hψ : ContinuousOn ψ {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hW : ∀ k, ContDiffOn ℝ 2 (W k) {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hODE : ∀ (k : Fin 2) (x : ℝ), a < (x : EReal) → (x : EReal) < b →
      deriv (deriv (W k)) x = (u ^ 2 * x + ψ x) * W k x)
    (hsmall : ∀ (k : Fin 2) (x : ℝ), a < (x : EReal) → (x : EReal) < b →
      0 ≤ σ k x ∧ σ k x < 1 / 2)
    (hmonotone : MonotoneOn (σ 0) {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hantitone : AntitoneOn (σ 1) {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (herror : ∀ (k : Fin 2) (x : ℝ), a < (x : EReal) → (x : EReal) < b →
      let v := u ^ (2 / 3 : ℝ)
      let C := if k = 0 then DLMF.Airy.Real.airyBi else DLMF.Airy.Real.airyAi
      let Cderiv := if k = 0 then DLMF.Airy.Real.airyBiDeriv
        else DLMF.Airy.Real.airyAiDeriv
      let E := if k = 0 then AiryEnvelope.weight (v * x) else
        (AiryEnvelope.weight (v * x))⁻¹
      |W k x - C (v * x)| ≤ E * AiryEnvelope.modulus (v * x) * σ k x ∧
      |deriv (W k) x - v * Cderiv (v * x)| ≤
        v * E * AiryEnvelope.derivativeModulus (v * x) * σ k x) :
    let v := u ^ (2 / 3 : ℝ)
    let D := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}
    (∀ x ∈ D, airyEnvCrit / v ≤ x → W 0 x ≠ 0) ∧
      (∀ x ∈ D, DLMF.Airy.airyBiZero 1 / v ≤ x → W 1 x ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        let left := DLMF.Airy.airyAiZero n / v
        let right := (if n = 1 then airyEnvCrit else DLMF.Airy.airyAiZero (n - 1)) / v
        Icc left right ⊆ D →
          (∃! x, x ∈ Ioo left right ∧ W 0 x = 0) ∧
          ∀ x ∈ Ioo left right, W 0 x = 0 →
            |v * x - DLMF.Airy.airyBiZero n| ≤
              Real.pi ^ 2 / 3 * AiryEnvelope.modulus (v * right) ^ 2 * σ 0 right) ∧
      ∀ n : ℕ, 1 ≤ n →
        let left := DLMF.Airy.airyBiZero (n + 1) / v
        let right := DLMF.Airy.airyBiZero n / v
        Icc left right ⊆ D →
          (∃! x, x ∈ Ioo left right ∧ W 1 x = 0) ∧
          ∀ x ∈ Ioo left right, W 1 x = 0 →
            |v * x - DLMF.Airy.airyAiZero n| ≤
              Real.pi ^ 2 / 3 * AiryEnvelope.modulus (v * right) ^ 2 * σ 1 left := by
  intro v D
  have hv : 0 < v := Real.rpow_pos_of_pos hu _
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)
  have hdW (k : Fin 2) {t : ℝ} (ht : t ∈ D) : DifferentiableAt ℝ (W k) t :=
    ((hW k).differentiableOn (by norm_num) t ht).differentiableAt (hD.mem_nhds ht)
  have hdata (k : Fin 2) {l r : ℝ} (hsub : Icc l r ⊆ D) (hr : v * r ≤ airyEnvCrit) :
      ∀ t ∈ Icc l r, 0 ≤ σ k t ∧ σ k t < 1 / 2 ∧
        |W k t - comparisonComponent k (v * t)| ≤ airyModulus (v * t) * σ k t ∧
        |deriv (W k) t - v * deriv (comparisonComponent k) (v * t)| ≤
          v * airyDerivModulus (v * t) * σ k t := by
    intro t ht
    have htD := hsub ht
    have htc := (mul_le_mul_of_nonneg_left ht.2 hv.le).trans hr
    have hm := modulus_of_le_transition htc
    have hs := hsmall k t htD.1 htD.2
    have he := herror k t htD.1 htD.2
    change |W k t - comparisonComponent k (v * t)| ≤ (if k = 0 then AiryEnvelope.weight (v * t) else
        (AiryEnvelope.weight (v * t))⁻¹) * AiryEnvelope.modulus (v * t) * σ k t ∧
      |deriv (W k) t - v *
        ((if k = 0 then Airy.Real.airyBiDeriv else Airy.Real.airyAiDeriv) (v * t))| ≤
        v * (if k = 0 then AiryEnvelope.weight (v * t) else (AiryEnvelope.weight (v * t))⁻¹) *
          AiryEnvelope.derivativeModulus (v * t) * σ k t at he
    rw [(hasDerivAt_comparisonComponent k (v * t)).deriv]
    exact ⟨hs.1, hs.2, by
      simpa only [weight_of_le htc, inv_one, ite_self, one_mul, mul_one, hm.1, hm.2] using he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    have hz : airyEnvCrit ≤ v * x := by
      simpa only [mul_comm x] using (div_le_iff₀ hv).mp h
    exact bi_ne_zero_of_envelope_error hz (hsmall 0 x hx.1 hx.2).2
      (herror 0 x hx.1 hx.2).1
  · intro x hx h
    have hz : airyBiZero 1 ≤ v * x := by
      simpa only [mul_comm x] using (div_le_iff₀ hv).mp h
    exact ai_ne_zero_of_envelope_error hz (hsmall 1 x hx.1 hx.2).2
      (herror 1 x hx.1 hx.2).1
  · intro n hn l r hsub
    obtain ⟨hlr, hr, hζ, hc, hleft, hright⟩ := bi_comparison_bracket_geometry hv hn
    exact existsUnique_zero_with_displacement hv hlr hr (neg_pow_neg_one_abs n) hζ hc
      (fun _ ht => hdW 0 (hsub ht))
      (fun t _ => (hasDerivAt_comparisonComponent 0 (v * t)).differentiableAt)
      (hdata 0 hsub hr) hleft hright (fun t _ => bi_phase_signed_sin (v * t) n)
      (fun _ ht => hmonotone (hsub ht) (hsub (right_mem_Icc.mpr hlr.le)) ht.2)
  · intro n hn l r hsub
    obtain ⟨hlr, hr, hζ, hc, hleft, hright⟩ := ai_comparison_bracket_geometry hv hn
    exact existsUnique_zero_with_displacement hv hlr hr (neg_pow_neg_one_abs n) hζ hc
      (fun _ ht => hdW 1 (hsub ht))
      (fun t _ => (hasDerivAt_comparisonComponent 1 (v * t)).differentiableAt)
      (hdata 1 hsub hr) hleft hright (fun t _ => ai_phase_signed_sin (v * t) n)
      (fun _ ht => hantitone (hsub (left_mem_Icc.mpr hlr.le)) (hsub ht) ht.1)

end DLMF.AsymptoticApproximations.Real
