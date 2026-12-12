/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.ModePairing
import all DLMF.Mathieu.Noninteger.ModeSynthesis
import all DLMF.Mathieu.Noninteger.StripFourier
import all DLMF.Mathieu.Noninteger.StripWeights
import all DLMF.Mathieu.Noninteger.WeightedModes
import DLMF.Mathieu.Noninteger.ExpSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.Compact

/-!
# Expansion of holomorphic Floquet functions in the Mathieu modes

After removing the Floquet multiplier, a holomorphic function on a strip has an
exponentially weighted absolutely summable Fourier sequence on every smaller strip.
Biorthogonal synthesis expresses this sequence in the weighted Mathieu columns.
Bounded evaluation gives the function expansion and uniform majorants on compact sets.
-/

noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped Real Topology

namespace DLMF.Mathieu

/-- Mathieu expansion coefficient obtained by integration against a reflected mode. -/
private def mathieuExpansionCoeff (ν q : ℂ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (1 / π : ℂ) * ∫ t in (0 : ℝ)..π, f t * mathieuMe (ν + 2 * n) (-t) q

/-- Existence of weighted Fourier data representing the function on a closed strip. -/
private theorem exists_mathieuModeFourierData {ν : ℂ} {a b l u : ℝ} {f : ℂ → ℂ}
    (h0 : (0 : ℝ) ∈ Ioo a b) (hl : a < l) (hu : u < b) (hlu : l ≤ u)
    (hf : DifferentiableOn ℂ f (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, f (z + π) = Complex.exp (I * ν * π) * f z) :
    ∃ x : ModeL1, ∀ {z : ℂ} (h₁ : l ≤ z.im) (h₂ : z.im ≤ u),
      mathieuModeEvaluation ν h₁ h₂ x = f z := by
  let F (z : ℂ) := Complex.exp (-(I * ν * z)) * f z
  have hF : DifferentiableOn ℂ F (mathieuStrip a b) := (by fun_prop :
    DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-(I * ν * z))) (mathieuStrip a b)).mul hf
  have hFp (z : ℂ) (hz : z ∈ mathieuStrip a b) : F (z + π) = F z := by
    dsimp only [F]
    rw [hper _ hz, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  let x := modeL1Of (fun n => (stripWeight l u n : ℂ) * stripFourierCoeff F n) (by
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (stripWeight_pos _ _ _).le]
    simpa only [mul_comm] using summable_stripFourierCoeff_weight hF hFp h0 hl hu hlu)
  refine ⟨x, fun {z} h₁ h₂ => ?_⟩
  have hz : z ∈ mathieuStrip a b := ⟨hl.trans_le h₁, h₂.trans_lt hu⟩
  have hs := (hasSum_stripFourier hF hFp h0 hz).mul_left (Complex.exp (I * ν * z))
  have hs' : HasSum (fun n : ℤ => (x n / (stripWeight l u n : ℂ)) *
      Complex.exp (I * (ν + 2 * n) * z)) (Complex.exp (I * ν * z) * F z) := by
    refine hs.congr_fun fun n => ?_
    change ((stripWeight l u n : ℂ) * stripFourierCoeff F n) /
      (stripWeight l u n : ℂ) * Complex.exp (I * (ν + 2 * n) * z) = _
    rw [exp_mathieu_mode_eq]
    field_simp [ofReal_ne_zero.mpr (stripWeight_pos _ _ _).ne']
  rw [mathieuModeEvaluation_apply, hs'.tsum_eq]
  dsimp only [F]
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Summation of the Mathieu expansion on a closed strip. -/
private theorem hasSum_mathieuExpansion_closedStrip {ν q : ℂ}
    (hν : ∀ n : ℤ, (n : ℂ) ≠ ν) (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q)
    {a b l u : ℝ} (ha : a < l) (hb : u < b) (hl : l ≤ 0) (hu : 0 ≤ u)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, f (z + π) = Complex.exp (I * ν * π) * f z) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ z : ℂ, l ≤ z.im → z.im ≤ u →
        HasSum (fun n : ℤ => mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q) (f z) ∧
        ∀ n : ℤ, ‖mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q‖ ≤
          ‖Complex.exp (I * ν * z)‖ * M n := by
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha.trans_le hl, hu.trans_lt hb⟩
  obtain ⟨x, hx⟩ := exists_mathieuModeFourierData h0 ha hb (hl.trans hu) hf hper
  let V (n : ℤ) := mathieuNormalizedWeightedMode hν l u n (hq n)
  let L (n : ℤ) := mathieuModeRow hν hl hu (hq n)
  have hc : Continuous (fun t : ℝ => f t) :=
    hf.continuousOn.comp_continuous continuous_ofReal (fun t => by simpa [mathieuStrip] using h0)
  have hL (n : ℤ) : L n x = mathieuModeAmplitude ν q l u n * mathieuExpansionCoeff ν q f n := by
    refine mathieuModeRow_eq_integral hν hl hu (hq n) x hc fun t => ?_
    have he := hx (z := (t : ℂ)) (by simpa only [ofReal_im] using hl)
      (by simpa only [ofReal_im] using hu)
    simpa only [mathieuModeEvaluation_apply] using he
  have hsum := hasSum_of_modeSynthesis (tendsto_mathieuNormalizedWeightedMode_sub_norm hν hq l u)
    L (fun n m => mathieuModeRow_normalized hν hl hu (hq n) (hq m)) x
  refine ⟨fun n => ‖L n x • V n‖, hsum.1, fun _ => norm_nonneg _, fun z h₁ h₂ => ?_⟩
  let E := mathieuModeEvaluation ν (z := z) h₁ h₂
  have he (n : ℤ) : E (L n x • V n) =
      mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q := by
    rw [map_smul, hL, smul_eq_mul, show E (V n) =
      (mathieuModeAmplitude ν q l u n)⁻¹ * mathieuMe (ν + 2 * n) z q from
      mathieuModeEvaluation_normalized hν h₁ h₂ (hq n)]
    field_simp [mathieuModeAmplitude_ne_zero]
  have hs := E.hasSum hsum.2
  rw [show E x = f z from hx h₁ h₂] at hs
  exact ⟨hs.congr_fun (fun n => (he n).symm), fun n => (he n).symm ▸
    norm_mathieuModeEvaluation_le ν h₁ h₂ (L n x • V n)⟩

/-- Enclose a compact subset of an open strip in a closed substrip. -/
private theorem exists_closedStrip_containing_compact {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ mathieuStrip a b) :
    ∃ l u : ℝ, a < l ∧ u < b ∧ l ≤ 0 ∧ 0 ≤ u ∧ ∀ z ∈ K, l ≤ z.im ∧ z.im ≤ u := by
  let S := Complex.im '' insert (0 : ℂ) K
  have hS : IsCompact S := (hK.insert 0).image Complex.continuous_im
  have h0 : (0 : ℝ) ∈ S := ⟨0, mem_insert _ _, Complex.zero_im⟩
  obtain ⟨l, hl⟩ := hS.exists_isLeast ⟨0, h0⟩
  obtain ⟨u, hu⟩ := hS.exists_isGreatest ⟨0, h0⟩
  have hSK : S ⊆ Ioo a b := by
    rintro y ⟨z, hz, rfl⟩
    rcases hz with rfl | hz
    · simpa only [Complex.zero_im] using (show (0 : ℝ) ∈ Ioo a b from ⟨ha, hb⟩)
    · exact hsub hz
  exact ⟨l, u, (hSK hl.1).1, (hSK hu.1).2, hl.2 h0, hu.2 h0, fun z hz =>
    ⟨hl.2 (mem_image_of_mem _ (mem_insert_of_mem _ hz)),
     hu.2 (mem_image_of_mem _ (mem_insert_of_mem _ hz))⟩⟩

/-- Summation of the Mathieu expansion throughout the open strip. -/
private theorem mathieuStrip_hasSumExpansion {ν q : ℂ}
    (hν : ∀ n : ℤ, (n : ℂ) ≠ ν) (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (mathieuStrip a b))
    (hper : ∀ z ∈ mathieuStrip a b, f (z + π) = Complex.exp (I * ν * π) * f z) :
    (∀ z ∈ mathieuStrip a b,
      Summable (fun n : ℤ => ‖mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q‖) ∧
      HasSum (fun n : ℤ => mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q) (f z)) ∧
      TendstoLocallyUniformlyOn (fun (s : Finset ℤ) z =>
        ∑ n ∈ s, mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q) f atTop
        (mathieuStrip a b) := by
  constructor
  · intro z hz
    obtain ⟨M, hM, -, h⟩ := hasSum_mathieuExpansion_closedStrip hν hq
      (lt_min hz.1 ha) (max_lt hz.2 hb) (min_le_right z.im 0) (le_max_right z.im 0) hf hper
    obtain ⟨hS, hbd⟩ := h z (min_le_left z.im 0) (le_max_left z.im 0)
    exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hM.mul_left _), hS⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_mathieuStrip a b)]
    intro K hsub hK
    obtain ⟨l, u, hal, hub, hl, hu, hlu⟩ := exists_closedStrip_containing_compact ha hb hK hsub
    obtain ⟨M, hM, hM₀, h⟩ := hasSum_mathieuExpansion_closedStrip hν hq hal hub hl hu hf hper
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hExp (z : ℂ) (hz : z ∈ K) : ‖Complex.exp (I * ν * z)‖ ≤ Real.exp (‖ν‖ * R) := by
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
      simpa using norm_pow_mul_exp_le ν z (0 : ℤ) hzR 0
    have hB (n : ℤ) (z : ℂ) (hz : z ∈ K) :
        ‖mathieuExpansionCoeff ν q f n * mathieuMe (ν + 2 * n) z q‖ ≤
          Real.exp (‖ν‖ * R) * M n :=
      ((h z (hlu z hz).1 (hlu z hz).2).2 n).trans
        (mul_le_mul_of_nonneg_right (hExp z hz) (hM₀ n))
    exact (tendstoUniformlyOn_tsum (hM.mul_left (Real.exp (‖ν‖ * R))) hB).congr_right
      (fun z hz => (h z (hlu z hz).1 (hlu z hz).2).1.tsum_eq)

/-- Mathieu expansion of an exponential mode. -/
private theorem hasSum_mathieuExpansion_exp {ν q : ℂ}
    (hν : ∀ n : ℤ, (n : ℂ) ≠ ν) (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q)
    (z : ℂ) :
    HasSum (fun n : ℤ => mathieuMeCoeff (ν + 2 * n) q (-n) * mathieuMe (ν + 2 * n) z q)
      (Complex.exp (I * ν * z)) := by
  let f (z : ℂ) := Complex.exp (I * ν * z)
  have hf : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have hp (w : ℂ) : f (w + π) = Complex.exp (I * ν * π) * f w := by
    dsimp only [f]
    rw [← Complex.exp_add]
    congr 1
    ring
  let a := min z.im 0 - 1
  let b := max z.im 0 + 1
  have ha : a < 0 := by dsimp only [a]; linarith [min_le_right z.im (0 : ℝ)]
  have hb : 0 < b := by dsimp only [b]; linarith [le_max_right z.im (0 : ℝ)]
  have hz : z ∈ mathieuStrip a b := ⟨by dsimp only [a]; linarith [min_le_left z.im (0 : ℝ)],
    by dsimp only [b]; linarith [le_max_left z.im (0 : ℝ)]⟩
  have h := (mathieuStrip_hasSumExpansion hν hq ha hb hf.differentiableOn (fun w _ => hp w)).1
    z hz |>.2
  refine h.congr_fun fun n => ?_
  rw [mathieuExpansionCoeff, show f = (fun t => Complex.exp (I * ν * t)) from rfl,
    mathieuIntegral_exp_mode hν n (hq n)]

end DLMF.Mathieu
