/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMFMathlib.Analysis.Integral.OscillatoryPhase
import DLMFMathlib.Analysis.Integral.SymmetricSquares
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral formulas for the squared modulus of the swallowtail integral

The squared modulus of the swallowtail integral is expressed as an integral of swallowtail
integrals (DLMF 36.9.6) and as an integral of Pearcey integrals (DLMF 36.9.7). The two formulas
result from the two integration orders after the change to half-sum and half-difference
coordinates. The sections are quintic in the first order and quartic in the second.
First-derivative estimates control their tails for dominated convergence.
-/

public section

open Complex Filter Set MeasureTheory DLMF.Core
open scoped Real Topology Interval ComplexConjugate

noncomputable section

namespace DLMF.CoalescingSaddles

/-- Complex exponential of the quintic swallowtail phase. -/
private def swallowtailIntegrand (x y z t : ℝ) : ℂ :=
  exp (I * cuspoidPotential 3 (t : ℂ) ![x, y, z])

/-- The swallowtail integrand is continuous. -/
private theorem continuous_swallowtailIntegrand (x y z : ℝ) :
    Continuous (swallowtailIntegrand x y z) := by
  unfold swallowtailIntegrand cuspoidPotential
  fun_prop

/-- Symmetric truncations converge to the swallowtail integral. -/
private theorem tendsto_swallowtailIntegrand (x y z : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, swallowtailIntegrand x y z t) atTop
      (𝓝 (cuspoidIntegral 3 ![x, y, z])) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hasIntegralWholeLine_cuspoidIntegral 3 ![x, y, z]
  rw [← hab]
  refine ((ha.tendsto.comp tendsto_neg_atTop_atBot).add hb.tendsto).congr (fun R => ?_)
  exact intervalIntegral.integral_add_adjacent_intervals
    ((continuous_swallowtailIntegrand x y z).intervalIntegrable (-R) 0)
    ((continuous_swallowtailIntegrand x y z).intervalIntegrable 0 R)

/-- Cubic coefficient of the quintic section phase. -/
private def swallowtailSectionCubic (z u : ℝ) : ℝ := 2 * (z + 10 * u ^ 2)
/-- Linear coefficient of the quintic section phase. -/
private def swallowtailSectionLinear (x y z u : ℝ) : ℝ :=
  2 * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4)

/-- Quintic phase of the conjugate-product section. -/
private def swallowtailSectionPhase (x y z u v : ℝ) : ℝ :=
  2 * v ^ 5 + swallowtailSectionCubic z u * v ^ 3 + swallowtailSectionLinear x y z u * v

/-- Truncated section in sum and difference coordinates. -/
private abbrev swallowtailSection (x y z R u : ℝ) : ℂ :=
  symmetricSquareSection false (swallowtailIntegrand x y z) R u

/-- The section equals an oscillatory integral with quintic phase. -/
private theorem swallowtailSection_eq_quintic (x y z R u : ℝ) :
    swallowtailSection x y z R u =
      ∫ v in -(symmetricSquareSectionLength R u)..symmetricSquareSectionLength R u,
        exp ((swallowtailSectionPhase x y z u v : ℂ) * I) := by
  unfold swallowtailSection symmetricSquareSection
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  simp only [Bool.false_eq_true, ite_false, swallowtailIntegrand, swallowtailSectionPhase,
    swallowtailSectionCubic, swallowtailSectionLinear, ← exp_conj, map_mul, conj_I,
    cuspoidPotential, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.zero_add, pow_one, ← exp_add,
    map_add, map_pow, conj_ofReal]
  congr 1
  push_cast
  ring

/-- Fifth root of two normalizing the leading quintic coefficient. -/
private def swallowtailSectionScale : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ)

/-- The quintic normalization scale is positive. -/
private theorem swallowtailSectionScale_pos : 0 < swallowtailSectionScale := by
  unfold swallowtailSectionScale
  positivity

/-- The fifth power of the scale equals two. -/
private theorem swallowtailSectionScale_pow : swallowtailSectionScale ^ 5 = 2 := by
  rw [swallowtailSectionScale, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Scale identity for the linear rescaling factor. -/
private theorem swallowtailSectionScale_mul_four_fifths :
    (2 : ℝ) ^ (4 / 5 : ℝ) * swallowtailSectionScale = 2 := by
  rw [swallowtailSectionScale, ← Real.rpow_add (by positivity)]
  norm_num

/-- Scale identity for the cubic rescaling factor. -/
private theorem swallowtailSectionScale_cube_mul_two_fifths :
    (2 : ℝ) ^ (2 / 5 : ℝ) * swallowtailSectionScale ^ 3 = 2 := by
  rw [swallowtailSectionScale, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_add (by positivity)]
  norm_num

/-- Three parameters of the normalized swallowtail section. -/
private def swallowtailSectionArguments (x y z u : ℝ) : Fin 3 → ℝ :=
  ![(2 : ℝ) ^ (4 / 5 : ℝ) * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4), 0,
    (2 : ℝ) ^ (2 / 5 : ℝ) * (z + 10 * u ^ 2)]

/-- The normalized cuspoid potential reproduces the section phase. -/
private theorem swallowtailSectionPotential (x y z u v : ℝ) :
    cuspoidPotential 3 ((v * swallowtailSectionScale : ℝ) : ℂ)
      (swallowtailSectionArguments x y z u) = (swallowtailSectionPhase x y z u v : ℂ) := by
  have h5 : (swallowtailSectionScale : ℂ) ^ 5 = 2 := by
    exact_mod_cast swallowtailSectionScale_pow
  have h3 : (((2 : ℝ) ^ (2 / 5 : ℝ) : ℝ) : ℂ) * (swallowtailSectionScale : ℂ) ^ 3 = 2 := by
    exact_mod_cast swallowtailSectionScale_cube_mul_two_fifths
  have h1 : (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) * (swallowtailSectionScale : ℂ) = 2 := by
    exact_mod_cast swallowtailSectionScale_mul_four_fifths
  simp only [cuspoidPotential, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.zero_add, pow_one,
    swallowtailSectionArguments, swallowtailSectionPhase, swallowtailSectionCubic,
    swallowtailSectionLinear]
  push_cast
  rw [mul_pow _ _ 5, h5, mul_pow _ _ 3]
  linear_combination ((v : ℂ) ^ 3 * (z + 10 * (u : ℂ) ^ 2)) * h3 +
    ((v : ℂ) * (x + 2 * (u : ℂ) * y + 3 * (u : ℂ) ^ 2 * z + 5 * (u : ℂ) ^ 4)) * h1

/-- Change of scale to the canonical quintic integral. -/
private theorem swallowtailSection_eq_scaled (x y z R u : ℝ) :
    swallowtailSection x y z R u = (swallowtailSectionScale : ℂ)⁻¹ *
      ∫ v in -(symmetricSquareSectionLength R u * swallowtailSectionScale)..
        (symmetricSquareSectionLength R u * swallowtailSectionScale),
        swallowtailIntegrand (swallowtailSectionArguments x y z u 0) 0
          (swallowtailSectionArguments x y z u 2) v := by
  rw [swallowtailSection_eq_quintic]
  let F (v : ℝ) := exp (I * cuspoidPotential 3 (v : ℂ) (swallowtailSectionArguments x y z u))
  have hF (v : ℝ) :
      swallowtailIntegrand (swallowtailSectionArguments x y z u 0) 0
        (swallowtailSectionArguments x y z u 2) v = F v := by
    simp [F, swallowtailIntegrand, swallowtailSectionArguments]
  have he (v : ℝ) : exp ((swallowtailSectionPhase x y z u v : ℂ) * I) =
      F (v * swallowtailSectionScale) := by
    unfold F
    rw [swallowtailSectionPotential, mul_comm I]
  simp_rw [hF, he]
  rw [intervalIntegral.integral_comp_mul_right (f := F) swallowtailSectionScale_pos.ne',
    neg_mul, Complex.real_smul, ofReal_inv]

/-- The section converges to the rescaled swallowtail integral. -/
private theorem tendsto_swallowtailSection (x y z u : ℝ) :
    Tendsto (fun R => swallowtailSection x y z R u) atTop
      (𝓝 ((swallowtailSectionScale : ℂ)⁻¹ *
        cuspoidIntegral 3 (swallowtailSectionArguments x y z u))) := by
  let v := swallowtailSectionArguments x y z u
  have hv : (![v 0, (0 : ℝ), v 2] : Fin 3 → ℝ) = v := by
    funext j
    fin_cases j <;> simp [v, swallowtailSectionArguments]
  have hcut : Tendsto (fun R => symmetricSquareSectionLength R u * swallowtailSectionScale)
      atTop atTop := by
    refine ((tendsto_atTop_add_const_right atTop (-|u|) tendsto_id).atTop_mul_const
      swallowtailSectionScale_pos).congr' ?_
    filter_upwards [eventually_ge_atTop |u|] with R hR
    change (R + -|u|) * swallowtailSectionScale = max (R - |u|) 0 * swallowtailSectionScale
    rw [max_eq_left (sub_nonneg.mpr hR), sub_eq_add_neg]
  have hlim := ((tendsto_swallowtailIntegrand (v 0) 0 (v 2)).comp hcut).const_mul
    (swallowtailSectionScale : ℂ)⁻¹
  rw [hv] at hlim
  exact hlim.congr (fun R => (swallowtailSection_eq_scaled x y z R u).symm)

/-- Threshold beyond which the tail estimate applies. -/
private def swallowtailDominationSplit (x y z : ℝ) : ℝ := 1 + |x| + 2 * |y| + 3 * |z|

/-- The threshold is at least one. -/
private theorem swallowtailDominationSplit_one_le (x y z : ℝ) :
    1 ≤ swallowtailDominationSplit x y z := by
  unfold swallowtailDominationSplit
  linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z]

/-- Size bound for sections in the compact region. -/
private def swallowtailDominationSize (x y z : ℝ) : ℝ :=
  let M := swallowtailDominationSplit x y z
  1 + 6 * (|z| + 10 * M ^ 2) + 2 * (|x| + 2 * M * |y| + 3 * M ^ 2 * |z| + 5 * M ^ 4)

/-- Uniform estimate in the compact region. -/
private theorem norm_swallowtailSection_compact (x y z R u : ℝ)
    (hu : |u| ≤ swallowtailDominationSplit x y z) :
    ‖swallowtailSection x y z R u‖ ≤ 2 * swallowtailDominationSize x y z + 4 := by
  let M := swallowtailDominationSplit x y z
  have _hM : 0 ≤ M := zero_le_one.trans (swallowtailDominationSplit_one_le x y z)
  have hpow (n : ℕ) : |u ^ n| ≤ M ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg u) hu _
  have hc : |swallowtailSectionCubic z u| ≤ 2 * (|z| + 10 * M ^ 2) := calc
    _ = 2 * |z + 10 * u ^ 2| := by simp [swallowtailSectionCubic, abs_mul]
    _ ≤ 2 * (|z| + |10 * u ^ 2|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]; gcongr; exact hpow 2
  have hl : |swallowtailSectionLinear x y z u| ≤
      2 * (|x| + 2 * M * |y| + 3 * M ^ 2 * |z| + 5 * M ^ 4) := calc
    _ = 2 * |x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4| := by
      simp only [swallowtailSectionLinear, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * (|x| + |2 * u * y| + |3 * u ^ 2 * z| + |5 * u ^ 4|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      linarith only [abs_add_le x (2 * u * y), abs_add_le (x + 2 * u * y) (3 * u ^ 2 * z),
        abs_add_le (x + 2 * u * y + 3 * u ^ 2 * z) (5 * u ^ 4)]
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      gcongr
      · exact hpow 2
      · exact hpow 4
  have hK : 1 + 3 * |swallowtailSectionCubic z u| + |swallowtailSectionLinear x y z u| ≤
      swallowtailDominationSize x y z := by
    change 1 + 3 * |swallowtailSectionCubic z u| + |swallowtailSectionLinear x y z u| ≤
      1 + 6 * (|z| + 10 * M ^ 2) + 2 * (|x| + 2 * M * |y| + 3 * M ^ 2 * |z| + 5 * M ^ 4)
    linarith
  rw [swallowtailSection_eq_quintic]
  exact norm_intervalIntegral_exp_quintic_le _ _ _ (le_max_right _ _) hK

/-- Decay of the quintic section in the tails. -/
private theorem norm_swallowtailSection_tail (x y z R u : ℝ)
    (hu : swallowtailDominationSplit x y z ≤ |u|) :
    ‖swallowtailSection x y z R u‖ ≤ |u| ^ (-4 : ℝ) := by
  let s := |u|
  have hs : 1 ≤ s := (swallowtailDominationSplit_one_le x y z).trans hu
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hs₂ : s ≤ s ^ 2 := by nlinarith [mul_nonneg hs₀.le (sub_nonneg.mpr hs)]
  have hs₃ : s ^ 2 ≤ s ^ 3 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs)]
  have hs₄ : s ^ 3 ≤ s ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg hs₀.le 3) (sub_nonneg.mpr hs)]
  have hsq : u ^ 2 = s ^ 2 := (sq_abs u).symm
  have hfour : u ^ 4 = s ^ 4 := by calc
    _ = (u ^ 2) ^ 2 := by ring
    _ = _ := by rw [hsq]; ring
  change 1 + |x| + 2 * |y| + 3 * |z| ≤ s at hu
  have hc : 0 ≤ swallowtailSectionCubic z u := by
    rw [swallowtailSectionCubic, hsq]
    linarith [neg_abs_le z, abs_nonneg x, abs_nonneg y, abs_nonneg z]
  have hl : 4 * s ^ 4 ≤ swallowtailSectionLinear x y z u := by
    have habs : |x| + 2 * |y| + 3 * |z| ≤ s := by linarith
    have hmul := mul_le_mul_of_nonneg_left habs (sq_nonneg s)
    have hx : |x| ≤ s ^ 2 * |x| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs.trans hs₂) (abs_nonneg x)
    have hxb : -((s ^ 2) * |x|) ≤ x := (neg_le_neg hx).trans (neg_abs_le _)
    have hy : -(s * |y|) ≤ u * y := by simpa [abs_mul, s] using neg_abs_le (u * y)
    have hy' : -(s ^ 2 * |y|) ≤ u * y :=
      (neg_le_neg (mul_le_mul_of_nonneg_right hs₂ (abs_nonneg _))).trans hy
    have hz : -(s ^ 2 * |z|) ≤ u ^ 2 * z := by
      rw [hsq, neg_mul_eq_mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (sq_nonneg _)
    rw [swallowtailSectionLinear, hfour]
    nlinarith
  have hlin : 0 < swallowtailSectionLinear x y z u := (by positivity : 0 < 4 * s ^ 4).trans_le hl
  have hquot : 4 / swallowtailSectionLinear x y z u ≤ |u| ^ (-4 : ℝ) := by
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_ofNat, ← one_div]
    exact (div_le_div_iff₀ hlin (pow_pos hs₀ _)).mpr (by simpa only [one_mul] using hl)
  rw [swallowtailSection_eq_quintic]
  exact (norm_intervalIntegral_exp_quintic_le_of_nonneg _ _ (le_max_right _ _) hc hlin).trans hquot

/-- Combined local and tail majorant for the quintic section. -/
private def swallowtailSectionMajorant (x y z u : ℝ) : ℝ :=
  let M := swallowtailDominationSplit x y z
  (Icc (-M) M).indicator (fun _ => 2 * swallowtailDominationSize x y z + 4) u +
    (Ioi M).indicator (fun v : ℝ => v ^ (-4 : ℝ)) u +
    (Ioi M).indicator (fun v : ℝ => v ^ (-4 : ℝ)) (-u)

/-- The majorant is integrable over the real line. -/
private theorem integrable_swallowtailSectionMajorant (x y z : ℝ) :
    Integrable (swallowtailSectionMajorant x y z) := by
  let M := swallowtailDominationSplit x y z
  let near : ℝ → ℝ := (Icc (-M) M).indicator (fun _ => 2 * swallowtailDominationSize x y z + 4)
  let far : ℝ → ℝ := (Ioi M).indicator (fun v => v ^ (-4 : ℝ))
  have hM : 0 < M := zero_lt_one.trans_le (swallowtailDominationSplit_one_le x y z)
  have hc : IntegrableOn (fun _ : ℝ => 2 * swallowtailDominationSize x y z + 4) (Icc (-M) M) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hn : Integrable near := (integrable_indicator_iff measurableSet_Icc).mpr hc
  have hf : Integrable far := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hM)
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hflip : Integrable (far ∘ Neg.neg) := hneg.integrable_comp_of_integrable hf
  change Integrable (fun u => near u + far u + far (-u))
  exact (hn.add hf).add hflip

/-- Uniform domination of the quintic sections. -/
private theorem norm_swallowtailSection_le_majorant (x y z R u : ℝ) :
    ‖swallowtailSection x y z R u‖ ≤ swallowtailSectionMajorant x y z u := by
  let M := swallowtailDominationSplit x y z
  have hM : 0 ≤ M := zero_le_one.trans (swallowtailDominationSplit_one_le x y z)
  change _ ≤ (Icc (-M) M).indicator (fun _ => 2 * swallowtailDominationSize x y z + 4) u +
    (Ioi M).indicator (fun v : ℝ => v ^ (-4 : ℝ)) u +
    (Ioi M).indicator (fun v : ℝ => v ^ (-4 : ℝ)) (-u)
  by_cases hu : |u| ≤ M
  · have hmid : u ∈ Icc (-M) M := abs_le.mp hu
    have hu₁ : u ∉ Ioi M := not_lt.mpr hmid.2
    have hlow : -M ≤ u := hmid.1
    have hu₂ : -u ∉ Ioi M := show ¬ M < -u from not_lt.mpr (by linarith)
    simpa only [indicator_of_mem hmid, indicator_of_notMem hu₁,
      indicator_of_notMem hu₂, add_zero] using norm_swallowtailSection_compact x y z R u hu
  have hu' := lt_of_not_ge hu
  have hmid : u ∉ Icc (-M) M := fun h => hu (abs_le.mpr h)
  have ht := norm_swallowtailSection_tail x y z R u hu'.le
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu' ht
    have hu₁ : u ∈ Ioi M := hu'
    have hu₂ : -u ∉ Ioi M := show ¬ M < -u from not_lt.mpr (by linarith)
    simpa only [indicator_of_notMem hmid, indicator_of_mem hu₁,
      indicator_of_notMem hu₂, zero_add, add_zero] using ht
  · rw [abs_of_neg h] at hu' ht
    have hu₁ : u ∉ Ioi M := not_lt.mpr (h.le.trans hM)
    have hu₂ : -u ∈ Ioi M := hu'
    simpa only [indicator_of_notMem hmid, indicator_of_notMem hu₁,
      indicator_of_mem hu₂, zero_add] using ht


/-- The squared swallowtail modulus equals an integral of rescaled swallowtail functions. -/
private theorem normSq_swallowtail_eq_integral (x y z : ℝ) :
    Integrable (fun u : ℝ => cuspoidIntegral 3 (swallowtailSectionArguments x y z u)) ∧
    ((‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, cuspoidIntegral 3 (swallowtailSectionArguments x y z u) := by
  let F (R u : ℝ) := swallowtailSection x y z R u
  let G (u : ℝ) := cuspoidIntegral 3 (swallowtailSectionArguments x y z u)
  let s : ℂ := (swallowtailSectionScale : ℂ)
  have hs : s ≠ 0 := ofReal_ne_zero.mpr swallowtailSectionScale_pos.ne'
  have hF (R : ℝ) (hR : 0 ≤ R) : Integrable (F R) :=
    (normSq_intervalIntegral_eq_integral_symmetricSquareSection
      (continuous_swallowtailIntegrand x y z) hR false).1
  have hlim (u : ℝ) : Tendsto (fun R => F R u) atTop (𝓝 (s⁻¹ * G u)) :=
    tendsto_swallowtailSection x y z u
  have hscale : (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) * s = 2 := by
    change (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) * (swallowtailSectionScale : ℂ) = 2
    exact_mod_cast swallowtailSectionScale_mul_four_fifths
  have hdom := integrable_swallowtailSectionMajorant x y z
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := F) (f := fun u => s⁻¹ * G u) (swallowtailSectionMajorant x y z)
    ((eventually_ge_atTop 0).mono fun R hR => (hF R hR).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun u =>
      norm_swallowtailSection_le_majorant x y z R u) hdom (Eventually.of_forall hlim)
  have hnorm (u : ℝ) : ‖s⁻¹ * G u‖ ≤ swallowtailSectionMajorant x y z u :=
    le_of_tendsto' (hlim u).norm (fun R => norm_swallowtailSection_le_majorant x y z R u)
  have hInt : Integrable (fun u => s⁻¹ * G u) := by
    refine hdom.mono' ?_ (Eventually.of_forall hnorm)
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n => (hF n (Nat.cast_nonneg n)).aestronglyMeasurable)
    exact Eventually.of_forall fun u => (hlim u).comp tendsto_natCast_atTop_atTop
  have hInt' := hInt.const_mul s
  simp only [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hInt'
  refine ⟨hInt', ?_⟩
  have hsq := continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_swallowtailIntegrand x y z).norm.pow 2)
  have hdiff := (hDCT.const_mul 2).congr'
    (show ∀ᶠ R in (atTop : Filter ℝ),
      2 * (∫ u : ℝ, F R u) = ((‖∫ t in -R..R, swallowtailIntegrand x y z t‖ ^ 2 : ℝ) : ℂ) by
      filter_upwards [eventually_ge_atTop 0] with R hR
      exact (normSq_intervalIntegral_eq_integral_symmetricSquareSection
        (continuous_swallowtailIntegrand x y z) hR false).2.symm)
  change _ = _ * ∫ u, G u
  rw [tendsto_nhds_unique hsq hdiff, integral_const_mul, ← hscale, mul_assoc,
    ← mul_assoc s, mul_inv_cancel₀ hs, one_mul]

/-- `|Ψ₃(x, y, z)|² = 2^{4/5} ∫_{-∞}^{∞} Ψ₃(2^{4/5}(x + 2uy + 3u²z + 5u⁴), 0, 2^{2/5}(z + 10u²)) du`
(DLMF 36.9.6). -/
@[dlmf 36.9.E6]
theorem normSq_cuspoidIntegral_three_eq_integral (x y z : ℝ) :
    Integrable (fun u : ℝ => cuspoidIntegral 3
        ![(2 : ℝ) ^ (4 / 5 : ℝ) * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4), 0,
          (2 : ℝ) ^ (2 / 5 : ℝ) * (z + 10 * u ^ 2)]) ∧
      ((‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 : ℝ) : ℂ) = (((2 : ℝ) ^ (4 / 5 : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ, cuspoidIntegral 3
          ![(2 : ℝ) ^ (4 / 5 : ℝ) * (x + 2 * u * y + 3 * u ^ 2 * z + 5 * u ^ 4), 0,
            (2 : ℝ) ^ (2 / 5 : ℝ) * (z + 10 * u ^ 2)] := by
  exact normSq_swallowtail_eq_integral x y z

/-- Truncated section after interchanging sum and difference coordinates. -/
private abbrev swallowtailSwappedSection (x y z R u : ℝ) : ℂ :=
  symmetricSquareSection true (swallowtailIntegrand x y z) R u

/-- Quartic phase in the interchanged section. -/
private def swallowtailQuarticSectionPhase (y z u v : ℝ) : ℝ :=
  (10 * u) * v ^ 4 + (2 * u * (3 * z + 10 * u ^ 2)) * v ^ 2 + (4 * u * y) * v

/-- Constant phase factor in the interchanged section. -/
private def swallowtailQuarticSectionFactor (x z u : ℝ) : ℂ :=
  exp (2 * I * u * (u ^ 4 + z * u ^ 2 + x))

/-- The quartic section factor has unit modulus. -/
private theorem norm_swallowtailQuarticSectionFactor (x z u : ℝ) :
    ‖swallowtailQuarticSectionFactor x z u‖ = 1 := by
  have he : 2 * I * (u : ℂ) * (u ^ 4 + z * u ^ 2 + x) =
      ((2 * u * (u ^ 4 + z * u ^ 2 + x) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [swallowtailQuarticSectionFactor, he, norm_exp_ofReal_mul_I]

/-- The interchanged section reduces to a quartic oscillatory integral. -/
private theorem swallowtailSwappedSection_eq_quartic (x y z R u : ℝ) :
    swallowtailSwappedSection x y z R u = swallowtailQuarticSectionFactor x z u *
      ∫ v in -(symmetricSquareSectionLength R u)..symmetricSquareSectionLength R u,
        exp ((swallowtailQuarticSectionPhase y z u v : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  unfold swallowtailSwappedSection symmetricSquareSection
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  simp only [ite_true, swallowtailIntegrand, swallowtailQuarticSectionPhase,
    swallowtailQuarticSectionFactor, ← exp_conj, map_mul, conj_I, cuspoidPotential,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add,
    pow_one, ← exp_add, map_add, map_pow, conj_ofReal]
  congr 1
  push_cast
  ring

/-- Reflection law for interchanged sections. -/
private theorem swallowtailSwappedSection_neg (x y z R u : ℝ) :
    swallowtailSwappedSection x y z R (-u) = conj (swallowtailSwappedSection x y z R u) := by
  unfold swallowtailSwappedSection symmetricSquareSection
  rw [← intervalIntegral.intervalIntegral_conj]
  have hL : symmetricSquareSectionLength R (-u) = symmetricSquareSectionLength R u := by
    simp only [symmetricSquareSectionLength, abs_neg]
  simp only [ite_true, hL, map_mul, conj_conj, sub_neg_eq_add, ← sub_eq_add_neg]
  exact intervalIntegral.integral_congr (fun v _ => mul_comm _ _)

/-- Fourth root scale for the quartic section. -/
private def swallowtailQuarticSectionScale (u : ℝ) : ℝ := (10 * u) ^ (1 / 4 : ℝ)

/-- Positivity of the quartic scale at positive arguments. -/
private theorem swallowtailQuarticSectionScale_pos {u : ℝ} (hu : 0 < u) :
    0 < swallowtailQuarticSectionScale u := by
  unfold swallowtailQuarticSectionScale
  positivity

/-- Fourth power identity for the quartic scale. -/
private theorem swallowtailQuarticSectionScale_four {u : ℝ} (hu : 0 ≤ u) :
    swallowtailQuarticSectionScale u ^ 4 = 10 * u := by
  rw [swallowtailQuarticSectionScale, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- Square of the quartic scale in radical form. -/
private theorem swallowtailQuarticSectionScale_square {u : ℝ} (hu : 0 ≤ u) :
    swallowtailQuarticSectionScale u ^ 2 = Real.sqrt (10 * u) := by
  rw [swallowtailQuarticSectionScale, ← Real.rpow_mul_natCast (by positivity),
    Real.sqrt_eq_rpow]
  norm_num

/-- Numerical normalization in the Pearcey reduction. -/
private def swallowtailQuarticSectionConstant : ℝ := (2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ)

/-- The Pearcey normalization constant is positive. -/
private theorem swallowtailQuarticSectionConstant_pos : 0 < swallowtailQuarticSectionConstant := by
  unfold swallowtailQuarticSectionConstant
  positivity

/-- Product identity for the normalization and quartic scale. -/
private theorem swallowtailQuarticSectionConstant_mul_scale :
    swallowtailQuarticSectionConstant * (10 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
  have h5 : 0 < (5 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [swallowtailQuarticSectionConstant, show (10 : ℝ) = 2 * 5 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5)]
  calc
    _ = (2 : ℝ) ^ (7 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by field_simp [h5.ne']
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (7 / 4 : ℝ) + 1 / 4 = 2 by norm_num, Real.rpow_ofNat]
      norm_num

/-- Normalized power identity for the rescaled linear term. -/
private theorem swallowtailQuarticSectionConstant_mul_rpow_mul_scale {u : ℝ} (hu : 0 ≤ u) :
    swallowtailQuarticSectionConstant * u ^ (3 / 4 : ℝ) * swallowtailQuarticSectionScale u =
      4 * u := by
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    norm_num [swallowtailQuarticSectionScale, Real.zero_rpow]
  · rw [swallowtailQuarticSectionScale, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) h.le]
    calc
      _ = (swallowtailQuarticSectionConstant * (10 : ℝ) ^ (1 / 4 : ℝ)) *
          (u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by
        rw [swallowtailQuarticSectionConstant_mul_scale, ← Real.rpow_add h,
          show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]

/-- Square-root identity for the rescaled quadratic term. -/
private theorem swallowtailQuarticSectionSqrt_mul_scale_square {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (2 * u / 5) * swallowtailQuarticSectionScale u ^ 2 = 2 * u := by
  rw [swallowtailQuarticSectionScale_square hu, ← Real.sqrt_mul (by positivity)]
  have he : 2 * u / 5 * (10 * u) = (2 * u) ^ 2 := by ring
  rw [he, Real.sqrt_sq (by positivity)]

/-- Pair of parameters in the normalized Pearcey section. -/
private def swallowtailQuarticSectionArguments (y z u : ℝ) : Fin 2 → ℝ :=
  ![swallowtailQuarticSectionConstant * y * u ^ (3 / 4 : ℝ),
    Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)]

/-- The Pearcey potential reproduces the quartic phase after scaling. -/
private theorem swallowtailQuarticSectionPotential (y z v : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    cuspoidPotential 2 ((v * swallowtailQuarticSectionScale u : ℝ) : ℂ)
      (swallowtailQuarticSectionArguments y z u) =
        (swallowtailQuarticSectionPhase y z u v : ℂ) := by
  have h4 : (swallowtailQuarticSectionScale u : ℂ) ^ 4 = 10 * u := by
    exact_mod_cast swallowtailQuarticSectionScale_four hu
  have h2 : (Real.sqrt (2 * u / 5) : ℂ) * (swallowtailQuarticSectionScale u : ℂ) ^ 2 = 2 * u := by
    exact_mod_cast swallowtailQuarticSectionSqrt_mul_scale_square hu
  have h1 : (swallowtailQuarticSectionConstant : ℂ) * ((u ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
      (swallowtailQuarticSectionScale u : ℂ) = 4 * u := by
    exact_mod_cast swallowtailQuarticSectionConstant_mul_rpow_mul_scale hu
  simp only [cuspoidPotential, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one, swallowtailQuarticSectionArguments,
    swallowtailQuarticSectionPhase]
  push_cast
  rw [mul_pow _ _ 4, h4, mul_pow _ _ 2]
  linear_combination ((v : ℂ) ^ 2 * (3 * z + 10 * (u : ℂ) ^ 2)) * h2 + ((v : ℂ) * y) * h1

/-- The interchanged section is a rescaled truncated Pearcey integral. -/
private theorem swallowtailSwappedSection_eq_scaled (x y z R : ℝ) {u : ℝ} (hu : 0 < u) :
    swallowtailSwappedSection x y z R u =
      (swallowtailQuarticSectionFactor x z u / (swallowtailQuarticSectionScale u : ℂ)) *
        ∫ v in -(symmetricSquareSectionLength R u * swallowtailQuarticSectionScale u)..
          (symmetricSquareSectionLength R u * swallowtailQuarticSectionScale u),
          exp (I * cuspoidPotential 2 (v : ℂ) (swallowtailQuarticSectionArguments y z u)) := by
  rw [swallowtailSwappedSection_eq_quartic]
  let F (v : ℝ) := exp (I * cuspoidPotential 2 (v : ℂ) (swallowtailQuarticSectionArguments y z u))
  have he (v : ℝ) : exp ((swallowtailQuarticSectionPhase y z u v : ℂ) * I) =
      F (v * swallowtailQuarticSectionScale u) := by
    unfold F
    rw [swallowtailQuarticSectionPotential y z v hu.le, mul_comm I]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_right (f := F)
    (swallowtailQuarticSectionScale_pos hu).ne', neg_mul, Complex.real_smul, ofReal_inv,
    div_eq_mul_inv, mul_assoc]

/-- The interchanged section converges to a scaled Pearcey integral. -/
private theorem tendsto_swallowtailSwappedSection (x y z : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun R => swallowtailSwappedSection x y z R u) atTop
      (𝓝 ((swallowtailQuarticSectionFactor x z u / (swallowtailQuarticSectionScale u : ℂ)) *
        cuspoidIntegral 2 (swallowtailQuarticSectionArguments y z u))) := by
  let v := swallowtailQuarticSectionArguments y z u
  let F (t : ℝ) := exp (I * cuspoidPotential 2 (t : ℂ) v)
  have hc : Continuous F := by unfold F cuspoidPotential; fun_prop
  have hwhole : Tendsto (fun R => ∫ t in -R..R, F t) atTop (𝓝 (cuspoidIntegral 2 v)) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hasIntegralWholeLine_cuspoidIntegral 2 v
    rw [← hab]
    refine ((ha.tendsto.comp tendsto_neg_atTop_atBot).add hb.tendsto).congr (fun R => ?_)
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)
  have hcut : Tendsto (fun R => symmetricSquareSectionLength R u * swallowtailQuarticSectionScale u)
      atTop atTop := by
    refine ((tendsto_atTop_add_const_right atTop (-|u|) tendsto_id).atTop_mul_const
      (swallowtailQuarticSectionScale_pos hu)).congr' ?_
    filter_upwards [eventually_ge_atTop |u|] with R hR
    change (R + -|u|) * swallowtailQuarticSectionScale u =
      max (R - |u|) 0 * swallowtailQuarticSectionScale u
    rw [max_eq_left (sub_nonneg.mpr hR), sub_eq_add_neg]
  exact ((hwhole.comp hcut).const_mul _).congr
    (fun R => (swallowtailSwappedSection_eq_scaled x y z R hu).symm)

/-- Uniform bound for the quartic oscillatory integral. -/
private theorem exists_swallowtailQuarticSectionBound (y z M : ℝ) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ R : ℝ, ∀ u ∈ Ioc 0 M, ∀ x : ℝ,
      ‖swallowtailSwappedSection x y z R u‖ ≤ B * u ^ (-(1 / 4) : ℝ) := by
  let v (u : ℝ) := swallowtailQuarticSectionArguments y z u
  let K (u : ℝ) := 1 + 2 * |v u 1| + |v u 0|
  have hK : Continuous K := by
    change Continuous (fun u : ℝ =>
      1 + 2 * |Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)| +
        |swallowtailQuarticSectionConstant * y * u ^ (3 / 4 : ℝ)|)
    have _h := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)
    fun_prop
  obtain ⟨u₀, _, hu₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM) hK.continuousOn
  have _hK₀ : 0 < K u₀ := by dsimp [K]; positivity
  let B := (2 * K u₀ + 4) / (10 : ℝ) ^ (1 / 4 : ℝ)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro R u hu x
  have huPos := hu.1
  let L := symmetricSquareSectionLength R u * swallowtailQuarticSectionScale u
  have hL : 0 ≤ L := mul_nonneg (le_max_right _ _) (swallowtailQuarticSectionScale_pos huPos).le
  have hk : 1 + 2 * |v u 1| + |v u 0| ≤ K u₀ := hu₀ ⟨huPos.le, hu.2⟩
  have hI : ‖∫ t in -L..L, exp (I * cuspoidPotential 2 (t : ℂ) (v u))‖ ≤ 2 * K u₀ + 4 := by
    convert norm_intervalIntegral_exp_quartic_le (v u 1) (v u 0) (K u₀) hL hk using 3
    ext1 t
    simp only [cuspoidPotential, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one]
    push_cast
    congr 1
    ring
  rw [swallowtailSwappedSection_eq_scaled x y z R huPos, norm_mul, norm_div,
    norm_swallowtailQuarticSectionFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (swallowtailQuarticSectionScale_pos huPos)]
  calc
    _ ≤ (1 / swallowtailQuarticSectionScale u) * (2 * K u₀ + 4) :=
      mul_le_mul_of_nonneg_left hI
        (div_nonneg zero_le_one (swallowtailQuarticSectionScale_pos huPos).le)
    _ = _ := by
      rw [swallowtailQuarticSectionScale, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) huPos.le,
        Real.rpow_neg huPos.le]
      dsimp [B]
      ring

/-- Tail bound for the interchanged section. -/
private theorem norm_swallowtailSwappedSection_tail (x y z R : ℝ) {u : ℝ}
    (hu : 1 + |z| ≤ u) :
    ‖swallowtailSwappedSection x y z R u‖ ≤ (2 * (1 + |y|) + 4) * u ^ (-(3 / 2) : ℝ) := by
  have h₁ : 1 ≤ u := by linarith [abs_nonneg z]
  have h₀ : 0 < u := zero_lt_one.trans_le h₁
  have hu₂ : u ≤ u ^ 2 := by nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr h₁)]
  let r := u * Real.sqrt u
  have hr : 0 < r := by dsimp [r]; positivity
  have hur : u ≤ r := by
    have hs : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt h₁
    simpa [r] using mul_le_mul_of_nonneg_left hs h₀.le
  have hrsq : r ^ 2 = u ^ 3 := by
    rw [show r = u * Real.sqrt u from rfl, mul_pow, Real.sq_sqrt h₀.le]
    ring
  have hrpow : r = u ^ (3 / 2 : ℝ) := by
    dsimp [r]
    calc
      _ = u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add h₀, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have hquad : 7 * u ^ 2 ≤ 3 * z + 10 * u ^ 2 := by linarith [neg_abs_le z]
  let A := 1 + |y|
  let K := A / r
  let a := 2 * u * (3 * z + 10 * u ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 ≤ K := div_nonneg hA.le hr.le
  have ha : 0 ≤ a := by
    unfold a
    exact mul_nonneg (by positivity) ((by positivity : 0 ≤ 7 * u ^ 2).trans hquad)
  have hbound : r + |4 * u * y| ≤ 2 * a * K := by
    change r + |4 * u * y| ≤ 2 * a * (A / r)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).2
    have hlin : |4 * u * y| ≤ 4 * r * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos h₀]
      gcongr
    have hmult₁ := mul_le_mul_of_nonneg_right hquad (show 0 ≤ 4 * u * A by positivity)
    have hmult₂ := mul_le_mul_of_nonneg_right
      (show 1 + 4 * |y| ≤ 28 * A by dsimp [A]; linarith [abs_nonneg y])
      (pow_nonneg h₀.le 3)
    calc
      _ ≤ (r + 4 * r * |y|) * r := by gcongr
      _ = (1 + 4 * |y|) * u ^ 3 := by rw [← hrsq]; ring
      _ ≤ 28 * A * u ^ 3 := hmult₂
      _ = 7 * u ^ 2 * (4 * u * A) := by ring
      _ ≤ (3 * z + 10 * u ^ 2) * (4 * u * A) := hmult₁
      _ = 2 * a * A := by unfold a; ring
  rw [swallowtailSwappedSection_eq_quartic, norm_mul, norm_swallowtailQuarticSectionFactor, one_mul]
  have h := norm_intervalIntegral_exp_quartic_le_of_tail
    (c := 10 * u) (b := 4 * u * y) (L := symmetricSquareSectionLength R u)
    (by positivity) ha hK (le_max_right _ _) hr hbound
  refine h.trans_eq ?_
  rw [Real.rpow_neg h₀.le, ← hrpow]
  dsimp [K, A]
  ring

/-- Majorant for the quartic representation of the section. -/
private def swallowtailQuarticSectionMajorant (y z B u : ℝ) : ℝ :=
  (Ioc 0 (1 + |z|)).indicator (fun u : ℝ => B * u ^ (-(1 / 4) : ℝ)) u +
    (Ioi (1 + |z|)).indicator (fun u : ℝ => (2 * (1 + |y|) + 4) * u ^ (-(3 / 2) : ℝ)) u

/-- Integrability of the quartic majorant. -/
private theorem integrable_swallowtailQuarticSectionMajorant (y z B : ℝ) :
    Integrable (swallowtailQuarticSectionMajorant y z B) := by
  have hM : 0 < 1 + |z| := by positivity
  have hc : IntegrableOn (fun u : ℝ => B * u ^ (-(1 / 4) : ℝ)) (Ioc 0 (1 + |z|)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le]
    have hp : (-1 : ℝ) < -(1 / 4) := by norm_num
    exact (intervalIntegral.intervalIntegrable_rpow' hp).const_mul B
  have ht : IntegrableOn (fun u : ℝ => (2 * (1 + |y|) + 4) * u ^ (-(3 / 2) : ℝ)) (Ioi (1 + |z|)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hM).const_mul _
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hc).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr ht)

/-- The interchanged sections are bounded by the quartic majorant. -/
private theorem norm_swallowtailSwappedSection_le_majorant (x y z B R : ℝ)
    (hB : ∀ R : ℝ, ∀ u ∈ Ioc 0 (1 + |z|), ∀ x : ℝ,
      ‖swallowtailSwappedSection x y z R u‖ ≤ B * u ^ (-(1 / 4) : ℝ)) {u : ℝ} (hu : 0 < u) :
    ‖swallowtailSwappedSection x y z R u‖ ≤ swallowtailQuarticSectionMajorant y z B u := by
  by_cases hm : u ≤ 1 + |z|
  · have hc : u ∈ Ioc 0 (1 + |z|) := ⟨hu, hm⟩
    have ht : u ∉ Ioi (1 + |z|) := not_lt.mpr hm
    simpa only [swallowtailQuarticSectionMajorant, indicator_of_mem hc, indicator_of_notMem ht,
      add_zero] using hB R u hc x
  · have hm' := lt_of_not_ge hm
    have hc : u ∉ Ioc 0 (1 + |z|) := fun h => hm h.2
    have ht : u ∈ Ioi (1 + |z|) := hm'
    simpa only [swallowtailQuarticSectionMajorant, indicator_of_notMem hc, indicator_of_mem ht,
      zero_add] using norm_swallowtailSwappedSection_tail x y z R hm'.le

/-- Integral representation of the squared modulus using interchanged sections. -/
private theorem normSq_swallowtail_eq_integral_swappedSection (x y z R : ℝ) (hR : 0 ≤ R) :
    ‖∫ t in -R..R, swallowtailIntegrand x y z t‖ ^ 2 =
      4 * ∫ u in Ioi (0 : ℝ), (swallowtailSwappedSection x y z R u).re := by
  let F := swallowtailSwappedSection x y z R
  have h := normSq_intervalIntegral_eq_integral_symmetricSquareSection
    (continuous_swallowtailIntegrand x y z) hR true
  have hF : Integrable F := h.1
  let G (u : ℝ) := (F u).re
  have hG : Integrable G := hF.re
  have hneg : (∫ u in Iic (0 : ℝ), G u) = ∫ u in Ioi (0 : ℝ), G u := by
    rw [show (∫ u in Iic (0 : ℝ), G u) = ∫ u in Ioi (0 : ℝ), G (-u) by
      simpa only [neg_zero] using (integral_comp_neg_Ioi 0 G).symm]
    simp only [G, F, swallowtailSwappedSection_neg, conj_re]
  have hreal : ‖∫ t in -R..R, swallowtailIntegrand x y z t‖ ^ 2 = 2 * ∫ u, G u := by
    have H := congrArg Complex.re h.2
    change ((‖∫ t in -R..R, swallowtailIntegrand x y z t‖ ^ 2 : ℝ) : ℂ).re =
      (2 * ∫ u, F u).re at H
    have hi : (∫ u, G u) = (∫ u, F u).re := integral_re hF
    rwa [Complex.ofReal_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, ← hi] at H
  rw [hreal, ← integral_add_compl measurableSet_Ioi hG, compl_Ioi, hneg]
  change 2 * _ = 4 * ∫ u in Ioi (0 : ℝ), G u
  ring

/-- Limiting real part of the quartic section. -/
private def swallowtailQuarticSectionLimit (x y z u : ℝ) : ℝ :=
  (swallowtailQuarticSectionFactor x z u *
    cuspoidIntegral 2 (swallowtailQuarticSectionArguments y z u)).re /
      swallowtailQuarticSectionScale u

/-- The real parts converge to the quartic limit. -/
private theorem tendsto_swallowtailSwappedSection_re (x y z : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun R => (swallowtailSwappedSection x y z R u).re) atTop
      (𝓝 (swallowtailQuarticSectionLimit x y z u)) := by
  have h := continuous_re.continuousAt.tendsto.comp (tendsto_swallowtailSwappedSection x y z hu)
  have he (f g : ℂ) (s : ℝ) : ((f / (s : ℂ)) * g).re = (f * g).re / s := by
    rw [div_mul_eq_mul_div, div_eq_mul_inv, ← ofReal_inv, mul_re]
    simp
    rw [div_eq_mul_inv]
  change Tendsto (fun R => (swallowtailSwappedSection x y z R u).re) atTop (𝓝 _) at h
  simpa only [swallowtailQuarticSectionLimit, he] using h

/-- The squared swallowtail modulus reduces to a real integral of limiting sections. -/
private theorem normSq_swallowtail_eq_integral_quarticSectionLimit (x y z : ℝ) :
    IntegrableOn (swallowtailQuarticSectionLimit x y z) (Ioi 0) ∧
    ‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 =
      4 * ∫ u in Ioi (0 : ℝ), swallowtailQuarticSectionLimit x y z u := by
  obtain ⟨B, _, hB⟩ :=
    exists_swallowtailQuarticSectionBound y z (1 + |z|) (by positivity)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (R u : ℝ) := (swallowtailSwappedSection x y z R u).re
  let G := swallowtailQuarticSectionLimit x y z
  let bound := swallowtailQuarticSectionMajorant y z B
  have hdom : Integrable bound μ :=
    (integrable_swallowtailQuarticSectionMajorant y z B).integrableOn
  have hF (R : ℝ) (hR : 0 ≤ R) : Integrable (F R) μ :=
    ((normSq_intervalIntegral_eq_integral_symmetricSquareSection
      (continuous_swallowtailIntegrand x y z) hR true).1.re).integrableOn
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun R => F R u) atTop (𝓝 (G u)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact tendsto_swallowtailSwappedSection_re x y z hu
  have hbound (R : ℝ) {u : ℝ} (hu : 0 < u) : ‖F R u‖ ≤ bound u :=
    (abs_re_le_norm _).trans (norm_swallowtailSwappedSection_le_majorant x y z B R hB hu)
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (μ := μ) (F := F) (f := G)
    ((eventually_ge_atTop 0).mono fun R hR => (hF R hR).aestronglyMeasurable)
    (Eventually.of_forall fun R => by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using hbound R hu)
    hdom hlim
  have hInt : Integrable G μ := by
    refine hdom.mono' ?_ ?_
    · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (fun n => (hF n (Nat.cast_nonneg n)).aestronglyMeasurable)
      filter_upwards [hlim] with u hu using hu.comp tendsto_natCast_atTop_atTop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hlim] with u hu ht
      exact le_of_tendsto' ht.norm (fun R => hbound R hu)
  refine ⟨hInt, ?_⟩
  have hsq := (tendsto_swallowtailIntegrand x y z).norm.pow 2
  have hdiff := (hDCT.const_mul 4).congr'
    (show ∀ᶠ R in (atTop : Filter ℝ),
      4 * (∫ u, F R u ∂μ) = ‖∫ t in -R..R, swallowtailIntegrand x y z t‖ ^ 2 by
      filter_upwards [eventually_ge_atTop 0] with R hR
      exact (normSq_swallowtail_eq_integral_swappedSection x y z R hR).symm)
  exact tendsto_nhds_unique hsq hdiff

/-- Real integrand of the final Pearcey representation. -/
private def swallowtailQuarticSectionFinalIntegrand (x y z u : ℝ) : ℝ :=
  (swallowtailQuarticSectionFactor x z u *
    cuspoidIntegral 2 (swallowtailQuarticSectionArguments y z u)).re / u ^ (1 / 4 : ℝ)

/-- Normalization identity for the limiting real section. -/
private theorem swallowtailQuarticSectionLimit_eq (x y z : ℝ) {u : ℝ} (hu : 0 < u) :
    4 * swallowtailQuarticSectionLimit x y z u =
      swallowtailQuarticSectionConstant * swallowtailQuarticSectionFinalIntegrand x y z u := by
  have he : swallowtailQuarticSectionConstant * swallowtailQuarticSectionScale u =
      4 * u ^ (1 / 4 : ℝ) := by
    rw [swallowtailQuarticSectionScale, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) hu.le,
      ← mul_assoc, swallowtailQuarticSectionConstant_mul_scale]
  have hs := swallowtailQuarticSectionScale_pos hu
  have hu' := Real.rpow_pos_of_pos hu (1 / 4 : ℝ)
  let a := (swallowtailQuarticSectionFactor x z u *
    cuspoidIntegral 2 (swallowtailQuarticSectionArguments y z u)).re
  change 4 * (a / swallowtailQuarticSectionScale u) =
    swallowtailQuarticSectionConstant * (a / u ^ (1 / 4 : ℝ))
  field_simp [hs.ne', hu'.ne']
  linear_combination -a * he

/-- Final quartic integral formula for the squared swallowtail modulus. -/
private theorem normSq_swallowtail_eq_integral_quartic (x y z : ℝ) :
    IntegrableOn (swallowtailQuarticSectionFinalIntegrand x y z) (Ioi 0) ∧
    ‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 =
      swallowtailQuarticSectionConstant * ∫ u in Ioi (0 : ℝ),
        swallowtailQuarticSectionFinalIntegrand x y z u := by
  have h := normSq_swallowtail_eq_integral_quarticSectionLimit x y z
  let c := swallowtailQuarticSectionConstant
  have hc : 0 < c := swallowtailQuarticSectionConstant_pos
  have hi : IntegrableOn (fun u => (4 / c) * swallowtailQuarticSectionLimit x y z u) (Ioi 0) :=
    h.1.const_mul (4 / c)
  have he (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      (4 / c) * swallowtailQuarticSectionLimit x y z u =
        swallowtailQuarticSectionFinalIntegrand x y z u := by
    have hu' : 0 < u := hu
    rw [div_mul_eq_mul_div, swallowtailQuarticSectionLimit_eq x y z hu',
      mul_div_cancel_left₀ _ hc.ne']
  refine ⟨hi.congr_fun he measurableSet_Ioi, ?_⟩
  rw [h.2, ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun _ hu => swallowtailQuarticSectionLimit_eq x y z hu)

/-- `|Ψ₃(x, y, z)|² = (2^{7/4}/5^{1/4}) ∫_0^∞ Re(e^{2iu(u⁴ + zu² + x)}
  Ψ₂((2^{7/4}/5^{1/4}) y u^{3/4}, √(2u/5)(3z + 10u²))) du/u^{1/4}` (DLMF 36.9.7). -/
@[dlmf 36.9.E7]
theorem normSq_cuspoidIntegral_three_eq_integral_re (x y z : ℝ) :
    IntegrableOn (fun u : ℝ => (exp (2 * I * u * (u ^ 4 + z * u ^ 2 + x)) * cuspoidIntegral 2
        ![(2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) * y * u ^ (3 / 4 : ℝ),
          Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)]).re / u ^ (1 / 4 : ℝ)) (Ioi 0) ∧
      ‖cuspoidIntegral 3 ![x, y, z]‖ ^ 2 = (2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) *
        ∫ u in Ioi (0 : ℝ), (exp (2 * I * u * (u ^ 4 + z * u ^ 2 + x)) * cuspoidIntegral 2
          ![(2 : ℝ) ^ (7 / 4 : ℝ) / (5 : ℝ) ^ (1 / 4 : ℝ) * y * u ^ (3 / 4 : ℝ),
            Real.sqrt (2 * u / 5) * (3 * z + 10 * u ^ 2)]).re / u ^ (1 / 4 : ℝ) := by
  exact normSq_swallowtail_eq_integral_quartic x y z

end DLMF.CoalescingSaddles
