/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.Definitions
public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Airy.IntegralRepresentations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import DLMF.Bessel.BesselIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Airy square as a Bessel integral

The product of two finite Airy integrals can be cut off on ellipses
`(u+v)^2 + 3(u-v)^2 < R^2` instead of squares. An integration by parts in the
larger coordinate controls the difference of the cutoffs. The variables
`u+v` and `√3(u-v)` turn the ellipse into a disk. Its polar-angle integral
is the order-zero Bessel function by the Jacobi–Anger integral. This gives
DLMF 9.11.3 including ordinary improper convergence.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology ComplexConjugate

namespace DLMF.Airy.BesselProduct

/-- Airy oscillatory kernel restricted to real arguments. -/
private def osc (x t : ℝ) : ℂ := IntegralRepresentation.oscillatory x (t : ℂ)

/-- Continuity in the real oscillation variable. -/
private theorem continuous_osc (x : ℝ) : Continuous (osc x) :=
  (IntegralRepresentation.continuous_oscillatory x).comp continuous_ofReal

/-- The real-axis kernel has unit modulus. -/
private theorem norm_osc (x t : ℝ) : ‖osc x t‖ = 1 := by
  rw [osc, IntegralRepresentation.oscillatory_ofReal, norm_exp_ofReal_mul_I]

/-- Reflection identity for the real-axis kernel. -/
private theorem osc_neg (x t : ℝ) : osc x (-t) = conj (osc x t) := by
  unfold osc
  rw [IntegralRepresentation.oscillatory_ofReal, IntegralRepresentation.oscillatory_ofReal]
  have h : (-t) ^ 3 / 3 + x * (-t) = -(t ^ 3 / 3 + x * t) := by ring
  rw [h, ← exp_conj, ofReal_neg, neg_mul, map_mul, conj_ofReal, conj_I, mul_neg]

/-- Derivative of the cubic oscillatory kernel. -/
private theorem hasDerivAt_osc (x t : ℝ) : HasDerivAt (osc x) (I * (t ^ 2 + x : ℝ) * osc
  x t) t := by
  let Φ (t : ℝ) := t ^ 3 / 3 + x * t
  have hp : HasDerivAt Φ (t ^ 2 + x) t := by
    have H := ((hasDerivAt_pow 3 t).div_const 3).add ((hasDerivAt_id t).const_mul x)
    refine H.congr_deriv ?_
    simp only [Nat.cast_ofNat, mul_one]
    ring
  have h := (Complex.ofRealCLM.hasDerivAt (x := Φ t)).scomp t hp
  have H := (h.mul_const I).cexp
  convert H using 1
  · funext u
    exact IntegralRepresentation.oscillatory_ofReal x u
  · simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, ofReal_one,
      Φ, osc, IntegralRepresentation.oscillatory_ofReal]
    ring

/-- Derivative of the reciprocal phase slope away from stationary points. -/
private theorem hasDerivAt_inversePhaseDerivative (x : ℝ) {t : ℝ} (ht : 0 < t ^ 2 + x) :
    HasDerivAt (fun u : ℝ => (u ^ 2 + x)⁻¹) (-(2 * t) / (t ^ 2 + x) ^ 2) t := by
  have h := ((hasDerivAt_pow 2 t).add_const x).inv ht.ne'
  simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one, neg_mul] using! h

/-- An elementary nonstationary phase bound on any positive interval. -/
private theorem norm_integral_osc_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ t in a..b, osc x t‖ ≤ 2 / (a ^ 2 + x) := by
  let g (t : ℝ) := (t ^ 2 + x)⁻¹
  let w (t : ℝ) := 2 * t / (t ^ 2 + x) ^ 2
  let P (t : ℝ) := (-I) * (g t : ℂ) * osc x t
  let D (t : ℝ) := I * (w t : ℂ) * osc x t
  have hT (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hNx (t : ℝ) (ht : 0 < t) : 0 < t ^ 2 + x := add_pos_of_pos_of_nonneg (by positivity) hx
  have hG (t : ℝ) (ht : 0 < t) : HasDerivAt g (-w t) t := by
    simpa only [w, neg_div] using hasDerivAt_inversePhaseDerivative x (hNx t ht)
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt P (osc x t + D t) t := by
    have H := (Complex.ofRealCLM.hasDerivAt (x := g t)).scomp t (hG t ht)
    refine ((H.const_mul (-I)).mul (hasDerivAt_osc x t)).congr_deriv ?_
    have hInv : ((g t : ℝ) : ℂ) * ((t ^ 2 + x : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, show g t * (t ^ 2 + x) = 1 from inv_mul_cancel₀ (hNx t ht).ne', ofReal_one]
    simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, ofReal_one,
      ofReal_neg, D]
    have hI : I * I = -1 := I_mul_I
    calc
      _ = I * (w t : ℂ) * osc x t -
          (I * I) * ((g t : ℂ) * ((t ^ 2 + x : ℝ) : ℂ)) * osc x t := by ring
      _ = _ := by rw [hInv, hI, mul_one, neg_one_mul, sub_neg_eq_add, add_comm]
  have hOsc : IntervalIntegrable (osc x) volume a b := (continuous_osc x).intervalIntegrable a b
  have hwc : ContinuousOn w (uIcc a b) := by
    refine (continuousOn_const.mul continuousOn_id).div
      (((continuousOn_id.pow 2).add continuousOn_const).pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (hNx t (hT t ht)).ne'
  have hDc : ContinuousOn D (uIcc a b) :=
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hwc)).mul
      (continuous_osc x).continuousOn
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (hT t ht)) (hOsc.add hDc.intervalIntegrable)
  rw [intervalIntegral.integral_add hOsc hDc.intervalIntegrable] at hEq
  have hW : (∫ t in a..b, w t) = g a - g b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (show HasDerivAt (-g) (w t) t from by
          simpa only [neg_neg] using (hG t (hT t ht)).neg))
      (show IntervalIntegrable w volume a b from hwc.intervalIntegrable)
    simpa only [Pi.neg_apply, neg_sub_neg] using h
  have hP (t : ℝ) (ht : 0 < t) : ‖P t‖ = g t := by
    simp only [P, norm_mul, norm_neg, norm_I, one_mul, norm_osc, mul_one, norm_real]
    exact Real.norm_of_nonneg (inv_nonneg.mpr (hNx t ht).le)
  have hN (t : ℝ) (ht : t ∈ Ioc a b) : ‖D t‖ ≤ w t := by
    have hPos := ha.trans ht.1
    simp only [D, norm_mul, norm_I, one_mul, norm_osc, mul_one, norm_real]
    rw [Real.norm_of_nonneg (by unfold w; positivity)]
  have hDI := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (Eventually.of_forall hN) (show IntervalIntegrable w volume a b from hwc.intervalIntegrable)
  rw [hW] at hDI
  have he : (∫ t in a..b, osc x t) = P b - P a - ∫ t in a..b, D t := by
    linear_combination hEq
  calc
    _ ≤ ‖P b - P a‖ + ‖∫ t in a..b, D t‖ := by rw [he]; exact norm_sub_le _ _
    _ ≤ (‖P b‖ + ‖P a‖) + (g a - g b) :=
      add_le_add (norm_sub_le _ _) hDI
    _ = _ := by
      rw [hP b (ha.trans_le hab), hP a ha]
      unfold g
      ring

/-- Quadratic form defining the elliptical truncation. -/
private def ellQuad (p : ℝ × ℝ) : ℝ := (p.1 + p.2) ^ 2 + 3 * (p.1 - p.2) ^ 2

/-- Expanded form of the elliptical quadratic form. -/
private theorem ellQuad_alt (u v : ℝ) : ellQuad (u, v) = 4 * (u ^ 2 - u * v + v ^ 2) := by
  unfold ellQuad
  ring

/-- Coordinate exchange preserves the quadratic form. -/
private theorem ellQuad_swap (p : ℝ × ℝ) : ellQuad p.swap = ellQuad p := by
  rcases p with ⟨u, v⟩
  simp only [ellQuad_alt, Prod.swap_prod_mk]
  ring

/-- Simultaneous negation preserves the quadratic form. -/
private theorem ellQuad_neg (u v : ℝ) : ellQuad (-u, -v) = ellQuad (u, v) := by
  simp only [ellQuad_alt]
  ring

/-- Continuity of the elliptical quadratic form. -/
private theorem continuous_ellQuad : Continuous ellQuad := by unfold ellQuad; fun_prop

/-- Closed square centered at the origin. -/
private def square (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R

/-- Open ellipse bounded by a level set of the quadratic form. -/
private def ellipse (R : ℝ) : Set (ℝ × ℝ) := {p | ellQuad p < R ^ 2}

/-- Measurability of the elliptical truncation. -/
private theorem measurable_ellipse (R : ℝ) : MeasurableSet (ellipse R) :=
  (isOpen_lt continuous_ellQuad continuous_const).measurableSet

/-- Containment of the ellipse in the centered square. -/
private theorem ellipse_subset_square {R : ℝ} (hR : 0 < R) : ellipse R ⊆ square R := by
  rintro ⟨u, v⟩ hp
  change ellQuad (u, v) < R ^ 2 at hp
  have h₁ : 3 * u ^ 2 ≤ ellQuad (u, v) := by rw [ellQuad_alt]; nlinarith [sq_nonneg (u - 2 * v)]
  have h₂ : 3 * v ^ 2 ≤ ellQuad (u, v) := by rw [ellQuad_alt]; nlinarith [sq_nonneg (v - 2 * u)]
  have h (t : ℝ) (ht : 3 * t ^ 2 < R ^ 2) : t ∈ Icc (-R) R := by
    refine ⟨?_, ?_⟩
    · by_contra! h
      have he := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ -t + R by linarith)
      nlinarith
    · by_contra! h
      have he := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ t + R by linarith)
      nlinarith
  exact ⟨h u (h₁.trans_lt hp), h v (h₂.trans_lt hp)⟩

/-- Positive horizontal slice of the tail with dominant first coordinate. -/
private def positiveSlice (R v : ℝ) : Set ℝ :=
  Icc 0 R ∩ {u | |v| ≤ u ∧ R ^ 2 ≤ ellQuad (u, v)}

/-- Compactness of the positive slice. -/
private theorem positiveSlice_isCompact (R v : ℝ) : IsCompact (positiveSlice R v) := by
  unfold positiveSlice
  have h : Continuous (fun u : ℝ => ellQuad (u, v)) :=
    continuous_ellQuad.comp (continuous_id.prodMk continuous_const)
  apply isCompact_Icc.inter_right
  exact (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const h)

/-- The positive slice is an interval in the order sense. -/
private theorem positiveSlice_ordConnected (R v : ℝ) : OrdConnected (positiveSlice R v) := by
  constructor
  intro a ha b hb u hu
  refine ⟨⟨ha.1.1.trans hu.1, hu.2.trans hb.1.2⟩, ha.2.1.trans hu.1, ha.2.2.trans ?_⟩
  have h₁ : 0 ≤ u - a := sub_nonneg.mpr hu.1
  have h₂ : 0 ≤ u + a - v := by
    linarith [le_abs_self v, ha.2.1, ha.1.1, hu.1]
  rw [ellQuad_alt, ellQuad_alt]
  nlinarith [mul_nonneg h₁ h₂]

/-- The positive slice begins at least one quarter of the radius from zero. -/
private theorem quarter_le_of_mem_positiveSlice {R v u : ℝ} (hR : 0 < R)
    (hu : u ∈ positiveSlice R v) : R / 4 ≤ u := by
  have hu₀ := hu.1.1
  have hv : |v| ≤ u := hu.2.1
  have hq : ellQuad (u, v) ≤ 12 * u ^ 2 := by
    have H := mul_le_mul_of_nonneg_left (neg_abs_le v) hu₀
    have H₂ := mul_le_mul_of_nonneg_left hv hu₀
    have H₃ : v ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [ellQuad_alt]
    nlinarith
  have hU := hu.2.2.trans hq
  by_contra! h
  have H := mul_pos (sub_pos.mpr h) (show 0 < R / 4 + u by positivity)
  nlinarith [sq_nonneg u]

/-- Oscillatory integral estimate on a positive slice. -/
private theorem norm_integral_positiveSlice_le {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (v : ℝ) :
    ‖∫ u in positiveSlice R v, osc x u‖ ≤ 32 / R ^ 2 := by
  let S := positiveSlice R v
  have hS : IsCompact S := positiveSlice_isCompact R v
  by_cases hn : S.Nonempty
  · obtain ⟨a, ha⟩ := hS.exists_isLeast hn
    obtain ⟨b, hb⟩ := hS.exists_isGreatest hn
    have e : S = Icc a b :=
      subset_antisymm (fun u hu => ⟨ha.2 hu, hb.2 hu⟩)
        ((positiveSlice_ordConnected R v).out ha.1 hb.1)
    have hab := ha.2 hb.1
    have haR : R / 4 ≤ a := quarter_le_of_mem_positiveSlice hR ha.1
    have ha₀ : 0 < a := (by positivity : 0 < R / 4).trans_le haR
    have hden : 0 < a ^ 2 + x := add_pos_of_pos_of_nonneg (by positivity) hx
    change ‖∫ u in S, osc x u‖ ≤ _
    rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine (norm_integral_osc_le hx ha₀ hab).trans ?_
    have hSq : (R / 4) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) haR 2
    apply (div_le_div_iff₀ hden (by positivity : 0 < R ^ 2)).mpr
    nlinarith
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    change ‖∫ u in S, osc x u‖ ≤ _
    rw [he, setIntegral_empty, norm_zero]
    positivity

/-- Horizontal slice of the tail with dominant absolute first coordinate. -/
private def largeSlice (R v : ℝ) : Set ℝ :=
  Icc (-R) R ∩ {u | |v| ≤ |u| ∧ R ^ 2 ≤ ellQuad (u, v)}

/-- Decompose a dominant slice into positive and reflected pieces. -/
private theorem largeSlice_union {R v : ℝ} (hR : 0 < R) :
    largeSlice R v = positiveSlice R v ∪ (fun u : ℝ => -u) ⁻¹' positiveSlice R (-v) := by
  ext u
  change ((-R ≤ u ∧ u ≤ R) ∧ |v| ≤ |u| ∧ R ^ 2 ≤ ellQuad (u, v)) ↔
    ((0 ≤ u ∧ u ≤ R) ∧ |v| ≤ u ∧ R ^ 2 ≤ ellQuad (u, v)) ∨
    ((0 ≤ -u ∧ -u ≤ R) ∧ |-v| ≤ -u ∧ R ^ 2 ≤ ellQuad (-u, -v))
  rw [abs_neg, ellQuad_neg]
  constructor
  · intro h
    rcases le_total 0 u with hu | hu
    · exact Or.inl ⟨⟨hu, h.1.2⟩, by simpa only [abs_of_nonneg hu] using h.2⟩
    · exact Or.inr ⟨⟨neg_nonneg.mpr hu, by linarith [h.1.1]⟩,
        by simpa only [abs_of_nonpos hu] using h.2⟩
  · intro h
    rcases h with h | h
    · exact ⟨⟨by linarith [h.1.1], h.1.2⟩, by simpa only [abs_of_nonneg h.1.1] using h.2⟩
    · have h₁ : u ≤ 0 := neg_nonneg.mp h.1.1
      exact ⟨⟨by linarith [h.1.2], h₁.trans hR.le⟩,
        by simpa only [abs_of_nonpos h₁] using h.2⟩

/-- Disjointness of the positive and reflected slices. -/
private theorem positiveSlice_neg_disjoint {R v : ℝ} (hR : 0 < R) :
    Disjoint (positiveSlice R v) ((fun u : ℝ => -u) ⁻¹' positiveSlice R (-v)) := by
  apply disjoint_left.mpr
  intro u hu hu'
  change -u ∈ positiveSlice R (-v) at hu'
  have hu₀ : u = 0 := le_antisymm (neg_nonneg.mp hu'.1.1) hu.1.1
  have h := hu.2
  rw [hu₀] at h
  have hv : v = 0 := abs_eq_zero.mp (le_antisymm h.1 (abs_nonneg _))
  change |v| ≤ 0 ∧ R ^ 2 ≤ ellQuad (0, v) at h
  rw [hv, ellQuad_alt] at h
  norm_num at h
  exact hR.ne' h

/-- Oscillatory integral bound for the full dominant slice. -/
private theorem norm_integral_largeSlice_le {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (v : ℝ) :
    ‖∫ u in largeSlice R v, osc x u‖ ≤ 64 / R ^ 2 := by
  let S := positiveSlice R v
  let T := positiveSlice R (-v)
  let N := (fun u : ℝ => -u) ⁻¹' T
  have hS : IsCompact S := positiveSlice_isCompact R v
  have hT : IsCompact T := positiveSlice_isCompact R (-v)
  have he : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).measurableEmbedding
  have hN : IsCompact N := (Homeomorph.neg ℝ).isCompact_preimage.mpr hT
  have hiS : IntegrableOn (osc x) S := (continuous_osc x).continuousOn.integrableOn_compact hS
  have hiN : IntegrableOn (osc x) N := (continuous_osc x).continuousOn.integrableOn_compact hN
  have htEq : (∫ u in N, osc x u) = ∫ u in T, osc x (-u) := by
    have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      he (fun u : ℝ => osc x (-u)) T
    simpa only [N, neg_neg] using H
  have htNorm : ‖∫ u in N, osc x u‖ = ‖∫ u in T, osc x u‖ := by
    rw [htEq]
    simp_rw [osc_neg]
    have hI : IntegrableOn (osc x) T := (continuous_osc x).continuousOn.integrableOn_compact hT
    have H := conjCLE.toContinuousLinearMap.integral_comp_comm hI
    rw [show (∫ u in T, conj (osc x u)) = conj (∫ u in T, osc x u) from H, norm_conj]
  rw [largeSlice_union hR, setIntegral_union (positiveSlice_neg_disjoint hR) hN.measurableSet
    hiS hiN]
  refine (norm_add_le _ _).trans ?_
  rw [htNorm]
  have h := add_le_add (norm_integral_positiveSlice_le hx hR v)
    (norm_integral_positiveSlice_le hx hR (-v))
  exact h.trans_eq (by ring)

/-- Product of Airy oscillations in two coordinates. -/
private def oscProduct (x : ℝ) (p : ℝ × ℝ) : ℂ := osc x p.1 * osc x p.2

/-- Joint continuity of the oscillatory product. -/
private theorem continuous_oscProduct (x : ℝ) : Continuous (oscProduct x) :=
  ((continuous_osc x).comp continuous_fst).mul ((continuous_osc x).comp continuous_snd)

/-- Measurability of the closed square. -/
private theorem measurable_square (R : ℝ) : MeasurableSet (square R) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Integrability of the oscillatory product on the square. -/
private theorem integrableOn_oscProduct_square (x R : ℝ) : IntegrableOn (oscProduct x) (square R) :=
  (continuous_oscProduct x).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Portion of the centered square outside the ellipse. -/
private def tailOutside (R : ℝ) : Set (ℝ × ℝ) := square R \ ellipse R

/-- Part of the tail where the first coordinate dominates. -/
private def dominantTail (R : ℝ) : Set (ℝ × ℝ) :=
  tailOutside R ∩ {p | |p.2| ≤ |p.1|}

/-- Measurability of the dominant part of the tail. -/
private theorem measurable_dominantTail (R : ℝ) : MeasurableSet (dominantTail R) :=
  ((measurable_square R).diff (measurable_ellipse R)).inter
    (isClosed_le continuous_snd.abs continuous_fst.abs).measurableSet

/-- Integrate the dominant part of the tail by horizontal slices. -/
private theorem integral_dominantTail_slice (x R : ℝ) :
    (∫ p in dominantTail R, oscProduct x p) =
      ∫ v in Icc (-R) R, osc x v * ∫ u in largeSlice R v, osc x u := by
  let k := (dominantTail R).indicator (oscProduct x)
  have hk : Integrable k := (integrable_indicator_iff (measurable_dominantTail R)).mpr
    ((integrableOn_oscProduct_square x R).mono_set (inter_subset_left.trans sdiff_subset))
  rw [← integral_indicator (measurable_dominantTail R)]
  change (∫ p : ℝ × ℝ, k p ∂(volume.prod volume)) = _
  rw [integral_prod_symm k hk]
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    by_cases hv : v ∈ Icc (-R) R
    · rw [indicator_of_mem hv]
      have hEq : (fun u : ℝ => k (u, v)) = (largeSlice R v).indicator
          (fun u : ℝ => osc x v * osc x u) := by
        funext u
        have hI : (u, v) ∈ dominantTail R ↔ u ∈ largeSlice R v := by
          change (((u ∈ Icc (-R) R ∧ v ∈ Icc (-R) R) ∧ ¬ ellQuad (u,v) < R^2) ∧ |v| ≤ |u|) ↔ _
          simp only [hv, and_true, not_lt, largeSlice, mem_inter_iff, mem_ofPred_eq]
          tauto
        by_cases hu : u ∈ largeSlice R v
        · simp only [k, indicator_of_mem (hI.mpr hu), indicator_of_mem hu, oscProduct,
            mul_comm (osc x u)]
        · simp only [k, indicator_of_notMem (fun h => hu (hI.mp h)), indicator_of_notMem hu]
      change (∫ u : ℝ, k (u, v)) = _
      rw [hEq, integral_indicator]
      · rw [integral_const_mul]
      · exact measurableSet_Icc.inter ((isClosed_le continuous_const continuous_abs).inter
          (isClosed_le continuous_const (continuous_ellQuad.comp
            (continuous_id.prodMk continuous_const)))).measurableSet
    · rw [indicator_of_notMem hv]
      have he (u : ℝ) : k (u, v) = 0 := by
        exact indicator_of_notMem (fun h => hv (by exact h.1.1.2)) _
      simp_rw [he, integral_zero]

/-- Bound the integral over the dominant part of the tail. -/
private theorem norm_integral_dominantTail_le {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    ‖∫ p in dominantTail R, oscProduct x p‖ ≤ 128 / R := by
  rw [integral_dominantTail_slice]
  have hi : IntegrableOn (fun _ : ℝ => 64 / R ^ 2) (Icc (-R) R) :=
    continuous_const.integrableOn_Icc
  have H := norm_integral_le_of_norm_le hi
    ((ae_restrict_mem (μ := volume) (measurableSet_Icc (a := -R) (b := R))).mono
      (fun v _ => show ‖osc x v * (∫ u in largeSlice R v, osc x u)‖ ≤ 64 / R ^ 2 from by
        rw [norm_mul, norm_osc, one_mul]
        exact norm_integral_largeSlice_le hx hR v))
  refine H.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  field_simp [hR.ne']
  ring

/-- The absolute coordinates are almost everywhere distinct. -/
private theorem ae_abs_fst_ne_abs_snd :
    ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), |p.1| ≠ |p.2| := by
  change ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), |p.1| ≠ |p.2|
  have hm : MeasurableSet {p : ℝ × ℝ | |p.1| ≠ |p.2|} :=
    (isOpen_ne_fun continuous_fst.abs continuous_snd.abs).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact Eventually.of_forall fun u => by
    have h₁ : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton u
    have h₂ : ∀ᵐ v : ℝ ∂volume, v ≠ -u := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (-u)
    filter_upwards [h₁, h₂] with v hv hv'
    intro he
    rcases abs_eq_abs.mp he.symm with h | h
    · exact hv h
    · exact hv' h

/-- Symmetry doubles the contribution of the dominant tail. -/
private theorem integral_tailOutside_eq_two (x R : ℝ) :
    (∫ p in tailOutside R, oscProduct x p) = 2 * ∫ p in dominantTail R, oscProduct x p := by
  let T := tailOutside R
  let D := dominantTail R
  let E := Prod.swap ⁻¹' D
  let k := oscProduct x
  have hT : MeasurableSet T := (measurable_square R).diff (measurable_ellipse R)
  have hD : MeasurableSet D := measurable_dominantTail R
  have hE : MeasurableSet E := hD.preimage measurable_swap
  have hPush : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hEmb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).measurableEmbedding
  have hSwap (p : ℝ × ℝ) : k p.swap = k p := mul_comm _ _
  have heu : (∫ p in E, k p) = ∫ p in D, k p := by
    simpa only [hSwap, E] using hPush.setIntegral_preimage_emb hEmb k D
  have hES : E ⊆ square R := by
    intro p hp
    change p.swap ∈ D at hp
    exact ⟨hp.1.1.2, hp.1.1.1⟩
  have hiD : IntegrableOn k D :=
    (integrableOn_oscProduct_square x R).mono_set (inter_subset_left.trans sdiff_subset)
  have hiE : IntegrableOn k E := (integrableOn_oscProduct_square x R).mono_set hES
  have H : T.indicator k =ᵐ[volume] fun p => D.indicator k p + E.indicator k p := by
    filter_upwards [ae_abs_fst_ne_abs_snd] with p hp
    have ht : p.swap ∈ T ↔ p ∈ T := by
      rcases p with ⟨a,b⟩
      change ((b ∈ Icc (-R) R ∧ a ∈ Icc (-R) R) ∧ ¬ ellQuad (b,a) < R ^ 2) ↔
        ((a ∈ Icc (-R) R ∧ b ∈ Icc (-R) R) ∧ ¬ ellQuad (a,b) < R ^ 2)
      rw [show ellQuad (b,a) = ellQuad (a,b) from ellQuad_swap (a,b)]
      tauto
    by_cases h : p ∈ T
    · by_cases h' : |p.2| ≤ |p.1|
      · have hd : p ∈ D := ⟨h, h'⟩
        have he : p ∉ E := fun he => hp (le_antisymm he.2 h')
        simp only [indicator_of_mem h, indicator_of_mem hd, indicator_of_notMem he, add_zero]
      · have hd : p ∉ D := fun he => h' he.2
        have he : p ∈ E := ⟨ht.mpr h, le_of_not_ge h'⟩
        simp only [indicator_of_mem h, indicator_of_notMem hd, indicator_of_mem he, zero_add]
    · have hd : p ∉ D := fun he => h he.1
      have he : p ∉ E := fun he => h (ht.mp he.1)
      simp only [indicator_of_notMem h, indicator_of_notMem hd, indicator_of_notMem he, add_zero]
  change (∫ p in T, k p) = 2 * ∫ p in D, k p
  rw [← integral_indicator hT, integral_congr_ae H,
    integral_add ((integrable_indicator_iff hD).mpr hiD) ((integrable_indicator_iff hE).mpr hiE),
    integral_indicator hD, integral_indicator hE, heu, two_mul]

/-- Bound the difference between the elliptical and square integrals. -/
private theorem dist_integral_ellipse_square_le {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    ‖(∫ p in ellipse R, oscProduct x p) - ∫ p in square R, oscProduct x p‖ ≤ 256 / R := by
  have hSub := ellipse_subset_square hR
  have hE := (integrableOn_oscProduct_square x R).mono_set hSub
  have hT := (integrableOn_oscProduct_square x R).mono_set (s := tailOutside R) sdiff_subset
  have he : tailOutside R ∪ ellipse R = square R := sdiff_union_of_subset hSub
  have hd : Disjoint (tailOutside R) (ellipse R) := disjoint_sdiff_left
  have H := setIntegral_union hd (measurable_ellipse R) hT hE
  rw [he] at H
  have hEq : (∫ p in ellipse R, oscProduct x p) - ∫ p in square R, oscProduct x p =
      -(∫ p in tailOutside R, oscProduct x p) := by
    linear_combination -H
  rw [hEq, norm_neg, integral_tailOutside_eq_two, norm_mul, Complex.norm_two]
  exact (mul_le_mul_of_nonneg_left (norm_integral_dominantTail_le hx hR) (by norm_num)).trans_eq
    (by ring)

/-- Limit of the symmetrically truncated Airy oscillation. -/
private theorem tendsto_integral_osc_symm (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, osc x t) atTop (𝓝 (2 * π * airyAi x)) := by
  have H := (airyAi_cos_integral x).tendsto.const_mul 2
  rw [← mul_assoc] at H
  apply H.congr
  intro R
  rw [IntegralRepresentation.integral_symm (osc x) (continuous_osc x),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => (IntegralRepresentation.oscillatory_add_neg
    x t).symm

/-- Limit of the product integral over expanding squares. -/
private theorem tendsto_integral_oscProduct_square (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ p in square R, oscProduct x p) atTop (𝓝 ((2 * π * airyAi x) ^ 2)) := by
  apply (tendsto_integral_osc_symm x).pow 2 |>.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hR' : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hR', ← integral_Icc_eq_integral_Ioc, sq]
  exact (setIntegral_prod_mul (osc x) (osc x) (Icc (-R) R) (Icc (-R) R)).symm

/-- Symmetric box cutoffs and elliptical cutoffs give the same oscillatory limit. -/
private theorem tendsto_integral_oscProduct_ellipse {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun R : ℝ => ∫ p in ellipse R, oscProduct x p) atTop (𝓝 ((2 * π * airyAi x) ^ 2)) := by
  let E (R : ℝ) := ∫ p in ellipse R, oscProduct x p
  let S (R : ℝ) := ∫ p in square R, oscProduct x p
  have hD : Tendsto (E - S) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => 256 / R) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact dist_integral_ellipse_square_le hx hR
  have hSq : Tendsto S atTop (𝓝 ((2 * π * airyAi x) ^ 2)) := tendsto_integral_oscProduct_square x
  have hL := hD.add hSq
  rw [zero_add] at hL
  exact hL.congr (fun R => sub_add_cancel (E R) (S R))

end DLMF.Airy.BesselProduct


namespace DLMF.Airy.BesselProduct

open DLMF.Core

/-- Open disk used to transform the elliptical integral. -/
private def disk (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

/-- Oscillatory kernel in the transformed disk coordinates. -/
private def diskKernel (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  exp (I * ((((p.1 ^ 2 + p.2 ^ 2) / 12 + x) * p.1 : ℝ) : ℂ))

/-- Measurability of the disk. -/
private theorem measurable_disk (R : ℝ) : MeasurableSet (disk R) := by
  apply (isOpen_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => R ^ 2)
    (by fun_prop) continuous_const).measurableSet

/-- The disk lies inside the centered square. -/
private theorem disk_subset_square {R : ℝ} (hR : 0 < R) : disk R ⊆ square R := by
  rintro ⟨s,t⟩ h
  change s ^ 2 + t ^ 2 < R ^ 2 at h
  have H (u : ℝ) (hu : u ^ 2 < R ^ 2) : u ∈ Icc (-R) R := by
    have hu₂ : |u| ^ 2 < R ^ 2 := by rw [sq_abs]; exact hu
    exact abs_le.mp ((pow_lt_pow_iff_left₀ (abs_nonneg _) hR.le two_ne_zero).mp hu₂).le
  exact ⟨H s (by linarith [sq_nonneg t]), H t (by linarith [sq_nonneg s])⟩

/-- Linear coordinate change recovering two variables from their sum and half-difference. -/
private def inverseShear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toEquiv := {
    toFun := fun p => (p.1 / 2 + p.2, p.1 / 2 - p.2)
    invFun := fun p => (p.1 + p.2, (p.1 - p.2) / 2)
    left_inv := fun p => by
      rcases p with ⟨x, y⟩
      exact Prod.ext (by ring) (by ring)
    right_inv := fun p => by
      rcases p with ⟨x, y⟩
      exact Prod.ext (by ring) (by ring)
  }
  measurable_toFun := by
    change Measurable (fun p : ℝ × ℝ => (p.1 / 2 + p.2, p.1 / 2 - p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × ℝ => (p.1 + p.2, (p.1 - p.2) / 2))
    fun_prop

/-- Explicit coordinates of the inverse shear. -/
private theorem inverseShear_apply (p : ℝ × ℝ) :
    inverseShear p = (p.1 / 2 + p.2, p.1 / 2 - p.2) := rfl

/-- The inverse shear preserves planar volume. -/
private theorem measurePreserving_inverseShear :
    MeasurePreserving inverseShear volume volume := by
  let μ : Measure ℝ := volume
  have h₁ : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + p.1 / 2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y => y + x / 2) (by fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_right μ (x / 2)).map_eq)
  have h₂ : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have h₃ := measurePreserving_prod_neg_add μ μ
  have hE : (fun p : ℝ × ℝ => inverseShear p) =
      (fun p : ℝ × ℝ => (p.1, -p.1 + p.2)) ∘ Prod.swap ∘ (fun p => (p.1, p.2 + p.1 / 2)) := by
    funext p
    rw [inverseShear_apply]
    simp only [Function.comp_def, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor <;> ring
  change MeasurePreserving (fun p : ℝ × ℝ => inverseShear p) (μ.prod μ) (μ.prod μ)
  rw [hE]
  exact h₃.comp (h₂.comp h₁)

/-- Change of scale in the second coordinate of a product integral. -/
private theorem integral_prod_scale_second (f : ℝ × ℝ → ℂ) (hf : Measurable f)
    (hi : Integrable f (volume.prod volume)) {c : ℝ} (hc : 0 < c) :
    (∫ p : ℝ × ℝ, f (p.1, c * p.2)) = (c⁻¹ : ℝ) * ∫ p : ℝ × ℝ, f p := by
  let g (p : ℝ × ℝ) := f (p.1, c * p.2)
  let μ : Measure ℝ := volume
  have hM : Measurable (fun p : ℝ × ℝ => (p.1, c * p.2)) := by fun_prop
  have hG : Measurable g := hf.comp hM
  have hA : AEStronglyMeasurable g (μ.prod μ) := hG.aestronglyMeasurable
  have hI : Integrable g (μ.prod μ) := by
    apply (integrable_prod_iff hA).mpr
    constructor
    · filter_upwards [hi.prod_right_ae] with x hx
      exact (integrable_comp_mul_left_iff (fun y : ℝ => f (x,y)) hc.ne').mpr hx
    · have h (x : ℝ) : (∫ y : ℝ, ‖g (x, y)‖) = c⁻¹ * ∫ y : ℝ, ‖f (x, y)‖ := by
        simpa only [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] using
          Measure.integral_comp_mul_left (fun y : ℝ => ‖f (x, y)‖) c
      exact (hi.integral_norm_prod_left.const_mul c⁻¹).congr
        (Eventually.of_forall fun x => (h x).symm)
  change (∫ p : ℝ × ℝ, g p ∂(volume.prod volume)) =
    (c⁻¹ : ℝ) * ∫ p : ℝ × ℝ, f p ∂(volume.prod volume)
  rw [integral_prod g hI, integral_prod f hi, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa only [abs_of_pos (inv_pos.mpr hc), Complex.real_smul] using
      Measure.integral_comp_mul_left (fun y : ℝ => f (x, y)) c

/-- Combine the two cubic phases after the linear change of variables. -/
private theorem phase_oscProduct (x u v : ℝ) :
    oscProduct x (u,v) =
      exp (I * ((((ellQuad (u,v) / 12 + x) * (u + v) : ℝ) : ℂ))) := by
  rw [oscProduct, osc, osc, IntegralRepresentation.oscillatory_ofReal,
    IntegralRepresentation.oscillatory_ofReal, ← exp_add]
  have h : (u ^ 3 / 3 + x * u) + (v ^ 3 / 3 + x * v) =
      (ellQuad (u,v) / 12 + x) * (u + v) := by rw [ellQuad_alt]; ring
  congr 1
  rw [mul_comm I, ← add_mul, ← ofReal_add, h]

/-- Transform the elliptical product integral to a disk integral. -/
private theorem integral_ellipse_eq_disk (x : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ p in ellipse R, oscProduct x p) =
      ((2 * Real.sqrt 3 : ℝ)⁻¹ : ℝ) * ∫ p in disk R, diskKernel x p := by
  let c : ℝ := 2 * Real.sqrt 3
  have hc : 0 < c := by dsimp [c]; positivity
  let F := (disk R).indicator (diskKernel x)
  have hc₂ : c ^ 2 = 12 := by
    unfold c
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hC : Continuous (diskKernel x) := by unfold diskKernel; fun_prop
  have hF : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff (measurable_disk R)).mpr
      ((hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (disk_subset_square hR))
  have hFm : Measurable F := hC.measurable.indicator (measurable_disk R)
  have hE (p : ℝ × ℝ) :
      (ellipse R).indicator (oscProduct x) (inverseShear p) = F (p.1, c * p.2) := by
    rcases p with ⟨s,t⟩
    rw [inverseShear_apply]
    have hQ : ellQuad (s / 2 + t, s / 2 - t) = s ^ 2 + (c * t) ^ 2 := by
      rw [ellQuad_alt, mul_pow, hc₂]
      ring
    have hM : (s / 2 + t, s / 2 - t) ∈ ellipse R ↔ (s, c * t) ∈ disk R := by
      change ellQuad (s / 2 + t, s / 2 - t) < R ^ 2 ↔ s ^ 2 + (c * t) ^ 2 < R ^ 2
      rw [hQ]
    by_cases h : (s, c * t) ∈ disk R
    · rw [indicator_of_mem (hM.mpr h)]
      change oscProduct x _ = (disk R).indicator (diskKernel x) (s, c * t)
      rw [indicator_of_mem h, phase_oscProduct, hQ, diskKernel]
      congr 1
      rw [show s / 2 + t + (s / 2 - t) = s by ring]
    · rw [indicator_of_notMem (fun hh => h (hM.mp hh))]
      exact (indicator_of_notMem h _).symm
  rw [← integral_indicator (measurable_ellipse R), ← integral_indicator (measurable_disk R)]
  rw [← measurePreserving_inverseShear.integral_comp' ((ellipse R).indicator (oscProduct x))]
  simp_rw [hE]
  exact integral_prod_scale_second F hFm hF hc

/-- Evaluate the angular integral by the Bessel J representation. -/
private theorem integral_angle_eq_besselJ (z : ℂ) :
    (∫ θ in (-π : ℝ)..π, exp (I * z * Real.cos θ)) = 2 * π * Complex.besselJ 0 z := by
  let f (θ : ℝ) := exp (I * z * Real.sin θ)
  have hP : Function.Periodic f (2 * π) := fun θ => by
    simp only [f, Real.sin_add_two_pi]
  have H := hP.intervalIntegral_add_eq (-π / 2) 0
  have h : (∫ θ in (-π : ℝ)..π, exp (I * z * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..2 * π, f θ := by
    have hShift := intervalIntegral.integral_comp_add_right (a := -π) (b := π) f (π / 2)
    simp_rw [f, Real.sin_add_pi_div_two] at hShift
    have h₁ : -π + π / 2 = -π / 2 := by ring
    have h₂ : π + π / 2 = -π / 2 + 2 * π := by ring
    rw [h₁, h₂] at hShift
    simpa only [zero_add, f] using hShift.trans H
  have hb := DLMF.Bessel.besselJ_int_eq_integral_exp 0 z
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [h]
  simp only [Int.cast_zero, zero_mul, sub_zero, one_div] at hb
  change _ = (2 * π) * Complex.besselJ 0 z
  have he (θ : ℝ) : f θ = exp (I * (z * sin (θ : ℂ))) := by
    change exp (I * z * Real.sin θ) = _
    rw [ofReal_sin, mul_assoc]
  simp_rw [he]
  rw [hb, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- Disk kernel in polar coordinates including the radial Jacobian. -/
private def polarKernel (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * exp (I * (((p.1 : ℂ)^3 / 12) + (x : ℂ) * p.1) * Real.cos p.2)

/-- Identify the polar integrand after substitution. -/
private theorem polarKernel_eq (x : ℝ) (p : ℝ × ℝ) :
    p.1 • diskKernel x (polarCoord.symm p) = polarKernel x p := by
  rcases p with ⟨r, θ⟩
  rw [polarCoord_symm_apply, diskKernel, polarKernel, Complex.real_smul]
  have hQ : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hQ]
  push_cast
  congr 2
  ring

/-- Express the disk integral as a radial Bessel integral. -/
private theorem integral_disk_bessel (x : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ p in disk R, diskKernel x p) =
      (2 * π : ℂ) * ∫ r in (0 : ℝ)..R,
        Complex.besselJ 0 ((r : ℂ) ^ 3 / 12 + x * r) * r := by
  let S : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-π) π
  let T : Set (ℝ × ℝ) := {p | p.1 < R}
  have hT : MeasurableSet T := continuous_fst.measurable measurableSet_Iio
  rw [← integral_indicator (measurable_disk R), ← integral_comp_polarCoord_symm,
    polarCoord_target]
  have H : EqOn (fun p : ℝ × ℝ => p.1 • (disk R).indicator (diskKernel x) (polarCoord.symm p))
      (T.indicator (polarKernel x)) (Ioi 0 ×ˢ Ioo (-π) π) := by
    rintro ⟨r,θ⟩ hr
    have hr₀ : 0 < r := hr.1
    have hEq : (polarCoord.symm (r,θ)) ∈ disk R ↔ r < R := by
      rw [polarCoord_symm_apply]
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < R ^ 2 ↔ r < R
      have hQ : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
          _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hQ, pow_lt_pow_iff_left₀ hr₀.le hR.le two_ne_zero]
    change r • (disk R).indicator (diskKernel x) (polarCoord.symm (r, θ)) =
      T.indicator (polarKernel x) (r, θ)
    by_cases h : r < R
    · rw [indicator_of_mem (hEq.mpr h), indicator_of_mem (show (r,θ) ∈ T from h)]
      exact polarKernel_eq x (r, θ)
    · rw [indicator_of_notMem (fun he => h (hEq.mp he)),
        indicator_of_notMem (show (r,θ) ∉ T from h), smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) H, setIntegral_indicator hT]
  have hSet : (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ T = S := by
    ext p
    change ((0 < p.1 ∧ -π < p.2 ∧ p.2 < π) ∧ p.1 < R) ↔
      (0 < p.1 ∧ p.1 < R) ∧ -π < p.2 ∧ p.2 < π
    tauto
  rw [hSet]
  have hi : IntegrableOn (polarKernel x) S := by
    have hC : Continuous (polarKernel x) := by unfold polarKernel; fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π, polarKernel x p ∂(volume.prod volume)) = _
  rw [setIntegral_prod (polarKernel x) hi, intervalIntegral.integral_of_le hR.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  let z : ℂ := (r : ℂ) ^ 3 / 12 + x * r
  change (∫ θ in Ioo (-π) π, (r : ℂ) * exp (I * z * Real.cos θ)) =
    (2 * π) * (Complex.besselJ 0 z * r)
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    integral_angle_eq_besselJ]
  ring

/-- DLMF 9.11.3 by a change from the product of two Airy integrals to elliptical polar
coordinates. -/
theorem hasIntegralAtTop_airyAi_sq_bessel {x : ℝ} (hx : 0 ≤ x) :
    HasIntegralAtTop (fun t : ℝ => Complex.besselJ 0 ((t : ℂ) ^ 3 / 12 + x * t) * t)
      0 (4 * π * Real.sqrt 3 * airyAi x ^ 2) := by
  have hJ : Continuous (Complex.besselJ 0) := by
    have h := (Complex.analyticOnNhd_besselJ_int 0).continuousOn
    rw [continuousOn_univ] at h
    simpa only [Int.cast_zero] using h
  have hF : Continuous (fun t : ℝ => Complex.besselJ 0 ((t : ℂ) ^ 3 / 12 + x * t) * t) :=
    (hJ.comp (by fun_prop)).mul continuous_ofReal
  refine ⟨fun _ _ => hF.intervalIntegrable _ _, ?_⟩
  have hLim := (tendsto_integral_oscProduct_ellipse hx).const_mul ((Real.sqrt 3 : ℂ) / π)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hv : ((Real.sqrt 3 : ℂ) / π) * ((2 * π * airyAi x) ^ 2) =
      4 * π * Real.sqrt 3 * airyAi x ^ 2 := by field_simp [hπ]; ring
  rw [hv] at hLim
  apply hLim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [integral_ellipse_eq_disk x hR, integral_disk_bessel x hR, ofReal_inv, ofReal_mul,
    ofReal_ofNat]
  field_simp [hπ, hs]

end DLMF.Airy.BesselProduct
