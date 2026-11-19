/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonOrthogonality
import DLMF.OrthogonalPolynomials.QFamilies.ContinuousQHermite
import DLMF.QSeries.Basic.ProductAnalyticity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-!
# The Askey–Wilson beta integral

For a positive real base, degree-one Askey–Wilson orthogonality makes the beta integral,
multiplied by its reciprocal product factor, invariant under a geometric parameter shift.
Continuity allows successive shifts to remove all four parameters. The degree-zero
continuous q-Hermite norm evaluates the resulting integral.

The paired weight is jointly analytic in the complex base and angle along every real
integration interval. TauCeti's compact analytic-integral theorem gives holomorphic base
dependence; Mathlib's identity principle extends the evaluation to the full complex unit
disk, including zero. No evaluation of a beta integral is used in the orthogonality proof.
-/

public noncomputable section
open Complex Set Metric MeasureTheory Filter DLMF.QSeries DLMF.OrthogonalPolynomials
open scoped Topology
namespace DLMF.QHypergeometric.AskeyWilsonBetaIntegral
/-- The angular Askey–Wilson weight. -/
private def angularWeight (a b c d q : ℂ) (θ : ℝ) : ℂ :=
  pairedShiftedFactorial 1 q (2 * θ) /
    (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
      pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ)
/-- The defining formula for `angularWeight`. -/
private theorem angularWeight_def (a b c d q : ℂ) (θ : ℝ) :
    angularWeight a b c d q θ =
    pairedShiftedFactorial 1 q (2 * θ) /
      (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
        pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ) := by
  simp only [angularWeight]

/-- The angular Askey–Wilson beta integral. -/
private def betaIntegral (a b c d q : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, angularWeight a b c d q θ
/-- The defining formula for `betaIntegral`. -/
private theorem betaIntegral_def (a b c d q : ℂ) :
    betaIntegral a b c d q =
    ∫ θ in (0 : ℝ)..Real.pi, angularWeight a b c d q θ := by
  simp only [betaIntegral]

/-- Continuity of the Askey–Wilson weight. -/
private theorem continuous_angularWeight {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    Continuous (angularWeight a b c d q) := by
  apply ((continuous_pairedShiftedFactorial 1 hq).comp (by fun_prop)).div
    ((((continuous_pairedShiftedFactorial a hq).mul (continuous_pairedShiftedFactorial b hq)).mul
      (continuous_pairedShiftedFactorial c hq)).mul (continuous_pairedShiftedFactorial d hq))
  intro θ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pairedShiftedFactorial_ne_zero ha hq θ)
    (pairedShiftedFactorial_ne_zero hb hq θ)) (pairedShiftedFactorial_ne_zero hc hq θ))
      (pairedShiftedFactorial_ne_zero hd hq θ)

/-- Shifting one parameter cancels its two first shifted-factorial factors. -/
private theorem angularWeight_mul_parameter {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (θ : ℝ) :
    angularWeight (a * q) b c d q θ = angularWeight a b c d q θ *
      ((1 - a * exp (I * θ)) * (1 - a / exp (I * θ))) := by
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt ha
  have hp : pairedShiftedFactorial a q θ =
      ((1 - a * exp (I * θ)) * (1 - a / exp (I * θ))) *
        pairedShiftedFactorial (a * q) q θ := by
    simp only [pairedShiftedFactorial_def]
    rw [qPochhammerInf_shift (a := a * exp (I * θ)) hq,
      qPochhammerInf_shift (a := a * exp (-I * θ)) hq]
    rw [show a * exp (I * θ) * q = (a * q) * exp (I * θ) by ring,
      show a * exp (-I * θ) * q = (a * q) * exp (-I * θ) by ring,
      neg_mul, exp_neg]
    simp only [div_eq_mul_inv]
    ring
  have hfactor : (1 - a * exp (I * θ)) * (1 - a / exp (I * θ)) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hp
    exact pairedShiftedFactorial_ne_zero ha hq θ hp
  unfold angularWeight
  rw [hp]
  have hAlg (N B C D E F : ℂ) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
      (hE : E ≠ 0) (hF : F ≠ 0) : N / (B * C * D * E) =
        N / ((F * B) * C * D * E) * F := by
    field_simp
  exact hAlg _ _ _ _ _ _ (pairedShiftedFactorial_ne_zero haq hq θ)
    (pairedShiftedFactorial_ne_zero hb hq θ)
    (pairedShiftedFactorial_ne_zero hc hq θ) (pairedShiftedFactorial_ne_zero hd hq θ) hfactor

/-- Degree-one orthogonality gives the first-parameter beta-integral shift. -/
private theorem betaIntegral_mul_parameter {a b c d : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    (1 - a * b * c * d) * betaIntegral (a * q) b c d q =
      ((1 - a * b) * (1 - a * c) * (1 - a * d)) * betaIntegral a b c d q := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hqC : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hqC1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq1.ne
  have hnot (u : ℂ) (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
    intro he
    have hu1 := (sub_eq_zero.mp he).symm
    rw [hu1, norm_one] at hu
    exact lt_irrefl 1 hu
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hab := hnot _ (hnorm a b ha hb)
  have hac := hnot _ (hnorm a c ha hc)
  have had := hnot _ (hnorm a d ha hd)
  let C : ℂ := (1 - a * b * c * d) / ((1 - a * b) * (1 - a * c) * (1 - a * d))
  have hpoly (z : ℂ) : askeyWilsonLaurent a b c d q 1 z =
      1 - C * ((1 - a * z) * (1 - a / z)) := by
    dsimp only [C]
    simp only [askeyWilsonLaurent, terminatingBasicHypergeometric, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, qPochhammer_succ, qPochhammer_zero, pow_zero, pow_one,
      List.length_cons, List.length_nil, mul_one, one_mul, one_div]
    norm_num
    field_simp [hqC, sub_ne_zero.mpr hqC1.symm, hab, hac, had]
    ring
  have hi := (continuous_angularWeight hq ha hb hc hd).intervalIntegrable (μ := volume) 0 Real.pi
  have hiq := (continuous_angularWeight hq (hnorm a q ha hq) hb hc hd).intervalIntegrable
    (μ := volume) 0 Real.pi
  have ht := integral_askeyWilsonLaurent_mul_eq_zero hq0 hq1 ha hb hc hd
    (m := 0) (n := 1) (by omega)
  have hz (z : ℂ) : askeyWilsonLaurent a b c d q 0 z = 1 := by
    simp [askeyWilsonLaurent, terminatingBasicHypergeometric, qPochhammer_zero]
  simp only [hz, one_mul] at ht
  have hcalc :
      (∫ θ in (0 : ℝ)..Real.pi, askeyWilsonLaurent a b c d q 1 (exp (I * θ)) *
        angularWeight a b c d q θ) = betaIntegral a b c d q -
          C * betaIntegral (a * q) b c d q := by
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, angularWeight a b c d q θ -
          C * angularWeight (a * q) b c d q θ := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        rw [hpoly,
          angularWeight_mul_parameter hq ha hb hc hd]
        dsimp only [C]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hi (hiq.const_mul C),
          intervalIntegral.integral_const_mul]
        rfl
  have he : betaIntegral a b c d q - C * betaIntegral (a * q) b c d q = 0 :=
    hcalc.symm.trans ht
  dsimp only [C] at he
  field_simp [hab, hac, had] at he
  linear_combination -he

/-- Continuity of the beta integral in its first parameter in the unit disk. -/
private theorem continuousOn_betaIntegral_left {b c d q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    ContinuousOn (fun a : ℂ => betaIntegral a b c d q) (ball 0 1) := by
  let U := ball (0 : ℂ) 1
  let _ : LocallyCompactSpace U := isOpen_ball.locallyCompactSpace
  have hP := (differentiable_qPochhammerInf_left hq).continuous
  have hplus : Continuous (fun p : U × ℝ =>
      qPochhammerInf ((p.1 : ℂ) * exp (I * p.2)) q) := hP.comp (by fun_prop)
  have hminus : Continuous (fun p : U × ℝ =>
      qPochhammerInf ((p.1 : ℂ) * exp (-I * p.2)) q) := hP.comp (by fun_prop)
  have hnum : Continuous (fun p : U × ℝ => pairedShiftedFactorial 1 q (2 * p.2)) :=
    (continuous_pairedShiftedFactorial 1 hq).comp (by fun_prop)
  have hweight : Continuous (Function.uncurry
      (fun a : U => fun θ : ℝ => angularWeight a b c d q θ)) := by
    dsimp only [Function.uncurry, angularWeight]
    apply hnum.div
      ((((hplus.mul hminus).mul ((continuous_pairedShiftedFactorial b hq).comp continuous_snd)).mul
        ((continuous_pairedShiftedFactorial c hq).comp continuous_snd)).mul
        ((continuous_pairedShiftedFactorial d hq).comp continuous_snd))
    intro p
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pairedShiftedFactorial_ne_zero (mem_ball_zero_iff.mp p.1.property) hq p.2)
      (pairedShiftedFactorial_ne_zero hb hq p.2)) (pairedShiftedFactorial_ne_zero hc hq p.2))
        (pairedShiftedFactorial_ne_zero hd hq p.2)
  have hI := continuous_parametric_integral_of_continuous (μ := volume) hweight
    (s := Icc (0 : ℝ) Real.pi) isCompact_Icc
  rw [continuousOn_iff_continuous_domRestrict, Set.domRestrict_def]
  simpa only [betaIntegral, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Icc_eq_integral_Ioc, U] using hI

/-- The reciprocal product factor of the Askey–Wilson beta integral. -/
private def normalizer (a b c d q : ℂ) : ℂ :=
  qPochhammerInf (a * b) q * qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
    qPochhammerInf (b * c) q * qPochhammerInf (b * d) q * qPochhammerInf (c * d) q /
      qPochhammerInf (a * b * c * d) q
/-- The defining formula for `normalizer`. -/
private theorem normalizer_def (a b c d q : ℂ) :
    normalizer a b c d q =
    qPochhammerInf (a * b) q * qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
      qPochhammerInf (b * c) q * qPochhammerInf (b * d) q * qPochhammerInf (c * d) q /
        qPochhammerInf (a * b * c * d) q := by
  simp only [normalizer]

/-- The normalized beta integral. -/
private def normalizedIntegral (a b c d q : ℂ) : ℂ :=
  betaIntegral a b c d q * normalizer a b c d q
/-- The defining formula for `normalizedIntegral`. -/
private theorem normalizedIntegral_def (a b c d q : ℂ) :
    normalizedIntegral a b c d q =
    betaIntegral a b c d q * normalizer a b c d q := by
  simp only [normalizedIntegral]

/-- The normalized beta integral is invariant under a first-parameter shift. -/
private theorem normalizedIntegral_mul_parameter {a b c d : ℂ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    normalizedIntegral (a * q) b c d q = normalizedIntegral a b c d q := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hT := hnorm _ d (hnorm _ c (hnorm a b ha hb) hc) hd
  have hTq := hnorm _ q hT hq
  have hnot (u : ℂ) (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
    intro he
    have hu1 := (sub_eq_zero.mp he).symm
    rw [hu1, norm_one] at hu
    exact lt_irrefl 1 hu
  have hab := hnot _ (hnorm a b ha hb)
  have hac := hnot _ (hnorm a c ha hc)
  have had := hnot _ (hnorm a d ha hd)
  have ht := hnot _ hT
  have hN : ((1 - a * b) * (1 - a * c) * (1 - a * d)) *
      normalizer (a * q) b c d q = (1 - a * b * c * d) * normalizer a b c d q := by
    unfold normalizer
    rw [show a * (q : ℂ) * b = (a * b) * q by ring,
      show a * (q : ℂ) * c = (a * c) * q by ring,
      show a * (q : ℂ) * d = (a * d) * q by ring,
      show a * b * (q : ℂ) * c * d = (a * b * c * d) * q by ring,
      qPochhammerInf_shift (a := a * b) hq,
      qPochhammerInf_shift (a := a * c) hq,
      qPochhammerInf_shift (a := a * d) hq,
      qPochhammerInf_shift (a := a * b * c * d) hq]
    field_simp [ht, qPochhammerInf_ne_zero_of_norm_lt_one hTq hq]
  have hI := betaIntegral_mul_parameter hq0 hq1 ha hb hc hd
  have hprod : ((1 - a * b) * (1 - a * c) * (1 - a * d)) *
      (normalizedIntegral (a * q) b c d q - normalizedIntegral a b c d q) = 0 := by
    dsimp only [normalizedIntegral]
    linear_combination betaIntegral (a * q) b c d q * hN + normalizer a b c d q * hI
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (mul_ne_zero hab hac) had))

/-- Continuity of the product normalizer in its first parameter. -/
private theorem continuousOn_normalizer_left {b c d q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    ContinuousOn (fun a : ℂ => normalizer a b c d q) (ball 0 1) := by
  have hP := (differentiable_qPochhammerInf_left hq).continuous
  have hnum : Continuous (fun a : ℂ => qPochhammerInf (a * b) q *
      qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
        qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
          qPochhammerInf (c * d) q) :=
    (((((hP.comp (by fun_prop)).mul (hP.comp (by fun_prop))).mul
      (hP.comp (by fun_prop))).mul continuous_const).mul continuous_const).mul continuous_const
  apply hnum.continuousOn.div (hP.comp (by fun_prop)).continuousOn
  intro a ha
  apply qPochhammerInf_ne_zero_of_norm_lt_one _ hq
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  exact hnorm _ _ (hnorm _ _ (hnorm _ _ (mem_ball_zero_iff.mp ha) hb) hc) hd
/-- Continuity of the normalized beta integral in its first parameter. -/
private theorem continuousOn_normalizedIntegral_left {b c d q : ℂ} (hq : ‖q‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    ContinuousOn (fun a : ℂ => normalizedIntegral a b c d q) (ball 0 1) :=
  (continuousOn_betaIntegral_left hq hb hc hd).mul
    (continuousOn_normalizer_left hq hb hc hd)
/-- Iterating the parameter shift reduces the normalized integral to a zero parameter. -/
private theorem normalizedIntegral_eq_zero_left {a b c d : ℂ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    normalizedIntegral a b c d q = normalizedIntegral 0 b c d q := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hnorm (k : ℕ) : ‖a * (q : ℂ) ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt ha
  have hi (k : ℕ) : normalizedIntegral (a * (q : ℂ) ^ k) b c d q =
      normalizedIntegral a b c d q := by
    induction k with
    | zero => simp only [pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc,
        normalizedIntegral_mul_parameter hq0 hq1 (hnorm k) hb hc hd, ih]
  have hlim : Tendsto (fun k : ℕ => a * (q : ℂ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have ht := ((continuousOn_normalizedIntegral_left hq hb hc hd).continuousAt
    (isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ ball 0 1))).tendsto.comp hlim
  have he : (fun k : ℕ => normalizedIntegral (a * (q : ℂ) ^ k) b c d q) =
      (fun _ : ℕ => normalizedIntegral a b c d q) := funext hi
  dsimp only [Function.comp_def] at ht
  rw [he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Cyclic permutation of the beta-integral parameters. -/
private theorem betaIntegral_rotate (a b c d q : ℂ) :
    betaIntegral a b c d q = betaIntegral b c d a q := by
  unfold betaIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [angularWeight]
  ring
/-- Cyclic permutation of the product normalizer. -/
private theorem normalizer_rotate (a b c d q : ℂ) : normalizer a b c d q =
    normalizer b c d a q := by
  unfold normalizer
  rw [show b * c * d * a = a * b * c * d by ring,
    mul_comm b a, mul_comm c a, mul_comm d a]
  ring
/-- Cyclic permutation of the normalized integral. -/
private theorem normalizedIntegral_rotate (a b c d q : ℂ) :
    normalizedIntegral a b c d q = normalizedIntegral b c d a q := by
  dsimp only [normalizedIntegral]
  rw [betaIntegral_rotate, normalizer_rotate]
/-- Successive geometric shifts remove all four parameters. -/
private theorem normalizedIntegral_eq_zero_parameters {a b c d : ℂ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    normalizedIntegral a b c d q = normalizedIntegral 0 0 0 0 q := by
  have hz : ‖(0 : ℂ)‖ < 1 := by norm_num
  calc
    _ = normalizedIntegral 0 b c d q := normalizedIntegral_eq_zero_left hq0 hq1 ha hb hc hd
    _ = normalizedIntegral b c d 0 q := normalizedIntegral_rotate _ _ _ _ _
    _ = normalizedIntegral 0 c d 0 q := normalizedIntegral_eq_zero_left hq0 hq1 hb hc hd hz
    _ = normalizedIntegral c d 0 0 q := normalizedIntegral_rotate _ _ _ _ _
    _ = normalizedIntegral 0 d 0 0 q := normalizedIntegral_eq_zero_left hq0 hq1 hc hd hz hz
    _ = normalizedIntegral d 0 0 0 q := normalizedIntegral_rotate _ _ _ _ _
    _ = normalizedIntegral 0 0 0 0 q := normalizedIntegral_eq_zero_left hq0 hq1 hd hz hz hz

/-- The zero-parameter paired weight is the squared absolute-value q-Hermite weight. -/
private theorem angularWeight_zero (q θ : ℝ) : angularWeight 0 0 0 0 q θ =
    (‖qPochhammerInf (exp (2 * I * θ)) q‖ ^ 2 : ℝ) := by
  have hzero : qPochhammerInf 0 q = 1 := by simp [qPochhammerInf]
  have hconj : (starRingEnd ℂ) (exp (2 * I * θ)) = exp (-I * ((2 * θ : ℝ) : ℂ)) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, conj_I, conj_ofReal, ofReal_mul, ofReal_ofNat]
    ring
  have he : exp (I * ((2 * θ : ℝ) : ℂ)) = exp (2 * I * θ) := by
    congr 1
    push_cast
    ring
  have hP : qPochhammerInf (exp (-I * ((2 * θ : ℝ) : ℂ))) q =
      (starRingEnd ℂ) (qPochhammerInf (exp (2 * I * θ)) q) := by
    rw [conj_qPochhammerInf, conj_ofReal, hconj]
  simp only [angularWeight, pairedShiftedFactorial_def, zero_mul,
    hzero, one_mul, div_one, he, hP, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
/-- The zero-parameter normalized beta integral follows from degree-zero q-Hermite norm. -/
private theorem normalizedIntegral_zero_parameters {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    normalizedIntegral 0 0 0 0 q = 2 * Real.pi / qPochhammerInf q q := by
  have hzero : qPochhammerInf 0 q = 1 := by simp [qPochhammerInf]
  have hz (θ : ℝ) : continuousQHermiteLaurent q 0 (exp (I * θ)) = 1 := by
    simp [continuousQHermiteLaurent, qGegenbauer, qPochhammer_zero]
  have h := continuousQHermite_orthogonality hq0 hq1 0 0
  simp only [hz, one_mul, ite_true, Nat.zero_add, pow_one] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : betaIntegral 0 0 0 0 q = 2 * Real.pi / qPochhammerInf q q := by
    dsimp only [betaIntegral]
    simp_rw [angularWeight_zero]
    field_simp [hpi] at h ⊢
    linear_combination h
  simpa only [normalizedIntegral, normalizer, zero_mul, hzero,
    one_mul, div_one, mul_one] using hI

/-- The Askey–Wilson beta integral for a positive real base and arbitrary complex parameters. -/
private theorem betaIntegral_eq {a b c d : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    betaIntegral a b c d q =
      2 * Real.pi * qPochhammerInf (a * b * c * d) q /
        (qPochhammerInf q q * qPochhammerInf (a * b) q *
          qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
          qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
          qPochhammerInf (c * d) q) := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hP (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : qPochhammerInf (u * v) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (hnorm u v hu hv) hq
  have hT := qPochhammerInf_ne_zero_of_norm_lt_one
    (hnorm _ d (hnorm _ c (hnorm a b ha hb) hc) hd) hq
  have hQ := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h := (normalizedIntegral_eq_zero_parameters hq0 hq1 ha hb hc hd).trans
    (normalizedIntegral_zero_parameters hq0 hq1)
  dsimp only [normalizedIntegral, normalizer] at h
  field_simp [hP a b ha hb, hP a c ha hc, hP a d ha hd, hP b c hb hc,
    hP b d hb hd, hP c d hc hd, hT, hQ] at h ⊢
  linear_combination h

/-- The paired weight extended to a complex angle and complex base. -/
private def complexWeight (a b c d : ℂ) (p : ℂ × ℂ) : ℂ :=
  qPochhammerInf (exp (2 * I * p.2)) p.1 *
      qPochhammerInf (exp (-2 * I * p.2)) p.1 /
    ((qPochhammerInf (a * exp (I * p.2)) p.1 *
        qPochhammerInf (a * exp (-I * p.2)) p.1) *
      (qPochhammerInf (b * exp (I * p.2)) p.1 *
        qPochhammerInf (b * exp (-I * p.2)) p.1) *
      (qPochhammerInf (c * exp (I * p.2)) p.1 *
        qPochhammerInf (c * exp (-I * p.2)) p.1) *
      (qPochhammerInf (d * exp (I * p.2)) p.1 *
        qPochhammerInf (d * exp (-I * p.2)) p.1))
/-- The defining formula for `complexWeight`. -/
private theorem complexWeight_def (a b c d : ℂ) (p : ℂ × ℂ) :
    complexWeight a b c d p =
    qPochhammerInf (exp (2 * I * p.2)) p.1 *
        qPochhammerInf (exp (-2 * I * p.2)) p.1 /
      ((qPochhammerInf (a * exp (I * p.2)) p.1 *
          qPochhammerInf (a * exp (-I * p.2)) p.1) *
        (qPochhammerInf (b * exp (I * p.2)) p.1 *
          qPochhammerInf (b * exp (-I * p.2)) p.1) *
        (qPochhammerInf (c * exp (I * p.2)) p.1 *
          qPochhammerInf (c * exp (-I * p.2)) p.1) *
        (qPochhammerInf (d * exp (I * p.2)) p.1 *
          qPochhammerInf (d * exp (-I * p.2)) p.1)) := by
  simp only [complexWeight]

/-- Joint analyticity of the base and angle at every real angle. -/
private theorem analyticAt_complexWeight {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (θ : ℝ) :
    AnalyticAt ℂ (complexWeight a b c d) (q, (θ : ℂ)) := by
  have hp (r s : ℂ) : AnalyticAt ℂ
      (fun p : ℂ × ℂ => qPochhammerInf (r * exp (s * p.2)) p.1) (q, (θ : ℂ)) := by
    have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ => (r * exp (s * p.2), p.1))
        (q, (θ : ℂ)) :=
      (analyticAt_const.fun_mul (analyticAt_const.fun_mul analyticAt_snd).cexp).prod
        analyticAt_fst
    exact (analyticOnNhd_qPochhammerInf_uncurry
      (r * exp (s * θ), q) hq).comp_of_eq hmap rfl
  have hnum : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      qPochhammerInf (exp (2 * I * p.2)) p.1 *
        qPochhammerInf (exp (-2 * I * p.2)) p.1) (q, (θ : ℂ)) := by
    simpa only [one_mul] using (hp 1 (2 * I)).fun_mul (hp 1 (-2 * I))
  apply hnum.fun_div
    (((((hp a I).fun_mul (hp a (-I))).fun_mul
      ((hp b I).fun_mul (hp b (-I)))).fun_mul
      ((hp c I).fun_mul (hp c (-I)))).fun_mul ((hp d I).fun_mul (hp d (-I))))
  simpa only [pairedShiftedFactorial_def] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pairedShiftedFactorial_ne_zero ha hq θ)
      (pairedShiftedFactorial_ne_zero hb hq θ)) (pairedShiftedFactorial_ne_zero hc hq θ))
      (pairedShiftedFactorial_ne_zero hd hq θ)

/-- The complex-angle extension agrees with the paired real-angle weight. -/
private theorem complexWeight_ofReal (a b c d q : ℂ) (θ : ℝ) :
    complexWeight a b c d (q, (θ : ℂ)) = angularWeight a b c d q θ := by
  have hpos : I * ((2 * θ : ℝ) : ℂ) = 2 * I * θ := by push_cast; ring
  have hneg : -I * ((2 * θ : ℝ) : ℂ) = -2 * I * θ := by push_cast; ring
  simp only [complexWeight, angularWeight, pairedShiftedFactorial_def, one_mul, hpos, hneg]
/-- The beta integral is analytic in the full complex base disk. -/
private theorem analyticOnNhd_betaIntegral_right {a b c d : ℂ} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    AnalyticOnNhd ℂ (fun q : ℂ => betaIntegral a b c d q) (ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) Real.pi
  let φ : ℝ → ℂ := fun θ => ((projIcc 0 Real.pi Real.pi_pos.le θ : ℝ) : ℂ)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK (θ : ℝ) : φ θ ∈ K :=
    ⟨_, (projIcc 0 Real.pi Real.pi_pos.le θ).property, rfl⟩
  have hA : ∀ z ∈ K, AnalyticAt ℂ (complexWeight a b c d) (q, z) := by
    rintro z ⟨θ, _, rfl⟩
    exact analyticAt_complexWeight hq' ha hb hc hd θ
  have hg : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) Real.pi)) :=
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ))
      (b := Real.pi) (c := (1 : ℂ))).1
  have h := TauCeti.analyticAt_integral_smul
    (μ := volume.restrict (Ioc (0 : ℝ) Real.pi)) (g := fun _ : ℝ => (1 : ℂ))
    hK hφ hφK hA hg
  apply h.congr
  exact Filter.Eventually.of_forall fun r => by
    dsimp only [betaIntegral]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    simp only [one_smul, φ, projIcc_of_mem Real.pi_pos.le (Ioc_subset_Icc_self hθ)]
    exact complexWeight_ofReal a b c d r θ

/-- The product value of the Askey–Wilson beta integral. -/
private def productValue (a b c d q : ℂ) : ℂ :=
  2 * Real.pi * qPochhammerInf (a * b * c * d) q /
    (qPochhammerInf q q * qPochhammerInf (a * b) q *
      qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
      qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
      qPochhammerInf (c * d) q)
/-- The defining formula for `productValue`. -/
private theorem productValue_def (a b c d q : ℂ) :
    productValue a b c d q =
    2 * Real.pi * qPochhammerInf (a * b * c * d) q /
      (qPochhammerInf q q * qPochhammerInf (a * b) q *
        qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
        qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
        qPochhammerInf (c * d) q) := by
  simp only [productValue]

/-- Analyticity of the product value throughout the complex base disk. -/
private theorem analyticOnNhd_productValue_right {a b c d : ℂ} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    AnalyticOnNhd ℂ (productValue a b c d) (ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  have hP (r : ℂ) : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf r u) q :=
    (analyticOnNhd_qPochhammerInf_uncurry (r, q) hq').comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hself : AnalyticAt ℂ (fun u : ℂ => qPochhammerInf u u) q :=
    (analyticOnNhd_qPochhammerInf_uncurry (q, q) hq').comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl
  have hnorm (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
  have hn (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : qPochhammerInf (u * v) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (hnorm u v hu hv) hq'
  apply (analyticAt_const.fun_mul (hP (a * b * c * d))).fun_div
    ((((((hself.fun_mul (hP (a * b))).fun_mul (hP (a * c))).fun_mul
      (hP (a * d))).fun_mul (hP (b * c))).fun_mul (hP (b * d))).fun_mul (hP (c * d)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one hq' hq') (hn a b ha hb)) (hn a c ha hc))
    (hn a d ha hd)) (hn b c hb hc)) (hn b d hb hd)) (hn c d hc hd)
/-- Holomorphic base continuation includes every base in the unit disk, including zero. -/
private theorem betaIntegral_eq_complex {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    betaIntegral a b c d q = productValue a b c d q := by
  have hF := analyticOnNhd_betaIntegral_right ha hb hc hd
  have hG := analyticOnNhd_productValue_right ha hb hc hd
  have he (n : ℕ) : betaIntegral a b c d ((1 / 2 : ℂ) ^ (n + 1)) =
      productValue a b c d ((1 / 2 : ℂ) ^ (n + 1)) := by
    have hr0 : 0 < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
    have hr1 : (1 / 2 : ℝ) ^ (n + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    simpa only [ofReal_pow, ofReal_div, ofReal_one, ofReal_ofNat, productValue] using
      betaIntegral_eq hr0 hr1 ha hb hc hd
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).mul_const (1 / 2 : ℂ)
  have hpunct : Tendsto (fun n : ℕ => (1 / 2 : ℂ) ^ (n + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpow, Filter.Eventually.of_forall fun n => by
      simpa only [mem_compl_iff, mem_singleton_iff] using
        pow_ne_zero (n + 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)⟩
  exact (hF.eqOn_of_preconnected_of_frequently_eq hG (convex_ball (0 : ℂ) 1).isPreconnected
    (by simp) (hpunct.frequently (Filter.Frequently.of_forall he)))
      (mem_ball_zero_iff.mpr hq)
end DLMF.QHypergeometric.AskeyWilsonBetaIntegral

namespace DLMF.QHypergeometric
open AskeyWilsonBetaIntegral in
/-- The Askey–Wilson beta integral over the real-angle interval for every complex base
and four complex parameters in the open unit disk. -/
theorem integral_askeyWilson_weight {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    (∫ θ in (0 : ℝ)..Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
      (pairedShiftedFactorial a q θ * pairedShiftedFactorial b q θ *
        pairedShiftedFactorial c q θ * pairedShiftedFactorial d q θ)) =
      2 * Real.pi * qPochhammerInf (a * b * c * d) q /
        (qPochhammerInf q q * qPochhammerInf (a * b) q *
          qPochhammerInf (a * c) q * qPochhammerInf (a * d) q *
          qPochhammerInf (b * c) q * qPochhammerInf (b * d) q *
          qPochhammerInf (c * d) q) := by
  simpa only [betaIntegral_def, angularWeight_def, productValue_def] using
    betaIntegral_eq_complex hq ha hb hc hd
end DLMF.QHypergeometric
