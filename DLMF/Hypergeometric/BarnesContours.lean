/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.BarnesContour
public import DLMF.Hypergeometric.Basic.PrincipalBranch

import DLMF.Gamma.BarnesContours.Integrability
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.SectorExpansions
import DLMFMathlib.Analysis.Complex.BarnesContourCycle
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Gamma.VerticalStripAsymptotics
import DLMF.Gamma.VerticalStrips
import DLMF.Hypergeometric.Saalschutz
import DLMF.Hypergeometric.Basic.CutPlane
import DLMFMathlib.Analysis.Fourier.HorizontalStrip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Gauss Barnes integrals with finite pole-separating deformations

Kristensson, *Second Order Differential Equations*, Chapter 5, Theorem 5.4 and
Lemmas 5.4–5.5, pp. 80–84; Olver, *Asymptotics and Special Functions*,
Chapter 8, §6, pp. 299–302. These statements retain the full cut, arbitrary
admissible parameter real parts, absolute tail estimates, local uniform convergence
and the separately specified residue series. The regularized normalization permits
all lower parameters, including zeros of reciprocal Gamma.

## Main results

* `barnesIntegrand_def`: The defining Gamma quotient of the Gauss Barnes kernel
* `exists_norm_barnesIntegrand_vertical_le`: The explicit vertical-tail bound is uniform on every
  proper closed argument subsector
* `isIntegrable_barnesIntegrand`: Absolute convergence on every finite-deformation pole-separating
  Barnes contour
* `regularizedGaussHypergeometric_eq_barnesContour`: Barnes's complete representation for the
  principal regularized Gauss function, with arbitrary finite contour deformations and vertical
  tails
* `tendstoLocallyUniformlyOn_barnesContour`: Truncated deformed Barnes integrals converge locally
  uniformly on the complete cut, rather than only at one negative real argument
* `hasSum_barnesContour_right_residues`: Closing to the right produces the explicit Gamma residue
  series in the unit disc
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Hypergeometric

/-- The Gauss Barnes kernel with principal `(-z)^s`. Application theorems place
`-z` in the slit plane and keep numerator Gamma poles off the contour.
Kristensson, Chapter 5, (5.9), pp. 80–84; Olver, Chapter 8, §6, p. 299. -/
@[expose]
def barnesIntegrand (a b c z s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (b + s) * Gamma (-s) / Gamma (c + s) * (-z) ^ s

/-- The defining Gamma quotient of the Gauss Barnes kernel. -/
theorem barnesIntegrand_def (a b c z s : ℂ) :
    barnesIntegrand a b c z s =
      Gamma (a + s) * Gamma (b + s) * Gamma (-s) / Gamma (c + s) * (-z) ^ s := rfl

/-- The explicit vertical-tail bound is uniform on every proper closed argument
subsector. The factor `norm(z)^sigma` is retained, so the bound is valid for all
nonzero moduli. Kristensson, Lemmas 5.4–5.5, pp. 80–84. -/
theorem exists_norm_barnesIntegrand_vertical_le (a b c : ℂ) (σ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ M Y : ℝ, 0 < M ∧ 1 ≤ Y ∧ ∀ z : ℂ, -z ∈ slitPlane →
      |arg (-z)| ≤ Real.pi - δ → ∀ y : ℝ, Y ≤ |y| →
        ‖barnesIntegrand a b c z ((σ : ℂ) + I * y)‖ ≤
          M * ‖z‖ ^ σ * |y| ^ ((a + b - c).re - 1) * Real.exp (-δ * |y|) := by
  obtain ⟨_, A, YA, _, hA, hYA, hGa⟩ := DLMF.Gamma.exists_norm_Gamma_vertical_shift_bounds (a + σ)
  obtain ⟨_, B, YB, _, hB, _, hGb⟩ := DLMF.Gamma.exists_norm_Gamma_vertical_shift_bounds (b + σ)
  obtain ⟨_, G, YG, _, hG, _, hGn⟩ := DLMF.Gamma.exists_norm_Gamma_vertical_shift_bounds (-(σ : ℂ))
  obtain ⟨D, _, YD, hD, _, _, hGc⟩ := DLMF.Gamma.exists_norm_Gamma_vertical_shift_bounds (c + σ)
  let Y := max (max YA YB) (max YG YD)
  have hY₁ : YA ≤ Y := (le_max_left YA YB).trans (le_max_left _ _)
  have hY₂ : YB ≤ Y := (le_max_right YA YB).trans (le_max_left _ _)
  have hY₃ : YG ≤ Y := (le_max_left YG YD).trans (le_max_right _ _)
  have hY₄ : YD ≤ Y := (le_max_right YG YD).trans (le_max_right _ _)
  let M := max (A * B * G / D) π
  refine ⟨M, Y, (hδ.trans hδπ).trans_le (le_max_right _ _), hYA.trans hY₁,
    fun z hz hzarg y hy => ?_⟩
  let s := (σ : ℂ) + I * (y : ℂ)
  let t := |y|
  let E := Real.exp (-π * t / 2)
  let F := Real.exp ((π - δ) * t)
  let pa := (a + σ).re - 1 / 2
  let pb := (b + σ).re - 1 / 2
  let pg := (-(σ : ℂ)).re - 1 / 2
  let pd := (c + σ).re - 1 / 2
  have ht : 0 < t := zero_lt_one.trans_le (hYA.trans (hY₁.trans hy))
  have hs₀ : ‖(-z) ^ s‖ ≤ ‖z‖ ^ σ * F := by
    rw [norm_cpow_of_ne_zero (slitPlane_ne_zero hz), norm_neg, div_eq_mul_inv, ← Real.exp_neg]
    have hsr : s.re = σ := by simp [s]
    have hsi : s.im = y := by simp [s]
    rw [hsr, hsi]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    apply Real.exp_le_exp.mpr
    exact (by simpa only [abs_mul] using neg_le_abs ((-z).arg * y) :
      -((-z).arg * y) ≤ |(-z).arg| * |y|).trans
      (mul_le_mul_of_nonneg_right hzarg (abs_nonneg _))
  have hu₁ : ‖Gamma (a + s)‖ ≤ A * (t ^ pa * E) := by
    simpa only [s, add_assoc] using (hGa y (hY₁.trans hy)).2
  have hu₂ : ‖Gamma (b + s)‖ ≤ B * (t ^ pb * E) := by
    simpa only [s, add_assoc] using (hGb y (hY₂.trans hy)).2
  have hu₃ : ‖Gamma (-s)‖ ≤ G * (t ^ pg * E) := by
    simpa only [s, neg_add, mul_neg, abs_neg, ofReal_neg] using
      (hGn (-y) (by simpa only [abs_neg] using hY₃.trans hy)).2
  have hl : D * (t ^ pd * E) ≤ ‖Gamma (c + s)‖ := by
    simpa only [s, add_assoc] using (hGc y (hY₄.trans hy)).1
  have hl₀ : 0 < D * (t ^ pd * E) := by positivity
  have hpow : t ^ pa * t ^ pb * t ^ pg / t ^ pd = t ^ ((a + b - c).re - 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_sub ht]
    congr 1
    simp only [pa, pb, pg, pd, add_re, sub_re, neg_re, ofReal_re]
    ring
  have hE : E * E * E / E * F = Real.exp (-δ * t) := by
    dsimp only [E, F]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  calc
    ‖barnesIntegrand a b c z s‖ ≤
        (A * (t ^ pa * E)) * (B * (t ^ pb * E)) * (G * (t ^ pg * E)) /
          (D * (t ^ pd * E)) * (‖z‖ ^ σ * F) := by
      simp only [barnesIntegrand, norm_mul, norm_div]
      have _hΓ := hl₀.trans_le hl
      gcongr
    _ = (A * B * G / D) * ‖z‖ ^ σ * (t ^ pa * t ^ pb * t ^ pg / t ^ pd) *
        (E * E * E / E * F) := by
      field_simp
    _ = (A * B * G / D) * ‖z‖ ^ σ * t ^ ((a + b - c).re - 1) * Real.exp (-δ * t) := by
      rw [hpow, hE]
    _ ≤ _ := by
      gcongr
      exact le_max_left _ _


private def gaussBarnesDomain (a b : ℂ) : Set ℂ :=
  {s | (∀ i : Fin 2, ∀ k : ℕ, s ≠ -(![a, b] : Fin 2 → ℂ) i - k) ∧
    (∀ j : Fin 1, ∀ k : ℕ, s ≠ (![0] : Fin 1 → ℂ) j + k)}

private theorem continuousOn_barnesIntegrand {a b c z : ℂ} (hz : -z ∈ slitPlane) :
    ContinuousOn (barnesIntegrand a b c z) (gaussBarnesDomain a b) := by
  have hΓ : ContinuousOn (fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (-s))
      (gaussBarnesDomain a b) := by
    simpa [gaussBarnesDomain, Fin.prod_univ_two, Fin.prod_univ_one] using
      DLMF.Gamma.continuousOn_barnesGammaProduct (![a, b]) (![0])
  have hInv : Continuous (fun s : ℂ => (Gamma (c + s))⁻¹) :=
    differentiable_one_div_Gamma.continuous.comp (continuous_const.add continuous_id)
  have he : barnesIntegrand a b c z =
      ((fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (-s)) *
        (fun s : ℂ => (Gamma (c + s))⁻¹)) * (fun s : ℂ => (-z) ^ s) := by
    funext s
    simp only [barnesIntegrand, div_eq_mul_inv, Pi.mul_apply]
  rw [he]
  exact (hΓ.mul hInv.continuousOn).mul (continuous_const_cpow' (slitPlane_ne_zero hz)).continuousOn

private theorem continuous_barnesIntegrand_baseline {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    Continuous (fun y : ℝ => I * barnesIntegrand a b c z ((C.baseline : ℂ) + I * (y : ℂ))) := by
  refine continuous_const.mul (continuousOn_univ.mp
    ((continuousOn_barnesIntegrand hz).comp (by fun_prop) fun y _ => ?_))
  constructor
  · intro i k he
    exact C.baseline_ne_left i k (by simpa using congrArg re he)
  · intro j k he
    have H : C.baseline = ((![0] : Fin 1 → ℂ) j).re + (k : ℝ) := by
      simpa only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_zero,
        sub_zero, add_zero, natCast_re] using congrArg re he
    linarith [C.baseline_lt_right j, Nat.cast_nonneg (α := ℝ) k]

private theorem exists_barnesIntegrand_vertical_majorant (a b c : ℂ) (σ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ M > 0, ∃ K : ℕ, ∃ Y ≥ (1 : ℝ), ∀ z : ℂ, -z ∈ slitPlane →
      |arg (-z)| ≤ π - δ → ∀ y : ℝ, Y ≤ |y| →
        ‖I * barnesIntegrand a b c z ((σ : ℂ) + I * y)‖ ≤
          M * ‖z‖ ^ σ * ((1 + |y|) ^ K * Real.exp (-(δ * |y|))) := by
  obtain ⟨M, Y, hM, hY, hbound⟩ := exists_norm_barnesIntegrand_vertical_le a b c σ hδ hδπ
  obtain ⟨K, hK⟩ := exists_nat_ge ((a + b - c).re - 1)
  refine ⟨M, hM, K, Y, hY, fun z hz harg y hy => ?_⟩
  have hy₁ := hY.trans hy
  have H : |y| ^ ((a + b - c).re - 1) ≤ (1 + |y|) ^ K := by
    calc
      _ ≤ |y| ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hy₁ hK
      _ = |y| ^ K := Real.rpow_natCast ..
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) K
  rw [norm_mul, norm_I, one_mul]
  refine (hbound z hz harg y hy).trans ?_
  rw [mul_assoc (M * ‖z‖ ^ σ), neg_mul]
  gcongr

private theorem integrable_barnesIntegrand_baseline {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    Integrable (fun y : ℝ => I * barnesIntegrand a b c z ((C.baseline : ℂ) + I * (y : ℂ))) := by
  have hθ := abs_arg_lt_pi_of_mem_slitPlane hz
  let δ := (π - |arg (-z)|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδπ : δ < π := by dsimp only [δ]; linarith [Real.pi_pos, abs_nonneg (arg (-z))]
  have harg : |arg (-z)| ≤ π - δ := by dsimp only [δ]; linarith
  obtain ⟨M, _, K, Y, _, hmajor⟩ :=
    exists_barnesIntegrand_vertical_majorant a b c C.baseline hδ hδπ
  have hg := (Real.integrable_one_add_abs_pow_mul_exp_neg hδ K).const_mul
    (M * ‖z‖ ^ C.baseline)
  have hc := continuous_barnesIntegrand_baseline (c := c) C hz
  have hI (S : Set ℝ) (hS : MeasurableSet S) (hSY : ∀ t ∈ S, Y ≤ |t|) :
      IntegrableOn (fun y : ℝ =>
        I * barnesIntegrand a b c z ((C.baseline : ℂ) + I * (y : ℂ))) S := by
    refine hg.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
    exact (ae_restrict_iff' hS).mpr (Eventually.of_forall fun t ht =>
      hmajor z hz harg t (hSY t ht))
  refine integrable_iff_integrableAtFilter_atBot_atTop.mpr ⟨⟨?_, ?_⟩, hc.locallyIntegrable⟩
  · exact integrableAtFilter_atBot_iff.mpr ⟨-Y, hI (Iic (-Y)) measurableSet_Iic
      (fun t ht => (by
        have h : t ≤ -Y := ht
        linarith [neg_le_abs t]))⟩
  · exact integrableAtFilter_atTop_iff.mpr ⟨Y, hI (Ici Y) measurableSet_Ici
      (fun t ht => ht.trans (le_abs_self t))⟩

/-- Absolute convergence on every finite-deformation pole-separating Barnes contour.
Kristensson, Theorem 5.4 and Lemmas 5.4–5.5, pp. 80–84. -/
theorem isIntegrable_barnesIntegrand {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    C.IsIntegrable (barnesIntegrand a b c z) := by
  have hi := integrable_barnesIntegrand_baseline (c := c) C hz
  refine ⟨hi.integrableOn, ?_, hi.integrableOn⟩
  apply C.piecewiseC1.intervalIntegrable_deriv.continuousOn_mul
  apply (continuousOn_barnesIntegrand hz).comp C.piecewiseC1.continuousOn
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact ⟨fun i k => C.avoids_left i k t ht, fun j k => C.avoids_right j k t ht⟩

private theorem barnesContour_integral_sub_partialIntegral {m n : ℕ}
    {left : Fin m → ℂ} {right : Fin n → ℂ} (C : BarnesContour left right)
    {H : ℂ → ℂ} {T : ℝ} (hT : C.height ≤ T)
    (hi : Integrable (fun y : ℝ => I * H ((C.baseline : ℂ) + I * (y : ℂ)))) :
    C.integral H - C.partialIntegral H T =
      (∫ y in Iio (-T), I * H ((C.baseline : ℂ) + I * (y : ℂ))) +
        ∫ y in Ioi T, I * H ((C.baseline : ℂ) + I * (y : ℂ)) := by
  have hlo := intervalIntegral.integral_Iio_sub_Iio' (a := -T) (b := -C.height)
    hi.integrableOn hi.integrableOn
  have hhi := intervalIntegral.integral_Ioi_sub_Ioi hi.integrableOn hT
  rw [BarnesContour.integral_def, BarnesContour.partialIntegral_def, ← hlo, ← hhi]
  ring

/-- Truncated deformed Barnes integrals converge locally uniformly on the complete
cut, rather than only at one negative real argument. Kristensson, Theorem 5.4 and
Lemma 5.4, pp. 80–84. -/
theorem tendstoLocallyUniformlyOn_barnesContour {a b c : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) :
    TendstoLocallyUniformlyOn
      (fun T : ℝ => fun z : ℂ => C.partialIntegral (barnesIntegrand a b c z) T)
      (fun z : ℂ => C.integral (barnesIntegrand a b c z)) atTop
      {z : ℂ | -z ∈ slitPlane} := by
  have ho : IsOpen {z : ℂ | -z ∈ slitPlane} := isOpen_slitPlane.preimage continuous_neg
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr fun K hKsub hK => ?_
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_cases hk : K.Nonempty
  swap
  · exact Eventually.of_forall fun _ _ h => (hk ⟨_, h⟩).elim
  have hA : ContinuousOn (fun z : ℂ => |arg (-z)|) K := fun z hz =>
    (((continuousAt_arg (hKsub hz)).comp continuous_neg.continuousAt).abs).continuousWithinAt
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hk hA
  have hθ : |arg (-q)| < π := abs_arg_lt_pi_of_mem_slitPlane (hKsub hq)
  let δ := (π - |arg (-q)|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδπ : δ < π := by dsimp only [δ]; linarith [Real.pi_pos, abs_nonneg (arg (-q))]
  have harg (z : ℂ) (hz : z ∈ K) : |arg (-z)| ≤ π - δ := by
    have H := hmax hz
    dsimp only [δ] at ⊢
    exact H.trans (by linarith)
  have hN : ContinuousOn (fun z : ℂ => ‖z‖ ^ C.baseline) K :=
    continuous_norm.continuousOn.rpow_const (fun z hz =>
      Or.inl (norm_ne_zero_iff.mpr (neg_ne_zero.mp (slitPlane_ne_zero (hKsub hz)))))
  obtain ⟨r, _, hNmax⟩ := hK.exists_isMaxOn hk hN
  obtain ⟨M, hM, N, Y, _, hbound⟩ :=
    exists_barnesIntegrand_vertical_majorant a b c C.baseline hδ hδπ
  let g (t : ℝ) := M * ‖r‖ ^ C.baseline * ((1 + |t|) ^ N * Real.exp (-(δ * |t|)))
  have hg : Integrable g := (Real.integrable_one_add_abs_pow_mul_exp_neg hδ N).const_mul _
  have htail := (tendsto_integral_Iio_zero (f := g) (μ := volume)
    (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot)).add
    (tendsto_integral_Ioi_zero (f := g) (μ := volume) tendsto_id)
  rw [zero_add] at htail
  filter_upwards [htail.eventually_lt_const hε, eventually_ge_atTop Y,
    eventually_ge_atTop C.height] with T hTε hTY hTC
  intro z hz
  let H := barnesIntegrand a b c z
  let f (t : ℝ) := I * H ((C.baseline : ℂ) + I * (t : ℂ))
  have hi : Integrable f := integrable_barnesIntegrand_baseline C (hKsub hz)
  have hF (S : Set ℝ) (hS : MeasurableSet S) (hST : ∀ t ∈ S, Y ≤ |t|) :
      ‖∫ t in S, f t‖ ≤ ∫ t in S, g t := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply setIntegral_mono_on hi.norm.integrableOn hg.integrableOn hS
    intro t ht
    calc
      ‖f t‖ ≤ _ := hbound z (hKsub hz) (harg z hz) t (hST t ht)
      _ ≤ g t := by
        dsimp only [g]
        have hR : ‖z‖ ^ C.baseline ≤ ‖r‖ ^ C.baseline := hNmax hz
        gcongr
  change dist (C.integral H) (C.partialIntegral H T) < ε
  rw [dist_eq_norm, barnesContour_integral_sub_partialIntegral C hTC hi]
  refine ((norm_add_le _ _).trans (add_le_add
    (hF (Iio (-T)) measurableSet_Iio ?_) (hF (Ioi T) measurableSet_Ioi ?_))).trans_lt hTε
  · exact fun t ht => hTY.trans (by
      have h : t < -T := ht
      linarith [neg_le_abs t])
  · exact fun t ht => hTY.trans (ht.le.trans (le_abs_self t))

open TauCeti.Contour

private theorem gauss_barnes_baseline_lt_zero {a b : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) : C.baseline < 0 := by
  simpa only [Matrix.cons_val_zero, zero_re] using C.baseline_lt_right 0

private theorem gauss_barnes_left_ne_natCast {a b : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (i : Fin 2) (k n : ℕ) :
    -(![a, b] : Fin 2 → ℂ) i - k ≠ (n : ℂ) := by
  intro h
  have H := C.separates_left i k
  rw [h, natCast_re, ite_eq_left
    ((gauss_barnes_baseline_lt_zero C).trans_le (Nat.cast_nonneg n))] at H
  have hR := C.separates_right 0 n
  simp only [Matrix.cons_val_zero, zero_add] at hR
  exact zero_ne_one (hR.symm.trans H)

private def gaussBarnesLeftDomain (a b : ℂ) : Set ℂ :=
  {s | ∀ i : Fin 2, ∀ k : ℕ, s ≠ -(![a, b] : Fin 2 → ℂ) i - k}

private theorem isOpen_gaussBarnesLeftDomain (a b : ℂ) :
    IsOpen (gaussBarnesLeftDomain a b) := by
  convert (BarnesResidue.isOpen_ne_sub_nat (-a)).inter
    (BarnesResidue.isOpen_ne_sub_nat (-b)) using 1
  ext s
  simp [gaussBarnesLeftDomain, Fin.forall_fin_two]

private theorem isOpen_gaussBarnesDomain (a b : ℂ) : IsOpen (gaussBarnesDomain a b) := by
  have H := (BarnesResidue.isOpen_ne_sub_nat 0).preimage (continuous_neg (G := ℂ))
  convert (isOpen_gaussBarnesLeftDomain a b).inter H using 1
  ext s
  simp [gaussBarnesDomain, gaussBarnesLeftDomain]

private theorem analyticAt_barnesIntegrand_regularFactors {a b c z p : ℂ}
    (hz : -z ∈ slitPlane) (hp : p ∈ gaussBarnesLeftDomain a b) :
    AnalyticAt ℂ (fun s : ℂ =>
      Gamma (a + s) * Gamma (b + s) * (Gamma (c + s))⁻¹ * (-z) ^ s) p := by
  have ha (k : ℕ) : a + p ≠ -(k : ℂ) := by
    intro h
    apply hp 0 k
    change p = -a - k
    linear_combination h
  have hb (k : ℕ) : b + p ≠ -(k : ℂ) := by
    intro h
    apply hp 1 k
    change p = -b - k
    linear_combination h
  have hA := (Complex.analyticAt_Gamma ha).comp (analyticAt_const.add analyticAt_id)
  have hB := (Complex.analyticAt_Gamma hb).comp (analyticAt_const.add analyticAt_id)
  have hC : AnalyticAt ℂ (fun s : ℂ => (Gamma (c + s))⁻¹) p := by
    simpa only [Function.comp_def, one_div] using
      (differentiable_one_div_Gamma.analyticAt (c + p)).comp (analyticAt_const.add analyticAt_id)
  exact ((hA.mul hB).mul hC).mul (analyticAt_const.cpow analyticAt_id hz)

private theorem differentiableOn_barnesIntegrand {a b c z : ℂ} (hz : -z ∈ slitPlane) :
    DifferentiableOn ℂ (barnesIntegrand a b c z) (gaussBarnesDomain a b) := by
  intro p hp
  have hg (k : ℕ) : -p ≠ -(k : ℂ) := by
    intro e
    apply hp.2 0 k
    simp only [Matrix.cons_val_zero, zero_add]
    exact neg_injective e
  have hG := (Complex.analyticAt_Gamma hg).comp analyticAt_id.neg
  have H := hG.mul (analyticAt_barnesIntegrand_regularFactors (c := c) hz hp.1)
  apply (H.congr ?_).differentiableAt.differentiableWithinAt
  filter_upwards with s
  simp only [barnesIntegrand, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
  ring

private def rightBarnesCoefficient (a b c z : ℂ) (n : ℕ) : ℂ :=
  Gamma (a + n) * Gamma (b + n) / Gamma (c + n) * z ^ n / n.factorial

private theorem exists_rightBarnesCircle {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) (n : ℕ) :
    ∃ K : Cycle, K.IsIn (gaussBarnesDomain a b) ∧
      (∀ q ∉ gaussBarnesDomain a b, Cycle.windingNumber q K = if q = (n : ℂ) then 1 else 0) ∧
      Cycle.integral (barnesIntegrand a b c z) K =
        -(2 * (π : ℂ) * I) * rightBarnesCoefficient a b c z n := by
  classical
  let p := (n : ℂ)
  have hp : p ∈ gaussBarnesLeftDomain a b :=
    fun i k h => gauss_barnes_left_ne_natCast C i k n h.symm
  obtain ⟨G, hG, hGp, hGoff⟩ := DLMF.Gamma.exists_Gamma_neg_regular_factor_nat n
  let f (s : ℂ) := Gamma (a + s) * Gamma (b + s) * (Gamma (c + s))⁻¹ * (-z) ^ s
  have hF : AnalyticAt ℂ (fun s => G s * f s) p :=
    hG.mul (analyticAt_barnesIntegrand_regularFactors hz hp)
  have hNh : ∀ᶠ s in 𝓝 p,
      s ∈ gaussBarnesLeftDomain a b ∧ AnalyticAt ℂ (fun t => G t * f t) s := by
    filter_upwards [(isOpen_gaussBarnesLeftDomain a b).mem_nhds hp, hF.eventually_analyticAt]
      with s hs hAs
    exact ⟨hs, hAs⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hNh
  let r := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsubset {s : ℂ} (hs : s ∈ Metric.closedBall p r) :
      s ∈ gaussBarnesLeftDomain a b ∧ AnalyticAt ℂ (fun t => G t * f t) s :=
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt hrε))
  have hD {s : ℂ} (hs : s ∈ Metric.closedBall p r) (hne : s ≠ p) :
      s ∈ gaussBarnesDomain a b := by
    refine ⟨(hsubset hs).1, fun j k e => ?_⟩
    fin_cases j
    have e' : s = (k : ℂ) := by simpa using e
    have hk : k ≠ n := by
      intro hk
      subst k
      exact hne e'
    have hsep := DLMF.Gamma.one_le_dist_natCast_of_ne hk
    rw [← e'] at hsep
    exact (not_le_of_gt hr1) (hsep.trans (Metric.mem_closedBall.mp hs))
  refine ⟨circleCycle p r, ?_, ?_, ?_⟩
  · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    exact fun s hs => hD (Metric.sphere_subset_closedBall hs) (fun he =>
      hr.ne' (by simpa only [he, dist_self] using (Metric.mem_sphere.mp hs).symm))
  · intro s hs
    by_cases h : s = (n : ℂ)
    · rw [ite_eq_left h, h]
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa only [p, dist_self] using hr)
    · rw [ite_eq_right h]
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
        (lt_of_not_ge fun H => hs (hD (Metric.mem_closedBall.mpr H) h))
  · have hd : DifferentiableOn ℂ (fun s => G s * f s) (Metric.closedBall p r) :=
      fun s hs => (hsubset hs).2.differentiableAt.differentiableWithinAt
    have heq : EqOn (barnesIntegrand a b c z)
        (fun s => (1 / (s - p) ^ (0 + 1 : ℕ)) • (G s * f s)) (Metric.sphere p r) := by
      intro s hs
      have hne : s ≠ p := fun h =>
        hr.ne' (by simpa only [h, dist_self] using (Metric.mem_sphere.mp hs).symm)
      simp only [barnesIntegrand, f, zero_add, pow_one, smul_eq_mul, div_eq_mul_inv, one_mul]
      rw [hGoff s hne]
      ring
    rw [Cycle.integral_circleCycle, circleIntegral.integral_congr hr.le heq,
      hd.circleIntegral_one_div_sub_center_pow_smul hr 0, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, smul_eq_mul, hGp]
    have hs : (-z) ^ p = (-1 : ℂ) ^ n * z ^ n := by
      dsimp only [p]
      rw [cpow_natCast, ← neg_one_mul z, mul_pow]
    rw [rightBarnesCoefficient, show f p = Gamma (a + p) * Gamma (b + p) *
      (Gamma (c + p))⁻¹ * (-z) ^ p from rfl, hs]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = -(2 * (π : ℂ) * I) * (Gamma (a + p) * Gamma (b + p) * (Gamma (c + p))⁻¹ *
          z ^ n / n.factorial) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hsign, mul_one]; rfl

private theorem norm_cpow_vertical_le {w : ℂ} (hw : w ≠ 0) (x y : ℝ) :
    ‖w ^ ((x : ℂ) + I * (y : ℂ))‖ ≤ ‖w‖ ^ x * Real.exp (|w.arg| * |y|) := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg]
  simp only [add_re, add_im, I_re, I_im, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  simpa only [abs_mul] using neg_le_abs (w.arg * y)

private theorem abs_sin_pi_halfInteger (N : ℕ) :
    |Real.sin (π * ((N : ℝ) + 1 / 2))| = 1 := by
  rw [show π * ((N : ℝ) + 1 / 2) = π / 2 + N * π by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, abs_pow, abs_neg, abs_one, one_pow]

private theorem halfInteger_ne_natCast (N k : ℕ) : (N : ℝ) + 1 / 2 ≠ (k : ℝ) := by
  intro h
  have H : 2 * N + 1 = 2 * k := by
    exact_mod_cast (show 2 * (N : ℝ) + 1 = 2 * (k : ℝ) by linarith)
  omega

private theorem norm_pi_div_sin_neg_halfInteger (N : ℕ) (y : ℝ) :
    ‖(π : ℂ) / sin ((π : ℂ) * -(((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ)))‖ ≤
      (2 * π) * Real.exp (-π * |y|) := by
  let x := (N : ℝ) + 1 / 2
  have hsin := BarnesResidue.abs_sin_mul_exp_le_norm_sin x y
  rw [abs_sin_pi_halfInteger N] at hsin
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_neg, sin_neg,
    norm_neg, mul_comm I]
  calc
    _ ≤ π / (1 / 2 * Real.exp (π * |y|)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin
    _ = _ := by
      rw [neg_mul, Real.exp_neg]
      ring

private theorem exists_barnesIntegrand_right_majorant (a b c : ℂ) :
    ∃ M > 0, ∃ K : ℕ, ∃ R ≥ (1 : ℝ),
      ∀ N : ℕ, R ≤ (N : ℝ) + 1 / 2 →
        ∀ z : ℂ, -z ∈ slitPlane → ∀ y : ℝ,
          let x := (N : ℝ) + 1 / 2
          ‖I * barnesIntegrand a b c z ((x : ℂ) + I * (y : ℂ))‖ ≤
            (M * (1 + x) ^ K * ‖z‖ ^ x) *
              ((1 + |y|) ^ K * Real.exp (-((π - |(-z).arg|) * |y|))) := by
  obtain ⟨A, X, hA, hX, h₁⟩ := DLMF.Gamma.exists_norm_Gamma_ratio_rightHalfPlane_le a c
  obtain ⟨B, Y, hB, _, h₂⟩ := DLMF.Gamma.exists_norm_Gamma_ratio_rightHalfPlane_le b 1
  obtain ⟨K, hK⟩ := exists_nat_ge ((a - c).re + (b - 1).re)
  refine ⟨A * B * (2 * π), by positivity, K, max X Y,
    hX.trans (le_max_left _ _), fun N hN z hz y => ?_⟩
  let x := (N : ℝ) + 1 / 2
  let s := (x : ℂ) + I * (y : ℂ)
  have hx : 1 ≤ x := hX.trans ((le_max_left _ _).trans hN)
  have hs : s.re = x := by simp [s]
  have hsi : s.im = y := by simp [s]
  have hxnorm : x ≤ ‖s‖ := hs ▸ re_le_norm s
  have hsz : ‖s‖ ≥ 1 := hx.trans hxnorm
  have hX' : X ≤ ‖s‖ := ((le_max_left _ _).trans hN).trans hxnorm
  have hY' : Y ≤ ‖s‖ := ((le_max_right _ _).trans hN).trans hxnorm
  have hR₁ := h₁ s (by rw [hs]; linarith) hX'
  have hR₂ := h₂ s (by rw [hs]; linarith) hY'
  have hγ : Gamma (s + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, hs, one_re]; linarith)
  have href : Gamma (-s) = ((π : ℂ) / sin ((π : ℂ) * -s)) / Gamma (s + 1) := by
    apply (eq_div_iff hγ).mpr
    rw [add_comm s 1]
    simpa only [sub_neg_eq_add] using Gamma_mul_Gamma_one_sub (-s)
  have hKern : barnesIntegrand a b c z s =
      (Gamma (s + a) / Gamma (s + c)) * (Gamma (s + b) / Gamma (s + 1)) *
        ((π : ℂ) / sin ((π : ℂ) * -s)) * (-z) ^ s := by
    rw [barnesIntegrand, href, add_comm a s, add_comm b s, add_comm c s]
    simp only [div_eq_mul_inv]
    ring
  have hPoly : ‖s‖ ^ ((a - c).re + (b - 1).re) ≤ (1 + x) ^ K * (1 + |y|) ^ K := by
    have H := norm_le_abs_re_add_abs_im s
    rw [hs, hsi, abs_of_nonneg (by linarith)] at H
    calc
      _ ≤ ‖s‖ ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hsz hK
      _ = ‖s‖ ^ K := Real.rpow_natCast ..
      _ ≤ ((1 + x) * (1 + |y|)) ^ K := pow_le_pow_left₀ (norm_nonneg _)
        (by nlinarith [mul_nonneg (show 0 ≤ x by linarith) (abs_nonneg y)]) K
      _ = _ := mul_pow ..
  have hsin := norm_pi_div_sin_neg_halfInteger N y
  have hZ := norm_cpow_vertical_le (slitPlane_ne_zero hz) x y
  rw [norm_neg] at hZ
  change ‖I * barnesIntegrand a b c z s‖ ≤ _
  rw [norm_mul, norm_I, one_mul, hKern]
  calc
    _ ≤ (A * ‖s‖ ^ (a - c).re) * (B * ‖s‖ ^ (b - 1).re) *
          ((2 * π) * Real.exp (-π * |y|)) * (‖z‖ ^ x * Real.exp (|(-z).arg| * |y|)) := by
      simp only [norm_mul]
      gcongr
    _ = (A * B * (2 * π)) * ‖s‖ ^ ((a - c).re + (b - 1).re) * ‖z‖ ^ x *
        Real.exp (-((π - |(-z).arg|) * |y|)) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hsz), sub_mul, neg_sub,
        Real.exp_sub, div_eq_mul_inv, neg_mul, Real.exp_neg]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le).trans_eq ?_
      ring

private theorem gaussBarnesDomain_halfInteger (a b : ℂ) (N : ℕ)
    (ha : -a.re < (N : ℝ) + 1 / 2) (hb : -b.re < (N : ℝ) + 1 / 2) (y : ℝ) :
    (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ)) ∈ gaussBarnesDomain a b := by
  constructor
  · intro i k he
    have h := congrArg re he
    fin_cases i <;> simp at h <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro j k he
    fin_cases j
    have h := congrArg re he
    exact halfInteger_ne_natCast N k (by simpa using h)

private theorem eventually_integral_barnesIntegrand_right {a b c z : ℂ}
    (hz : -z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    (∀ᶠ N : ℕ in atTop, Integrable (fun y : ℝ =>
      I * barnesIntegrand a b c z (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ)))) ∧
    Tendsto (fun N : ℕ => ∫ y : ℝ,
      I * barnesIntegrand a b c z (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ))) atTop (𝓝 0) := by
  obtain ⟨M, _, K, R, _, hbound⟩ := exists_barnesIntegrand_right_majorant a b c
  let x (N : ℕ) := (N : ℝ) + 1 / 2
  have hx : Tendsto x atTop atTop := tendsto_atTop_mono (fun N => by simp [x])
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
  let δ := π - |(-z).arg|
  have hδ : 0 < δ := sub_pos.mpr (abs_arg_lt_pi_of_mem_slitPlane hz)
  let g (y : ℝ) := (1 + |y|) ^ K * Real.exp (-(δ * |y|))
  have hg : Integrable g := Real.integrable_one_add_abs_pow_mul_exp_neg hδ K
  let A (N : ℕ) := M * ((1 + x N) ^ K * ‖z‖ ^ x N)
  have hs : 0 < ‖z‖ := norm_pos_iff.mpr (neg_ne_zero.mp (slitPlane_ne_zero hz))
  have hdec : Tendsto A atTop (𝓝 0) := by
    have HB := BarnesResidue.tendsto_one_add_pow_mul_exp_neg
      (neg_pos.mpr (Real.log_neg hs hz₁)) K
    have H := (HB.comp hx).const_mul M
    simpa only [mul_zero, Function.comp_apply, neg_mul, neg_neg, Real.rpow_def_of_pos hs,
      mul_comm (Real.log ‖z‖), A] using H
  have hLimit := hdec.mul_const (∫ y : ℝ, g y)
  rw [zero_mul] at hLimit
  have h : ∀ᶠ N : ℕ in atTop,
      let F (y : ℝ) := I * barnesIntegrand a b c z ((x N : ℂ) + I * (y : ℂ))
      Integrable F ∧ ‖∫ y : ℝ, F y‖ ≤ A N * ∫ y : ℝ, g y := by
    filter_upwards [hx.eventually (eventually_ge_atTop R),
      hx.eventually_gt_atTop (-a.re), hx.eventually_gt_atTop (-b.re)] with N hR ha hb
    let F (y : ℝ) := I * barnesIntegrand a b c z ((x N : ℂ) + I * (y : ℂ))
    have hc : Continuous F := continuous_const.mul (continuousOn_univ.mp
      ((continuousOn_barnesIntegrand hz).comp (by fun_prop)
        fun t _ => gaussBarnesDomain_halfInteger a b N ha hb t))
    have hb' (y : ℝ) : ‖F y‖ ≤ A N * g y := by
      simpa only [F, A, g, x, mul_assoc] using hbound N hR z hz y
    have hI : Integrable F := (hg.const_mul (A N)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall hb')
    refine ⟨hI, (norm_integral_le_integral_norm F).trans ?_⟩
    rw [← integral_const_mul]
    exact integral_mono hI.norm (hg.const_mul (A N)) hb'
  refine ⟨h.mono fun N hN => hN.1, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (h.mono fun N hN => hN.2) hLimit

private theorem exists_norm_barnesIntegrand_horizontal_le {a b c z : ℂ}
    (hz : -z ∈ slitPlane) {l r : ℝ} (hlr : l ≤ r) :
    ∃ M > 0, ∃ K : ℕ, ∃ T : ℝ, ∀ x ∈ Icc l r, ∀ y : ℝ, T ≤ |y| →
      ‖barnesIntegrand a b c z ((x : ℂ) + I * (y : ℂ))‖ ≤
        M * (1 + |y|) ^ K * Real.exp (-((π - |(-z).arg|) * |y|)) := by
  let B := max |a.im| (max |b.im| |c.im|)
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  let X := |c.re| + max |l| |r|
  obtain ⟨A, hA, KA, hΓA⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (a.re + l)
    (a.re + r) B hB
  obtain ⟨D, hD, KD, hΓB⟩ := DLMF.Gamma.exists_norm_Gamma_le_shifted_strip (b.re + l)
    (b.re + r) B hB
  obtain ⟨E, hE, KE, hΓN⟩ := DLMF.Gamma.exists_norm_Gamma_le_strip_of_one_le_abs_im
    (u := -r) (v := -l)
  obtain ⟨F, hF, KF, hΓC⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le_shifted_strip X B hB
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (neg_ne_zero.mp (slitPlane_ne_zero hz))
  have hZcont : Continuous (fun x : ℝ => ‖z‖ ^ x) := by
    simp only [Real.rpow_def_of_pos hz0]
    exact (continuous_const.mul continuous_id).rexp
  obtain ⟨p, _, hpow⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hZcont.continuousOn
  refine ⟨A * D * E * F * ‖z‖ ^ p, by positivity, KA + KD + KE + KF, 1 + B,
    fun x hx y hy => ?_⟩
  let s := (x : ℂ) + I * (y : ℂ)
  have he (w : ℂ) : w + s = ((w.re + x : ℝ) : ℂ) + I * (w.im + y : ℝ) := by
    apply Complex.ext <;> simp [s, add_assoc]
  have ha := hΓA (a.re + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ a.im
    (le_max_left _ _) y hy
  have hb := hΓB (b.re + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ b.im
    ((le_max_left _ _).trans (le_max_right _ _)) y hy
  have hcR : c.re + x ∈ Icc (-X) X := by
    have hL : |l| ≤ max |l| |r| := le_max_left _ _
    have hR : |r| ≤ max |l| |r| := le_max_right _ _
    constructor <;> dsimp only [X] <;>
      linarith [hx.1, hx.2, neg_le_abs l, le_abs_self r, neg_le_abs c.re, le_abs_self c.re]
  have hc := hΓC (c.re + x) hcR c.im ((le_max_right _ _).trans (le_max_right _ _)) y
  have hn := hΓN (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (-y)
    (by rw [abs_neg]; linarith)
  simp only [← he] at ha hb hc
  have hneg : -s = ((-x : ℝ) : ℂ) + I * (-y : ℝ) := by simp [s, add_comm]
  rw [← hneg, abs_neg, ← neg_mul] at hn
  have hw := norm_cpow_vertical_le (slitPlane_ne_zero hz) x y
  rw [norm_neg] at hw
  let G := Real.exp (-π * |y| / 2)
  let H := Real.exp (π * |y| / 2)
  let W := Real.exp (|(-z).arg| * |y|)
  have hexp : G * G * G * H * W = Real.exp (-((π - |(-z).arg|) * |y|)) := by
    dsimp only [G, H, W]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change ‖barnesIntegrand a b c z s‖ ≤ _
  have hw' : ‖(-z) ^ s‖ ≤ ‖z‖ ^ p * W :=
    hw.trans (mul_le_mul_of_nonneg_right (hpow hx) (Real.exp_pos _).le)
  calc
    _ ≤ (A * (1 + |y|) ^ KA * G) * (D * (1 + |y|) ^ KD * G) *
         (E * (1 + |y|) ^ KE * G) * (F * (1 + |y|) ^ KF * H) * (‖z‖ ^ p * W) := by
      simp only [barnesIntegrand, div_eq_mul_inv, norm_mul]
      gcongr
    _ = _ := by
      rw [pow_add, pow_add, pow_add, ← hexp]
      ring

private theorem tendsto_integral_barnesIntegrand_horizontal {a b c z : ℂ}
    (hz : -z ∈ slitPlane) {l r : ℝ} (hlr : l ≤ r) {d : ℝ} (hd : |d| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r,
      barnesIntegrand a b c z ((x : ℂ) + I * (d * T : ℝ))) atTop (𝓝 0) := by
  obtain ⟨M, _, K, T₀, hbound⟩ := exists_norm_barnesIntegrand_horizontal_le hz hlr
  let δ := π - |(-z).arg|
  have hδ : 0 < δ := sub_pos.mpr (abs_arg_lt_pi_of_mem_slitPlane hz)
  have h := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg hδ K).const_mul (M * |r - l|)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT₀ hT
  have hDT : |d * T| = T := by rw [abs_mul, hd, one_mul, abs_of_nonneg hT₀]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := M * (1 + T) ^ K * Real.exp (-(δ * T)))
    (f := fun x : ℝ => barnesIntegrand a b c z ((x : ℂ) + I * (d * T : ℝ)))
    (fun x hx => by
      have hx' : x ∈ Icc l r := by
        rw [← uIcc_of_le hlr]
        exact uIoc_subset_uIcc hx
      simpa only [hDT, δ] using hbound x hx' (d * T) (by rwa [hDT]))
  exact H.trans_eq (by ring)

private def gaussBarnesRectPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private theorem gaussBarnesRectPoint_re (x y : ℝ) : (gaussBarnesRectPoint x y).re = x := by
  simp [gaussBarnesRectPoint]

@[simp] private theorem gaussBarnesRectPoint_im (x y : ℝ) : (gaussBarnesRectPoint x y).im = y := by
  simp [gaussBarnesRectPoint]

private theorem gaussBarnes_badPoint {a b q : ℂ} (hq : q ∉ gaussBarnesDomain a b) :
    (∃ (i : Fin 2) (k : ℕ), q = -(![a, b] : Fin 2 → ℂ) i - k) ∨ ∃ k : ℕ, q = (k : ℂ) := by
  classical
  by_contra h
  obtain ⟨hl, hr⟩ := not_or.mp h
  exact hq ⟨fun i k e => hl ⟨i, k, e⟩, fun j k e => by
    apply hr ⟨k, ?_⟩
    fin_cases j
    simpa using e⟩

private theorem gaussBarnes_rect_winding {l r T : ℝ} (hlr : l < r) (hT : 0 < T)
    {q : ℂ} (hqL : q.re ≠ l) (hqR : q.re ≠ r) (hqY : |q.im| < T) :
    let A := gaussBarnesRectPoint l (-T)
    let B := gaussBarnesRectPoint r T
    q ∉ frontier (Rectangle A B) ∧
      Cycle.windingNumber q ((rectPolygon A B).contourCycle) =
        if l < q.re ∧ q.re < r then 1 else 0 := by
  classical
  intro A B
  have hY : -T < T := by linarith
  have hInt : q ∈ Ioo A.re B.re ×ℂ Ioo A.im B.im ↔ l < q.re ∧ q.re < r := by
    simp [A, B, mem_reProdIm, (abs_lt.mp hqY).1, (abs_lt.mp hqY).2]
  have hClosed : q ∈ Rectangle A B ↔ l < q.re ∧ q.re < r := by
    simp [A, B, Rectangle, mem_reProdIm, uIcc_of_le hlr.le, uIcc_of_le hY.le,
      (abs_lt.mp hqY).1.le, (abs_lt.mp hqY).2.le, lt_iff_le_and_ne, hqL.symm, hqR]
  have hw : Cycle.windingNumber q ((rectPolygon A B).contourCycle) =
      windingNumber (rectBoundary A B) 0 4 q := by
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.windingNumber_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def]
  rw [hw]
  by_cases h : l < q.re ∧ q.re < r
  · have H : q ∈ interior (Rectangle A B) := by
      rw [interior_rectangle (by simpa only [A, B, gaussBarnesRectPoint_re] using hlr.le)
        (by simpa only [A, B, gaussBarnesRectPoint_im] using hY.le)]
      exact hInt.mpr h
    exact ⟨disjoint_left.1 disjoint_interior_frontier H,
      (windingNumber_rectBoundary_eq_one (hInt.mpr h)).trans (ite_eq_left h).symm⟩
  · have H : q ∉ Rectangle A B := fun hq => h (hClosed.mp hq)
    exact ⟨fun hq => H ((isClosed_rectangle A B).frontier_subset hq),
      (windingNumber_rectBoundary_eq_zero H).trans (ite_eq_right h).symm⟩

private theorem gaussBarnes_rect_pole_geometry {a b : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (N : ℕ) {T : ℝ} (hT : C.height < T)
    (ha : -a.re < (N : ℝ) + 1 / 2) (hb : -b.re < (N : ℝ) + 1 / 2)
    {q : ℂ} (hq : q ∉ gaussBarnesDomain a b) :
    q.re ≠ C.baseline ∧ q.re ≠ (N : ℝ) + 1 / 2 ∧ |q.im| < T := by
  rcases gaussBarnes_badPoint hq with ⟨i, k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(C.baseline_ne_left i k).symm, ?_, ?_⟩
    · have hlt : (-(![a, b] : Fin 2 → ℂ) i - k).re < (N : ℝ) + 1 / 2 := by
        fin_cases i <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hlt.ne
    · exact (by simpa only [sub_im, natCast_im, sub_zero, neg_im, abs_neg] using
        C.left_height i : |(-(![a, b] : Fin 2 → ℂ) i - k).im| < C.height).trans hT
  · simp only [natCast_re, natCast_im, abs_zero]
    exact ⟨((gauss_barnes_baseline_lt_zero C).trans_le (Nat.cast_nonneg k)).ne',
      (halfInteger_ne_natCast N k).symm, C.height_pos.trans hT⟩

private theorem gaussBarnesDomain_baseline {a b : ℂ} (C : BarnesContour ![a, b] ![(0 : ℂ)])
    (y : ℝ) : ((C.baseline : ℂ) + I * (y : ℂ)) ∈ gaussBarnesDomain a b := by
  constructor
  · intro i k he
    exact C.baseline_ne_left i k (by simpa using congrArg re he)
  · intro j k he
    have H := congrArg re he
    fin_cases j
    simp at H
    linarith [gauss_barnes_baseline_lt_zero C, Nat.cast_nonneg (α := ℝ) k]

private theorem natCast_lt_halfInteger_iff (k N : ℕ) :
    (k : ℝ) < (N : ℝ) + 1 / 2 ↔ k ≤ N := by
  constructor
  · intro h
    by_contra h'
    have H : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast not_le.mp h'
    linarith
  · intro h
    have H : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    linarith

private theorem gaussBarnes_finite_right_closure {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) (N : ℕ)
    (ha : -a.re < (N : ℝ) + 1 / 2) (hb : -b.re < (N : ℝ) + 1 / 2) {T : ℝ}
    (hT : C.height < T) :
    let H := barnesIntegrand a b c z
    let r := (N : ℝ) + 1 / 2
    C.partialIntegral H T + (∫ x in C.baseline..r, H ((x : ℂ) + I * (T : ℂ))) -
      (∫ x in C.baseline..r, H ((x : ℂ) + I * (-T : ℝ))) -
      (∫ y in -T..T, I * H ((r : ℂ) + I * (y : ℂ))) =
        (2 * (π : ℂ) * I) * ∑ k ∈ Finset.range (N + 1), rightBarnesCoefficient a b c z k := by
  classical
  intro H r
  let Ω := gaussBarnesDomain a b
  let A := gaussBarnesRectPoint C.baseline (-T)
  let B := gaussBarnesRectPoint r T
  let Q := (rectPolygon A B).contourCycle
  have hT₀ := C.height_pos.trans hT
  have hr₀ : 0 < r := by dsimp only [r]; positivity
  have hlr := (gauss_barnes_baseline_lt_zero C).trans hr₀
  have hQtrace : Cycle.trace Q = frontier (Rectangle A B) := by
    dsimp only [Q]
    rw [Polygon.trace_contourCycle, boundary_rectPolygon]
  have hpoles (q : ℂ) (hq : q ∉ Ω) :
      q ∉ Cycle.trace Q ∧ Cycle.windingNumber q Q =
        if C.baseline < q.re ∧ q.re < r then 1 else 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := gaussBarnes_rect_pole_geometry C N hT ha hb hq
    simpa only [hQtrace, Q, A, B] using gaussBarnes_rect_winding hlr hT₀ h₁ h₂ h₃
  have hQ : Q.IsIn Ω := Cycle.isIn_iff.mpr fun q hq => by
    by_contra hq'
    exact (hpoles q hq').1 hq
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : C.curve t ∈ Ω :=
    ⟨fun i k => C.avoids_left i k t ht, fun j k => C.avoids_right j k t ht⟩
  have hBase := gaussBarnesDomain_baseline C
  have hCorr := C.isIn_correctionCycle hC (fun t _ => hBase t)
  choose K hKin hKw hKi using (fun k : ℕ => exists_rightBarnesCircle (c := c) C hz k)
  let S := ∑ k ∈ Finset.range (N + 1), K k
  have hS : Cycle.IsIn S Ω := Cycle.isIn_iff.mpr ((Cycle.trace_sum_subset _ _).trans
    (iUnion₂_subset fun k _ => Cycle.isIn_iff.mp (hKin k)))
  have hIn : Cycle.IsIn (C.correctionCycle - Q + S) Ω := by
    rw [sub_eq_add_neg]
    exact (hCorr.add (Cycle.isIn_neg_iff.mpr hQ)).add hS
  have hW : Cycle.IsNullHomologous (C.correctionCycle - Q + S) Ω := by
    refine Cycle.isNullHomologous_iff.mpr fun q hq => ?_
    have hQw := (hpoles q hq).2
    have hqRe := (gaussBarnes_rect_pole_geometry C N hT ha hb hq).1
    have hCw := C.windingNumber_correctionCycle hqRe (fun t ht h =>
      hq (h ▸ hC t ht))
    rw [map_add, map_sub, hCw, hQw]
    have hSw : Cycle.windingNumber q S =
        ∑ k ∈ Finset.range (N + 1), if q = (k : ℂ) then 1 else 0 := by
      simp only [S, map_sum, hKw _ q hq]
    rw [hSw]
    rcases gaussBarnes_badPoint hq with ⟨i, k, rfl⟩ | ⟨k, rfl⟩
    · have hqr : (-(![a, b] : Fin 2 → ℂ) i - k).re < r := by
        dsimp only [r]
        fin_cases i <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [C.separates_left i k, hqr, and_true,
        gauss_barnes_left_ne_natCast C i k, ite_false, Finset.sum_const_zero, add_zero,
        sub_self]
    · have hcl : C.baseline < (k : ℝ) := (gauss_barnes_baseline_lt_zero C).trans_le
        (Nat.cast_nonneg _)
      have hR := C.separates_right 0 k
      simp only [Matrix.cons_val_zero, zero_add] at hR
      rw [hR]
      simp only [natCast_re, hcl, true_and, r, natCast_lt_halfInteger_iff, Nat.cast_inj]
      by_cases h : k ≤ N <;> simp [h, Finset.mem_range]
  have hInt := Cycle.homologyCauchyTheorem (isOpen_gaussBarnesDomain a b) hIn
    (differentiableOn_barnesIntegrand (c := c) hz) hW
  change Cycle.integral H (C.correctionCycle - Q + S) = 0 at hInt
  rw [map_add, map_sub] at hInt
  have hSi : Cycle.integral H S =
      ∑ k ∈ Finset.range (N + 1), -(2 * (π : ℂ) * I) * rightBarnesCoefficient a b c z k := by
    simp only [S, map_sum]
    exact Finset.sum_congr rfl fun k _ => hKi k
  have hQcont : ContinuousOn H (frontier (Rectangle A B)) :=
    (continuousOn_barnesIntegrand hz).mono (hQtrace ▸ Cycle.isIn_iff.mp hQ)
  have hQi : Cycle.integral H Q =
      (∫ x in C.baseline..r, H ((x : ℂ) + I * (-T : ℝ))) -
        (∫ x in C.baseline..r, H ((x : ℂ) + I * (T : ℂ))) +
        (∫ y in -T..T, I * H ((r : ℂ) + I * (y : ℂ))) -
        (∫ y in -T..T, I * H ((C.baseline : ℂ) + I * (y : ℂ))) := by
    dsimp only [Q]
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.integral_of_raw,
      Nat.cast_ofNat, ← rectBoundary_def, integral_rectBoundary hQcont]
    have hcomm (y : ℝ) : (y : ℂ) * I = I * (y : ℂ) := mul_comm _ _
    simp only [A, B, gaussBarnesRectPoint_re, gaussBarnesRectPoint_im, smul_eq_mul, hcomm,
      ← intervalIntegral.integral_const_mul]
  have hcH : ContinuousOn H Ω := continuousOn_barnesIntegrand hz
  have hCi := C.integral_correctionCycle (f := H)
    (hcH.mono (mapsTo_iff_image_subset.mp hC))
    (hcH.mono (image_subset_iff.mpr fun y _ => hBase y))
  have hI := integrable_barnesIntegrand_baseline (c := c) C hz
  have hsum : (∫ y in -T..(-C.height), I * H ((C.baseline : ℂ) + I * (y : ℂ))) +
      (∫ y in -C.height..C.height, I * H ((C.baseline : ℂ) + I * (y : ℂ))) +
      (∫ y in C.height..T, I * H ((C.baseline : ℂ) + I * (y : ℂ))) =
      ∫ y in -T..T, I * H ((C.baseline : ℂ) + I * (y : ℂ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI.intervalIntegrable
      hI.intervalIntegrable, intervalIntegral.integral_add_adjacent_intervals
      hI.intervalIntegrable hI.intervalIntegrable]
  have hmid : (∫ t in (0 : ℝ)..1, deriv C.curve t * H (C.curve t)) =
      (∫ t in (0 : ℝ)..1, H (C.curve t) * deriv C.curve t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [hCi, hmid, hQi, hSi, ← Finset.mul_sum] at hInt
  simp only [BarnesContour.partialIntegral_def]
  linear_combination hInt + hsum

private theorem gaussBarnes_right_closure {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) (N : ℕ)
    (ha : -a.re < (N : ℝ) + 1 / 2) (hb : -b.re < (N : ℝ) + 1 / 2)
    (hi : Integrable (fun y : ℝ =>
      I * barnesIntegrand a b c z (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ)))) :
    C.integral (barnesIntegrand a b c z) -
      (∫ y : ℝ, I * barnesIntegrand a b c z (((N : ℝ) + 1 / 2 : ℝ) + I * (y : ℂ))) =
        (2 * (π : ℂ) * I) * ∑ k ∈ Finset.range (N + 1), rightBarnesCoefficient a b c z k := by
  let r := (N : ℝ) + 1 / 2
  have hbr : C.baseline ≤ r := (gauss_barnes_baseline_lt_zero C).le.trans
    (by dsimp only [r]; positivity)
  have hc := (tendstoLocallyUniformlyOn_barnesContour (c := c) C).tendsto_at hz
  have ht := tendsto_integral_barnesIntegrand_horizontal (a := a) (b := b) (c := c)
    hz hbr (d := 1) (by simp)
  have hl := tendsto_integral_barnesIntegrand_horizontal (a := a) (b := b) (c := c)
    hz hbr (d := -1) (by simp)
  have hr := intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot) tendsto_id
  have hlim := ((hc.add ht).sub hl).sub hr
  simp only [add_zero, sub_zero, one_mul, neg_one_mul] at hlim
  have he := (eventually_gt_atTop C.height).mono fun T hT =>
    gaussBarnes_finite_right_closure (c := c) C hz N ha hb hT
  exact tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds

private theorem hasSum_rightBarnesCoefficient {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : ‖z‖ < 1) :
    HasSum (rightBarnesCoefficient a b c z)
      (Gamma a * Gamma b * regularizedGaussHGFun a b c z) := by
  have ha (k : ℕ) : a ≠ -(k : ℂ) := by
    intro e
    apply gauss_barnes_left_ne_natCast C 0 k 0
    simp only [Matrix.cons_val_zero, Nat.cast_zero]
    rw [e]
    ring
  have hb (k : ℕ) : b ≠ -(k : ℂ) := by
    intro e
    apply gauss_barnes_left_ne_natCast C 1 k 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_zero]
    rw [e]
    ring
  refine ((hasSum_regularizedGaussHypergeometricFun_coeff a b c hz).mul_left
    (Gamma a * Gamma b)).congr_fun fun k => ?_
  have hA : Gamma (a + k) = pochhammer a k * Gamma a :=
    (div_eq_iff (Gamma_ne_zero ha)).mp (Gamma_add_nat_div_Gamma_eq a ha)
  have hB : Gamma (b + k) = pochhammer b k * Gamma b :=
    (div_eq_iff (Gamma_ne_zero hb)).mp (Gamma_add_nat_div_Gamma_eq b hb)
  rw [rightBarnesCoefficient, hA, hB]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Closing to the right produces the explicit Gamma residue series in the unit
disc. The orientation sign cancels the sign of `Res Gamma(-s)` and produces `z^n`.
This statement is separate from the vertical tail estimate. Kristensson,
Lemma 5.5, pp. 80–84; Olver, Chapter 8, §6, pp. 299–302. -/
theorem hasSum_barnesContour_right_residues {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Gamma (a + n) * Gamma (b + n) / Gamma (c + n) *
      z ^ n / n.factorial) (C.integral (barnesIntegrand a b c z) / (2 * Real.pi * I)) := by
  let H := barnesIntegrand a b c z
  let κ := 2 * (π : ℂ) * I
  have hκ : κ ≠ 0 := by simp [κ, Real.pi_ne_zero, I_ne_zero]
  let r (N : ℕ) := (N : ℝ) + 1 / 2
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono (fun N => by simp [r])
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
  obtain ⟨hi, hlim⟩ := eventually_integral_barnesIntegrand_right (a := a) (b := b) (c := c) hz hz₁
  have he : ∀ᶠ N : ℕ in atTop,
      (C.integral H - ∫ y : ℝ, I * H ((r N : ℂ) + I * (y : ℂ))) / κ =
        ∑ k ∈ Finset.range (N + 1), rightBarnesCoefficient a b c z k := by
    filter_upwards [hi, hr.eventually_gt_atTop (-a.re), hr.eventually_gt_atTop (-b.re)]
      with N hN hNa hNb
    exact (div_eq_iff hκ).mpr ((gaussBarnes_right_closure C hz N hNa hNb hN).trans (mul_comm _ _))
  have hN := ((tendsto_const_nhds.sub hlim).div_const κ).congr' he
  rw [sub_zero] at hN
  have hs := hasSum_rightBarnesCoefficient (c := c) C hz₁
  have hE := tendsto_nhds_unique (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hN
  change HasSum (rightBarnesCoefficient a b c z) (C.integral H / κ)
  exact hE ▸ hs

private theorem differentiableOn_barnes_param_integral {γ : ℝ → ℂ} {g : ℝ → ℂ} {l r : ℝ}
    (hγ : ContinuousOn γ (uIcc l r)) (hg : IntervalIntegrable g volume l r) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in l..r, g t * (-z) ^ γ t)
      {z : ℂ | -z ∈ slitPlane} := by
  let S : Set ℂ := {z | -z ∈ slitPlane}
  have ho : IsOpen S := isOpen_slitPlane.preimage continuous_neg
  have hc : ContinuousOn (fun p : ℂ × ℝ => (-p.1) ^ γ p.2) (S ×ˢ uIcc l r) :=
    continuous_fst.neg.continuousOn.cpow
      (hγ.comp continuous_snd.continuousOn fun _ hp => hp.2) (fun _ hp => hp.1)
  have hi : IntegrableOn g (uIoc l r) := intervalIntegrable_iff.mp hg
  refine differentiableOn_intervalIntegral_of_locally_dominated ho l r ?_ ?_ ?_
  · intro z hz
    refine hi.aestronglyMeasurable.mul
      ((hc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht => ⟨hz, uIoc_subset_uIcc ht⟩)).aestronglyMeasurable measurableSet_uIoc)
  · filter_upwards with t
    intro z hz
    have H : AnalyticAt ℂ (fun w : ℂ => g t * (-w) ^ γ t) z :=
      analyticAt_const.mul (analyticAt_id.neg.cpow analyticAt_const hz)
    exact H.differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho z hz
    let V := Metric.closedBall z (ε / 2)
    have hV : V ⊆ S := (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK : IsCompact (V ×ˢ uIcc l r) := (isCompact_closedBall _ _).prod isCompact_uIcc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono hV subset_rfl))
    refine ⟨V, Metric.closedBall_mem_nhds z (half_pos hε), fun t => ‖g t‖ * M,
      hi.norm.mul_const M, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (w, t) ⟨hw, uIoc_subset_uIcc ht⟩) (norm_nonneg _)

private theorem analyticOnNhd_barnesContour_integral {a b c : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) :
    AnalyticOnNhd ℂ (fun z : ℂ => C.integral (barnesIntegrand a b c z))
      {z : ℂ | -z ∈ slitPlane} := by
  let S : Set ℂ := {z | -z ∈ slitPlane}
  have ho : IsOpen S := isOpen_slitPlane.preimage continuous_neg
  refine ((tendstoLocallyUniformlyOn_barnesContour (c := c) C).differentiableOn
    (Eventually.of_forall fun T => ?_) ho).analyticOnNhd ho
  have h₁ : -(-1 : ℂ) ∈ slitPlane := by simp
  let V (t : ℝ) : ℂ := (C.baseline : ℂ) + I * (t : ℂ)
  let g (t : ℝ) := I * barnesIntegrand a b c (-1) (V t)
  let f (t : ℝ) := barnesIntegrand a b c (-1) (C.curve t) * deriv C.curve t
  have hV : Continuous V := by fun_prop
  have hg : Integrable g := integrable_barnesIntegrand_baseline C h₁
  have hf : IntervalIntegrable f volume 0 1 := (isIntegrable_barnesIntegrand C h₁).2.1
  have hk (z s : ℂ) :
      barnesIntegrand a b c z s = barnesIntegrand a b c (-1) s * (-z) ^ s := by
    simp [barnesIntegrand]
  have hvEq (z : ℂ) (l r : ℝ) :
      (∫ t in l..r, I * barnesIntegrand a b c z (V t)) =
        ∫ t in l..r, g t * (-z) ^ V t := by
    exact intervalIntegral.integral_congr fun t _ => by rw [hk z, ← mul_assoc]
  have hcEq (z : ℂ) : (∫ t in (0 : ℝ)..1, barnesIntegrand a b c z (C.curve t) * deriv C.curve t) =
      ∫ t in (0 : ℝ)..1, f t * (-z) ^ C.curve t := by
    exact intervalIntegral.integral_congr fun t _ => by rw [hk z]; dsimp only [f]; ring
  have he (z : ℂ) : C.partialIntegral (barnesIntegrand a b c z) T =
      (∫ t in -T..(-C.height), g t * (-z) ^ V t) +
      (∫ t in (0 : ℝ)..1, f t * (-z) ^ C.curve t) +
        ∫ t in C.height..T, g t * (-z) ^ V t := by
    rw [BarnesContour.partialIntegral_def]
    change (∫ t in -T..(-C.height), I * barnesIntegrand a b c z (V t)) + _ +
      (∫ t in C.height..T, I * barnesIntegrand a b c z (V t)) = _
    rw [hvEq, hcEq, hvEq]
  exact (((differentiableOn_barnes_param_integral hV.continuousOn hg.intervalIntegrable).add
    (differentiableOn_barnes_param_integral C.piecewiseC1.continuousOn hf)).add
    (differentiableOn_barnes_param_integral hV.continuousOn hg.intervalIntegrable)).congr
      (fun z _ => he z)

/-- Barnes's complete representation for the principal regularized Gauss function,
with arbitrary finite contour deformations and vertical tails. Integer differences
of the upper parameters are allowed; opposite pole coincidences cannot satisfy
the contour-separation data. Kristensson, Theorem 5.4, pp. 80–84; Olver,
Chapter 8, §6, pp. 299–302. -/
theorem regularizedGaussHypergeometric_eq_barnesContour {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![(0 : ℂ)]) (hz : -z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z =
      C.integral (barnesIntegrand a b c z) / (2 * Real.pi * I * Gamma a * Gamma b) := by
  let S : Set ℂ := {w | -w ∈ slitPlane}
  let F := regularizedGaussHypergeometric a b c
  let G (w : ℂ) := C.integral (barnesIntegrand a b c w) /
    (2 * Real.pi * I * Gamma a * Gamma b)
  have hS : IsOpen S := isOpen_slitPlane.preimage continuous_neg
  have hpre : IsPreconnected S := by
    have he : S = (fun w : ℂ => -w) '' slitPlane := by
      ext w
      constructor
      · intro hw
        exact ⟨-w, hw, neg_neg _⟩
      · rintro ⟨v, hv, rfl⟩
        simpa [S] using hv
    rw [he]
    have H := (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected
    exact H.isPreconnected.image _ continuous_neg.continuousOn
  have hScut : S ⊆ cutPlane := by
    intro w hw
    apply mem_cutPlane.mpr
    change -w ∈ slitPlane at hw
    rcases mem_slitPlane_iff.mp hw with hr | hi
    · left
      simp only [neg_re] at hr
      simp only [sub_re, one_re]
      linarith
    · right
      simpa only [neg_im, neg_ne_zero, sub_im, one_im, zero_sub] using hi
  have hF : AnalyticOnNhd ℂ F S :=
    fun w hw => analyticAt_regularizedGaussHypergeometric a b c (hScut hw)
  have hG : AnalyticOnNhd ℂ G S :=
    fun w hw => (analyticOnNhd_barnesContour_integral (c := c) C w hw).div_const
  have hs (i : Fin 2) (n : ℕ) : (![a, b] : Fin 2 → ℂ) i ≠ -(n : ℂ) := by
    intro he
    apply gauss_barnes_left_ne_natCast C i n 0
    rw [he, neg_neg, sub_self, Nat.cast_zero]
  have hA : Gamma a ≠ 0 := Gamma_ne_zero (by simpa using hs 0)
  have hB : Gamma b ≠ 0 := Gamma_ne_zero (by simpa using hs 1)
  have hκ : 2 * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hu (w : ℂ) (hw : w ∈ S) (hw₁ : ‖w‖ < 1) : F w = G w := by
    have he := (hasSum_rightBarnesCoefficient (c := c) C hw₁).unique
      (hasSum_barnesContour_right_residues (c := c) C hw hw₁)
    have he' := (eq_div_iff hκ).mp he
    dsimp only [F, G]
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw₁]
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hκ hA) hB)).mpr
    linear_combination he'
  let w : ℂ := -((1 / 2 : ℝ) : ℂ)
  have hw : w ∈ S := by
    change -(-((1 / 2 : ℝ) : ℂ)) ∈ slitPlane
    rw [neg_neg]
    exact ofReal_mem_slitPlane.mpr (by norm_num)
  have hw₁ : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_neg, norm_real, Real.norm_eq_abs]
    norm_num
  have he : F =ᶠ[𝓝 w] G := by
    filter_upwards [hS.mem_nhds hw, (isOpen_lt continuous_norm continuous_const).mem_nhds hw₁]
      with u huS huB
    exact hu u huS huB
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hpre hw he hz

end DLMF.Hypergeometric
