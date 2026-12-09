/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import DLMFMathlib.Algebra.BigOperators
import DLMFMathlib.Analysis.BoundedVariation.Series
import DLMFMathlib.Analysis.Fourier.PoissonBoundedVariation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Shifted, twisted Poisson summation for integrable functions of bounded variation

Temme, *Special Functions* (1996), Theorem 12.2, pages 326–327, with midpoint
values at jumps and the absolute value of the spacing. The Fourier side is an
ordered symmetric limit, and the spatial samples are absolutely summable.
The proof uses periodization at unit spacing after an affine transformation and modulation.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform Real Topology

namespace Real

/-- Summing the variations on the integer cells bounds the variation on the whole line. -/
private theorem variation_le_tsum_int_cells (g : ℝ → ℂ) :
    eVariationOn g univ ≤ ∑' n : ℤ, eVariationOn g (Icc (n : ℝ) (n + 1)) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  apply iSup_le
  rintro ⟨s, t⟩
  apply iSup_le
  intro hst
  obtain ⟨A, hA⟩ := exists_int_le s
  obtain ⟨B, hB⟩ := exists_int_ge t
  have hab : A ≤ B := by exact_mod_cast hA.trans (hst.2.2.trans hB)
  let N := (B - A).toNat
  have hN : A + (N : ℤ) = B := by
    have := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    dsimp only [N]
    omega
  have hpartition := eVariationOn.sum' g (I := fun k : ℕ => ((A + (k : ℤ) : ℤ) : ℝ))
    (fun i j h => by
      dsimp only
      exact_mod_cast (show A + (i : ℤ) ≤ A + (j : ℤ) by omega)) (n := N)
  have he (k : ℕ) : ((A + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
      ((A + (k : ℤ) : ℤ) : ℝ) + 1 := by push_cast; ring
  simp only [he, Nat.cast_zero, add_zero, hN] at hpartition
  simp only [univ_inter]
  calc
    _ ≤ eVariationOn g (Icc (A : ℝ) (B : ℝ)) :=
      eVariationOn.mono g (Icc_subset_Icc hA hB)
    _ = ∑ k ∈ Finset.range N, eVariationOn g (Icc ((A + (k : ℤ) : ℤ) : ℝ)
        (((A + (k : ℤ) : ℤ) : ℝ) + 1)) := hpartition.symm
    _ ≤ _ := (sum_le_tsum _).trans
      (tsum_comp_le_tsum_of_injective (f := fun k : ℕ => A + (k : ℤ))
        (fun i j h => by dsimp only at h; omega)
        (fun n : ℤ => eVariationOn g (Icc (n : ℝ) (n + 1))))

/-- The oscillatory factor is globally Lipschitz with constant the absolute frequency. -/
private theorem lipschitzWith_twist (a x : ℝ) :
    LipschitzWith |a|.toNNReal (fun t : ℝ => Complex.exp (I * (a * (t - x) : ℝ))) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
  let E (u : ℝ) := Complex.exp (I * (a * (u - x) : ℝ))
  have he : E s - E t = (Complex.exp (I * (a * (s - t) : ℝ)) - 1) * E t := by
    rw [sub_mul, one_mul]
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul]
  have hn : ‖E t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [hn, mul_one, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- An integrable bounded-variation function retains bounded variation after modulation. -/
private theorem boundedVariationOn_twist {g : ℝ → ℂ}
    (hg : Integrable g) (hbv : BoundedVariationOn g univ) (a x : ℝ) :
    BoundedVariationOn (fun t : ℝ => Complex.exp (I * (a * (t - x) : ℝ)) * g t) univ := by
  let E (u : ℝ) := Complex.exp (I * (a * (u - x) : ℝ))
  let C (n : ℤ) := Icc (n : ℝ) (n + 1)
  have hnorm (u : ℝ) : ‖E u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  obtain ⟨B, hB, hbound⟩ := exists_summable_norm_bound_int_unit hg hbv
  have hnonneg (n : ℤ) : 0 ≤ B n :=
    (norm_nonneg _).trans (hbound n 0 ⟨le_rfl, zero_le_one⟩)
  have hv := hbv.summable_variation_int_unit
  have hlocal (n : ℤ) : eVariationOn E (C n) ≤ ENNReal.ofReal |a| := by
    have h := (lipschitzWith_twist a x).lipschitzOnWith.comp_eVariationOn_le
      (g := id) (s := C n) (mapsTo_univ _ _)
    have hc : ENNReal.ofReal |a| = (|a|.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (abs_nonneg _)]
    rw [hc]
    simpa [C, E, eVariationOn_id_Icc] using h
  have hcell (n : ℤ) : eVariationOn (E • g) (C n) ≤
      ENNReal.ofReal ((eVariationOn g (C n)).toReal + B n * |a|) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (hnonneg n) (abs_nonneg _)),
      ENNReal.ofReal_toReal (hbv.mono (subset_univ _)), ENNReal.ofReal_mul (hnonneg n), ← one_mul
        (eVariationOn g (C n))]
    have hE (t : ℝ) (_ : t ∈ C n) : ‖E t‖ₑ ≤ 1 := by rw [← eNorm_norm, hnorm]; simp
    have hG (t : ℝ) (ht : t ∈ C n) : ‖g t‖ₑ ≤ ENNReal.ofReal (B n) := by
      have ht' : t - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [sub_add_cancel] using hbound n _ ht')
    apply (eVariationOn_smul_le hE hG).trans
    gcongr
    exact hlocal n
  have hs : Summable (fun n => (eVariationOn g (C n)).toReal + B n * |a|) :=
    hv.add (hB.mul_right _)
  have hs' := ENNReal.ofReal_tsum_of_nonneg
    (fun n => add_nonneg ENNReal.toReal_nonneg (mul_nonneg (hnonneg n) (abs_nonneg _))) hs
  have h := (variation_le_tsum_int_cells (E • g)).trans (tsum_le_tsum hcell)
  rw [← hs'] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- The modulation and signed affine change of variable transform each negative Fourier sample
into its positive twisted Fourier integral. -/
private theorem fourier_twist_affine (f : ℝ → ℂ) (a x : ℝ) {b : ℝ} (hb : b ≠ 0) (n : ℤ) :
    𝓕 (fun t : ℝ => Complex.exp (I * (a * (t - 1 / 2) : ℝ)) * f (x + b * (t - 1 / 2)))
      ((-n : ℤ) : ℝ) * Complex.exp (2 * π * I * (-n : ℤ) * ((1 / 2 : ℝ) : ℂ)) =
    ((|b| : ℝ) : ℂ)⁻¹ *
      ((∫ t : ℝ, f t * Complex.exp (I * t * ((2 * π * n + a) / b))) *
        Complex.exp (-I * x * ((2 * π * n + a) / b))) := by
  let F (t : ℝ) := f t * Complex.exp (I * (t - x) * ((2 * π * n + a) / b))
  calc
    _ = ∫ t : ℝ, F (x + b * (t - 1 / 2)) := by
      rw [Real.fourier_eq', ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, Real.inner_apply, smul_eq_mul]
      have h : (x : ℂ) + ↑b * (↑t - 1 / 2) - ↑x = ↑b * (↑t - 1 / 2) := by ring
      push_cast
      rw [h]
      conv_rhs => rw [mul_comm]
      rw [mul_right_comm _ _ (Complex.exp _), ← mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      field_simp [Complex.ofReal_ne_zero.mpr hb]
      ring
    _ = |b|⁻¹ • ∫ t : ℝ, F t := by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun t : ℝ => F (x + b * (t - 1 / 2))) (1 / 2)]
      simp only [add_sub_cancel_right]
      rw [Measure.integral_comp_mul_left (fun u : ℝ => F (x + u)) b,
        integral_add_left_eq_self, abs_inv]
    _ = _ := by
      simp only [Complex.real_smul, ofReal_inv, F, ← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      conv_rhs => rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring

/-- A signed affine map preserves or exchanges the two traces according to its sign.
Their midpoint always acquires the same phase factor. -/
private theorem midpoint_twist_affine {f : ℝ → ℂ} {a x b : ℝ}
    (hf : BoundedVariationOn f univ)
    (hq : BoundedVariationOn
      (fun t : ℝ => Complex.exp (I * (a * (t - 1 / 2) : ℝ)) * f (x + b * (t - 1 / 2))) univ)
    (hb : b ≠ 0) (k : ℤ) :
    let q (t : ℝ) := Complex.exp (I * (a * (t - 1 / 2) : ℝ)) * f (x + b * (t - 1 / 2))
    (Function.rightLim q ((1 / 2 : ℝ) + k) + Function.leftLim q ((1 / 2 : ℝ) + k)) / 2 =
      Complex.exp (I * k * a) *
        ((Function.leftLim f (x + k * b) + Function.rightLim f (x + k * b)) / 2) := by
  intro q
  let y := (1 / 2 : ℝ) + k
  let z := x + (k : ℝ) * b
  let φ (t : ℝ) := x + b * (t - 1 / 2)
  let E (t : ℝ) := Complex.exp (I * (a * (t - 1 / 2) : ℝ))
  have hy : φ y = z := by dsimp only [φ, y, z]; ring
  have he : E y = Complex.exp (I * k * a) := by
    dsimp only [E, y]
    congr 1
    push_cast
    ring
  have hφ : Tendsto φ (𝓝 y) (𝓝 z) := by
    rw [← hy]
    exact (by unfold φ; fun_prop : ContinuousAt φ y).tendsto
  have hE : Tendsto E (𝓝 y) (𝓝 (Complex.exp (I * k * a))) := by
    rw [← he]
    exact (by unfold E; fun_prop : ContinuousAt E y).tendsto
  have hside {s t : Set ℝ} (h : MapsTo φ s t) : Tendsto φ (𝓝[s] y) (𝓝[t] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin h⟩
  by_cases hb' : 0 < b
  · have hmono : StrictMono φ := by
      intro s t hst
      simpa only [φ, add_comm x] using
        add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hst (1 / 2)) hb') x
    have hl : Tendsto φ (𝓝[<] y) (𝓝[<] z) :=
      hside fun t ht => mem_Iio.mpr ((hmono (mem_Iio.mp ht)).trans_eq hy)
    have hr : Tendsto φ (𝓝[>] y) (𝓝[>] z) :=
      hside fun t ht => mem_Ioi.mpr (hy.symm.trans_lt (hmono (mem_Ioi.mp ht)))
    have hleft := tendsto_nhds_unique (hq.tendsto_leftLim y)
      ((hE.mono_left nhdsWithin_le_nhds).mul ((hf.tendsto_leftLim z).comp hl))
    have hright := tendsto_nhds_unique (hq.tendsto_rightLim y)
      ((hE.mono_left nhdsWithin_le_nhds).mul ((hf.tendsto_rightLim z).comp hr))
    rw [hleft, hright]
    ring
  · have hanti : StrictAnti φ := by
      intro s t hst
      simpa only [φ, add_comm x] using add_lt_add_left
        (mul_lt_mul_of_neg_left (sub_lt_sub_right hst (1 / 2))
          (lt_of_le_of_ne (le_of_not_gt hb') hb)) x
    have hl : Tendsto φ (𝓝[<] y) (𝓝[>] z) :=
      hside fun t ht => mem_Ioi.mpr (hy.symm.trans_lt (hanti (mem_Iio.mp ht)))
    have hr : Tendsto φ (𝓝[>] y) (𝓝[<] z) :=
      hside fun t ht => mem_Iio.mpr ((hanti (mem_Ioi.mp ht)).trans_eq hy)
    have hleft := tendsto_nhds_unique (hq.tendsto_leftLim y)
      ((hE.mono_left nhdsWithin_le_nhds).mul ((hf.tendsto_rightLim z).comp hl))
    have hright := tendsto_nhds_unique (hq.tendsto_rightLim y)
      ((hE.mono_left nhdsWithin_le_nhds).mul ((hf.tendsto_leftLim z).comp hr))
    rw [hleft, hright]
    ring

/-- Full bounded-variation Poisson summation, with arbitrary translation, real twist
and nonzero signed spacing. No continuity or integrable monotone envelope is assumed.
Temme, Theorem 12.2, pp. 326–327, with the midpoint convention at jumps and the absolute
value of the spacing corrected from the printed statement. -/
theorem tendsto_sum_Icc_twistedFourier_of_boundedVariationOn (f : ℝ → ℂ)
    (hf : Integrable f) (hbv : BoundedVariationOn f univ) (a x : ℝ)
    {b : ℝ} (hb : b ≠ 0) :
    Summable (fun n : ℤ => ‖(Function.leftLim f (x + n * b) +
      Function.rightLim f (x + n * b)) / 2‖) ∧
    Tendsto (fun M : ℕ => ((|b| : ℝ) : ℂ)⁻¹ *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (∫ t : ℝ, f t * cexp (I * t * ((2 * π * m + a) / b))) *
          cexp (-I * x * ((2 * π * m + a) / b))) atTop
      (𝓝 (∑' n : ℤ, cexp (I * n * a) *
        ((Function.leftLim f (x + n * b) + Function.rightLim f (x + n * b)) / 2))) := by
  let E (t : ℝ) := Complex.exp (I * (a * (t - 1 / 2) : ℝ))
  let φ (t : ℝ) := x + b * (t - 1 / 2)
  let g (t : ℝ) := f (φ t)
  let q (t : ℝ) := E t * g t
  have hg : Integrable g := ((hf.comp_add_left x).comp_mul_left' hb).comp_sub_right (1 / 2)
  have he : Continuous E := by unfold E; fun_prop
  have hen (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hq : Integrable q := by
    refine hg.mono (he.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun t => by simp only [q, norm_mul, hen, one_mul, le_rfl]
  have hbvg : BoundedVariationOn g univ := by
    apply ne_top_of_le_ne_top hbv
    rcases le_or_gt 0 b with hb' | hb'
    · apply eVariationOn.comp_le_of_monotoneOn f φ _ (mapsTo_univ _ _)
      intro s _ t _ hst
      dsimp only [φ]
      gcongr
    · apply eVariationOn.comp_le_of_antitoneOn f φ _ (mapsTo_univ _ _)
      intro s _ t _ hst
      simpa only [φ, add_comm x] using add_le_add_left
        (mul_le_mul_of_nonpos_left (sub_le_sub_right hst (1 / 2)) hb'.le) x
  have hbvq : BoundedVariationOn q univ := boundedVariationOn_twist hg hbvg a (1 / 2)
  have hpoint : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := tendsto_sum_Icc_fourier_of_boundedVariationOn_midpoints_on_unit hq hbvq hpoint
  have hmid (k : ℤ) :
      (Function.rightLim q ((1 / 2 : ℝ) + k) + Function.leftLim q ((1 / 2 : ℝ) + k)) / 2 =
        Complex.exp (I * k * a) *
          ((Function.leftLim f (x + k * b) + Function.rightLim f (x + k * b)) / 2) :=
    midpoint_twist_affine hbv hbvq hb k
  have hnmid (k : ℤ) :
      ‖(Function.rightLim q ((1 / 2 : ℝ) + k) + Function.leftLim q ((1 / 2 : ℝ) + k)) / 2‖ =
        ‖(Function.leftLim f (x + k * b) + Function.rightLim f (x + k * b)) / 2‖ := by
    have hek : I * (k : ℂ) * (a : ℂ) = I * ((k : ℝ) * a : ℝ) := by
      push_cast
      ring
    rw [hmid, norm_mul, hek, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine ⟨h.1.congr hnmid, ?_⟩
  have hh := h.2
  simp only [hmid] at hh
  refine hh.congr fun N => ?_
  let G (n : ℤ) := 𝓕 q (n : ℝ) * Complex.exp (2 * π * I * n * ((1 / 2 : ℝ) : ℂ))
  have hs : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G n =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G (-n) := by
    rw [Finset.sum_Icc_neg_natCast_eq_sum_range, Finset.sum_Icc_neg_natCast_eq_sum_range]
    simp only [neg_zero, neg_neg]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  rw [Finset.mul_sum]
  exact hs.trans (Finset.sum_congr rfl fun n _ => fourier_twist_affine f a x hb n)

end Real
