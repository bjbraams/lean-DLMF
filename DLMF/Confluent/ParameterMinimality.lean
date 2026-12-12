/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.KummerProperties
import DLMF.Confluent.TricomiRotated
import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.UpperParameterKernel

/-!
# Minimal solutions and stable recurrence directions

Temme, *Special Functions* (1996), Chapter 13, §§13.3–13.4. Consecutive ratios,
relative growth and normalized backward approximation are distinguished from
large-argument asymptotics. The upper-parameter Tricomi rate follows from
the Laplace kernel near its saddle. The upper-parameter Kummer rate follows from
positive Gamma moments and comparison with the hyperbolic cosine series. The
lower-parameter Kummer rate follows from the large-denominator expansion and
the Gamma-ratio limit. The lower-parameter Tricomi rate follows from the
power moments of its translated Laplace density. The upper-parameter kernel and the
logarithmic growth of `U` and `M` live in `DLMF.Confluent.UpperParameterKernel`.
-/

public noncomputable section
open Complex Filter Asymptotics MeasureTheory Set DLMF.Hypergeometric
open scoped Topology Nat Real
namespace DLMF.Confluent

/-- Gamma normalization of the upper-parameter Kummer sequence has polynomial growth. -/
private theorem tendsto_upperParameter_gamma_ratio (a c : ℝ) :
    Tendsto (fun n : ℕ => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c) /
      (n : ℂ) ^ ((c : ℂ) - 1)) atTop (𝓝 1) := by
  have h := (DLMF.Gamma.Gamma_ratio_power (a := (a : ℂ)) (b := (a : ℂ) + 1 - c)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_natCast]
  have h₁ : (n : ℂ) + ((a : ℂ) + 1 - c) = a + n + 1 - c := by ring
  have h₂ : (a : ℂ) - ((a : ℂ) + 1 - c) = (c : ℂ) - 1 := by ring
  rw [h₁, h₂, add_comm (n : ℂ) (a : ℂ)]

/-- Upper-parameter Kummer logarithmic growth, Temme §13.3, Example 7,
p. 341. -/
theorem Real.tendsto_log_norm_kummerM_upper_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log ‖Complex.Gamma (a + n) *
      kummerM (a + n) c z / Complex.Gamma (a + n + 1 - c)‖ / Real.sqrt n)
      atTop (𝓝 (2 * Real.sqrt z)) := by
  let Q : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c)
  let R : ℕ → ℝ := fun n => ‖Q n / (n : ℂ) ^ ((c : ℂ) - 1)‖
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hNat
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [norm_one] using (tendsto_upperParameter_gamma_ratio a c).norm
  have hR₀ : ∀ᶠ n in atTop, 0 < R n := hR.eventually (Ioi_mem_nhds zero_lt_one)
  have hlogR := (Real.continuousAt_log one_ne_zero).tendsto.comp hR
  rw [Real.log_one] at hlogR
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  simp only [← Real.sqrt_eq_rpow] at hlog
  have hLogQ : Tendsto (fun n : ℕ => Real.log ‖Q n‖ / Real.sqrt n) atTop (𝓝 0) := by
    have h := (hlogR.div_atTop hS).add ((hlog.comp hNat).const_mul (c - 1))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hN, hR₀] with n hn hr
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hp : 0 < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn₀ _
    have hpc : (n : ℂ) = (((n : ℝ) : ℂ)) := by push_cast; rfl
    have hRn : R n = ‖Q n‖ / (n : ℝ) ^ (c - 1) := by
      dsimp only [R]
      rw [norm_div, hpc, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]
    have hQ₀ : 0 < ‖Q n‖ := by
      rw [hRn] at hr
      exact (div_pos_iff_of_pos_right hp).1 hr
    simp only [Function.comp_apply, hRn, Real.log_div hQ₀.ne' hp.ne', Real.log_rpow hn₀]
    ring
  have hShift : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a hNat
  have hRatio : Tendsto (fun n : ℕ => Real.sqrt (a + n) / Real.sqrt n) atTop (𝓝 1) := by
    have hA : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have h := (hA.div_atTop hNat).const_add 1
    rw [add_zero] at h
    have hnorm : Tendsto (fun n : ℕ => (a + n) / (n : ℝ)) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [hN] with n hn
      have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      field_simp
      ring
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
    rw [Real.sqrt_one] at hs
    refine hs.congr fun n => ?_
    simp only [Function.comp_apply, Real.sqrt_div (by positivity : 0 ≤ a + (n : ℝ))]
  have hRate : Tendsto (fun n : ℕ => Real.log ‖kummerM (a + n) c z‖ / Real.sqrt n)
      atTop (𝓝 (2 * Real.sqrt z)) := by
    have h := ((tendsto_log_re_kummerM_atTop hc hz).comp hShift).mul hRatio
    rw [mul_one] at h
    refine h.congr fun n => ?_
    have ha₀ : 0 < a + (n : ℝ) := by positivity
    have hroot := Real.sqrt_pos.2 ha₀
    simp only [Function.comp_apply, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
      norm_kummerM_of_nonneg ha₀.le hc hz.le]
    field_simp [hroot.ne']
  have h := hLogQ.add hRate
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hR₀] with n hr
  have hQ₀ : ‖Q n‖ ≠ 0 := by
    intro hzero
    simp only [R, norm_div, hzero, zero_div, lt_self_iff_false] at hr
  have ha₀ : 0 ≤ a + (n : ℝ) := by positivity
  have hM₀ : ‖kummerM (a + n) c z‖ ≠ 0 := by
    have hpos := zero_lt_one.trans_le (one_le_re_kummerM_of_nonneg ha₀ hc hz.le)
    rw [← norm_kummerM_of_nonneg ha₀ hc hz.le, Complex.ofReal_add, Complex.ofReal_natCast] at hpos
    exact hpos.ne'
  have he : Gamma ((a : ℂ) + n) * kummerM (a + n) c z / Gamma (a + n + 1 - c) =
      Q n * kummerM (a + n) c z := by
    dsimp only [Q]
    ring
  rw [he, norm_mul, Real.log_mul hQ₀ hM₀, add_div]

/-- The upper-parameter Tricomi solution is minimal, Temme §13.3, Example 7. -/
theorem Real.tendsto_kummerU_div_kummerM_upper_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun n : ℕ =>
      (Complex.Gamma (a + n) * kummerU (a + n) c z / Complex.Gamma a) /
        (Complex.Gamma (a + n) * kummerM (a + n) c z /
          Complex.Gamma (a + n + 1 - c))) atTop (𝓝 0) := by
  let A : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) * kummerU (a + n) c z / Gamma a
  let B : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) * kummerM (a + n) c z /
    Gamma ((a : ℂ) + n + 1 - c)
  let Q : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c)
  have hZ : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hS : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hU : ∀ᶠ n in atTop, Real.log ‖A n‖ / Real.sqrt n < -Real.sqrt z :=
    (Real.tendsto_log_norm_kummerU_upper_parameter ha hc hz).eventually_lt_const (by linarith)
  have hQ : Tendsto (fun n : ℕ => Q n / (n : ℂ) ^ ((c : ℂ) - 1)) atTop (𝓝 1) :=
    tendsto_upperParameter_gamma_ratio a c
  have hQNorm : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖Q n / (n : ℂ) ^ ((c : ℂ) - 1)‖ := by
    have h := hQ.norm
    rw [norm_one] at h
    exact h.eventually (Ioi_mem_nhds (by norm_num))
  let g : ℕ → ℝ := fun n => 2 * (n : ℝ) ^ (1 - c) * Real.exp (-Real.sqrt z * Real.sqrt n)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * (1 - c)) (Real.sqrt z) hZ).comp hS).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have hp : Real.sqrt (n : ℝ) ^ (2 * (1 - c)) = (n : ℝ) ^ (1 - c) := by
      rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [Function.comp_apply, hp, g]
    ring
  show Tendsto (fun n : ℕ => A n / B n) atTop (𝓝 0)
  refine squeeze_zero_norm' (a := g) ?_ hg
  filter_upwards [hU, hQNorm, eventually_gt_atTop (0 : ℕ)] with n hu hq hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hs := Real.sqrt_pos.2 hn₀
  have hA : ‖A n‖ ≤ Real.exp (-Real.sqrt z * Real.sqrt n) := by
    by_cases hA0 : ‖A n‖ = 0
    · rw [hA0]
      positivity
    · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0))).1
        ((div_lt_iff₀ hs).1 hu).le
  have hp : 0 < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn₀ _
  have hQn : (n : ℝ) ^ (c - 1) / 2 ≤ ‖Q n‖ := by
    have hpc : (n : ℂ) = (((n : ℝ) : ℂ)) := by push_cast; rfl
    rw [norm_div, hpc, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.sub_re,
      Complex.ofReal_re, Complex.one_re] at hq
    have h := (lt_div_iff₀ hp).1 hq
    linarith [h]
  have hMn : 1 ≤ ‖kummerM ((a : ℂ) + n) c z‖ := by
    have ha' : 0 ≤ a + (n : ℝ) := by positivity
    have hm := (one_le_re_kummerM_of_nonneg ha' hc hz.le).trans (Complex.re_le_norm _)
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using hm
  have hBn : (n : ℝ) ^ (c - 1) / 2 ≤ ‖B n‖ := by
    calc
      _ ≤ ‖Q n‖ := hQn
      _ ≤ ‖Q n‖ * ‖kummerM ((a : ℂ) + n) c z‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hMn (norm_nonneg _)
      _ = _ := by
        rw [← norm_mul]
        dsimp only [Q, B]
        ring_nf
  rw [norm_div]
  calc
    _ ≤ Real.exp (-Real.sqrt z * Real.sqrt n) / ((n : ℝ) ^ (c - 1) / 2) :=
      div_le_div₀ (Real.exp_pos _).le hA (half_pos hp) hBn
    _ = g n := by
      have he : 1 - c = -(c - 1) := by ring
      dsimp only [g]
      rw [he, Real.rpow_neg hn₀.le]
      ring

-- The original positive-parameter interface is retained.
-- `_ha`, `_hc`, `_hz` are hypotheses of the source statement; the proof does not use them.
/-- The normalized lower-parameter Kummer solution, Temme §13.3, Example 8,
p. 342. -/
theorem Real.isEquivalent_kummerM_lower_parameter {a c z : ℝ}
    (_ha : 0 < a) (_hc : 0 < c) (_hz : 0 < z) :
    (fun n : ℕ => Complex.Gamma (c + n - a) * kummerM a (c + n) z /
      Complex.Gamma (c + n)) ~[atTop] (fun n : ℕ => (n : ℂ) ^ (-(a : ℂ))) := by
  have hB := kummerM_large_b (a : ℂ) (z : ℂ) 1
  simp only [Finset.sum_range_one, pochhammer_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, pow_zero, pow_one] at hB
  have hI : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    rw [Complex.ofReal_zero] at h
    exact h.congr fun x => Complex.ofReal_inv x
  have hM : Tendsto (fun t : ℝ => kummerM a t z) atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using (hB.trans_tendsto hI).add_const (1 : ℂ)
  have hMN := hM.comp (tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hRatio := (DLMF.Gamma.Gamma_ratio_power (a := (c : ℂ) - a) (b := (c : ℂ))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply isEquivalent_of_tendsto_one
  rw [← mul_one (1 : ℂ)]
  refine (hRatio.mul hMN).congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_natCast, Pi.div_apply]
  have h₁ : (n : ℂ) + ((c : ℂ) - a) = c + n - a := by ring
  have h₂ : (c : ℂ) - a - c = -a := by ring
  rw [h₁, h₂, add_comm (n : ℂ) (c : ℂ)]
  ring

/-- Tricomi's translated Laplace density, extended by zero below its left endpoint. -/
private def lowerParameterDensity (a c z : ℝ) (s : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun t => Real.exp (-z * t) * (t - 1) ^ (a - 1) * t ^ (c - a)) s

/-- Weighted moments of the translated density, expressed by the Laplace integral for `U`. -/
private lemma lowerParameterDensity_moment {a c z : ℝ} (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun t => lowerParameterDensity a c z t * t ^ n) (Ioi 0) ∧
      kummerU a (c + (n + 1 : ℕ)) z =
        Complex.exp z / Gamma a *
          (((∫ t in Ioi (0 : ℝ), lowerParameterDensity a c z t * t ^ n) : ℝ) : ℂ) := by
  let K (t : ℝ) := Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (c + (n : ℝ) - a)
  let H (s : ℝ) := (Real.exp (-z * s) * (s - 1) ^ (a - 1) * s ^ (c - a)) * s ^ n
  have hK (t : ℝ) (ht : 0 < t) :
      (K t : ℂ) = exp (-(z : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((c : ℂ) + (n + 1 : ℕ) - a - 1) := by
    have h₁ : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h₂ : ((c : ℂ) + (n + 1 : ℕ) - a - 1) = ((c + (n : ℝ) - a : ℝ) : ℂ) := by
      push_cast
      ring
    have h₃ : 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
    rw [h₁, h₂, h₃, ← ofReal_cpow ht.le, ← ofReal_cpow (by positivity : 0 ≤ 1 + t),
      ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul]
  have haC : 0 < (a : ℂ).re := by simpa only [ofReal_re]
  have hzC : 0 < (z : ℂ).re := by simpa only [ofReal_re]
  have hiK : IntegrableOn K (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrable_kummerU_laplace
      (b := (c : ℂ) + (n + 1 : ℕ)) haC hzC).norm
      (fun t ht => ?_) measurableSet_Ioi
    have ht₀ : 0 < t := ht
    rw [← hK t ht₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      dsimp only [K]
      positivity)]
  have hshift (t : ℝ) (ht : 0 < t) : H (t + 1) = Real.exp (-z) * K t := by
    dsimp only [H, K]
    rw [add_sub_cancel_right, show -z * (t + 1) = -z + -z * t by ring, Real.exp_add,
      add_comm t 1, ← Real.rpow_natCast (1 + t) n, ← mul_assoc, ← mul_assoc]
    have hp := (Real.rpow_add (by positivity : 0 < 1 + t) (c - a) (n : ℝ)).symm
    calc
      _ = Real.exp (-z) * Real.exp (-z * t) * t ^ (a - 1) *
          ((1 + t) ^ (c - a) * (1 + t) ^ (n : ℝ)) := by ring
      _ = _ := by rw [hp, show c - a + (n : ℝ) = c + (n : ℝ) - a by ring]
  have hTrans := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
  have hEmb := (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
  have hset : (fun s : ℝ => s + 1) ⁻¹' Ioi 1 = Ioi 0 := by
    ext t
    simp
  have hsub := hTrans.setIntegral_preimage_emb hEmb H (Ioi 1)
  rw [hset, setIntegral_congr_fun measurableSet_Ioi (fun t ht => hshift t ht),
    integral_const_mul] at hsub
  have hiH : IntegrableOn H (Ioi 1) := by
    have h := hTrans.integrableOn_comp_preimage hEmb (f := H) (s := Ioi 1)
    rw [hset] at h
    exact h.mp (IntegrableOn.congr_fun (hiK.const_mul _)
      (fun t ht => (hshift t ht).symm) measurableSet_Ioi)
  have hInd : (fun t => lowerParameterDensity a c z t * t ^ n) = (Ioi 1).indicator H := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [lowerParameterDensity, H, ht]
  have hM : (∫ t in Ioi (0 : ℝ), lowerParameterDensity a c z t * t ^ n) =
      Real.exp (-z) * ∫ t in Ioi 0, K t := by
    rw [hInd, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    exact hsub.symm
  refine ⟨hInd ▸ (hiH.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
  rw [kummerU_laplace haC hzC,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hK t ht).symm),
    integral_complex_ofReal, hM, ofReal_mul, ofReal_exp, ofReal_neg, exp_neg]
  have he : exp (z : ℂ) ≠ 0 := exp_ne_zero _
  field_simp

/-- The translated Tricomi weight approaches the Gamma density at infinity. -/
private lemma isEquivalent_lowerParameterDensity (a c z : ℝ) :
    lowerParameterDensity a c z ~[atTop] (fun t => Real.exp (-z * t) * t ^ (c - 1)) := by
  apply isEquivalent_of_tendsto_one
  have hlim : Tendsto (fun t : ℝ => 1 - t⁻¹) atTop (𝓝 1) := by
    have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [sub_zero] using hInv.const_sub 1
  have hcont : ContinuousAt (fun x : ℝ => x ^ (a - 1)) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have h := hcont.tendsto.comp hlim
  simp only [Real.one_rpow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht
  simp only [Function.comp_apply, lowerParameterDensity, indicator_of_mem (show t ∈ Ioi 1 from ht),
    Pi.div_apply]
  rw [show 1 - t⁻¹ = (t - 1) / t by field_simp,
    Real.div_rpow (sub_nonneg.mpr ht.le) ht₀.le,
    show c - 1 = (c - a) + (a - 1) by ring, Real.rpow_add ht₀]
  have _h₁ := (Real.exp_pos (-z * t)).ne'
  have h₂ := (Real.rpow_pos_of_pos ht₀ (c - a)).ne'
  have h₃ := (Real.rpow_pos_of_pos ht₀ (a - 1)).ne'
  field_simp

/-- The lower-parameter Tricomi dominant solution, including the factor `exp z`,
as the lower parameter tends to infinity through positive integer shifts
(Temme, §13.3, Example 8). -/
theorem Real.isEquivalent_kummerU_lower_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    (fun n : ℕ => kummerU a (c + n) z) ~[atTop]
      (fun n : ℕ => Complex.exp z * (z : ℂ) ^ (1 - c - n : ℂ) *
        Complex.Gamma (c + n - 1) / Complex.Gamma a) := by
  let G (t : ℝ) := Real.exp (-z * t) * t ^ (c - 1)
  have hpos (t : ℝ) (ht : 0 < t) : 0 < G t :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)
  have hpow (n : ℕ) (t : ℝ) (ht : 0 < t) :
      G t * t ^ n = t ^ (c + (n : ℝ) - 1) * Real.exp (-(z * t)) := by
    dsimp only [G]
    rw [show c + (n : ℝ) - 1 = (c - 1) + n by ring,
      Real.rpow_add ht, Real.rpow_natCast, neg_mul]
    ring
  have hcN (n : ℕ) : 0 < c + (n : ℝ) := by positivity
  have hG n : IntegrableOn (fun t => G t * t ^ n) (Ioi 0) := by
    have he := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c + (n : ℝ) - 1)
      (by linarith [hcN n]) one_pos hz
    refine he.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, hpow n t ht, neg_mul]
  have hval (n : ℕ) : (∫ t in Ioi (0 : ℝ), G t * t ^ n) =
      (1 / z) ^ (c + (n : ℝ)) * Real.Gamma (c + (n : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hpow n t ht),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (hcN n) hz]
  have h := (isEquivalent_lowerParameterDensity a c z).integral_Ioi_mul_pow hpos
    (fun n => (lowerParameterDensity_moment ha hz n).1) hG
  let F : ℕ → ℝ := fun n => ∫ t in Ioi 0, lowerParameterDensity a c z t * t ^ n
  let M : ℕ → ℝ := fun n => ∫ t in Ioi 0, G t * t ^ n
  have hRatio : Tendsto (fun n => F n / M n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => by
      dsimp only [M]
      rw [hval]
      exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.Gamma_pos_of_pos (hcN n))).ne')).mp h
  have hC : Tendsto (fun n => ((F n / M n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hRatio
    rw [ofReal_one] at h
    exact h
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hC.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [(lowerParameterDensity_moment (c := c) ha hz n).2, ofReal_div]
  have hM (n : ℕ) : (M n : ℂ) = (z : ℂ) ^ (1 - c - (n + 1 : ℕ) : ℂ) *
      Gamma (c + (n + 1 : ℕ) - 1) := by
    dsimp only [M]
    rw [hval, one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, ofReal_mul,
      ofReal_cpow hz.le, ← Gamma_ofReal]
    push_cast
    congr 2 <;> ring
  change (F n : ℂ) / (M n : ℂ) = _ / _
  rw [mul_assoc (cexp (z : ℂ)), ← hM n]
  have hGne := Gamma_ne_zero_of_re_pos (show 0 < (a : ℂ).re by simpa only [ofReal_re])
  have hMne : (M n : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    dsimp only [M]
    rw [hval]
    positivity
  field_simp [exp_ne_zero _, hGne, hMne]
  rfl

end DLMF.Confluent
