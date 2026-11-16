/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LaplaceTransform
public import DLMF.Bessel.YIntegralRep
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Classical closed forms for Bessel transforms

Temme, *Special Functions* (1996), Chapter 9, (9.2)–(9.4), (9.11),
pp. 220–226, synopses TEM-09-04 and TEM-09-17. The Poisson formula uses
the principal branch on the entire slit plane; the Laplace parameter is positive real.
The Poisson integrals use TauCeti's compact-parameter holomorphy theorem
and analytic continuation from the right half-plane. The normalized cosine integral
is entire in its complex argument.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real Topology
namespace DLMF.Bessel

/-- The elementary Laplace transform of `J_ν`, Temme (9.11), p. 226,
synopsis TEM-09-17. -/
theorem integral_exp_mul_besselJ_eq_cpow {ν : ℂ} (hν : -1 < ν.re)
    {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, exp (-(s : ℂ) * t) * besselJ ν t) =
      ((s + Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) ^ (-ν) /
        Real.sqrt (1 + s ^ 2) := by
  sorry

/-- The normalized Poisson cosine integral for `₀F₁` (DLMF 10.9.4), entire in its
argument for complex order with real part greater than `-1/2`. -/
theorem regularized0F1_eq_poisson_cos {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(z ^ 2 / 4)) =
      2 / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cos (z * t) := by
  let g : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)
  have hw : IntervalIntegrable g volume 0 1 := DLMF.Struve.intervalIntegrable_poissonWeight hν
  have hInt : AnalyticOnNhd ℂ (fun q : ℂ => ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t))
      univ := by
    intro q _
    let φ : ℝ → ℂ := fun t => ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
    let K : Set ℂ := ofReal '' Icc (0 : ℝ) 1
    have hφ : Continuous φ := continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)
    have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc 0 1 zero_le_one t).property, rfl⟩
    have hk : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => cos (p.1 * p.2)) (q, y) := by
      intro y _
      simpa only [Function.comp_def] using (Complex.analyticAt_cos (x := q * y)).comp_of_eq
        (analyticAt_fst.fun_mul analyticAt_snd) rfl
    have hweight := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hw).integrable
    have h := TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Ioc (0 : ℝ) 1)) (g := g)
      (isCompact_Icc.image continuous_ofReal) hφ hφK hk hweight
    convert h using 1
    ext r
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [smul_eq_mul, φ, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
  have hL : AnalyticOnNhd ℂ (fun q : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (-(q ^ 2 / 4))) univ := by
    intro q _
    simpa only [Function.comp_def, id_eq] using
      (analyticAt_regularized0F1 (ν + 1) (-(q ^ 2 / 4))).comp_of_eq
        ((analyticAt_id.fun_pow 2).div_const.fun_neg) rfl
  have hR : AnalyticOnNhd ℂ (fun q : ℂ =>
      2 / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t)) univ :=
    fun q _ => analyticAt_const.fun_mul (hInt q (mem_univ _))
  have heq := hL.eq_of_eventuallyEq hR (z₀ := 1)
  apply congrFun (heq ?_) z
  have hpos : ∀ᶠ q : ℂ in 𝓝 1, 0 < q.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hpos] with q hq
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hpref : (q / 2) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => div_ne_zero hq0 two_ne_zero h.1
  apply mul_left_cancel₀ hpref
  rw [← besselJ_eq_regularized, besselJ_eq_poisson_cos hν hq]
  dsimp only [g]
  ring

/-- Poisson's integral on the full principal slit plane, Temme Chapter 9,
(9.2)–(9.4), synopsis TEM-09-04. The symmetric integration interval encodes
the parity cancellation of the sine part. -/
theorem besselJ_eq_poisson_exponential {ν z : ℂ} (hν : -1 / 2 < ν.re)
    (hz : z ∈ slitPlane) :
    besselJ ν z = (z / 2) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
      ∫ t : ℝ in (-1 : ℝ)..1,
        exp (I * z * t) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  let g : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)
  have hw : IntervalIntegrable g volume 0 1 := DLMF.Struve.intervalIntegrable_poissonWeight hν
  have hgneg : (fun t => g (-t)) = g := by
    funext t
    simp only [g, ofReal_neg, neg_sq]
  have hwneg : IntervalIntegrable (fun t => g (-t)) volume 0 1 := by rw [hgneg]; exact hw
  have hwleft : IntervalIntegrable g volume (-1) 0 := by
    have hn := (IntervalIntegrable.iff_comp_neg (f := fun t => g (-t)) (by simp)).mp hwneg
    simpa only [neg_neg, neg_zero] using hn.symm
  have hwfull : IntervalIntegrable g volume (-1) 1 := hwleft.trans hw
  have hInt : AnalyticOnNhd ℂ (fun q : ℂ => ∫ t : ℝ in (-1 : ℝ)..1,
      exp (I * q * t) * g t) univ := by
    intro q _
    let φ : ℝ → ℂ := fun t => ((projIcc (-1) 1 (by norm_num) t : ℝ) : ℂ)
    let K : Set ℂ := ofReal '' Icc (-1 : ℝ) 1
    have hφ : Continuous φ := continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)
    have hφK (t : ℝ) : φ t ∈ K := ⟨_, (projIcc (-1) 1 (by norm_num) t).property, rfl⟩
    have hk : ∀ y ∈ K, AnalyticAt ℂ (fun p : ℂ × ℂ => exp (I * p.1 * p.2)) (q, y) :=
      fun y _ => ((analyticAt_const.fun_mul analyticAt_fst).fun_mul analyticAt_snd).cexp
    have hweight := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)).mp hwfull).integrable
    have h := TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (g := g)
      (isCompact_Icc.image continuous_ofReal) hφ hφK hk hweight
    convert h using 1
    ext r
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [smul_eq_mul, φ, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
      (Ioc_subset_Icc_self ht)]
    ring
  have hF : AnalyticOnNhd ℂ (fun q : ℂ =>
      (q / 2) ^ ν / (Real.sqrt Real.pi * Gamma (ν + 1 / 2)) *
        ∫ t : ℝ in (-1 : ℝ)..1, exp (I * q * t) * g t) slitPlane := by
    intro q hq
    exact (((analyticAt_id.div_const (c := (2 : ℂ))).cpow analyticAt_const
      (div_two_mem_slitPlane hq)).div_const).fun_mul (hInt q (mem_univ _))
  have hsplit (q : ℂ) : (∫ t : ℝ in (-1 : ℝ)..1, exp (I * q * t) * g t) =
      2 * ∫ t : ℝ in (0 : ℝ)..1, g t * cos (q * t) := by
    let f : ℝ → ℂ := fun t => exp (I * q * t) * g t
    have hf1 : IntervalIntegrable f volume 0 1 :=
      hw.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => exp (I * q * t)).continuousOn
    have hf0 : IntervalIntegrable f volume (-1) 0 :=
      hwleft.continuousOn_mul
        (by fun_prop : Continuous fun t : ℝ => exp (I * q * t)).continuousOn
    have hfn : IntervalIntegrable (fun t => f (-t)) volume 0 1 := by
      have hn := (IntervalIntegrable.iff_comp_neg (f := f) (by simp)).mp hf0
      simpa only [neg_neg, neg_zero] using hn.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hf0 hf1]
    have hn : (∫ t : ℝ in (-1 : ℝ)..0, f t) = ∫ t : ℝ in (0 : ℝ)..1, f (-t) := by
      rw [intervalIntegral.integral_comp_neg]; norm_num
    rw [hn, ← intervalIntegral.integral_add hfn hf1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [f, cos, ofReal_neg]
    rw [congrFun hgneg t]
    ring_nf
  have hJ : AnalyticOnNhd ℂ (besselJ ν) slitPlane := fun q hq => analyticAt_besselJ ν hq
  apply hJ.eqOn_of_preconnected_of_eventuallyEq hF
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane _ hz
  have hpos : ∀ᶠ q : ℂ in 𝓝 1, 0 < q.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hpos] with q hq
  rw [besselJ_eq_poisson_cos hν hq, hsplit q]
  dsimp only [g]
  ring

/-- The corrected angular-minus-ray integral for arbitrary complex order,
Temme (9.35)–(9.47), pp. 235–238, synopsis TEM-09-08. The ray is absolutely
integrable throughout the right half-plane. -/
theorem integrableOn_and_besselI_eq_angular_sub_ray (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * Real.cosh t - ν * t)) (Ioi 0) ∧
      besselI ν z = (1 / (Real.pi : ℂ)) *
        (∫ θ : ℝ in (0 : ℝ)..Real.pi, exp (z * Real.cos θ) * cos (ν * θ)) -
          sin (Real.pi * ν) / Real.pi *
            ∫ t : ℝ in Ioi 0, exp (-z * Real.cosh t - ν * t) := by
  sorry

end DLMF.Bessel
