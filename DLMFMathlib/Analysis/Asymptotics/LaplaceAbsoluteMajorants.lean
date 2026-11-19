/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Explicit Laplace remainder majorants

Olver, *Asymptotics and Special Functions*, Chapter 3, §9, pp. 89–92,
synopsis O-3.09. For a complex exponent lambda take rho=(N+Re lambda)/mu.
The bounds use Mathlib's exact Gamma moments and norm comparison for Bochner integrals.
Splitting the local interval retains the absolute tail; a measurable bounded exponential
multiplier controls contributions separated by a phase gap. The complex-exponential
phase-gap bound allows arbitrary measures and complex normed targets, without completeness.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace Asymptotics

/-- A global exponential power majorant bounds the Laplace remainder by an exact Gamma moment.
Olver, Chapter 3, §9, synopsis O-3.09. -/
theorem integrableOn_and_norm_integral_exp_mul_le_gamma {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℝ → E} {K ρ σ x : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hx : σ < x)
    (hm : AEStronglyMeasurable R (volume.restrict (Ioi 0)))
    (hR : ∀ t : ℝ, 0 < t → ‖R t‖ ≤ K * t ^ (ρ - 1) * Real.exp (σ * t)) :
    IntegrableOn (fun t => Real.exp (-x * t) • R t) (Ioi 0) ∧
      ‖∫ t in Ioi 0, Real.exp (-x * t) • R t‖ ≤
        K * Real.Gamma ρ / (x - σ) ^ ρ := by
  let M (t : ℝ) := K * (t ^ (ρ - 1) * Real.exp (-((x - σ) * t)))
  have hM : IntegrableOn M (Ioi 0) := by
    simpa only [IntegrableOn, M, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ρ - 1) (p := 1)
        (b := x - σ) (by linarith) (by norm_num) (sub_pos.mpr hx)).const_mul K
  have hb (t : ℝ) (ht : 0 < t) : ‖Real.exp (-x * t) • R t‖ ≤ M t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-x * t) * ‖R t‖ = ‖R t‖ * Real.exp (-x * t) := mul_comm _ _
      _ ≤ (K * t ^ (ρ - 1) * Real.exp (σ * t)) * Real.exp (-x * t) :=
        mul_le_mul (hR t ht) le_rfl (Real.exp_pos _).le (by positivity)
      _ = M t := by
        dsimp only [M]
        rw [show -((x - σ) * t) = -x * t + σ * t by ring, Real.exp_add]
        ring
  have hi : IntegrableOn (fun t => Real.exp (-x * t) • R t) (Ioi 0) := by
    refine hM.mono' (by fun_prop) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t ht
  refine ⟨hi, (norm_integral_le_of_norm_le hM ?_).trans_eq ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t ht
  · rw [show M = fun t => K * (t ^ (ρ - 1) * Real.exp (-((x - σ) * t))) from rfl,
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ (sub_pos.mpr hx),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (sub_pos.mpr hx).le, Real.one_rpow]
    ring

/-- A local majorant gives a Gamma bound plus the separately retained absolute tail.
Olver, Chapter 3, §9, synopsis O-3.09. -/
theorem norm_integral_exp_mul_le_gamma_add_tail {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℝ → E} {K ρ σ x k : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hx : σ < x) (hk : 0 < k)
    (hi : IntegrableOn (fun t => Real.exp (-x * t) • R t) (Ioi 0))
    (hR : ∀ t ∈ Ioc 0 k, ‖R t‖ ≤ K * t ^ (ρ - 1) * Real.exp (σ * t)) :
    ‖∫ t in Ioi 0, Real.exp (-x * t) • R t‖ ≤
      K * Real.Gamma ρ / (x - σ) ^ ρ +
        ∫ t in Ioi k, Real.exp (-x * t) * ‖R t‖ := by
  let F (t : ℝ) := Real.exp (-x * t) • R t
  let M (t : ℝ) := K * (t ^ (ρ - 1) * Real.exp (-((x - σ) * t)))
  have hM : IntegrableOn M (Ioi 0) := by
    simpa only [IntegrableOn, M, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ρ - 1) (p := 1)
        (b := x - σ) (by linarith) (by norm_num) (sub_pos.mpr hx)).const_mul K
  have hMval : (∫ t in Ioi (0 : ℝ), M t) = K * Real.Gamma ρ / (x - σ) ^ ρ := by
    rw [show M = fun t => K * (t ^ (ρ - 1) * Real.exp (-((x - σ) * t))) from rfl,
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ (sub_pos.mpr hx),
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (sub_pos.mpr hx).le, Real.one_rpow]
    ring
  have hb (t : ℝ) (ht : t ∈ Ioc 0 k) : ‖F t‖ ≤ M t := by
    have htpos : 0 < t := ht.1
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-x * t) * ‖R t‖ = ‖R t‖ * Real.exp (-x * t) := mul_comm _ _
      _ ≤ (K * t ^ (ρ - 1) * Real.exp (σ * t)) * Real.exp (-x * t) :=
        mul_le_mul (hR t ht) le_rfl (Real.exp_pos _).le (by positivity)
      _ = M t := by
        dsimp only [M]
        rw [show -((x - σ) * t) = -x * t + σ * t by ring, Real.exp_add]
        ring
  have hiF : IntegrableOn F (Ioi 0) := hi
  have hiLoc : IntegrableOn F (Ioc 0 k) := hiF.mono_set Ioc_subset_Ioi_self
  have hiTail : IntegrableOn F (Ioi k) := hiF.mono_set (Ioi_subset_Ioi hk.le)
  have hsplit : (∫ t in Ioi (0 : ℝ), F t) =
      (∫ t in Ioc (0 : ℝ) k, F t) + ∫ t in Ioi k, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi hk.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hiLoc hiTail]
  calc
    ‖∫ t in Ioi (0 : ℝ), F t‖ ≤
        (∫ t in Ioc (0 : ℝ) k, ‖F t‖) + ∫ t in Ioi k, ‖F t‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
        (norm_integral_le_integral_norm _))
    _ ≤ (∫ t in Ioi (0 : ℝ), M t) + ∫ t in Ioi k, ‖F t‖ := by
      gcongr
      apply (integral_mono_ae hiLoc.norm (hM.mono_set Ioc_subset_Ioi_self) ?_).trans
        (setIntegral_mono_set hM ?_ (Eventually.of_forall fun t ht => ht.1))
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hb t ht
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        dsimp only [M]
        positivity
    _ = _ := by
      rw [hMval]
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A separated positive phase gap yields an explicit exponentially small outer contribution.
Olver, Chapter 4, §10, synopsis O-4.13. -/
theorem integrableOn_and_norm_integral_exp_le_of_phase_gap {A E : Type*}
    [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure A) {S : Set A} {p : A → ℝ} {q : A → E} {x x₀ η : ℝ}
    (hp : AEStronglyMeasurable p (ν.restrict S)) (hx : x₀ ≤ x)
    (hgap : ∀ᵐ t ∂ν.restrict S, η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S ν) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) S ν ∧
      ‖∫ t in S, Real.exp (-x * p t) • q t ∂ν‖ ≤
        Real.exp (-(x - x₀) * η) * ∫ t in S, Real.exp (-x₀ * p t) * ‖q t‖ ∂ν := by
  let C := Real.exp (-(x - x₀) * η)
  let w (t : A) := Real.exp (-(x - x₀) * p t)
  let F (t : A) := Real.exp (-x₀ * p t) • q t
  have hw : AEStronglyMeasurable w (ν.restrict S) := by
    exact Real.continuous_exp.comp_aestronglyMeasurable (hp.const_mul (-(x - x₀)))
  have heq (t : A) : Real.exp (-x * p t) • q t = w t • F t := by
    dsimp only [w, F]
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hb : ∀ᵐ t ∂ν.restrict S, ‖w t • F t‖ ≤ C * ‖F t‖ := by
    filter_upwards [hgap] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (sub_nonneg.mpr hx))
  have hiF : IntegrableOn F S ν := hi
  have hiNew : IntegrableOn (fun t => w t • F t) S ν :=
    (hiF.norm.const_mul C).mono' (hw.smul hiF.aestronglyMeasurable) hb
  refine ⟨hiNew.congr (Eventually.of_forall fun t => (heq t).symm), ?_⟩
  simp_rw [heq]
  have hbound := norm_integral_le_of_norm_le (hiF.norm.const_mul C) hb
  rw [integral_const_mul] at hbound
  simpa only [F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound

open Complex in
/-- A complex Laplace factor has an exponentially bounded integral when its real phase
is a.e. separated from zero. The measure and complex normed target are arbitrary;
completeness, sigma-finiteness and measurability of the domain are unnecessary. -/
theorem integrableOn_and_norm_integral_cexp_le_of_phase_gap {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ν : Measure A) {S : Set A} {p : A → ℝ} {q : A → E} {z : ℂ} {x₀ η : ℝ}
    (hp : AEStronglyMeasurable p (ν.restrict S)) (hx : x₀ ≤ z.re)
    (hgap : ∀ᵐ t ∂ν.restrict S, η ≤ p t)
    (hi : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) S ν) :
    IntegrableOn (fun t => exp (-z * p t) • q t) S ν ∧
      ‖∫ t in S, exp (-z * p t) • q t ∂ν‖ ≤
        Real.exp (-(z.re - x₀) * η) * ∫ t in S, Real.exp (-x₀ * p t) * ‖q t‖ ∂ν := by
  let C := Real.exp (-(z.re - x₀) * η)
  let w (t : A) : ℂ := exp (((x₀ : ℂ) - z) * p t)
  let F (t : A) := Real.exp (-x₀ * p t) • q t
  have hw : AEStronglyMeasurable w (ν.restrict S) :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((continuous_ofReal.comp_aestronglyMeasurable hp).const_mul ((x₀ : ℂ) - z))
  have heq (t : A) : exp (-z * p t) • q t = w t • F t := by
    have he : exp (-z * p t) = w t * (Real.exp (-x₀ * p t) : ℂ) := by
      dsimp only [w]
      rw [ofReal_exp, ← exp_add]
      congr 1
      push_cast
      ring
    rw [he, mul_smul, Complex.coe_smul]
  have hb : ∀ᵐ t ∂ν.restrict S, ‖w t • F t‖ ≤ C * ‖F t‖ := by
    filter_upwards [hgap] with t ht
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [w, C]
    simp only [norm_exp, mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr hx)
    nlinarith [hmul]
  have hiF : IntegrableOn F S ν := hi
  have hiNew : IntegrableOn (fun t => w t • F t) S ν :=
    (hiF.norm.const_mul C).mono' (hw.smul hiF.aestronglyMeasurable) hb
  refine ⟨hiNew.congr (Eventually.of_forall fun t => (heq t).symm), ?_⟩
  simp_rw [heq]
  have hbound := norm_integral_le_of_norm_le (hiF.norm.const_mul C) hb
  rw [integral_const_mul] at hbound
  simpa only [F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound

end Asymptotics
