/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Integral.ConditionalLaplace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import DLMFMathlib.Analysis.Asymptotics.WatsonComplexKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.Watson

/-!
# Watson's lemma with conditionally convergent tails

Olver, *Asymptotics and Special Functions*, Chapter 3, Theorem 3.1, pp. 71–72,
and Chapter 4, Theorem 3.2, p. 113. Normalized primitives specify all ordinary
improper integrals, including finitely many improper interior points. Absolute
convergence of the original Laplace tail is not assumed.

On the positive axis the proof integrates by parts against the primitive at a fixed
real damping parameter, which makes the tail beyond a small `δ` exponentially small; the
integral over `(0, δ]` is absolutely convergent and has the expansion of the general-kernel
Watson lemma `hasAsymptoticExpansion_integral_kernel_mul_cpow_seq` with kernel `exp (-u)`.
-/

public section

open Filter Set Complex MeasureTheory
open scoped Topology

noncomputable section

namespace Asymptotics.WatsonConditional

/-- A normalized improper primitive with a limit at infinity is bounded on the
half-line. -/
theorem exists_norm_le_of_tendsto {q : ℝ → ℂ} {z : ℂ} {S : Finset ℝ} {P : ℝ → ℂ} {L : ℂ}
    (hP : IsImproperLaplacePrimitive q z S P) (hL : Tendsto P atTop (𝓝 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ B := by
  have htail : ∀ᶠ t in atTop, ‖P t‖ < ‖L‖ + 1 :=
    hL.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨A, hA⟩ := eventually_atTop.mp htail
  have hc := isCompact_Icc.image_of_continuousOn
    (hP.continuousOn.mono (Icc_subset_Ici_self : Icc 0 (max 0 A) ⊆ Ici 0))
  obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
  refine ⟨max B (‖L‖ + 1), le_max_of_le_right (by positivity), fun t ht => ?_⟩
  by_cases hta : t ≤ max 0 A
  · exact (hB (P t) ⟨t, ⟨ht, hta⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hA t ((le_max_right 0 A).trans (_root_.lt_of_not_ge hta).le)).le.trans
      (le_max_right _ _)

/-- The primitive over `(0, δ]` is the absolutely convergent integral when the damped
amplitude is integrable there. -/
theorem eq_setIntegral_of_isImproperLaplacePrimitive {q : ℝ → ℂ} {z : ℂ} {S : Finset ℝ}
    {P : ℝ → ℂ} {δ : ℝ} (hP : IsImproperLaplacePrimitive q z S P) (hδ : 0 ≤ δ)
    (hi : IntegrableOn (fun t : ℝ => exp (-z * t) * q t) (Ioc 0 δ)) :
    P δ = ∫ t in Ioc 0 δ, exp (-z * t) * q t := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le P (fun t : ℝ => exp (-z * t) * q t)
    hδ S.finite_toSet.countable (hP.continuousOn.mono Icc_subset_Ici_self)
    (fun t ht => hP.hasDerivAt ht.1.1 ht.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mpr hi)
  rw [intervalIntegral.integral_of_le hδ, hP.2.1, sub_zero] at h
  exact h.symm

/-- Integration by parts against the primitive at a smaller real damping parameter bounds
the primitive increments beyond `δ` by an exponentially small quantity. -/
theorem norm_sub_le_of_isImproperLaplacePrimitive {q : ℝ → ℂ} {S : Finset ℝ}
    {P₀ P : ℝ → ℂ} {x₀ δ T B : ℝ} {z : ℂ} (hP₀ : IsImproperLaplacePrimitive q x₀ S P₀)
    (hP : IsImproperLaplacePrimitive q z S P) (hz : x₀ < z.re) (hδ : 0 ≤ δ) (hT : δ ≤ T)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖P₀ t‖ ≤ B) :
    ‖P T - P δ‖ ≤ B * Real.exp (-(z.re - x₀) * δ) * (2 + ‖z - x₀‖ / (z.re - x₀)) := by
  set d : ℂ := z - x₀ with hd
  set r : ℝ := z.re - x₀ with hr
  have hr0 : 0 < r := sub_pos.mpr hz
  have hnexp (u : ℝ) : ‖exp (-d * u)‖ = Real.exp (-r * u) := by
    rw [Complex.norm_exp]; congr 1; simp [hd, hr]
  set E : ℝ → ℂ := fun t => P₀ (max 0 t) with hE
  have hEc : Continuous E := hP₀.continuousOn.comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  set W : ℝ → ℂ := fun u => exp (-d * u) * E u with hW
  have hWc : Continuous W := by fun_prop
  set G : ℝ → ℂ := fun t => P t - exp (-d * t) * E t - d * ∫ u in δ..t, W u
  have hGc : ContinuousOn G (Icc δ T) := by
    refine ((hP.continuousOn.mono fun t (ht : t ∈ Icc δ T) => show (0 : ℝ) ≤ t from
      le_trans hδ ht.1).sub
      (by fun_prop : Continuous fun t : ℝ => exp (-d * t) * E t).continuousOn).sub
      ((continuous_const.mul ?_).continuousOn)
    exact intervalIntegral.continuous_primitive (fun a b => hWc.intervalIntegrable a b) δ
  have hGd : ∀ t ∈ Ioo δ T \ (S : Set ℝ), HasDerivAt G 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hδ ht.1.1
    have heE : E =ᶠ[𝓝 t] P₀ := (eventually_gt_nhds ht0).mono fun u hu => by
      simp only [hE, max_eq_right hu.le]
    have hEd : HasDerivAt E (exp (-(x₀ : ℂ) * t) * q t) t :=
      (hP₀.hasDerivAt ht0 ht.2).congr_of_eventuallyEq heE
    have hexp : HasDerivAt (fun u : ℝ => exp (-d * u)) (exp (-d * t) * -d) t := by
      simpa only [id_eq, ofReal_one, mul_one] using
        ((hasDerivAt_id t).ofReal_comp.const_mul (-d)).cexp
    have hI := (hWc.integral_hasStrictDerivAt δ t).hasDerivAt.const_mul d
    refine (((hP.hasDerivAt ht0 ht.2).sub (hexp.mul hEd)).sub hI).congr_deriv ?_
    have he : exp (-d * t) * exp (-(x₀ : ℂ) * t) = exp (-z * t) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hd]
      ring
    simp only [hW]
    linear_combination (-q t) * he
  have hGT := integral_eq_of_hasDerivAt_off_countable_of_le G (fun _ => (0 : ℂ)) hT
    S.finite_toSet.countable hGc hGd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, G, intervalIntegral.integral_same, mul_zero,
    sub_zero] at hGT
  have hid : P T - P δ = exp (-d * T) * E T - exp (-d * δ) * E δ +
      d * ∫ u in δ..T, W u := by linear_combination -hGT
  have hET : ‖E T‖ ≤ B := hB _ (le_max_left 0 T)
  have hEδ : ‖E δ‖ ≤ B := hB _ (le_max_left 0 δ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hEδ
  have hWb : ‖∫ u in δ..T, W u‖ ≤ ∫ u in δ..T, B * Real.exp (-r * u) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall fun u _ => ?_) ((by fun_prop : Continuous fun u : ℝ =>
        B * Real.exp (-r * u)).intervalIntegrable _ _)
    rw [hW, norm_mul, hnexp, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ (le_max_left 0 u)) (Real.exp_pos _).le
  have hint : ∫ u in δ..T, B * Real.exp (-r * u) =
      B / r * (Real.exp (-r * δ) - Real.exp (-r * T)) := by
    have hder : ∀ u ∈ uIcc δ T, HasDerivAt (fun u : ℝ => -(B / r) * Real.exp (-r * u))
        (B * Real.exp (-r * u)) u := by
      intro u _
      have h := (((hasDerivAt_id u).const_mul (-r)).exp).const_mul (-(B / r))
      exact h.congr_deriv (by simp only [id_eq]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun u : ℝ => B * Real.exp (-r * u)).intervalIntegrable _ _)]
    ring
  have hTδ : Real.exp (-r * T) ≤ Real.exp (-r * δ) := Real.exp_le_exp.mpr (by nlinarith)
  have hT0 := (Real.exp_pos (-r * T)).le
  rw [hid]
  calc _ ≤ ‖exp (-d * T) * E T‖ + ‖exp (-d * δ) * E δ‖ + ‖d * ∫ u in δ..T, W u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Real.exp (-r * T) * B + Real.exp (-r * δ) * B +
        ‖d‖ * (B / r * (Real.exp (-r * δ) - Real.exp (-r * T))) := by
      simp only [norm_mul, hnexp]
      gcongr
      rw [← hint]; exact hWb
    _ ≤ Real.exp (-r * δ) * B + Real.exp (-r * δ) * B +
        ‖d‖ * (B / r * Real.exp (-r * δ)) := by
      gcongr
      · linarith
    _ = _ := by field_simp; ring

/-- On the positive axis a complex power is bounded by the real power of its real part. -/
theorem isBigO_ofReal_cpow_rpow_re (w : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ w) =O[𝓝[>] 0] (fun t : ℝ => t ^ w.re) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.norm_of_nonneg (Real.rpow_nonneg
    (le_of_lt ht) _), one_mul]

/-- Truncating the amplitude to `(0, η]` keeps its power expansion at zero. -/
theorem isBigO_indicator_sub_sum {q : ℝ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {mu η : ℝ} (hη : 0 < η)
    (hq : HasAsymptoticExpansion (𝓝[>] 0)
      (fun (n : ℕ) (t : ℝ) => (t : ℂ) ^ (((n : ℂ) + lam) / mu - 1)) a q) (N : ℕ) :
    (fun t => (Ioc 0 η).indicator q t -
      ∑ n ∈ Finset.range N, (t : ℂ) ^ (((n : ℂ) + lam) / mu - 1) • a n)
      =O[𝓝[>] 0] fun t => t ^ ((((N : ℂ) + lam) / mu).re - 1) := by
  have h := (hq N).trans (isBigO_ofReal_cpow_rpow_re _)
  refine h.congr' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    simp only [indicator_of_mem (Ioo_subset_Ioc_self ht : t ∈ Ioc 0 η)]
  · filter_upwards [] with t
    simp only [Complex.sub_re, Complex.one_re]

/-- Integrals over the positive half-line of a function times an indicator of `(0, η]`. -/
theorem setIntegral_indicator_eq {g q q₁ : ℝ → ℂ} {η : ℝ} (hq₁ : q₁ = (Ioc 0 η).indicator q) :
    ∫ t in Ioc 0 η, g t * q t = ∫ t in Ioi (0 : ℝ), g t * q₁ t := by
  have h1 : (fun t => g t * q₁ t) = (Ioc 0 η).indicator (fun t => g t * q t) := by
    ext t
    by_cases ht : t ∈ Ioc 0 η
    · simp only [hq₁, indicator_of_mem ht]
    · simp only [hq₁, indicator_of_notMem ht, mul_zero]
  rw [h1, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- Truncation of a conditionally convergent Laplace integral with a power expansion at
zero: for a small `η > 0` the amplitude is integrable on `(0, η]`, and the conditional tail
beyond `η` is exponentially small, uniformly for complex damping parameters with real part
beyond a fixed abscissa. -/
theorem exists_integrableOn_and_tail_bound {q : ℝ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {mu c : ℝ}
    {S : Finset ℝ} {P : ℂ → ℝ → ℂ} {F : ℂ → ℂ}
    (hlam : 0 < lam.re) (hmu : 0 < mu)
    (hF : ∀ z : ℂ, c < z.re → IsImproperLaplacePrimitive q z S (P z) ∧
      Tendsto (P z) atTop (𝓝 (F z)))
    (hq : HasAsymptoticExpansion (𝓝[>] 0)
      (fun (n : ℕ) (t : ℝ) => (t : ℂ) ^ (((n : ℂ) + lam) / mu - 1)) a q) :
    ∃ η : ℝ, 0 < η ∧ ∃ c' B : ℝ, 0 ≤ B ∧ IntegrableOn q (Ioc 0 η) ∧
      ∀ z : ℂ, c' < z.re → 0 ≤ z.re →
        ‖F z - ∫ t in Ioc 0 η, exp (-z * t) * q t‖ ≤
          B * Real.exp (-(z.re - c') * η) * (2 + ‖z - c'‖ / (z.re - c')) := by
  set c' : ℝ := c + 1 with hc'
  obtain ⟨hP₀, hL₀⟩ := hF (c' : ℂ) (by simp only [Complex.ofReal_re, hc']; linarith)
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_tendsto hP₀ hL₀
  obtain ⟨C, hC⟩ := (hq 0).bound
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  set η := δ₁ / 2
  have hη : 0 < η := half_pos hδ₁
  have hqb : ∀ t ∈ Ioc 0 η, ‖q t‖ ≤ C * t ^ (lam.re / mu - 1) := by
    intro t ht
    have h := hsub ⟨ht.1, ht.2.trans_lt (half_lt_self hδ₁)⟩
    simp only [mem_ofPred_eq, Finset.range_zero, Finset.sum_empty, sub_zero] at h
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1] at h
    simpa only [CharP.cast_eq_zero, zero_add, Complex.sub_re, Complex.one_re,
      Complex.div_ofReal_re] using h
  have hqm : AEStronglyMeasurable q (volume.restrict (Ioc 0 η)) := by
    refine ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((c' : ℂ) * t)).measurable.mul
      (measurable_deriv (P c'))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (S.finite_toSet.countable.ae_notMem volume)] with t ht htS
    rw [Pi.mul_apply, (hP₀.hasDerivAt ht.1 htS).deriv, ← mul_assoc, ← Complex.exp_add]
    simp
  have hqi : IntegrableOn q (Ioc 0 η) := by
    refine Integrable.mono' (((intervalIntegral.intervalIntegrable_rpow'
      (by have := div_pos hlam hmu; linarith : -1 < lam.re / mu - 1)).const_mul C).1) hqm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hqb t ht
  refine ⟨η, hη, c', B, hB0, hqi, fun z hz hz0 => ?_⟩
  have hint : IntegrableOn (fun t : ℝ => exp (-z * t) * q t) (Ioc 0 η) := by
    refine Integrable.mono' hqi.norm ((by fun_prop : Continuous fun t : ℝ =>
      exp (-z * t)).aestronglyMeasurable.mul hqm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * t).re = -(z.re * t) := by simp
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  obtain ⟨hPz, hLz⟩ := hF z (by linarith)
  rw [← eq_setIntegral_of_isImproperLaplacePrimitive hPz hη.le hint]
  refine le_of_tendsto ((hLz.sub_const (P z η)).norm) ?_
  filter_upwards [eventually_ge_atTop η] with T hT
  exact norm_sub_le_of_isImproperLaplacePrimitive hP₀ hPz hz hη.le hT hB

/-- Watson's lemma in a closed right sector for an arbitrary sequence of complex exponents
with positive real parts. -/
theorem hasAsymptoticExpansion_integral_cexp_smul_sector_seq {F : ℝ → ℂ} {a e : ℕ → ℂ}
    {c σ : ℝ} (he : ∀ n, 0 < (e n).re) (hσ : 0 < σ)
    (hint : IntegrableOn (fun t => Real.exp (-c * t) • F t) (Ioi 0))
    (hF : ∀ N : ℕ, (fun t => F t - ∑ n ∈ Finset.range N, ((t : ℂ) ^ (e n - 1)) • a n)
      =O[𝓝[>] 0] fun t => t ^ ((e N).re - 1)) :
    HasAsymptoticExpansion (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | σ * ‖z‖ ≤ z.re})
      (fun (n : ℕ) (z : ℂ) => z ^ (-e n)) (fun n => Gamma (e n) • a n)
      (fun z => ∫ t in Ioi (0 : ℝ), exp (-(z * t)) • F t) := by
  rw [← sectorAtTop_def]
  intro N
  set c' := max c 0 + 1
  have hcc' : c ≤ c' := by linarith [le_max_left c 0]
  have hc'0 : 0 < c' := by linarith [le_max_right c 0]
  set G : ℝ → ℂ := fun t => F t - ∑ n ∈ Finset.range N, ((t : ℂ) ^ (e n - 1)) • a n with hG
  have hpowr : ∀ (n : ℕ) (b : ℂ), IntegrableOn (fun t : ℝ => Real.exp (-c' * t) •
      (((t : ℂ) ^ (e n - 1)) • b)) (Ioi 0) := fun n b =>
    IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_smul_cpow_sub_one (he n) hc'0).smul_const b)
      (fun t _ => by rw [smul_assoc]) measurableSet_Ioi
  have hpowz : ∀ (n : ℕ) (b : ℂ) (z : ℂ), c' ≤ z.re → IntegrableOn (fun t : ℝ =>
      exp (-(z * t)) • (((t : ℂ) ^ (e n - 1)) • b)) (Ioi 0) :=
    fun n b z hz => integrableOn_cexp_neg_mul_smul_of_le (hpowr n b) hz
  have hintG : IntegrableOn (fun t => Real.exp (-c' * t) • G t) (Ioi 0) := by
    have h := (hint.exp_neg_mul_smul_of_le hcc').sub (integrable_finsetSum (Finset.range N)
      fun (n : ℕ) _ => hpowr n (a n))
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    simp only [hG, smul_sub, Finset.smul_sum, Pi.sub_apply]
  have hb := isBigO_integral_cexp_smul_sector (s := (e N).re) (he N) hσ hintG
    (by simpa [hG] using hF N)
  refine (hb.trans (isBigO_norm_rpow_cpow_neg_sector σ (e N))).congr' ?_ EventuallyEq.rfl
  refine eventually_sectorAtTop (R := c' / σ) fun z hzR hzs => ?_
  have hzc' : c' ≤ z.re := by rw [div_le_iff₀ hσ] at hzR; linarith
  have hzc : c ≤ z.re := hcc'.trans hzc'
  have hz0 : 0 < z.re := hc'0.trans_le hzc'
  simp only [hG, smul_sub, Finset.smul_sum]
  rw [integral_sub (integrableOn_cexp_neg_mul_smul_of_le hint hzc)
    (integrable_finsetSum (Finset.range N) fun (n : ℕ) _ => hpowz n (a n) z hzc'),
    integral_finsetSum _ fun (n : ℕ) _ => hpowz n (a n) z hzc']
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp_rw [← smul_assoc]
  rw [integral_smul_const]
  congr 1
  rw [smul_eq_mul, mul_comm, ← integral_cpow_mul_cexp_neg_mul_Ioi (he n) hz0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, mul_comm]

end Asymptotics.WatsonConditional

namespace Asymptotics

open WatsonConditional in
/-- Olver, Chapter 3, Theorem 3.1, and Chapter 4, Theorem 3.2: Watson's expansion
on the positive real axis with an ordinarily convergent, possibly conditional tail.
The parameter `lam` may be complex with positive real part. -/
theorem watson_lemma_conditional {q : ℝ → ℂ} {a : ℕ → ℂ} {lam : ℂ} {mu c : ℝ}
    {S : Finset ℝ} {P : ℂ → ℝ → ℂ} {F : ℂ → ℂ}
    (hlam : 0 < lam.re) (hmu : 0 < mu)
    (hF : ∀ z : ℂ, c < z.re → IsImproperLaplacePrimitive q z S (P z) ∧
      Tendsto (P z) atTop (𝓝 (F z)))
    (hq : HasAsymptoticExpansion (𝓝[>] 0)
      (fun (n : ℕ) (t : ℝ) => (t : ℂ) ^ (((n : ℂ) + lam) / mu - 1)) a q) :
    HasAsymptoticExpansion atTop
      (fun (n : ℕ) (x : ℝ) => (x : ℂ) ^ (-((n : ℂ) + lam) / mu))
      (fun n => Gamma (((n : ℂ) + lam) / mu) * a n) (fun x : ℝ => F x) := by
  set e : ℕ → ℂ := fun n => ((n : ℂ) + lam) / mu with he
  have hepos (n : ℕ) : 0 < (e n).re := by
    simp only [he, Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]; positivity
  obtain ⟨η, hη, c', B, -, hqi, htail⟩ := exists_integrableOn_and_tail_bound hlam hmu hF hq
  set q₁ : ℝ → ℂ := (Ioc 0 η).indicator q with hq₁
  set f : ℝ → ℂ := fun u => ((Real.exp (-u) : ℝ) : ℂ) with hf
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hfb : ∀ t, 0 < t → ‖f t‖ ≤ 1 * Real.exp (-1 * t ^ (1 : ℝ)) := by
    intro t _
    rw [hf, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    simp
  have hq₁b : q₁ =O[atTop] (fun t => Real.exp (1 * t ^ (1 : ℝ))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop η] with t ht
    rw [hq₁, indicator_of_notMem (fun h : t ∈ Ioc 0 η => absurd h.2 (not_le.mpr ht))]
  have H := hasAsymptoticExpansion_integral_kernel_mul_cpow_seq hepos zero_le_one one_pos
    one_pos one_pos hfm hfb ((Integrable.locallyIntegrable
      (hqi.integrable_indicator measurableSet_Ioc)).locallyIntegrableOn _) hq₁b
    (fun N => by simpa only [smul_eq_mul] using isBigO_indicator_sub_sum hη hq N)
  have hM (n : ℕ) : mellin f (e n) = Gamma (e n) := by
    rw [Gamma_eq_integral (hepos n), GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hf, smul_eq_mul, mul_comm]
  have hI (x : ℝ) : (∫ t in Ioi (0 : ℝ), f (x * t) * q₁ t) =
      ∫ t in Ioc 0 η, Complex.exp (-(x : ℂ) * t) * q t := by
    rw [← setIntegral_indicator_eq hq₁]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [hf, Complex.ofReal_exp]
    push_cast
    ring_nf
  intro N
  have hE : (fun x : ℝ => F x - ∫ t in Ioi (0 : ℝ), f (x * t) * q₁ t) =O[atTop]
      (fun x : ℝ => (x : ℂ) ^ (-e N)) := by
    have h1 : (fun x : ℝ => F x - ∫ t in Ioi (0 : ℝ), f (x * t) * q₁ t) =O[atTop]
        (fun x => Real.exp (-η * x)) := by
      refine IsBigO.of_bound (3 * B * Real.exp (c' * η)) ?_
      filter_upwards [eventually_gt_atTop (max c' 0)] with x hx
      have h := htail x (by simpa only [Complex.ofReal_re] using (le_max_left _ _).trans_lt hx)
        (by simpa only [Complex.ofReal_re] using ((le_max_right _ _).trans_lt hx).le)
      rw [← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(le_max_left c' 0).trans_lt hx]),
        Complex.ofReal_re, div_self (by linarith [(le_max_left c' 0).trans_lt hx]), ← hI] at h
      refine h.trans (le_of_eq ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        show -(x - c') * η = c' * η + -η * x by ring, Real.exp_add]
      ring
    refine h1.trans ((isLittleO_exp_neg_mul_rpow_atTop hη (-(e N).re)).isBigO.trans ?_)
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    simp
  refine ((H N).add hE).congr' ?_ ?_
  · filter_upwards [] with x
    have hs : ∑ n ∈ Finset.range N, (x : ℂ) ^ (-e n) • (mellin f (e n) * a n) =
        ∑ n ∈ Finset.range N, (x : ℂ) ^ (-((n : ℂ) + lam) / mu) •
          (Gamma (((n : ℂ) + lam) / mu) * a n) :=
      Finset.sum_congr rfl fun n _ => by rw [hM, he, neg_div]
    rw [hs]
    abel
  · filter_upwards [] with x
    simp only [he, neg_div]

open WatsonConditional in
/-- Olver, Chapter 4, Theorem 3.2, p. 113: the same conditionally convergent
Watson expansion is uniform on every closed proper subsector of the right half-plane. -/
theorem watson_lemma_sector_conditional {q : ℝ → ℂ} {a : ℕ → ℂ}
    {lam : ℂ} {mu c δ : ℝ} {S : Finset ℝ} {P : ℂ → ℝ → ℂ} {F : ℂ → ℂ}
    (hlam : 0 < lam.re) (hmu : 0 < mu) (hδ : 0 < δ) (hδhalf : δ < Real.pi / 2)
    (hF : ∀ z : ℂ, c < z.re → IsImproperLaplacePrimitive q z S (P z) ∧
      Tendsto (P z) atTop (𝓝 (F z)))
    (hq : HasAsymptoticExpansion (𝓝[>] 0)
      (fun (n : ℕ) (t : ℝ) => (t : ℂ) ^ (((n : ℂ) + lam) / mu - 1)) a q) :
    HasAsymptoticExpansion
      (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
        𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 2 - δ})
      (fun (n : ℕ) (z : ℂ) => z ^ (-((n : ℂ) + lam) / mu))
      (fun n => Gamma (((n : ℂ) + lam) / mu) * a n) F := by
  set e : ℕ → ℂ := fun n => ((n : ℂ) + lam) / mu with he
  have hepos (n : ℕ) : 0 < (e n).re := by
    simp only [he, Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]; positivity
  obtain ⟨η, hη, c', B, hB0, hqi, htail⟩ := exists_integrableOn_and_tail_bound hlam hmu hF hq
  set q₁ : ℝ → ℂ := (Ioc 0 η).indicator q with hq₁
  set σ := Real.sin δ
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hle : Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 2 - δ} ≤
      sectorAtTop σ := by
    rw [sectorAtTop_def]
    refine inf_le_inf_left _ (principal_mono.mpr fun z (hz : |z.arg| ≤ Real.pi / 2 - δ) => ?_)
    have h1 : Real.cos (Real.pi / 2 - δ) ≤ Real.cos (arg z) := by
      rw [← Real.cos_abs (arg z)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hz
    rw [Real.cos_pi_div_two_sub] at h1
    change σ * ‖z‖ ≤ z.re
    rw [← Complex.norm_mul_cos_arg z, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
  have hint : IntegrableOn (fun t => Real.exp (-0 * t) • q₁ t) (Ioi 0) := by
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_smul] using
      (hqi.integrable_indicator measurableSet_Ioc).integrableOn
  have H := hasAsymptoticExpansion_integral_cexp_smul_sector_seq hepos hσ hint
    (isBigO_indicator_sub_sum hη hq)
  rw [← sectorAtTop_def] at H
  intro N
  have hE : (fun z : ℂ => F z - ∫ t in Ioi (0 : ℝ), exp (-(z * t)) • q₁ t) =O[sectorAtTop σ]
      (fun z : ℂ => z ^ (-e N)) := by
    refine IsBigO.trans ?_ (isLittleO_cexp_neg_mul_cpow_sectorAtTop hη hσ (-e N)).isBigO
    refine IsBigO.of_bound (B * Real.exp (c' * η) * (2 + 4 / σ)) ?_
    refine eventually_sectorAtTop (R := 2 * |c'| / σ + |c'| + 1) fun z hzR hzs => ?_
    have hc'1 : 2 * |c'| ≤ σ * ‖z‖ := by
      have : 2 * |c'| / σ ≤ ‖z‖ := by linarith [abs_nonneg c']
      rw [div_le_iff₀ hσ] at this
      linarith
    have hzre : σ * ‖z‖ / 2 ≤ z.re - c' := by linarith [le_abs_self c']
    have hzpos : 0 < σ * ‖z‖ := by
      have h2 : 0 ≤ 2 * |c'| / σ := div_nonneg (by positivity) hσ.le
      have : 0 < ‖z‖ := by linarith [abs_nonneg c']
      positivity
    have h := htail z (by linarith) (by linarith [abs_nonneg c'])
    have hI : (∫ t in Ioi (0 : ℝ), exp (-(z * t)) • q₁ t) =
        ∫ t in Ioc 0 η, exp (-z * t) * q t := by
      simp only [smul_eq_mul]
      rw [← setIntegral_indicator_eq hq₁]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [neg_mul]
    have hratio : ‖z - c'‖ / (z.re - c') ≤ 4 / σ := by
      rw [div_le_div_iff₀ (by linarith) hσ]
      have : ‖z - c'‖ ≤ ‖z‖ + |c'| := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_sub_le z (c' : ℂ)
      have h1 : ‖z - c'‖ * σ ≤ (‖z‖ + |c'|) * σ := mul_le_mul_of_nonneg_right this hσ.le
      have h2 : |c'| * σ ≤ |c'| := mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one δ)
      linarith
    have hexp : Real.exp (-(z.re - c') * η) = Real.exp (c' * η) * ‖exp (-(η : ℂ) * z)‖ := by
      rw [Complex.norm_exp, ← Real.exp_add]
      congr 1
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hI]
    refine h.trans ?_
    rw [hexp]
    have := norm_nonneg (exp (-(η : ℂ) * z))
    have := Real.exp_pos (c' * η)
    calc B * (Real.exp (c' * η) * ‖exp (-(η : ℂ) * z)‖) * (2 + ‖z - c'‖ / (z.re - c'))
        ≤ B * (Real.exp (c' * η) * ‖exp (-(η : ℂ) * z)‖) * (2 + 4 / σ) := by gcongr
      _ = _ := by ring
  refine (((H N).add hE).mono hle).congr' ?_ ?_
  · filter_upwards [] with z
    have hs : ∑ n ∈ Finset.range N, z ^ (-e n) • (Gamma (e n) • a n) =
        ∑ n ∈ Finset.range N, z ^ (-((n : ℂ) + lam) / mu) •
          (Gamma (((n : ℂ) + lam) / mu) * a n) :=
      Finset.sum_congr rfl fun n _ => by simp only [he, neg_div, smul_eq_mul]
    rw [hs]
    abel
  · filter_upwards [] with z
    simp only [he, neg_div]

end Asymptotics
