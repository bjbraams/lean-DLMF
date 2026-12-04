/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Asymptotics.FourierEndpointIntegrableDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Singular Fourier remainders and weak endpoint expansions

Olver, *Asymptotics and Special Functions*, Chapter 3, Lemmas 12.2–12.3
and Theorem 13.2, pp. 99–102, synopses O-3.12–O-3.13 and O-3.15.
Conditional integrals are ordinary cutoff limits, with uniform convergence away
from zero frequency. Finite exceptional sets do not permit interior jumps in the
weak endpoint theorem, whose amplitude is continuous.

In Lemma 12.3 the integral over `(0, ε]` is split at `1 / x` and integrated by parts on the
outer piece; the rest is integrated by parts piecewise between the exceptional points.
-/

public noncomputable section

open Filter Set MeasureTheory Complex Asymptotics
open scoped Topology

namespace Asymptotics

/-- Integration by parts for the oscillatory power integral on `[K, T]`, `0 < K ≤ T`. -/
theorem integral_exp_mul_rpow_eq_ibp {α K T x : ℝ} (hK : 0 < K) (hKT : K ≤ T) (hx : x ≠ 0) :
    ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ) =
      exp (I * x * T) * (T ^ (α - 1) : ℝ) / (I * x) - exp (I * x * K) * (K ^ (α - 1) : ℝ) / (I * x)
        - ((α - 1 : ℝ) : ℂ) / (I * x) * ∫ t in K..T, exp (I * x * t) * (t ^ (α - 2) : ℝ) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have hpos : ∀ t ∈ uIcc K T, 0 < t := fun t ht => by
    rw [uIcc_of_le hKT] at ht; exact hK.trans_le ht.1
  have hu : ∀ t ∈ uIcc K T, HasDerivAt (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ))
      (((α - 1) * t ^ (α - 2) : ℝ) : ℂ) t := fun t ht => by
    have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (hpos t ht).ne')).ofReal_comp
    convert this using 3; ring_nf
  have hv : ∀ t ∈ uIcc K T, HasDerivAt (fun t : ℝ => exp (I * x * t) / (I * x))
      (exp (I * x * t)) t := fun t _ => by
    have h1 := (((hasDerivAt_id (t : ℂ)).const_mul (I * x)).cexp.div_const (I * x)).comp_ofReal
    convert h1 using 1
    · simp [id]
    · simp only [id, mul_one]; field_simp
  have hcont : ContinuousOn (fun t : ℝ => (((α - 1) * t ^ (α - 2) : ℝ) : ℂ)) (uIcc K T) :=
    (continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne')))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    hcont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ => exp (I * x * t)).intervalIntegrable _ _)
  have hlhs : ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ) =
      ∫ t in K..T, ((t ^ (α - 1) : ℝ) : ℂ) * exp (I * x * t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hrhs : ∫ t in K..T, (((α - 1) * t ^ (α - 2) : ℝ) : ℂ) * (exp (I * x * t) / (I * x)) =
      ((α - 1 : ℝ) : ℂ) / (I * x) * ∫ t in K..T, exp (I * x * t) * (t ^ (α - 2) : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring
  rw [hlhs, h, hrhs]
  ring

/-- The phase factor `exp (i x t)` has unit modulus for real `x` and `t`. -/
theorem norm_exp_I_mul_mul (x t : ℝ) : ‖exp (I * x * t)‖ = 1 := by
  rw [show I * x * t = ((x * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- The absolutely convergent tail `∫_c^∞ exp (i x t) t ^ (α - 2) dt` is bounded by
`c ^ (α - 1) / (1 - α)`. -/
theorem norm_integral_Ioi_exp_mul_rpow_le {α c x : ℝ} (hα : α < 1) (hc : 0 < c) :
    ‖∫ t in Ioi c, exp (I * x * t) * (t ^ (α - 2) : ℝ)‖ ≤ c ^ (α - 1) / (1 - α) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => t ^ (α - 2)) fun t ht => by
    rw [norm_mul, norm_exp_I_mul_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hc.trans ht).le _), one_mul],
    integral_Ioi_rpow_of_lt (by linarith) hc]
  rw [show α - 2 + 1 = α - 1 by ring, neg_div, ← div_neg, neg_sub]

/-- The boundary form of the oscillatory power tail from `c` to infinity, obtained by one
integration by parts: `exp (i x c) c ^ (α - 1) / (i x) + (α - 1) / (i x) *
∫_c^∞ exp (i x t) t ^ (α - 2) dt`. -/
@[expose] def powerFourierTailBoundary (α c x : ℝ) : ℂ :=
  exp (I * x * c) * (c ^ (α - 1) : ℝ) / (I * x) +
    ((α - 1 : ℝ) : ℂ) / (I * x) * ∫ t in Ioi c, exp (I * x * t) * (t ^ (α - 2) : ℝ)

/-- The defining formula of the boundary form. -/
theorem powerFourierTailBoundary_def (α c x : ℝ) : powerFourierTailBoundary α c x =
    exp (I * x * c) * (c ^ (α - 1) : ℝ) / (I * x) +
      ((α - 1 : ℝ) : ℂ) / (I * x) * ∫ t in Ioi c, exp (I * x * t) * (t ^ (α - 2) : ℝ) := rfl

/-- The boundary form from `c` is bounded by `2 c ^ (α - 1) / x`. -/
theorem norm_powerFourierTailBoundary_le {α c x : ℝ} (hα : α < 1) (hc : 0 < c) (hx : 0 < x) :
    ‖powerFourierTailBoundary α c x‖ ≤ 2 * c ^ (α - 1) / x := by
  have hIx : ‖I * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx.le]
  have hcp : 0 ≤ c ^ (α - 1) := Real.rpow_nonneg hc.le _
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_exp_I_mul_mul, hIx, one_mul, norm_real, Real.norm_of_nonneg hcp,
    norm_mul, norm_div, hIx, norm_real, Real.norm_of_nonpos (by linarith)]
  have hI := norm_integral_Ioi_exp_mul_rpow_le (x := x) hα hc
  calc c ^ (α - 1) / x + -(α - 1) / x * ‖∫ t in Ioi c, exp (I * x * t) * (t ^ (α - 2) : ℝ)‖
      ≤ c ^ (α - 1) / x + -(α - 1) / x * (c ^ (α - 1) / (1 - α)) := by
        gcongr; exact div_nonneg (by linarith) hx.le
    _ = 2 * c ^ (α - 1) / x := by
        field_simp [(by linarith : (1 - α) ≠ 0)]; ring

/-- The cutoff integral on `[K, T]` is the difference of the boundary forms at `T` and `K`. -/
theorem integral_exp_mul_rpow_sub_eq {α K T x : ℝ} (hα : α < 1) (hK : 0 < K) (hKT : K ≤ T)
    (hx : x ≠ 0) :
    ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ) =
      powerFourierTailBoundary α T x - powerFourierTailBoundary α K x := by
  have hint : ∀ c, 0 < c → IntegrableOn (fun t : ℝ => exp (I * x * t) * (t ^ (α - 2) : ℝ))
      (Ioi c) := fun c hc => by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) hc).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((by fun_prop : Continuous fun t : ℝ => exp (I * x * t)).continuousOn).mul
        (continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const continuousOn_id
          fun t ht => Or.inl (hc.trans ht).ne'))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_exp_I_mul_mul, one_mul, norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hc.trans ht).le _)]
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hint K hK) (hint T (hK.trans_le hKT))
  rw [integral_exp_mul_rpow_eq_ibp hK hKT hx, powerFourierTailBoundary, powerFourierTailBoundary,
    ← hsplit]
  ring

/-- The oscillatory power tail has a uniform inverse-frequency bound even for negative alpha.
Olver, Chapter 3, Lemma 12.2. -/
theorem exists_power_fourier_tail_bound {α K : ℝ} (hα : α < 1) (hK : 0 < K) :
    ∃ F : ℝ → ℂ,
      (∀ x : ℝ, 0 < x → Tendsto (fun T : ℝ =>
        ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ)) atTop (𝓝 (F x))) ∧
      (∀ X : ℝ, 0 < X → TendstoUniformlyOn (fun T x : ℝ =>
        ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ)) F atTop (Ici X)) ∧
      ∀ x : ℝ, 0 < x → ‖F x‖ ≤ 2 * K ^ (α - 1) / x := by
  have hU : ∀ X : ℝ, 0 < X → TendstoUniformlyOn (fun T x : ℝ =>
      ∫ t in K..T, exp (I * x * t) * (t ^ (α - 1) : ℝ))
      (fun x => -powerFourierTailBoundary α K x) atTop (Ici X) := by
    intro X hX
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun T : ℝ => 2 * T ^ (α - 1) / X) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).const_mul 2).div_const X
      simpa only [neg_neg, mul_zero, zero_div] using h
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop K] with T hT hKT x hx
    have hx0 : 0 < x := hX.trans_le hx
    rw [dist_eq_norm, integral_exp_mul_rpow_sub_eq hα hK hKT hx0.ne',
      show ∀ a b : ℂ, -b - (a - b) = -a by intros; ring, norm_neg]
    calc ‖powerFourierTailBoundary α T x‖ ≤ 2 * T ^ (α - 1) / x :=
          norm_powerFourierTailBoundary_le hα (hK.trans_le hKT) hx0
      _ ≤ 2 * T ^ (α - 1) / X := by
          have := Real.rpow_nonneg (hK.trans_le hKT).le (α - 1)
          gcongr
          exact hx
      _ < ε := hT
  refine ⟨fun x => -powerFourierTailBoundary α K x,
    fun x hx => (hU x hx).tendsto_at self_mem_Ici, hU, fun x hx => ?_⟩
  rw [norm_neg]
  exact norm_powerFourierTailBoundary_le hα hK hx

/-- The derivative of a complex function of bounded variation on `[a, b]`, differentiable off a
finite set, is interval integrable. -/
theorem intervalIntegrable_deriv_of_boundedVariationOn {a b : ℝ} (hab : a < b) {φ : ℝ → ℂ}
    (hvar : BoundedVariationOn φ (Icc a b)) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b \ (s : Set ℝ), DifferentiableAt ℝ φ t) :
    IntervalIntegrable (deriv φ) volume a b := by
  have hre : IntervalIntegrable (deriv fun t => (φ t).re) volume a b :=
    BoundedVariationOn.intervalIntegrable_deriv (by
      rw [uIcc_of_le hab.le]; exact reCLM.lipschitzWith.comp_boundedVariationOn hvar)
  have him : IntervalIntegrable (deriv fun t => (φ t).im) volume a b :=
    BoundedVariationOn.intervalIntegrable_deriv (by
      rw [uIcc_of_le hab.le]; exact imCLM.lipschitzWith.comp_boundedVariationOn hvar)
  have hsum : IntervalIntegrable (fun t => ((deriv (fun t => (φ t).re) t : ℝ) : ℂ) +
      I * ((deriv (fun t => (φ t).im) t : ℝ) : ℂ)) volume a b :=
    IntervalIntegrable.add ⟨hre.1.ofReal, hre.2.ofReal⟩
      (IntervalIntegrable.const_mul ⟨him.1.ofReal, him.2.ofReal⟩ I)
  refine hsum.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hc : ((s : Set ℝ) ∪ {b}).Countable := (s.countable_toSet.union (countable_singleton b))
  filter_upwards [hc.ae_notMem volume] with t ht htI
  rw [uIoc_of_le hab.le] at htI
  have htb : t ≠ b := fun h => ht (Or.inr h)
  have h := (hd t ⟨⟨htI.1, lt_of_le_of_ne htI.2 htb⟩, fun h => ht (Or.inl h)⟩).hasDerivAt
  have h1 := (reCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  have h2 := (imCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  simp only [Function.comp_def, reCLM_apply, imCLM_apply] at h1 h2
  rw [h1, h2, mul_comm, re_add_im]

/-- A continuous bounded-variation amplitude, piecewise smooth away from finitely many points,
has the two endpoint terms and a little-oh inverse-frequency remainder.
Olver, Chapter 3, Theorem 13.2 after phase substitution. -/
theorem isLittleO_fourier_sub_endpoint_terms {φ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Icc a b)) (hvar : BoundedVariationOn φ (Icc a b))
    (singular : Finset ℝ) (hsmooth : ContDiffOn ℝ 1 φ (Ioo a b \ (singular : Set ℝ))) :
    (fun x : ℝ => (∫ t in a..b, exp (I * x * t) * φ t) -
      (exp (I * x * b) * φ b - exp (I * x * a) * φ a) / (I * x))
        =o[atTop] (fun x : ℝ => x⁻¹) := by
  have hopen : IsOpen (Ioo a b \ (singular : Set ℝ)) :=
    isOpen_Ioo.sdiff singular.finite_toSet.isClosed
  have hdiff : ∀ t ∈ Ioo a b \ (singular : Set ℝ), DifferentiableAt ℝ φ t := fun t ht =>
    ((hsmooth.differentiableOn one_ne_zero) t ht).differentiableAt (hopen.mem_nhds ht)
  have hφ' := intervalIntegrable_deriv_of_boundedVariationOn hab hvar singular hdiff
  have hφi : IntervalIntegrable φ volume a b :=
    (uIcc_of_le hab.le ▸ hcont).intervalIntegrable
  have ha : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) :=
    (hcont a ⟨le_rfl, hab.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  have hb : Tendsto φ (𝓝[<] b) (𝓝 (φ b)) :=
    (hcont b ⟨hab.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hab))
  have hJ : (fun x : ℝ => ∫ t in a..b, exp (I * x * t) * deriv φ t) =o[atTop]
      (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_integral_exp_mul_Ioc hab.le _)
  have hc : (fun x : ℝ => -(1 / (I * x))) =O[atTop] (fun x : ℝ => x⁻¹) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp
  refine (hc.mul_isLittleO hJ).congr' ?_ (by simp)
  filter_upwards [eventually_ne_atTop 0] with x hx
  rw [integral_exp_mul_eq_sub_of_hasDerivAt_off_finset hab hx singular
    (hcont.mono Ioo_subset_Icc_self) (fun t ht => (hdiff t ht).hasDerivAt) hφi hφ' ha hb]
  ring


/-- The derivative of a function monotone on `[a, ∞)` with bounded increments is integrable on
`(a, ∞)`. -/
theorem integrableOn_Ioi_deriv_of_monotoneOn {p : ℝ → ℝ} {a V : ℝ} (hp : MonotoneOn p (Ici a))
    (hV : ∀ T, a ≤ T → p T - p a ≤ V) : IntegrableOn (deriv p) (Ioi a) := by
  have hnn : ∀ t ∈ Ioi a, 0 ≤ deriv p t := fun t ht => by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact hp.derivWithin_nonneg
  have hsub : ∀ i, uIcc a (max a i) ⊆ Ici a := fun i => by
    rw [uIcc_of_le (le_max_left a i)]; exact Icc_subset_Ici_self
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded V a (b := fun i => max a i)
    (l := atTop) (fun i => ?_) (tendsto_atTop_mono (le_max_right a) tendsto_id)
    (Eventually.of_forall fun i => ?_)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left a i)).mp
      (hp.mono (hsub i)).intervalIntegrable_deriv)
  · have hmem := (hp.mono (hsub i)).intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hp self_mem_Ici (le_max_left a i) (le_max_left a i)))]
      at hmem
    have heq : ∫ x in a..max a i, ‖deriv p x‖ = ∫ x in a..max a i, deriv p x := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le (le_max_left a i)] at ht
      exact Real.norm_of_nonneg (hnn t ht.1)
    rw [heq]
    exact hmem.2.trans (hV _ (le_max_left a i))

/-- The derivative of a real function of bounded variation on `[a, ∞)` is integrable on
`(a, ∞)`. -/
theorem integrableOn_Ioi_deriv_of_boundedVariationOn {f : ℝ → ℝ} {a : ℝ}
    (hf : BoundedVariationOn f (Ici a)) : IntegrableOn (deriv f) (Ioi a) := by
  obtain ⟨p, q, hp, hq, rfl, hpq⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  set V := (eVariationOn (p - q) (Ici a)).toReal
  have hvar : ∀ T, a ≤ T → (p T - p a) + (q T - q a) ≤ V := fun T hT => by
    rw [hpq a self_mem_Ici T hT, variationOnFromTo.eq_of_le _ _ hT]
    exact ENNReal.toReal_mono hf (eVariationOn.mono _ inter_subset_left)
  have hP := integrableOn_Ioi_deriv_of_monotoneOn hp (V := V) fun T hT => by
    linarith [hvar T hT, hq self_mem_Ici hT hT]
  have hQ := integrableOn_Ioi_deriv_of_monotoneOn hq (V := V) fun T hT => by
    linarith [hvar T hT, hp self_mem_Ici hT hT]
  refine (hP.sub hQ).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae hp.ae_differentiableWithinAt_of_mem,
    ae_restrict_of_ae hq.ae_differentiableWithinAt_of_mem] with t ht h1 h2
  have hn : Ici a ∈ 𝓝 t := Ici_mem_nhds ht
  exact (deriv_sub ((h1 (Ioi_subset_Ici_self ht)).differentiableAt hn)
    ((h2 (Ioi_subset_Ici_self ht)).differentiableAt hn)).symm

/-- The derivative of a complex function of bounded variation on `[a, ∞)`, differentiable off a
finite set, is integrable on `(a, ∞)`. -/
theorem integrableOn_Ioi_deriv_of_boundedVariationOn_of_differentiableAt {φ : ℝ → ℂ} {a : ℝ}
    (hvar : BoundedVariationOn φ (Ici a)) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioi a \ (s : Set ℝ), DifferentiableAt ℝ φ t) :
    IntegrableOn (deriv φ) (Ioi a) := by
  have hre := integrableOn_Ioi_deriv_of_boundedVariationOn (f := fun t => (φ t).re)
    (reCLM.lipschitzWith.comp_boundedVariationOn hvar)
  have him := integrableOn_Ioi_deriv_of_boundedVariationOn (f := fun t => (φ t).im)
    (imCLM.lipschitzWith.comp_boundedVariationOn hvar)
  refine (hre.ofReal.add (him.ofReal.const_mul I)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (s.countable_toSet.ae_notMem volume)] with t ht hts
  have h := (hd t ⟨ht, hts⟩).hasDerivAt
  have h1 := (reCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  have h2 := (imCLM.hasFDerivAt.comp_hasDerivAt t h).deriv
  simp only [Function.comp_def, reCLM_apply, imCLM_apply] at h1 h2
  simp only [Pi.add_apply]
  rw [h1, h2]
  apply Complex.ext <;> simp

/-- Uniform convergence on `[X, ∞)`, `X > 0`, of the cutoff Fourier integrals of a continuous
amplitude with integrable derivative that tends to zero, to the integrated-by-parts limit. -/
theorem tendstoUniformlyOn_integral_exp_mul_halfLine {φ : ℝ → ℂ} {a X : ℝ} (hX : 0 < X)
    (hcont : ContinuousOn φ (Ici a)) (singular : Finset ℝ)
    (hdiff : ∀ t ∈ Ioi a \ (singular : Set ℝ), DifferentiableAt ℝ φ t)
    (hI : IntegrableOn (deriv φ) (Ioi a)) (hinfty : Tendsto φ atTop (𝓝 0)) :
    TendstoUniformlyOn (fun T x : ℝ => ∫ t in a..T, exp (I * x * t) * φ t)
      (fun x : ℝ => -(exp (I * x * a) * φ a) / (I * x) -
        1 / (I * x) * ∫ t in Ioi a, exp (I * x * t) * deriv φ t) atTop (Ici X) := by
  have hc0 : ∀ x : ℝ, Continuous fun t : ℝ => exp (I * x * t) := fun x => by fun_prop
  have hnorm : ∀ x t : ℝ, ‖exp (I * x * t)‖ = 1 := fun x t => by rw [norm_exp]; simp
  have hIe : ∀ x : ℝ, ∀ c, a ≤ c →
      IntegrableOn (fun t : ℝ => exp (I * x * t) * deriv φ t) (Ioi c) :=
    fun x c hc => (Integrable.mono' (hI.mono_set (Ioi_subset_Ioi hc)).norm
      ((hc0 x).aestronglyMeasurable.mul (hI.mono_set (Ioi_subset_Ioi hc)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by rw [norm_mul, hnorm, one_mul]))
  set F : ℝ → ℂ := fun x => -(exp (I * x * a) * φ a) / (I * x) -
    1 / (I * x) * ∫ t in Ioi a, exp (I * x * t) * deriv φ t
  have hfin : ∀ x T : ℝ, x ≠ 0 → a < T → ∫ t in a..T, exp (I * x * t) * φ t =
      (exp (I * x * T) * φ T - exp (I * x * a) * φ a) / (I * x) -
        1 / (I * x) * ∫ t in a..T, exp (I * x * t) * deriv φ t := fun x T hx hT =>
    integral_exp_mul_eq_sub_of_hasDerivAt_off_finset hT hx singular
      (hcont.mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self))
      (fun t ht => (hdiff t ⟨ht.1.1, ht.2⟩).hasDerivAt)
      ((hcont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT.le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hI.mono_set Ioc_subset_Ioi_self))
      ((hcont a self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      ((hcont.continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds)
  have hIn : IntegrableOn (fun t => ‖deriv φ t‖) (Ioi a) := hI.norm
  set R : ℝ → ℝ := fun T => ∫ t in Ioi T, ‖deriv φ t‖
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := intervalIntegral_tendsto_integral_Ioi a hIn tendsto_id
    have h' := (tendsto_const_nhds (x := ∫ t in Ioi a, ‖deriv φ t‖)).sub h
    rw [sub_self] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop a] with T hT
    rw [← intervalIntegral.integral_interval_add_Ioi hIn (hIn.mono_set (Ioi_subset_Ioi hT))]
    simp [R]
  have hsmall : Tendsto (fun T => (‖φ T‖ + R T) / X) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T => ‖φ T‖) atTop (𝓝 0) := by simpa using hinfty.norm
    simpa using (h0.add hR).div_const X
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hsmall.eventually (gt_mem_nhds hε), eventually_gt_atTop a] with T hT haT
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hX hx
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hIe x a le_rfl)
    (hIe x T haT.le)
  have hIx : ‖I * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx0.le]
  have htail : ‖∫ t in Ioi T, exp (I * x * t) * deriv φ t‖ ≤ R T :=
    norm_integral_le_of_norm_le (hIn.mono_set (Ioi_subset_Ioi haT.le))
      (Eventually.of_forall fun t => by rw [norm_mul, hnorm, one_mul])
  rw [dist_eq_norm, hfin x T hx0.ne' haT]
  have heq : F x - ((exp (I * x * T) * φ T - exp (I * x * a) * φ a) / (I * x) -
      1 / (I * x) * ∫ t in a..T, exp (I * x * t) * deriv φ t) =
      -(exp (I * x * T) * φ T / (I * x)) -
        1 / (I * x) * ∫ t in Ioi T, exp (I * x * t) * deriv φ t := by
    simp only [F, ← hsplit]
    ring
  rw [heq]
  refine lt_of_le_of_lt ?_ hT
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_div, norm_mul, hnorm, one_mul, hIx, norm_mul, norm_div, norm_one, hIx]
  calc ‖φ T‖ / x + 1 / x * ‖∫ t in Ioi T, exp (I * x * t) * deriv φ t‖
      ≤ ‖φ T‖ / x + 1 / x * R T := by gcongr
    _ = (‖φ T‖ + R T) / x := by ring
    _ ≤ (‖φ T‖ + R T) / X := by
        gcongr
        exact hx

/-- The weak endpoint formula on a half-line retains its ordinary improper limit.
Olver, Chapter 3, Theorem 13.2 after phase substitution. -/
theorem exists_fourier_halfLine_sub_endpoint_isLittleO {φ : ℝ → ℂ} {a : ℝ}
    (hcont : ContinuousOn φ (Ici a)) (hvar : BoundedVariationOn φ (Ici a))
    (singular : Finset ℝ) (hsmooth : ContDiffOn ℝ 1 φ (Ioi a \ (singular : Set ℝ)))
    (hinfty : Tendsto φ atTop (𝓝 0)) :
    ∃ F : ℝ → ℂ,
      (∀ X : ℝ, 0 < X → TendstoUniformlyOn (fun T x : ℝ =>
        ∫ t in a..T, exp (I * x * t) * φ t) F atTop (Ici X)) ∧
      (fun x : ℝ => F x + exp (I * x * a) * φ a / (I * x))
        =o[atTop] (fun x : ℝ => x⁻¹) := by
  have hopen : IsOpen (Ioi a \ (singular : Set ℝ)) :=
    isOpen_Ioi.sdiff singular.finite_toSet.isClosed
  have hdiff : ∀ t ∈ Ioi a \ (singular : Set ℝ), DifferentiableAt ℝ φ t := fun t ht =>
    ((hsmooth.differentiableOn one_ne_zero) t ht).differentiableAt (hopen.mem_nhds ht)
  have hI := integrableOn_Ioi_deriv_of_boundedVariationOn_of_differentiableAt hvar singular hdiff
  refine ⟨_, fun X hX =>
    tendstoUniformlyOn_integral_exp_mul_halfLine hX hcont singular hdiff hI hinfty, ?_⟩
  have hJ : (fun x : ℝ => ∫ t in Ioi a, exp (I * x * t) * deriv φ t) =o[atTop]
      (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_integral_exp_mul_Ioi a _)
  have hc : (fun x : ℝ => -(1 / (I * x))) =O[atTop] (fun x : ℝ => x⁻¹) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp
  refine (hc.mul_isLittleO hJ).congr (fun x => ?_) (fun x => by simp)
  ring

namespace SingularFourier

/-- Integration by parts bound for a Fourier integral over an interval on which the amplitude
is differentiable. -/
theorem norm_integral_exp_mul_le_of_hasDerivAt {φ : ℝ → ℂ} {c d x : ℝ} (hcd : c < d)
    (hx : x ≠ 0) (hd : ∀ t ∈ Icc c d, HasDerivAt φ (deriv φ t) t)
    (hi : IntervalIntegrable (deriv φ) volume c d) :
    ‖∫ t in c..d, exp (I * x * t) * φ t‖ ≤
      (‖φ c‖ + ‖φ d‖ + ∫ t in c..d, ‖deriv φ t‖) / |x| := by
  have hcont : ContinuousOn φ (Icc c d) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hφi : IntervalIntegrable φ volume c d := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hcd.le]
  rw [integral_exp_mul_eq_sub_of_hasDerivAt_off_finset hcd hx ∅
    (hcont.mono Ioo_subset_Icc_self) (fun t ht => hd t (Ioo_subset_Icc_self ht.1)) hφi hi
    ((hcont c (left_mem_Icc.mpr hcd.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hcd)))
    ((hcont d (right_mem_Icc.mpr hcd.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hcd)))]
  have hIx : ‖I * (x : ℂ)‖ = |x| := by simp
  have hJ : ‖∫ t in c..d, exp (I * x * t) * deriv φ t‖ ≤ ∫ t in c..d, ‖deriv φ t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hcd.le).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [norm_mul, norm_exp_I_mul_mul, one_mul]
  have hB : ‖(exp (I * x * d) * φ d - exp (I * x * c) * φ c) / (I * x)‖ ≤
      (‖φ d‖ + ‖φ c‖) / |x| := by
    rw [norm_div, hIx]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_exp_I_mul_mul, one_mul, le_refl]
  have hC : ‖1 / (I * x) * ∫ t in c..d, exp (I * x * t) * deriv φ t‖ ≤
      1 / |x| * ∫ t in c..d, ‖deriv φ t‖ := by
    rw [norm_mul, norm_div, hIx, norm_one]
    gcongr
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (‖φ d‖ + ‖φ c‖) / |x| + 1 / |x| * ∫ t in c..d, ‖deriv φ t‖ := add_le_add hB hC
    _ = _ := by field_simp; ring

/-- The same bound when the amplitude is only differentiable inside the interval and bounded
by `M` on it. -/
theorem norm_integral_exp_mul_le_of_bound {φ : ℝ → ℂ} {S : Finset ℝ} {c d x M : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hx : x ≠ 0)
    (hd : ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t)
    (hS : ∀ s ∈ S, s ∉ Ioo c d) (hM : ∀ t ∈ Icc c d, ‖φ t‖ ≤ M)
    (hφi : IntervalIntegrable φ volume c d) (hi : IntervalIntegrable (deriv φ) volume c d) :
    ‖∫ t in c..d, exp (I * x * t) * φ t‖ ≤ (2 * M + ∫ t in c..d, ‖deriv φ t‖) / |x| := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (left_mem_Icc.mpr hcd))
  have hI0 : 0 ≤ ∫ t in c..d, ‖deriv φ t‖ :=
    intervalIntegral.integral_nonneg hcd fun t _ => norm_nonneg _
  rcases hcd.eq_or_lt with rfl | hcd
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  have hfi : IntervalIntegrable (fun t => exp (I * x * t) * φ t) volume c d :=
    hφi.continuousOn_mul (by fun_prop : Continuous fun t : ℝ => exp (I * x * t)).continuousOn
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set η := min ((d - c) / 3) (ε / (2 * M + 1)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η ≤ (d - c) / 3 := min_le_left _ _
  have hη2 : η * (2 * M) < ε := by
    have h := min_le_right ((d - c) / 3) (ε / (2 * M + 1))
    rw [← hη, le_div_iff₀ (by positivity)] at h
    nlinarith
  set c' := c + η
  set d' := d - η
  have hsub : Icc c' d' ⊆ Ioo c d := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid := norm_integral_exp_mul_le_of_hasDerivAt (by linarith : c' < d') hx
    (fun t ht => hd t ⟨hc.trans (hsub ht).1, fun h => hS t h (hsub ht)⟩)
    (hi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
      (mem_uIcc_of_le (by linarith) (by linarith))))
  have hend (a b : ℝ) (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
      ‖∫ t in a..b, exp (I * x * t) * φ t‖ ≤ M * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith)])
    rw [uIoc_of_le hab] at ht
    rw [norm_mul, norm_exp_I_mul_mul, one_mul]
    exact hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsplit : ∫ t in c..d, exp (I * x * t) * φ t =
      (∫ t in c..c', exp (I * x * t) * φ t) + (∫ t in c'..d', exp (I * x * t) * φ t) +
        ∫ t in d'..d, exp (I * x * t) * φ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hfi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
          (mem_uIcc_of_le (by linarith) (by linarith))))
        (hfi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
          (mem_uIcc_of_le (by linarith) (by linarith)))),
      intervalIntegral.integral_add_adjacent_intervals
        (hfi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
          (mem_uIcc_of_le (by linarith) (by linarith))))
        (hfi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
          (mem_uIcc_of_le (by linarith) (by linarith))))]
  have hφc' : ‖φ c'‖ ≤ M := hM _ ⟨by linarith, by linarith⟩
  have hφd' : ‖φ d'‖ ≤ M := hM _ ⟨by linarith, by linarith⟩
  have hImid : ∫ t in c'..d', ‖deriv φ t‖ ≤ ∫ t in c..d, ‖deriv φ t‖ :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun t => norm_nonneg _) hi.norm
  rw [hsplit]
  calc _ ≤ ‖∫ t in c..c', exp (I * x * t) * φ t‖ + ‖∫ t in c'..d', exp (I * x * t) * φ t‖ +
        ‖∫ t in d'..d, exp (I * x * t) * φ t‖ := norm_add₃_le
    _ ≤ M * (c' - c) + (‖φ c'‖ + ‖φ d'‖ + ∫ t in c'..d', ‖deriv φ t‖) / |x| + M * (d - d') :=
        add_le_add (add_le_add (hend c c' (by linarith) le_rfl (by linarith)) hmid)
          (hend d' d (by linarith) (by linarith) le_rfl)
    _ ≤ M * η + (2 * M + ∫ t in c..d, ‖deriv φ t‖) / |x| + M * η := by
        gcongr
        · simp [c']
        · linarith
        · simp [d']
    _ < _ := by linarith


/-- Splitting at the singular points: the integration by parts bound with one boundary pair for
each piece between consecutive exceptional points. -/
theorem norm_integral_exp_mul_le_of_finset {φ : ℝ → ℂ} {S : Finset ℝ} {x M : ℝ} (hx : x ≠ 0)
    (hd : ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t) (n : ℕ) :
    ∀ c d : ℝ, 0 < c → c ≤ d → {s ∈ S | c < s ∧ s < d}.card ≤ n →
      (∀ t ∈ Icc c d, ‖φ t‖ ≤ M) → IntervalIntegrable φ volume c d →
      IntervalIntegrable (deriv φ) volume c d →
      ‖∫ t in c..d, exp (I * x * t) * φ t‖ ≤
        (2 * M * ({s ∈ S | c < s ∧ s < d}.card + 1) + ∫ t in c..d, ‖deriv φ t‖) / |x| := by
  induction n with
  | zero =>
    intro c d hc hcd hn hM hφi hi
    have h0 : {s ∈ S | c < s ∧ s < d} = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hn)
    rw [h0, Finset.card_empty, Nat.cast_zero, zero_add, mul_one]
    exact norm_integral_exp_mul_le_of_bound hc hcd hx hd
      (fun s hs h => Finset.filter_eq_empty_iff.mp h0 hs h) hM hφi hi
  | succ n ih =>
    intro c d hc hcd hn hM hφi hi
    rcases Finset.eq_empty_or_nonempty {s ∈ S | c < s ∧ s < d} with h0 | ⟨s, hs⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero, zero_add, mul_one]
      exact norm_integral_exp_mul_le_of_bound hc hcd hx hd
        (fun s hs h => Finset.filter_eq_empty_iff.mp h0 hs h) hM hφi hi
    obtain ⟨-, hcs, hsd⟩ := Finset.mem_filter.mp hs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (left_mem_Icc.mpr hcd))
    set A := {s ∈ S | c < s ∧ s < d}
    set A₁ := {s' ∈ S | c < s' ∧ s' < s}
    set A₂ := {s' ∈ S | s < s' ∧ s' < d}
    have h₁ : A₁ ⊆ A.erase s := fun r hr => by
      obtain ⟨hrS, hcr, hrs⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_erase.mpr ⟨hrs.ne, Finset.mem_filter.mpr ⟨hrS, hcr, hrs.trans hsd⟩⟩
    have h₂ : A₂ ⊆ A.erase s := fun r hr => by
      obtain ⟨hrS, hsr, hrd⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_erase.mpr ⟨hsr.ne', Finset.mem_filter.mpr ⟨hrS, hcs.trans hsr, hrd⟩⟩
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun r h1 h2 =>
      (lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1)
    have hcard : A₁.card + A₂.card + 1 ≤ A.card := by
      have := Finset.card_le_card (Finset.union_subset h₁ h₂)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hs] at this
      have hpos := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    have hc₁ : A₁.card ≤ n := by
      have := Finset.card_le_card h₁
      rw [Finset.card_erase_of_mem hs] at this
      omega
    have hc₂ : A₂.card ≤ n := by
      have := Finset.card_le_card h₂
      rw [Finset.card_erase_of_mem hs] at this
      omega
    have hsub₁ : uIcc c s ⊆ uIcc c d := uIcc_subset_uIcc (mem_uIcc_of_le le_rfl hcd)
      (mem_uIcc_of_le hcs.le hsd.le)
    have hsub₂ : uIcc s d ⊆ uIcc c d := uIcc_subset_uIcc (mem_uIcc_of_le hcs.le hsd.le)
      (mem_uIcc_of_le hcd le_rfl)
    have hfi : IntervalIntegrable (fun t => exp (I * x * t) * φ t) volume c d :=
      hφi.continuousOn_mul (by fun_prop : Continuous fun t : ℝ => exp (I * x * t)).continuousOn
    have e₁ := ih c s hc hcs.le hc₁ (fun t ht => hM t ⟨ht.1, ht.2.trans hsd.le⟩)
      (hφi.mono_set hsub₁) (hi.mono_set hsub₁)
    have e₂ := ih s d (hc.trans hcs) hsd.le hc₂ (fun t ht => hM t ⟨hcs.le.trans ht.1, ht.2⟩)
      (hφi.mono_set hsub₂) (hi.mono_set hsub₂)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi.mono_set hsub₁)
      (hfi.mono_set hsub₂), ← intervalIntegral.integral_add_adjacent_intervals
      ((hi.mono_set hsub₁).norm) ((hi.mono_set hsub₂).norm)]
    have hxpos : 0 < |x| := abs_pos.mpr hx
    have hcardR : (A₁.card : ℝ) + A₂.card + 1 ≤ A.card := by exact_mod_cast hcard
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add e₁ e₂
      _ ≤ _ := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hxpos.le
        nlinarith [mul_le_mul_of_nonneg_left hcardR (by positivity : (0 : ℝ) ≤ 2 * M)]

/-- A bound for the norm of a function of bounded variation on `[c, ∞)`. -/
theorem norm_le_of_boundedVariationOn {φ : ℝ → ℂ} {c : ℝ} (hvar : BoundedVariationOn φ (Ici c))
    {t : ℝ} (ht : c ≤ t) : ‖φ t‖ ≤ ‖φ c‖ + (eVariationOn φ (Ici c)).toReal := by
  have h := hvar.dist_le (Set.mem_Ici.2 le_rfl) (show t ∈ Ici c from ht)
  rw [dist_comm, dist_eq_norm] at h
  linarith [norm_sub_norm_le (φ t) (φ c)]

/-- A function continuous off a finite set and of bounded variation on `[c, ∞)`, `c > 0`, is
integrable on every `[c, d]`. -/
theorem integrableOn_Icc_of_boundedVariationOn {φ : ℝ → ℂ} {S : Finset ℝ} {c d : ℝ}
    (hc : 0 < c) (hcont : ContinuousOn φ (Ioi 0 \ (S : Set ℝ)))
    (hvar : BoundedVariationOn φ (Ici c)) : IntegrableOn φ (Icc c d) := by
  have hae : AEStronglyMeasurable φ (volume.restrict (Icc c d)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (s := Icc c d)
      (S.countable_toSet.measure_zero volume))]
    exact (hcont.mono fun t (ht : t ∈ Icc c d \ (S : Set ℝ)) =>
      ⟨hc.trans_le ht.1.1, ht.2⟩).aestronglyMeasurable
      (measurableSet_Icc.diff S.countable_toSet.measurableSet)
  refine Integrable.of_bound hae (‖φ c‖ + (eVariationOn φ (Ici c)).toReal)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_))
  exact norm_le_of_boundedVariationOn hvar ht.1

/-- A function continuous on `(0, ε]` and bounded by `C t^(α - 1)`, `α > 0`, is integrable
there. -/
theorem integrableOn_Ioc_of_le_rpow {φ : ℝ → ℂ} {α C ε : ℝ} (hα : 0 < α)
    (hc : ContinuousOn φ (Ioc 0 ε)) (hb : ∀ t ∈ Ioc 0 ε, ‖φ t‖ ≤ C * t ^ (α - 1)) :
    IntegrableOn φ (Ioc 0 ε) := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [Ioc_eq_empty (not_lt.mpr hε)]; exact integrableOn_empty
  have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε) (r := α - 1)
    (by linarith)).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le] at hr
  exact hr.mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb))


/-- The Fourier integral over `(0, ε]` of an amplitude with `‖φ t‖ ≤ C t^(α - 1)` and
`‖φ' t‖ ≤ C t^(α - 2)` there is `O(x^(-α))` uniformly: split at `1 / x` and integrate the
outer part by parts. -/
theorem norm_integral_exp_mul_le_near_zero {φ : ℝ → ℂ} {α C ε x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hC : 0 ≤ C) (hε : 0 < ε) (hx : ε⁻¹ ≤ x)
    (hd : ∀ t ∈ Ioc 0 ε, HasDerivAt φ (deriv φ t) t)
    (hb : ∀ t ∈ Ioc 0 ε, ‖φ t‖ ≤ C * t ^ (α - 1))
    (hb' : ∀ t ∈ Ioc 0 ε, ‖deriv φ t‖ ≤ C * t ^ (α - 2)) :
    ‖∫ t in (0 : ℝ)..ε, exp (I * x * t) * φ t‖ ≤ C * (1 / α + 2 + 1 / (1 - α)) * x ^ (-α) := by
  have hxpos : 0 < x := (inv_pos.2 hε).trans_le hx
  set u := x⁻¹ with hu_def
  have hu : 0 < u := inv_pos.2 hxpos
  have huε : u ≤ ε := inv_le_of_inv_le₀ hε hx
  have hux : u ^ α = x ^ (-α) := by rw [hu_def, Real.inv_rpow hxpos.le, Real.rpow_neg hxpos.le]
  have hu1 : u ^ (α - 1) / x = u ^ α := by
    rw [Real.rpow_sub_one hu.ne', hu_def, div_div, inv_mul_cancel₀ hxpos.ne', div_one]
  have hcont : ContinuousOn φ (Ioc 0 ε) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hφi : IntervalIntegrable φ volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).2
      (integrableOn_Ioc_of_le_rpow hα0 hcont hb)
  have hfi : IntervalIntegrable (fun t => exp (I * x * t) * φ t) volume 0 ε :=
    hφi.continuousOn_mul (by fun_prop : Continuous fun t : ℝ => exp (I * x * t)).continuousOn
  have hsub₁ : uIcc 0 u ⊆ uIcc 0 ε :=
    uIcc_subset_uIcc (mem_uIcc_of_le le_rfl hε.le) (mem_uIcc_of_le hu.le huε)
  have hsub₂ : uIcc u ε ⊆ uIcc 0 ε :=
    uIcc_subset_uIcc (mem_uIcc_of_le hu.le huε) (mem_uIcc_of_le hε.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi.mono_set hsub₁)
    (hfi.mono_set hsub₂)]
  -- the inner part
  have hP1 : ‖∫ t in (0 : ℝ)..u, exp (I * x * t) * φ t‖ ≤ C * (u ^ α / α) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hu.le
      (Eventually.of_forall fun t ht => ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).const_mul C)
      ).trans_eq ?_
    · rw [norm_mul, norm_exp_I_mul_mul, one_mul]
      exact hb t ⟨ht.1, ht.2.trans huε⟩
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero]
  -- the outer part
  have hP2 : ‖∫ t in u..ε, exp (I * x * t) * φ t‖ ≤
      C * (2 * (u ^ (α - 1) / x) + u ^ (α - 1) / x / (1 - α)) := by
    rcases huε.eq_or_lt with h | huε'
    · rw [h, intervalIntegral.integral_same, norm_zero]
      have : 0 ≤ ε ^ (α - 1) / x := by positivity
      have : 0 < 1 - α := by linarith
      positivity
    have hg : IntervalIntegrable (fun t : ℝ => C * t ^ (α - 2)) volume u ε :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun h => by
        rw [uIcc_of_le huε] at h; exact (lt_irrefl 0 (hu.trans_le h.1)))).const_mul C
    have hi : IntervalIntegrable (deriv φ) volume u ε := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huε] at hg ⊢
      exact hg.mono' (measurable_deriv φ).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
          hb' t ⟨hu.trans ht.1, ht.2⟩))
    have hmono : ε ^ (α - 1) ≤ u ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hu huε (by linarith)
    have hI : ∫ t in u..ε, ‖deriv φ t‖ ≤ C * (u ^ (α - 1) / (1 - α)) := by
      refine (intervalIntegral.integral_mono_on huε hi.norm hg fun t ht =>
        hb' t ⟨hu.trans_le ht.1, ht.2⟩).trans ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, fun h => by
        rw [uIcc_of_le huε] at h; exact (lt_irrefl 0 (hu.trans_le h.1))⟩),
        show α - 2 + 1 = α - 1 by ring]
      have h1 : 0 < 1 - α := by linarith
      have h2 : (ε ^ (α - 1) - u ^ (α - 1)) / (α - 1) =
          (u ^ (α - 1) - ε ^ (α - 1)) / (1 - α) := by
        rw [div_eq_div_iff (by linarith) h1.ne']; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg hε.le (α - 1)]) h1.le) hC
    calc _ ≤ (‖φ u‖ + ‖φ ε‖ + ∫ t in u..ε, ‖deriv φ t‖) / |x| :=
          norm_integral_exp_mul_le_of_hasDerivAt huε' hxpos.ne'
            (fun t ht => hd t ⟨hu.trans_le ht.1, ht.2⟩) hi
      _ ≤ (C * u ^ (α - 1) + C * u ^ (α - 1) + C * (u ^ (α - 1) / (1 - α))) / x := by
          rw [abs_of_pos hxpos]
          gcongr
          · exact hb u ⟨hu, huε⟩
          · exact (hb ε ⟨hε, le_rfl⟩).trans (mul_le_mul_of_nonneg_left hmono hC)
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hP1 hP2
    _ = _ := by rw [hu1, ← hux]; ring


/-- The bounds near the origin hold on a whole interval `(0, ε]`, `ε ≤ 1`, free of exceptional
points. -/
theorem exists_Ioc_bound {φ : ℝ → ℂ} {S : Finset ℝ} {α C : ℝ}
    (hφ : ∀ᶠ t in 𝓝[>] 0, ‖φ t‖ ≤ C * t ^ (α - 1))
    (hd : ∀ᶠ t in 𝓝[>] 0, ‖deriv φ t‖ ≤ C * t ^ (α - 2)) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Ioc 0 ε,
      t ∉ (S : Set ℝ) ∧ ‖φ t‖ ≤ C * t ^ (α - 1) ∧ ‖deriv φ t‖ ≤ C * t ^ (α - 2) := by
  have hne : ∀ s ∈ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ s := fun s _ => by
    rcases le_or_gt s 0 with hs | hs
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hs.trans_lt ht).ne'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with t (ht : t < s)
      exact ht.ne
  have hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ (S : Set ℝ) := by
    filter_upwards [(S.eventually_all).2 hne] with t ht hts
    exact ht t (Finset.mem_coe.mp hts) rfl
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hS.and (hφ.and hd))
  have hu' : (0 : ℝ) < u := hu
  refine ⟨min (u / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun t ht => ?_⟩
  have h := hsub ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The limit of the cutoff Fourier integrals, written with an integration by parts beyond the
cutoff `a`. -/
def remainderLimit (φ : ℝ → ℂ) (a x : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..a, exp (I * x * t) * φ t) +
    (-(exp (I * x * a) * φ a) / (I * x) -
      1 / (I * x) * ∫ t in Ioi a, exp (I * x * t) * deriv φ t)

/-- The integrated-by-parts tail is bounded by the inverse frequency. -/
theorem norm_tail_le (φ : ℝ → ℂ) (a x : ℝ) :
    ‖-(exp (I * x * a) * φ a) / (I * x) -
        1 / (I * x) * ∫ t in Ioi a, exp (I * x * t) * deriv φ t‖ ≤
      (‖φ a‖ + ∫ t in Ioi a, ‖deriv φ t‖) / |x| := by
  have hIx : ‖I * (x : ℂ)‖ = |x| := by simp
  have hJ : ‖∫ t in Ioi a, exp (I * x * t) * deriv φ t‖ ≤ ∫ t in Ioi a, ‖deriv φ t‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun t => by simp only [norm_mul, norm_exp_I_mul_mul, one_mul]))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_neg, norm_mul, norm_exp_I_mul_mul, one_mul, hIx, norm_mul, norm_div,
    norm_one, hIx, add_div]
  gcongr
  rw [one_div_mul_eq_div]
  gcongr

/-- Interval integrability on `[0, T]` from the bound near the origin and bounded variation. -/
theorem intervalIntegrable_of_Ioc_bound {φ : ℝ → ℂ} {S : Finset ℝ} {α C ε T : ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) (hεT : ε ≤ T)
    (hd : ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t)
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K))
    (hgood : ∀ t ∈ Ioc 0 ε, t ∉ (S : Set ℝ) ∧ ‖φ t‖ ≤ C * t ^ (α - 1)) :
    IntervalIntegrable φ volume 0 T := by
  have h0 : IntervalIntegrable φ volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).2 (integrableOn_Ioc_of_le_rpow hα0
      (fun t ht => (hd t ⟨ht.1, (hgood t ht).1⟩).continuousAt.continuousWithinAt)
      fun t ht => (hgood t ht).2)
  have h1 : IntervalIntegrable φ volume ε T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεT).2
      (integrableOn_Icc_of_boundedVariationOn hε
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (hvar ε hε))
  exact h0.trans h1


/-- Points beyond the cutoff `1 + ∑ |s|` are positive and not exceptional. -/
theorem pos_and_notMem_of_cutoff_le {S : Finset ℝ} {t : ℝ} (ht : 1 + ∑ s ∈ S, |s| ≤ t) :
    0 < t ∧ t ∉ (S : Set ℝ) := by
  have hsum : 0 ≤ ∑ s ∈ S, |s| := Finset.sum_nonneg fun s _ => abs_nonneg s
  refine ⟨by linarith, fun hts => ?_⟩
  have := Finset.single_le_sum (f := fun s => |s|) (fun s _ => abs_nonneg s)
    (Finset.mem_coe.mp hts)
  linarith [le_abs_self t]

/-- The cutoff Fourier integrals converge uniformly on `[X, ∞)` to `remainderLimit`. -/
theorem tendstoUniformlyOn_remainderLimit {φ : ℝ → ℂ} {S : Finset ℝ} {α C ε X : ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t)
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K)) (hinfty : Tendsto φ atTop (𝓝 0))
    (hgood : ∀ t ∈ Ioc 0 ε, t ∉ (S : Set ℝ) ∧ ‖φ t‖ ≤ C * t ^ (α - 1)) (hX : 0 < X) :
    TendstoUniformlyOn (fun T x : ℝ => ∫ t in (0 : ℝ)..T, exp (I * x * t) * φ t)
      (remainderLimit φ (1 + ∑ s ∈ S, |s|)) atTop (Ici X) := by
  set a := 1 + ∑ s ∈ S, |s|
  have hεa : ε ≤ a := hε1.trans (by linarith [Finset.sum_nonneg fun s (_ : s ∈ S) => abs_nonneg s])
  have hapos : 0 < a := hε.trans_le hεa
  have hdiff : ∀ t ∈ Ioi a \ (S : Set ℝ), DifferentiableAt ℝ φ t := fun t ht =>
    (hd t ⟨(pos_and_notMem_of_cutoff_le ht.1.le).1, ht.2⟩).differentiableAt
  have hcont : ContinuousOn φ (Ici a) := fun t ht =>
    (hd t ⟨(pos_and_notMem_of_cutoff_le ht).1, (pos_and_notMem_of_cutoff_le ht).2⟩
      ).continuousAt.continuousWithinAt
  have hI := integrableOn_Ioi_deriv_of_boundedVariationOn_of_differentiableAt (hvar a hapos) S
    hdiff
  have hU := tendstoUniformlyOn_integral_exp_mul_halfLine hX hcont S hdiff hI hinfty
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro δ hδ
  filter_upwards [hU δ hδ, eventually_ge_atTop a] with T hT hTa x hx
  have hφ0a := intervalIntegrable_of_Ioc_bound hα0 hε hεa hd hvar hgood
  have hφaT : IntervalIntegrable φ volume a T :=
    hφ0a.symm.trans (intervalIntegrable_of_Ioc_bound hα0 hε (hεa.trans hTa) hd hvar hgood)
  have hc : Continuous fun t : ℝ => exp (I * x * t) := by fun_prop
  rw [remainderLimit, ← intervalIntegral.integral_add_adjacent_intervals
    (hφ0a.continuousOn_mul hc.continuousOn) (hφaT.continuousOn_mul hc.continuousOn),
    dist_add_left]
  exact hT x hx

/-- The bound `C K x^(-α) + D / x` for `remainderLimit`, with `K` depending only on `α`. -/
theorem exists_norm_remainderLimit_le {φ : ℝ → ℂ} {S : Finset ℝ} {α C ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t)
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K))
    (hgood : ∀ t ∈ Ioc 0 ε,
      t ∉ (S : Set ℝ) ∧ ‖φ t‖ ≤ C * t ^ (α - 1) ∧ ‖deriv φ t‖ ≤ C * t ^ (α - 2)) :
    ∃ D, ∀ x, max 1 ε⁻¹ ≤ x → ‖remainderLimit φ (1 + ∑ s ∈ S, |s|) x‖ ≤
      C * (1 / α + 2 + 1 / (1 - α)) * x ^ (-α) + D * x⁻¹ := by
  set a := 1 + ∑ s ∈ S, |s|
  have hεa : ε ≤ a := hε1.trans (by linarith [Finset.sum_nonneg fun s (_ : s ∈ S) => abs_nonneg s])
  set M := ‖φ ε‖ + (eVariationOn φ (Ici ε)).toReal
  have hdiffε : ∀ t ∈ Ioi ε \ (S : Set ℝ), DifferentiableAt ℝ φ t := fun t ht =>
    (hd t ⟨hε.trans ht.1, ht.2⟩).differentiableAt
  have hIε := integrableOn_Ioi_deriv_of_boundedVariationOn_of_differentiableAt (hvar ε hε) S
    hdiffε
  have hiεa : IntervalIntegrable (deriv φ) volume ε a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hεa).2 (hIε.mono_set Ioc_subset_Ioi_self)
  have hφεa : IntervalIntegrable φ volume ε a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεa).2
      (integrableOn_Icc_of_boundedVariationOn hε
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (hvar ε hε))
  have hφ0ε : IntervalIntegrable φ volume 0 ε := intervalIntegrable_of_Ioc_bound hα0 hε le_rfl hd
    hvar fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.1⟩
  refine ⟨2 * M * (S.card + 1) + (∫ t in ε..a, ‖deriv φ t‖) +
    (‖φ a‖ + ∫ t in Ioi a, ‖deriv φ t‖), fun x hx => ?_⟩
  have hxε : ε⁻¹ ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx)
  have hA := norm_integral_exp_mul_le_near_zero hα0 hα1 hC hε hxε
    (fun t ht => hd t ⟨ht.1, (hgood t ht).1⟩) (fun t ht => (hgood t ht).2.1)
    (fun t ht => (hgood t ht).2.2)
  have hB := norm_integral_exp_mul_le_of_finset (M := M) hxpos.ne' hd S.card ε a hε hεa
    (Finset.card_filter_le _ _) (fun t ht => norm_le_of_boundedVariationOn (hvar ε hε) ht.1)
    hφεa hiεa
  have hG := norm_tail_le φ a x
  have hcard : (({s ∈ S | ε < s ∧ s < a}.card : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hc : Continuous fun t : ℝ => exp (I * x * t) := by fun_prop
  rw [remainderLimit, ← intervalIntegral.integral_add_adjacent_intervals
    (hφ0ε.continuousOn_mul hc.continuousOn) (hφεa.continuousOn_mul hc.continuousOn)]
  rw [abs_of_pos hxpos, div_eq_mul_inv] at hB
  rw [abs_of_pos hxpos] at hG
  have hG' := hG.trans_eq (div_eq_mul_inv (‖φ a‖ + ∫ t in Ioi a, ‖deriv φ t‖) x)
  have h2 := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 2 * M)
  have h3 := mul_le_mul_of_nonneg_right (by linarith : 2 * M * ({s ∈ S | ε < s ∧ s < a}.card + 1)
    + ∫ t in ε..a, ‖deriv φ t‖ ≤ 2 * M * (S.card + 1) + ∫ t in ε..a, ‖deriv φ t‖)
    (inv_nonneg.2 hxpos.le)
  calc _ ≤ _ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add hA hB) hG'
    _ ≤ _ := by linarith


/-- A `C¹` function on the open set `(0, ∞) \ S` has its derivative there. -/
theorem hasDerivAt_of_contDiffOn {φ : ℝ → ℂ} {S : Finset ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Ioi 0 \ (S : Set ℝ))) :
    ∀ t ∈ Ioi 0 \ (S : Set ℝ), HasDerivAt φ (deriv φ t) t := fun t ht =>
  ((hφ.differentiableOn one_ne_zero t ht).differentiableAt
    ((isOpen_Ioi.sdiff S.finite_toSet.isClosed).mem_nhds ht)).hasDerivAt

/-- A bound against `‖t ^ β‖` near `0⁺` is a bound against `t ^ β`. -/
theorem eventually_norm_le_rpow {f : ℝ → ℂ} {β c : ℝ}
    (h : ∀ᶠ t in 𝓝[>] 0, ‖f t‖ ≤ c * ‖t ^ β‖) : ∀ᶠ t in 𝓝[>] 0, ‖f t‖ ≤ c * t ^ β := by
  filter_upwards [h, self_mem_nhdsWithin] with t h (ht : 0 < t)
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg ht.le β)] at h

/-- The Big-O hypotheses near the origin give a common constant `C ≥ 0` on some `(0, ε]`. -/
theorem exists_Ioc_bound_of_isBigO {φ : ℝ → ℂ} {S : Finset ℝ} {α : ℝ}
    (hzero : φ =O[𝓝[>] 0] fun t : ℝ => t ^ (α - 1))
    (hderiv : deriv φ =O[𝓝[>] 0] fun t : ℝ => t ^ (α - 2)) :
    ∃ C, 0 ≤ C ∧ ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Ioc 0 ε,
      t ∉ (S : Set ℝ) ∧ ‖φ t‖ ≤ C * t ^ (α - 1) ∧ ‖deriv φ t‖ ≤ C * t ^ (α - 2) := by
  obtain ⟨c₀, hc₀⟩ := hzero.bound
  obtain ⟨c₁, hc₁⟩ := hderiv.bound
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖φ t‖ ≤ max c₀ c₁ * ‖t ^ (α - 1)‖ := by
    filter_upwards [hc₀] with t h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖deriv φ t‖ ≤ max c₀ c₁ * ‖t ^ (α - 2)‖ := by
    filter_upwards [hc₁] with t h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨ε, hε, hε1, hgood⟩ :=
    exists_Ioc_bound (S := S) (eventually_norm_le_rpow h0) (eventually_norm_le_rpow h1)
  refine ⟨max c₀ c₁, ?_, ε, hε, hε1, hgood⟩
  refine not_lt.mp fun hneg => ?_
  have h := (hgood ε ⟨hε, le_rfl⟩).2.1
  have : max c₀ c₁ * ε ^ (α - 1) < 0 := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hε _)
  linarith [norm_nonneg (φ ε)]

end SingularFourier

open SingularFourier

/-- A differentiated little-oh singular amplitude gives a little-oh Fourier remainder.
Olver, Chapter 3, Lemma 12.3. -/
theorem exists_fourier_remainder_isLittleO {φ : ℝ → ℂ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (singular : Finset ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Ioi 0 \ (singular : Set ℝ)))
    (hzero : φ =o[𝓝[>] 0] fun t : ℝ => t ^ (α - 1))
    (hderiv : deriv φ =o[𝓝[>] 0] fun t : ℝ => t ^ (α - 2))
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K))
    (hinfty : Tendsto φ atTop (𝓝 0)) :
    ∃ F : ℝ → ℂ,
      (∀ X : ℝ, 0 < X → TendstoUniformlyOn (fun T x : ℝ =>
        ∫ t in (0 : ℝ)..T, exp (I * x * t) * φ t) F atTop (Ici X)) ∧
      F =o[atTop] (fun x : ℝ => x ^ (-α)) := by
  have hd := hasDerivAt_of_contDiffOn hφ
  obtain ⟨C, -, ε, hε, hε1, hgood⟩ :=
    exists_Ioc_bound_of_isBigO (S := singular) hzero.isBigO hderiv.isBigO
  refine ⟨_, fun X hX => tendstoUniformlyOn_remainderLimit hα₀ hε hε1 hd hvar hinfty
    (fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.1⟩) hX, ?_⟩
  refine IsLittleO.of_bound fun c hc => ?_
  set K := 1 / α + 2 + 1 / (1 - α)
  have hKpos : 0 < K := by positivity
  set η := c / (2 * K) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨ε', hε', hε'1, hgood'⟩ := exists_Ioc_bound (S := singular)
    (eventually_norm_le_rpow (hzero.def hηpos)) (eventually_norm_le_rpow (hderiv.def hηpos))
  obtain ⟨D, hD⟩ := exists_norm_remainderLimit_le hα₀ hα₁ hηpos.le hε' hε'1 hd hvar hgood'
  have hlim : Tendsto (fun x : ℝ => max D 0 * x ^ (α - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul (max D 0)
    simpa only [neg_sub, mul_zero] using h
  filter_upwards [eventually_ge_atTop (max 1 ε'⁻¹), hlim.eventually (ge_mem_nhds (half_pos hc))]
    with x hx hx2
  have hxpos : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx)
  have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hxpos _
  have hinv : x⁻¹ = x ^ (α - 1) * x ^ (-α) := by
    rw [← Real.rpow_add hxpos, show α - 1 + -α = -1 by ring, Real.rpow_neg_one]
  have hηK : η * K = c / 2 := by rw [hη]; field_simp
  rw [Real.norm_of_nonneg hxa.le]
  calc _ ≤ η * K * x ^ (-α) + D * x⁻¹ := by simpa only [mul_assoc] using hD x hx
    _ ≤ c / 2 * x ^ (-α) + max D 0 * x ^ (α - 1) * x ^ (-α) := by
        rw [hηK, hinv, ← mul_assoc]
        gcongr
        exact le_max_left D 0
    _ ≤ c / 2 * x ^ (-α) + c / 2 * x ^ (-α) := by gcongr
    _ = c * x ^ (-α) := by ring

/-- The Big-O version of the singular Fourier remainder lemma.
Olver, Chapter 3, Lemma 12.3. -/
theorem exists_fourier_remainder_isBigO {φ : ℝ → ℂ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (singular : Finset ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Ioi 0 \ (singular : Set ℝ)))
    (hzero : φ =O[𝓝[>] 0] fun t : ℝ => t ^ (α - 1))
    (hderiv : deriv φ =O[𝓝[>] 0] fun t : ℝ => t ^ (α - 2))
    (hvar : ∀ K : ℝ, 0 < K → BoundedVariationOn φ (Ici K))
    (hinfty : Tendsto φ atTop (𝓝 0)) :
    ∃ F : ℝ → ℂ,
      (∀ X : ℝ, 0 < X → TendstoUniformlyOn (fun T x : ℝ =>
        ∫ t in (0 : ℝ)..T, exp (I * x * t) * φ t) F atTop (Ici X)) ∧
      F =O[atTop] (fun x : ℝ => x ^ (-α)) := by
  have hd := hasDerivAt_of_contDiffOn hφ
  obtain ⟨C, hC, ε, hε, hε1, hgood⟩ := exists_Ioc_bound_of_isBigO (S := singular) hzero hderiv
  refine ⟨_, fun X hX => tendstoUniformlyOn_remainderLimit hα₀ hε hε1 hd hvar hinfty
    (fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.1⟩) hX, ?_⟩
  obtain ⟨D, hD⟩ := exists_norm_remainderLimit_le hα₀ hα₁ hC hε hε1 hd hvar hgood
  refine IsBigO.of_bound (C * (1 / α + 2 + 1 / (1 - α)) + max D 0) ?_
  filter_upwards [eventually_ge_atTop (max 1 ε⁻¹)] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := one_pos.trans_le hx1
  have hinv : x⁻¹ ≤ x ^ (-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), add_mul]
  refine (hD x hx).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right (le_max_left D 0) (inv_nonneg.2 hxpos.le)).trans
    (mul_le_mul_of_nonneg_left hinv (le_max_right D 0))

/-- For `Re r ≥ 0` and `t > 0`, `‖t ^ β exp (-r t)‖ ≤ t ^ β`. -/
theorem norm_rpow_mul_exp_neg_le {r : ℂ} (hr : 0 ≤ r.re) {β t : ℝ} (ht : 0 < t) :
    ‖((t ^ β : ℝ) : ℂ) * exp (-(r * t))‖ ≤ t ^ β := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), norm_exp]
  have : (-(r * (t : ℂ))).re ≤ 0 := by
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_nonpos]
    positivity
  calc t ^ β * Real.exp (-(r * t)).re ≤ t ^ β * 1 := by
        gcongr; exact Real.exp_le_one_iff.mpr this
    _ = t ^ β := mul_one _

/-- Continuity of `t ^ β exp (-r t)` on the positive half-line. -/
theorem continuousOn_rpow_mul_exp_neg (r : ℂ) (β : ℝ) :
    ContinuousOn (fun t : ℝ => ((t ^ β : ℝ) : ℂ) * exp (-(r * t))) (Ioi 0) :=
  (continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const continuousOn_id
    fun t ht => Or.inl (ne_of_gt ht))).mul (by fun_prop)

/-- For `Re r ≥ 0` and `β < -1`, `t ^ β exp (-r t)` is integrable on `(c, ∞)`, `c > 0`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg {r : ℂ} (hr : 0 ≤ r.re) {β c : ℝ} (hβ : β < -1)
    (hc : 0 < c) : IntegrableOn (fun t : ℝ => ((t ^ β : ℝ) : ℂ) * exp (-(r * t))) (Ioi c) := by
  refine (integrableOn_Ioi_rpow_of_lt hβ hc).mono' ?_ ?_
  · exact ((continuousOn_rpow_mul_exp_neg r β).mono fun t ht => hc.trans ht).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_rpow_mul_exp_neg_le hr (hc.trans ht)

/-- For `Re r ≥ 0` and `β > -1`, `t ^ β exp (-r t)` is integrable on `[0, T]`. -/
theorem intervalIntegrable_rpow_mul_exp_neg {r : ℂ} (hr : 0 ≤ r.re) {β : ℝ} (hβ : -1 < β)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ((t ^ β : ℝ) : ℂ) * exp (-(r * t))) volume 0 T := by
  refine (intervalIntegral.intervalIntegrable_rpow' hβ).mono_fun' ?_ ?_
  · rw [uIoc_of_le hT]
    exact ((continuousOn_rpow_mul_exp_neg r β).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact norm_rpow_mul_exp_neg_le hr ht.1

/-- Integration by parts for `∫_c^T t ^ (α - 1) exp (-r t) dt`, `r ≠ 0`, `0 < c ≤ T`. -/
theorem integral_rpow_mul_exp_neg_eq_ibp {α c T : ℝ} {r : ℂ} (hr0 : r ≠ 0) (hc : 0 < c)
    (hT : c ≤ T) :
    ∫ t in c..T, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t)) =
      exp (-(r * c)) * ((c ^ (α - 1) : ℝ) : ℂ) / r -
        ((T ^ (α - 1) : ℝ) : ℂ) * exp (-(r * T)) / r +
        ((α - 1 : ℝ) : ℂ) / r * ∫ t in c..T, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t)) := by
  have hpos : ∀ t ∈ uIcc c T, 0 < t := fun t ht => by
    rw [uIcc_of_le hT] at ht; linarith [ht.1]
  have hu : ∀ t ∈ uIcc c T, HasDerivAt (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ))
      (((α - 1) * t ^ (α - 2) : ℝ) : ℂ) t := fun t ht => by
    have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (hpos t ht).ne')).ofReal_comp
    convert this using 3; ring_nf
  have hv : ∀ t ∈ uIcc c T, HasDerivAt (fun t : ℝ => -exp (-(r * t)) / r)
      (exp (-(r * t))) t := fun t _ => by
    have h1 := ((((hasDerivAt_id (t : ℂ)).const_mul r).neg.cexp).neg.div_const r).comp_ofReal
    convert h1 using 1
    · simp [id]
    · simp only [id, mul_one, Pi.neg_apply]; field_simp
  have hcont : ContinuousOn (fun t : ℝ => (((α - 1) * t ^ (α - 2) : ℝ) : ℂ)) (uIcc c T) :=
    (continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne')))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hcont.intervalIntegrable
    ((by fun_prop : Continuous fun t : ℝ => exp (-(r * t))).intervalIntegrable _ _)
  have hrhs : ∫ t in c..T, (((α - 1) * t ^ (α - 2) : ℝ) : ℂ) * (-exp (-(r * t)) / r) =
      -(((α - 1 : ℝ) : ℂ) / r * ∫ t in c..T, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring
  rw [h, hrhs]
  ring

/-- The tail form of the Gamma moment `∫_c^∞ t ^ (α - 1) exp (-r t) dt` after one integration by
parts; it is meaningful also on the imaginary axis `Re r = 0`, `r ≠ 0`. -/
@[expose] def oscillatoryGammaTail (α : ℝ) (r : ℂ) (c : ℝ) : ℂ :=
  exp (-(r * c)) * ((c ^ (α - 1) : ℝ) : ℂ) / r +
    ((α - 1 : ℝ) : ℂ) / r * ∫ t in Ioi c, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t))

/-- The defining formula of the Gamma-moment tail form. -/
theorem oscillatoryGammaTail_def (α : ℝ) (r : ℂ) (c : ℝ) : oscillatoryGammaTail α r c =
    exp (-(r * c)) * ((c ^ (α - 1) : ℝ) : ℂ) / r +
      ((α - 1 : ℝ) : ℂ) / r * ∫ t in Ioi c, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t)) := rfl

/-- For `α < 1`, `Re r ≥ 0` and `r ≠ 0`, the integrals `∫_c^T t ^ (α - 1) exp (-r t) dt`
converge to the tail form `oscillatoryGammaTail α r c`. -/
theorem tendsto_integral_rpow_mul_exp_neg_Icc {α c : ℝ} (hα1 : α < 1) {r : ℂ}
    (hr : 0 ≤ r.re) (hr0 : r ≠ 0) (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∫ t in c..T, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) atTop
      (𝓝 (oscillatoryGammaTail α r c)) := by
  have hB : Tendsto (fun T : ℝ => ((T ^ (α - 1) : ℝ) : ℂ) * exp (-(r * T)) / r) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => T ^ (α - 1) / ‖r‖) atTop (𝓝 0) := by
      simpa only [neg_neg, zero_div] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).div_const ‖r‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_div]
    exact div_le_div_of_nonneg_right (norm_rpow_mul_exp_neg_le hr hT) (norm_nonneg _)
  have hC := intervalIntegral_tendsto_integral_Ioi c
    (integrableOn_Ioi_rpow_mul_exp_neg hr (by linarith : α - 2 < -1) hc) tendsto_id
  have hlim := ((tendsto_const_nhds (x := exp (-(r * c)) * ((c ^ (α - 1) : ℝ) : ℂ) / r)).sub
    hB).add (hC.const_mul (((α - 1 : ℝ) : ℂ) / r))
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop c] with T hT
  simp only [id]
  rw [integral_rpow_mul_exp_neg_eq_ibp hr0 hc hT]

/-- The tail form from `c` is bounded by `2 c ^ (α - 1) / ‖r‖`. -/
theorem norm_oscillatoryGammaTail_le {α c : ℝ} (hα1 : α < 1) {r : ℂ} (hr : 0 ≤ r.re)
    (hr0 : r ≠ 0) (hc : 0 < c) :
    ‖oscillatoryGammaTail α r c‖ ≤ 2 * c ^ (α - 1) / ‖r‖ := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hI : ‖∫ t in Ioi c, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t))‖ ≤ c ^ (α - 1) / (1 - α) := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) hc)
      ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_rpow_mul_exp_neg_le hr (hc.trans ht)
    · rw [integral_Ioi_rpow_of_lt (by linarith) hc, show α - 2 + 1 = α - 1 by ring, neg_div,
        ← div_neg, neg_sub]
  have h1 : ‖exp (-(r * c)) * ((c ^ (α - 1) : ℝ) : ℂ) / r‖ ≤ c ^ (α - 1) / ‖r‖ := by
    rw [norm_div, mul_comm]
    exact div_le_div_of_nonneg_right (norm_rpow_mul_exp_neg_le hr hc) hr'.le
  have h2 : ‖((α - 1 : ℝ) : ℂ) / r * ∫ t in Ioi c, ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t))‖ ≤
      (1 - α) / ‖r‖ * (c ^ (α - 1) / (1 - α)) := by
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
    gcongr
  refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
  field_simp [(by linarith : (1 - α) ≠ 0)]
  ring

/-- The boundary form of the Gamma moment `∫_0^∞ t ^ (α - 1) exp (-r t) dt` after one integration
by parts on `(1, ∞)`; it is meaningful also on the imaginary axis `Re r = 0`, `r ≠ 0`. -/
@[expose] def oscillatoryGammaForm (α : ℝ) (r : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..1, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) + exp (-r) / r +
    ((α - 1 : ℝ) : ℂ) / r * ∫ t in Ioi (1 : ℝ), ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t))

/-- The defining formula of the Gamma-moment boundary form. -/
theorem oscillatoryGammaForm_def (α : ℝ) (r : ℂ) : oscillatoryGammaForm α r =
    (∫ t in (0 : ℝ)..1, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) + exp (-r) / r +
      ((α - 1 : ℝ) : ℂ) / r * ∫ t in Ioi (1 : ℝ), ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t)) :=
  rfl

/-- For `0 < α < 1`, `Re r ≥ 0` and `r ≠ 0`, the cutoff integrals `∫_0^T t ^ (α - 1) exp (-r t) dt`
converge to the boundary form `oscillatoryGammaForm α r`. -/
theorem tendsto_integral_rpow_mul_exp_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℂ}
    (hr : 0 ≤ r.re) (hr0 : r ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) atTop
      (𝓝 (oscillatoryGammaForm α r)) := by
  have hB : Tendsto (fun T : ℝ => ((T ^ (α - 1) : ℝ) : ℂ) * exp (-(r * T)) / r) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => T ^ (α - 1) / ‖r‖) atTop (𝓝 0) := by
      simpa only [neg_neg, zero_div] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).div_const ‖r‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_div]
    exact div_le_div_of_nonneg_right (norm_rpow_mul_exp_neg_le hr hT) (norm_nonneg _)
  have hC := intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_Ioi_rpow_mul_exp_neg hr (by linarith : α - 2 < -1) one_pos) tendsto_id
  have hlim := ((tendsto_const_nhds (x := (∫ t in (0 : ℝ)..1, ((t ^ (α - 1) : ℝ) : ℂ) *
    exp (-(r * t))) + exp (-r) / r)).sub hB).add (hC.const_mul (((α - 1 : ℝ) : ℂ) / r))
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h1T : IntervalIntegrable (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t)))
      volume 1 T :=
    (intervalIntegrable_rpow_mul_exp_neg hr (by linarith) hT0).mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le hT0]; exact Icc_subset_Icc_left zero_le_one)
  simp only [id]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_mul_exp_neg hr (by linarith) zero_le_one) h1T,
    integral_rpow_mul_exp_neg_eq_ibp hr0 one_pos hT, Real.one_rpow]
  simp only [ofReal_one, mul_one]
  ring

/-- The boundary form is continuous within the closed right half-plane away from zero. -/
theorem tendsto_oscillatoryGammaForm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r₀ : ℂ}
    (hr₀ : r₀ ≠ 0) :
    Tendsto (oscillatoryGammaForm α) (𝓝[{r : ℂ | 0 ≤ r.re}] r₀)
      (𝓝 (oscillatoryGammaForm α r₀)) := by
  have hcont : ∀ t : ℝ, Continuous fun r : ℂ => exp (-(r * t)) := fun t => by fun_prop
  have hself : ∀ᶠ r in 𝓝[{r : ℂ | 0 ≤ r.re}] r₀, 0 ≤ r.re := self_mem_nhdsWithin
  have h1 : Tendsto (fun r : ℂ => ∫ t in (0 : ℝ)..1, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t)))
      (𝓝[{r : ℂ | 0 ≤ r.re}] r₀)
      (𝓝 (∫ t in (0 : ℝ)..1, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r₀ * t)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => t ^ (α - 1)) ?_ ?_ (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      ?_
    · refine Eventually.of_forall fun r => ?_
      rw [uIoc_of_le zero_le_one]
      exact ((continuousOn_rpow_mul_exp_neg r _).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [hself] with r hr
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact norm_rpow_mul_exp_neg_le hr ht.1
    · exact Eventually.of_forall fun t _ =>
        tendsto_nhdsWithin_of_tendsto_nhds (((hcont t).const_mul _).tendsto r₀)
  have h3 : Tendsto (fun r : ℂ => ∫ t in Ioi (1 : ℝ), ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r * t)))
      (𝓝[{r : ℂ | 0 ≤ r.re}] r₀)
      (𝓝 (∫ t in Ioi (1 : ℝ), ((t ^ (α - 2) : ℝ) : ℂ) * exp (-(r₀ * t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => t ^ (α - 2)) ?_ ?_
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) ?_
    · exact Eventually.of_forall fun r =>
        ((continuousOn_rpow_mul_exp_neg r _).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [hself] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_rpow_mul_exp_neg_le hr (one_pos.trans ht)
    · exact Eventually.of_forall fun t =>
        tendsto_nhdsWithin_of_tendsto_nhds (((hcont t).const_mul _).tendsto r₀)
  have h2 : Tendsto (fun r : ℂ => exp (-r) / r) (𝓝[{r : ℂ | 0 ≤ r.re}] r₀)
      (𝓝 (exp (-r₀) / r₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((continuous_exp.comp continuous_neg).tendsto r₀).div
      tendsto_id hr₀)
  have h4 : Tendsto (fun r : ℂ => ((α - 1 : ℝ) : ℂ) / r) (𝓝[{r : ℂ | 0 ≤ r.re}] r₀)
      (𝓝 (((α - 1 : ℝ) : ℂ) / r₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div tendsto_id hr₀)
  exact (h1.add h2).add (h4.mul h3)

/-- In the open right half-plane the boundary form is `Γ(α) r ^ (-α)`. -/
theorem oscillatoryGammaForm_eq_Gamma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℂ}
    (hr : 0 < r.re) : oscillatoryGammaForm α r = Gamma α * r ^ (-(α : ℂ)) := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hfar : IntegrableOn (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) (Ioi 1) := by
    refine (exp_neg_integrableOn_Ioi 1 hr).mono' ?_ ?_
    · exact ((continuousOn_rpow_mul_exp_neg r _).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := one_pos.trans ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), norm_exp]
      have h1 : t ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
      have h2 : (-(r * (t : ℂ))).re = -r.re * t := by simp
      rw [h2]
      calc t ^ (α - 1) * Real.exp (-r.re * t) ≤ 1 * Real.exp (-r.re * t) := by gcongr
        _ = Real.exp (-r.re * t) := one_mul _
  have hnear : IntegrableOn (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_rpow_mul_exp_neg hr.le (by linarith) zero_le_one)
  have hint := hnear.union hfar
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hint
  have heq := tendsto_nhds_unique (tendsto_integral_rpow_mul_exp_neg hα0 hα1 hr.le hr0)
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  rw [heq, ← integral_cpow_mul_cexp_neg_mul_Ioi (by simpa using hα0) hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [ofReal_cpow (le_of_lt ht)]
  push_cast
  rfl

/-- The principal power `(-i x) ^ (-α) = exp (i π α / 2) x ^ (-α)` for `x > 0`. -/
theorem neg_I_mul_cpow_neg {α x : ℝ} (hx : 0 < x) :
    (-(I * x)) ^ (-(α : ℂ)) = exp (I * Real.pi * α / 2) * ((x ^ (-α) : ℝ) : ℂ) := by
  have hz : -(I * (x : ℂ)) = (x : ℂ) * (-I) := by ring
  have hne : -(I * (x : ℂ)) ≠ 0 := by
    rw [hz]; exact mul_ne_zero (ofReal_ne_zero.mpr hx.ne') (neg_ne_zero.mpr I_ne_zero)
  have hlog : log (-(I * (x : ℂ))) = (Real.log x : ℂ) - Real.pi / 2 * I := by
    apply Complex.ext
    · rw [log_re, hz, norm_mul, norm_neg, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hx.le]
      simp
    · rw [log_im, hz, arg_real_mul _ hx, arg_neg_I]
      simp
  rw [cpow_def_of_ne_zero hne, hlog, Real.rpow_def_of_pos hx, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- On the imaginary axis away from zero the boundary form is still `Γ(α) r ^ (-α)`: the
conditionally convergent Gamma moment, by continuity from the right half-plane. -/
theorem oscillatoryGammaForm_eq_Gamma_of_re_eq_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {r₀ : ℂ} (hre : r₀.re = 0) (hr₀ : r₀ ≠ 0) :
    oscillatoryGammaForm α r₀ = Gamma α * r₀ ^ (-(α : ℂ)) := by
  have hpath : Tendsto (fun ε : ℝ => (ε : ℂ) + r₀) (𝓝[>] 0) (𝓝 r₀) := by
    have : Tendsto (fun ε : ℝ => (ε : ℂ) + r₀) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + r₀)) :=
      ((continuous_ofReal.add continuous_const).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ((ε : ℂ) + r₀).re := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [hre] using hε
  have h1 := (tendsto_oscillatoryGammaForm hα₀ hα₁ hr₀).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hpath, hpos.mono fun ε h => h.le⟩)
  have hslit : r₀ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr fun h =>
    hr₀ (Complex.ext hre h))
  have h2 := ((continuousAt_cpow_const (b := -(α : ℂ)) hslit).tendsto.comp hpath).const_mul
    (Gamma α)
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2
    (hpos.mono fun ε h => oscillatoryGammaForm_eq_Gamma hα₀ hα₁ h)

/-- Splitting the boundary form at `c > 0`: `∫_0^c` plus the tail form from `c`. -/
theorem integral_rpow_mul_exp_neg_add_tail {α c : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {r : ℂ}
    (hr : 0 ≤ r.re) (hr0 : r ≠ 0) (hc : 0 < c) :
    (∫ t in (0 : ℝ)..c, ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t))) +
      oscillatoryGammaTail α r c = oscillatoryGammaForm α r := by
  refine tendsto_nhds_unique ?_ (tendsto_integral_rpow_mul_exp_neg hα₀ hα₁ hr hr0)
  refine (tendsto_const_nhds.add (tendsto_integral_rpow_mul_exp_neg_Icc hα₁ hr hr0 hc)).congr' ?_
  filter_upwards [eventually_ge_atTop c] with T hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hcT : IntervalIntegrable (fun t : ℝ => ((t ^ (α - 1) : ℝ) : ℂ) * exp (-(r * t)))
      volume c T :=
    (intervalIntegrable_rpow_mul_exp_neg hr (by linarith) hT0).mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le hT0]; exact Icc_subset_Icc_left hc.le)
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_mul_exp_neg hr (by linarith) hc.le) hcT

/-- The principal power `(i x) ^ (-α) = exp (-i π α / 2) x ^ (-α)` for `x > 0`. -/
theorem I_mul_cpow_neg {α x : ℝ} (hx : 0 < x) :
    (I * x) ^ (-(α : ℂ)) = exp (-(I * Real.pi * α / 2)) * ((x ^ (-α) : ℝ) : ℂ) := by
  have hz : I * (x : ℂ) = (x : ℂ) * I := by ring
  have hne : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hlog : log (I * (x : ℂ)) = (Real.log x : ℂ) + Real.pi / 2 * I := by
    apply Complex.ext
    · rw [log_re, hz, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hx.le]
      simp
    · rw [log_im, hz, arg_real_mul _ hx, arg_I]
      simp
  rw [cpow_def_of_ne_zero hne, hlog, Real.rpow_def_of_pos hx, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- The oscillatory Gamma moment, as an ordinary cutoff limit rather than a totalized
Lebesgue integral. Olver, Chapter 3, Lemma 12.1, p. 98. -/
theorem tendsto_integral_rpow_mul_exp_I {α x : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hx : 0 < x) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      exp (I * x * t) * (t ^ (α - 1) : ℝ)) atTop
        (𝓝 (exp (I * Real.pi * α / 2) * Real.Gamma α *
          ((x ^ (-α) : ℝ) : ℂ))) := by
  have hr₀ : -(I * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne'))
  have hre : (-(I * x)).re = 0 := by simp
  have hval : exp (I * Real.pi * α / 2) * Real.Gamma α * ((x ^ (-α) : ℝ) : ℂ) =
      oscillatoryGammaForm α (-(I * x)) := by
    rw [oscillatoryGammaForm_eq_Gamma_of_re_eq_zero hα₀ hα₁ hre hr₀, neg_I_mul_cpow_neg hx,
      ← Gamma_ofReal]
    ring
  rw [hval]
  refine (tendsto_integral_rpow_mul_exp_neg hα₀ hα₁ hre.ge hr₀).congr fun T => ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_comm]
  congr 2
  ring

end Asymptotics
