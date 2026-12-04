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
  sorry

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
  sorry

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
