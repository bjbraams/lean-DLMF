/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Real Liouville–Green data on extended intervals

Positive twice continuously differentiable coefficients and continuous complex
perturbations give a positive fourth-root amplitude and an actual error-control density.
The phase is twice continuously differentiable and strictly increasing. Reflection
preserves the density and transports finite or improper reference integrals and limits.
Interval restriction preserves the amplitude and density; the phase error system reconstructs
the exact second-order equation at arbitrary complex frequency.

The normalizations follow Olver, *Asymptotics and Special Functions*, Chapter 6,
§2.1, pp. 193–196.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex Asymptotics ComplexConjugate
open scoped Topology ContDiff

namespace LiouvilleGreen.RealInterval

/-- Positive real phase data and a continuous complex perturbation on an arbitrary
finite or improper interval. Olver, Chapter 6, §2.1. -/
structure Data (a b : EReal) where
  lower_lt_upper : a < b
  coefficient : ℝ → ℝ
  perturbation : ℝ → ℂ
  phase : ℝ → ℝ
  coefficient_pos : ∀ x ∈ ODE.WeightedVolterra.interval a b, 0 < coefficient x
  contDiffOn_coefficient : ContDiffOn ℝ 2 coefficient (ODE.WeightedVolterra.interval a b)
  continuousOn_perturbation : ContinuousOn perturbation (ODE.WeightedVolterra.interval a b)
  hasDerivAt_phase : ∀ x ∈ ODE.WeightedVolterra.interval a b,
    HasDerivAt phase (Real.sqrt (coefficient x)) x

namespace Data

variable {a b : EReal}

/-- The positive fourth-root amplitude. -/
def amplitude (D : Data a b) (x : ℝ) : ℝ := D.coefficient x ^ (-(1 : ℝ) / 4)

/-- The defining amplitude normalization. -/
theorem amplitude_def (D : Data a b) (x : ℝ) :
    D.amplitude x = D.coefficient x ^ (-(1 : ℝ) / 4) := rfl

/-- The derivative of the source's error-control primitive, with the complex perturbation.
Olver, (2.01). -/
def density (D : Data a b) (x : ℝ) : ℂ :=
  (D.amplitude x * iteratedDeriv 2 D.amplitude x : ℝ) -
    D.perturbation x / Real.sqrt (D.coefficient x)

/-- The defining error density. -/
theorem density_def (D : Data a b) (x : ℝ) :
    D.density x = (D.amplitude x * iteratedDeriv 2 D.amplitude x : ℝ) -
      D.perturbation x / Real.sqrt (D.coefficient x) := rfl

/-- The finite part of the unoriented segment from an extended reference to `x`. -/
def referenceSegment (_D : Data a b) (c : EReal) (x : ℝ) : Set ℝ :=
  {t | t ∈ ODE.WeightedVolterra.interval a b ∧
    min c (x : EReal) ≤ (t : EReal) ∧ (t : EReal) ≤ max c (x : EReal)}

/-- Membership in an endpoint-to-point integration segment. -/
theorem mem_referenceSegment_iff (D : Data a b) (c : EReal) (x t : ℝ) :
    t ∈ D.referenceSegment c x ↔ t ∈ ODE.WeightedVolterra.interval a b ∧
      min c (x : EReal) ≤ (t : EReal) ∧ (t : EReal) ≤ max c (x : EReal) := Iff.rfl

/-- The actual total variation from the selected reference. -/
def variation (D : Data a b) (c : EReal) (x : ℝ) : ℝ :=
  ∫ t : ℝ in D.referenceSegment c x, ‖D.density t‖

/-- The defining absolute-density integral. -/
theorem variation_def (D : Data a b) (c : EReal) (x : ℝ) :
    D.variation c x = ∫ t : ℝ in D.referenceSegment c x, ‖D.density t‖ := rfl

/-- The actual one-sided approach to an endpoint, or the two-sided approach to an
interior reference. -/
def approach (_D : Data a b) (c : EReal) : Filter ℝ :=
  comap (fun x : ℝ => (x : EReal)) (𝓝 c) ⊓ 𝓟 (ODE.WeightedVolterra.interval a b)

/-- The defining reference approach filter. -/
theorem approach_def (D : Data a b) (c : EReal) :
    D.approach c = comap (fun x : ℝ => (x : EReal)) (𝓝 c) ⊓
      𝓟 (ODE.WeightedVolterra.interval a b) := rfl

end Data
end LiouvilleGreen.RealInterval

namespace LiouvilleGreen.RealInterval.Data
/-- The positive fourth-root amplitude has the coefficient's twice continuous regularity. -/
theorem contDiffOn_amplitude {a b : EReal} (D : Data a b) :
    ContDiffOn ℝ 2 D.amplitude (ODE.WeightedVolterra.interval a b) := by
  have heq : D.amplitude = fun x => D.coefficient x ^ (-(1 : ℝ) / 4) :=
    funext fun x => D.amplitude_def x
  rw [heq]
  exact D.contDiffOn_coefficient.rpow_const_of_ne fun x hx => (D.coefficient_pos x hx).ne'

/-- The derivative of the amplitude is continuously differentiable on the parameter interval. -/
theorem contDiffOn_deriv_amplitude {a b : EReal} (D : Data a b) :
    ContDiffOn ℝ 1 (deriv D.amplitude) (ODE.WeightedVolterra.interval a b) := by
  have ha := D.contDiffOn_amplitude
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen (ODE.WeightedVolterra.isOpen_interval a b)] at ha
  exact ha.2.2

/-- The complexified amplitude has derivative the complexified `deriv D.amplitude`. -/
theorem hasDerivAt_ofReal_amplitude {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun x => (D.amplitude x : ℂ)) ((deriv D.amplitude x : ℝ) : ℂ) x :=
  ((D.contDiffOn_amplitude.contDiffAt
    ((ODE.WeightedVolterra.isOpen_interval a b).mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp

/-- The complexified `deriv D.amplitude` has derivative the complexified second derivative. -/
theorem hasDerivAt_ofReal_deriv_amplitude {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun x => ((deriv D.amplitude x : ℝ) : ℂ))
      ((deriv (deriv D.amplitude) x : ℝ) : ℂ) x :=
  ((D.contDiffOn_deriv_amplitude.contDiffAt
    ((ODE.WeightedVolterra.isOpen_interval a b).mem_nhds hx)).differentiableAt
      (by norm_num)).hasDerivAt.ofReal_comp

/-- The Liouville phase is twice continuously differentiable on the parameter interval. -/
theorem contDiffOn_phase {a b : EReal} (D : Data a b) :
    ContDiffOn ℝ 2 D.phase (ODE.WeightedVolterra.interval a b) := by
  have hopen := ODE.WeightedVolterra.isOpen_interval a b
  have hroot : ContDiffOn ℝ 2 (fun x => Real.sqrt (D.coefficient x))
      (ODE.WeightedVolterra.interval a b) :=
    D.contDiffOn_coefficient.sqrt fun x hx => (D.coefficient_pos x hx).ne'
  have hderiv : EqOn (deriv D.phase) (fun x => Real.sqrt (D.coefficient x))
      (ODE.WeightedVolterra.interval a b) := fun x hx => (D.hasDerivAt_phase x hx).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  exact ⟨fun x hx => (D.hasDerivAt_phase x hx).differentiableAt.differentiableWithinAt,
    by simp, (hroot.of_le (by norm_num)).congr fun x hx => hderiv hx⟩

/-- The error-control density is continuous, including complex continuous perturbations. -/
theorem continuousOn_density {a b : EReal} (D : Data a b) :
    ContinuousOn D.density (ODE.WeightedVolterra.interval a b) := by
  have hopen := ODE.WeightedVolterra.isOpen_interval a b
  have hA := D.contDiffOn_amplitude
  have hA2 : ContinuousOn (iteratedDeriv 2 D.amplitude) (ODE.WeightedVolterra.interval a b) :=
    (hA.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hopen.uniqueDiffOn).congr
      fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm
  have hc := D.contDiffOn_coefficient.continuousOn
  have hs : ContinuousOn (fun x => Real.sqrt (D.coefficient x))
      (ODE.WeightedVolterra.interval a b) := Real.continuous_sqrt.comp_continuousOn hc
  have heq : D.density = fun x => ((D.amplitude x * iteratedDeriv 2 D.amplitude x : ℝ) : ℂ) -
      D.perturbation x / (Real.sqrt (D.coefficient x) : ℂ) :=
    funext fun x => D.density_def x
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn (hA.continuousOn.mul hA2)).sub
    (D.continuousOn_perturbation.div
      (Complex.continuous_ofReal.comp_continuousOn hs)
      (fun x hx => Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (D.coefficient_pos x hx)).ne'))

/-- Squaring the amplitude gives the reciprocal positive phase derivative. -/
theorem amplitude_sq {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    D.amplitude x ^ 2 = (Real.sqrt (D.coefficient x))⁻¹ := by
  rw [D.amplitude_def, ← Real.rpow_natCast, ← Real.rpow_mul (D.coefficient_pos x hx).le,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (D.coefficient_pos x hx).le]
  norm_num

/-- The fourth amplitude power is the reciprocal leading coefficient. -/
theorem amplitude_pow_four {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    D.amplitude x ^ 4 = (D.coefficient x)⁻¹ := by
  rw [D.amplitude_def, ← Real.rpow_natCast, ← Real.rpow_mul (D.coefficient_pos x hx).le]
  norm_num [Real.rpow_neg_one]
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The positive fourth-root amplitude never vanishes inside the interval. -/
theorem amplitude_pos {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) : 0 < D.amplitude x := by
  rw [D.amplitude_def]
  exact Real.rpow_pos_of_pos (D.coefficient_pos x hx) _

/-- The positive Liouville phase is strictly increasing on the extended-endpoint interval. -/
theorem strictMonoOn_phase {a b : EReal} (D : Data a b) :
    StrictMonoOn D.phase (ODE.WeightedVolterra.interval a b) := by
  have hconv : Convex ℝ (ODE.WeightedVolterra.interval a b) :=
    (ordConnected_Ioo.preimage_mono
      (fun x y (h : x ≤ y) => EReal.coe_le_coe_iff.mpr h)).convex
  apply strictMonoOn_of_deriv_pos hconv D.contDiffOn_phase.continuousOn
  intro x hx
  rw [(D.hasDerivAt_phase x (interior_subset hx)).deriv]
  exact Real.sqrt_pos.mpr (D.coefficient_pos x (interior_subset hx))

/-- At an interior terminal point, the left reference segment is precisely the initial
extended-endpoint integration segment. -/
theorem referenceSegment_left {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    D.referenceSegment a x = ODE.WeightedVolterra.initialSegment a x := by
  ext s
  rw [D.mem_referenceSegment_iff, min_eq_left hx.1.le, max_eq_right hx.1.le,
    ODE.WeightedVolterra.mem_initialSegment_iff]
  constructor
  · intro hs
    exact ⟨hs.1.1, EReal.coe_le_coe_iff.mp hs.2.2⟩
  · intro hs
    exact ⟨ODE.WeightedVolterra.initialSegment_subset_interval hx hs,
      hs.1.le, EReal.coe_le_coe_iff.mpr hs.2⟩

/-- The complexified phase derivative is the positive square root of the real coefficient. -/
theorem hasDerivAt_ofReal_phase {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    HasDerivAt (fun t => (D.phase t : ℂ)) (Real.sqrt (D.coefficient x) : ℂ) x :=
  (D.hasDerivAt_phase x hx).ofReal_comp
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Reflection of real Liouville–Green data preserves the positive phase derivative and
reverses both finite or infinite endpoints. -/
def reflection {a b : EReal} (D : Data a b) : Data (-b) (-a) where
  lower_lt_upper := EReal.neg_lt_neg_iff.mpr D.lower_lt_upper
  coefficient := fun x => D.coefficient (-x)
  perturbation := fun x => D.perturbation (-x)
  phase := fun x => -D.phase (-x)
  coefficient_pos := fun x hx => D.coefficient_pos (-x)
    (ODE.WeightedVolterra.mem_interval_neg_iff.mp hx)
  contDiffOn_coefficient := D.contDiffOn_coefficient.comp contDiff_neg.contDiffOn
    (fun _ hx => ODE.WeightedVolterra.mem_interval_neg_iff.mp hx)
  continuousOn_perturbation := D.continuousOn_perturbation.comp continuous_neg.continuousOn
    (fun _ hx => ODE.WeightedVolterra.mem_interval_neg_iff.mp hx)
  hasDerivAt_phase := fun x hx => by
    have h := ((D.hasDerivAt_phase (-x)
      (ODE.WeightedVolterra.mem_interval_neg_iff.mp hx)).comp x (hasDerivAt_neg x)).neg
    simpa only [Function.comp_def, Pi.neg_def, mul_neg, mul_one, neg_neg] using h

/-- The reflected coefficient, perturbation and normalized phase. -/
theorem reflection_def {a b : EReal} (D : Data a b) :
    D.reflection.coefficient = (fun x => D.coefficient (-x)) ∧
      D.reflection.perturbation = (fun x => D.perturbation (-x)) ∧
      D.reflection.phase = (fun x => -D.phase (-x)) := ⟨rfl, rfl, rfl⟩

/-- The positive amplitude is preserved under reflection of the parameter. -/
theorem amplitude_reflection {a b : EReal} (D : Data a b) :
    D.reflection.amplitude = fun x => D.amplitude (-x) := rfl

/-- The actual error-control density is invariant under reflection of the parameter. -/
theorem density_reflection {a b : EReal} (D : Data a b) (x : ℝ) :
    D.reflection.density x = D.density (-x) := by
  obtain ⟨hc, hg, _⟩ := D.reflection_def
  rw [D.reflection.density_def, D.density_def, D.amplitude_reflection, hc, hg,
    iteratedDeriv_comp_neg]
  norm_num

/-- Reflection carries every endpoint reference segment to its original unoriented segment. -/
theorem referenceSegment_reflection {a b : EReal} (D : Data a b) (c : EReal) (x : ℝ) :
    D.reflection.referenceSegment (-c) (-x) =
      (fun t : ℝ => -t) ⁻¹' D.referenceSegment c x := by
  ext t
  rw [D.reflection.mem_referenceSegment_iff, mem_preimage, D.mem_referenceSegment_iff,
    ODE.WeightedVolterra.mem_interval_neg_iff, EReal.coe_neg, EReal.coe_neg,
    EReal.min_neg_neg, EReal.max_neg_neg]
  constructor
  · intro h
    exact ⟨h.1, by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h.2.2,
      by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h.2.1⟩
  · intro h
    exact ⟨h.1, by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h.2.2,
      by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h.2.1⟩
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Reflection preserves integrability of the actual error density on every reference segment. -/
theorem integrableOn_density_reflection_iff {a b : EReal} (D : Data a b) (c : EReal) (x : ℝ) :
    IntegrableOn D.reflection.density (D.reflection.referenceSegment (-c) (-x)) ↔
      IntegrableOn D.density (D.referenceSegment c x) := by
  have hd : D.reflection.density = fun t => D.density (-t) := funext D.density_reflection
  rw [hd, D.referenceSegment_reflection]
  exact MeasurePreserving.integrableOn_comp_preimage
    (f := D.density) (s := D.referenceSegment c x)
    (Measure.measurePreserving_neg volume) (Homeomorph.neg ℝ).measurableEmbedding

/-- Reflection preserves the actual total error variation. -/
theorem variation_reflection {a b : EReal} (D : Data a b) (c : EReal) (x : ℝ) :
    D.reflection.variation (-c) (-x) = D.variation c x := by
  have hd : D.reflection.density = fun t => D.density (-t) := funext D.density_reflection
  rw [D.reflection.variation_def, D.variation_def, D.referenceSegment_reflection, hd]
  exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun t => ‖D.density t‖) (D.referenceSegment c x)

/-- Negating the parameter carries every original reference-approach filter to the
corresponding reflected filter, including finite and infinite endpoints. -/
theorem tendsto_neg_approach {a b : EReal} (D : Data a b) (c : EReal) :
    Tendsto (fun x : ℝ => -x) (D.approach c) (D.reflection.approach (-c)) := by
  rw [D.approach_def, D.reflection.approach_def]
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have hcoe : Tendsto (fun x : ℝ => (x : EReal))
        (comap (fun x : ℝ => (x : EReal)) (𝓝 c) ⊓ 𝓟 (ODE.WeightedVolterra.interval a b))
        (𝓝 c) := tendsto_comap.mono_left inf_le_left
    have hneg := (continuous_neg : Continuous (fun x : EReal => -x)).tendsto c |>.comp hcoe
    simpa only [Function.comp_def, EReal.coe_neg] using hneg
  · apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun x hx => ODE.WeightedVolterra.mem_interval_neg_iff.mpr
      (by simpa only [neg_neg] using hx)
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- The reciprocal amplitude square is the positive phase derivative. -/
theorem inv_amplitude_sq {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    ((D.amplitude x : ℂ) ^ 2)⁻¹ = (Real.sqrt (D.coefficient x) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, D.amplitude_sq hx, inv_inv]

/-- The source error density in amplitude form, retaining the complex perturbation. -/
theorem density_eq_amplitude {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    D.density x = (D.amplitude x : ℂ) * ((deriv (deriv D.amplitude) x : ℝ) : ℂ) -
      D.perturbation x * (D.amplitude x : ℂ) ^ 2 := by
  rw [D.density_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Complex.ofReal_mul, div_eq_mul_inv]
  rw [← D.inv_amplitude_sq hx, inv_inv]

/-- The reciprocal fourth amplitude power is the leading differential-equation coefficient. -/
theorem inv_amplitude_pow_four {a b : EReal} (D : Data a b) {x : ℝ}
    (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    ((D.amplitude x : ℂ) ^ 4)⁻¹ = (D.coefficient x : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, D.amplitude_pow_four hx, inv_inv]
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- Restricting the parameter interval leaves the coefficient, perturbation and
normalized phase unchanged. -/
def restrict {a b c d : EReal} (D : Data a b) (hcd : c < d)
    (hsub : ODE.WeightedVolterra.interval c d ⊆ ODE.WeightedVolterra.interval a b) :
    Data c d where
  lower_lt_upper := hcd
  coefficient := D.coefficient
  perturbation := D.perturbation
  phase := D.phase
  coefficient_pos := fun x hx => D.coefficient_pos x (hsub hx)
  contDiffOn_coefficient := D.contDiffOn_coefficient.mono hsub
  continuousOn_perturbation := D.continuousOn_perturbation.mono hsub
  hasDerivAt_phase := fun x hx => D.hasDerivAt_phase x (hsub hx)

/-- The coefficient, perturbation, phase, amplitude and density are preserved by restriction. -/
theorem restrict_def {a b c d : EReal} (D : Data a b) (hcd : c < d)
    (hsub : ODE.WeightedVolterra.interval c d ⊆ ODE.WeightedVolterra.interval a b) :
    let R := D.restrict hcd hsub
    R.coefficient = D.coefficient ∧ R.perturbation = D.perturbation ∧
      R.phase = D.phase ∧ R.amplitude = D.amplitude ∧ R.density = D.density :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At an interior real reference the right restricted segment differs from the original
reference segment by its single left endpoint. -/
theorem referenceSegment_restrict_right {a b : EReal} (D : Data a b) {c x : ℝ}
    (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hx : x ∈ ODE.WeightedVolterra.interval c b) :
    let hsub : ODE.WeightedVolterra.interval c b ⊆ ODE.WeightedVolterra.interval a b :=
      fun t ht => (show t ∈ ODE.WeightedVolterra.interval a b from
        ⟨hc.1.trans ht.1, ht.2⟩)
    (D.restrict hc.2 hsub).referenceSegment c x = D.referenceSegment c x \ {c} := by
  let R := D.restrict hc.2 (fun t ht => (show t ∈ ODE.WeightedVolterra.interval a b from
        ⟨hc.1.trans ht.1, ht.2⟩))
  change R.referenceSegment c x = D.referenceSegment c x \ {c}
  rw [R.referenceSegment_left hx]
  ext t
  simp only [ODE.WeightedVolterra.mem_initialSegment_iff, D.mem_referenceSegment_iff,
    Set.mem_sdiff, mem_singleton_iff, min_eq_left hx.1.le, max_eq_right hx.1.le,
    EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
  constructor
  · intro ht
    exact ⟨⟨⟨hc.1.trans (EReal.coe_lt_coe_iff.mpr ht.1),
      (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hx.2⟩, ht.1.le, ht.2⟩, ht.1.ne'⟩
  · intro ht
    exact ⟨lt_of_le_of_ne ht.1.2.1 (Ne.symm ht.2), ht.1.2.2⟩
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- At a finite reference the extended-coordinate approach is the ordinary relative
neighborhood filter on the real parameter interval. -/
theorem approach_coe {a b : EReal} (D : Data a b) (c : ℝ) :
    D.approach c = 𝓝[ODE.WeightedVolterra.interval a b] c := by
  rw [D.approach_def, ← EReal.isEmbedding_coe.nhds_eq_comap]
  rfl

/-- The right restricted reference filter is the ordinary right-sided neighborhood filter. -/
theorem approach_restrict_right {a b : EReal} (D : Data a b) {c : ℝ}
    (hc : c ∈ ODE.WeightedVolterra.interval a b) :
    let hsub : ODE.WeightedVolterra.interval c b ⊆ ODE.WeightedVolterra.interval a b :=
      fun t ht => (show t ∈ ODE.WeightedVolterra.interval a b from
        ⟨hc.1.trans ht.1, ht.2⟩)
    (D.restrict hc.2 hsub).approach c = 𝓝[>] c := by
  dsimp only
  rw [approach_coe]
  have heq : ODE.WeightedVolterra.interval c b =
      ODE.WeightedVolterra.interval a b ∩ Ioi c := by
    ext t
    simp only [ODE.WeightedVolterra.mem_interval_iff, mem_inter_iff, mem_Ioi]
    constructor
    · intro ht
      exact ⟨⟨hc.1.trans ht.1, ht.2⟩, EReal.coe_lt_coe_iff.mp ht.1⟩
    · intro ht
      exact ⟨EReal.coe_lt_coe_iff.mpr ht.2, ht.1.2⟩
  rw [heq]
  exact nhdsWithin_inter_of_mem
    (mem_nhdsWithin_of_mem_nhds ((ODE.WeightedVolterra.isOpen_interval a b).mem_nhds hc))

/-- Removing the finite reference endpoint does not change the error variation. -/
theorem variation_restrict_right {a b : EReal} (D : Data a b) {c x : ℝ}
    (hc : c ∈ ODE.WeightedVolterra.interval a b)
    (hx : x ∈ ODE.WeightedVolterra.interval c b) :
    let hsub : ODE.WeightedVolterra.interval c b ⊆ ODE.WeightedVolterra.interval a b :=
      fun t ht => (show t ∈ ODE.WeightedVolterra.interval a b from
        ⟨hc.1.trans ht.1, ht.2⟩)
    (D.restrict hc.2 hsub).variation c x = D.variation c x := by
  dsimp only
  rw [variation_def, D.variation_def, D.referenceSegment_restrict_right hc hx]
  exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton c))
end LiouvilleGreen.RealInterval.Data

namespace LiouvilleGreen.RealInterval.Data
/-- A phase-normalized error system gives the exact second derivative of the corresponding
Liouville–Green approximation at arbitrary complex frequency, including zero. -/
theorem iteratedDeriv_two_approximation {a b : EReal} (D : Data a b) {κ : ℂ}
    {ε η : ℝ → ℂ}
    (hεd : ∀ ⦃x⦄, x ∈ ODE.WeightedVolterra.interval a b →
      HasDerivAt ε ((Real.sqrt (D.coefficient x) : ℂ) * η x) x)
    (hηd : ∀ ⦃x⦄, x ∈ ODE.WeightedVolterra.interval a b →
      HasDerivAt η (-D.density x * (1 + ε x) -
        2 * κ * (Real.sqrt (D.coefficient x) : ℂ) * η x) x)
    {x : ℝ} (hx : x ∈ ODE.WeightedVolterra.interval a b) :
    iteratedDeriv 2
      (fun t => (D.amplitude t : ℂ) * exp (κ * D.phase t) * (1 + ε t)) x =
        (κ ^ 2 * (D.coefficient x : ℂ) + D.perturbation x) *
          ((D.amplitude x : ℂ) * exp (κ * D.phase x) * (1 + ε x)) := by
  let S := ODE.WeightedVolterra.interval a b
  let A := fun x => (D.amplitude x : ℂ)
  let A' := fun x => ((deriv D.amplitude x : ℝ) : ℂ)
  let A'' := fun x => ((deriv (deriv D.amplitude) x : ℝ) : ℂ)
  let E := fun x => exp (κ * (D.phase x : ℂ))
  let w := fun x => A x * E x * (1 + ε x)
  let w' := fun x => E x * ((A' x + κ * (A x)⁻¹) * (1 + ε x) + (A x)⁻¹ * η x)
  have hopen : IsOpen S := ODE.WeightedVolterra.isOpen_interval a b
  have hAd (x : ℝ) (hx : x ∈ S) : HasDerivAt A (A' x) x := D.hasDerivAt_ofReal_amplitude hx
  have hAdd (x : ℝ) (hx : x ∈ S) : HasDerivAt A' (A'' x) x :=
    D.hasDerivAt_ofReal_deriv_amplitude hx
  have hAn (x : ℝ) (hx : x ∈ S) : A x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.amplitude_pos hx).ne'
  have hEd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt E (κ * (A x ^ 2)⁻¹ * E x) x := by
    have hd := ((D.hasDerivAt_ofReal_phase hx).const_mul κ).cexp
    apply hd.congr_deriv
    rw [← D.inv_amplitude_sq hx]
    dsimp only [E, A]
    ring
  have hεA (x : ℝ) (hx : x ∈ S) : HasDerivAt ε ((A x ^ 2)⁻¹ * η x) x := by
    have hd := hεd hx
    rw [← D.inv_amplitude_sq hx] at hd
    exact hd
  have hηA (x : ℝ) (hx : x ∈ S) : HasDerivAt η
      (-(A x * A'' x - D.perturbation x * A x ^ 2) * (1 + ε x) -
        2 * κ * (A x ^ 2)⁻¹ * η x) x := by
    have hd := hηd hx
    rw [← D.inv_amplitude_sq hx, D.density_eq_amplitude hx] at hd
    exact hd
  have hwd (x : ℝ) (hx : x ∈ S) : HasDerivAt w (w' x) x := by
    apply (((hAd x hx).mul (hEd x hx)).mul ((hεA x hx).const_add 1)).congr_deriv
    have ha := hAn x hx
    dsimp only [w']
    simp only [Pi.mul_apply]
    field_simp [ha]
  have hwdd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt w' ((κ ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x) x := by
    have ha := hAn x hx
    apply ((hEd x hx).mul
      ((((hAdd x hx).add (((hAd x hx).inv ha).const_mul κ)).mul
        ((hεA x hx).const_add 1)).add (((hAd x hx).inv ha).mul (hηA x hx)))).congr_deriv
    dsimp only [w]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    field_simp [ha]
    ring
  have heq : deriv w =ᶠ[𝓝 x] w' := by
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact (hwd t ht).deriv
  have hd : deriv (deriv w) x =
      (κ ^ 2 * (A x ^ 4)⁻¹ + D.perturbation x) * w x :=
    heq.deriv_eq.trans (hwdd x hx).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hd, D.inv_amplitude_pow_four hx]
end LiouvilleGreen.RealInterval.Data
