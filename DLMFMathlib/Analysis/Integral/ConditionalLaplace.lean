/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Integral.LaplaceDomain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Conditional convergence of Laplace integrals

Olver, *Asymptotics and Special Functions*, Chapter 4, Theorem 3.1, p. 112.
A continuous normalized primitive specifies the ordinary improper integral across
finitely many exceptional points. This distinguishes convergence from Bochner
integrability and retains separate abscissae of convergence and absolute convergence.
Mathlib's countable-exception fundamental theorem gives uniqueness. Integration by parts
against a convergent normalized primitive gives the right-half-plane extension, with
Mathlib's exact exponential integrability controlling its new absolutely convergent kernel.
-/

@[expose] public section

open Filter Set Complex
open scoped Topology

noncomputable section

namespace MeasureTheory

/-- A normalized primitive of `exp(-zt)q(t)` on the positive half-line, with
ordinary removable limiting values at the finitely many exceptional points `S`.
Olver, Chapter 4, §3, p. 112. Its limit at infinity, when it exists, is the
ordinary improper Laplace integral, including conditional convergence. -/
def IsImproperLaplacePrimitive (q : ℝ → ℂ) (z : ℂ) (S : Finset ℝ) (P : ℝ → ℂ) : Prop :=
  ContinuousOn P (Ici 0) ∧ P 0 = 0 ∧
    ∀ t : ℝ, 0 < t → t ∉ S → HasDerivAt P (exp (-z * t) * q t) t

/-- The defining conditions for a normalized improper Laplace primitive,
Olver, Chapter 4, §3. -/
theorem isImproperLaplacePrimitive_iff (q : ℝ → ℂ) (z : ℂ) (S : Finset ℝ) (P : ℝ → ℂ) :
    IsImproperLaplacePrimitive q z S P ↔ ContinuousOn P (Ici 0) ∧ P 0 = 0 ∧
      ∀ t : ℝ, 0 < t → t ∉ S → HasDerivAt P (exp (-z * t) * q t) t := Iff.rfl

/-- Introduction of the normalized improper primitive, Olver, Chapter 4, §3. -/
theorem IsImproperLaplacePrimitive.mk {q : ℝ → ℂ} {z : ℂ} {S : Finset ℝ} {P : ℝ → ℂ}
    (hP : ContinuousOn P (Ici 0)) (hzero : P 0 = 0)
    (hderiv : ∀ t : ℝ, 0 < t → t ∉ S → HasDerivAt P (exp (-z * t) * q t) t) :
    IsImproperLaplacePrimitive q z S P := ⟨hP, hzero, hderiv⟩

/-- A normalized improper primitive is continuous at all limiting improper
points, Olver, Chapter 4, §3. -/
theorem IsImproperLaplacePrimitive.continuousOn {q : ℝ → ℂ} {z : ℂ}
    {S : Finset ℝ} {P : ℝ → ℂ} (hP : IsImproperLaplacePrimitive q z S P) :
    ContinuousOn P (Ici 0) := hP.1

/-- The normalized primitive has the damped amplitude as derivative away from
the exceptional points, Olver, Chapter 4, §3. -/
theorem IsImproperLaplacePrimitive.hasDerivAt {q : ℝ → ℂ} {z : ℂ}
    {S : Finset ℝ} {P : ℝ → ℂ} (hP : IsImproperLaplacePrimitive q z S P)
    {t : ℝ} (ht : 0 < t) (htS : t ∉ S) : HasDerivAt P (exp (-z * t) * q t) t :=
  hP.2.2 t ht htS

/-- Absolute convergence gives a normalized improper primitive with the same integral
value when the amplitude is continuous away from the finite exceptional set. -/
theorem exists_improperLaplace_of_integrableOn {q : ℝ → ℂ} {z : ℂ} {S : Finset ℝ}
    (hq : ∀ t : ℝ, 0 < t → t ∉ S → ContinuousAt q t)
    (hi : IntegrableOn (fun t : ℝ => exp (-z * t) * q t) (Ioi 0)) :
    ∃ P : ℝ → ℂ, IsImproperLaplacePrimitive q z S P ∧
      Tendsto P atTop (𝓝 (∫ t in Ioi (0 : ℝ), exp (-z * t) * q t)) := by
  let F (t : ℝ) := exp (-z * t) * q t
  let G := (Ioi (0 : ℝ)).indicator F
  have hiG : Integrable G := hi.integrable_indicator measurableSet_Ioi
  let P (t : ℝ) := ∫ u in (0 : ℝ)..t, G u
  refine ⟨P, ⟨(hiG.continuous_primitive 0).continuousOn, ?_, ?_⟩, ?_⟩
  · simp only [P, intervalIntegral.integral_same]
  · intro t ht htS
    have he : G =ᶠ[𝓝 t] F := (eventually_gt_nhds ht).mono fun u hu => by
      simp only [G, indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
    have hF : ContinuousAt F t := by
      exact (by fun_prop : ContinuousAt (fun u : ℝ => exp (-z * u)) t).mul (hq t ht htS)
    have hG : ContinuousAt G t := hF.congr_of_eventuallyEq he
    have hD := intervalIntegral.integral_hasDerivAt_right (a := 0) hiG.intervalIntegrable
      hiG.aestronglyMeasurable.stronglyMeasurableAtFilter hG
    exact hD.congr_deriv (by simp only [G, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), F])
  · have hI := intervalIntegral_tendsto_integral_Ioi 0 hiG.integrableOn tendsto_id
    have he : (∫ t in Ioi (0 : ℝ), G t) = ∫ t in Ioi (0 : ℝ), F t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [G, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    rw [he] at hI
    exact hI

/-- Normalized primitives agree, so their convergent improper integrals are
independent of the primitive choice. Olver, Chapter 4, §3. -/
theorem IsImproperLaplacePrimitive.eqOn {q : ℝ → ℂ} {z : ℂ} {S : Finset ℝ}
    {P Q : ℝ → ℂ} (hP : IsImproperLaplacePrimitive q z S P)
    (hQ : IsImproperLaplacePrimitive q z S Q) : EqOn P Q (Ici 0) := by
  intro t ht
  have h := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun u => P u - Q u) (fun _ => (0 : ℂ)) ht S.finite_toSet.countable
    ((hP.continuousOn.sub hQ.continuousOn).mono Icc_subset_Ici_self) ?_
    intervalIntegrable_const
  · simp only [intervalIntegral.integral_zero, hP.2.1, hQ.2.1, sub_self, sub_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro u hu
    have hd := (hP.hasDerivAt hu.1.1 hu.2).sub (hQ.hasDerivAt hu.1.1 hu.2)
    simpa only [Pi.sub_def, sub_self] using hd

/-- Olver, Chapter 4, Theorem 3.1, p. 112: convergence at one complex damping
parameter implies ordinary convergence throughout the open half-plane to its right. -/
theorem exists_improperLaplace_of_re_lt {q : ℝ → ℂ} {z₀ z : ℂ} {S : Finset ℝ}
    {P₀ : ℝ → ℂ} {L₀ : ℂ} (hP₀ : IsImproperLaplacePrimitive q z₀ S P₀)
    (hL₀ : Tendsto P₀ atTop (𝓝 L₀)) (hz : z₀.re < z.re) :
    ∃ P : ℝ → ℂ, ∃ L : ℂ, IsImproperLaplacePrimitive q z S P ∧
      Tendsto P atTop (𝓝 L) := by
  let d := z - z₀
  have hd : 0 < d.re := sub_pos.mpr hz
  have hdneg : (-d).re < 0 := by simp only [neg_re]; linarith
  let E (t : ℝ) := P₀ (max 0 t)
  have hE : Continuous E := hP₀.continuousOn.comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hbound : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖P₀ t‖ ≤ C := by
    have htail : ∀ᶠ t in atTop, ‖P₀ t‖ < ‖L₀‖ + 1 :=
      hL₀.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨A, hA⟩ := eventually_atTop.mp htail
    have hc := isCompact_Icc.image_of_continuousOn
      (hP₀.continuousOn.mono (Icc_subset_Ici_self : Icc 0 (max 0 A) ⊆ Ici 0))
    obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
    refine ⟨max B (‖L₀‖ + 1), fun t ht => ?_⟩
    by_cases hta : t ≤ max 0 A
    · exact (hB (P₀ t) ⟨t, ⟨ht, hta⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hA t ((le_max_right 0 A).trans (_root_.lt_of_not_ge hta).le)).le.trans
        (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound
  let W (t : ℝ) := exp (-d * t) * E t
  have hW : Continuous W := by fun_prop
  have hiW : IntegrableOn W (Ioi 0) := by
    refine ((integrableOn_exp_mul_complex_Ioi hdneg 0).norm.mul_const C).mono'
      hW.aestronglyMeasurable ?_
    filter_upwards [] with t
    dsimp only [W]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (le_max_left 0 t)) (norm_nonneg _)
  have hJ : Continuous fun t : ℝ => ∫ u in (0 : ℝ)..t, W u :=
    intervalIntegral.continuous_primitive (fun a b => hW.intervalIntegrable a b) 0
  let P (t : ℝ) := exp (-d * t) * E t + d * ∫ u in (0 : ℝ)..t, W u
  refine ⟨P, d * ∫ u in Ioi (0 : ℝ), W u, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((by fun_prop : Continuous fun t : ℝ => exp (-d * t) * E t).add
      (hJ.const_mul d)).continuousOn
  · simp [P, E, hP₀.2.1]
  · intro t ht htS
    have heE : E =ᶠ[𝓝 t] P₀ := (eventually_gt_nhds ht).mono fun u hu => by
      simp only [E, max_eq_right hu.le]
    have hEd : HasDerivAt E (exp (-z₀ * t) * q t) t :=
      (hP₀.hasDerivAt ht htS).congr_of_eventuallyEq heE
    have hExp : HasDerivAt (fun u : ℝ => exp (-d * u)) (exp (-d * t) * -d) t := by
      simpa only [id_eq, ofReal_one, mul_one] using
        ((hasDerivAt_id t).ofReal_comp.const_mul (-d)).cexp
    have hI := (hW.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul d
    apply ((hExp.mul hEd).add hI).congr_deriv
    have he : exp (-d * t) * exp (-z₀ * t) = exp (-z * t) := by
      rw [← exp_add]
      congr 1
      dsimp only [d]
      ring
    dsimp only [W]
    calc
      _ = (exp (-d * t) * exp (-z₀ * t)) * q t := by ring
      _ = _ := by rw [he]
  · have hExp : Tendsto (fun t : ℝ => exp (-d * t)) atTop (𝓝 0) := by
      have hr : Tendsto (fun t : ℝ => (-d).re * t) atTop atBot :=
        tendsto_const_nhds.neg_mul_atTop hdneg tendsto_id
      simpa [Complex.tendsto_exp_nhds_zero_iff] using hr
    have hEinfty : Tendsto E atTop (𝓝 L₀) := hL₀.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp only [E, max_eq_right ht])
    have hI := (intervalIntegral_tendsto_integral_Ioi 0 hiW tendsto_id).const_mul d
    simpa only [P, id_eq, zero_mul, zero_add] using (hExp.mul hEinfty).add hI

/-- Olver, Chapter 4, §3: the extended-real abscissa of ordinary, potentially
conditional, Laplace convergence for a finite exceptional set. -/
def laplaceConvergenceAbscissa (q : ℝ → ℂ) (S : Finset ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ∃ P : ℝ → ℂ, ∃ L : ℂ,
    IsImproperLaplacePrimitive q x S P ∧ Tendsto P atTop (𝓝 L)})

/-- The infimum formula for the conditional convergence abscissa,
Olver, Chapter 4, §3. -/
theorem laplaceConvergenceAbscissa_def (q : ℝ → ℂ) (S : Finset ℝ) :
    laplaceConvergenceAbscissa q S =
      sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ∃ P : ℝ → ℂ, ∃ L : ℂ,
        IsImproperLaplacePrimitive q x S P ∧ Tendsto P atTop (𝓝 L)}) := rfl

/-- Olver, Chapter 4, §3: ordinary convergence occurs strictly to the right of
its abscissa, including when that abscissa is negative infinity. -/
theorem exists_improperLaplace_of_abscissa_lt {q : ℝ → ℂ} {S : Finset ℝ} {z : ℂ}
    (hz : laplaceConvergenceAbscissa q S < (z.re : EReal)) :
    ∃ P : ℝ → ℂ, ∃ L : ℂ, IsImproperLaplacePrimitive q z S P ∧
      Tendsto P atTop (𝓝 L) := by
  obtain ⟨a, ha, haz⟩ := sInf_lt_iff.mp hz
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨P, L, hP, hL⟩ := hx
  exact exists_improperLaplace_of_re_lt hP hL (by simpa using haz)

/-- Olver, Chapter 4, §3: the abscissa of conditional convergence is no larger
than the absolute-convergence abscissa. Continuity is required only off the finite
exceptional set. -/
theorem laplaceConvergenceAbscissa_le_laplaceAbscissa {q : ℝ → ℂ} {S : Finset ℝ}
    (hq : ∀ t : ℝ, 0 < t → t ∉ S → ContinuousAt q t) :
    laplaceConvergenceAbscissa q S ≤ laplaceAbscissa q := by
  apply le_sInf
  rintro a ⟨x, hx, rfl⟩
  have hiabs : IntegrableOn (fun t : ℝ => (Real.exp (-x * t) : ℂ) * q t) (Ioi 0) := hx
  have hi : IntegrableOn (fun t : ℝ => exp (-((x : ℂ)) * t) * q t) (Ioi 0) := by
    simpa only [← ofReal_neg, ← ofReal_mul, ← ofReal_exp] using hiabs
  obtain ⟨P, hP, hL⟩ := exists_improperLaplace_of_integrableOn hq hi
  apply sInf_le
  exact ⟨x, ⟨P, _, hP, hL⟩, rfl⟩

/-- A strict distinction between the two Laplace abscissae: for
`q(t)=exp(t) sin(exp(t))`, ordinary convergence begins at real damping `x>0`,
whereas absolute convergence requires `x>1`. This exemplifies Olver, Chapter 4,
§3's distinction between the two abscissae. -/
theorem improperLaplace_exp_mul_sin_exp_iff (x : ℝ) :
    (∃ P : ℝ → ℂ, ∃ L : ℂ,
      IsImproperLaplacePrimitive (fun t => (Real.exp t * Real.sin (Real.exp t) : ℝ))
        x ∅ P ∧ Tendsto P atTop (𝓝 L)) ↔ 0 < x := by
  sorry

/-- Absolute convergence in the example distinguishing the two abscissae,
Olver, Chapter 4, §3. -/
theorem integrableOn_exp_mul_sin_exp_iff (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * t) *
      (Real.exp t * Real.sin (Real.exp t))) (Ioi 0) ↔ 1 < x := by
  sorry

end MeasureTheory
