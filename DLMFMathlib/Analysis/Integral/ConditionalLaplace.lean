/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Integral.LaplaceDomain
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay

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

private theorem IsImproperLaplacePrimitive.exists_norm_le_of_tendsto
    {q : ℝ → ℂ} {z₀ : ℂ} {S : Finset ℝ} {P₀ : ℝ → ℂ} {L₀ : ℂ}
    (hP₀ : IsImproperLaplacePrimitive q z₀ S P₀) (hL₀ : Tendsto P₀ atTop (𝓝 L₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ici (0 : ℝ), ‖P₀ t‖ ≤ C := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (hL₀.norm.eventually (gt_mem_nhds (show ‖L₀‖ < ‖L₀‖ + 1 by linarith)))
  have hb := isCompact_Icc.image_of_continuousOn
    (hP₀.continuousOn.mono (Icc_subset_Ici_self : Icc 0 (max 0 A) ⊆ Ici 0))
  obtain ⟨B, hB⟩ := hb.isBounded.exists_norm_le
  let C := max B (‖L₀‖ + 1)
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro t ht
  by_cases htA : t ≤ max 0 A
  · exact (hB (P₀ t) ⟨t, ⟨ht, htA⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hA t ((le_max_right 0 A).trans (_root_.lt_of_not_ge htA).le)).le.trans
      (le_max_right _ _)

private theorem exists_improperLaplace_of_re_lt_explicit {q : ℝ → ℂ} {z₀ z : ℂ} {S : Finset ℝ}
    {P₀ : ℝ → ℂ} {L₀ : ℂ} (hP₀ : IsImproperLaplacePrimitive q z₀ S P₀)
    (hL₀ : Tendsto P₀ atTop (𝓝 L₀)) (hz : z₀.re < z.re) :
    ∃ P : ℝ → ℂ, IsImproperLaplacePrimitive q z S P ∧
      Tendsto P atTop (𝓝 ((z - z₀) * ∫ t in Ioi (0 : ℝ),
        exp (-(z - z₀) * t) * P₀ (max 0 t))) := by
  let d := z - z₀
  have hd : 0 < d.re := sub_pos.mpr hz
  have hdneg : (-d).re < 0 := by simp only [neg_re]; linarith
  let E (t : ℝ) := P₀ (max 0 t)
  have hE : Continuous E := hP₀.continuousOn.comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  obtain ⟨C, _, hC⟩ := hP₀.exists_norm_le_of_tendsto hL₀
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
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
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

/-- Olver, Chapter 4, Theorem 3.1, p. 112: convergence at one complex damping
parameter implies ordinary convergence throughout the open half-plane to its right. -/
theorem exists_improperLaplace_of_re_lt {q : ℝ → ℂ} {z₀ z : ℂ} {S : Finset ℝ}
    {P₀ : ℝ → ℂ} {L₀ : ℂ} (hP₀ : IsImproperLaplacePrimitive q z₀ S P₀)
    (hL₀ : Tendsto P₀ atTop (𝓝 L₀)) (hz : z₀.re < z.re) :
    ∃ P : ℝ → ℂ, ∃ L : ℂ, IsImproperLaplacePrimitive q z S P ∧
      Tendsto P atTop (𝓝 L) := by
  obtain ⟨P, hP, hL⟩ := exists_improperLaplace_of_re_lt_explicit hP₀ hL₀ hz
  exact ⟨P, _, hP, hL⟩

/-- A convergent Laplace primitive bounds every limit in the half-plane to its right.
The bound uses the distance to the initial damping parameter and the difference
of their real parts. -/
theorem exists_norm_limit_le_div_of_isImproperLaplacePrimitive {q : ℝ → ℂ} {z₀ : ℂ} {S : Finset ℝ}
    {P₀ : ℝ → ℂ} {L₀ : ℂ} (hP₀ : IsImproperLaplacePrimitive q z₀ S P₀)
    (hL₀ : Tendsto P₀ atTop (𝓝 L₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ℂ}, z₀.re < z.re → ∀ {P : ℝ → ℂ} {L : ℂ},
      IsImproperLaplacePrimitive q z S P → Tendsto P atTop (𝓝 L) →
      ‖L‖ ≤ C * ‖z - z₀‖ / (z.re - z₀.re) := by
  let E (t : ℝ) := P₀ (max 0 t)
  obtain ⟨C, hC, hB⟩ := hP₀.exists_norm_le_of_tendsto hL₀
  have hE (t : ℝ) : ‖E t‖ ≤ C := hB _ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro z hz P L hP hL
  let d := z - z₀
  have hd : 0 < d.re := sub_pos.mpr hz
  obtain ⟨F, hF, hF'⟩ := exists_improperLaplace_of_re_lt_explicit hP₀ hL₀ hz
  have he : F =ᶠ[atTop] P := (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hF.eqOn hP ht
  have hLeq := tendsto_nhds_unique hL (hF'.congr' he)
  rw [hLeq, norm_mul]
  change ‖d‖ * ‖∫ t in Ioi (0 : ℝ), exp (-d * t) * E t‖ ≤ C * ‖d‖ / d.re
  have hI : ‖∫ t in Ioi (0 : ℝ), exp (-d * t) * E t‖ ≤ C / d.re := by
    have H := (integrableOn_exp_mul_Ioi (show -d.re < 0 by linarith) 0).mul_const C
    have h := norm_integral_le_of_norm_le H (f := fun t : ℝ => exp (-d * t) * E t) ?_
    · have hJ : (∫ t in Ioi (0 : ℝ), Real.exp (-d.re * t)) = 1 / d.re := by
        rw [integral_exp_mul_Ioi (show -d.re < 0 by linarith)]
        simp
      rw [integral_mul_const, hJ] at h
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact Eventually.of_forall fun t _ => by
        rw [norm_mul, norm_exp, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero,
          sub_zero]
        exact mul_le_mul_of_nonneg_left (hE t) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring)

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

/-- For positive real damping the example amplitude `e^t sin(e^t)` has a convergent ordinary
improper Laplace integral, by one integration by parts. -/
theorem exists_improperLaplace_exp_mul_sin_exp_of_pos {x : ℝ} (hx : 0 < x) :
    ∃ P : ℝ → ℂ, ∃ L : ℂ,
      IsImproperLaplacePrimitive (fun t => (Real.exp t * Real.sin (Real.exp t) : ℝ))
        x ∅ P ∧ Tendsto P atTop (𝓝 L) := by
  set g : ℝ → ℝ := fun u => Real.exp (-x * u) * Real.cos (Real.exp u)
  have hg : Continuous g := by fun_prop
  set R : ℝ → ℝ := fun t =>
    -(Real.exp (-x * t) * Real.cos (Real.exp t)) + Real.cos 1 - x * ∫ u in (0 : ℝ)..t, g u
  have hR : ∀ t, HasDerivAt R (Real.exp (-x * t) * (Real.exp t * Real.sin (Real.exp t))) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-x * t)) (Real.exp (-x * t) * (-x * 1)) t :=
      ((hasDerivAt_id t).const_mul (-x)).exp
    have h2 : HasDerivAt (fun t => Real.cos (Real.exp t))
        (-Real.sin (Real.exp t) * Real.exp t) t := (Real.hasDerivAt_exp t).cos
    have h3 := hg.integral_hasStrictDerivAt 0 t |>.hasDerivAt
    have h := (((h1.mul h2).neg).add_const (Real.cos 1)).sub (h3.const_mul x)
    refine h.congr_deriv ?_
    simp only [g]
    ring
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hx) hg.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    simp only [g, norm_mul, Real.norm_eq_abs, Real.abs_exp, neg_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  refine ⟨fun t => (R t : ℂ), ((Real.cos 1 - x * ∫ u in Ioi 0, g u : ℝ) : ℂ),
    ⟨?_, ?_, fun t _ _ => ?_⟩, ?_⟩
  · exact (continuous_ofReal.comp
      (continuous_iff_continuousAt.2 fun t => (hR t).continuousAt)).continuousOn
  · simp [R]
  · refine ((hR t).ofReal_comp).congr_deriv ?_
    push_cast
    rfl
  · refine (continuous_ofReal.tendsto _).comp ?_
    have hexp : Tendsto (fun t => Real.exp (-x * t) * Real.cos (Real.exp t)) atTop (𝓝 0) := by
      have he : Tendsto (fun t => Real.exp (-x * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      refine squeeze_zero_norm (fun t => ?_) he
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hint := intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id
    simpa [R] using ((hexp.neg.add_const (Real.cos 1)).sub (hint.const_mul x))

/-- A strict distinction between the two Laplace abscissae: for
`q(t)=exp(t) sin(exp(t))`, ordinary convergence begins at real damping `x>0`,
whereas absolute convergence requires `x>1`. This exemplifies Olver, Chapter 4,
§3's distinction between the two abscissae. -/
theorem improperLaplace_exp_mul_sin_exp_iff (x : ℝ) :
    (∃ P : ℝ → ℂ, ∃ L : ℂ,
      IsImproperLaplacePrimitive (fun t => (Real.exp t * Real.sin (Real.exp t) : ℝ))
        x ∅ P ∧ Tendsto P atTop (𝓝 L)) ↔ 0 < x := by
  refine ⟨fun ⟨P, L, hP, hL⟩ => ?_, exists_improperLaplace_exp_mul_sin_exp_of_pos⟩
  by_contra hx
  push Not at hx
  have two_le : ∀ {k : ℕ}, 0 < k →
      2 ≤ ∫ t in Real.log (2 * Real.pi * k)..Real.log (2 * Real.pi * k + Real.pi),
        Real.exp (-x * t) * (Real.exp t * Real.sin (Real.exp t)) := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have ha : 0 < 2 * Real.pi * k := mul_pos (by positivity) hk'
    have hb : 0 < 2 * Real.pi * k + Real.pi := by linarith [Real.pi_pos]
    have hab : Real.log (2 * Real.pi * k) ≤ Real.log (2 * Real.pi * k + Real.pi) :=
      Real.log_le_log ha (by linarith [Real.pi_pos])
    have hF : ∀ t ∈ uIcc (Real.log (2 * Real.pi * k)) (Real.log (2 * Real.pi * k + Real.pi)),
        HasDerivAt (fun t => -Real.cos (Real.exp t)) (Real.exp t * Real.sin (Real.exp t)) t := by
      intro t _
      have := ((Real.hasDerivAt_exp t).cos).neg
      refine this.congr_deriv ?_
      ring
    have hmono := intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous fun t => Real.exp t * Real.sin (Real.exp t)).intervalIntegrable
        (μ := MeasureTheory.volume) _ _)
      ((by fun_prop : Continuous fun t =>
        Real.exp (-x * t) * (Real.exp t * Real.sin (Real.exp t))).intervalIntegrable
        (μ := MeasureTheory.volume) _ _)
      (fun t ht => ?_)
    · refine le_trans (le_of_eq ?_) hmono
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun t => Real.exp t * Real.sin (Real.exp t)).intervalIntegrable
          _ _), Real.exp_log ha, Real.exp_log hb]
      have h1 : Real.cos (2 * Real.pi * k) = 1 := by
        rw [show 2 * Real.pi * (k : ℝ) = (k : ℕ) * (2 * Real.pi) by ring]
        exact Real.cos_nat_mul_two_pi k
      have h2 : Real.cos (2 * Real.pi * k + Real.pi) = -1 := by
        rw [Real.cos_add_pi, h1]
      rw [h1, h2]; norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have ht0 : 0 ≤ t := (Real.log_nonneg (by nlinarith [Real.two_le_pi])).trans ht.1
      have hs : 0 ≤ Real.sin (Real.exp t) := by
        have e1 : 2 * Real.pi * k ≤ Real.exp t := by
          simpa [Real.exp_log ha] using Real.exp_le_exp.2 ht.1
        have e2 : Real.exp t ≤ 2 * Real.pi * k + Real.pi := by
          simpa [Real.exp_log hb] using Real.exp_le_exp.2 ht.2
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 e1) (by linarith)
        rwa [show Real.exp t - 2 * Real.pi * k = Real.exp t - (k : ℕ) * (2 * Real.pi) by ring,
          Real.sin_sub_nat_mul_two_pi] at this
      have he : 1 ≤ Real.exp (-x * t) := Real.one_le_exp (by nlinarith)
      have hp : 0 ≤ Real.exp t * Real.sin (Real.exp t) := mul_nonneg (Real.exp_pos _).le hs
      nlinarith
  set a : ℕ → ℝ := fun k => Real.log (2 * Real.pi * k)
  set b : ℕ → ℝ := fun k => Real.log (2 * Real.pi * k + Real.pi)
  have hlin : Tendsto (fun k : ℕ => 2 * Real.pi * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have ha : Tendsto a atTop atTop := Real.tendsto_log_atTop.comp hlin
  have hb : Tendsto b atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ hlin)
  have hdiff : Tendsto (fun k => P (b k) - P (a k)) atTop (𝓝 0) := by
    simpa using (hL.comp hb).sub (hL.comp ha)
  have hge : ∀ k : ℕ, 0 < k → 2 ≤ ‖P (b k) - P (a k)‖ := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have ha0 : 0 < a k := Real.log_pos (by nlinarith [Real.two_le_pi, (by exact_mod_cast hk :
      (1 : ℝ) ≤ k)])
    have hab : a k ≤ b k := Real.log_le_log (by positivity) (by linarith [Real.pi_pos])
    have hcont : Continuous fun t : ℝ => exp (-(x : ℂ) * t) *
        ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ) := by fun_prop
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hP.hasDerivAt (ha0.trans_le (by rw [uIcc_of_le hab] at ht; exact ht.1))
        (Finset.notMem_empty t)) (hcont.intervalIntegrable _ _)]
    have hreal : (fun t : ℝ => exp (-(x : ℂ) * t) *
        ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ)) = fun t =>
          ((Real.exp (-x * t) * (Real.exp t * Real.sin (Real.exp t)) : ℝ) : ℂ) := by
      funext t; push_cast; rfl
    rw [hreal, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact (two_le hk).trans (le_abs_self _)
  obtain ⟨k, hk⟩ := ((hdiff.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 2))).and
    (eventually_gt_atTop 0)).exists
  exact absurd (hge k hk.2) (not_le.2 hk.1)

/-- Absolute convergence in the example distinguishing the two abscissae,
Olver, Chapter 4, §3. -/
theorem integrableOn_exp_mul_sin_exp_iff (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * t) *
      (Real.exp t * Real.sin (Real.exp t))) (Ioi 0) ↔ 1 < x := by
  set f : ℝ → ℝ := fun t => Real.exp (-x * t) * (Real.exp t * Real.sin (Real.exp t))
  have hfc : Continuous f := by fun_prop
  have hf : ∀ t, f t = Real.exp ((1 - x) * t) * Real.sin (Real.exp t) := fun t => by
    simp only [f]; rw [← mul_assoc, ← Real.exp_add]; ring_nf
  constructor
  swap
  · intro hx
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < x - 1))
      hfc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [hf, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans ?_
    exact le_of_eq (congrArg Real.exp (by ring))
  intro hi
  by_contra hx
  push Not at hx
  set M := ∫ t in Ioi (0 : ℝ), ‖f t‖
  set H : ℝ → ℝ := fun t => t / 2 - Real.exp (-t) * Real.sin (2 * Real.exp t) / 4 +
    Real.exp (-t) / 4
  have hH : ∀ t, HasDerivAt H (1 / 2 + Real.exp (-t) * Real.sin (2 * Real.exp t) / 4 -
      Real.cos (2 * Real.exp t) / 2 - Real.exp (-t) / 4) t := by
    intro t
    have e1 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have e2 : HasDerivAt (fun t => Real.sin (2 * Real.exp t))
        (Real.cos (2 * Real.exp t) * (2 * Real.exp t)) t :=
      ((Real.hasDerivAt_exp t).const_mul 2).sin
    have h := (((hasDerivAt_id t).div_const 2).sub ((e1.mul e2).div_const 4)).add
      (e1.div_const 4)
    refine h.congr_deriv ?_
    rw [show Real.exp (-t) * (Real.cos (2 * Real.exp t) * (2 * Real.exp t)) =
      2 * Real.cos (2 * Real.exp t) * (Real.exp (-t) * Real.exp t) by ring, ← Real.exp_add]
    simp only [neg_add_cancel, Real.exp_zero]
    ring
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  set T : ℝ := 2 * M + 4
  have hT : 0 ≤ T := by linarith [hM0]
  have hcH : Continuous fun t : ℝ => 1 / 2 + Real.exp (-t) * Real.sin (2 * Real.exp t) / 4 -
      Real.cos (2 * Real.exp t) / 2 - Real.exp (-t) / 4 := by fun_prop
  have hA : H T - H 0 ≤ ∫ t in (0 : ℝ)..T, ‖f t‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t)
      (hcH.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hT (hcH.intervalIntegrable _ _)
      (hfc.norm.intervalIntegrable _ _) fun t ht => ?_
    have hc2 : Real.cos (2 * Real.exp t) = 1 - 2 * Real.sin (Real.exp t) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have hs1 := Real.sin_le_one (2 * Real.exp t)
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have hge : Real.sin (Real.exp t) ^ 2 ≤ ‖f t‖ := by
      rw [hf, norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs]
      have h1 : 1 ≤ Real.exp ((1 - x) * t) := Real.one_le_exp (by nlinarith [ht.1])
      have h2 : Real.sin (Real.exp t) ^ 2 ≤ |Real.sin (Real.exp t)| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.sin (Real.exp t)), Real.abs_sin_le_one (Real.exp t)]
      nlinarith [abs_nonneg (Real.sin (Real.exp t))]
    rw [hc2]
    nlinarith
  have hB : ∫ t in (0 : ℝ)..T, ‖f t‖ ≤ M := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ Ioc_subset_Ioi_self)
  have hC : T / 2 - 1 / 2 ≤ H T - H 0 := by
    simp only [H, neg_zero, Real.exp_zero, mul_one]
    have hp := mul_nonneg (Real.exp_pos (-T)).le
      (sub_nonneg.2 (Real.sin_le_one (2 * Real.exp T)))
    have hs2 := Real.neg_one_le_sin 2
    nlinarith
  linarith

end MeasureTheory
