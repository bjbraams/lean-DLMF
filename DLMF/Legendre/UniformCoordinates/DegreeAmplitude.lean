/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.UniformCoordinates.TurningPointMaps
public import DLMF.AsymptoticApproximations.ODE.Basic
public import DLMF.ParabolicCylinder.Basic.EquationAndPhaseData
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import DLMF.Legendre.UniformCoordinates.CylinderCrossing
import DLMF.Bessel.Elementary
import TauCeti.Analysis.SpecialFunctions.Artanh
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import DLMF.Bessel.Basic.Equation
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The degree amplitude and the Bessel envelope

The inverse degree coordinate, its amplitude, the Bessel and cylinder envelopes, and the
cylinder coordinate `ζ` of the uniform Legendre expansions of DLMF §14.15.

## Main definitions

* `legendreDegreeAmplitude`: the removable turning-point amplitude of the degree coordinate.
* `legendreBesselEnvelope`: the exact Bessel envelopes of DLMF 2.8.33–2.8.34, used in §14.15.
* `legendreCylinderZeta`: the variable `ζ` of DLMF 14.15.27–14.15.29, 14.15.31.

## Main results

* `legendreDegreeY_spec`: the degree-coordinate relation and uniqueness.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

open DLMF.Bessel DLMF.Confluent

/-- DLMF 14.15.21–14.15.22: for `0 ≤ α < 1` and `x ≥ 0`, `legendreDegreeY α x` satisfies
`LegendreYRelation α x` and is its unique solution. -/
@[dlmf 14.15.E21, dlmf 14.15.E22]
theorem legendreDegreeY_spec {α x : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hx : 0 ≤ x) :
    LegendreYRelation α x (legendreDegreeY α x) ∧ ∀ y : ℝ, LegendreYRelation α x y →
        y=legendreDegreeY α x := by
  obtain ⟨hex, huniq⟩ := DegreeCoordinate.existsUnique hα hα1 hx
  have hs := Classical.epsilon_spec hex
  exact ⟨hs, fun y hy => huniq y _ hy hs⟩

/-- The degree coordinate `Y = legendreDegreeY α` of DLMF 14.15(iv) is strictly decreasing on
`[0, ∞)`, for `0 ≤ α < 1`. -/
private lemma DegreeCoordinate.strictAntiOn {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    StrictAntiOn (legendreDegreeY α) (Ici 0) := by
  set a := α
  set Y := legendreDegreeY a with hYdef
  have hc0 := DegreeCoordinate.turningPoint_pos hα1 hα
  have hc1 := DegreeCoordinate.turningPoint_le_one a
  have hrel : ∀ x, 0 ≤ x → LegendreYRelation a x (Y x) := fun x hx =>
    (legendreDegreeY_spec hα hα1 hx).1
  have hY1 : Y 1 = 0 := (DegreeCoordinate.relation_one a _).1 (hrel 1 zero_le_one)
  -- region 1
  have r1 : ∀ x, 0 ≤ x → x ≠ 1 → x ≤ Real.sqrt (1 - a^2) →
      a^2 ≤ Y x ∧ DegreeCoordinate.lhsLeft a (Real.sqrt (Y x - a^2)) =
          DegreeCoordinate.rhsLeft a x := fun x hx h1 h0 =>
    (DegreeCoordinate.relation_left h1 h0).1 (hrel x hx)
  have r1' : ∀ x, 0 ≤ x → x < Real.sqrt (1 - a^2) → a^2 < Y x := by
    intro x hx h0
    have h1 : x ≠ 1 := by intro h; linarith
    obtain ⟨hy, he⟩ := r1 x hx h1 h0.le
    have hR : 0 < DegreeCoordinate.rhsLeft a x := by
      rw [← DegreeCoordinate.rhsLeft_turningPoint hα hα1]
      exact DegreeCoordinate.rhsLeft_strictAntiOn hα hα1 ⟨hx, h0.le⟩ ⟨hc0.le, le_rfl⟩ h0
    rcases hy.lt_or_eq with h | h
    · exact h
    · rw [← h, sub_self, Real.sqrt_zero, DegreeCoordinate.lhsLeft_zero] at he; linarith
  -- region 2
  have r2 : ∀ x, Real.sqrt (1 - a^2) < x → x < 1 →
      0 < Y x ∧ Y x < a^2 ∧ DegreeCoordinate.lhsRight a (Real.sqrt (a^2 - Y x)) =
          DegreeCoordinate.rhsRight a x := by
    intro x h0 h1
    have hx : 0 ≤ x := hc0.le.trans h0.le
    obtain ⟨hy, hp, -, he⟩ := (DegreeCoordinate.relation_right h1.ne (not_le.2 h0)).1 (hrel x hx)
    have ha0 : 0 < a := by
      rcases hα.eq_or_lt with h | h
      · exfalso; rw [← h] at h0; simp at h0; linarith
      · exact h
    refine ⟨hp h1, lt_of_le_of_ne hy fun h => ?_, he⟩
    rw [h, sub_self, Real.sqrt_zero, DegreeCoordinate.lhsRight_zero] at he
    linarith [DegreeCoordinate.rhsRight_neg ha0 hα1 h0 h1]
  -- region 3
  have r3 : ∀ x, 1 < x → Y x < 0 ∧ DegreeCoordinate.lhsRight a (Real.sqrt (a^2 - Y x)) =
      DegreeCoordinate.rhsRight a x := by
    intro x h1
    have h0 : ¬ x ≤ Real.sqrt (1 - a^2) := fun h => by linarith
    obtain ⟨-, -, hn, he⟩ :=
        (DegreeCoordinate.relation_right (ne_of_gt h1) h0).1 (hrel x (by linarith))
    exact ⟨hn h1, he⟩
  have hsr : ∀ y, y < 0 → Real.sqrt (a^2 - y) ∈ Ioi a := by
    intro y hy
    show a < Real.sqrt (a^2 - y)
    calc a = Real.sqrt (a^2) := (Real.sqrt_sq hα).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  -- `Y ≥ 0` on `[0, 1]`
  have hnn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ Y x := by
    intro x hx h1
    rcases h1.lt_or_eq with h1 | h1
    · by_cases h0 : x ≤ Real.sqrt (1 - a^2)
      · exact (sq_nonneg a).trans (r1 x hx h1.ne h0).1
      · exact (r2 x (not_le.1 h0) h1).1.le
    · rw [h1, hY1]
  intro x₁ hx₁ x₂ hx₂ h12
  have hx₁ : 0 ≤ x₁ := hx₁
  have hx₂ : 0 ≤ x₂ := hx₂
  by_cases hA : x₂ ≤ Real.sqrt (1 - a^2) ∧ x₂ ≠ 1
  · obtain ⟨hA0, hA1⟩ := hA
    have hB0 : x₁ ≤ Real.sqrt (1 - a^2) := by linarith
    have hB1 : x₁ ≠ 1 := by intro h; linarith
    obtain ⟨hy₁, he₁⟩ := r1 x₁ hx₁ hB1 hB0
    obtain ⟨hy₂, he₂⟩ := r1 x₂ hx₂ hA1 hA0
    have hR := DegreeCoordinate.rhsLeft_strictAntiOn hα hα1 ⟨hx₁, hB0⟩ ⟨hx₂, hA0⟩ h12
    rw [← he₁, ← he₂] at hR
    have := (DegreeCoordinate.lhsLeft_strictMonoOn hα).lt_iff_lt (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      |>.1 hR
    rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
    linarith
  rcases lt_trichotomy x₂ 1 with h2 | h2 | h2
  · have h20 : Real.sqrt (1 - a^2) < x₂ := by
      by_contra h; exact hA ⟨not_lt.1 h, h2.ne⟩
    obtain ⟨-, hy₂, he₂⟩ := r2 x₂ h20 h2
    by_cases h10 : x₁ ≤ Real.sqrt (1 - a^2)
    · exact lt_of_lt_of_le hy₂ (r1 x₁ hx₁ (by intro h; linarith) h10).1
    · obtain ⟨hp₁, hy₁, he₁⟩ := r2 x₁ (not_le.1 h10) (by linarith)
      have ha0 : 0 < a := by
        rcases hα.eq_or_lt with h | h
        · exfalso; rw [← h] at h20; simp at h20; linarith
        · exact h
      have hR := DegreeCoordinate.rhsRight_strictAntiOn ha0 hα1 ⟨(not_le.1 h10).le, by linarith⟩
        ⟨h20.le, h2⟩ h12
      rw [← he₁, ← he₂] at hR
      have hI : ∀ y, 0 < y → y < a^2 → Real.sqrt (a^2 - y) ∈ Ico 0 a := by
        intro y hy hya
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sqrt_lt' ha0]; linarith
      have := (DegreeCoordinate.lhsRight_strictAntiOn ha0).lt_iff_gt (hI _ (r2 x₂ h20 h2).1 hy₂)
        (hI _ hp₁ hy₁) |>.1 hR
      rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
      linarith
  · subst h2
    rw [hY1]
    by_cases h10 : x₁ ≤ Real.sqrt (1 - a^2)
    · rcases h10.lt_or_eq with h | h
      · exact lt_of_le_of_lt (sq_nonneg a) (r1' x₁ hx₁ h)
      · have ha0 : 0 < a := by
          rcases hα.eq_or_lt with h' | h'
          · exfalso; rw [← h'] at h; simp at h; linarith
          · exact h'
        exact lt_of_lt_of_le (by positivity) (r1 x₁ hx₁ (by intro h; linarith) h10).1
    · exact (r2 x₁ (not_le.1 h10) h12).1
  · obtain ⟨hn₂, he₂⟩ := r3 x₂ h2
    rcases le_or_gt x₁ 1 with h1 | h1
    · exact lt_of_lt_of_le hn₂ (hnn x₁ hx₁ h1)
    · obtain ⟨hn₁, he₁⟩ := r3 x₁ h1
      have hR := DegreeCoordinate.rhsRight_strictMonoOn hα hα1 h1 h2 h12
      rw [← he₁, ← he₂] at hR
      have := (DegreeCoordinate.lhsRight_strictMonoOn hα).lt_iff_lt (hsr _ hn₁) (hsr _ hn₂) |>.1 hR
      rw [Real.sqrt_lt_sqrt_iff (by linarith [sq_nonneg a])] at this
      linarith

/-- Mapping and endpoint properties in DLMF 14.15(iv). -/
theorem monotone_legendreDegreeY {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    StrictAntiOn (legendreDegreeY α) (Ici 0) ∧ legendreDegreeY α (Real.sqrt (1-α^2))=α^2 ∧
        legendreDegreeY α 1=0 ∧ Tendsto (legendreDegreeY α) atTop atBot := by
  set a := α
  set Y := legendreDegreeY a with hYdef
  have hc0 := DegreeCoordinate.turningPoint_pos hα1 hα
  have hc1 := DegreeCoordinate.turningPoint_le_one a
  have hrel : ∀ x, 0 ≤ x → LegendreYRelation a x (Y x) := fun x hx =>
    (legendreDegreeY_spec hα hα1 hx).1
  have hY1 : Y 1 = 0 := (DegreeCoordinate.relation_one a _).1 (hrel 1 zero_le_one)
  -- region 1
  have r1 : ∀ x, 0 ≤ x → x ≠ 1 → x ≤ Real.sqrt (1 - a^2) →
      a^2 ≤ Y x ∧ DegreeCoordinate.lhsLeft a (Real.sqrt (Y x - a^2)) =
          DegreeCoordinate.rhsLeft a x := fun x hx h1 h0 =>
    (DegreeCoordinate.relation_left h1 h0).1 (hrel x hx)
  -- region 3
  have r3 : ∀ x, 1 < x → Y x < 0 ∧ DegreeCoordinate.lhsRight a (Real.sqrt (a^2 - Y x)) =
      DegreeCoordinate.rhsRight a x := by
    intro x h1
    have h0 : ¬ x ≤ Real.sqrt (1 - a^2) := fun h => by linarith
    obtain ⟨-, -, hn, he⟩ :=
        (DegreeCoordinate.relation_right (ne_of_gt h1) h0).1 (hrel x (by linarith))
    exact ⟨hn h1, he⟩
  have hsr : ∀ y, y < 0 → Real.sqrt (a^2 - y) ∈ Ioi a := by
    intro y hy
    show a < Real.sqrt (a^2 - y)
    calc a = Real.sqrt (a^2) := (Real.sqrt_sq hα).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine ⟨DegreeCoordinate.strictAntiOn hα hα1, ?_, hY1, ?_⟩
  · rcases hα.eq_or_lt with h | ha0
    · have : Real.sqrt (1 - a^2) = 1 := by rw [← h]; simp
      rw [this, hY1, ← h]; ring
    · have hlt : Real.sqrt (1 - a^2) < 1 := by
        rw [Real.sqrt_lt' one_pos]; nlinarith
      obtain ⟨hy, he⟩ := r1 _ hc0.le hlt.ne le_rfl
      rw [DegreeCoordinate.rhsLeft_turningPoint hα hα1, ← DegreeCoordinate.lhsLeft_zero a] at he
      have := (DegreeCoordinate.lhsLeft_strictMonoOn hα).injOn (Real.sqrt_nonneg _)
          (le_refl (0:ℝ)) he
      rw [Real.sqrt_eq_zero'] at this
      linarith
  · rw [tendsto_atBot]
    intro M
    set T := Real.sqrt |a^2 - M| + a + 1 with hT
    have hT0 : a < T := by have := Real.sqrt_nonneg |a^2 - M|; linarith
    have hT2 : a^2 - M ≤ T^2 := by
      have h1 := Real.sq_sqrt (abs_nonneg (a^2 - M))
      have h2 := le_abs_self (a^2 - M)
      have h3 : Real.sqrt |a^2 - M| ≤ T := by linarith
      nlinarith [Real.sqrt_nonneg |a^2 - M|]
    filter_upwards [(DegreeCoordinate.rhsRight_tendsto_atTop hα hα1).eventually
        (eventually_gt_atTop (DegreeCoordinate.lhsRight a T)),
      eventually_gt_atTop (1:ℝ)] with x hx h1
    obtain ⟨hn, he⟩ := r3 x h1
    rw [← he] at hx
    have hs : T < Real.sqrt (a^2 - Y x) := by
      by_contra hle
      have := (DegreeCoordinate.lhsRight_strictMonoOn hα).monotoneOn (hsr _ hn) hT0 (not_lt.1 hle)
      linarith
    have h5 := Real.sq_sqrt (show 0 ≤ a^2 - Y x by nlinarith)
    have h6 : T^2 < Real.sqrt (a^2 - Y x) ^ 2 := by
      exact pow_lt_pow_left₀ hs (by linarith) two_ne_zero
    linarith

/-- Removable turning-point amplitude, including x=sqrt(1-alpha squared). -/
@[expose]
def legendreDegreeAmplitude (α x : ℝ) : ℝ :=
  limUnder (𝓝[≠] x) (fun t : ℝ => ((legendreDegreeY α t-α^2)/(1-α^2-t^2))^(1/4:ℝ))

/-- The defining equation of `legendreDegreeAmplitude`. -/
theorem legendreDegreeAmplitude_def (α x : ℝ) :
    legendreDegreeAmplitude α x =
      limUnder (𝓝[≠] x) (fun t : ℝ => ((legendreDegreeY α t-α^2)/(1-α^2-t^2))^(1/4:ℝ)) := rfl

/-- Exact Bessel envelopes from DLMF 2.8.33–34, used in 14.15. -/
@[expose]
def legendreBesselEnvelope (second : Bool) (ν x : ℝ) : ℝ :=
  if x ≤ AsymptoticApproximations.besselEnvCrit ν then
      Real.sqrt 2*(if second then ‖besselY ν x‖ else (besselJ ν x).re) else
      Real.sqrt (‖besselJ ν x‖^2+‖besselY ν x‖^2)

/-- The defining equation of `legendreBesselEnvelope`. -/
theorem legendreBesselEnvelope_def (second : Bool) (ν x : ℝ) :
    legendreBesselEnvelope second ν x =
      if x ≤ AsymptoticApproximations.besselEnvCrit ν then
          Real.sqrt 2*(if second then ‖besselY ν x‖ else (besselJ ν x).re) else
          Real.sqrt (‖besselJ ν x‖^2+‖besselY ν x‖^2) := rfl

/-- DLMF 14.15.23: the crossing point `X_c`, the largest positive root of `U(−c, x) = Ū(−c, x)`,
that separates the two branches of the parabolic-cylinder envelopes. -/
@[expose,
  dlmf 14.15.E23]
def cylinderEnvelopeCross (c : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ parabolicCylinderU (-c) x=parabolicCylinderUBar (-c) x}

/-- The defining equation of `cylinderEnvelopeCross`. -/
theorem cylinderEnvelopeCross_def (c : ℝ) :
    cylinderEnvelopeCross c =
      sSup {x : ℝ | 0 < x ∧ parabolicCylinderU (-c) x=parabolicCylinderUBar (-c) x} := rfl

/-- DLMF 14.15.23: the envelope functions `env U(−c, x)` (or `env Ū(−c, x)` when `barred`),
equal to `(U(−c,x)² + Ū(−c,x)²)^{1/2}` for `x ≤ X_c` and to `√2 U(−c,x)` (resp. `√2 Ū(−c,x)`)
for `x > X_c`. -/
@[expose,
  dlmf 14.15.E23]
def legendreCylinderEnvelope (barred : Bool) (c x : ℝ) : ℝ :=
  if x ≤ cylinderEnvelopeCross c then
      Real.sqrt (‖parabolicCylinderU (-c) x‖^2+‖parabolicCylinderUBar (-c) x‖^2) else
      Real.sqrt 2*(if barred then (parabolicCylinderUBar (-c) x).re else
          (parabolicCylinderU (-c) x).re)

/-- The defining equation of `legendreCylinderEnvelope`. -/
theorem legendreCylinderEnvelope_def (barred : Bool) (c x : ℝ) :
    legendreCylinderEnvelope barred c x =
      if x ≤ cylinderEnvelopeCross c then
          Real.sqrt (‖parabolicCylinderU (-c) x‖^2+‖parabolicCylinderUBar (-c) x‖^2) else
          Real.sqrt 2*(if barred then (parabolicCylinderUBar (-c) x).re else
              (parabolicCylinderU (-c) x).re) := rfl

/-- DLMF 14.15.26: the turning-point parameter `a = ((ν+μ+1/2)|ν−μ+1/2|)^{1/2}/(ν+1/2)` of the
parabolic-cylinder expansions 14.15.24–14.15.31. -/
@[expose,
  dlmf 14.15.E26]
def legendreCylinderA (ν μ : ℝ) : ℝ :=
  Real.sqrt ((ν+μ+1/2)*|ν-μ+1/2|)/(ν+1/2)

/-- The defining equation of `legendreCylinderA`. -/
theorem legendreCylinderA_def (ν μ : ℝ) :
    legendreCylinderA ν μ = Real.sqrt ((ν+μ+1/2)*|ν-μ+1/2|)/(ν+1/2) := rfl

/-- DLMF 14.15.26: the parameter `α = (2|ν−μ+1/2|/(ν+1/2))^{1/2}` of the parabolic-cylinder
expansions 14.15.24–14.15.31. -/
@[expose,
  dlmf 14.15.E26]
def legendreCylinderAlpha (ν μ : ℝ) : ℝ :=
  Real.sqrt (2*|ν-μ+1/2|/(ν+1/2))

/-- The defining equation of `legendreCylinderAlpha`. -/
theorem legendreCylinderAlpha_def (ν μ : ℝ) :
    legendreCylinderAlpha ν μ = Real.sqrt (2*|ν-μ+1/2|/(ν+1/2)) := rfl

/-- DLMF 14.15.27–14.15.29, 14.15.31: the relation between `x` and `ζ` defining the
parabolic-cylinder variable, with branches for `a = 0` (`ζ² = −ln(1−x²)`, `xζ ≥ 0`), for `μ ≤ ν+1/2`
with `x ≥ a` (14.15.27) or `|x| < a` (14.15.28), and for `μ > ν+1/2` (14.15.31). -/
@[expose,
  dlmf 14.15.E27, dlmf 14.15.E28, dlmf 14.15.E29, dlmf 14.15.E31]
def LegendreCylinderRelation (ν μ x ζ : ℝ) : Prop :=
  let a:=legendreCylinderA ν μ; let α:=legendreCylinderAlpha ν μ; if a=0 then
      ζ^2=-Real.log (1-x^2) ∧ 0 ≤ x*ζ else if μ ≤ ν+1/2 then if x = -a then ζ = -α else if a ≤
      x then α ≤ ζ ∧ ζ*Real.sqrt (ζ^2-α^2)/2-α^2/2*Real.arcosh (ζ/α)=Real.sqrt (1-a^2)*Real.artanh
      (Real.sqrt ((x^2-a^2)/(1-a^2))/x)-Real.arcosh (x/a) else |ζ| ≤ α ∧
      α^2/2*Real.arcsin (ζ/α)+ζ/2*Real.sqrt (α^2-ζ^2)=Real.arcsin (x/a)-Real.sqrt
      (1-a^2)*Real.arctan (x*Real.sqrt ((1-a^2)/(a^2-x^2))) else
      ζ*Real.sqrt (ζ^2+α^2)/2+α^2/2*Real.arsinh (ζ/α)=Real.sqrt (1+a^2)*Real.artanh
      (x*Real.sqrt ((1+a^2)/(x^2+a^2)))-Real.arsinh (x/a)

/-- The defining property of `LegendreCylinderRelation`. -/
theorem legendreCylinderRelation_iff (ν μ x ζ : ℝ) :
    LegendreCylinderRelation ν μ x ζ ↔
      let a:=legendreCylinderA ν μ; let α:=legendreCylinderAlpha ν μ; if a=0 then
          ζ^2=-Real.log (1-x^2) ∧ 0 ≤ x*ζ else if μ ≤ ν+1/2 then if x = -a then ζ = -α else if a ≤
          x then α ≤ ζ ∧ ζ*Real.sqrt (ζ^2-α^2)/2-α^2/2*Real.arcosh (ζ/α)=Real.sqrt
            (1-a^2)*Real.artanh
          (Real.sqrt ((x^2-a^2)/(1-a^2))/x)-Real.arcosh (x/a) else |ζ| ≤ α ∧
          α^2/2*Real.arcsin (ζ/α)+ζ/2*Real.sqrt (α^2-ζ^2)=Real.arcsin (x/a)-Real.sqrt
          (1-a^2)*Real.arctan (x*Real.sqrt ((1-a^2)/(a^2-x^2))) else
          ζ*Real.sqrt (ζ^2+α^2)/2+α^2/2*Real.arsinh (ζ/α)=Real.sqrt (1+a^2)*Real.artanh
          (x*Real.sqrt ((1+a^2)/(x^2+a^2)))-Real.arsinh (x/a) := Iff.rfl

/-- DLMF 14.15.27–14.15.29, 14.15.31: the variable `ζ`, chosen as a solution of
`LegendreCylinderRelation ν μ x ζ` (unique under the hypotheses of `legendreCylinderZeta_spec`). -/
@[expose]
def legendreCylinderZeta (ν μ x : ℝ) : ℝ :=
  Classical.epsilon (LegendreCylinderRelation ν μ x)

/-- The defining equation of `legendreCylinderZeta`. -/
theorem legendreCylinderZeta_def (ν μ x : ℝ) :
    legendreCylinderZeta ν μ x = Classical.epsilon (LegendreCylinderRelation ν μ x) := rfl

/-- Left side of DLMF 14.15.31 (hyperbolic case). -/
@[expose]
noncomputable def CylinderCoordinate.lhsHyperbolic (α ζ : ℝ) : ℝ :=
  ζ*Real.sqrt (ζ^2+α^2)/2+α^2/2*Real.arsinh (ζ/α)

/-- The defining equation of `lhsHyperbolic`. -/
theorem CylinderCoordinate.lhsHyperbolic_def (α ζ : ℝ) :
    lhsHyperbolic α ζ = ζ*Real.sqrt (ζ^2+α^2)/2+α^2/2*Real.arsinh (ζ/α) := rfl

/-- For `α > 0`, `lhsHyperbolic α` has derivative `√(ζ² + α²)` at every `ζ`. -/
theorem CylinderCoordinate.hasDerivAt_lhsHyperbolic {α : ℝ} (hα : 0 < α) (ζ : ℝ) :
    HasDerivAt (CylinderCoordinate.lhsHyperbolic α) (Real.sqrt (ζ^2+α^2)) ζ := by
  have hp : 0 < ζ^2+α^2 := by positivity
  set s := Real.sqrt (ζ^2+α^2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s^2 = ζ^2+α^2 := Real.sq_sqrt hp.le
  have hsd : HasDerivAt (fun ζ => Real.sqrt (ζ^2+α^2)) (2*ζ/(2*s)) ζ := by
    have : HasDerivAt (fun ζ : ℝ => ζ^2+α^2) (2*ζ) ζ := by
      simpa using (hasDerivAt_pow 2 ζ).add_const (α^2)
    exact this.sqrt hp.ne'
  have ha := (Real.hasDerivAt_arsinh (ζ/α)).comp ζ ((hasDerivAt_id ζ).div_const α)
  have h := (((hasDerivAt_id ζ).mul hsd).div_const 2).add (ha.const_mul (α^2/2))
  convert h using 1
  · funext y; simp [CylinderCoordinate.lhsHyperbolic, Function.comp]
  · simp only [id, one_mul]
    have h1 : 1 + (ζ/α)^2 = s^2/α^2 := by rw [hs2]; field_simp; ring
    rw [h1, Real.sqrt_div' _ (sq_nonneg α), Real.sqrt_sq hs0.le, Real.sqrt_sq hα.le]
    field_simp
    linear_combination hs2

/-- For `α > 0`, `lhsHyperbolic α` is strictly increasing on `ℝ`. -/
theorem CylinderCoordinate.lhsHyperbolic_strictMono {α : ℝ} (hα : 0 < α) : StrictMono
    (CylinderCoordinate.lhsHyperbolic α) :=
  strictMono_of_deriv_pos fun ζ => by
    rw [(CylinderCoordinate.hasDerivAt_lhsHyperbolic hα ζ).deriv];
        exact Real.sqrt_pos.2 (by positivity)

/-- `lhsHyperbolic α` is odd: `lhsHyperbolic α (-ζ) = -lhsHyperbolic α ζ`. -/
theorem CylinderCoordinate.lhsHyperbolic_neg (α ζ : ℝ) : CylinderCoordinate.lhsHyperbolic α (-ζ) =
    -CylinderCoordinate.lhsHyperbolic α ζ := by
  simp only [CylinderCoordinate.lhsHyperbolic, neg_sq, neg_div, Real.arsinh_neg]; ring

/-- For `α > 0` and `ζ ≥ 0`, `ζ²/2 ≤ lhsHyperbolic α ζ`. -/
theorem CylinderCoordinate.lhsHyperbolic_ge {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) : ζ^2/2 ≤
    CylinderCoordinate.lhsHyperbolic α ζ := by
  have h1 : ζ ≤ Real.sqrt (ζ^2+α^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : 0 ≤ Real.arsinh (ζ/α) := Real.arsinh_nonneg_iff.2 (by positivity)
  simp only [CylinderCoordinate.lhsHyperbolic]
  nlinarith [mul_nonneg (sq_nonneg α) h2]

/-- For `α > 0`, `lhsHyperbolic α` takes every real value. -/
theorem CylinderCoordinate.lhsHyperbolic_surj {α : ℝ} (hα : 0 < α) (c : ℝ) : ∃ ζ,
    CylinderCoordinate.lhsHyperbolic α ζ = c := by
  have hc : Continuous (CylinderCoordinate.lhsHyperbolic α) :=
      continuous_iff_continuousAt.2 fun ζ =>
    (CylinderCoordinate.hasDerivAt_lhsHyperbolic hα ζ).continuousAt
  set T := |c| + 2
  have hT : |c| < CylinderCoordinate.lhsHyperbolic α T := by
    have := CylinderCoordinate.lhsHyperbolic_ge hα (show 0 ≤ T by positivity)
    nlinarith [abs_nonneg c]
  have hT' : CylinderCoordinate.lhsHyperbolic α (-T) < -|c| := by
      rw [CylinderCoordinate.lhsHyperbolic_neg]; linarith
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨ζ, -, h⟩ := intermediate_value_Icc (show -T ≤ T by linarith) hc.continuousOn
    (show c ∈ Icc (CylinderCoordinate.lhsHyperbolic α (-T))
        (CylinderCoordinate.lhsHyperbolic α T) from
      ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩)
  exact ⟨ζ, h⟩

/-- Left side of DLMF 14.15.27 (oscillatory-free side `ζ ≥ α`). -/
@[expose]
noncomputable def CylinderCoordinate.lhsOuter (α ζ : ℝ) : ℝ :=
  ζ*Real.sqrt (ζ^2-α^2)/2-α^2/2*Real.arcosh (ζ/α)

/-- The defining equation of `lhsOuter`. -/
theorem CylinderCoordinate.lhsOuter_def (α ζ : ℝ) :
    lhsOuter α ζ = ζ*Real.sqrt (ζ^2-α^2)/2-α^2/2*Real.arcosh (ζ/α) := rfl

/-- For `0 < α < ζ`, `lhsOuter α` has derivative `√(ζ² - α²)` at `ζ`. -/
theorem CylinderCoordinate.hasDerivAt_lhsOuter {α ζ : ℝ} (hα : 0 < α) (hζ : α < ζ) :
    HasDerivAt (CylinderCoordinate.lhsOuter α) (Real.sqrt (ζ^2-α^2)) ζ := by
  have hp : 0 < ζ^2-α^2 := by nlinarith
  set s := Real.sqrt (ζ^2-α^2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s^2 = ζ^2-α^2 := Real.sq_sqrt hp.le
  have hsd : HasDerivAt (fun ζ => Real.sqrt (ζ^2-α^2)) (2*ζ/(2*s)) ζ := by
    have : HasDerivAt (fun ζ : ℝ => ζ^2-α^2) (2*ζ) ζ := by
      simpa using (hasDerivAt_pow 2 ζ).sub_const (α^2)
    exact this.sqrt hp.ne'
  have h1 : (1:ℝ) < ζ/α := by rw [lt_div_iff₀ hα]; linarith
  have ha := (Real.hasDerivAt_arcosh h1).comp ζ ((hasDerivAt_id ζ).div_const α)
  have h := (((hasDerivAt_id ζ).mul hsd).div_const 2).sub (ha.const_mul (α^2/2))
  convert h using 1
  · funext y; simp [CylinderCoordinate.lhsOuter, Function.comp]
  · simp only [id, one_mul]
    have h2 : (ζ/α)^2 - 1 = s^2/α^2 := by rw [hs2]; field_simp
    rw [h2, Real.sqrt_div' _ (sq_nonneg α), Real.sqrt_sq hs0.le, Real.sqrt_sq hα.le]
    field_simp
    linear_combination hs2

/-- For `α > 0`, `lhsOuter α` is continuous on `[α, ∞)`. -/
theorem CylinderCoordinate.continuousOn_lhsOuter {α : ℝ} (hα : 0 < α) : ContinuousOn
    (CylinderCoordinate.lhsOuter α) (Ici α) := by
  have h1 : ContinuousOn (fun ζ : ℝ => Real.arcosh (ζ/α)) (Ici α) :=
    Real.continuousOn_arcosh.comp (continuous_id.div_const α).continuousOn fun ζ hζ => by
      show 1 ≤ ζ/α; rw [le_div_iff₀ hα]; simpa using hζ
  unfold CylinderCoordinate.lhsOuter
  exact ((continuous_id.mul (by fun_prop : Continuous fun ζ : ℝ => Real.sqrt (ζ^2-α^2))).div_const
    2).continuousOn.sub (h1.const_smul (α^2/2))

/-- For `α > 0`, `lhsOuter α` is strictly increasing on `[α, ∞)`. -/
theorem CylinderCoordinate.lhsOuter_strictMonoOn {α : ℝ} (hα : 0 < α) : StrictMonoOn
    (CylinderCoordinate.lhsOuter α) (Ici α) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici α)
      (CylinderCoordinate.continuousOn_lhsOuter hα) fun ζ hζ => ?_
  rw [interior_Ici] at hζ
  have hζ : α < ζ := hζ
  rw [(CylinderCoordinate.hasDerivAt_lhsOuter hα hζ).deriv]
  exact Real.sqrt_pos.2 (by nlinarith)

/-- For `α > 0`, `lhsOuter α α = 0`. -/
theorem CylinderCoordinate.lhsOuter_self {α : ℝ} (hα : 0 < α) :
    CylinderCoordinate.lhsOuter α α = 0 := by
  simp [CylinderCoordinate.lhsOuter, hα.ne', Real.arcosh_zero]

/-- For `α > 0` and `ζ ≥ 2α`, `ζ²/4 - αζ ≤ lhsOuter α ζ`. -/
theorem CylinderCoordinate.lhsOuter_ge {α ζ : ℝ} (hα : 0 < α) (hζ : 2*α ≤ ζ) : ζ^2/4 - α*ζ ≤
    CylinderCoordinate.lhsOuter α ζ := by
  have hζ0 : 0 < ζ := by linarith
  have h1 : ζ/2 ≤ Real.sqrt (ζ^2-α^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hy : 1 ≤ ζ/α := by rw [le_div_iff₀ hα]; linarith
  have h2 : Real.arcosh (ζ/α) ≤ 2*(ζ/α) := by
    have hpos : 0 < ζ/α + Real.sqrt ((ζ/α)^2-1) := by positivity
    have hsq : Real.sqrt ((ζ/α)^2-1) ≤ ζ/α := by
      rw [Real.sqrt_le_left (by positivity)]; linarith
    unfold Real.arcosh
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h3 : α^2/2*Real.arcosh (ζ/α) ≤ α*ζ := by
    have : α^2/2*(2*(ζ/α)) = α*ζ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ α^2/2 by positivity)]
  simp only [CylinderCoordinate.lhsOuter]
  nlinarith

/-- For `α > 0`, `lhsOuter α` maps `[α, ∞)` onto `[0, ∞)`. -/
theorem CylinderCoordinate.lhsOuter_surj {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) : ∃ ζ, α ≤ ζ ∧
    CylinderCoordinate.lhsOuter α ζ = c := by
  set T := 2*α + 2*Real.sqrt c + 4*α + 1 with hT
  have hsc := Real.sq_sqrt hc
  have hsc0 := Real.sqrt_nonneg c
  have hT2 : 2*α ≤ T := by rw [hT]; linarith
  have h1 := CylinderCoordinate.lhsOuter_ge hα hT2
  have hcT : c ≤ CylinderCoordinate.lhsOuter α T := by
    have : c ≤ T^2/4 - α*T := by rw [hT]; nlinarith
    linarith
  obtain ⟨ζ, hζ, h⟩ := intermediate_value_Icc (show α ≤ T by linarith)
    ((CylinderCoordinate.continuousOn_lhsOuter hα).mono Icc_subset_Ici_self)
    (show c ∈ Icc (CylinderCoordinate.lhsOuter α α) (CylinderCoordinate.lhsOuter α T)
        from ⟨by rw [CylinderCoordinate.lhsOuter_self hα]; exact hc, hcT⟩)
  exact ⟨ζ, hζ.1, h⟩

/-- `artanh` has derivative `1/(1 - v²)` at every `v ∈ (-1, 1)`. -/
theorem CylinderCoordinate.hasDerivAt_artanh {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt Real.artanh (1/(1-v^2)) v := by
  have h1 : 0 < 1 + v := by linarith [hv.1]
  have h2 : 0 < 1 - v := by linarith [hv.2]
  have he : (fun w => 1/2 * Real.log ((1+w)/(1-w))) =ᶠ[𝓝 v] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
    exact (Real.artanh_eq_half_log ⟨hw.1.le, hw.2.le⟩).symm
  have hd : HasDerivAt (fun w : ℝ => (1+w)/(1-w)) ((1*(1-v) - (1+v)*(-1))/(1-v)^2) v :=
    ((hasDerivAt_id v).const_add 1).div ((hasDerivAt_id v).const_sub 1) h2.ne'
  have := (hd.log (div_pos h1 h2).ne').const_mul (1/2)
  refine (this.congr_of_eventuallyEq he.symm).congr_deriv ?_
  have h3 : 1 - v^2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Right side of DLMF 14.15.27 as a function of `x ∈ [a, 1)`. -/
@[expose]
noncomputable def CylinderCoordinate.rhsOuter (a x : ℝ) : ℝ :=
  Real.sqrt (1-a^2)*Real.artanh (Real.sqrt ((x^2-a^2)/(1-a^2))/x)-Real.arcosh (x/a)

/-- The defining equation of `rhsOuter`. -/
theorem CylinderCoordinate.rhsOuter_def (a x : ℝ) :
    rhsOuter a x = Real.sqrt (1-a^2)*Real.artanh (Real.sqrt ((x^2-a^2)/(1-a^2))/x)-Real.arcosh
      (x/a) :=
  rfl

/-- For `0 < a < 1`, `√((x² - a²)/(1 - a²))/x = √(x² - a²)/(√(1 - a²) x)`. -/
theorem CylinderCoordinate.rhsOuter_sqrt_div {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Real.sqrt ((x^2-a^2)/(1-a^2))/x = Real.sqrt (x^2-a^2)/(Real.sqrt (1-a^2)*x) := by
  rw [Real.sqrt_div' _ (by nlinarith), div_div]

/-- For `0 < a < x < 1`, `rhsOuter a` has derivative `√(x² - a²)/(1 - x²)` at `x`. -/
theorem CylinderCoordinate.hasDerivAt_rhsOuter {a x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx : x ∈ Ioo a 1) :
    HasDerivAt (CylinderCoordinate.rhsOuter a) (Real.sqrt (x^2-a^2)/(1-x^2)) x := by
  have hx0 : 0 < x := ha.trans hx.1
  have hw2p : 0 < x^2-a^2 := by nlinarith [hx.1]
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.2]
  have hc2p : 0 < 1 - a^2 := by nlinarith
  set w := Real.sqrt (x^2-a^2) with hw
  set c := Real.sqrt (1-a^2) with hc
  have hw0 : 0 < w := Real.sqrt_pos.2 hw2p
  have hc0 : 0 < c := Real.sqrt_pos.2 hc2p
  have hw2 : w^2 = x^2-a^2 := Real.sq_sqrt hw2p.le
  have hc2 : c^2 = 1-a^2 := Real.sq_sqrt hc2p.le
  have hG : CylinderCoordinate.rhsOuter a = fun y => c*Real.artanh (Real.sqrt (y^2-a^2)/(c*y)) -
      Real.arcosh (y/a) := by
    funext y; simp only [CylinderCoordinate.rhsOuter];
        rw [CylinderCoordinate.rhsOuter_sqrt_div ha ha1]
  have hwd : HasDerivAt (fun y => Real.sqrt (y^2-a^2)) (2*x/(2*w)) x := by
    have : HasDerivAt (fun y : ℝ => y^2-a^2) (2*x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (a^2)
    exact this.sqrt hw2p.ne'
  have hvd : HasDerivAt (fun y => Real.sqrt (y^2-a^2)/(c*y))
      ((2*x/(2*w)*(c*x) - w*(c*1))/(c*x)^2) x :=
    hwd.div ((hasDerivAt_id x).const_mul c) (by positivity)
  have hv : w/(c*x) ∈ Ioo (-1:ℝ) 1 := by
    have hpos : 0 < w/(c*x) := by positivity
    refine ⟨by linarith, ?_⟩
    rw [div_lt_one (by positivity)]
    have : w^2 < (c*x)^2 := by rw [mul_pow, hw2, hc2]; nlinarith [mul_pos (pow_pos ha 2) hx2]
    nlinarith [mul_pos hc0 hx0]
  have hat := (CylinderCoordinate.hasDerivAt_artanh hv).comp x hvd
  have h1 : (1:ℝ) < x/a := by rw [lt_div_iff₀ ha]; linarith [hx.1]
  have hac := (Real.hasDerivAt_arcosh h1).comp x ((hasDerivAt_id x).div_const a)
  have h := (hat.const_mul c).sub hac
  rw [hG]
  convert h using 1
  · funext y; simp [Function.comp]
  · have h3 : (x/a)^2 - 1 = w^2/a^2 := by rw [hw2]; field_simp
    rw [h3, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq hw0.le, Real.sqrt_sq ha.le]
    have h4 : 1 - (w/(c*x))^2 = a^2*(1-x^2)/(c^2*x^2) := by
      rw [div_pow, mul_pow, hw2, hc2]; field_simp; ring
    rw [h4]
    field_simp
    rw [hw2, hc2]; ring

/-- For `0 < a < 1` and `x ∈ [a, 1)`, `rhsOuter a x ≥ 0`. -/
theorem CylinderCoordinate.rhsOuter_nonneg {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : x ∈ Ico a 1) :
    0 ≤ CylinderCoordinate.rhsOuter a x := by
  have hc2p : 0 < 1 - a^2 := by nlinarith
  set c := Real.sqrt (1-a^2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 hc2p
  have hc2 : c^2 = 1-a^2 := Real.sq_sqrt hc2p.le
  have hG : CylinderCoordinate.rhsOuter a = fun y => c*Real.artanh (Real.sqrt (y^2-a^2)/(c*y)) -
      Real.arcosh (y/a) := by
    funext y; simp only [CylinderCoordinate.rhsOuter];
        rw [CylinderCoordinate.rhsOuter_sqrt_div ha ha1]
  have hcont : ContinuousOn (CylinderCoordinate.rhsOuter a) (Ico a 1) := by
    rw [hG]
    intro y hy
    have hy0 : 0 < y := ha.trans_le hy.1
    have hv : Real.sqrt (y^2-a^2)/(c*y) ∈ Ioo (-1:ℝ) 1 := by
      have hpos : 0 ≤ Real.sqrt (y^2-a^2)/(c*y) := by positivity
      refine ⟨by linarith, ?_⟩
      rw [div_lt_one (by positivity)]
      have hy2 : 0 < 1 - y^2 := by nlinarith [hy.2]
      have h0 : 0 ≤ y^2-a^2 := by nlinarith [hy.1]
      have : Real.sqrt (y^2-a^2)^2 < (c*y)^2 := by
        rw [mul_pow, Real.sq_sqrt h0, hc2]; nlinarith [mul_pos (pow_pos ha 2) hy2]
      nlinarith [mul_pos hc0 hy0, Real.sqrt_nonneg (y^2-a^2)]
    have h1 : ContinuousAt (fun y => Real.sqrt (y^2-a^2)/(c*y)) y :=
      ((by fun_prop : Continuous fun y : ℝ => Real.sqrt (y^2-a^2)).continuousAt).div
        (continuousAt_const.mul continuousAt_id) (by positivity)
    have h2 : ContinuousWithinAt (fun y => Real.arcosh (y/a)) (Ico a 1) y := by
      have := (Real.continuousOn_arcosh (x := y/a) (by
        show 1 ≤ y/a; rw [le_div_iff₀ ha]; linarith [hy.1]))
      refine ContinuousWithinAt.comp (g := Real.arcosh) (f := fun y => y/a) (t := Ici 1) this
        ((continuous_id.div_const a).continuousWithinAt) fun z hz => ?_
      show 1 ≤ z/a; rw [le_div_iff₀ ha]; linarith [hz.1]
    have h3 : ContinuousAt (fun y => Real.artanh (Real.sqrt (y^2-a^2)/(c*y))) y :=
      ContinuousAt.comp (g := Real.artanh) (Real.continuousAt_artanh hv) h1
    exact ((continuousAt_const.mul h3).continuousWithinAt).sub h2
  have hmono : MonotoneOn (CylinderCoordinate.rhsOuter a) (Ico a 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a 1) hcont ?_ ?_
    · intro y hy
      rw [interior_Ico] at hy
      exact (CylinderCoordinate.hasDerivAt_rhsOuter ha ha1
          hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(CylinderCoordinate.hasDerivAt_rhsOuter ha ha1 hy).deriv]
      have : 0 < 1 - y^2 := by nlinarith [hy.2, ha.trans hy.1]
      positivity
  have h0 : CylinderCoordinate.rhsOuter a a = 0 := by
    simp [CylinderCoordinate.rhsOuter, ha.ne', Real.artanh_zero, Real.arcosh_zero]
  rw [← h0]
  exact hmono ⟨le_refl a, ha1⟩ hx hx.1

end DLMF.Legendre

end
