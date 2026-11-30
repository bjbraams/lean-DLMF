/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DLMF.Legendre.UniformCoordinates.OrderMaps

/-!
# Turning-point coordinate maps for Legendre functions

The large-degree coordinate `y` of the uniform approximations of DLMF §14.15(iv): the right
sides of DLMF 14.15.21–14.15.22, their monotonicity, and the existence and uniqueness of the
coordinate map. The parameters `α`, `p`, `ρ`, `β`, the relations, and the order coordinate `η`
of DLMF §14.15(ii) live in `DLMF.Legendre.UniformCoordinates.OrderMaps`.

## Main definitions

* `DegreeCoordinate.rhsLeft`, `DegreeCoordinate.rhsRight`: the right sides of DLMF 14.15.21 and
  14.15.22.

## Main results

* `DegreeCoordinate.existsUnique`: existence and uniqueness of the solution `y` of DLMF
  14.15.21–14.15.22.

## Implementation notes

Since DLMF defines `y` only implicitly, `legendreDegreeY` is a chosen solution;
`legendreDegreeY_spec` (in `DegreeAmplitude`) gives the defining relation and uniqueness. Helper
names live in the namespace `DegreeCoordinate`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics

open scoped Real Topology Nat

namespace DLMF.Legendre

/-- `L₂'(s) = -s²/(α² - s²)`. -/
theorem DegreeCoordinate.lhsRight_hasDerivAt {a s : ℝ} (hsa : a^2 - s^2 ≠ 0) (hsa' : s + a ≠ 0) :
    HasDerivAt (DegreeCoordinate.lhsRight a) (-s^2/(a^2 - s^2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => a^2 - s^2) (-(2*s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub (a^2)
  have h2 : HasDerivAt (fun s : ℝ => s + a) 1 s := (hasDerivAt_id s).add_const a
  have := ((hasDerivAt_id' s).fun_add ((h1.log hsa).const_mul (a/2))).fun_sub
    ((h2.log hsa').const_mul a)
  refine this.congr_deriv ?_
  have : a^2 - s^2 = (a - s) * (s + a) := by ring
  field_simp
  rw [this]
  ring

/-- `L₂` decreases strictly on `[0, α)`. -/
theorem DegreeCoordinate.lhsRight_strictAntiOn {a : ℝ} (ha : 0 < a) : StrictAntiOn
    (DegreeCoordinate.lhsRight a) (Ico 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 a)
    ((DegreeCoordinate.lhsRight_continuousOn a).mono fun s hs =>
        ⟨hs.1, hs.2.ne, by linarith [hs.1]⟩) ?_
  intro s hs
  rw [interior_Ico] at hs
  have hp : 0 < a^2 - s^2 := by nlinarith [hs.1, hs.2]
  rw [(DegreeCoordinate.lhsRight_hasDerivAt hp.ne' (by linarith [hs.1])).deriv]
  have : 0 < s^2 := by nlinarith [hs.1]
  exact div_neg_of_neg_of_pos (by linarith) hp

/-- `L₂` increases strictly on `(α, ∞)`. -/
theorem DegreeCoordinate.lhsRight_strictMonoOn {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn
    (DegreeCoordinate.lhsRight a) (Ioi a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi a)
    ((DegreeCoordinate.lhsRight_continuousOn a).mono fun s hs =>
        ⟨by have : a < s := hs; linarith, (ne_of_gt hs),
      by have : a < s := hs; linarith⟩) ?_
  intro s hs
  rw [interior_Ioi] at hs
  have hs : a < s := hs
  have hp : a^2 - s^2 < 0 := by nlinarith
  rw [(DegreeCoordinate.lhsRight_hasDerivAt hp.ne (by linarith)).deriv]
  have : 0 < s^2 := by nlinarith
  exact div_pos_of_neg_of_neg (by linarith) hp

/-- `L₂ → -∞` at `s = α`. -/
theorem DegreeCoordinate.lhsRight_tendsto_nhdsNE {a : ℝ} (ha : 0 < a) : Tendsto
    (DegreeCoordinate.lhsRight a) (𝓝[≠] a) atBot := by
  have h1 : Tendsto (fun s : ℝ => a^2 - s^2) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_const.sub (continuous_pow 2)).tendsto a (f := fun s : ℝ => a^2 - s^2))
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show 0 < a from ha))]
        with s hs hs0
      have hs0 : 0 < s := hs0
      have hs : s ≠ a := hs
      intro h
      have h : a^2 - s^2 = 0 := h
      have : (a - s) * (a + s) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hs (by linarith)
      · linarith
  have h2 := (Real.tendsto_log_nhdsNE_zero.comp h1).const_mul_atBot (show 0 < a/2 by positivity)
  have h3 : Tendsto (fun s : ℝ => s - a * Real.log (s + a)) (𝓝[≠] a)
      (𝓝 (a - a * Real.log (a + a))) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact continuousAt_id.sub (continuousAt_const.mul
      ((continuous_id.add continuous_const).continuousAt.log (by simp; linarith)))
  refine (h2.atBot_add h3).congr fun s => ?_
  simp only [Function.comp, DegreeCoordinate.lhsRight]; ring

/-- A linear lower bound for `L₂` for large `s`. -/
theorem DegreeCoordinate.lhsRight_ge {a s : ℝ} (ha : 0 ≤ a) (hs : 3*a + 1 ≤ s) :
    s - a/2 * Real.log 2 ≤ DegreeCoordinate.lhsRight a s := by
  have h1 : 0 < s - a := by linarith
  have h2 : 0 < s + a := by linarith
  have e : Real.log (a^2 - s^2) = Real.log (s - a) + Real.log (s + a) := by
    rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_neg_eq_log]; congr 1; ring
  have h3 : Real.log (s + a) - Real.log 2 ≤ Real.log (s - a) := by
    rw [← Real.log_div h2.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  unfold DegreeCoordinate.lhsRight
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h3 ha]

/-- `L₂ → ∞` at `∞`. -/
theorem DegreeCoordinate.lhsRight_tendsto_atTop {a : ℝ} (ha : 0 ≤ a) : Tendsto
    (DegreeCoordinate.lhsRight a) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(a/2 * Real.log 2)) tendsto_id)
  filter_upwards [eventually_ge_atTop (3*a+1)] with s hs
  have := DegreeCoordinate.lhsRight_ge ha hs
  simp only [id]; linarith

/-- Right side of 14.15.21. -/
@[expose]
noncomputable def DegreeCoordinate.rhsLeft (a x : ℝ) : ℝ :=
  Real.arccos (x/Real.sqrt (1-a^2))-a/2*Real.arccos (((1+a^2)*x^2-1+a^2)/((1-a^2)*(1-x^2)))

/-- The defining equation of `rhsLeft`. -/
theorem DegreeCoordinate.rhsLeft_def (a x : ℝ) :
    rhsLeft a x =
      Real.arccos (x/Real.sqrt (1-a^2))-a/2*Real.arccos (((1+a^2)*x^2-1+a^2)/((1-a^2)*(1-x^2))) :=
  rfl

/-- Right side of 14.15.22. -/
@[expose]
noncomputable def DegreeCoordinate.rhsRight (a x : ℝ) : ℝ :=
  Real.log ((x+Real.sqrt (x^2-1+a^2))/Real.sqrt (1-a^2))+a/2*Real.log
      ((1-a^2)*|1-x^2|/((1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2)))

/-- The defining equation of `rhsRight`. -/
theorem DegreeCoordinate.rhsRight_def (a x : ℝ) :
    rhsRight a x =
      Real.log ((x+Real.sqrt (x^2-1+a^2))/Real.sqrt (1-a^2))+a/2*Real.log
          ((1-a^2)*|1-x^2|/((1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2))) := rfl

/-- `√(1-α²) > 0`. -/
theorem DegreeCoordinate.turningPoint_pos {a : ℝ} (ha1 : a < 1) (ha : 0 ≤ a) : 0 <
    Real.sqrt (1 - a^2) :=
  Real.sqrt_pos.2 (by nlinarith)

/-- `√(1-α²)² = 1-α²`. -/
theorem DegreeCoordinate.turningPoint_sq {a : ℝ} (ha1 : a < 1) (ha : 0 ≤ a) : Real.sqrt (1 - a^2)
    ^ 2 = 1 - a^2 :=
  Real.sq_sqrt (by nlinarith)

/-- The right side of 14.15.21 vanishes at `x = √(1-α²)`. -/
theorem DegreeCoordinate.rhsLeft_turningPoint {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    DegreeCoordinate.rhsLeft a (Real.sqrt (1 - a^2)) = 0 := by
  have h0 := DegreeCoordinate.turningPoint_pos ha1 ha
  have h2 := DegreeCoordinate.turningPoint_sq ha1 ha
  unfold DegreeCoordinate.rhsLeft
  rw [div_self h0.ne', Real.arccos_one]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have : ((1+a^2)*Real.sqrt (1 - a^2)^2-1+a^2)/((1-a^2)*(1-Real.sqrt (1 - a^2)^2)) = 1 := by
    rw [h2, div_eq_one_iff_eq (by have : 0 < 1 - a^2 := by nlinarith
                                  have : 0 < a^2 := by positivity
                                  rw [show 1 - (1 - a^2) = a^2 by ring]; positivity)]
    ring
  rw [this, Real.arccos_one]; ring

/-- At `α = 0` the right side of 14.15.21 is `arccos x`. -/
theorem DegreeCoordinate.rhsLeft_zero_alpha (x : ℝ) : DegreeCoordinate.rhsLeft 0 x =
    Real.arccos x := by
  simp [DegreeCoordinate.rhsLeft]

/-- Derivative of the right side of 14.15.21: `-√(1-α²-x²)/(1-x²)`. -/
theorem DegreeCoordinate.rhsLeft_hasDerivAt {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x)
    (hx1 : x < Real.sqrt (1 - a^2)) :
    HasDerivAt (DegreeCoordinate.rhsLeft a) (-Real.sqrt (1 - a^2 - x^2) / (1 - x^2)) x := by
  set c := Real.sqrt (1 - a^2) with hc
  have hc0 : 0 < c := DegreeCoordinate.turningPoint_pos ha1 ha.le
  have hc2 : c^2 = 1 - a^2 := DegreeCoordinate.turningPoint_sq ha1 ha.le
  have hxc : x^2 < 1 - a^2 := by nlinarith
  set V := Real.sqrt (1 - a^2 - x^2) with hV
  have hV0 : 0 < V := Real.sqrt_pos.2 (by linarith)
  have hV2 : V^2 = 1 - a^2 - x^2 := Real.sq_sqrt (by linarith)
  have hx2 : 0 < 1 - x^2 := by nlinarith
  have ha2 : 0 < 1 - a^2 := by nlinarith
  set D := (1 - a^2) * (1 - x^2) with hD
  have hD0 : 0 < D := by positivity
  set N := (1+a^2)*x^2-1+a^2 with hN
  -- first arccos
  have hq1 : x / c < 1 := by rw [div_lt_one hc0]; exact hx1
  have hq1' : -1 < x / c := by have : 0 < x / c := by positivity
                               linarith
  have hd1 := (Real.hasDerivAt_arccos hq1'.ne' hq1.ne).comp x ((hasDerivAt_id x).div_const c)
  have hs1 : Real.sqrt (1 - (x/c)^2) = V / c := by
    rw [show 1 - (x/c)^2 = (V/c)^2 by rw [div_pow, div_pow, hV2, hc2]; field_simp]
    exact Real.sqrt_sq (by positivity)
  -- second arccos
  have hQm : 0 < 1 - N / D := by
    rw [show 1 - N / D = 2 * V^2 / D by rw [hV2]; field_simp; ring]; positivity
  have hQp : 0 < 1 + N / D := by
    rw [show 1 + N / D = 2 * a^2 * x^2 / D by field_simp; ring]; positivity
  have hdQ : HasDerivAt (fun x => ((1+a^2)*x^2-1+a^2)/((1-a^2)*(1-x^2)))
      ((2*(1+a^2)*x * D - N * ((1-a^2)*(-(2*x)))) / D^2) x := by
    have h1 : HasDerivAt (fun x : ℝ => (1+a^2)*x^2-1+a^2) (2*(1+a^2)*x) x := by
      have := (((hasDerivAt_pow 2 x).const_mul (1+a^2)).sub_const 1).add_const (a^2)
      convert this using 1; simp; ring
    have h2 : HasDerivAt (fun x : ℝ => (1-a^2)*(1-x^2)) ((1-a^2)*(-(2*x))) x := by
      have := ((hasDerivAt_pow 2 x).const_sub 1).const_mul (1-a^2)
      convert this using 1; simp
    exact h1.div h2 hD0.ne'
  have hd2 := (Real.hasDerivAt_arccos (by linarith : N/D ≠ -1) (by linarith : N/D ≠ 1)).comp x hdQ
  have hs2 : Real.sqrt (1 - (N/D)^2) = 2 * a * x * V / D := by
    rw [show 1 - (N/D)^2 = (2 * a * x * V / D)^2 by
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hV2]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have := hd1.sub (hd2.const_mul (a/2))
  refine this.congr_deriv ?_
  simp only [Function.comp_def] at *
  rw [hs1, hs2]
  field_simp
  rw [hD, hN]
  linear_combination (2 * ((1 - a^2) * (1 - x^2))) * hV2

/-- The right side of 14.15.21 decreases strictly on `[0, √(1-α²)]`. -/
theorem DegreeCoordinate.rhsLeft_strictAntiOn {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    StrictAntiOn (DegreeCoordinate.rhsLeft a) (Icc 0 (Real.sqrt (1 - a^2))) := by
  rcases ha.eq_or_lt with rfl | ha
  · intro x hx y hy hxy
    simp only [DegreeCoordinate.rhsLeft_zero_alpha]
    refine Real.strictAntiOn_arccos ⟨by linarith [hx.1], ?_⟩ ⟨by linarith [hy.1], ?_⟩ hxy
    · simpa using hx.2
    · simpa using hy.2
  have hc0 := DegreeCoordinate.turningPoint_pos ha1 ha.le
  have hc2 := DegreeCoordinate.turningPoint_sq ha1 ha.le
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro x hx
    have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    have ha2 : 0 < 1 - a^2 := by nlinarith
    have hD : (1 - a^2) * (1 - x^2) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    unfold DegreeCoordinate.rhsLeft
    exact (Real.continuous_arccos.continuousAt.comp (continuousAt_id.div_const _)).sub
      (continuousAt_const.mul (Real.continuous_arccos.continuousAt.comp
        ((by fun_prop : Continuous fun x : ℝ => (1+a^2)*x^2-1+a^2).continuousAt.div
          (by fun_prop : Continuous fun x : ℝ => (1-a^2)*(1-x^2)).continuousAt hD)))
  · intro x hx
    rw [interior_Icc] at hx
    rw [(DegreeCoordinate.rhsLeft_hasDerivAt ha ha1 hx.1 hx.2).deriv]
    have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    have : 0 < Real.sqrt (1 - a^2 - x^2) := Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
    exact div_neg_of_neg_of_pos (by linarith) hx2

/-- The right side of 14.15.21 is nonnegative on `[0, √(1-α²)]`. -/
theorem DegreeCoordinate.rhsLeft_nonneg {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx : 0 ≤ x)
    (hx1 : x ≤ Real.sqrt (1 - a^2)) : 0 ≤ DegreeCoordinate.rhsLeft a x := by
  rcases hx1.lt_or_eq with h | h
  · rw [← DegreeCoordinate.rhsLeft_turningPoint ha ha1]
    exact (DegreeCoordinate.rhsLeft_strictAntiOn ha ha1 ⟨hx, hx1⟩
        ⟨(DegreeCoordinate.turningPoint_pos ha1 ha).le, le_rfl⟩ h).le
  · rw [h, DegreeCoordinate.rhsLeft_turningPoint ha ha1]

/-- The right side of 14.15.22 without the absolute value (the logarithm is even). -/
theorem DegreeCoordinate.rhsRight_eq (a x : ℝ) : DegreeCoordinate.rhsRight a x =
    Real.log ((x+Real.sqrt (x^2-1+a^2))/Real.sqrt (1-a^2)) +
        a/2*Real.log ((1-a^2)*(1-x^2)/((1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2))) := by
  unfold DegreeCoordinate.rhsRight
  congr 2
  rcases abs_choice (1 - x^2) with h | h
  · rw [h]
  · rw [h, ← Real.log_neg_eq_log]; congr 1; ring

/-- `√(1-α²) ≤ x ↔ x² - 1 + α² ≥ 0` for `x ≥ 0`. -/
theorem DegreeCoordinate.turningPoint_le_iff {a x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 - a^2) ≤ x ↔ 0 ≤ x^2 - 1 + a^2 := by
  rw [Real.sqrt_le_left hx]; constructor <;> intro h <;> linarith

/-- `√(1-α²) < x ↔ x² - 1 + α² > 0` for `x ≥ 0`. -/
theorem DegreeCoordinate.turningPoint_lt_iff {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx : 0 ≤ x) :
    Real.sqrt (1 - a^2) < x ↔ 0 < x^2 - 1 + a^2 := by
  have h0 := DegreeCoordinate.turningPoint_pos ha1 ha
  have h2 := DegreeCoordinate.turningPoint_sq ha1 ha
  constructor
  · intro h
    have := pow_lt_pow_left₀ h h0.le two_ne_zero
    linarith
  · intro h
    have := Real.sqrt_lt_sqrt (by nlinarith) (show 1 - a^2 < x^2 by linarith)
    rwa [Real.sqrt_sq hx] at this

/-- Derivative of the right side of 14.15.22: `√(x²-1+α²)/(x²-1)`. -/
theorem DegreeCoordinate.rhsRight_hasDerivAt {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx : 0 ≤ x)
    (hx0 : Real.sqrt (1 - a^2) < x) (hx1 : x ≠ 1) :
    HasDerivAt (DegreeCoordinate.rhsRight a) (Real.sqrt (x^2 - 1 + a^2) / (x^2 - 1)) x := by
  have hW0' := (DegreeCoordinate.turningPoint_lt_iff ha ha1 hx).1 hx0
  have hxpos : 0 < x := lt_of_le_of_lt (DegreeCoordinate.turningPoint_pos ha1 ha).le hx0
  set c := Real.sqrt (1 - a^2) with hc
  have hc0 : 0 < c := DegreeCoordinate.turningPoint_pos ha1 ha
  set W := Real.sqrt (x^2 - 1 + a^2) with hW
  have hW0 : 0 < W := Real.sqrt_pos.2 hW0'
  have hW2 : W^2 = x^2 - 1 + a^2 := Real.sq_sqrt hW0'.le
  have hx2 : x^2 - 1 ≠ 0 := by
    intro h
    have : (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hx1 (by linarith)
    · linarith
  have ha2 : 0 < 1 - a^2 := by nlinarith
  have hG : (1+a^2)*x^2-1+a^2+2*a*x*W = (W + a*x)^2 := by linear_combination (-1) * hW2
  have hG0 : 0 < W + a * x := by positivity
  have hdW : HasDerivAt (fun x => Real.sqrt (x^2 - 1 + a^2)) (2*x / (2*W)) x := by
    have := (((hasDerivAt_pow 2 x).sub_const 1).add_const (a^2)).sqrt hW0'.ne'
    convert this using 1; simp [hW]
  have h1 : HasDerivAt (fun x => (x + Real.sqrt (x^2 - 1 + a^2)) / c) ((1 + 2*x/(2*W)) / c) x :=
    ((hasDerivAt_id x).add hdW).div_const c
  have hG' : HasDerivAt (fun x => (1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2))
      ((1+a^2)*(2*x) + 2*a*(1*W + x*(2*x/(2*W)))) x := by
    have := ((((hasDerivAt_pow 2 x).const_mul (1+a^2)).sub_const 1).add_const (a^2)).add
      (((hasDerivAt_id x).mul hdW).const_mul (2*a))
    convert this using 1
    · funext y; simp; ring
    · simp [hW]
  have hN' : HasDerivAt (fun x : ℝ => (1-a^2)*(1-x^2)) ((1-a^2)*(-(2*x))) x := by
    have := ((hasDerivAt_pow 2 x).const_sub 1).const_mul (1-a^2)
    convert this using 1; simp
  have hGne : (1+a^2)*x^2-1+a^2+2*a*x*W ≠ 0 := by rw [hG]; positivity
  have h2 := hN'.div hG' hGne
  have hf1 : (x + W) / c ≠ 0 := by positivity
  have hf2 : (1-a^2)*(1-x^2) / ((1+a^2)*x^2-1+a^2+2*a*x*W) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ha2.ne' ?_) hGne
    intro h; exact hx2 (by linarith)
  have := (h1.log hf1).add ((h2.log hf2).const_mul (a/2))
  rw [show DegreeCoordinate.rhsRight a = _ from funext (DegreeCoordinate.rhsRight_eq a)]
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, ← hW]
  rw [hG]
  have hx2' : 1 - x^2 ≠ 0 := fun h => hx2 (by linarith)
  field_simp
  linear_combination (W^3*(x^2 - 1) + W^2*(a*x^3 - a*x + x^3 - x) + W*(a*x^4 - a*x^2)) * hW2

/-- The right side of 14.15.22 vanishes at `x = √(1-α²)`. -/
theorem DegreeCoordinate.rhsRight_turningPoint {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    DegreeCoordinate.rhsRight a (Real.sqrt (1 - a^2)) = 0 := by
  have h0 := DegreeCoordinate.turningPoint_pos ha1 ha.le
  have h2 := DegreeCoordinate.turningPoint_sq ha1 ha.le
  have hW : Real.sqrt (Real.sqrt (1 - a^2) ^ 2 - 1 + a^2) = 0 := by
    rw [h2]; simp
  unfold DegreeCoordinate.rhsRight
  rw [hW, add_zero, div_self h0.ne', Real.log_one, zero_add, h2,
    show 1 - (1 - a^2) = a^2 by ring, abs_of_pos (by positivity)]
  have : (1 - a^2) * a^2 / ((1 + a^2) * (1 - a^2) - 1 + a^2 + 2 * a * Real.sqrt (1 - a^2) * 0)
      = 1 := by
    rw [div_eq_one_iff_eq (by have : 0 < 1 - a^2 := by nlinarith
                              nlinarith [mul_pos this (show 0 < a^2 by positivity)])]
    ring
  rw [this, Real.log_one, mul_zero]

/-- Continuity of the right side of 14.15.22. -/
theorem DegreeCoordinate.rhsRight_continuousAt {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx1 : x ≠ 1)
    (hx1' : x ≠ -1)
    (hpos : 0 < x + Real.sqrt (x^2-1+a^2))
    (hG : (1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2) ≠ 0) :
    ContinuousAt (DegreeCoordinate.rhsRight a) x := by
  have ha2 : 0 < Real.sqrt (1 - a^2) := Real.sqrt_pos.2 (by nlinarith)
  have hab : |1 - x^2| ≠ 0 := by
    rw [abs_ne_zero]; intro h
    have : (1 - x) * (1 + x) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hx1 (by linarith)
    · exact hx1' (by linarith)
  have ha3 : 1 - a^2 ≠ 0 := by nlinarith
  unfold DegreeCoordinate.rhsRight
  refine ContinuousAt.add ?_ (continuousAt_const.mul ?_)
  · exact ((by fun_prop : Continuous fun x : ℝ => (x + Real.sqrt (x^2-1+a^2)) /
      Real.sqrt (1-a^2)).continuousAt).log (by positivity)
  · refine ContinuousAt.log ?_ (div_ne_zero (mul_ne_zero ha3 hab) hG)
    exact ((by fun_prop : Continuous fun x : ℝ => (1-a^2)*|1-x^2|).continuousAt).div
      ((by fun_prop : Continuous fun x : ℝ =>
        (1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2)).continuousAt) hG

/-- For `x ≥ √(1-α²)` the denominator in 14.15.22 is the square `(W + αx)²`. -/
theorem DegreeCoordinate.denominator_eq_sq {a x : ℝ} (hW : 0 ≤ x^2 - 1 + a^2) :
    (1+a^2)*x^2-1+a^2+2*a*x*Real.sqrt (x^2-1+a^2) = (Real.sqrt (x^2-1+a^2) + a*x)^2 := by
  have := Real.sq_sqrt hW
  linear_combination (-1) * this

/-- The right side of 14.15.22 decreases strictly on `[√(1-α²), 1)`. -/
theorem DegreeCoordinate.rhsRight_strictAntiOn {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (DegreeCoordinate.rhsRight a) (Ico (Real.sqrt (1 - a^2)) 1) := by
  have h0 := DegreeCoordinate.turningPoint_pos ha1 ha.le
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := h0.le.trans hx.1
    have hW := (DegreeCoordinate.turningPoint_le_iff hx0).1 hx.1
    refine (DegreeCoordinate.rhsRight_continuousAt ha.le ha1 hx.2.ne (by linarith) ?_
        ?_).continuousWithinAt
    · have := Real.sqrt_nonneg (x^2-1+a^2); linarith [lt_of_lt_of_le h0 hx.1]
    · rw [DegreeCoordinate.denominator_eq_sq hW]
      have : 0 < a * x := mul_pos ha (lt_of_lt_of_le h0 hx.1)
      have := Real.sqrt_nonneg (x^2-1+a^2)
      positivity
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 ≤ x := h0.le.trans hx.1.le
    rw [(DegreeCoordinate.rhsRight_hasDerivAt ha.le ha1 hx0 hx.1 hx.2.ne).deriv]
    have hW := (DegreeCoordinate.turningPoint_lt_iff ha.le ha1 hx0).1 hx.1
    exact div_neg_of_pos_of_neg (Real.sqrt_pos.2 hW) (by nlinarith [hx.2])

/-- The right side of 14.15.22 is negative on `(√(1-α²), 1)`. -/
theorem DegreeCoordinate.rhsRight_neg {a x : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hx0 : Real.sqrt (1 - a^2) < x)
    (hx1 : x < 1) : DegreeCoordinate.rhsRight a x < 0 := by
  rw [← DegreeCoordinate.rhsRight_turningPoint ha ha1]
  exact DegreeCoordinate.rhsRight_strictAntiOn ha ha1 ⟨le_rfl, by
    have := DegreeCoordinate.turningPoint_sq ha1 ha.le
    nlinarith [DegreeCoordinate.turningPoint_pos ha1 ha.le]⟩ ⟨hx0.le, hx1⟩ hx0

/-- `√(1-α²) ≤ 1`. -/
theorem DegreeCoordinate.turningPoint_le_one (a : ℝ) : Real.sqrt (1 - a^2) ≤ 1 := by
  rw [Real.sqrt_le_one]; nlinarith

/-- The right side of 14.15.22 increases strictly on `(1, ∞)`. -/
theorem DegreeCoordinate.rhsRight_strictMonoOn {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    StrictMonoOn (DegreeCoordinate.rhsRight a) (Ioi 1) := by
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivAt (DegreeCoordinate.rhsRight a)
      (Real.sqrt (x^2 - 1 + a^2) / (x^2 - 1)) x := fun x hx =>
    DegreeCoordinate.rhsRight_hasDerivAt ha ha1 (by linarith [show (1:ℝ) < x from hx])
      (lt_of_le_of_lt (DegreeCoordinate.turningPoint_le_one a) hx) (ne_of_gt hx)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  have hx : (1:ℝ) < x := hx
  exact div_pos (Real.sqrt_pos.2 (by nlinarith)) (by nlinarith)

/-- The right side of 14.15.22 tends to `∞`. -/
theorem DegreeCoordinate.rhsRight_tendsto_atTop {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (DegreeCoordinate.rhsRight a) atTop atTop := by
  set c := Real.sqrt (1 - a^2)
  have hc0 : 0 < c := DegreeCoordinate.turningPoint_pos ha1 ha
  have ha2 : 0 < 1 - a^2 := by nlinarith
  set k := 3 * (1 - a^2) / 16
  have hk : 0 < k := by positivity
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (- Real.log c + a/2 * Real.log k)
    Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hW0 : 0 ≤ x^2 - 1 + a^2 := by nlinarith
  set W := Real.sqrt (x^2 - 1 + a^2) with hWd
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWx : W ≤ x := by
    rw [hWd, Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : Real.log x - Real.log c ≤ Real.log ((x + W) / c) := by
    rw [← Real.log_div (by linarith) hc0.ne']
    exact Real.log_le_log (by positivity) (by gcongr; linarith)
  have hG : (1+a^2)*x^2-1+a^2+2*a*x*W = (W + a*x)^2 := DegreeCoordinate.denominator_eq_sq hW0
  have hGpos : 0 < (W + a*x)^2 := by
    have : 0 < W + a*x := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, add_zero]; exact Real.sqrt_pos.2 (by nlinarith)
      · positivity
    positivity
  have h2 : k ≤ (1-a^2)*|1-x^2|/((1+a^2)*x^2-1+a^2+2*a*x*W) := by
    rw [hG, le_div_iff₀ hGpos, abs_of_neg (by nlinarith)]
    have : (W + a*x)^2 ≤ 4 * x^2 := by
      have h5 : W + a*x ≤ 2*x := by nlinarith
      have h6 := pow_le_pow_left₀ (by positivity) h5 2
      linarith [show (2*x)^2 = 4*x^2 by ring]
    have : 3 * x^2 / 4 ≤ -(1 - x^2) := by nlinarith
    simp only [k]
    nlinarith [mul_le_mul_of_nonneg_left this ha2.le]
  have h3 : a/2 * Real.log k ≤ a/2 * Real.log ((1-a^2)*|1-x^2|/((1+a^2)*x^2-1+a^2+2*a*x*W)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hk h2) (by positivity)
  show Real.log x + (-Real.log c + a/2 * Real.log k) ≤ DegreeCoordinate.rhsRight a x
  unfold DegreeCoordinate.rhsRight
  linarith

/-- At `α = 0` the right side of 14.15.22 is positive for `x > 1`. -/
theorem DegreeCoordinate.rhsRight_pos_zero {x : ℝ} (hx : 1 < x) : 0 <
    DegreeCoordinate.rhsRight 0 x := by
  simp only [DegreeCoordinate.rhsRight]
  norm_num
  apply Real.log_pos
  have : 0 < Real.sqrt (x^2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  linarith

/-- The relation at `x = 1`. -/
theorem DegreeCoordinate.relation_one (a y : ℝ) : LegendreYRelation a 1 y ↔ y = 0 := by
  simp [LegendreYRelation]

/-- The relation for `x ≤ √(1-α²)`, `x ≠ 1`, through `L₁`. -/
theorem DegreeCoordinate.relation_left {a x y : ℝ} (hx1 : x ≠ 1) (hx0 : x ≤ Real.sqrt (1 - a^2)) :
    LegendreYRelation a x y ↔ a^2 ≤ y ∧ DegreeCoordinate.lhsLeft a (Real.sqrt (y - a^2)) =
        DegreeCoordinate.rhsLeft a x := by
  simp only [LegendreYRelation, hx1, hx0, ↓reduceIte]; rfl

/-- The left side of 14.15.22 through `L₂`. -/
theorem DegreeCoordinate.lhsRight_sqrt {a y : ℝ} (hy : y ≤ a^2) :
    Real.sqrt (a^2-y)+a/2*Real.log |y|-a*Real.log (Real.sqrt (a^2-y)+a)
      = DegreeCoordinate.lhsRight a (Real.sqrt (a^2-y)) := by
  unfold DegreeCoordinate.lhsRight
  rw [Real.sq_sqrt (by linarith), Real.log_abs, show a^2 - (a^2 - y) = y by ring]

/-- The relation for `x > √(1-α²)`, `x ≠ 1`, through `L₂`. -/
theorem DegreeCoordinate.relation_right {a x y : ℝ} (hx1 : x ≠ 1)
    (hx0 : ¬ x ≤ Real.sqrt (1 - a^2)) :
    LegendreYRelation a x y ↔ y ≤ a^2 ∧ (x < 1 → 0 < y) ∧ (1 < x → y < 0) ∧
      DegreeCoordinate.lhsRight a (Real.sqrt (a^2-y)) = DegreeCoordinate.rhsRight a x := by
  simp only [LegendreYRelation, hx1, hx0, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← DegreeCoordinate.lhsRight_sqrt h1]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [DegreeCoordinate.lhsRight_sqrt h1]; exact h4⟩

/-- Existence and uniqueness of the solution of 14.15.21–22. -/
theorem DegreeCoordinate.existsUnique {a x : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hx : 0 ≤ x) :
    (∃ y, LegendreYRelation a x y) ∧
      ∀ y₁ y₂, LegendreYRelation a x y₁ → LegendreYRelation a x y₂ → y₁ = y₂ := by
  have hc0 := DegreeCoordinate.turningPoint_pos ha1 ha
  have hc1 := DegreeCoordinate.turningPoint_le_one a
  by_cases h1 : x = 1
  · subst h1
    simp only [DegreeCoordinate.relation_one]
    exact ⟨⟨0, rfl⟩, fun y₁ y₂ h₁ h₂ => h₁.trans h₂.symm⟩
  by_cases h0 : x ≤ Real.sqrt (1 - a^2)
  · simp only [DegreeCoordinate.relation_left h1 h0]
    refine ⟨?_, fun y₁ y₂ h₁ h₂ => ?_⟩
    · obtain ⟨s, hs, hsv⟩ :=
          DegreeCoordinate.lhsLeft_surj ha (DegreeCoordinate.rhsLeft_nonneg ha ha1 hx h0)
      refine ⟨a^2 + s^2, by nlinarith, ?_⟩
      rw [show a^2 + s^2 - a^2 = s^2 by ring, Real.sqrt_sq hs, hsv]
    · have := (DegreeCoordinate.lhsLeft_strictMonoOn ha).injOn (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        (h₁.2.trans h₂.2.symm)
      have := (Real.sqrt_inj (by linarith [h₁.1]) (by linarith [h₂.1])).1 this
      linarith
  simp only [DegreeCoordinate.relation_right h1 h0]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · -- `√(1-α²) < x < 1`, so `α > 0`
    have ha0 : 0 < a := by
      rcases ha.eq_or_lt with rfl | h
      · exfalso; apply h0; simp; linarith
      · exact h
    have hv := DegreeCoordinate.rhsRight_neg ha0 ha1 (not_le.1 h0) hlt
    have hsl : ∀ y, 0 < y → y ≤ a^2 → Real.sqrt (a^2 - y) ∈ Ico 0 a := by
      intro y hy hya
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [Real.sqrt_lt' ha0]; linarith
    refine ⟨?_, fun y₁ y₂ h₁ h₂ => ?_⟩
    · obtain ⟨s₁, hs₁, hs₁a⟩ := (((DegreeCoordinate.lhsRight_tendsto_nhdsNE ha0).mono_left
        (nhdsWithin_mono _ (show Iio a ⊆ ({a}ᶜ : Set ℝ) from fun s (hs : s < a) =>
            ne_of_lt hs))).eventually
        (eventually_lt_atBot (DegreeCoordinate.rhsRight a x)) |>.and (Ioo_mem_nhdsLT ha0)).exists
      have hcont : ContinuousOn (DegreeCoordinate.lhsRight a) (Icc 0 s₁) :=
        (DegreeCoordinate.lhsRight_continuousOn a).mono fun s hs =>
          ⟨hs.1, ne_of_lt (lt_of_le_of_lt hs.2 hs₁a.2), by linarith [hs.1]⟩
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' hs₁a.1.le hcont
        (show DegreeCoordinate.rhsRight a x ∈
            Icc (DegreeCoordinate.lhsRight a s₁) (DegreeCoordinate.lhsRight a 0) from
          ⟨hs₁.le, by rw [DegreeCoordinate.lhsRight_zero]; exact hv.le⟩)
      have hsa : s < a := lt_of_le_of_lt hs.2 hs₁a.2
      refine ⟨a^2 - s^2, by nlinarith [hs.1], fun _ => by nlinarith [hs.1], fun h => absurd h
        (by linarith), ?_⟩
      rw [show a^2 - (a^2 - s^2) = s^2 by ring, Real.sqrt_sq hs.1, hsv]
    · have e₁ := h₁.2.1 hlt
      have e₂ := h₂.2.1 hlt
      have := (DegreeCoordinate.lhsRight_strictAntiOn ha0).injOn (hsl _ e₁ h₁.1) (hsl _ e₂ h₂.1)
        (h₁.2.2.2.trans h₂.2.2.2.symm)
      have := (Real.sqrt_inj (by linarith [h₁.1]) (by linarith [h₂.1])).1 this
      linarith
  · -- `x > 1`
    have hsr : ∀ y, y < 0 → Real.sqrt (a^2 - y) ∈ Ioi a := by
      intro y hy
      show a < Real.sqrt (a^2 - y)
      calc a = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
        _ < _ := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    refine ⟨?_, fun y₁ y₂ h₁ h₂ => ?_⟩
    · set v := DegreeCoordinate.rhsRight a x
      obtain ⟨s₁, hs₁a, hs₁⟩ : ∃ s₁, a < s₁ ∧ DegreeCoordinate.lhsRight a s₁ < v := by
        rcases ha.eq_or_lt with ha0 | ha0
        · subst ha0
          have hv := DegreeCoordinate.rhsRight_pos_zero hgt
          refine ⟨v/2, by positivity, ?_⟩
          simp only [DegreeCoordinate.lhsRight]; simp; linarith
        · obtain ⟨s₁, hs₁, hs₁a⟩ := (((DegreeCoordinate.lhsRight_tendsto_nhdsNE ha0).mono_left
            (nhdsWithin_mono _ (show Ioi a ⊆ ({a}ᶜ : Set ℝ) from fun s (hs : a < s) =>
                ne_of_gt hs))).eventually
            (eventually_lt_atBot v) |>.and self_mem_nhdsWithin).exists
          exact ⟨s₁, hs₁a, hs₁⟩
      obtain ⟨s₂, hs₂, hs₂a⟩ :=
          ((DegreeCoordinate.lhsRight_tendsto_atTop ha).eventually (eventually_gt_atTop v)
        |>.and (eventually_ge_atTop s₁)).exists
      have hcont : ContinuousOn (DegreeCoordinate.lhsRight a) (Icc s₁ s₂) :=
        (DegreeCoordinate.lhsRight_continuousOn a).mono fun s hs =>
          ⟨by linarith [hs.1], ne_of_gt (lt_of_lt_of_le hs₁a hs.1), by linarith [hs.1]⟩
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc hs₂a hcont ⟨hs₁.le, hs₂.le⟩
      have hsa : a < s := lt_of_lt_of_le hs₁a hs.1
      refine ⟨a^2 - s^2, by nlinarith, fun h => absurd h (by linarith), fun _ => by nlinarith, ?_⟩
      rw [show a^2 - (a^2 - s^2) = s^2 by ring, Real.sqrt_sq (by linarith), hsv]
    · have e₁ := h₁.2.2.1 hgt
      have e₂ := h₂.2.2.1 hgt
      have := (DegreeCoordinate.lhsRight_strictMonoOn ha).injOn (hsr _ e₁) (hsr _ e₂)
        (h₁.2.2.2.trans h₂.2.2.2.symm)
      have := (Real.sqrt_inj (by linarith [h₁.1]) (by linarith [h₂.1])).1 this
      linarith

end DLMF.Legendre
end
