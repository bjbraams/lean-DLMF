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

/-!
# Order coordinates for Legendre turning points

The parameters and implicitly defined coordinates of the large-order and large-degree uniform
approximations of DLMF §14.15(ii) and §14.15(iv), and the existence, uniqueness and monotonicity
of the order coordinate `η`.

## Main definitions

* `legendreOrderAlpha`, `legendreOrderP`, `legendreOrderRho`: the quantities `α`, `p`, `ρ` of the
  large-order expansions (DLMF 14.15.5–14.15.7).
* `LegendreEtaRelation`, `legendreOrderEta`: the relation of DLMF 14.15.10 and the variable `η`
  chosen as its positive solution.
* `legendreDegreeAlpha`, `legendreDegreeBeta`: the quantities `α`, `β` of the large-degree
  expansions (DLMF 14.15.19, 14.15.20).
* `LegendreYRelation`, `legendreDegreeY`: the relations of DLMF 14.15.21–14.15.22 and the
  variable `y` chosen as their solution.

## Main results

* `legendreOrderEta_spec`, `legendreOrderEta_bijective`: for `0 ≤ α < 1` and `x > 1`, `η` is the
  unique positive solution of DLMF 14.15.10, and `x ↦ η` is a strictly decreasing bijection of
  `(1,∞)` onto `(0,∞)` (DLMF §14.15(ii)).

## Implementation notes

Since DLMF defines `η` only implicitly, `legendreOrderEta` is a chosen solution;
`legendreOrderEta_spec` gives the defining relation and uniqueness. Helper names live in the
namespaces `OrderEta` and `DegreeCoordinate`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics

open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.15.5: the ratio `α = (ν+1/2)/μ` used in the large-order uniform expansions
14.15.4–14.15.10. -/
@[expose,
  dlmf 14.15.E5]
def legendreOrderAlpha (ν μ : ℝ) : ℝ :=
  (ν+1/2)/μ

/-- The defining equation of `legendreOrderAlpha`. -/
theorem legendreOrderAlpha_def (ν μ : ℝ) :
    legendreOrderAlpha ν μ = (ν+1/2)/μ := rfl

/-- DLMF 14.15.6: the auxiliary variable `p = x/(α²x² + 1 − α²)^{1/2}` of the large-order expansion
14.15.4. -/
@[expose,
  dlmf 14.15.E6]
def legendreOrderP (α x : ℝ) : ℝ :=
  x/Real.sqrt (α^2*x^2+1-α^2)

/-- The defining equation of `legendreOrderP`. -/
theorem legendreOrderP_def (α x : ℝ) :
    legendreOrderP α x = x/Real.sqrt (α^2*x^2+1-α^2) := rfl

/-- DLMF 14.15.7: the exponent `ρ = ½ ln((1+p)/(1−p)) + (α/2) ln((1−αp)/(1+αp))`, with `p` from
14.15.6, of the large-order expansion 14.15.4. -/
@[expose,
  dlmf 14.15.E7]
def legendreOrderRho (α x : ℝ) : ℝ :=
  let p:=legendreOrderP α x; Real.log ((1+p)/(1-p))/2+α/2*Real.log ((1-α*p)/(1+α*p))

/-- The defining equation of `legendreOrderRho`. -/
theorem legendreOrderRho_def (α x : ℝ) :
    legendreOrderRho α x =
      let p:=legendreOrderP α x; Real.log ((1+p)/(1-p))/2+α/2*Real.log ((1-α*p)/(1+α*p)) := rfl

/-- DLMF 14.15.10: the relation `α ln((α²+η²)^{1/2} + α) − α ln η − (α²+η²)^{1/2} = ½ ln(((1+α²)x² +
1 − α² − 2x(α²x² − α² + 1)^{1/2})/((x²−1)(1−α²))) + (α/2) ln((α²(2x²−1) + 1 + 2αx(α²x² − α² +
1)^{1/2})/(1−α²))` defining `η` in 14.15.8–14.15.9. -/
@[expose,
  dlmf 14.15.E10]
def LegendreEtaRelation (α x η : ℝ) : Prop :=
  α*Real.log (Real.sqrt (α^2+η^2)+α)-α*Real.log η-Real.sqrt (α^2+η^2) =
      Real.log (((1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1))/((x^2-1)*(1-α^2)))/2+α/2*Real.log
      ((α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))/(1-α^2))

/-- The defining property of `LegendreEtaRelation`. -/
theorem legendreEtaRelation_iff (α x η : ℝ) :
    LegendreEtaRelation α x η ↔
      α*Real.log (Real.sqrt (α^2+η^2)+α)-α*Real.log η-Real.sqrt (α^2+η^2) =
          Real.log (((1+α^2)*x^2+1-α^2-2*x*Real.sqrt
            (α^2*x^2-α^2+1))/((x^2-1)*(1-α^2)))/2+α/2*Real.log
          ((α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))/(1-α^2)) := Iff.rfl

/-- DLMF 14.15.10: the variable `η`, chosen as a positive solution of `LegendreEtaRelation α x η`
(unique for `0 ≤ α < 1`, `x > 1`; see `legendreOrderEta_spec`). -/
@[expose,
  dlmf 14.15.E10]
def legendreOrderEta (α x : ℝ) : ℝ :=
  Classical.epsilon (fun η : ℝ => 0 < η ∧ LegendreEtaRelation α x η)

/-- The defining equation of `legendreOrderEta`. -/
theorem legendreOrderEta_def (α x : ℝ) :
    legendreOrderEta α x = Classical.epsilon (fun η : ℝ => 0 < η ∧ LegendreEtaRelation α x η) := rfl

/-- The left side of DLMF 14.15.10 as a function of `η`. -/
@[expose]
noncomputable def OrderEta.lhs (α η : ℝ) : ℝ :=
  α*Real.log (Real.sqrt (α^2+η^2)+α)-α*Real.log η-Real.sqrt (α^2+η^2)

/-- The defining equation of `lhs`. -/
theorem OrderEta.lhs_def (α η : ℝ) :
    lhs α η = α*Real.log (Real.sqrt (α^2+η^2)+α)-α*Real.log η-Real.sqrt (α^2+η^2) := rfl

/-- `L'(η) = -√(α²+η²)/η`. -/
theorem OrderEta.lhs_hasDerivAt {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    HasDerivAt (OrderEta.lhs α) (-(Real.sqrt (α^2+η^2)/η)) η := by
  have hp : 0 < α^2+η^2 := by positivity
  set s := Real.sqrt (α^2+η^2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s^2 = α^2+η^2 := Real.sq_sqrt hp.le
  have hsd : HasDerivAt (fun η => Real.sqrt (α^2+η^2)) (2*η/(2*s)) η := by
    have : HasDerivAt (fun η : ℝ => α^2+η^2) (2*η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (α^2)
    exact this.sqrt hp.ne'
  have hsa : 0 < s + α := by linarith
  have h := ((((hsd.add_const α).log hsa.ne').const_mul α).sub
    ((Real.hasDerivAt_log hη.ne').const_mul α)).sub hsd
  convert h using 1
  · funext y; simp only [OrderEta.lhs, Pi.sub_apply]
  · rw [← hs]
    field_simp
    linear_combination (-s) * hs2

/-- `L` decreases strictly on `(0, ∞)`. -/
theorem OrderEta.lhs_strictAntiOn {α : ℝ} (hα : 0 ≤ α) : StrictAntiOn (OrderEta.lhs α) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun η hη => (OrderEta.lhs_hasDerivAt hα hη).continuousAt.continuousWithinAt) fun η hη => ?_
  rw [interior_Ioi] at hη
  have hη : (0:ℝ) < η := hη
  rw [(OrderEta.lhs_hasDerivAt hα hη).deriv, neg_lt_zero]
  have : 0 < Real.sqrt (α^2+η^2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- `L → ∞` as `η → 0⁺` when `α > 0`. -/
theorem OrderEta.lhs_tendsto_zero {α : ℝ} (hα : 0 < α) : Tendsto (OrderEta.lhs α)
    (𝓝[>] 0) atTop := by
  have hg : ContinuousAt
      (fun η : ℝ => α*Real.log (Real.sqrt (α^2+η^2)+α) - Real.sqrt (α^2+η^2)) 0 := by
    have h : Real.sqrt (α^2+0^2)+α ≠ 0 := by positivity
    fun_prop (disch := exact h)
  have := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (show -α < 0 by linarith)).atTop_add
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  refine this.congr fun η => ?_
  simp only [OrderEta.lhs]; ring

/-- `L → -∞` as `η → ∞`. -/
theorem OrderEta.lhs_tendsto_atTop {α : ℝ} (hα : 0 ≤ α) : Tendsto (OrderEta.lhs α) atTop atBot := by
  have hb : ∀ᶠ η in atTop, OrderEta.lhs α η ≤ α*Real.log 3 - η := by
    filter_upwards [eventually_ge_atTop (α+1)] with η hη
    have hη0 : 0 < η := by linarith
    have hp : 0 < α^2+η^2 := by positivity
    set s := Real.sqrt (α^2+η^2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hp
    have hs2 : s^2 = α^2+η^2 := Real.sq_sqrt hp.le
    have hsη : η ≤ s := by nlinarith
    have hsle : s ≤ η + α := by nlinarith
    have hsa : 0 < s + α := by linarith
    have hl : Real.log (s+α) - Real.log η ≤ Real.log 3 := by
      rw [← Real.log_div hsa.ne' hη0.ne']
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hη0]; linarith)
    simp only [OrderEta.lhs]
    rw [← hs]
    nlinarith
  exact tendsto_atBot_mono' _ hb (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)

/-- The right side of DLMF 14.15.10 as a function of `x`. -/
@[expose]
noncomputable def OrderEta.rhs (α x : ℝ) : ℝ :=
  Real.log (((1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1))/((x^2-1)*(1-α^2)))/2+α/2*Real.log
      ((α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))/(1-α^2))

/-- The defining equation of `rhs`. -/
theorem OrderEta.rhs_def (α x : ℝ) :
    rhs α x =
      Real.log (((1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1))/((x^2-1)*(1-α^2)))/2+α/2*Real.log
          ((α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))/(1-α^2)) := rfl

/-- DLMF 14.15.10: for `0 ≤ α < 1` and `x > 1`, `η = legendreOrderEta α x` is positive, satisfies
`LegendreEtaRelation α x η`, and is the unique positive solution. -/
@[dlmf 14.15.E10]
theorem legendreOrderEta_spec {α x : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hx : 1 < x) :
    0 < legendreOrderEta α x ∧ LegendreEtaRelation α x (legendreOrderEta α x) ∧ ∀ η : ℝ, 0 < η →
        LegendreEtaRelation α x η → η=legendreOrderEta α x := by
  have hrel : ∀ η, LegendreEtaRelation α x η ↔ OrderEta.lhs α η = OrderEta.rhs α x :=
      fun η => Iff.rfl
  have hex : ∃ η : ℝ, 0 < η ∧ LegendreEtaRelation α x η := by
    rcases hα.lt_or_eq with hα | hα
    · obtain ⟨η, hη, h⟩ := DoubleZeroSqrt.exists_eq_of_tendsto (f := fun η => -OrderEta.lhs α η)
        (fun η hη => (OrderEta.lhs_hasDerivAt hα.le hη).continuousAt.neg.continuousWithinAt)
        (tendsto_neg_atTop_atBot.comp (OrderEta.lhs_tendsto_zero hα))
        (tendsto_neg_atBot_atTop.comp (OrderEta.lhs_tendsto_atTop hα.le)) (-OrderEta.rhs α x)
      exact ⟨η, hη, (hrel η).2 (by simpa using h)⟩
    · subst hα
      have h1 : 0 < x - 1 := by linarith
      have h2 : 0 < x + 1 := by linarith
      have hq : ((1+0^2)*x^2+1-0^2-2*x*Real.sqrt (0^2*x^2-0^2+1))/((x^2-1)*(1-0^2))
          = (x-1)/(x+1) := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
          zero_add, Real.sqrt_one, add_zero, mul_one]
        rw [div_eq_div_iff (by nlinarith) h2.ne']; ring
      have hlt : Real.log ((x-1)/(x+1)) < 0 :=
        Real.log_neg (by positivity) (by rw [div_lt_one h2]; linarith)
      refine ⟨-(Real.log ((x-1)/(x+1))/2), by linarith, ?_⟩
      simp only [LegendreEtaRelation]
      rw [hq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_mul,
        sub_zero]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
      ring
  have hs := Classical.epsilon_spec hex
  refine ⟨hs.1, hs.2, fun η hη h => ?_⟩
  exact (OrderEta.lhs_strictAntiOn hα).injOn hη hs.1 (((hrel η).1 h).trans ((hrel _).1 hs.2).symm)

/-- The first logarithm argument in DLMF 14.15.10 is positive for `x > 1`. -/
theorem OrderEta.logArg_pos {α x : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hx : 1 < x) :
    0 < (1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1) := by
  have hB : 0 < 1 - α^2 := by nlinarith
  have hW : Real.sqrt (α^2*x^2-α^2+1) ^ 2 = α^2*x^2-α^2+1 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg x)])
  set W := Real.sqrt (α^2*x^2-α^2+1)
  have hNN : ((1+α^2)*x^2+1-α^2-2*x*W) * ((1+α^2)*x^2+1-α^2+2*x*W)
      = (1-α^2)^2*(x^2-1)^2 := by
    linear_combination (-4*x^2) * hW
  have hx2 : 0 < x^2 - 1 := by nlinarith
  have hp : 0 < ((1+α^2)*x^2+1-α^2-2*x*W) * ((1+α^2)*x^2+1-α^2+2*x*W) := by
    rw [hNN]; positivity
  have hsum : 0 < ((1+α^2)*x^2+1-α^2-2*x*W) + ((1+α^2)*x^2+1-α^2+2*x*W) := by
    nlinarith [sq_nonneg x, sq_nonneg α]
  by_contra h
  push Not at h
  nlinarith

/-- `R'(x) = √(α²x²-α²+1)/(x²-1)`. -/
theorem OrderEta.rhs_hasDerivAt {α x : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hx : 1 < x) :
    HasDerivAt (OrderEta.rhs α) (Real.sqrt (α^2*x^2-α^2+1)/(x^2-1)) x := by
  have hB : 0 < 1 - α^2 := by nlinarith
  have hx2 : 0 < x^2 - 1 := by nlinarith
  have hWp : 0 < α^2*x^2-α^2+1 := by nlinarith [mul_nonneg (sq_nonneg α) hx2.le]
  set W := Real.sqrt (α^2*x^2-α^2+1) with hWdef
  have hW0 : 0 < W := Real.sqrt_pos.2 hWp
  have hW : W^2 = α^2*x^2-α^2+1 := Real.sq_sqrt hWp.le
  have hN := OrderEta.logArg_pos hα hα1 hx
  have hP : 0 < α^2*(2*x^2-1)+1+2*α*x*W := by
    have : 0 ≤ α*x*W := by positivity
    nlinarith [mul_nonneg (sq_nonneg α) hx2.le]
  have hWd : HasDerivAt (fun x => Real.sqrt (α^2*x^2-α^2+1)) (α^2*(2*x)/(2*W)) x := by
    have : HasDerivAt (fun x => α^2*x^2-α^2+1) (α^2*(2*x)) x := by
      simpa using (((hasDerivAt_pow 2 x).const_mul (α^2)).sub_const (α^2)).add_const 1
    exact this.sqrt hWp.ne'
  have hNd : HasDerivAt (fun x => (1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1))
      ((1+α^2)*(2*x) - (2*W + 2*x*(α^2*(2*x)/(2*W)))) x := by
    have h1 : HasDerivAt (fun x => (1+α^2)*x^2) ((1+α^2)*(2*x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1+α^2)
    have h2 := ((hasDerivAt_id x).const_mul 2).mul hWd
    simp only [id, mul_one] at h2
    have := ((h1.add_const 1).sub_const (α^2)).sub h2
    convert this using 1
  have hDd : HasDerivAt (fun x : ℝ => (x^2-1)*(1-α^2)) ((2*x)*(1-α^2)) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const 1).mul_const (1-α^2)
  have hPd : HasDerivAt (fun x => α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))
      (α^2*(2*(2*x)) + (2*α*W + 2*α*x*(α^2*(2*x)/(2*W)))) x := by
    have h1 : HasDerivAt (fun x => α^2*(2*x^2-1)) (α^2*(2*(2*x))) x := by
      simpa using (((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).const_mul (α^2)
    have h2 := ((hasDerivAt_id x).const_mul (2*α)).mul hWd
    simp only [id, mul_one] at h2
    have := (h1.add_const 1).add h2
    convert this using 1
  have hL1 := ((hNd.div hDd (by positivity)).log (div_pos hN (by positivity)).ne').div_const 2
  have hL2 := ((hPd.div_const (1-α^2)).log (div_pos hP hB).ne').const_mul (α/2)
  have := hL1.add hL2
  convert this using 1
  · funext y; simp [OrderEta.rhs]
  · simp only [Pi.div_apply]
    rw [← hWdef]
    have hN2 : x^2*(1+α^2)+1-α^2-W*x*2 ≠ 0 := by
      rw [← hWdef] at hN; linarith
    have hP2 : α^2*(x^2*2-1)+1+W*x*α*2 ≠ 0 := by linarith
    field_simp
    field_simp
    linear_combination (-4*W^2*α*x^2 + W*(2*α^3*x^3 - 2*α^3*x - 2*α^2*x^3 - 2*x) + α^4*x^4
      - α^4*x^2 - α^2*x^4 + α^2*x^2) * hW

/-- Rationalized form of the first logarithm argument. -/
theorem OrderEta.logArg_ratio {α x : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hx : 1 < x) :
    ((1+α^2)*x^2+1-α^2-2*x*Real.sqrt (α^2*x^2-α^2+1))/((x^2-1)*(1-α^2))
      = (1-α^2)*(x^2-1)/((1+α^2)*x^2+1-α^2+2*x*Real.sqrt (α^2*x^2-α^2+1)) := by
  have hB : 0 < 1 - α^2 := by nlinarith
  have hx2 : 0 < x^2 - 1 := by nlinarith
  have hW : Real.sqrt (α^2*x^2-α^2+1) ^ 2 = α^2*x^2-α^2+1 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg x)])
  have hT : 0 < (1+α^2)*x^2+1-α^2+2*x*Real.sqrt (α^2*x^2-α^2+1) := by
    have := Real.sqrt_nonneg (α^2*x^2-α^2+1)
    nlinarith [sq_nonneg α]
  rw [div_eq_div_iff (by positivity) hT.ne']
  linear_combination (-4*x^2) * hW

/-- `R → -∞` as `x → 1⁺`. -/
theorem OrderEta.rhs_tendsto_one {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (OrderEta.rhs α) (𝓝[>] (1:ℝ)) atBot := by
  have hB : 0 < 1 - α^2 := by nlinarith
  set T : ℝ → ℝ := fun x => (1+α^2)*x^2+1-α^2+2*x*Real.sqrt (α^2*x^2-α^2+1) with hTdef
  have hT1 : Tendsto T (𝓝 1) (𝓝 4) := by
    have hc : Continuous T := by rw [hTdef]; fun_prop
    have e : T 1 = 4 := by
      simp only [hTdef]
      rw [show α^2*(1:ℝ)^2-α^2+1 = 1 by ring, Real.sqrt_one]; ring
    rw [← e]; exact hc.tendsto 1
  have hnum : Tendsto (fun x : ℝ => (1-α^2)*(x^2-1)) (𝓝 1) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => (1-α^2)*(x^2-1) := by fun_prop
    have h := hc.tendsto 1
    rwa [show (1-α^2)*((1:ℝ)^2-1) = 0 by ring] at h
  have harg : Tendsto (fun x => (1-α^2)*(x^2-1) / T x) (𝓝[>] (1:ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := hnum.div hT1 (by norm_num)
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : (1:ℝ) < x := hx
      have hx2 : 0 < x^2 - 1 := by nlinarith
      have hTx : 0 < T x := by
        have := Real.sqrt_nonneg (α^2*x^2-α^2+1)
        simp only [hTdef]; nlinarith [sq_nonneg α]
      exact div_pos (by positivity) hTx
  have hl := (Real.tendsto_log_nhdsGT_zero.comp harg).atBot_div_const (show (0:ℝ) < 2 by norm_num)
  have h2 : ContinuousAt
      (fun x : ℝ => α/2*Real.log
      ((α^2*(2*x^2-1)+1+2*α*x*Real.sqrt (α^2*x^2-α^2+1))/(1-α^2))) 1 := by
    have hP : (α^2*(2*1^2-1)+1+2*α*1*Real.sqrt (α^2*1^2-α^2+1))/(1-α^2) ≠ 0 := by
      rw [show α^2*(1:ℝ)^2-α^2+1 = 1 by ring, Real.sqrt_one]
      exact div_ne_zero (by nlinarith) hB.ne'
    have hB' : (1:ℝ) - α^2 ≠ 0 := hB.ne'
    fun_prop (disch := assumption)
  refine (hl.atBot_add (h2.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp, OrderEta.rhs]
  rw [OrderEta.logArg_ratio hα hα1 hx]

/-- `R → ∞` as `x → ∞` when `α > 0`. -/
theorem OrderEta.rhs_tendsto_atTop {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (OrderEta.rhs α) atTop atTop := by
  have hB : 0 < 1 - α^2 := by nlinarith
  have hb : ∀ᶠ x in atTop, Real.log ((1-α^2)/8)/2 + α/2*Real.log (α^2*x^2) ≤ OrderEta.rhs α x := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx1 : (1:ℝ) < x := by linarith
    have hx2 : 0 < x^2 - 1 := by nlinarith
    have hWp : 0 ≤ α^2*x^2-α^2+1 := by nlinarith [mul_nonneg (sq_nonneg α) hx2.le]
    set W := Real.sqrt (α^2*x^2-α^2+1) with hWdef
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have hW : W^2 = α^2*x^2-α^2+1 := Real.sq_sqrt hWp
    have hWx : W ≤ x := by nlinarith
    have hT : 0 < (1+α^2)*x^2+1-α^2+2*x*W := by nlinarith [sq_nonneg α]
    have hP : 0 < α^2*(2*x^2-1)+1+2*α*x*W := by
      have : 0 ≤ α*x*W := by positivity
      nlinarith [mul_nonneg (sq_nonneg α) hx2.le]
    have h1 : Real.log ((1-α^2)/8) ≤ Real.log ((1-α^2)*(x^2-1)/((1+α^2)*x^2+1-α^2+2*x*W)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by norm_num) hT]
      have hxW : x * W ≤ x^2 := by nlinarith
      have hTle : (1+α^2)*x^2+1-α^2+2*x*W ≤ 8*(x^2-1) := by
        nlinarith [mul_nonneg hB.le (show (0:ℝ) ≤ x^2 - 1 by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hTle hB.le]
    have h2 : Real.log (α^2*x^2) ≤ Real.log ((α^2*(2*x^2-1)+1+2*α*x*W)/(1-α^2)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ hB]
      have : 0 ≤ α*x*W := by positivity
      nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg x),
          mul_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg x)) (sq_nonneg α),
          mul_nonneg (sq_nonneg α) hx2.le]
    simp only [OrderEta.rhs]
    rw [OrderEta.logArg_ratio hα.le hα1 hx1, ← hWdef]
    nlinarith
  refine tendsto_atTop_mono' _ hb (tendsto_atTop_add_const_left _ _ ?_)
  refine (Real.tendsto_log_atTop.comp ?_).const_mul_atTop (by positivity)
  exact (tendsto_pow_atTop (two_ne_zero)).const_mul_atTop (by positivity)

/-- `L` at `α = 0`. -/
theorem OrderEta.lhs_zero (b : ℝ) (hb : 0 < b) : OrderEta.lhs 0 b = -b := by
  simp [OrderEta.lhs, Real.sqrt_sq hb.le]

/-- `R` at `α = 0`. -/
theorem OrderEta.rhs_zero {x : ℝ} (hx : 1 < x) : OrderEta.rhs 0 x = Real.log ((x-1)/(x+1))/2 := by
  have h2 : 0 < x + 1 := by linarith
  simp only [OrderEta.rhs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero,
    zero_add, Real.sqrt_one, add_zero, mul_one, zero_div, one_mul]
  rw [show (x^2+1-2*x)/(x^2-1) = (x-1)/(x+1) by
    rw [div_eq_div_iff (by nlinarith) h2.ne']; ring]

/-- Eventually `R(x) > L(b)` for every `b > 0`. -/
theorem OrderEta.rhs_eventually_gt {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, OrderEta.lhs α b < OrderEta.rhs α x := by
  rcases hα.lt_or_eq with hα | hα
  · exact (OrderEta.rhs_tendsto_atTop hα hα1).eventually (eventually_gt_atTop _)
  · subst hα
    rw [OrderEta.lhs_zero b hb]
    have hq : Tendsto (fun x : ℝ => 1 - 2/(x+1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_id))
    rw [sub_zero] at hq
    have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const 2
    rw [Real.log_one, zero_div] at hl
    filter_upwards [hl.eventually (lt_mem_nhds (show -b < 0 by linarith)), eventually_gt_atTop 1]
      with x hx hx1
    rw [OrderEta.rhs_zero hx1]
    simp only [Function.comp] at hx
    rwa [show (x-1)/(x+1) = 1 - 2/(x+1) by field_simp; ring]

/-- One-to-one correspondence and endpoint behavior in DLMF 14.15(ii). -/
theorem legendreOrderEta_bijective {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    Set.BijOn (legendreOrderEta α) (Ioi 1) (Ioi 0) ∧ StrictAntiOn (legendreOrderEta α) (Ioi 1) ∧
        Tendsto (legendreOrderEta α) (𝓝[>] 1) atTop ∧ Tendsto (legendreOrderEta α) atTop (𝓝 0) := by
  have hE : ∀ x ∈ Ioi (1:ℝ), 0 < legendreOrderEta α x ∧
      OrderEta.lhs α (legendreOrderEta α x) = OrderEta.rhs α x :=
    fun x hx => ⟨(legendreOrderEta_spec hα hα1 hx).1, (legendreOrderEta_spec hα hα1 hx).2.1⟩
  have hL := OrderEta.lhs_strictAntiOn hα
  have hRc : ContinuousOn (OrderEta.rhs α) (Ioi 1) :=
    fun x hx => (OrderEta.rhs_hasDerivAt hα hα1 hx).continuousAt.continuousWithinAt
  have hR : StrictMonoOn (OrderEta.rhs α) (Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) hRc fun x hx => ?_
    rw [interior_Ioi] at hx
    have hx : (1:ℝ) < x := hx
    rw [(OrderEta.rhs_hasDerivAt hα hα1 hx).deriv]
    have hx2 : 0 < x^2 - 1 := by nlinarith
    have : 0 < Real.sqrt (α^2*x^2-α^2+1) :=
      Real.sqrt_pos.2 (by nlinarith [mul_nonneg (sq_nonneg α) hx2.le])
    positivity
  have hanti : StrictAntiOn (legendreOrderEta α) (Ioi 1) := by
    intro x hx y hy hxy
    have h1 := hR hx hy hxy
    rw [← (hE x hx).2, ← (hE y hy).2] at h1
    exact (hL.lt_iff_gt (hE x hx).1 (hE y hy).1).1 h1
  have hI : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioi (1:ℝ) := self_mem_nhdsWithin
  refine ⟨⟨fun x hx => (hE x hx).1, hanti.injOn, fun e he => ?_⟩, hanti, ?_, ?_⟩
  · have he : (0:ℝ) < e := he
    obtain ⟨a, ha, haI⟩ := (((OrderEta.rhs_tendsto_one hα hα1).eventually
      (eventually_lt_atBot (OrderEta.lhs α e))).and hI).exists
    obtain ⟨b, hb, hab⟩ :=
        ((OrderEta.rhs_eventually_gt hα hα1 he).and (eventually_ge_atTop a)).exists
    have hsub : Icc a b ⊆ Ioi (1:ℝ) := fun x hx => lt_of_lt_of_le haI hx.1
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hab (hRc.mono hsub) ⟨ha.le, hb.le⟩
    exact ⟨c, hsub hc, ((legendreOrderEta_spec hα hα1 (hsub hc)).2.2 e he hcy.symm).symm⟩
  · refine tendsto_atTop.2 fun M => ?_
    have hM : (0:ℝ) < max M 1 := lt_max_of_lt_right one_pos
    filter_upwards [(OrderEta.rhs_tendsto_one hα hα1).eventually
      (eventually_lt_atBot (OrderEta.lhs α (max M 1))), hI] with x hx hxI
    rw [← (hE x hxI).2] at hx
    exact (le_max_left _ _).trans ((hL.lt_iff_gt (hE x hxI).1 hM).1 hx).le
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact ha.trans (hE x hx).1
    · filter_upwards [OrderEta.rhs_eventually_gt hα hα1 hb, eventually_gt_atTop 1] with x hx hxI
      rw [← (hE x hxI).2] at hx
      exact (hL.lt_iff_gt hb (hE x hxI).1).1 hx

/-- DLMF 14.15.19: the ratio `α = μ/(ν+1/2)` used in the large-degree uniform expansions
14.15.15–14.15.22. -/
@[expose,
  dlmf 14.15.E19]
def legendreDegreeAlpha (ν μ : ℝ) : ℝ :=
  μ/(ν+1/2)

/-- The defining equation of `legendreDegreeAlpha`. -/
theorem legendreDegreeAlpha_def (ν μ : ℝ) :
    legendreDegreeAlpha ν μ = μ/(ν+1/2) := rfl

/-- DLMF 14.15.20: the normalizing factor `β = e^μ ((ν−μ+1/2)/(ν+μ+1/2))^{ν/2+1/4} ((ν+1/2)² −
μ²)^{−μ/2}` of the large-degree expansions 14.15.15–14.15.18. -/
@[expose,
  dlmf 14.15.E20]
def legendreDegreeBeta (ν μ : ℝ) : ℝ :=
  Real.exp μ*((ν-μ+1/2)/(ν+μ+1/2))^(ν/2+1/4)*((ν+1/2)^2-μ^2)^(-μ/2)

/-- The defining equation of `legendreDegreeBeta`. -/
theorem legendreDegreeBeta_def (ν μ : ℝ) :
    legendreDegreeBeta ν μ = Real.exp μ*((ν-μ+1/2)/(ν+μ+1/2))^(ν/2+1/4)*((ν+1/2)^2-μ^2)^(-μ/2) :=
  rfl

/-- LegendreYRelation. For `x ≥ √(1−α²)` the equation 14.15.22 has a root in `(0, α²)` and one
in `(−∞, 0)` whenever its right side is negative; DLMF's `y` decreases through `0` at `x = 1`, so
the sign conditions `x < 1 → 0 < y` and `1 < x → y < 0` select it (at
`α = 0.6`, `x = 0.9` both `y = 0.177237` and `y = −0.116411` solve the equation). -/
@[expose,
  dlmf 14.15.E21, dlmf 14.15.E22]
def LegendreYRelation (α x y : ℝ) : Prop :=
  if x=1 then y=0 else if x ≤ Real.sqrt (1-α^2) then α^2 ≤ y ∧
      Real.sqrt (y-α^2)-α*Real.arctan (Real.sqrt (y-α^2)/α)=Real.arccos
      (x/Real.sqrt (1-α^2))-α/2*Real.arccos (((1+α^2)*x^2-1+α^2)/((1-α^2)*(1-x^2))) else y ≤ α^2 ∧
      (x < 1 → 0 < y) ∧ (1 < x → y < 0) ∧
      Real.sqrt (α^2-y)+α/2*Real.log |y|-α*Real.log (Real.sqrt (α^2-y)+α)=Real.log
      ((x+Real.sqrt (x^2-1+α^2))/Real.sqrt (1-α^2))+α/2*Real.log
      ((1-α^2)*|1-x^2|/((1+α^2)*x^2-1+α^2+2*α*x*Real.sqrt (x^2-1+α^2)))

/-- The defining property of `LegendreYRelation`. -/
theorem legendreYRelation_iff (α x y : ℝ) :
    LegendreYRelation α x y ↔
      if x=1 then y=0 else if x ≤ Real.sqrt (1-α^2) then α^2 ≤ y ∧
          Real.sqrt (y-α^2)-α*Real.arctan (Real.sqrt (y-α^2)/α)=Real.arccos
          (x/Real.sqrt (1-α^2))-α/2*Real.arccos (((1+α^2)*x^2-1+α^2)/((1-α^2)*(1-x^2))) else y ≤
            α^2 ∧
          (x < 1 → 0 < y) ∧ (1 < x → y < 0) ∧
          Real.sqrt (α^2-y)+α/2*Real.log |y|-α*Real.log (Real.sqrt (α^2-y)+α)=Real.log
          ((x+Real.sqrt (x^2-1+α^2))/Real.sqrt (1-α^2))+α/2*Real.log
          ((1-α^2)*|1-x^2|/((1+α^2)*x^2-1+α^2+2*α*x*Real.sqrt (x^2-1+α^2))) := Iff.rfl

/-- DLMF 14.15.21–14.15.22: the variable `y`, chosen as a solution of `LegendreYRelation α x y`
(unique for `0 ≤ α < 1`, `x ≥ 0`; see `legendreDegreeY_spec`). -/
@[expose]
def legendreDegreeY (α x : ℝ) : ℝ :=
  Classical.epsilon (LegendreYRelation α x)

/-- The defining equation of `legendreDegreeY`. -/
theorem legendreDegreeY_def (α x : ℝ) :
    legendreDegreeY α x = Classical.epsilon (LegendreYRelation α x) := rfl

/-- Left side of 14.15.21 in the variable `s = √(y - α²)`. -/
@[expose]
noncomputable def DegreeCoordinate.lhsLeft (a s : ℝ) : ℝ := s - a * Real.arctan (s / a)

/-- The defining equation of `lhsLeft`. -/
theorem DegreeCoordinate.lhsLeft_def (a s : ℝ) :
    lhsLeft a s = s - a * Real.arctan (s / a) := rfl

/-- Left side of 14.15.22 in the variable `s = √(α² - y)`. -/
@[expose]
noncomputable def DegreeCoordinate.lhsRight (a s : ℝ) : ℝ := s + a/2 * Real.log (a^2 - s^2) - a *
    Real.log (s + a)

/-- The defining equation of `lhsRight`. -/
theorem DegreeCoordinate.lhsRight_def (a s : ℝ) :
    lhsRight a s =
      s + a/2 * Real.log (a^2 - s^2) - a *
        Real.log (s + a) := rfl

/-- `L₁` is continuous. -/
theorem DegreeCoordinate.lhsLeft_continuous (a : ℝ) : Continuous (DegreeCoordinate.lhsLeft a) := by
  unfold DegreeCoordinate.lhsLeft
  exact continuous_id.sub (continuous_const.mul (Real.continuous_arctan.comp
    (continuous_id.div_const a)))

/-- `L₁(0) = 0`. -/
theorem DegreeCoordinate.lhsLeft_zero (a : ℝ) : DegreeCoordinate.lhsLeft a 0 = 0 := by
    simp [DegreeCoordinate.lhsLeft]

/-- `L₁` increases strictly on `[0, ∞)`. -/
theorem DegreeCoordinate.lhsLeft_strictMonoOn {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn
    (DegreeCoordinate.lhsLeft a) (Ici 0) := by
  rcases ha.eq_or_lt with rfl | ha
  · intro s _ t _ h; simpa [DegreeCoordinate.lhsLeft] using h
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (DegreeCoordinate.lhsLeft_continuous a).continuousOn ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs : (0:ℝ) < s := hs
  have hd : HasDerivAt (DegreeCoordinate.lhsLeft a) (1 - a * (1 / (1 + (s/a)^2) * (1/a))) s := by
    have := (hasDerivAt_id' s).fun_sub ((((hasDerivAt_id' s).div_const a).arctan).const_mul a)
    exact this
  rw [hd.deriv]
  have : a * (1 / (1 + (s/a)^2) * (1/a)) = a^2 / (a^2 + s^2) := by
    field_simp
  rw [this, sub_pos, div_lt_one (by positivity)]
  nlinarith

/-- A linear lower bound for `L₁`. -/
theorem DegreeCoordinate.lhsLeft_ge {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : s - a * (π/2) ≤
    DegreeCoordinate.lhsLeft a s := by
  unfold DegreeCoordinate.lhsLeft
  nlinarith [Real.arctan_lt_pi_div_two (s/a)]

/-- `L₁` maps `[0, ∞)` onto `[0, ∞)`. -/
theorem DegreeCoordinate.lhsLeft_surj {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : 0 ≤ v) :
    ∃ s, 0 ≤ s ∧ DegreeCoordinate.lhsLeft a s = v := by
  have h0 : (0:ℝ) ≤ v + a * (π/2) := by positivity
  obtain ⟨s, hs, hsv⟩ :=
      intermediate_value_Icc h0 (DegreeCoordinate.lhsLeft_continuous a).continuousOn
    (show v ∈ Icc (DegreeCoordinate.lhsLeft a 0) (DegreeCoordinate.lhsLeft a (v + a * (π/2)))
        from ⟨by rw [DegreeCoordinate.lhsLeft_zero]; exact hv, by
      have := DegreeCoordinate.lhsLeft_ge ha (v + a * (π/2)); linarith⟩)
  exact ⟨s, hs.1, hsv⟩

/-- `L₂(0) = 0`. -/
theorem DegreeCoordinate.lhsRight_zero (a : ℝ) : DegreeCoordinate.lhsRight a 0 = 0 := by
  simp [DegreeCoordinate.lhsRight, Real.log_pow]; ring

/-- `L₂` is continuous away from `s = α` and `s = -α`. -/
theorem DegreeCoordinate.lhsRight_continuousOn (a : ℝ) :
    ContinuousOn (DegreeCoordinate.lhsRight a) {s | 0 ≤ s ∧ s ≠ a ∧ 0 < s + a} := by
  intro s ⟨hs, hsa, hsa'⟩
  have h1 : a^2 - s^2 ≠ 0 := by
    intro h
    have : (a - s) * (a + s) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact hsa (by linarith)
    · linarith
  refine ContinuousAt.continuousWithinAt ?_
  unfold DegreeCoordinate.lhsRight
  exact (continuousAt_id.add (continuousAt_const.mul
    ((continuous_const.sub (continuous_pow 2)).continuousAt.log h1))).sub
    (continuousAt_const.mul ((continuous_id.add continuous_const).continuousAt.log hsa'.ne'))

end DLMF.Legendre
end
