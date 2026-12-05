/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Airy.Basic.Definitions
public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Large-order Bessel expansions through the turning point

The action coordinate is an actual weighted integral on the principal slit plane.
Its removable ratio at one fixes every branch without taking a fractional power
of an action on the wrong sheet. The four cylinder functions are identified
separately, preserving the recessive Hankel error. Source: Olver,
*Asymptotics and Special Functions*, Chapter 11, §10, pp. 419–426.
-/

public noncomputable section

open Complex ODE Set Filter Finset
open scoped Real Topology

namespace DLMF.Bessel.TurningPoint

/-- The analytic weighted action ratio before its `2/3` power.
Olver, Chapter 11, (10.03)–(10.05), pp. 420–421. -/
@[expose]
def actionRatio (z : ℂ) : ℂ :=
  (3 / 2 : ℂ) * ∫ t : ℝ in 0..1,
    (Real.sqrt t : ℂ) * sqrt (2 + t * (z - 1)) / (1 + t * (z - 1))

/-- The defining weighted action integral. -/
theorem actionRatio_def (z : ℂ) : actionRatio z =
    (3 / 2 : ℂ) * ∫ t : ℝ in 0..1,
      (Real.sqrt t : ℂ) * sqrt (2 + t * (z - 1)) / (1 + t * (z - 1)) := rfl

/-- The principal Bessel turning-point coordinate, positive for `0<z<1` and
negative for `z>1`, with the analytic removable value zero at one.
Olver, Chapter 11, (10.03), (10.07), pp. 420–421. -/
@[expose]
def coordinate (z : ℂ) : ℂ := (1 - z) * actionRatio z ^ (2 / 3 : ℂ)

/-- The defining removable action ratio. -/
theorem coordinate_def (z : ℂ) : coordinate z = (1 - z) * actionRatio z ^ (2 / 3 : ℂ) := rfl

/-- The cylinder-function prefactor `(4*zeta/(1-z^2))^(1/4)`, expressed without
a zero denominator at one. All powers have their principal analytic branches.
Olver, Chapter 11, (10.17)–(10.20), pp. 422–423. -/
@[expose]
def prefactor (z : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * actionRatio z ^ (1 / 6 : ℂ) / (1 + z) ^ (1 / 4 : ℂ)

/-- The defining removable prefactor. -/
theorem prefactor_def (z : ℂ) : prefactor z =
    (Real.sqrt 2 : ℂ) * actionRatio z ^ (1 / 6 : ℂ) / (1 + z) ^ (1 / 4 : ℂ) := rfl

/-- The Liouville amplitude for the normal equation satisfied by `sqrt(z)*C_nu`.
Olver, Chapter 11, §10, p. 420. -/
@[expose]
def amplitude (z : ℂ) : ℂ := sqrt z * prefactor z / (Real.sqrt 2 : ℂ)

/-- The defining amplitude branch. -/
theorem amplitude_def (z : ℂ) : amplitude z = sqrt z * prefactor z / (Real.sqrt 2 : ℂ) := rfl

/-- The analytic transformed perturbation, evaluated with the actual inverse
coordinate and nonsingular amplitude formula. Olver, Chapter 11, (10.06), p. 420. -/
@[expose]
def perturbation (ζ : ℂ) : ℂ :=
  let z := Function.invFunOn coordinate slitPlane ζ
  (-1 / (4 * z ^ 2) - deriv (deriv amplitude) z / amplitude z) / deriv coordinate z ^ 2

/-- The defining nonsingular transformed perturbation. -/
theorem perturbation_def (ζ : ℂ) : perturbation ζ =
    let z := Function.invFunOn coordinate slitPlane ζ
    (-1 / (4 * z ^ 2) - deriv (deriv amplitude) z / amplitude z) / deriv coordinate z ^ 2 := rfl

/-! ### The action integral on the slit plane -/

section ActionIntegral

open MeasureTheory ComplexConjugate

/-- The principal complex square root of a nonnegative real is the real square root. -/
theorem sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  norm_num

/-- For `x > 0` the action ratio is real: `(3/2) ∫₀¹ √t √(2 + t(x-1))/(1 + t(x-1)) dt`. -/
theorem actionRatio_ofReal {x : ℝ} (hx : 0 < x) : actionRatio x =
    ((3 / 2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)) : ℝ) : ℂ) := by
  rw [actionRatio_def, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h2 : 0 ≤ 2 + t * (x - 1) := by nlinarith [ht.1, ht.2]
  rw [show (2 : ℂ) + t * (x - 1) = ((2 + t * (x - 1) : ℝ) : ℂ) by push_cast; ring,
    sqrt_ofReal_of_nonneg h2]


/-- For `0 < u < 1`, `√(1-u²) - log((1+√(1-u²))/u)` has derivative `√(1-u²)/u`. -/
theorem hasDerivAt_action_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2) -
      Real.log ((1 + Real.sqrt (1 - u ^ 2)) / u)) (Real.sqrt (1 - u ^ 2) / u) u := by
  have hp : 0 < 1 - u ^ 2 := by nlinarith
  have hr2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hp.le
  have hs := ((hasDerivAt_pow 2 u).const_sub 1).sqrt hp.ne'
  have hq := (hs.const_add 1).div (hasDerivAt_id u) hu0.ne'
  have hl := hq.log (div_pos (by positivity) hu0).ne'
  refine (hs.sub hl).congr_deriv ?_
  simp only [id, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination (-Real.sqrt (1 - u ^ 2)) * hr2

/-- The real action integrand is continuous on `[0, 1]` for `x > 0`. -/
theorem continuousOn_action_integrand {x : ℝ} (hx0 : 0 < x) :
    ContinuousOn (fun t : ℝ => Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)))
      (Set.Icc 0 1) := by
  intro t ht
  have hpos : 0 < 1 + t * (x - 1) := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h; linarith
    · nlinarith [mul_nonneg ht.1 hx0.le]
  have hs : ContinuousAt (fun t : ℝ => Real.sqrt t * Real.sqrt (2 + t * (x - 1))) t :=
    Real.continuous_sqrt.continuousAt.mul (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
  have hd : ContinuousAt (fun t : ℝ => 1 + t * (x - 1)) t := by fun_prop
  exact (hs.div hd hpos.ne').continuousWithinAt

/-- The action integral below the turning point: for `0 < x < 1`,
`(1-x)^{3/2} ∫₀¹ √t √(2+t(x-1))/(1+t(x-1)) dt = log((1+√(1-x²))/x) - √(1-x²)`.
Olver, Chapter 11, (10.03), p. 420. -/
theorem integral_action_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ (3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)) =
      Real.log ((1 + Real.sqrt (1 - x ^ 2)) / x) - Real.sqrt (1 - x ^ 2) := by
  have hu (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x ≤ 1 + t * (x - 1) ∧ 1 + t * (x - 1) ≤ 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt (1 - (1 + t * (x - 1)) ^ 2) -
      Real.log ((1 + Real.sqrt (1 - (1 + t * (x - 1)) ^ 2)) / (1 + t * (x - 1))))
      (Set.Icc 0 1) := by
    intro t ht
    have hpos : 0 < 1 + t * (x - 1) := by linarith [(hu t ht).1]
    have hs : ContinuousAt (fun t : ℝ => Real.sqrt (1 - (1 + t * (x - 1)) ^ 2)) t :=
      Real.continuous_sqrt.continuousAt.comp (by fun_prop)
    have hd : ContinuousAt (fun t : ℝ => 1 + t * (x - 1)) t := by fun_prop
    exact (hs.sub (((continuousAt_const.add hs).div hd hpos.ne').log
      (div_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)) hpos).ne'))
      |>.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (fun t : ℝ =>
      Real.sqrt (1 - (1 + t * (x - 1)) ^ 2) -
        Real.log ((1 + Real.sqrt (1 - (1 + t * (x - 1)) ^ 2)) / (1 + t * (x - 1))))
      (-((1 - x) ^ (3 / 2 : ℝ) *
        (Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1))))) t := by
    have hu0 : 0 < 1 + t * (x - 1) := by nlinarith [ht.1, ht.2]
    have hu1 : 1 + t * (x - 1) < 1 := by nlinarith [ht.1, ht.2]
    have hin : HasDerivAt (fun t : ℝ => 1 + t * (x - 1)) (x - 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (x - 1)).const_add 1
    refine ((hasDerivAt_action_lt hu0 hu1).comp t hin).congr_deriv ?_
    have h1 : 1 - (1 + t * (x - 1)) ^ 2 = (1 - x) * (t * (2 + t * (x - 1))) := by ring
    rw [h1, Real.sqrt_mul (by linarith), Real.sqrt_mul ht.1.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => -((1 - x) ^ (3 / 2 : ℝ) *
      (Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1))))) MeasureTheory.volume
      0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((continuousOn_action_integrand hx0).const_smul ((1 - x) ^ (3 / 2 : ℝ))).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hint
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, one_pow, sub_self,
    Real.sqrt_zero, div_one, Real.log_one] at h
  linarith

/-- For `u > 1`, `√(u²-1) - arccos(1/u)` has derivative `√(u²-1)/u`. -/
theorem hasDerivAt_action_gt {u : ℝ} (hu1 : 1 < u) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 - 1) - Real.arccos u⁻¹)
      (Real.sqrt (u ^ 2 - 1) / u) u := by
  have hu0 : 0 < u := by linarith
  have hp : 0 < u ^ 2 - 1 := by nlinarith
  have hr2 : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hp.le
  have hw : Real.sqrt (1 - u⁻¹ ^ 2) = Real.sqrt (u ^ 2 - 1) / u := by
    rw [show 1 - u⁻¹ ^ 2 = (u ^ 2 - 1) / u ^ 2 by field_simp, Real.sqrt_div hp.le,
      Real.sqrt_sq hu0.le]
  have hinv : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
  have hs := ((hasDerivAt_pow 2 u).sub_const 1).sqrt hp.ne'
  have ha := (Real.hasDerivAt_arccos (x := u⁻¹) (by linarith [inv_pos.mpr hu0])
    hinv.ne).comp u (hasDerivAt_inv hu0.ne')
  refine (hs.sub ha).congr_deriv ?_
  rw [hw]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination (-1 : ℝ) * hr2

/-- The action integral above the turning point: for `x > 1`,
`(x-1)^{3/2} ∫₀¹ √t √(2+t(x-1))/(1+t(x-1)) dt = √(x²-1) - arccos(1/x)`.
Olver, Chapter 11, (10.07), p. 421. -/
theorem integral_action_of_one_lt {x : ℝ} (hx1 : 1 < x) :
    (x - 1) ^ (3 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)) =
      Real.sqrt (x ^ 2 - 1) - Real.arccos x⁻¹ := by
  have hcont : ContinuousOn (fun t : ℝ => Real.sqrt ((1 + t * (x - 1)) ^ 2 - 1) -
      Real.arccos (1 + t * (x - 1))⁻¹) (Set.Icc 0 1) := by
    intro t ht
    have hpos : 0 < 1 + t * (x - 1) := by nlinarith [ht.1, ht.2]
    have hd : ContinuousAt (fun t : ℝ => 1 + t * (x - 1)) t := by fun_prop
    exact ((Real.continuous_sqrt.continuousAt.comp (by fun_prop)).sub
      (Real.continuous_arccos.continuousAt.comp (hd.inv₀ hpos.ne'))).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (fun t : ℝ =>
      Real.sqrt ((1 + t * (x - 1)) ^ 2 - 1) - Real.arccos (1 + t * (x - 1))⁻¹)
      ((x - 1) ^ (3 / 2 : ℝ) *
        (Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)))) t := by
    have hu1 : 1 < 1 + t * (x - 1) := by nlinarith [ht.1, ht.2]
    have hin : HasDerivAt (fun t : ℝ => 1 + t * (x - 1)) (x - 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (x - 1)).const_add 1
    refine ((hasDerivAt_action_gt hu1).comp t hin).congr_deriv ?_
    have h1 : (1 + t * (x - 1)) ^ 2 - 1 = (x - 1) * (t * (2 + t * (x - 1))) := by ring
    rw [h1, Real.sqrt_mul (by linarith), Real.sqrt_mul ht.1.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => (x - 1) ^ (3 / 2 : ℝ) *
      (Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)))) MeasureTheory.volume
      0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_action_integrand (by linarith)).const_smul ((x - 1) ^ (3 / 2 : ℝ))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hint
  rw [intervalIntegral.integral_const_mul] at h
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, one_pow, sub_self,
    Real.sqrt_zero, inv_one, Real.arccos_one] at h
  linarith


/-- A crude bound for the principal square root: `‖√w‖ ≤ 1 + ‖w‖`. -/
theorem norm_sqrt_le (w : ℂ) : ‖sqrt w‖ ≤ 1 + ‖w‖ := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
    ← one_div, ← Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt (norm_nonneg w), Real.sqrt_nonneg ‖w‖]

/-- The action ratio is continuous at the turning point. -/
theorem continuousAt_actionRatio_one : ContinuousAt actionRatio 1 := by
  have hmain : ContinuousAt (fun z : ℂ => ∫ t : ℝ in 0..1,
      (Real.sqrt t : ℂ) * sqrt (2 + t * (z - 1)) / (1 + t * (z - 1))) 1 := by
    have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 8) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun z => ?_
      refine Measurable.aestronglyMeasurable ?_
      unfold Complex.sqrt
      fun_prop
    · filter_upwards [hball] with z hz
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hz' : ‖z - 1‖ < 1 / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have htz : ‖(t : ℂ) * (z - 1)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        nlinarith [ht.1, ht.2, norm_nonneg (z - 1)]
      have hden : 1 / 2 ≤ ‖1 + (t : ℂ) * (z - 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * (z - 1)))
        rw [norm_neg, sub_neg_eq_add, norm_one] at this
        linarith
      have hnum : ‖sqrt (2 + (t : ℂ) * (z - 1))‖ ≤ 4 := by
        refine (norm_sqrt_le _).trans ?_
        have := norm_add_le (2 : ℂ) ((t : ℂ) * (z - 1))
        rw [Complex.norm_two] at this
        linarith
      have hst : ‖(Real.sqrt t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
        exact Real.sqrt_le_one.mpr ht.2
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (sqrt (2 + (t : ℂ) * (z - 1))), norm_nonneg ((Real.sqrt t : ℂ))]
    · refine Eventually.of_forall fun t _ => ?_
      have hs : ContinuousAt (fun z : ℂ => sqrt (2 + t * (z - 1))) 1 := by
        refine (continuousAt_cpow_const ?_).comp (f := fun z : ℂ => 2 + t * (z - 1))
          (by fun_prop)
        simp
      exact (continuousAt_const.mul hs).div (by fun_prop) (by simp)
  exact hmain.const_mul _


/-- The real action integral is positive for `x > 0`. -/
theorem integral_action_pos {x : ℝ} (hx0 : 0 < x) :
    0 < ∫ t in (0 : ℝ)..1, Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1)) := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_action_integrand hx0
  · have h1 : 0 < 1 + t * (x - 1) := by nlinarith [ht.1, ht.2, mul_pos ht.1 hx0]
    have h2 : 0 < 2 + t * (x - 1) := by linarith
    exact div_pos (mul_pos (Real.sqrt_pos.mpr ht.1) (Real.sqrt_pos.mpr h2)) h1

/-- For `x > 0` the coordinate is real, `(1-x) R(x)^{2/3}` with the real action ratio `R(x)`. -/
theorem coordinate_ofReal {x : ℝ} (hx0 : 0 < x) : coordinate x =
    (((1 - x) * (3 / 2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt t * Real.sqrt (2 + t * (x - 1)) / (1 + t * (x - 1))) ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
  have hA := (integral_action_pos hx0).le
  rw [coordinate_def, actionRatio_ofReal hx0,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

/-- The coordinate on `(0, 1)`: positive, real, with `(2/3) ζ^{3/2} = log((1+√(1-x²))/x) -
√(1-x²)`. Olver, Chapter 11, (10.03), p. 420. -/
theorem coordinate_ofReal_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (coordinate x).re ∧ (coordinate x).im = 0 ∧
      (2 / 3 : ℝ) * (coordinate x).re ^ (3 / 2 : ℝ) =
        Real.log ((1 + Real.sqrt (1 - x ^ 2)) / x) - Real.sqrt (1 - x ^ 2) := by
  have hA := integral_action_pos hx0
  rw [coordinate_ofReal hx0, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨mul_pos (by linarith) (by positivity), rfl, ?_⟩
  rw [← integral_action_of_lt_one hx0 hx1, Real.mul_rpow (by linarith) (by positivity),
    ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- The coordinate on `(1, ∞)`: negative, real, with `(2/3) (-ζ)^{3/2} = √(x²-1) - arccos(1/x)`.
Olver, Chapter 11, (10.07), p. 421. -/
theorem coordinate_ofReal_of_one_lt {x : ℝ} (hx1 : 1 < x) :
    (coordinate x).re < 0 ∧ (coordinate x).im = 0 ∧
      (2 / 3 : ℝ) * (-(coordinate x).re) ^ (3 / 2 : ℝ) =
        Real.sqrt (x ^ 2 - 1) - Real.arccos x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hA := integral_action_pos hx0
  rw [coordinate_ofReal hx0, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨mul_neg_of_neg_of_pos (by linarith) (by positivity), rfl, ?_⟩
  rw [← integral_action_of_one_lt hx1, ← neg_mul, neg_sub,
    Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- The action ratio at the turning point is `√2`. -/
theorem actionRatio_one : actionRatio 1 = (Real.sqrt 2 : ℂ) := by
  have h := actionRatio_ofReal (x := 1) one_pos
  push_cast at h
  rw [h]
  simp only [sub_self, mul_zero, add_zero, div_one]
  rw [intervalIntegral.integral_mul_const]
  have hI : ∫ t in (0 : ℝ)..1, Real.sqrt t = 2 / 3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [hI]
  push_cast
  ring

/-- The coordinate vanishes at the turning point. -/
theorem coordinate_one : coordinate 1 = 0 := by
  simp [coordinate_def]

/-- The prefactor at the turning point is `2^{1/3}`. -/
theorem prefactor_one : prefactor 1 = (2 : ℂ) ^ (1 / 3 : ℂ) := by
  rw [prefactor_def, actionRatio_one, show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_cpow (by positivity)]
  norm_cast
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_sub (by norm_num)]
  norm_num

/-- The derivative of the coordinate at the turning point is `-2^{1/3}`. -/
theorem hasDerivAt_coordinate_one :
    HasDerivAt coordinate (-(2 : ℂ) ^ (1 / 3 : ℂ)) 1 := by
  have hg : ContinuousAt (fun z => actionRatio z ^ (2 / 3 : ℂ)) 1 := by
    refine (continuousAt_cpow_const ?_).comp continuousAt_actionRatio_one
    rw [actionRatio_one]
    exact Or.inl (by simp)
  have hval : actionRatio 1 ^ (2 / 3 : ℂ) = (2 : ℂ) ^ (1 / 3 : ℂ) := by
    rw [actionRatio_one, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    norm_cast
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  refine (hg.neg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [slope_def_field, coordinate_one, coordinate_def, Pi.neg_apply]
  field_simp
  ring


/-- The slit plane is stable under adding `1`. -/
theorem one_add_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : 1 + w ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rcases hw with h | h
  · left; simp only [add_re, one_re]; linarith
  · right; simpa using h

/-- The segment from `1` to a point of the slit plane stays in the slit plane. -/
theorem affine_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 + (t : ℂ) * (z - 1) ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, one_im, zero_mul,
    sub_zero, add_im, mul_im, zero_add]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; left; norm_num
  · by_cases hi : z.im = 0
    · left
      have := hz.resolve_right (not_not.mpr hi)
      nlinarith [ht.2, mul_pos h0 this]
    · right; rw [add_zero]; exact mul_ne_zero h0.ne' hi

/-- The ratio `√(1+w)/w` is holomorphic on the slit plane. -/
theorem differentiableAt_sqrt_one_add_div {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => sqrt (1 + w) / w) w := by
  unfold Complex.sqrt
  exact ((differentiableAt_id.const_add 1).cpow_const (one_add_mem_slitPlane hw)).div
    differentiableAt_id (slitPlane_ne_zero hw)

/-- The derivative of `√(1+w)/w` is continuous on the slit plane. -/
theorem continuousOn_deriv_sqrt_one_add_div :
    ContinuousOn (deriv fun w : ℂ => sqrt (1 + w) / w) slitPlane :=
  (DifferentiableOn.analyticOnNhd (f := fun w : ℂ => sqrt (1 + w) / w) (s := slitPlane)
    (fun _ hw => (differentiableAt_sqrt_one_add_div hw).differentiableWithinAt)
    isOpen_slitPlane).deriv.continuousOn

/-- The complex action integrand is jointly continuous on `slitPlane × [0, 1]`. -/
theorem continuousOn_action_param :
    ContinuousOn (fun p : ℂ × ℝ => (Real.sqrt p.2 : ℂ) *
      (sqrt (1 + (1 + (p.2 : ℂ) * (p.1 - 1))) / (1 + (p.2 : ℂ) * (p.1 - 1))))
      (slitPlane ×ˢ Set.Icc 0 1) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have hw := affine_mem_slitPlane hz ht
  have hin : ContinuousAt (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * (p.1 - 1)) (z, t) := by fun_prop
  have hψ : ContinuousAt (fun p : ℂ × ℝ => sqrt (1 + (1 + (p.2 : ℂ) * (p.1 - 1))) /
      (1 + (p.2 : ℂ) * (p.1 - 1))) (z, t) :=
    (differentiableAt_sqrt_one_add_div hw).continuousAt.comp
      (f := fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * (p.1 - 1)) hin
  exact ((Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp continuous_snd)).continuousAt.mul hψ).continuousWithinAt

/-- The action ratio is holomorphic on the slit plane, with derivative obtained by
differentiating under the integral sign. -/
theorem hasDerivAt_actionRatio {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt actionRatio ((3 / 2 : ℂ) * ∫ t : ℝ in 0..1,
      (Real.sqrt t : ℂ) * (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t)) z := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℝ → ℂ, Φ = fun z t => (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))) := ⟨_, rfl⟩
  have hR : actionRatio = fun z => (3 / 2 : ℂ) * ∫ t : ℝ in 0..1, Φ z t := by
    funext z
    rw [actionRatio_def]
    congr 2
    funext t
    rw [hΦ, show (2 : ℂ) + t * (z - 1) = 1 + (1 + t * (z - 1)) by ring, mul_div_assoc]
  have hc := continuousOn_action_param
  have hIoc : uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hmeas : ∀ x ∈ slitPlane, MeasureTheory.AEStronglyMeasurable (Φ x)
      (MeasureTheory.volume.restrict (uIoc 0 1)) := by
    intro x hx
    rw [hIoc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    rw [hΦ]
    have h2 : ContinuousOn (fun t : ℝ => ((x, t) : ℂ × ℝ)) (Set.Ioc 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h3 := hc.comp h2 (fun t ht => (⟨hx, Set.Ioc_subset_Icc_self ht⟩ :
      ((x, t) : ℂ × ℝ) ∈ slitPlane ×ˢ Set.Icc (0 : ℝ) 1))
    exact h3
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (uIoc (0 : ℝ) 1)),
      DifferentiableOn ℂ (Φ · t) slitPlane := by
    rw [hIoc]
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx => ?_
    have hw := affine_mem_slitPlane hx (Set.Ioc_subset_Icc_self ht)
    have hin : DifferentiableAt ℂ (fun x : ℂ => 1 + (t : ℂ) * (x - 1)) x := by fun_prop
    have h4 : DifferentiableAt ℂ (fun x : ℂ => sqrt (1 + (1 + (t : ℂ) * (x - 1))) /
        (1 + (t : ℂ) * (x - 1))) x :=
      DifferentiableAt.comp (g := fun w : ℂ => sqrt (1 + w) / w) x
        (differentiableAt_sqrt_one_add_div hw) hin
    rw [hΦ]
    beta_reduce
    exact (h4.const_mul (Real.sqrt t : ℂ)).differentiableWithinAt
  have hdom : ∀ x ∈ slitPlane, ∃ V ∈ 𝓝 x, ∃ g : ℝ → ℝ,
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (uIoc 0 1)) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (uIoc (0 : ℝ) 1)), ∀ y ∈ V, ‖Φ y t‖ ≤ g t := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_slitPlane x hx
    have hK : IsCompact (Metric.closedBall x (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono (prod_mono
      ((Metric.closedBall_subset_ball (by linarith)).trans hball) subset_rfl))
    refine ⟨Metric.closedBall x (r / 2), Metric.closedBall_mem_nhds x (by linarith),
      fun _ => M, MeasureTheory.integrableOn_const
        (by rw [hIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top), ?_⟩
    rw [hIoc]
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht y hy => ?_
    rw [hΦ]
    exact hM (y, t) ⟨hy, Set.Ioc_subset_Icc_self ht⟩
  have hD := (Complex.differentiableOn_intervalIntegral_of_locally_dominated
    isOpen_slitPlane 0 1 hmeas hdiff hdom).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  have hd := Complex.iteratedDeriv_intervalIntegral_of_locally_dominated
    isOpen_slitPlane 0 1 hmeas hdiff hdom 1 hz
  simp only [iteratedDeriv_one] at hd
  have hcongr : (∫ t : ℝ in 0..1, deriv (Φ · t) z) = ∫ t : ℝ in 0..1,
      (Real.sqrt t : ℂ) * (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw := affine_mem_slitPlane hz ht
    have hin : HasDerivAt (fun x : ℂ => 1 + (t : ℂ) * (x - 1)) t z := by
      simpa using ((hasDerivAt_id z).sub_const 1).const_mul (t : ℂ) |>.const_add 1
    have h4 : HasDerivAt (fun x : ℂ => sqrt (1 + (1 + (t : ℂ) * (x - 1))) /
        (1 + (t : ℂ) * (x - 1)))
        (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t) z :=
      HasDerivAt.comp (h₂ := fun w : ℂ => sqrt (1 + w) / w) z
        (differentiableAt_sqrt_one_add_div hw).hasDerivAt hin
    rw [hΦ]
    beta_reduce
    exact (h4.const_mul (Real.sqrt t : ℂ)).deriv
  rw [hR]
  have h := hD.hasDerivAt
  rw [hd, hcongr] at h
  exact h.const_mul _


/-- The action ratio as the integral of `(3/2) √t ψ(1 + t(z-1))`, `ψ(w) = √(1+w)/w`. -/
theorem actionRatio_eq_integral_sqrt_one_add_div (z : ℂ) : actionRatio z =
    ∫ t : ℝ in 0..1, (3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))) := by
  rw [actionRatio_def, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  rw [show (2 : ℂ) + t * (z - 1) = 1 + (1 + t * (z - 1)) by ring]
  ring

/-- Integration by parts: `(z-1) R'(z)·(2/3) = √(1+z)/z - R(z)` for the action ratio `R`. -/
theorem sub_one_mul_integral_deriv_sqrt_one_add_div {z : ℂ} (hz : z ∈ slitPlane) :
    (z - 1) * ∫ t : ℝ in 0..1,
      (Real.sqrt t : ℂ) * (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t) =
      sqrt (1 + z) / z - actionRatio z := by
  have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      ((3 / 2 : ℂ) * (Real.sqrt t : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h := (Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2) (Or.inr (by norm_num))).ofReal_comp
    convert h using 1
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))
      (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * (z - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw := affine_mem_slitPlane hz ht
    have hin : HasDerivAt (fun s : ℂ => 1 + s * (z - 1)) (z - 1) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z - 1)).const_add 1
    have h4 : HasDerivAt (fun s : ℂ => sqrt (1 + (1 + s * (z - 1))) / (1 + s * (z - 1)))
        (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * (z - 1)) (t : ℂ) :=
      HasDerivAt.comp (h₂ := fun w : ℂ => sqrt (1 + w) / w) (t : ℂ)
        (differentiableAt_sqrt_one_add_div hw).hasDerivAt hin
    exact h4.comp_ofReal
  have hu' : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℂ) * (Real.sqrt t : ℂ))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      Real.continuous_sqrt)).intervalIntegrable _ _
  have hv' : IntervalIntegrable
      (fun t : ℝ => deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * (z - 1))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact continuousOn_deriv_sqrt_one_add_div.comp (by fun_prop)
      fun t ht => affine_mem_slitPlane hz ht
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hl : (∫ t : ℝ in 0..1, ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * (z - 1))) =
      (z - 1) * ∫ t : ℝ in 0..1,
        (Real.sqrt t : ℂ) * (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' ht.1 (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    push_cast
    ring
  rw [hl] at h
  rw [h, actionRatio_eq_integral_sqrt_one_add_div]
  simp only [Complex.ofReal_one, Real.one_rpow, Complex.ofReal_zero, Real.zero_rpow
    (by norm_num : (3 / 2 : ℝ) ≠ 0), zero_mul, sub_zero, one_mul, Complex.ofReal_one]
  rw [show (1 : ℂ) + (z - 1) = z by ring]


/-- The square of the principal complex square root. -/
theorem sq_complexSqrt (v : ℂ) : sqrt v ^ 2 = v := by
  rw [Complex.sqrt]
  exact_mod_cast Complex.cpow_nat_inv_pow v two_ne_zero

/-- The principal square root of a nonreal number has imaginary part of the same sign. -/
theorem im_sqrt_mul_im_pos {v : ℂ} (hv : v.im ≠ 0) : 0 < (sqrt v).im * v.im := by
  have hlt : v.re < ‖v‖ := (le_abs_self _).trans_lt (abs_re_lt_norm.mpr hv)
  have hpos : 0 < Real.sqrt ((‖v‖ - v.re) / 2) := Real.sqrt_pos.mpr (by linarith)
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
  split_ifs with h
  · simp only [add_zero, one_mul, ofReal_re]
    exact mul_pos hpos (lt_of_le_of_ne h (Ne.symm hv))
  · simp only [neg_re, add_zero, neg_mul, one_mul, ofReal_re]
    nlinarith

/-- For nonreal `w`, `Im(√(1+w)/w)` has the sign opposite to `Im w`. -/
theorem im_sqrt_one_add_div_mul_im_neg {w : ℂ} (hw : w.im ≠ 0) :
    (sqrt (1 + w) / w).im * w.im < 0 := by
  have hv : (1 + w).im ≠ 0 := by simpa using hw
  have hb := im_sqrt_mul_im_pos hv
  have hs := sq_complexSqrt (1 + w)
  set s := sqrt (1 + w)
  have hw' : w = s ^ 2 - 1 := by rw [hs]; ring
  have hN : 0 < normSq w := normSq_pos.mpr (fun h => hw (by rw [h, zero_im]))
  have hre : w.re = s.re ^ 2 - s.im ^ 2 - 1 := by rw [hw']; simp [sq]
  have him : w.im = 2 * s.re * s.im := by rw [hw']; simp [sq]; ring
  have hv' : (1 + w).im = w.im := by simp
  rw [hv'] at hb
  rw [Complex.div_im, ← sub_div, div_mul_eq_mul_div, div_neg_iff]
  right
  refine ⟨?_, hN⟩
  have : (s.im * w.re - s.re * w.im) * w.im = -((s.re ^ 2 + s.im ^ 2 + 1) * (s.im * w.im)) := by
    rw [hre, him]; ring
  rw [this, neg_neg_iff_pos]
  positivity


/-- Off the real axis the action ratio lies in the opposite half-plane. -/
theorem im_actionRatio_mul_im_neg {z : ℂ} (hz : z.im ≠ 0) : (actionRatio z).im * z.im < 0 := by
  have hzs : z ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inr hz
  have hcont : ContinuousOn (fun t : ℝ => (3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))) (Set.Icc 0 1) := by
    have h2 : ContinuousOn (fun t : ℝ => ((z, t) : ℂ × ℝ)) (Set.Icc 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h3 := (continuousOn_action_param.comp h2 (fun t ht => (⟨hzs, ht⟩ :
      ((z, t) : ℂ × ℝ) ∈ slitPlane ×ˢ Set.Icc (0 : ℝ) 1))).const_smul (3 / 2 : ℂ)
    refine h3.congr fun t _ => ?_
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  rw [actionRatio_eq_integral_sqrt_one_add_div, ← RCLike.im_to_complex,
    ← intervalIntegral.intervalIntegral_im hi, ← intervalIntegral.integral_mul_const, ← neg_pos,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact ((RCLike.continuous_im.comp_continuousOn hcont).mul continuousOn_const).neg
  · have hwi : (1 + (t : ℂ) * (z - 1)).im = t * z.im := by simp
    have hw : (1 + (t : ℂ) * (z - 1)).im ≠ 0 := by
      rw [hwi]; exact mul_ne_zero ht.1.ne' hz
    have h := im_sqrt_one_add_div_mul_im_neg hw
    rw [hwi] at h
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hre : RCLike.im ((3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
        (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))) =
        3 / 2 * Real.sqrt t *
          (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))).im := by
      rw [RCLike.im_to_complex, show (3 / 2 : ℂ) * (Real.sqrt t : ℂ) =
        ((3 / 2 * Real.sqrt t : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
    rw [hre]
    have hX : (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))).im * z.im < 0 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg ht.1.le hc]
    nlinarith [mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hst) hX]

/-- The action ratio maps the slit plane into the slit plane. -/
theorem actionRatio_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : actionRatio z ∈ slitPlane := by
  by_cases hi : z.im = 0
  · have hre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr hi)
    have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    rw [hz', actionRatio_ofReal hre, mem_slitPlane_iff, ofReal_re]
    exact Or.inl (mul_pos (by norm_num) (integral_action_pos hre))
  · rw [mem_slitPlane_iff]
    right
    intro h
    have := im_actionRatio_mul_im_neg hi
    rw [h, zero_mul] at this
    exact lt_irrefl _ this


/-- The derivative of the coordinate on the slit plane: `ζ'(z) = -R(z)^{-1/3} √(1+z)/z`. -/
theorem hasDerivAt_coordinate {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt coordinate (-(actionRatio z ^ (-1 / 3 : ℂ)) * (sqrt (1 + z) / z)) z := by
  have hR := hasDerivAt_actionRatio hz
  have hs := actionRatio_mem_slitPlane hz
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero hs
  have hJ := sub_one_mul_integral_deriv_sqrt_one_add_div hz
  set J := ∫ t : ℝ in 0..1,
    (Real.sqrt t : ℂ) * (deriv (fun w : ℂ => sqrt (1 + w) / w) (1 + t * (z - 1)) * t)
  have h23 : actionRatio z ^ (2 / 3 : ℂ) = actionRatio z ^ (-1 / 3 : ℂ) * actionRatio z := by
    rw [show (2 / 3 : ℂ) = -1 / 3 + 1 by norm_num, cpow_add _ _ hR0, cpow_one]
  have h := ((hasDerivAt_id' z).const_sub 1).mul (hR.cpow_const (c := (2 / 3 : ℂ)) hs)
  have he : (2 / 3 : ℂ) - 1 = -1 / 3 := by norm_num
  rw [he] at h
  refine (h.congr_deriv ?_)
  linear_combination (-(actionRatio z ^ (-1 / 3 : ℂ))) * hJ - h23


/-- The coordinate satisfies `ζ ζ'² = (1-z²)/z²` on the slit plane.
Olver, Chapter 11, (10.02), p. 420. -/
theorem coordinate_mul_deriv_sq {z : ℂ} (hz : z ∈ slitPlane) :
    coordinate z * deriv coordinate z ^ 2 = (1 - z ^ 2) / z ^ 2 := by
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero (actionRatio_mem_slitPlane hz)
  have hpow : actionRatio z ^ (2 / 3 : ℂ) * (actionRatio z ^ (-1 / 3 : ℂ)) ^ 2 = 1 := by
    rw [← cpow_nat_mul, ← cpow_add _ _ hR0]
    norm_num
  rw [(hasDerivAt_coordinate hz).deriv, coordinate_def]
  have hsq := sq_complexSqrt (1 + z)
  calc (1 - z) * actionRatio z ^ (2 / 3 : ℂ) *
        (-(actionRatio z ^ (-1 / 3 : ℂ)) * (sqrt (1 + z) / z)) ^ 2
      = (1 - z) * (actionRatio z ^ (2 / 3 : ℂ) * (actionRatio z ^ (-1 / 3 : ℂ)) ^ 2) *
          sqrt (1 + z) ^ 2 / z ^ 2 := by ring
    _ = (1 - z ^ 2) / z ^ 2 := by rw [hpow, hsq]; ring

/-- The derivative of the coordinate does not vanish on the slit plane. -/
theorem deriv_coordinate_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : deriv coordinate z ≠ 0 := by
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero (actionRatio_mem_slitPlane hz)
  have hs : sqrt (1 + z) ≠ 0 := by
    intro h
    have := sq_complexSqrt (1 + z)
    rw [h, zero_pow two_ne_zero] at this
    exact slitPlane_ne_zero (one_add_mem_slitPlane hz) this.symm
  rw [(hasDerivAt_coordinate hz).deriv]
  exact mul_ne_zero (neg_ne_zero.mpr (cpow_ne_zero_iff.mpr (Or.inl hR0)))
    (div_ne_zero hs (slitPlane_ne_zero hz))

/-- The prefactor does not vanish on the slit plane. -/
theorem prefactor_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : prefactor z ≠ 0 := by
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero (actionRatio_mem_slitPlane hz)
  have h1 : 1 + z ≠ 0 := slitPlane_ne_zero (one_add_mem_slitPlane hz)
  rw [prefactor_def]
  exact div_ne_zero (mul_ne_zero (by simp) (cpow_ne_zero_iff.mpr (Or.inl hR0)))
    (cpow_ne_zero_iff.mpr (Or.inl h1))

/-- The coordinate is analytic on the slit plane. -/
theorem analyticOnNhd_coordinate : AnalyticOnNhd ℂ coordinate slitPlane :=
  DifferentiableOn.analyticOnNhd (fun _ hz => (hasDerivAt_coordinate hz).differentiableAt
    |>.differentiableWithinAt) isOpen_slitPlane

/-- The prefactor is analytic on the slit plane. -/
theorem analyticOnNhd_prefactor : AnalyticOnNhd ℂ prefactor slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_slitPlane
  have hR := (hasDerivAt_actionRatio hz).differentiableAt.cpow_const
    (c := (1 / 6 : ℂ)) (actionRatio_mem_slitPlane hz)
  have h1 := (differentiableAt_id.const_add (1 : ℂ)).cpow_const (c := (1 / 4 : ℂ))
    (one_add_mem_slitPlane hz)
  have hne : (1 + z) ^ (1 / 4 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_add_mem_slitPlane hz)))
  exact ((hR.const_mul _).div h1 hne).differentiableWithinAt

/-- The image of the slit plane under the coordinate is open (open mapping theorem). -/
theorem isOpen_image_coordinate : IsOpen (coordinate '' slitPlane) := by
  rcases AnalyticOnNhd.is_constant_or_isOpen analyticOnNhd_coordinate
    (StarConvex.isPathConnected starConvex_one_slitPlane
      (by simp [mem_slitPlane_iff])).isConnected.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h1 := hw 1 (by simp [mem_slitPlane_iff])
    have h2 := hw ((1 / 2 : ℝ) : ℂ) (by simp [mem_slitPlane_iff])
    have hpos := (coordinate_ofReal_of_lt_one (x := 1 / 2) (by norm_num) (by norm_num)).1
    rw [h2, ← h1, coordinate_one, zero_re] at hpos
    exact lt_irrefl _ hpos
  · exact h slitPlane subset_rfl isOpen_slitPlane


/-- The amplitude is analytic on the slit plane. -/
theorem analyticOnNhd_amplitude : AnalyticOnNhd ℂ amplitude slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_slitPlane
  have hs : DifferentiableAt ℂ (fun z : ℂ => sqrt z) z := by
    unfold Complex.sqrt
    exact differentiableAt_id.cpow_const hz
  have hP := (analyticOnNhd_prefactor z hz).differentiableAt
  exact ((hs.mul hP).div_const _).differentiableWithinAt

/-- The amplitude does not vanish on the slit plane. -/
theorem amplitude_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : amplitude z ≠ 0 := by
  have hs : sqrt z ≠ 0 := by
    intro h
    have := sq_complexSqrt z
    rw [h, zero_pow two_ne_zero] at this
    exact slitPlane_ne_zero hz this.symm
  rw [amplitude_def]
  exact div_ne_zero (mul_ne_zero hs (prefactor_ne_zero hz)) (by simp)

/-- If the coordinate is injective on the slit plane, its inverse is analytic on the image. -/
theorem analyticOnNhd_invFunOn_coordinate (hinj : InjOn coordinate slitPlane) :
    AnalyticOnNhd ℂ (Function.invFunOn coordinate slitPlane) (coordinate '' slitPlane) := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_image_coordinate
  rintro _ ⟨z, hz, rfl⟩
  have hf := (analyticOnNhd_coordinate z hz).hasStrictDerivAt
  have hleft : ∀ᶠ x in 𝓝 z, Function.invFunOn coordinate slitPlane (coordinate x) = x := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with x hx
    exact hinj.leftInvOn_invFunOn hx
  exact (hf.to_local_left_inverse (deriv_coordinate_ne_zero hz) hleft).hasDerivAt.differentiableAt
    |>.differentiableWithinAt

/-- If the coordinate is injective on the slit plane, the perturbation is analytic on the
image. -/
theorem analyticOnNhd_perturbation (hinj : InjOn coordinate slitPlane) :
    AnalyticOnNhd ℂ perturbation (coordinate '' slitPlane) := by
  intro ζ hζ
  have hmem : Function.invFunOn coordinate slitPlane ζ ∈ slitPlane := Function.invFunOn_mem
    (by obtain ⟨z, hz, rfl⟩ := hζ; exact ⟨z, hz, rfl⟩)
  have hA := analyticOnNhd_amplitude
  have hP : AnalyticAt ℂ (fun z => (-1 / (4 * z ^ 2) - deriv (deriv amplitude) z / amplitude z) /
      deriv coordinate z ^ 2) (Function.invFunOn coordinate slitPlane ζ) := by
    generalize Function.invFunOn coordinate slitPlane ζ = w at hmem ⊢
    have hz0 := slitPlane_ne_zero hmem
    have h1 : AnalyticAt ℂ (fun z : ℂ => -1 / (4 * z ^ 2)) w :=
      AnalyticAt.div (f := fun _ : ℂ => (-1 : ℂ)) (g := fun z : ℂ => 4 * z ^ 2) analyticAt_const
        (by fun_prop) (by simp [hz0])
    have h2 : AnalyticAt ℂ (fun z => deriv (deriv amplitude) z / amplitude z) w :=
      (hA.deriv.deriv w hmem).div (hA w hmem) (amplitude_ne_zero hmem)
    have h3 : AnalyticAt ℂ (fun z => deriv coordinate z ^ 2) w :=
      (analyticOnNhd_coordinate.deriv w hmem).pow 2
    exact (h1.sub h2).div h3 (pow_ne_zero 2 (deriv_coordinate_ne_zero hmem))
  exact hP.comp (analyticOnNhd_invFunOn_coordinate hinj ζ hζ)

/-- If the coordinate is injective on the slit plane, the image is simply connected. -/
theorem isSimplyConnected_image_coordinate (hinj : InjOn coordinate slitPlane) :
    IsSimplyConnected (coordinate '' slitPlane) := by
  set g : slitPlane → ℂ := fun x => coordinate x
  have hgc : Continuous g :=
    analyticOnNhd_coordinate.continuousOn.domRestrict
  have hgi : Function.Injective g := fun x y h => Subtype.ext (hinj x.2 y.2 h)
  have hgo : IsOpenMap g := by
    intro U hU
    rcases AnalyticOnNhd.is_constant_or_isOpen analyticOnNhd_coordinate
      (StarConvex.isPathConnected starConvex_one_slitPlane
        (by simp [mem_slitPlane_iff])).isConnected.isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      have h1 := hw 1 (by simp [mem_slitPlane_iff])
      have h2 := hw ((1 / 2 : ℝ) : ℂ) (by simp [mem_slitPlane_iff])
      have hpos := (coordinate_ofReal_of_lt_one (x := 1 / 2) (by norm_num) (by norm_num)).1
      rw [h2, ← h1, coordinate_one, zero_re] at hpos
      exact lt_irrefl _ hpos
    · have := h (Subtype.val '' U) (Subtype.coe_image_subset _ _)
        (isOpen_slitPlane.isOpenMap_subtype_val U hU)
      rwa [Set.image_image] at this
  have he := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi hgo).isEmbedding
  have hrange : Set.range g = coordinate '' slitPlane := by
    rw [Set.image_eq_range]
  let e : slitPlane ≃ₜ coordinate '' slitPlane := he.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : ContractibleSpace slitPlane :=
    StarConvex.contractibleSpace starConvex_one_slitPlane ⟨1, by simp [mem_slitPlane_iff]⟩
  have : ContractibleSpace (coordinate '' slitPlane) := e.symm.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _


/-! #### Univalence of the coordinate -/

/-- The argument of a real power: `arg (x ^ y) = y arg x` when `y arg x ∈ (-π, π]`. -/
theorem arg_cpow_ofReal_of_mem {x : ℂ} (hx : x ≠ 0) (y : ℝ)
    (h : y * arg x ∈ Set.Ioc (-π) π) : arg (x ^ (y : ℂ)) = y * arg x := by
  have hpol : x ^ (y : ℂ) = ((Real.exp (y * Real.log ‖x‖) : ℝ) : ℂ) *
      (Complex.cos ((y * arg x : ℝ) : ℂ) + Complex.sin ((y * arg x : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero hx, ← Complex.exp_mul_I, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im] <;> ring
  rw [hpol]
  exact arg_mul_cos_add_sin_mul_I (Real.exp_pos _) h

/-- A point of the open upper half-plane has positive argument. -/
theorem arg_pos_of_im_pos {u : ℂ} (hu : 0 < u.im) : 0 < arg u :=
  lt_of_le_of_ne (arg_nonneg_iff.mpr hu.le)
    (fun h' => by have := (arg_eq_zero_iff.mp h'.symm).2; linarith)

/-- A point of the open upper half-plane has argument less than `π`. -/
theorem arg_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) : arg u < π :=
  lt_of_le_of_ne (arg_le_pi u) (fun h' => by have := (arg_eq_pi_iff.mp h').2; linarith)

/-- Comparison of arguments in the upper half-plane: if `Im (conj u * v) > 0` then
`arg u < arg v`. -/
theorem arg_lt_arg_of_im_conj_mul_pos {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im)
    (h : 0 < (conj u * v).im) : arg u < arg v := by
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  have hconj : arg (conj u) = -arg u := by simp [arg_conj, (arg_lt_pi_of_im_pos hu).ne]
  have hmul : arg (conj u * v) = -arg u + arg v := by
    rw [arg_mul (by simpa using hu0) hv0, hconj]
    constructor <;> linarith [arg_le_pi u, arg_le_pi v, arg_pos_of_im_pos hu,
      arg_pos_of_im_pos hv]
  linarith [arg_pos_of_im_pos h]

/-- For `Im z > 0` and `0 < t ≤ 1`, with `w = 1 + t(z-1)`, `Im (z √(1+w)/w) > 0`. -/
theorem im_mul_sqrt_one_add_div_pos {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    0 < (z * (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))).im := by
  set w := 1 + (t : ℂ) * (z - 1) with hwdef
  have hwi : w.im = t * z.im := by simp [hwdef]
  have hv : (1 + w).im ≠ 0 := by rw [add_im, one_im, zero_add, hwi]; positivity
  have hb := im_sqrt_mul_im_pos hv
  rw [add_im, one_im, zero_add, hwi] at hb
  have hbpos : 0 < (sqrt (1 + w)).im := pos_of_mul_pos_left hb (by positivity)
  have hs := sq_complexSqrt (1 + w)
  set s := sqrt (1 + w)
  have hw : w = s ^ 2 - 1 := by rw [hs]; ring
  have htz : (t : ℂ) * z = t + s ^ 2 - 2 := by rw [hs, hwdef]; ring
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_im] at hwi; nlinarith
  have hN : 0 < normSq w := normSq_pos.mpr hw0
  have hdiv : z * (s / w) = z * s * conj w * ((normSq w)⁻¹ : ℝ) := by
    rw [div_eq_mul_inv, inv_def]; push_cast; ring
  rw [hdiv, im_mul_ofReal]
  refine mul_pos ?_ (inv_pos.mpr hN)
  have key : t * (z * s * conj w).im = s.im * ((1 - t) * (s.re ^ 2 + s.im ^ 2 + 1) +
      ((s.re ^ 2 - s.im ^ 2 - 1) ^ 2 + 4 * s.re ^ 2 * s.im ^ 2)) := by
    have : (t : ℂ) * (z * s * conj w) = (t + s ^ 2 - 2) * s * conj (s ^ 2 - 1) := by
      rw [← hw, ← htz]; ring
    have him := congrArg Complex.im this
    rw [im_ofReal_mul] at him
    rw [him]
    simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, sq,
      conj_re, conj_im, one_re, one_im, re_ofNat, im_ofNat]
    ring
  have hpos : 0 < t * (z * s * conj w).im := by
    rw [key]
    have h1 : 0 ≤ (1 - t) * (s.re ^ 2 + s.im ^ 2 + 1) := by
      apply mul_nonneg <;> nlinarith
    have h2 : 0 < (s.re ^ 2 - s.im ^ 2 - 1) ^ 2 + 4 * s.re ^ 2 * s.im ^ 2 := by
      have : normSq w = (s.re ^ 2 - s.im ^ 2 - 1) ^ 2 + (2 * s.re * s.im) ^ 2 := by
        rw [hw]; simp [normSq_apply, sq]; ring
      nlinarith
    exact mul_pos hbpos (by linarith)
  exact pos_of_mul_pos_right hpos ht0.le

/-- For `Im z > 0`, `Im (z R(z)) > 0`, so `arg R(z) > -arg z`. -/
theorem im_mul_actionRatio_pos {z : ℂ} (hz : 0 < z.im) : 0 < (z * actionRatio z).im := by
  have hzs : z ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inr hz.ne'
  have hcont : ContinuousOn (fun t : ℝ => z * ((3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))))) (Set.Icc 0 1) := by
    have h2 : ContinuousOn (fun t : ℝ => ((z, t) : ℂ × ℝ)) (Set.Icc 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h3 := (continuousOn_action_param.comp h2 (fun t ht => (⟨hzs, ht⟩ :
      ((z, t) : ℂ × ℝ) ∈ slitPlane ×ˢ Set.Icc (0 : ℝ) 1))).const_smul (3 / 2 * z : ℂ)
    refine h3.congr fun t _ => ?_
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => z * ((3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
      (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le zero_le_one]
  rw [actionRatio_eq_integral_sqrt_one_add_div, ← intervalIntegral.integral_const_mul,
    ← RCLike.im_to_complex, ← intervalIntegral.intervalIntegral_im hi]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact RCLike.continuous_im.comp_continuousOn hcont
  · have h := im_mul_sqrt_one_add_div_pos hz ht.1 ht.2.le
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hre : RCLike.im (z * ((3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
        (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1))))) =
        3 / 2 * Real.sqrt t *
          (z * (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))).im := by
      rw [RCLike.im_to_complex, show z * ((3 / 2 : ℂ) * (Real.sqrt t : ℂ) *
        (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))) =
        ((3 / 2 * Real.sqrt t : ℝ) : ℂ) *
          (z * (sqrt (1 + (1 + (t : ℂ) * (z - 1))) / (1 + (t : ℂ) * (z - 1)))) by
        push_cast; ring, Complex.im_ofReal_mul]
    rw [hre]
    positivity

/-- For `Im z > 0` the action ratio lies in the sector `-arg z < arg R(z) < 0`. -/
theorem arg_actionRatio_mem {z : ℂ} (hz : 0 < z.im) :
    -arg z < arg (actionRatio z) ∧ arg (actionRatio z) < 0 := by
  have hR : (actionRatio z).im < 0 := by
    have := im_actionRatio_mul_im_neg hz.ne'
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hR0 : actionRatio z ≠ 0 := fun h => by simp [h] at hR
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hneg := arg_neg_iff.mpr hR
  refine ⟨?_, hneg⟩
  have hmul : arg (z * actionRatio z) = arg z + arg (actionRatio z) := by
    rw [arg_mul hz0 hR0]
    constructor <;> linarith [arg_pos_of_im_pos hz, arg_lt_pi_of_im_pos hz,
      neg_pi_lt_arg (actionRatio z)]
  linarith [arg_pos_of_im_pos (im_mul_actionRatio_pos hz)]

/-- The argument of the principal square root is half the argument. -/
theorem arg_sqrt_eq {v : ℂ} (hv : v ≠ 0) : arg (sqrt v) = arg v / 2 := by
  have h := arg_cpow_ofReal_of_mem hv (1 / 2) (by
    constructor <;> linarith [neg_pi_lt_arg v, arg_le_pi v, Real.pi_pos])
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, h]
  ring

/-- For `Im z > 0`, `-arg z < arg (√(1+z)/z) < -arg z / 2`. -/
theorem arg_sqrt_one_add_div_mem {z : ℂ} (hz : 0 < z.im) :
    -arg z < arg (sqrt (1 + z) / z) ∧ arg (sqrt (1 + z) / z) < -arg z / 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1z : 0 < (1 + z).im := by simpa using hz
  have h1z0 : 1 + z ≠ 0 := fun h => by simp [h] at h1z
  have hlt : arg (1 + z) < arg z := arg_lt_arg_of_im_conj_mul_pos h1z hz (by
    simp only [map_add, map_one, add_mul, one_mul, add_im, mul_im, conj_re, conj_im]
    nlinarith)
  have hpos := arg_pos_of_im_pos h1z
  have hs0 : sqrt (1 + z) ≠ 0 := fun h => by
    have := sq_complexSqrt (1 + z); rw [h] at this; simp at this; exact h1z0 this.symm
  have hinv : arg z⁻¹ = -arg z := by simp [arg_inv, (arg_lt_pi_of_im_pos hz).ne]
  have hdiv : arg (sqrt (1 + z) / z) = arg (1 + z) / 2 - arg z := by
    rw [div_eq_mul_inv, arg_mul hs0 (inv_ne_zero hz0), hinv, arg_sqrt_eq h1z0]
    · ring
    rw [hinv, arg_sqrt_eq h1z0]
    constructor <;> linarith [arg_pos_of_im_pos hz, arg_lt_pi_of_im_pos hz]
  rw [hdiv]
  constructor <;> linarith

/-- On the upper half-plane the derivative of the coordinate has positive imaginary part. -/
theorem im_deriv_coordinate_pos {z : ℂ} (hz : 0 < z.im) : 0 < (deriv coordinate z).im := by
  have hzs : z ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inr hz.ne'
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero (actionRatio_mem_slitPlane hzs)
  obtain ⟨hR1, hR2⟩ := arg_actionRatio_mem hz
  obtain ⟨hp1, hp2⟩ := arg_sqrt_one_add_div_mem hz
  have ha := arg_lt_pi_of_im_pos hz
  have hpow : arg (actionRatio z ^ (-1 / 3 : ℂ)) = -1 / 3 * arg (actionRatio z) := by
    rw [show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact arg_cpow_ofReal_of_mem hR0 _ (by constructor <;> linarith)
  have hP0 : actionRatio z ^ (-1 / 3 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hR0 h.1
  have hψ0 : sqrt (1 + z) / z ≠ 0 := by
    intro h
    have := hp2; rw [h, arg_zero] at this; linarith
  have hmul : arg (actionRatio z ^ (-1 / 3 : ℂ) * (sqrt (1 + z) / z)) =
      -1 / 3 * arg (actionRatio z) + arg (sqrt (1 + z) / z) := by
    rw [arg_mul hP0 hψ0, hpow]
    rw [hpow]; constructor <;> linarith
  have hneg : (actionRatio z ^ (-1 / 3 : ℂ) * (sqrt (1 + z) / z)).im < 0 := by
    rw [← arg_neg_iff, hmul]; linarith
  rw [(hasDerivAt_coordinate hzs).deriv, neg_mul, neg_im]
  linarith

/-- The coordinate maps the upper half-plane into the lower half-plane. -/
theorem im_coordinate_neg {z : ℂ} (hz : 0 < z.im) : (coordinate z).im < 0 := by
  have hzs : z ∈ slitPlane := by rw [mem_slitPlane_iff]; exact Or.inr hz.ne'
  have hR0 : actionRatio z ≠ 0 := slitPlane_ne_zero (actionRatio_mem_slitPlane hzs)
  obtain ⟨hR1, hR2⟩ := arg_actionRatio_mem hz
  have hz1 : 0 < (z - 1).im := by simpa using hz
  have hlt : arg z < arg (z - 1) := arg_lt_arg_of_im_conj_mul_pos hz hz1 (by
    simp only [mul_sub, mul_one, sub_im, mul_im, conj_re, conj_im]
    nlinarith)
  have hneg1 : arg (1 - z) = arg (z - 1) - π := by
    rw [show 1 - z = -(z - 1) by ring, arg_neg_eq_arg_sub_pi_of_im_pos hz1]
  have hb := arg_lt_pi_of_im_pos hz1
  have hpow : arg (actionRatio z ^ (2 / 3 : ℂ)) = 2 / 3 * arg (actionRatio z) := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact arg_cpow_ofReal_of_mem hR0 _ (by constructor <;> linarith)
  have hP0 : actionRatio z ^ (2 / 3 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hR0 h.1
  have h10 : 1 - z ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hmul : arg ((1 - z) * actionRatio z ^ (2 / 3 : ℂ)) =
      arg (1 - z) + 2 / 3 * arg (actionRatio z) := by
    rw [arg_mul h10 hP0, hpow]
    rw [hpow, hneg1]; constructor <;> linarith
  rw [coordinate_def, ← arg_neg_iff, hmul, hneg1]
  linarith

/-- The action ratio commutes with complex conjugation on the slit plane. -/
theorem actionRatio_conj {z : ℂ} (hz : z ∈ slitPlane) :
    actionRatio (conj z) = conj (actionRatio z) := by
  rw [actionRatio_def, actionRatio_def, map_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, conj_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  have hv : 2 + (t : ℂ) * (z - 1) ∈ slitPlane := by
    rw [show (2 : ℂ) + t * (z - 1) = 1 + (1 + t * (z - 1)) by ring]
    exact one_add_mem_slitPlane (affine_mem_slitPlane hz ⟨ht.1.le, ht.2⟩)
  have hsq : sqrt (2 + (t : ℂ) * (conj z - 1)) = conj (sqrt (2 + (t : ℂ) * (z - 1))) := by
    have h := conj_cpow (2 + (t : ℂ) * (z - 1)) 2⁻¹ (slitPlane_arg_ne_pi hv)
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, conj_ofReal, map_inv₀] at h
    rw [Complex.sqrt, Complex.sqrt, h]
  simp only [map_div₀, map_mul, map_add, map_sub, map_one, conj_ofReal]
  rw [hsq]

/-- The coordinate commutes with complex conjugation on the slit plane. -/
theorem coordinate_conj {z : ℂ} (hz : z ∈ slitPlane) :
    coordinate (conj z) = conj (coordinate z) := by
  rw [coordinate_def, coordinate_def, actionRatio_conj hz,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    conj_cpow _ _ (slitPlane_arg_ne_pi (actionRatio_mem_slitPlane hz)), conj_ofReal, map_mul,
    map_sub, map_one]

/-- **Noshiro–Warschawski criterion.** A function on a convex set is injective if a fixed
multiple of its derivative has positive real part throughout the set. -/
theorem injOn_of_re_mul_deriv_pos {U : Set ℂ} (hU : Convex ℝ U) {f : ℂ → ℂ} (c : ℂ)
    (hf : ∀ z ∈ U, 0 < (c * deriv f z).re) : InjOn f U := by
  intro x hx y hy hxy
  by_contra hne
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let p : ℝ → ℂ := fun t => x + t • (y - x)
  let g : ℝ → ℝ := fun t => (c * f (p t) / (y - x)).re
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ U := fun t ht => hU.add_smul_sub_mem hx hy ht
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (c * deriv f (p t)).re t := by
    intro t ht
    have hfd : HasDerivAt f (deriv f (p t)) (p t) :=
      (differentiableAt_of_deriv_ne_zero fun h => by simpa [h] using hf _ (hp t ht)).hasDerivAt
    have hpd : HasDerivAt p (y - x) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := HasFDerivAt.comp_hasDerivAt t reCLM.hasFDerivAt
      (((hfd.comp t hpd).const_mul c).div_const (y - x))
    simpa [g, Function.comp_def, mul_div_assoc, hd] using hcomp
  have hmono : StrictMonoOn g (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hf (p t) (hp t (interior_subset ht)))
  exact (hmono (by simp) (by simp) zero_lt_one).ne (by simp [g, p, hxy])

/-- On the positive real axis the coordinate is strictly decreasing: `ζ'(x) < 0`. -/
theorem re_neg_deriv_coordinate_ofReal_pos {x : ℝ} (hx : 0 < x) :
    0 < (-1 * deriv coordinate x).re := by
  have hxs : (x : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using hx
  have hA := integral_action_pos hx
  obtain ⟨r, hr, hR⟩ : ∃ r : ℝ, 0 < r ∧ actionRatio x = r :=
    ⟨_, by positivity, actionRatio_ofReal hx⟩
  have hψ : sqrt (1 + (x : ℂ)) / x = ((Real.sqrt (1 + x) / x : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      sqrt_ofReal_of_nonneg (by linarith)]
    push_cast; rfl
  rw [(hasDerivAt_coordinate hxs).deriv, hR, hψ, show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_cpow hr.le]
  simp only [neg_mul, one_mul, neg_neg, ← ofReal_mul, ofReal_re]
  have : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- The coordinate is real on the positive real axis. -/
theorem im_coordinate_ofReal {x : ℝ} (hx : 0 < x) : (coordinate x).im = 0 := by
  rw [coordinate_ofReal hx, ofReal_im]

/-- The coordinate is injective on the slit plane: it is univalent on each open half-plane by
the Noshiro–Warschawski criterion (`Im ζ' > 0` above the axis), strictly decreasing on the
positive axis, and it maps the upper half-plane, the positive axis and the lower half-plane
into the lower half-plane, the real axis and the upper half-plane respectively. -/
theorem injOn_coordinate : InjOn coordinate slitPlane := by
  have hup : InjOn coordinate {c : ℂ | 0 < c.im} :=
    injOn_of_re_mul_deriv_pos (convex_halfSpace_im_gt 0) (-I) fun z hz => by
      have := im_deriv_coordinate_pos hz
      simpa using this
  have hreal : InjOn coordinate {c : ℂ | 0 < c.re ∧ c.im = 0} := by
    refine injOn_of_re_mul_deriv_pos ?_ (-1) fun z hz => ?_
    · intro u hu v hv a b ha hb hab
      simp only [mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul] at hu hv ⊢
      refine ⟨?_, by rw [hu.2, hv.2]; ring⟩
      rcases ha.eq_or_lt with h | h
      · subst h; simp only [zero_add] at hab; subst hab; simpa using hv.1
      · nlinarith [mul_pos h hu.1, mul_nonneg hb hv.1.le]
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.2])
      rw [hz']
      exact re_neg_deriv_coordinate_ofReal_pos hz.1
  have hsign : ∀ z ∈ slitPlane, (0 < z.im → (coordinate z).im < 0) ∧
      (z.im < 0 → 0 < (coordinate z).im) ∧ (z.im = 0 → (coordinate z).im = 0) := by
    intro z hz
    refine ⟨im_coordinate_neg, fun h => ?_, fun h => ?_⟩
    · have hc : 0 < (conj z).im := by simpa using h
      have := im_coordinate_neg hc
      rw [coordinate_conj hz, conj_im] at this
      linarith
    · have hre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr h)
      have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hz']
      exact im_coordinate_ofReal hre
  intro z₁ h₁ z₂ h₂ he
  have s₁ := hsign z₁ h₁
  rw [he] at s₁
  have s₂ := hsign z₂ h₂
  rcases lt_trichotomy z₁.im 0 with a | a | a <;> rcases lt_trichotomy z₂.im 0 with b | b | b
  · have hc : InjOn coordinate {c : ℂ | 0 < c.im} := hup
    have e := hc (show 0 < (conj z₁).im by simpa using a) (show 0 < (conj z₂).im by simpa using b)
      (by rw [coordinate_conj h₁, coordinate_conj h₂, he])
    simpa using congrArg conj e
  · linarith [s₁.2.1 a, s₂.2.2 b]
  · linarith [s₁.2.1 a, s₂.1 b]
  · linarith [s₁.2.2 a, s₂.2.1 b]
  · exact hreal ⟨(mem_slitPlane_iff.mp h₁).resolve_right (not_not.mpr a), a⟩
      ⟨(mem_slitPlane_iff.mp h₂).resolve_right (not_not.mpr b), b⟩ he
  · linarith [s₁.2.2 a, s₂.1 b]
  · linarith [s₁.1 a, s₂.2.1 b]
  · linarith [s₁.1 a, s₂.2.2 b]
  · exact hup a b he

end ActionIntegral

/-- The coordinate and prefactor are analytic on the full slit plane, with
nonzero removable ratios, analytic inverse and exact action identities on both
positive real regimes. Olver, Chapter 11, §10, pp. 420–421. -/
theorem coordinate_properties :
    AnalyticOnNhd ℂ coordinate slitPlane ∧ AnalyticOnNhd ℂ prefactor slitPlane ∧
      AnalyticOnNhd ℂ perturbation (coordinate '' slitPlane) ∧
      InjOn coordinate slitPlane ∧ IsOpen (coordinate '' slitPlane) ∧
      IsSimplyConnected (coordinate '' slitPlane) ∧
      AnalyticOnNhd ℂ (Function.invFunOn coordinate slitPlane) (coordinate '' slitPlane) ∧
      coordinate 1 = 0 ∧ deriv coordinate 1 = -(2 : ℂ) ^ (1 / 3 : ℂ) ∧
      prefactor 1 = (2 : ℂ) ^ (1 / 3 : ℂ) ∧
      (∀ z ∈ slitPlane, actionRatio z ∈ slitPlane ∧ prefactor z ≠ 0 ∧
        deriv coordinate z ≠ 0 ∧
        coordinate z * deriv coordinate z ^ 2 = (1 - z ^ 2) / z ^ 2) ∧
      (∀ x : ℝ, 0 < x → x < 1 → 0 < (coordinate x).re ∧ (coordinate x).im = 0 ∧
        (2 / 3 : ℝ) * (coordinate x).re ^ (3 / 2 : ℝ) =
          Real.log ((1 + Real.sqrt (1 - x ^ 2)) / x) - Real.sqrt (1 - x ^ 2)) ∧
      (∀ x : ℝ, 1 < x → (coordinate x).re < 0 ∧ (coordinate x).im = 0 ∧
        (2 / 3 : ℝ) * (-(coordinate x).re) ^ (3 / 2 : ℝ) =
          Real.sqrt (x ^ 2 - 1) - Real.arccos x⁻¹) :=
  ⟨analyticOnNhd_coordinate, analyticOnNhd_prefactor,
    analyticOnNhd_perturbation injOn_coordinate, injOn_coordinate, isOpen_image_coordinate,
    isSimplyConnected_image_coordinate injOn_coordinate,
    analyticOnNhd_invFunOn_coordinate injOn_coordinate, coordinate_one,
    hasDerivAt_coordinate_one.deriv, prefactor_one,
    fun _ hz => ⟨actionRatio_mem_slitPlane hz, prefactor_ne_zero hz,
      deriv_coordinate_ne_zero hz, coordinate_mul_deriv_sq hz⟩,
    fun _ hx0 hx1 => coordinate_ofReal_of_lt_one hx0 hx1,
    fun _ hx => coordinate_ofReal_of_one_lt hx⟩

/-- The apparent poles at the turning point cancel in the analytic perturbation.
Olver, Chapter 11, (10.06), p. 420. -/
theorem perturbation_coordinate_eq {z : ℂ} (hz : z ∈ slitPlane) (hz_one : z ≠ 1) :
    perturbation (coordinate z) = 5 / (16 * coordinate z ^ 2) +
      coordinate z * z ^ 2 * (z ^ 2 + 4) / (4 * (z ^ 2 - 1) ^ 3) := by
  obtain ⟨hζan, hPan, -, hinj, -, -, -, -, -, -, hprop, -, -⟩ := coordinate_properties
  set U : Set ℂ := slitPlane ∩ {w | w ≠ 1}
  have hUo : IsOpen U := isOpen_slitPlane.inter isOpen_ne
  have hzU : z ∈ U := ⟨hz, hz_one⟩
  set D1 := deriv coordinate with hD1def
  set D2 := deriv D1 with hD2def
  set D3 := deriv D2 with hD3def
  have hD0 : AnalyticOnNhd ℂ D1 slitPlane := hζan.deriv
  have hD1 : AnalyticOnNhd ℂ D2 slitPlane := hD0.deriv
  have hne0 (w : ℂ) (hw : w ∈ slitPlane) : w ≠ 0 := slitPlane_ne_zero hw
  have hnem1 (w : ℂ) (hw : w ∈ slitPlane) : 1 + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this] at hw
    simp [mem_slitPlane_iff] at hw
    linarith
  have hAdiff (w : ℂ) (hw : w ∈ slitPlane) : DifferentiableAt ℂ amplitude w := by
    have hs : DifferentiableAt ℂ sqrt w := by
      have heq : sqrt =ᶠ[𝓝 w] fun u => exp (log u / 2) := by
        filter_upwards [isOpen_ne.mem_nhds (hne0 w hw)] with u hu
        exact sqrt_eq_exp hu
      exact (((DifferentiableAt.clog differentiableAt_id hw).div_const 2).cexp
        ).congr_of_eventuallyEq heq
    exact (hs.mul (hPan w hw).differentiableAt).div_const _
  have hA4 (w : ℂ) (hw : w ∈ U) : amplitude w ^ 4 * D1 w ^ 2 = 1 := by
    obtain ⟨-, -, -, hrel⟩ := hprop w hw.1
    have hw0 := hne0 w hw.1
    have h1w := hnem1 w hw.1
    have hsq : sqrt w ^ 2 = w := by
      rw [sqrt_eq_exp hw0, ← exp_nat_mul]; push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, exp_log hw0]
    have hR4 : (actionRatio w ^ (1/6 : ℂ)) ^ 4 = actionRatio w ^ (2/3 : ℂ) := by
      rw [← cpow_nat_mul]; norm_num
    have h14 : ((1 + w) ^ (1/4 : ℂ)) ^ 4 = 1 + w := by
      rw [← cpow_nat_mul]; norm_num
    have hq0 : (1 + w) ^ (1/4 : ℂ) ≠ 0 := by
      intro h; apply h1w; rw [← h14, h]; ring
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    have hA : amplitude w ^ 4 * (1 + w) = w ^ 2 * actionRatio w ^ (2/3:ℂ) := by
      have hAw : amplitude w = sqrt w * actionRatio w ^ (1/6:ℂ) / (1 + w) ^ (1/4:ℂ) := by
        rw [amplitude_def, prefactor_def]; field_simp
      rw [hAw, div_pow, mul_pow, show sqrt w ^ 4 = (sqrt w ^ 2) ^ 2 by ring, hsq, hR4, h14]
      field_simp
    have hζ : coordinate w = (1 - w) * actionRatio w ^ (2/3:ℂ) := coordinate_def w
    have hrel' : coordinate w * D1 w ^ 2 * w ^ 2 = 1 - w ^ 2 := by
      rw [hrel]; field_simp
    have h1w2 : 1 - w ^ 2 ≠ 0 := by
      have : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.2)
      rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]; exact mul_ne_zero this h1w
    have h0 : (amplitude w ^ 4 * D1 w ^ 2 - 1) * (1 - w ^ 2) = 0 := by
      linear_combination (1 - w) * D1 w ^ 2 * hA - w ^ 2 * D1 w ^ 2 * hζ + hrel'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h1w2)
  have hAne (w : ℂ) (hw : w ∈ U) : amplitude w ≠ 0 := by
    intro h; have := hA4 w hw; rw [h] at this; simp at this
  have hD1ne (w : ℂ) (hw : w ∈ slitPlane) : D1 w ≠ 0 := (hprop w hw).2.2.1
  have hAd (w : ℂ) (hw : w ∈ U) : deriv amplitude w = -amplitude w * D2 w / (2 * D1 w) := by
    have hA := (hAdiff w hw.1).hasDerivAt
    have hD := (hD0 w hw.1).differentiableAt.hasDerivAt
    have h1 := (hA.pow 4).mul (hD.pow 2)
    have h2 : HasDerivAt (fun u => amplitude u ^ 4 * D1 u ^ 2) 0 w :=
      (hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds hw) fun u hu => hA4 u hu)
    have h3 := h1.unique h2
    have hAw := hAne w hw
    have hDw := hD1ne w hw.1
    rw [eq_div_iff (mul_ne_zero two_ne_zero hDw)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hAw) (mul_ne_zero two_ne_zero hDw))
    norm_num at h3
    linear_combination h3
  have hrelS (w : ℂ) (hw : w ∈ slitPlane) :
      ∀ᶠ u in 𝓝 w, coordinate u * D1 u ^ 2 = (1 - u ^ 2) / u ^ 2 :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hw) fun u hu => (hprop u hu).2.2.2
  have hR1 (w : ℂ) (hw : w ∈ slitPlane) :
      D1 w ^ 3 + 2 * coordinate w * D1 w * D2 w = -2 / w ^ 3 := by
    have hζ := (hζan w hw).differentiableAt.hasDerivAt
    have hD := (hD0 w hw).differentiableAt.hasDerivAt
    have h1 := hζ.mul (hD.pow 2)
    have hw0 := hne0 w hw
    have hf : HasDerivAt (fun u : ℂ => (1 - u ^ 2) / u ^ 2) (-2 / w ^ 3) w := by
      have hp : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w) w := by
        simpa using hasDerivAt_pow 2 w
      have := (hp.const_sub 1).div hp (pow_ne_zero 2 hw0)
      convert this using 1
      field_simp; ring
    have h3 := h1.unique (hf.congr_of_eventuallyEq (hrelS w hw))
    norm_num at h3
    linear_combination h3
  have hR2 : 3 * D1 z ^ 2 * D2 z + 2 * (D1 z * D1 z * D2 z + coordinate z * D2 z * D2 z +
      coordinate z * D1 z * D3 z) = 6 / z ^ 4 := by
    have hζ := (hζan z hz).differentiableAt.hasDerivAt
    have hD := (hD0 z hz).differentiableAt.hasDerivAt
    have hD' := (hD1 z hz).differentiableAt.hasDerivAt
    have h1 := (hD.pow 3).add (((hζ.const_mul 2).mul hD).mul hD')
    have hz0 := hne0 z hz
    have hf : HasDerivAt (fun u : ℂ => -2 / u ^ 3) (6 / z ^ 4) z := by
      have hp : HasDerivAt (fun u : ℂ => u ^ 3) (3 * z ^ 2) z := by
        simpa using hasDerivAt_pow 3 z
      have := (hasDerivAt_const z (-2:ℂ)).div hp (pow_ne_zero 3 hz0)
      convert this using 1
      field_simp; ring
    have h3 := h1.unique (hf.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun u hu => hR1 u hu))
    norm_num at h3
    linear_combination h3
  have hA := (hAdiff z hz).hasDerivAt
  have hD := (hD0 z hz).differentiableAt.hasDerivAt
  have hD' := (hD1 z hz).differentiableAt.hasDerivAt
  have hz0 := hne0 z hz
  have hDz := hD1ne z hz
  have hAz := hAne z hzU
  have hev : deriv amplitude =ᶠ[𝓝 z] fun w => -amplitude w * D2 w / (2 * D1 w) :=
    Filter.eventually_of_mem (hUo.mem_nhds hzU) fun w hw => hAd w hw
  have hdd := (hA.neg.mul hD').div (hD.const_mul 2) (mul_ne_zero two_ne_zero hDz)
  have hA2 := hev.deriv_eq.trans hdd.deriv
  have h1z2 : 1 - z ^ 2 ≠ 0 := by
    have : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_one)
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; exact mul_ne_zero this (hnem1 z hz)
  have hz21 : z ^ 2 - 1 ≠ 0 := by
    intro h; apply h1z2; linear_combination -h
  have hrel := (hprop z hz).2.2.2
  have hζ0 : coordinate z ≠ 0 := by
    intro h; rw [h, zero_mul] at hrel
    exact div_ne_zero h1z2 (pow_ne_zero 2 hz0) hrel.symm
  have hD2eq : D2 z = (-2 / z ^ 3 - D1 z ^ 3) / (2 * coordinate z * D1 z) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hζ0) hDz)]
    linear_combination hR1 z hz
  have hD3eq : D3 z = (6 / z ^ 4 - 3 * D1 z ^ 2 * D2 z - 2 * D1 z * D1 z * D2 z -
      2 * coordinate z * D2 z * D2 z) / (2 * coordinate z * D1 z) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hζ0) hDz)]
    linear_combination hR2
  have hζeq : coordinate z = (1 - z ^ 2) / z ^ 2 / D1 z ^ 2 := by
    rw [← hrel]; field_simp
  rw [perturbation_def]
  simp only
  rw [hinj.leftInvOn_invFunOn hz, hA2, ← hD1def, ← hD2def, ← hD3def]
  simp only [Pi.neg_apply, Pi.mul_apply]
  rw [hAd z hzU, hD3eq, hD2eq, hζeq]
  field_simp
  ring

/-- The four separately normalized Airy comparison functions for `J,Y,H1,H2`.
Olver, Chapter 11, (10.17)–(10.20), pp. 422–423. -/
@[expose]
def airyComparison (k : Fin 4) (ζ : ℂ) : ℂ :=
  if k = 0 then DLMF.Airy.airyAi ζ else if k = 1 then -DLMF.Airy.airyBi ζ else
    let σ : ℂ := if k = 2 then 1 else -1
    2 * exp (-σ * Real.pi * I / 3) * DLMF.Airy.airyAi (exp (σ * 2 * Real.pi * I / 3) * ζ)

/-- The defining four comparison branches. -/
theorem airyComparison_def (k : Fin 4) (ζ : ℂ) : airyComparison k ζ =
    if k = 0 then DLMF.Airy.airyAi ζ else if k = 1 then -DLMF.Airy.airyBi ζ else
      let σ : ℂ := if k = 2 then 1 else -1
      2 * exp (-σ * Real.pi * I / 3) * DLMF.Airy.airyAi (exp (σ * 2 * Real.pi * I / 3) * ζ) := rfl

/-- The corresponding four canonical cylinder functions. -/
@[expose]
def cylinder (k : Fin 4) (ν z : ℂ) : ℂ :=
  if k = 0 then besselJ ν z else if k = 1 then besselY ν z else
    if k = 2 then hankelH1 ν z else hankelH2 ν z

/-- The defining cylinder-function selection. -/
theorem cylinder_def (k : Fin 4) (ν z : ℂ) : cylinder k ν z =
    if k = 0 then besselJ ν z else if k = 1 then besselY ν z else
      if k = 2 then hankelH1 ν z else hankelH2 ν z := rfl

/-- The actual two-series finite Airy approximation, with both series truncated
before index `N`. Olver, Chapter 11, (10.17)–(10.20), pp. 422–423. -/
@[expose]
def approximation (A B : ℕ → ℂ → ℂ) (k : Fin 4) (ν : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  let ζ := coordinate z
  let x := (ν ^ (2 / 3 : ℝ) : ℝ) * ζ
  prefactor z * (ν ^ (-1 / 3 : ℝ) : ℝ) *
    (airyComparison k x * ∑ s ∈ range N, A s ζ / (ν : ℂ) ^ (2 * s) +
      (ν ^ (-4 / 3 : ℝ) : ℝ) * deriv (airyComparison k) x *
        ∑ s ∈ range N, B s ζ / (ν : ℂ) ^ (2 * s))

/-- The defining finite compound approximation. -/
theorem approximation_def (A B : ℕ → ℂ → ℂ) (k : Fin 4) (ν : ℝ) (N : ℕ) (z : ℂ) :
    approximation A B k ν N z =
      let ζ := coordinate z
      let x := (ν ^ (2 / 3 : ℝ) : ℝ) * ζ
      prefactor z * (ν ^ (-1 / 3 : ℝ) : ℝ) *
        (airyComparison k x * ∑ s ∈ range N, A s ζ / (ν : ℂ) ^ (2 * s) +
          (ν ^ (-4 / 3 : ℝ) : ℝ) * deriv (airyComparison k) x *
            ∑ s ∈ range N, B s ζ / (ν : ℂ) ^ (2 * s)) := rfl

/-- One common normalized coefficient pair gives all four full expansions and
their derivatives uniformly in every unbounded proper sector of the slit plane.
The majorants include both Airy value and derivative, retaining control at zeros;
each Hankel function has its own recessive comparison rather than a difference
of separately bounded dominant errors. Olver, Chapter 11, §10, pp. 421–426. -/
@[dlmf 10.20.E4, dlmf 10.20.E5, dlmf 10.20.E6, dlmf 10.20.E7
  "different convention: one normalized coefficient pair, remainder bounds in |ph z| ≤ π - δ"]
theorem exists_uniform_cylinder_turningPoint_coefficients :
    ∃ A B : ℕ → ℂ → ℂ,
      IsTurningPointCoefficientSequence perturbation A B (coordinate '' slitPlane) ∧
      (∀ s : ℕ, 0 < s → Tendsto (fun x : ℝ => A s x) atBot (𝓝 0)) ∧
      ∀ (δ : ℝ), 0 < δ → δ < Real.pi → ∀ N : ℕ,
        ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (ν : ℝ) (z : ℂ) (k : Fin 4),
          R ≤ ν → z ∈ slitPlane → |arg z| ≤ Real.pi - δ →
          let x := (ν ^ (2 / 3 : ℝ) : ℝ) * coordinate z
          let M := ‖airyComparison k x‖ + ‖deriv (airyComparison k) x‖ /
            (1 + Real.sqrt ‖x‖)
          let D := ‖deriv (airyComparison k) x‖ + (1 + Real.sqrt ‖x‖) * ‖airyComparison k x‖
          ‖cylinder k ν (ν * z) - approximation A B k ν N z‖ ≤
            C * ‖prefactor z‖ * M / ν ^ (2 * N + 1 / 3 : ℝ) ∧
          ‖deriv (cylinder k ν) (ν * z) - deriv (approximation A B k ν N) z / ν‖ ≤
            C * (‖deriv prefactor z‖ * M +
              ν ^ (2 / 3 : ℝ) * ‖prefactor z * deriv coordinate z‖ * D) /
                ν ^ (2 * N + 4 / 3 : ℝ) := by
  sorry

end DLMF.Bessel.TurningPoint
