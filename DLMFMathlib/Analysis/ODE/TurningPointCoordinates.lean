/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Set.Function
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Liouville coordinates at simple zeros and poles

The real simple-zero coordinate is an actual weighted integral of the positive
factor `F=f/(x-x0)`, including its removable ratio at the turning point. Analytic
local coordinates also retain the simple-pole normalization and transformed
double-pole coefficient. Source: Olver, *Asymptotics and Special Functions*,
Chapter 10, §1, pp. 362–363; Chapter 11, Lemma 3.1, p. 399;
Chapter 12, §2, pp. 438–440.
The real normalization uses the exact square-root moment. A normalized complex power
near one constructs the local amplitude with the specified square-root branch.
Mathlib's inverse-function theorem identifies a supplied local right inverse with the
local inverse. Analytic divided slopes then remove the simple-pole perturbation's
apparent singularity without imposing any value on the totalized quotients there.
The analytic weighted Euler primitive constructs the simple-zero and simple-pole
coordinates, with every normalized complex power taken near one.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace ODE.RealTurningPoint

/-- The removable ratio `zeta(x)/(x-x0)` for `f(x)=(x-x0)*F(x)`, with the
positive real branch when `F>0`. Olver, Chapter 11, Lemma 3.1, p. 399. -/
def ratio (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * ∫ t : ℝ in 0..1,
    Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))) ^ (2 / 3 : ℝ)

/-- The defining weighted integral of the removable ratio. -/
theorem ratio_def (F : ℝ → ℝ) (x₀ x : ℝ) : ratio F x₀ x =
    ((3 / 2 : ℝ) * ∫ t : ℝ in 0..1,
      Real.sqrt t * Real.sqrt (F (x₀ + t * (x - x₀)))) ^ (2 / 3 : ℝ) := rfl

/-- The increasing real turning-point coordinate. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
def coordinate (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := (x - x₀) * ratio F x₀ x

/-- The coordinate is the linear factor times its removable positive ratio. -/
theorem coordinate_def (F : ℝ → ℝ) (x₀ x : ℝ) :
    coordinate F x₀ x = (x - x₀) * ratio F x₀ x := rfl

/-- The turning point maps to zero. -/
@[simp] theorem coordinate_self (F : ℝ → ℝ) (x₀ : ℝ) : coordinate F x₀ x₀ = 0 := by
  simp [coordinate]

/-- The positive scale `h=f/zeta`, extended through the turning point.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def scale (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := F x / ratio F x₀ x

/-- The defining removable scale. -/
theorem scale_def (F : ℝ → ℝ) (x₀ x : ℝ) : scale F x₀ x = F x / ratio F x₀ x := rfl

/-- The Liouville amplitude `h^(-1/4)` with positive real branch.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def amplitude (F : ℝ → ℝ) (x₀ x : ℝ) : ℝ := scale F x₀ x ^ (-1 / 4 : ℝ)

/-- The defining positive-branch amplitude. -/
theorem amplitude_def (F : ℝ → ℝ) (x₀ x : ℝ) :
    amplitude F x₀ x = scale F x₀ x ^ (-1 / 4 : ℝ) := rfl

/-- The transformed perturbation evaluated at `zeta(x)`, using the nonsingular
amplitude formula rather than cancellation of apparent poles.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
def perturbation (F : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) : ℂ :=
  (g x - (deriv (deriv (amplitude F x₀)) x / amplitude F x₀ x : ℝ)) / scale F x₀ x

/-- The defining nonsingular transformed perturbation. -/
theorem perturbation_def (F : ℝ → ℝ) (g : ℝ → ℂ) (x₀ x : ℝ) :
    perturbation F g x₀ x =
      (g x - (deriv (deriv (amplitude F x₀)) x / amplitude F x₀ x : ℝ)) / scale F x₀ x := rfl

/-- The exact coordinate normalization at the turning point.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem values_at_turningPoint {F : ℝ → ℝ} {x₀ : ℝ} (hF : 0 < F x₀) :
    ratio F x₀ x₀ = F x₀ ^ (1 / 3 : ℝ) ∧
    scale F x₀ x₀ = F x₀ ^ (2 / 3 : ℝ) ∧
    amplitude F x₀ x₀ = F x₀ ^ (-1 / 6 : ℝ) := by
  have hI : (∫ t : ℝ in 0..1, Real.sqrt t) = 2 / 3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hr : ratio F x₀ x₀ = F x₀ ^ (1 / 3 : ℝ) := by
    simp only [ratio, sub_self, mul_zero, add_zero, intervalIntegral.integral_mul_const, hI]
    have hc : (3 / 2 : ℝ) * (2 / 3 * Real.sqrt (F x₀)) = Real.sqrt (F x₀) := by ring
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_mul hF.le]
    norm_num
  have hs : scale F x₀ x₀ = F x₀ ^ (2 / 3 : ℝ) := by
    rw [scale, hr]
    calc
      F x₀ / F x₀ ^ (1 / 3 : ℝ) = F x₀ ^ (1 : ℝ) / F x₀ ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_one]
      _ = F x₀ ^ (2 / 3 : ℝ) := by rw [← Real.rpow_sub hF]; norm_num
  refine ⟨hr, hs, ?_⟩
  rw [amplitude, hs, ← Real.rpow_mul hF.le]
  norm_num

/-- The ratio, scale and amplitude have two continuous derivatives through the
turning point, and the coordinate has positive derivative `sqrt(h)`.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem regularity {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) :
    ContDiffOn ℝ 2 (ratio F x₀) D ∧ ContDiffOn ℝ 2 (scale F x₀) D ∧
    ContDiffOn ℝ 2 (amplitude F x₀) D ∧ ContDiffOn ℝ 3 (coordinate F x₀) D ∧
    ∀ x ∈ D, 0 < ratio F x₀ x ∧ 0 < scale F x₀ x ∧ 0 < amplitude F x₀ x ∧
      deriv (coordinate F x₀) x = Real.sqrt (scale F x₀ x) ∧
      coordinate F x₀ x * scale F x₀ x = (x - x₀) * F x := by
  sorry

/-- Both signed integral definitions agree with the single removable coordinate.
Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem coordinate_integrals {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {x : ℝ} (hx : x ∈ D) :
    (x₀ ≤ x → (2 / 3 : ℝ) * coordinate F x₀ x ^ (3 / 2 : ℝ) =
      ∫ t in x₀..x, Real.sqrt ((t - x₀) * F t)) ∧
    (x ≤ x₀ → (2 / 3 : ℝ) * (-coordinate F x₀ x) ^ (3 / 2 : ℝ) =
      ∫ t in x..x₀, Real.sqrt (-(t - x₀) * F t)) := by
  sorry

/-- The coordinate has a differentiable inverse on its open image, with positive
inverse derivative. Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem inverse_properties {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) :
    let zeta := coordinate F x₀
    let X := Function.invFunOn zeta D
    StrictMonoOn zeta D ∧ (∀ x ∈ D, X (zeta x) = x) ∧
      (∀ y ∈ zeta '' D, X y ∈ D ∧ zeta (X y) = y) ∧ ContDiffOn ℝ 2 X (zeta '' D) ∧
      ∀ y ∈ zeta '' D, deriv X y = (Real.sqrt (scale F x₀ (X y)))⁻¹ := by
  sorry

/-- The transformed perturbation is continuous both in the original variable and
in the turning-point variable, including zero. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
theorem continuousOn_perturbation {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) {g : ℝ → ℂ} (hg : ContinuousOn g D) :
    ContinuousOn (perturbation F g x₀) D ∧
      ContinuousOn (fun y => perturbation F g x₀ (Function.invFunOn (coordinate F x₀) D y))
        (coordinate F x₀ '' D) := by
  sorry

/-- Away from the turning point the nonsingular perturbation is the displayed
formula with its apparent double poles. Olver, Chapter 11,
Lemma 3.1, p. 399. -/
theorem perturbation_eq_away {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) (g : ℝ → ℂ) {x : ℝ} (hx : x ∈ D) (hxx₀ : x ≠ x₀) :
    let f := fun t => (t - x₀) * F t
    let zeta := coordinate F x₀ x
    perturbation F g x₀ x = (zeta / f x : ℝ) * g x +
      (5 / (16 * zeta ^ 2) + zeta *
        (4 * f x * deriv (deriv f) x - 5 * deriv f x ^ 2) / (16 * f x ^ 3) : ℝ) := by
  sorry

/-- The exact Liouville transformation through the real turning point.
It retains the continuous perturbation at zero without cancelling singular
fractions there. Olver, Chapter 11, Lemma 3.1, p. 399. -/
theorem transformed_equation {D : Set ℝ} (hD : IsOpen D) (hconvex : Convex ℝ D)
    {F : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ D) (hF : ContDiffOn ℝ 2 F D)
    (hpositive : ∀ x ∈ D, 0 < F x) (g : ℝ → ℂ) (u : ℂ) {x : ℝ} (hx : x ∈ D)
    {W : ℝ → ℂ} (hW : ContDiffAt ℝ 2 W (coordinate F x₀ x)) :
    let w := fun t => (amplitude F x₀ t : ℂ) * W (coordinate F x₀ t)
    deriv (deriv w) x - (u ^ 2 * ((x - x₀) * F x : ℝ) + g x) * w x =
      (amplitude F x₀ x * scale F x₀ x : ℝ) *
        (deriv (deriv W) (coordinate F x₀ x) -
          (u ^ 2 * coordinate F x₀ x + perturbation F g x₀ x) * W (coordinate F x₀ x)) := by
  sorry

end ODE.RealTurningPoint

namespace Complex

/-- A continuous local right inverse of a function with a nonzero strict derivative
is also a local left inverse, provided its base-point value is the inverse base point. -/
theorem _root_.HasStrictDerivAt.eventually_left_inverse_of_eventually_right_inverse
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f g : 𝕜 → 𝕜} {a : 𝕜} {f' : 𝕜} (hf : HasStrictDerivAt f f' a) (hne : f' ≠ 0)
    (hg : ContinuousAt g (f a)) (hga : g (f a) = a)
    (he : (fun y => f (g y)) =ᶠ[𝓝 (f a)] id) :
    (fun z => g (f z)) =ᶠ[𝓝 a] id := by
  let r := hf.localInverse f f' a hne
  have hr : (fun z => r (f z)) =ᶠ[𝓝 a] id := hf.eventually_left_inverse hne
  have hgr : g =ᶠ[𝓝 (f a)] r := by
    have ht : Tendsto g (𝓝 (f a)) (𝓝 a) := by simpa only [hga] using hg.tendsto
    filter_upwards [he, ht.eventually hr] with y hey hry
    rw [hey] at hry
    exact hry.symm
  filter_upwards [hf.hasDerivAt.continuousAt.tendsto.eventually hgr, hr] with z hzr hrz
  exact hzr.trans hrz

open MeasureTheory

/-- A nonvanishing analytic germ has a normalized analytic square root and a
normalized Euler primitive for every integrable real weight exponent. -/
theorem exists_analytic_normalized_euler_primitive {F : ℂ → ℂ} {z₀ : ℂ} {α : ℝ}
    (hF : AnalyticAt ℂ F z₀) (hF0 : F z₀ ≠ 0) (hα : -1 < α) :
    ∃ g J : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ AnalyticAt ℂ J z₀ ∧
      g z₀ = 1 ∧ J z₀ = 1 ∧
      (fun z => g z ^ 2) =ᶠ[𝓝 z₀] (fun z => F z / F z₀) ∧
      (fun z => (z - z₀) * deriv J z + ((α + 1 : ℝ) : ℂ) * J z)
        =ᶠ[𝓝 z₀] (fun z => ((α + 1 : ℝ) : ℂ) * g z) := by
  let g := fun z => (F z / F z₀) ^ (1 / 2 : ℂ)
  have hg : AnalyticAt ℂ g z₀ := (hF.div_const).cpow analyticAt_const
    (by simp [div_self hF0])
  have hg0 : g z₀ = 1 := by simp [g, div_self hF0]
  let h := fun w => g (z₀ + w)
  have hh0 : AnalyticAt ℂ h 0 := by
    have ha : AnalyticAt ℂ (fun w : ℂ => z₀ + w) 0 := analyticAt_const.add analyticAt_id
    exact hg.comp_of_eq ha (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh0.eventually_analyticAt
  have hh : AnalyticOnNhd ℂ h (Metric.ball 0 r) := fun w hw => hball hw
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 r) :=
    (convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr)
  let I := weightedRayPrimitive α h
  have hI : AnalyticOnNhd ℂ I (Metric.ball 0 r) :=
    analyticOnNhd_weightedRayPrimitive hα Metric.isOpen_ball hstar hh
  let C : ℂ := ((α + 1 : ℝ) : ℂ)
  let K := fun w => C * I w
  have hK : AnalyticOnNhd ℂ K (Metric.ball 0 r) := fun w hw => analyticAt_const.mul (hI w hw)
  have hC : C ≠ 0 := by
    dsimp only [C]
    exact_mod_cast (ne_of_gt (by linarith : 0 < α + 1))
  have hK0 : K 0 = 1 := by
    dsimp only [K, I]
    rw [weightedRayPrimitive_zero hα]
    simp only [h, add_zero, hg0, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, mul_one, C]
    exact mul_inv_cancel₀ hC
  let J := fun z => K (z - z₀)
  have hJ : AnalyticAt ℂ J z₀ :=
    (hK 0 (Metric.mem_ball_self hr)).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self z₀)
  refine ⟨g, J, hg, hJ, hg0, ?_, ?_, ?_⟩
  · simpa only [J, sub_self] using hK0
  · filter_upwards [] with z
    dsimp only [g]
    rw [← cpow_mul_nat]
    have hc : (1 / 2 : ℂ) * (2 : ℕ) = 1 := by norm_num
    rw [hc, cpow_one]
  · have ht : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := by
      have hcont : ContinuousAt (fun z : ℂ => z - z₀) z₀ := continuousAt_id.sub_const z₀
      simpa only [sub_self] using hcont.tendsto
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hr)] with z hz
    have hKd : deriv K (z - z₀) = C * deriv I (z - z₀) :=
      ((hI _ hz).differentiableAt.hasDerivAt.const_mul C).deriv
    have hJd : deriv J z = deriv K (z - z₀) := by
      have hd := ((hK _ hz).differentiableAt.hasDerivAt).comp z
        ((hasDerivAt_id z).sub_const z₀)
      simpa only [Function.comp_def, id_eq, J, mul_one] using hd.deriv
    rw [hJd, hKd]
    have he := weightedRayPrimitive_complex_differential_equation hα Metric.isOpen_ball hstar hh hz
    dsimp only [J, K, h, I, C] at *
    have hadd : z₀ + (z - z₀) = z := by ring
    rw [hadd] at he
    linear_combination ((α + 1 : ℝ) : ℂ) * he

/-- A simple analytic zero admits an analytic Liouville coordinate with any
chosen cube root of the derivative, and an analytic local inverse.
Olver, Chapter 10, §1, pp. 362–363. -/
theorem exists_analytic_simpleZero_liouville_coordinate {f : ℂ → ℂ} {z₀ d : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hzero : f z₀ = 0) (hne : deriv f z₀ ≠ 0)
    (hd : d ^ 3 = deriv f z₀) :
    ∃ zeta X : ℂ → ℂ, AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = d ∧ X 0 = z₀ ∧
      (fun z => zeta z * deriv zeta z ^ 2) =ᶠ[𝓝 z₀] f ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  let R := dslope f z₀
  have hR : AnalyticAt ℂ R z₀ := hf.dslope z₀
  have hR0 : R z₀ = deriv f z₀ := dslope_same f z₀
  have hRne : R z₀ ≠ 0 := hR0 ▸ hne
  have hfactor (z : ℂ) : (z - z₀) * R z = f z := by
    simpa only [hzero, sub_zero, smul_eq_mul] using sub_smul_dslope f z₀ z
  have hd' : d ^ 3 = R z₀ := hd.trans hR0.symm
  have hdne : d ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0)] at hd'
    exact hRne hd'.symm
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ :=
    exists_analytic_normalized_euler_primitive hR hRne (by norm_num : -1 < (1 / 2 : ℝ))
  let V := fun z => J z ^ (2 / 3 : ℂ)
  have hV : AnalyticAt ℂ V z₀ := hJ.cpow analyticAt_const (by rw [hJ0]; simp)
  have hV0 : V z₀ = 1 := by simp [V, hJ0]
  have hV3 : (fun z => V z ^ 3) =ᶠ[𝓝 z₀] (fun z => J z ^ 2) := by
    filter_upwards [] with z
    dsimp only [V]
    rw [← cpow_mul_nat]
    have hc : (2 / 3 : ℂ) * (3 : ℕ) = 2 := by norm_num
    rw [hc, cpow_two]
  have hV3d : (fun z => 3 * V z ^ 2 * deriv V z) =ᶠ[𝓝 z₀]
      (fun z => 2 * J z * deriv J z) := by
    filter_upwards [hV3.deriv, hV.eventually_analyticAt, hJ.eventually_analyticAt]
      with z he hVz hJz
    have hdV : deriv (fun w => V w ^ 3) z = 3 * V z ^ 2 * deriv V z := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub] using
        (hVz.differentiableAt.hasDerivAt.pow 3).deriv
    have hdJ : deriv (fun w => J w ^ 2) z = 2 * J z * deriv J z := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (hJz.differentiableAt.hasDerivAt.pow 2).deriv
    rw [hdV, hdJ] at he
    exact he
  let zeta := fun z => d * (z - z₀) * V z
  have hzeta : AnalyticAt ℂ zeta z₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul hV
  have hzeta0 : zeta z₀ = 0 := by simp [zeta]
  have hderiv (z : ℂ) (hVz : AnalyticAt ℂ V z) :
      deriv zeta z = d * (V z + (z - z₀) * deriv V z) := by
    have h := (((hasDerivAt_id z).sub_const z₀).mul
      hVz.differentiableAt.hasDerivAt).const_mul d
    simpa only [zeta, Pi.mul_apply, id_eq, one_mul, mul_assoc] using h.deriv
  have hd0 : deriv zeta z₀ = d := by
    rw [hderiv z₀ hV]
    simp only [hV0, sub_self, zero_mul, add_zero, mul_one]
  have hzetane : deriv zeta z₀ ≠ 0 := by rw [hd0]; exact hdne
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta z₀) z₀ hzetane
  have hX : AnalyticAt ℂ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hzetane
  have hX0 : X 0 = z₀ := by
    have ht := (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hzetane).localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_⟩
  · have hVne : ∀ᶠ z in 𝓝 z₀, V z ≠ 0 := hV.continuousAt.eventually_ne (by rw [hV0]; norm_num)
    have hJne : ∀ᶠ z in 𝓝 z₀, J z ≠ 0 := hJ.continuousAt.eventually_ne (by rw [hJ0]; norm_num)
    filter_upwards [hV3, hV3d, hEuler, hgsq, hV.eventually_analyticAt, hVne, hJne]
      with z hv3 hv3d he hg2 hVz hvne hjne
    have he' : 2 * (z - z₀) * deriv J z + 3 * J z = 3 * g z := by
      norm_num at he
      linear_combination 2 * he
    have hpol : 3 * J z * deriv V z = 2 * V z * deriv J z := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hvne)
      calc
        V z ^ 2 * (3 * J z * deriv V z) = J z * (3 * V z ^ 2 * deriv V z) := by ring
        _ = J z * (2 * J z * deriv J z) := by rw [hv3d]
        _ = 2 * (J z ^ 2) * deriv J z := by ring
        _ = 2 * (V z ^ 3) * deriv J z := by rw [← hv3]
        _ = V z ^ 2 * (2 * V z * deriv J z) := by ring
    have hlin : J z * (V z + (z - z₀) * deriv V z) = V z * g z := by
      apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
      calc
        3 * (J z * (V z + (z - z₀) * deriv V z)) =
            3 * J z * V z + (z - z₀) * (3 * J z * deriv V z) := by ring
        _ = 3 * J z * V z + (z - z₀) * (2 * V z * deriv J z) := by rw [hpol]
        _ = V z * (2 * (z - z₀) * deriv J z + 3 * J z) := by ring
        _ = 3 * (V z * g z) := by rw [he']; ring
    have hnorm : V z * (V z + (z - z₀) * deriv V z) ^ 2 = g z ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hjne)
      calc
        J z ^ 2 * (V z * (V z + (z - z₀) * deriv V z) ^ 2) =
            V z * (J z * (V z + (z - z₀) * deriv V z)) ^ 2 := by ring
        _ = V z * (V z * g z) ^ 2 := by rw [hlin]
        _ = V z ^ 3 * g z ^ 2 := by ring
        _ = J z ^ 2 * g z ^ 2 := by rw [hv3]
    rw [hderiv z hVz]
    dsimp only [zeta]
    calc
      d * (z - z₀) * V z * (d * (V z + (z - z₀) * deriv V z)) ^ 2 =
          d ^ 3 * (z - z₀) * (V z * (V z + (z - z₀) * deriv V z) ^ 2) := by ring
      _ = (z - z₀) * R z := by rw [hnorm, hg2, hd']; field_simp [hRne]
      _ = f z := hfactor z
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hzetane
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hzetane

/-- A simple analytic pole admits the analytic CaseIII coordinate and inverse.
Taking `c=1` gives `2sqrt(zeta)=integral sqrt(f)`; taking `c=4` gives the
Chapter12 normalization `sqrt(zeta)=integral sqrt(f)`.
Olver, Chapter 10, §1, pp. 362–363; Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_coordinate {F : ℂ → ℂ} {z₀ c : ℂ}
    (hF : AnalyticAt ℂ F z₀) (hFzero : F z₀ ≠ 0) (hc : c ≠ 0) :
    ∃ zeta X : ℂ → ℂ, AnalyticAt ℂ zeta z₀ ∧ AnalyticAt ℂ X 0 ∧
      zeta z₀ = 0 ∧ deriv zeta z₀ = c * F z₀ ∧ X 0 = z₀ ∧
      (fun z => (z - z₀) * deriv zeta z ^ 2) =ᶠ[𝓝 z₀] (fun z => c * F z * zeta z) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ :=
    exists_analytic_normalized_euler_primitive hF hFzero (by norm_num : -1 < (-1 / 2 : ℝ))
  let zeta := fun z => c * F z₀ * (z - z₀) * J z ^ 2
  have hzeta : AnalyticAt ℂ zeta z₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hJ.pow 2)
  have hzeta0 : zeta z₀ = 0 := by simp [zeta]
  have hderiv (z : ℂ) (hJz : AnalyticAt ℂ J z) :
      deriv zeta z = c * F z₀ * (J z ^ 2 + (z - z₀) * (2 * J z * deriv J z)) := by
    have hd := (((hasDerivAt_id z).sub_const z₀).mul
      (hJz.differentiableAt.hasDerivAt.pow 2)).const_mul (c * F z₀)
    simpa only [zeta, Pi.mul_apply, Pi.pow_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc] using hd.deriv
  have hd0 : deriv zeta z₀ = c * F z₀ := by
    rw [hderiv z₀ hJ]
    simp only [hJ0, one_pow, sub_self, zero_mul, add_zero, mul_one]
  have hdne : deriv zeta z₀ ≠ 0 := by rw [hd0]; exact mul_ne_zero hc hFzero
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta z₀) z₀ hdne
  have hX : AnalyticAt ℂ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hdne
  have hX0 : X 0 = z₀ := by
    have ht := (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hdne).localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_⟩
  · filter_upwards [hJ.eventually_analyticAt, hEuler, hgsq] with z hJz he hg2
    have he' : J z + 2 * (z - z₀) * deriv J z = g z := by
      norm_num at he
      linear_combination 2 * he
    have hzprime : deriv zeta z = c * F z₀ * J z * g z := by
      rw [hderiv z hJz, ← he']
      ring
    rw [hzprime]
    dsimp only [zeta]
    rw [mul_pow, mul_pow, mul_pow, hg2]
    field_simp [hFzero]
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hdne
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hdne

/-- The nonzero coordinate derivative has an analytic inverse-square-root
amplitude with its branch fixed at the reference point. Olver,
Chapter 10, §1, pp. 362–363. -/
theorem exists_analytic_liouville_coordinate_amplitude {zeta : ℂ → ℂ} {z₀ a₀ : ℂ}
    (hzeta : AnalyticAt ℂ zeta z₀) (hne : deriv zeta z₀ ≠ 0)
    (ha₀ : a₀ ^ 2 * deriv zeta z₀ = 1) :
    ∃ amplitude : ℂ → ℂ, AnalyticAt ℂ amplitude z₀ ∧ amplitude z₀ = a₀ ∧
      (fun z => amplitude z ^ 2 * deriv zeta z) =ᶠ[𝓝 z₀] 1 := by
  let R : ℂ → ℂ := fun z => deriv zeta z / deriv zeta z₀
  have hR : AnalyticAt ℂ R z₀ := hzeta.deriv.div_const
  have hR₀ : R z₀ = 1 := div_self hne
  refine ⟨fun z => a₀ * R z ^ (-1 / 2 : ℂ), ?_, ?_, ?_⟩
  · exact analyticAt_const.mul (hR.cpow analyticAt_const (by rw [hR₀]; simp))
  · simp [hR₀]
  · filter_upwards [hR.continuousAt.eventually_ne (by rw [hR₀]; norm_num : R z₀ ≠ 0)] with z hz
    simp only [Pi.one_apply, mul_pow, ← cpow_mul_nat, show (-1 / 2 : ℂ) * (2 : ℕ) = -1 by norm_num,
      cpow_neg_one, R]
    field_simp [hne, div_ne_zero_iff.mp hz |>.1]
    exact ha₀

/-- The transformed simple-pole equation retains the double-pole coefficient
`G(z0)` and has an analytic remaining numerator `Psi`. Thus the canonical
potential is `u^2/(c*zeta)+G(z0)/zeta^2+Psi(zeta)/zeta`; taking
`G(z0)=(nu^2-1)/4,c=4` is the Chapter12 normalization.
Olver, Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_perturbation
    {G zeta X amplitude : ℂ → ℂ} {z₀ : ℂ}
    (hG : AnalyticAt ℂ G z₀) (hzeta : AnalyticAt ℂ zeta z₀)
    (hX : AnalyticAt ℂ X 0) (hzero : zeta z₀ = 0) (hne : deriv zeta z₀ ≠ 0)
    (hinverse : (fun y => zeta (X y)) =ᶠ[𝓝 0] id) (hXzero : X 0 = z₀)
    (hamp : AnalyticAt ℂ amplitude z₀)
    (hroot : (fun z => amplitude z ^ 2 * deriv zeta z) =ᶠ[𝓝 z₀] 1) :
    ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧
      (fun z => zeta z * ((G z / (z - z₀) ^ 2 -
        deriv (deriv amplitude) z / amplitude z) / deriv zeta z ^ 2 - G z₀ / zeta z ^ 2))
        =ᶠ[𝓝[≠] z₀] fun z => Ψ (zeta z) := by
  let R := dslope zeta z₀
  have hR : AnalyticAt ℂ R z₀ := hzeta.dslope z₀
  have hR0 : R z₀ = deriv zeta z₀ := dslope_same zeta z₀
  have hzetaR (z : ℂ) : zeta z = (z - z₀) * R z := by
    have h := sub_smul_dslope zeta z₀ z
    simpa only [hzero, sub_zero, smul_eq_mul] using h.symm
  have ha0 : amplitude z₀ ≠ 0 := by
    have h := hroot.eq_of_nhds
    simp only [Pi.one_apply] at h
    intro ha
    rw [ha, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact zero_ne_one h
  let H := fun z => R z * G z / deriv zeta z ^ 2 - G z₀ / R z
  have hH : AnalyticAt ℂ H z₀ :=
    ((hR.mul hG).div (hzeta.deriv.pow 2) (pow_ne_zero 2 hne)).sub
      (analyticAt_const.div hR (hR0 ▸ hne))
  have hH0 : H z₀ = 0 := by
    dsimp only [H]
    rw [hR0]
    field_simp [hne]
    ring
  let P := fun z => dslope H z₀ z -
    zeta z * deriv (deriv amplitude) z / (amplitude z * deriv zeta z ^ 2)
  have hP : AnalyticAt ℂ P z₀ :=
    (hH.dslope z₀).sub ((hzeta.mul hamp.deriv.deriv).div
      (hamp.mul (hzeta.deriv.pow 2)) (mul_ne_zero ha0 (pow_ne_zero 2 hne)))
  have hleft : (fun z => X (zeta z)) =ᶠ[𝓝 z₀] id := by
    apply HasStrictDerivAt.eventually_left_inverse_of_eventually_right_inverse
      hzeta.hasStrictDerivAt hne
    · simpa only [hzero] using hX.continuousAt
    · simpa only [hzero] using hXzero
    · simpa only [hzero] using hinverse
  have hP' : AnalyticAt ℂ P (X 0) := by simpa only [hXzero] using hP
  refine ⟨P ∘ X, hP'.comp hX, ?_⟩
  have hRne : ∀ᶠ z in 𝓝 z₀, R z ≠ 0 := hR.continuousAt.eventually_ne (hR0 ▸ hne)
  have hdne : ∀ᶠ z in 𝓝 z₀, deriv zeta z ≠ 0 :=
    hzeta.deriv.continuousAt.eventually_ne hne
  have hane : ∀ᶠ z in 𝓝 z₀, amplitude z ≠ 0 := hamp.continuousAt.eventually_ne ha0
  filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds,
    hRne.filter_mono nhdsWithin_le_nhds, hdne.filter_mono nhdsWithin_le_nhds,
    hane.filter_mono nhdsWithin_le_nhds] with z hz hXz hRz hdz haz
  dsimp only [Function.comp_apply]
  rw [hXz]
  simp only [id_eq]
  dsimp only [P]
  rw [dslope_of_ne _ hz, slope_def_field, hH0, sub_zero]
  dsimp only [H]
  rw [hzetaR z]
  have hzzero : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hzzero, hRz, hdz, haz]
  ring

end Complex

namespace Real

/-- Real analytic simple-pole data admit the increasing real coordinate and a
real analytic inverse. The normalized derivative is `c*F(x0)>0`.
Olver, Chapter 12, §2, pp. 438–440; `c=4` is its Bessel normalization. -/
theorem exists_analytic_simplePole_liouville_coordinate {F : ℝ → ℝ} {x₀ c : ℝ}
    (hF : AnalyticAt ℝ F x₀) (hFpositive : 0 < F x₀) (hc : 0 < c) :
    ∃ zeta X : ℝ → ℝ, AnalyticAt ℝ zeta x₀ ∧ AnalyticAt ℝ X 0 ∧
      zeta x₀ = 0 ∧ deriv zeta x₀ = c * F x₀ ∧ X 0 = x₀ ∧
      (fun x => (x - x₀) * deriv zeta x ^ 2) =ᶠ[𝓝 x₀] (fun x => c * F x * zeta x) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun x => X (zeta x)) =ᶠ[𝓝 x₀] id ∧
      ∀ᶠ x in 𝓝 x₀, 0 < deriv zeta x := by
  sorry

/-- The real simple-pole coordinate retains the exponent coefficient and an
analytic complex-valued perturbation through zero. Taking `c=4` and
`G(x0)=(nu^2-1)/4` gives the canonical simple-pole Bessel equation.
Olver, Chapter 12, §2, pp. 438–440. -/
theorem exists_analytic_simplePole_liouville_data {F : ℝ → ℝ} {G : ℝ → ℂ} {x₀ c : ℝ}
    (hF : AnalyticAt ℝ F x₀) (hFpositive : 0 < F x₀) (hG : AnalyticAt ℝ G x₀)
    (hc : 0 < c) :
    ∃ zeta X : ℝ → ℝ, ∃ Ψ : ℝ → ℂ,
      AnalyticAt ℝ zeta x₀ ∧ AnalyticAt ℝ X 0 ∧ AnalyticAt ℝ Ψ 0 ∧
      zeta x₀ = 0 ∧ deriv zeta x₀ = c * F x₀ ∧ X 0 = x₀ ∧
      (fun x => (x - x₀) * deriv zeta x ^ 2) =ᶠ[𝓝 x₀] (fun x => c * F x * zeta x) ∧
      (fun y => zeta (X y)) =ᶠ[𝓝 0] id ∧ (fun x => X (zeta x)) =ᶠ[𝓝 x₀] id ∧
      let amplitude := fun x => deriv zeta x ^ (-1 / 2 : ℝ)
      (fun x => (zeta x : ℂ) * ((G x / (x - x₀ : ℝ) ^ 2 -
        (deriv (deriv amplitude) x / amplitude x : ℝ)) / (deriv zeta x : ℝ) ^ 2 -
          G x₀ / (zeta x : ℝ) ^ 2)) =ᶠ[𝓝[≠] x₀] fun x => Ψ (zeta x) := by
  sorry

end Real
