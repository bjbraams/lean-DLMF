/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Normed.Algebra.SquareRoot
public import DLMFMathlib.Analysis.ODE.LiouvilleCoordinateMaps

/-!
# Liouville coordinates at simple zeros and poles

The exact Liouville transformation through a real simple turning point, and analytic local
coordinates at simple zeros and simple poles, which also retain the simple-pole normalization
and the transformed double-pole coefficient. The real ratio, coordinate, scale, amplitude and
perturbation maps and their regularity live in `DLMFMathlib.Analysis.ODE.LiouvilleCoordinateMaps`.
Source: Olver, *Asymptotics and Special Functions*, Chapter 10, §1, pp. 362–363; Chapter 11,
Lemma 3.1, p. 399; Chapter 12, §2, pp. 438–440.

A normalized complex power near one constructs the local amplitude with the specified
square-root branch. Mathlib's inverse-function theorem identifies a supplied local right inverse
with the local inverse. Analytic divided slopes then remove the simple-pole perturbation's
apparent singularity without imposing any value on the totalized quotients there. The analytic
weighted Euler primitive constructs the simple-zero and simple-pole coordinates, with every
normalized complex power taken near one. For real analytic simple-pole data, TauCeti's
`AnalyticAt.intervalIntegral_comp` gives the square-ray moment and `TauCeti.sqrtNearOne` fixes the
normalized real root. Mathlib's differentiation under the integral and fundamental theorem of
calculus give its Euler identity, including the reference point.

## Main results

* `ODE.RealTurningPoint.transformed_equation`: the exact Liouville transformation through the
  real turning point.
* `Complex.exists_analytic_simpleZero_liouville_coordinate`,
  `Complex.exists_analytic_simplePole_liouville_coordinate`: analytic Liouville coordinates at a
  simple zero and at a simple pole.
* `Complex.exists_analytic_simplePole_liouville_perturbation`: the transformed simple-pole
  equation retains the double-pole coefficient and has an analytic remaining numerator.
* `Real.exists_analytic_simplePole_liouville_coordinate`,
  `Real.exists_analytic_simplePole_liouville_data`: the real analytic simple-pole coordinate and
  its Liouville data.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Real Topology Interval

namespace ODE.RealTurningPoint

open MeasureTheory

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
  let S := scale F x₀
  let A := amplitude F x₀
  let zeta := coordinate F x₀
  have hr := regularity hD hconvex hx₀ hF hpositive
  have hS : ContDiffAt ℝ 2 S x := (hr.2.1 x hx).contDiffAt (hD.mem_nhds hx)
  have hA : ContDiffAt ℝ 2 A x := (hr.2.2.1 x hx).contDiffAt (hD.mem_nhds hx)
  have hz : ContDiffAt ℝ 2 zeta x :=
    ((hr.2.2.2.1.of_le (by norm_num)) x hx).contDiffAt (hD.mem_nhds hx)
  have hp := hr.2.2.2.2 x hx
  have hSpos : 0 < S x := hp.2.1
  have hApos : 0 < A x := hp.2.2.1
  have hzd : deriv zeta x = Real.sqrt (S x) := hp.2.2.2.1
  have hSdiff := hS.differentiableAt (by norm_num)
  have hApr := hSdiff.hasDerivAt.rpow_const (p := (-1 / 4 : ℝ)) (Or.inl hSpos.ne')
  have hpow : S x ^ ((-1 / 4 : ℝ) - 1) = S x ^ (-1 / 4 : ℝ) / S x := by
    rw [Real.rpow_sub hSpos, Real.rpow_one]
  have hAd : deriv A x = -(deriv S x) / (4 * S x) * A x := by
    have hAeq : A = fun t => S t ^ (-1 / 4 : ℝ) := rfl
    rw [hAeq, hApr.deriv, hpow]
    dsimp only [A, amplitude, S]
    ring
  have hzeq : deriv zeta =ᶠ[𝓝 x] (fun t => Real.sqrt (S t)) :=
    Filter.eventually_of_mem (hD.mem_nhds hx) fun t ht => (hr.2.2.2.2 t ht).2.2.2.1
  have hzd2 : deriv (deriv zeta) x = deriv S x / (2 * Real.sqrt (S x)) := by
    rw [hzeq.deriv_eq]
    exact (hSdiff.hasDerivAt.sqrt hSpos.ne').deriv
  have hcross : 2 * deriv A x * deriv zeta x + A x * deriv (deriv zeta) x = 0 := by
    rw [hAd, hzd, hzd2]
    have hs := Real.sq_sqrt hSpos.le
    have hs0 := (Real.sqrt_pos.mpr hSpos).ne'
    generalize Real.sqrt (S x) = s at *
    rw [← hs]
    field_simp
    ring
  have hww := deriv_deriv_smul_scomp hA hz hW
  rw [hcross, hzd, Real.sq_sqrt hSpos.le, zero_smul, add_zero] at hww
  have hwfn : (fun t => (amplitude F x₀ t : ℂ) * W (coordinate F x₀ t)) =
      fun t => A t • W (zeta t) := by
    funext t
    exact Complex.real_smul.symm
  dsimp only
  rw [hwfn, hww]
  have hnorm : (coordinate F x₀ x : ℂ) * (scale F x₀ x : ℂ) =
      ((x - x₀ : ℝ) : ℂ) * (F x : ℂ) := by
    exact_mod_cast hp.2.2.2.2
  have hAc : (amplitude F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
  have hSc : (scale F x₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSpos.ne'
  dsimp only [A, S, zeta]
  simp only [Complex.real_smul, perturbation, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub]
  simp only [Complex.ofReal_sub] at hnorm
  rw [← hnorm]
  field_simp
  ring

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

open MeasureTheory

/-- Contracting square rays stay in the ball: `x₀ + t² (u - x₀) ∈ ball x₀ r` for `u` in the
ball and `t ∈ [0, 1]`. -/
theorem add_sq_mul_sub_mem_ball {x₀ r u t : ℝ} (hr : 0 < r) (hu : u ∈ Metric.ball x₀ r)
    (ht : t ∈ Icc (0 : ℝ) 1) : x₀ + t ^ 2 * (u - x₀) ∈ Metric.ball x₀ r := by
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have hs := (convex_ball x₀ r).starConvex (Metric.mem_ball_self hr)
    hu (sub_nonneg.mpr ht2) (sq_nonneg t) (sub_add_cancel 1 (t ^ 2))
  convert hs using 1; simp only [smul_eq_mul]; ring

/-- Differentiation under the integral along contracting square rays: for `g` analytic on a
ball about `x₀` and `x` in the ball, `J u = ∫₀¹ g (x₀ + t² (u - x₀)) dt` has
`J' x = ∫₀¹ t² g' (x₀ + t² (x - x₀)) dt`. -/
theorem deriv_integral_sq_ray {g : ℝ → ℝ} {x₀ r x : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℝ g (Metric.ball x₀ r)) (hx : x ∈ Metric.ball x₀ r) :
    deriv (fun u => ∫ t : ℝ in 0..1, g (x₀ + t ^ 2 * (u - x₀))) x =
      ∫ t : ℝ in 0..1, t ^ 2 * deriv g (x₀ + t ^ 2 * (x - x₀)) := by
  let D := Metric.ball x₀ r
  let φ := fun p : ℝ × ℝ => x₀ + p.2 ^ 2 * (p.1 - x₀)
  have hmap {u t : ℝ} (hu : u ∈ D) (ht : t ∈ Icc (0 : ℝ) 1) : φ (u, t) ∈ D :=
    add_sq_mul_sub_mem_ball hr hu ht
  have hgc : ContDiffOn ℝ 1 g D := fun u hu => (hg u hu).contDiffAt.contDiffWithinAt
  have hφ : ContDiff ℝ 1 φ := by fun_prop
  have hjoint : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g (φ p)) (D ×ˢ Icc (0 : ℝ) 1) :=
    hgc.comp hφ.contDiffOn (fun p hp => hmap hp.1 hp.2)
  have hfd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun u t : ℝ => g (φ (u, t)))
    (s := Ioc (0 : ℝ) 1) (Metric.isOpen_ball.mem_nhds hx) isCompact_Icc
    (by simp) Ioc_subset_Icc_self hjoint
  have hpart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (fun u => g (φ (u, t))) x = t ^ 2 * deriv g (φ (x, t)) := by
    have hd := (hg _ (hmap hx ht)).differentiableAt.hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const x₀).const_mul (t ^ 2) |>.const_add x₀)
    simpa only [φ, Function.comp_def, id_eq, mul_one, mul_comm] using hd.deriv
  have hcomm := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).symm
    (fun t : ℝ => fderiv ℝ (fun u => g (φ (u, t))) x)
  have hcomm' : (∫ t : ℝ in Ioc (0 : ℝ) 1,
      fderiv ℝ (fun u => g (φ (u, t))) x) 1 =
      ∫ t : ℝ in Ioc (0 : ℝ) 1, t ^ 2 * deriv g (φ (x, t)) := by
    have he := hcomm.symm
    simp only [ContinuousLinearMap.toSpanSingletonCLE_symm_apply,
      fderiv_apply_one_eq_deriv] at he
    rw [he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [hpart t ⟨ht.1.le, ht.2⟩]
  have hd := hfd.hasDerivAt
  rw [hcomm'] at hd
  simpa only [φ, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.deriv

/-- The Euler moment identity along contracting square rays: for `g` analytic on a ball about
`x₀`, `J u = ∫₀¹ g (x₀ + t² (u - x₀)) dt` satisfies `J x + 2 (x - x₀) J' x = g x` on the
ball. -/
theorem integral_sq_ray_add_two_mul_deriv_eq {g : ℝ → ℝ} {x₀ r x : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℝ g (Metric.ball x₀ r)) (hx : x ∈ Metric.ball x₀ r) :
    let J := fun u => ∫ t : ℝ in 0..1, g (x₀ + t ^ 2 * (u - x₀))
    J x + 2 * (x - x₀) * deriv J x = g x := by
  let D := Metric.ball x₀ r
  let φ := fun p : ℝ × ℝ => x₀ + p.2 ^ 2 * (p.1 - x₀)
  let J := fun u => ∫ t : ℝ in 0..1, g (φ (u, t))
  have hmap {u t : ℝ} (hu : u ∈ D) (ht : t ∈ Icc (0 : ℝ) 1) : φ (u, t) ∈ D :=
    add_sq_mul_sub_mem_ball hr hu ht
  have hgc : ContDiffOn ℝ 1 g D := fun u hu => (hg u hu).contDiffAt.contDiffWithinAt
  have hdJ : deriv J x = ∫ t : ℝ in 0..1, t ^ 2 * deriv g (φ (x, t)) :=
    deriv_integral_sq_ray hr hg hx
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t * g (φ (x, t)))
        (g (φ (x, t)) + 2 * (x - x₀) * (t ^ 2 * deriv g (φ (x, t)))) t := by
    have hp : HasDerivAt (fun t : ℝ => φ (x, t)) (2 * t * (x - x₀)) t := by
      convert (((hasDerivAt_id t).pow 2).mul_const (x - x₀)).const_add x₀ using 1 <;>
        dsimp [φ]; ring
    apply ((hasDerivAt_id t).mul
      ((hg _ (hmap hx ht)).differentiableAt.hasDerivAt.comp t hp)).congr_deriv
    dsimp only [Function.comp_apply, id_eq]
    ring
  have hc : ContinuousOn (fun t : ℝ => g (φ (x, t))) (Icc 0 1) :=
    hgc.continuousOn.comp (by fun_prop) (fun t ht => hmap hx ht)
  have hcd : ContinuousOn (fun t : ℝ => t ^ 2 * deriv g (φ (x, t))) (Icc 0 1) := by
    refine (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (Icc 0 1)).mul ?_
    have hdg : ContinuousOn (deriv g) D := fun u hu =>
      (hg u hu).deriv.continuousAt.continuousWithinAt
    exact hdg.comp (by fun_prop) (fun t ht => hmap hx ht)
  have hci : ContinuousOn (fun t : ℝ => g (φ (x, t))) (uIcc 0 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc
  have hcdi : ContinuousOn (fun t : ℝ => t ^ 2 * deriv g (φ (x, t))) (uIcc 0 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcd
  have hi : IntervalIntegrable
      (fun t : ℝ => g (φ (x, t)) + 2 * (x - x₀) * (t ^ 2 * deriv g (φ (x, t))))
      volume 0 1 := by
    exact (hci.add (hcdi.const_mul (2 * (x - x₀)))).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) ((continuous_id.continuousOn).mul hc)
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩) hi
  rw [intervalIntegral.integral_add hci.intervalIntegrable
    (hcdi.const_mul (2 * (x - x₀))).intervalIntegrable,
    intervalIntegral.integral_const_mul, ← hdJ] at hFTC
  simpa [φ, J] using hFTC

/-- Analytic data for the real simple-pole coordinate: an analytic square root `g` of
`F / F x₀` normalized to one, and an analytic `J` with `J x₀ = 1` solving
`J + 2 (x - x₀) J' = g` near `x₀`. -/
private theorem exists_analytic_simplePole_primitive {F : ℝ → ℝ} {x₀ : ℝ}
    (hF : AnalyticAt ℝ F x₀) (hFpositive : 0 < F x₀) :
    ∃ g J : ℝ → ℝ, AnalyticAt ℝ g x₀ ∧ AnalyticAt ℝ J x₀ ∧ g x₀ = 1 ∧ J x₀ = 1 ∧
      (fun x => g x ^ 2) =ᶠ[𝓝 x₀] (fun x => F x / F x₀) ∧
      (fun x => J x + 2 * (x - x₀) * deriv J x) =ᶠ[𝓝 x₀] g := by
  let R := fun x => F x / F x₀
  have hR : AnalyticAt ℝ R x₀ := hF.div_const
  have hR0 : R x₀ = 1 := div_self hFpositive.ne'
  -- TauCeti supplies the analytic square root normalized to one.
  let g := fun x => TauCeti.sqrtNearOne ℝ (R x)
  have hg : AnalyticAt ℝ g x₀ :=
    TauCeti.analyticAt_sqrtNearOne.comp_of_eq hR hR0
  have hg0 : g x₀ = 1 := by simp only [g, hR0, TauCeti.sqrtNearOne_one]
  have hgsq : (fun x => g x ^ 2) =ᶠ[𝓝 x₀] (fun x => F x / F x₀) := by
    filter_upwards [hR.continuousAt.tendsto.eventually
      (hR0 ▸ TauCeti.eventually_mul_self_sqrtNearOne (A := ℝ))] with x hx
    exact (pow_two (g x)).trans hx
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t => t ^ 2 • ContinuousLinearMap.id ℝ ℝ
  have hL : AEStronglyMeasurable L (volume.restrict (Ι (0 : ℝ) 1)) := by
    exact (by fun_prop : Continuous L).aestronglyMeasurable
  have hL1 : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    filter_upwards [] with t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
    simp only [L, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_pow, abs_of_nonneg ht'.1.le]
    exact pow_le_one₀ ht'.1.le ht'.2
  let J := fun x => ∫ t : ℝ in 0..1, g (x₀ + t ^ 2 * (x - x₀))
  have hJ : AnalyticAt ℝ J x₀ := by
    -- TauCeti integrates the analytic germ over the contracting square rays.
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      using hg.intervalIntegral_comp hL hL1
  have hJ0 : J x₀ = 1 := by simp [J, hg0]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hEuler : (fun x => J x + 2 * (x - x₀) * deriv J x) =ᶠ[𝓝 x₀] g := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
    exact integral_sq_ray_add_two_mul_deriv_eq hr (fun w hw => hball hw) hx
  exact ⟨g, J, hg, hJ, hg0, hJ0, hgsq, hEuler⟩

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
  obtain ⟨g, J, _, hJ, _, hJ0, hgsq, hEuler⟩ := exists_analytic_simplePole_primitive hF hFpositive
  let zeta := fun x => c * F x₀ * (x - x₀) * J x ^ 2
  have hzeta : AnalyticAt ℝ zeta x₀ :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hJ.pow 2)
  have hzeta0 : zeta x₀ = 0 := by simp [zeta]
  have hderiv (x : ℝ) (hJx : AnalyticAt ℝ J x) :
      deriv zeta x = c * F x₀ * (J x ^ 2 + (x - x₀) * (2 * J x * deriv J x)) := by
    have hd := (((hasDerivAt_id x).sub_const x₀).mul
      (hJx.differentiableAt.hasDerivAt.pow 2)).const_mul (c * F x₀)
    simpa only [zeta, Pi.mul_apply, Pi.pow_apply, id_eq, one_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_assoc] using hd.deriv
  have hd0 : deriv zeta x₀ = c * F x₀ := by
    rw [hderiv x₀ hJ]
    simp only [hJ0, one_pow, sub_self, zero_mul, add_zero, mul_one]
  have hdpositive : 0 < deriv zeta x₀ := by rw [hd0]; exact mul_pos hc hFpositive
  let X := hzeta.hasStrictDerivAt.localInverse zeta (deriv zeta x₀) x₀ hdpositive.ne'
  have hX : AnalyticAt ℝ X 0 := by
    simpa only [hzeta0] using hzeta.analyticAt_localInverse hdpositive.ne'
  have hX0 : X 0 = x₀ := by
    have ht :=
      (hzeta.hasStrictDerivAt.hasStrictFDerivAt_equiv hdpositive.ne').localInverse_apply_image
    simpa only [hzeta0] using ht
  refine ⟨zeta, X, hzeta, hX, hzeta0, hd0, hX0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hJ.eventually_analyticAt, hEuler, hgsq] with x hJx he hg2
    have hzprime : deriv zeta x = c * F x₀ * J x * g x := by
      rw [hderiv x hJx, ← he]
      ring
    rw [hzprime]
    dsimp only [zeta]
    rw [mul_pow, mul_pow, mul_pow, hg2]
    field_simp [hFpositive.ne']
  · have hr := hzeta.hasStrictDerivAt.eventually_right_inverse hdpositive.ne'
    rw [hzeta0] at hr
    filter_upwards [hr] with y hy
    exact hy
  · exact hzeta.hasStrictDerivAt.eventually_left_inverse hdpositive.ne'
  · exact hzeta.deriv.continuousAt.eventually (lt_mem_nhds hdpositive)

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
  obtain ⟨zeta, X, hzeta, hX, hzero, hd0, hXzero, heq, hright, hleft, hpositive⟩ :=
    exists_analytic_simplePole_liouville_coordinate hF hFpositive hc
  have hpos : 0 < deriv zeta x₀ := by rw [hd0]; exact mul_pos hc hFpositive
  let amplitude := fun x => deriv zeta x ^ (-1 / 2 : ℝ)
  have hamp : AnalyticAt ℝ amplitude x₀ := by
    have he : AnalyticAt ℝ (fun x => Real.exp (Real.log (deriv zeta x) * (-1 / 2 : ℝ))) x₀ := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
        ((hzeta.deriv.log hpos).mul analyticAt_const)
    apply he.congr
    filter_upwards [hpositive] with x hx
    exact (Real.rpow_def_of_pos hx _).symm
  have ha0 : amplitude x₀ ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  let R := dslope zeta x₀
  have hR : AnalyticAt ℝ R x₀ := hzeta.dslope x₀
  have hR0 : R x₀ = deriv zeta x₀ := dslope_same zeta x₀
  have hzetaR (x : ℝ) : zeta x = (x - x₀) * R x := by
    have h := sub_smul_dslope zeta x₀ x
    simpa only [hzero, sub_zero, smul_eq_mul] using h.symm
  have hRc : AnalyticAt ℝ (fun x => (R x : ℂ)) x₀ :=
    (Complex.ofRealCLM.analyticAt _).comp hR
  have hdc : AnalyticAt ℝ (fun x => ((deriv zeta x : ℝ) : ℂ)) x₀ :=
    (Complex.ofRealCLM.analyticAt _).comp hzeta.deriv
  let H := fun x =>
    (R x : ℂ) * G x / ((deriv zeta x : ℝ) : ℂ) ^ 2 - G x₀ / (R x : ℂ)
  have hH : AnalyticAt ℝ H x₀ :=
    ((hRc.mul hG).div (hdc.pow 2)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne'))).sub
      (analyticAt_const.div hRc (Complex.ofReal_ne_zero.mpr (hR0 ▸ hpos.ne')))
  have hH0 : H x₀ = 0 := by
    dsimp only [H]
    rw [hR0]
    field_simp
    ring
  let P := fun x => dslope H x₀ x - (zeta x : ℂ) * ((deriv (deriv amplitude) x : ℝ) : ℂ) /
    ((amplitude x : ℂ) * ((deriv zeta x : ℝ) : ℂ) ^ 2)
  have hP : AnalyticAt ℝ P x₀ :=
    (hH.dslope x₀).sub ((((Complex.ofRealCLM.analyticAt _).comp hzeta).mul
      ((Complex.ofRealCLM.analyticAt _).comp hamp.deriv.deriv)).div
        (((Complex.ofRealCLM.analyticAt _).comp hamp).mul (hdc.pow 2))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha0)
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne'))))
  have hPX : AnalyticAt ℝ P (X 0) := by simpa only [hXzero] using hP
  refine ⟨zeta, X, P ∘ X, hzeta, hX, hPX.comp hX, hzero, hd0, hXzero, heq,
    hright, hleft, ?_⟩
  have hRne : ∀ᶠ x in 𝓝 x₀, R x ≠ 0 := hR.continuousAt.eventually_ne (hR0 ▸ hpos.ne')
  have hdne : ∀ᶠ x in 𝓝 x₀, deriv zeta x ≠ 0 := hzeta.deriv.continuousAt.eventually_ne hpos.ne'
  have hane : ∀ᶠ x in 𝓝 x₀, amplitude x ≠ 0 := hamp.continuousAt.eventually_ne ha0
  filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds,
    hRne.filter_mono nhdsWithin_le_nhds, hdne.filter_mono nhdsWithin_le_nhds,
    hane.filter_mono nhdsWithin_le_nhds] with x hx hXx hRx hdx hax
  dsimp only [Function.comp_apply]
  rw [hXx]
  simp only [id_eq]
  dsimp only [P]
  rw [dslope_of_ne _ hx, slope_def_module, hH0, sub_zero, Complex.real_smul,
    Complex.ofReal_inv]
  dsimp only [H]
  rw [hzetaR x]
  push_cast
  have hxxzero : (x - x₀ : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx)
  have hRcne : (R x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRx
  have hdcne : ((deriv zeta x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  have hacne : (amplitude x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hax
  dsimp only [amplitude] at hacne ⊢
  field_simp [hxxzero, hRcne, hdcne, hacne]
  ring

end Real
