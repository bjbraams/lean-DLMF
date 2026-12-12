/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG2.PositiveParameterEstimates

import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMFMathlib.Analysis.ODE.LiouvilleGreenReal
import DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra

/-!
# Computable positive-parameter parabolic-cylinder error

Olver, *Asymptotics and Special Functions*, Chapter 6, §6, pp. 206–208. The normalization is
`U(u/2,√(2u)t)` and the existing
positive phase `parabolicCylinderXiBar`. The full real line is retained in the parameter
bound. Normalization at infinity identifies the canonical function with the
Liouville–Green solution, giving the explicit exponential bound for the
relative error and its derivative.
-/

public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace DLMF.Confluent.PositiveCylinderError

/-- The exact leading factor in Olver's scaled positive-parameter cylinder formula. -/
@[expose]
def leadingFactor (u t : ℝ) : ℝ :=
  2 ^ ((u - 1) / 4) * u ^ (-(u + 1) / 4) * Real.exp (u / 4) *
    CylinderUniformExpansion.posAmplitude t * Real.exp (-u * parabolicCylinderXiBar t)

/-- The defining source normalization. -/
theorem leadingFactor_def (u t : ℝ) :
    leadingFactor u t = 2 ^ ((u - 1) / 4) * u ^ (-(u + 1) / 4) * Real.exp (u / 4) *
      CylinderUniformExpansion.posAmplitude t * Real.exp (-u * parabolicCylinderXiBar t) := rfl

/-- The actual relative error of the canonical entire cylinder function. -/
@[expose]
def error (u t : ℝ) : ℂ :=
  parabolicCylinderU (u / 2) (Real.sqrt (2 * u) * t) / leadingFactor u t - 1

/-- The defining relative error. -/
theorem error_def (u t : ℝ) :
    error u t = parabolicCylinderU (u / 2) (Real.sqrt (2 * u) * t) /
      leadingFactor u t - 1 := rfl

/-- The explicit real error-control density for `f(t)=1+t²` and `g=0`. -/
@[expose]
def density (t : ℝ) : ℝ := (3 * t ^ 2 - 2) / (4 * (1 + t ^ 2) ^ ((5 : ℝ) / 2))

/-- The defining density formula. -/
theorem density_def (t : ℝ) :
    density t = (3 * t ^ 2 - 2) / (4 * (1 + t ^ 2) ^ ((5 : ℝ) / 2)) := rfl

/-- The actual variation from a finite real point to positive infinity. -/
@[expose]
def tailVariation (t : ℝ) : ℝ := ∫ s : ℝ in Ici t, |density s|

/-- The defining tail-variation integral. -/
theorem tailVariation_def (t : ℝ) :
    tailVariation t = ∫ s : ℝ in Ici t, |density s| := rfl

/-- The amplitude times its explicit second derivative is the Liouville–Green density. -/
private theorem posAmplitude_mul_posAmplitudeDeriv2_eq_density (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv2 t =
      density t := by
  rw [CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv2, density_def,
    Real.rpow_neg (by positivity : 0 ≤ t ^ 2 + 1), ← div_eq_mul_inv, add_comm (t ^ 2), div_div]

/-- Substitution of the fourth-root amplitude gives the displayed density.
Olver, Chapter 6, §6. -/
theorem amplitude_mul_secondDeriv (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t *
      iteratedDeriv 2 CylinderUniformExpansion.posAmplitude t = density t := by
  have hd : deriv CylinderUniformExpansion.posAmplitude =
      CylinderUniformExpansion.posAmplitudeDeriv :=
    funext fun x => (CylinderUniformExpansion.hasDerivAt_posAmplitude x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd,
    (CylinderUniformExpansion.hasDerivAt_posAmplitudeDeriv t).deriv]
  exact posAmplitude_mul_posAmplitudeDeriv2_eq_density t

/-- The Liouville–Green density is continuous on the real line. -/
private theorem continuous_density : Continuous density := by
  simpa only [zero_mul, sub_zero, posAmplitude_mul_posAmplitudeDeriv2_eq_density] using
    CylinderUniformExpansion.continuous_V

/-- The Liouville–Green density is absolutely integrable. -/
private theorem integrable_density : Integrable density := by
  apply (integrable_inv_one_add_sq.const_mul (3 / 4 : ℝ)).mono'
    continuous_density.aestronglyMeasurable
  filter_upwards with t
  simpa only [zero_mul, sub_zero, posAmplitude_mul_posAmplitudeDeriv2_eq_density, Real.norm_eq_abs]
    using CylinderUniformExpansion.abs_V_le t

/-- Integrating the density uses the coordinate `t/√(1+t²)`. -/
private def densityCoordinate (t : ℝ) : ℝ := t * (1 + t ^ 2) ^ (-(1 / 2) : ℝ)

/-- The cubic primitive in the density coordinate. -/
private def densityPrimitive (t : ℝ) : ℝ :=
  5 / 12 * densityCoordinate t ^ 3 - densityCoordinate t / 2

/-- The derivative of the density coordinate is `(1+t²)^{-3/2}`. -/
private theorem hasDerivAt_densityCoordinate (t : ℝ) :
    HasDerivAt densityCoordinate ((1 + t ^ 2) ^ (-(3 / 2) : ℝ)) t := by
  have ht : 0 < (1 : ℝ) + t ^ 2 := by positivity
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id, Pi.pow_apply] using
      (((hasDerivAt_id t).pow 2).const_add 1)
  have hr := hd.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl ht.ne')
  have h := (hasDerivAt_id t).mul hr
  apply h.congr_deriv
  simp only [id]
  have he : (1 + t ^ 2) ^ (-(1 / 2) : ℝ) =
      (1 + t ^ 2) * (1 + t ^ 2) ^ (-(3 / 2) : ℝ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_add ht]
    norm_num
  rw [he, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
  ring

/-- The coordinate square is `t²/(1+t²)`. -/
private theorem densityCoordinate_sq (t : ℝ) :
    densityCoordinate t ^ 2 = t ^ 2 / (1 + t ^ 2) := by
  have ht : 0 < (1 : ℝ) + t ^ 2 := by positivity
  have he : ((1 + t ^ 2) ^ (-(1 / 2) : ℝ)) ^ 2 = (1 + t ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [densityCoordinate, mul_pow, he, div_eq_mul_inv]

/-- The derivative of the cubic primitive is the Liouville–Green density. -/
private theorem hasDerivAt_densityPrimitive (t : ℝ) :
    HasDerivAt densityPrimitive (density t) t := by
  have ht : 0 < (1 : ℝ) + t ^ 2 := by positivity
  have hd := hasDerivAt_densityCoordinate t
  apply ((hd.pow 3).const_mul (5 / 12) |>.sub (hd.div_const 2)).congr_deriv
  rw [density_def]
  simp only [Nat.cast_ofNat, Nat.reduceSub, densityCoordinate_sq]
  have he : (1 + t ^ 2) ^ (-(3 / 2) : ℝ) =
      (1 + t ^ 2) / (1 + t ^ 2) ^ (5 / 2 : ℝ) := by
    rw [div_eq_mul_inv (1 + t ^ 2), ← Real.rpow_neg ht.le]
    conv_rhs => arg 1; rw [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_add ht]
    norm_num
  rw [he]
  field_simp
  ring

/-- The coordinate used by the density primitive tends to one at positive infinity. -/
private theorem tendsto_densityCoordinate : Tendsto densityCoordinate atTop (𝓝 1) := by
  have hInv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hs : Tendsto (fun t : ℝ => (1 + (t ^ 2)⁻¹) ^ (-(1 / 2) : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero, Real.one_rpow] using
      (tendsto_const_nhds.add hInv).rpow_const (Or.inl (by norm_num : (1 + 0 : ℝ) ≠ 0))
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht₂ : 0 < t ^ 2 := by positivity
  have he : (1 + (t ^ 2)⁻¹) = (1 + t ^ 2) / (t ^ 2) := by
    field_simp
    ring
  have htR : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le]
  rw [he, Real.div_rpow (by positivity) ht₂.le, Real.rpow_neg ht₂.le, htR,
    div_eq_mul_inv ((1 + t ^ 2) ^ (-(1 / 2) : ℝ)), inv_inv, densityCoordinate, mul_comm t]

/-- The change-of-variables primitive tends to `-1/12` at positive infinity. -/
private theorem tendsto_densityPrimitive : Tendsto densityPrimitive atTop (𝓝 (-1 / 12)) := by
  have h := ((tendsto_densityCoordinate.pow 3).const_mul (5 / 12)).sub
    (tendsto_densityCoordinate.div_const 2)
  norm_num at h ⊢
  exact h

/-- The integral of the absolute density follows by splitting at its positive root. -/
private theorem integral_abs_density :
    (∫ t : ℝ, |density t|) = 4 / 3 * Real.sqrt (2 / 5) - 1 / 6 := by
  let c := Real.sqrt (2 / 3)
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc2 : c ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hdneg : ∀ t ∈ Ioc 0 c, density t ≤ 0 := by
    intro t ht
    have ht2 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hdpos : ∀ t ∈ Ioi c, 0 ≤ density t := by
    intro t ht
    have ht2 : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.le ht.le 2
    exact div_nonneg (by linarith) (by positivity)
  have hexact₁ : (∫ t in Ioc 0 c, |density t|) = -(densityPrimitive c - densityPrimitive 0) := by
    calc
      _ = ∫ t in Ioc 0 c, -(density t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => abs_of_nonpos (hdneg t ht)
      _ = _ := by
        rw [integral_neg, ← intervalIntegral.integral_of_le hc.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hasDerivAt_densityPrimitive t)
            integrable_density.intervalIntegrable]
  have hexact₂ : (∫ t in Ioi c, |density t|) = -1 / 12 - densityPrimitive c := by
    calc
      _ = ∫ t in Ioi c, density t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonneg (hdpos t ht)
      _ = _ := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => hasDerivAt_densityPrimitive t) integrable_density.integrableOn
        tendsto_densityPrimitive
  have hsplit : (∫ t in Ioi (0 : ℝ), |density t|) =
      -(densityPrimitive c - densityPrimitive 0) + (-1 / 12 - densityPrimitive c) := by
    rw [← Ioc_union_Ioi_eq_Ioi hc.le, setIntegral_union ?_ measurableSet_Ioi
      integrable_density.abs.integrableOn integrable_density.abs.integrableOn, hexact₁, hexact₂]
    exact Set.disjoint_left.mpr fun t ht₁ ht₂ => ht₂.not_ge ht₁.2
  have hdouble : (∫ t : ℝ, |density t|) = 2 * (∫ t in Ioi (0 : ℝ), |density t|) := by
    have he := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi integrable_density.abs
    have hRef : (∫ t in Ioi (0 : ℝ), |density t|) = ∫ t in Iic (0 : ℝ), |density t| := by
      simpa only [density, neg_sq, neg_zero] using
        integral_comp_neg_Ioi (0 : ℝ) (fun t => |density t|)
    rw [compl_Ioi, ← hRef, ← two_mul] at he
    exact he.symm
  have hcoord_sq : densityCoordinate c ^ 2 = 2 / 5 := by
    rw [densityCoordinate_sq, hc2]
    norm_num
  have hcoord_pos : 0 < densityCoordinate c :=
    mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  have hcoord : densityCoordinate c = Real.sqrt (2 / 5) := by
    rw [← hcoord_sq, Real.sqrt_sq hcoord_pos.le]
  have hPc : densityPrimitive c = -(Real.sqrt (2 / 5)) / 3 := by
    rw [densityPrimitive, pow_succ, hcoord_sq, hcoord]
    ring
  have hP0 : densityPrimitive 0 = 0 := by simp [densityPrimitive, densityCoordinate]
  rw [hdouble, hsplit, hPc, hP0]
  ring

/-- On `[1,∞)` the absolute density is bounded by `3/(4 t³)`. -/
private theorem abs_density_le {t : ℝ} (ht : 1 ≤ t) :
    |density t| ≤ 3 / 4 * t ^ (-3 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htsq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hb : 0 < 1 + t ^ 2 := by positivity
  rw [abs_of_nonneg (show 0 ≤ density t from div_nonneg (by linarith) (by positivity))]
  rw [density_def, ← div_div, div_eq_mul_inv ((3 * t ^ 2 - 2) / 4), ← Real.rpow_neg hb.le]
  calc
    _ ≤ (3 / 4 * (1 + t ^ 2)) * (1 + t ^ 2) ^ (-(5 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hb.le _)
    _ = 3 / 4 * (1 + t ^ 2) ^ (-(3 / 2) : ℝ) := by
      rw [mul_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one (1 + t ^ 2)]
      rw [← Real.rpow_add hb]
      norm_num
    _ ≤ 3 / 4 * (t ^ 2) ^ (-(3 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast t, ← Real.rpow_mul ht0.le]
      norm_num

/-- The variation is exactly computable on the full line and has a quadratic tail bound.
Olver, Chapter 6, §6. -/
theorem integrable_density_and_variation :
    Integrable density ∧
      (∫ t : ℝ, |density t|) = 4 / 3 * Real.sqrt (2 / 5) - 1 / 6 ∧
      (∀ t ≥ 1, tailVariation t ≤ 3 / (8 * t ^ 2)) := by
  refine ⟨integrable_density, integral_abs_density, fun t ht => ?_⟩
  have ht0 := zero_lt_one.trans_le ht
  rw [tailVariation_def, integral_Ici_eq_integral_Ioi]
  calc
    _ ≤ ∫ x in Ioi t, 3 / 4 * x ^ (-3 : ℝ) := by
      exact setIntegral_mono_on integrable_density.abs.integrableOn
        ((integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ht0).const_mul _) measurableSet_Ioi
        (fun x hx => abs_density_le (ht.trans hx.le))
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht0,
        show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht0.le]
      norm_num [Real.rpow_two]
      ring

/-- The positive-parameter multiplier agrees with the DLMF normalization at infinity. -/
private theorem leadingFactor_eq_normalizer {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    leadingFactor (μ ^ 2) t =
      (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ *
        (CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ ^ 2 * parabolicCylinderXiBar t)))
            := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hpow : (μ ^ 2) ^ (-(μ ^ 2 + 1) / 4) = μ ^ (-(μ ^ 2 / 2 + 1 / 2)) := by
    rw [← Real.rpow_natCast μ, ← Real.rpow_mul hμ.le]
    congr 1
    push_cast
    ring
  have hnorm : μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ =
      2 ^ (-((μ ^ 2 - 1) / 4)) * Real.exp (-(μ ^ 2 / 4)) * μ ^ (μ ^ 2 / 2 + 1 / 2) := by
    rw [CylinderLiouvilleGreen.normalizer, Real.sqrt_eq_rpow]
    calc
      _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-μ ^ 2 / 4 - 1 / 4 : ℝ)) *
          Real.exp (-μ ^ 2 / 4) * (μ * μ ^ (μ ^ 2 / 2 - 1 / 2)) := by ring
      _ = _ := by
        have hμp : μ * μ ^ (μ ^ 2 / 2 - 1 / 2) = μ ^ (μ ^ 2 / 2 + 1 / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one μ]
          rw [← Real.rpow_add hμ]
          congr 1
          ring
        rw [hμp, ← Real.rpow_add h₂]
        congr 3 <;> ring
  rw [leadingFactor_def, hpow, hnorm]
  simp only [mul_inv, ← Real.rpow_neg h₂.le, ← Real.exp_neg, ← Real.rpow_neg hμ.le, neg_neg]
  ring_nf

/-- The Liouville–Green solution of `w'' = (u² (1 + x²)) w` recessive at `+∞` on `(b, ∞)`, in the
amplitude form `A e^{-u ξ̄} (1 + ε)` with the finite-variation bounds for `ε` and `ε'`. -/
private theorem exists_lg_solution {u : ℝ} (hu : 0 < u) (b : ℝ) :
    ∃ ε ε' W' : ℝ → ℝ, ∀ x, b < x →
      HasDerivAt ε (ε' x) x ∧
      HasDerivAt (fun y => CylinderUniformExpansion.posAmplitude y *
        Real.exp (-(u * parabolicCylinderXiBar y)) * (1 + ε y)) (W' x) x ∧
      HasDerivAt W' (u ^ 2 * (CylinderUniformExpansion.posAmplitude x ^ 4)⁻¹ *
        (CylinderUniformExpansion.posAmplitude x * Real.exp (-(u * parabolicCylinderXiBar x)) * (1 +
            ε x))) x ∧
      |ε x| ≤ Real.exp (tailVariation x / (2 * u)) - 1 ∧
      |CylinderUniformExpansion.posAmplitude x ^ 2 * ε' x| ≤
        2 * u * (Real.exp (tailVariation x / (2 * u)) - 1) := by
  let A := CylinderUniformExpansion.posAmplitude
  have hA (x : ℝ) : 0 < A x := CylinderUniformExpansion.posAmplitude_pos x
  have hcont : Continuous CylinderUniformExpansion.posAmplitudeDeriv2 := by
    unfold CylinderUniformExpansion.posAmplitudeDeriv2
    exact Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop)
      fun x => Or.inl (by positivity))
  obtain ⟨ε, ε', W', he⟩ := LiouvilleGreen.exists_solution_exp (a := b) hu
    (A := A) (ξ := parabolicCylinderXiBar) (g := fun _ => 0)
    (fun x _ => (hA x).ne') (fun x _ => CylinderUniformExpansion.hasDerivAt_posAmplitude x)
    (fun x _ => CylinderUniformExpansion.hasDerivAt_posAmplitudeDeriv x)
    hcont.continuousOn continuousOn_const
    (fun x _ => by
      simp only [A, CylinderUniformExpansion.posAmplitude_sq_recip]
      exact CylinderUniformExpansion.hasDerivAt_xiBar x)
    (fun _ _ => by
      simpa only [zero_mul, sub_zero, A, posAmplitude_mul_posAmplitudeDeriv2_eq_density] using
        integrable_density.abs.integrableOn)
  simp only [zero_mul, sub_zero, add_zero] at he
  refine ⟨ε, ε', W', fun x hx => ⟨(he x hx).1, (he x hx).2.1, (he x hx).2.2.1, ?_⟩⟩
  simpa only [tailVariation_def, integral_Ici_eq_integral_Ioi, A,
    posAmplitude_mul_posAmplitudeDeriv2_eq_density] using (he x hx).2.2.2

/-- A function bounded by `exp(V(x)/(2u)) - 1` on `(b, ∞)` tends to `0` at `+∞`. -/
private theorem tendsto_of_abs_le_tailVariation {u b : ℝ} {ε : ℝ → ℝ}
    (hbound : ∀ x, b < x → |ε x| ≤ Real.exp (tailVariation x / (2 * u)) - 1) :
    Tendsto ε atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => Real.exp (tailVariation x / (2 * u)) - 1) ?_ ?_
  · filter_upwards [eventually_gt_atTop b] with x hx
    rw [Real.norm_eq_abs]
    exact hbound x hx
  · simp only [tailVariation_def, integral_Ici_eq_integral_Ioi]
    have h := LiouvilleGreen.tendsto_exp_integral_Ioi_sub_one
      (integrable_density.abs.integrableOn (s := Ioi b)) (1 / (2 * u))
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h

/-- The leading Liouville–Green factor `A(x) e^{-u ξ̄(x)}` tends to `0` at `+∞`. -/
private theorem tendsto_leading {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => CylinderUniformExpansion.posAmplitude x * Real.exp (-(u *
        parabolicCylinderXiBar x))) atTop
      (𝓝 0) := by
  let A := CylinderUniformExpansion.posAmplitude
  have hA (x : ℝ) : 0 < A x := CylinderUniformExpansion.posAmplitude_pos x
  have hξm : Monotone parabolicCylinderXiBar := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (CylinderUniformExpansion.hasDerivAt_xiBar x).differentiableAt
    · intro x
      rw [(CylinderUniformExpansion.hasDerivAt_xiBar x).deriv]
      positivity
  refine squeeze_zero' (g := fun x => A x * Real.exp (-(u * parabolicCylinderXiBar 0)))
    (Eventually.of_forall fun x => (mul_pos (hA x) (Real.exp_pos _)).le) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (by nlinarith [hξm hx])) (hA x).le
  · simpa only [mul_zero, zero_mul] using
      CylinderUniformExpansion.tendsto_posAmplitude.mul_const (Real.exp (-(u *
          parabolicCylinderXiBar 0)))

/-- **Recessive uniqueness on a half-line.** If `U` solves `U'' = q U` on `ℝ`, `W` is a real
solution of `W'' = q W` on `(b, ∞)` that is eventually nonzero and tends to `0` at `+∞`, and
`U / W → H`, then `U = H W` on `(b, ∞)`. -/
theorem eqOn_mul_of_tendsto_div {b : ℝ} {q : ℝ → ℝ} (hq : Continuous q) {U U' : ℝ → ℂ}
    {W W' : ℝ → ℝ} {H : ℂ} (hd : ∀ x, HasDerivAt U (U' x) x)
    (hd' : ∀ x, HasDerivAt U' ((q x : ℂ) * U x) x)
    (hdW : ∀ x, b < x → HasDerivAt W (W' x) x)
    (hdW' : ∀ x, b < x → HasDerivAt W' (q x * W x) x)
    (hWnz : ∀ᶠ x in atTop, W x ≠ 0) (hWt : Tendsto W atTop (𝓝 0))
    (hrat : Tendsto (fun x => U x / (W x : ℂ)) atTop (𝓝 H)) :
    EqOn U (fun x => H * W x) (Ioi b) := by
  obtain ⟨c, hc⟩ := hWnz.exists_forall_of_atTop
  let d := max b c
  have hb' (x : ℝ) (hx : d < x) : b < x := (le_max_left b c).trans_lt hx
  obtain ⟨k, hk⟩ := CylinderLiouvilleGreen.eq_mul_of_tendsto (b := d) (q := q)
    (U := U) (U' := U') (W := W) (W' := W')
    (fun x _ => hd x) (fun x _ => hd' x) (fun x hx => hdW x (hb' x hx))
    (fun x hx => hdW' x (hb' x hx))
    (fun x hx => hc x ((le_max_right b c).trans hx.le)) hWt hrat
  have hlimk : Tendsto (fun x => U x / (W x : ℂ)) atTop (𝓝 k) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop d, hWnz] with x hx hw
    rw [hk x hx, mul_div_cancel_right₀ _ (by exact_mod_cast hw)]
  rw [tendsto_nhds_unique hlimk hrat] at hk
  let V : ℝ → ℂ := fun x => H * W x
  let V' : ℝ → ℂ := fun x => H * W' x
  have hdV (x : ℝ) (hx : b < x) : HasDerivAt V (V' x) x :=
    ((hdW x hx).ofReal_comp).const_mul _
  have hdV' (x : ℝ) (hx : b < x) : HasDerivAt V' ((q x : ℂ) * V x) x := by
    simpa only [V, V', Complex.ofReal_mul, mul_left_comm H] using
      ((hdW' x hx).ofReal_comp).const_mul H
  have hbase : b < d + 1 := by
    have : b ≤ d := le_max_left b c
    linarith
  have hdBase : d < d + 1 := by linarith
  have hcDeriv : U' (d + 1) = V' (d + 1) :=
    (hd _).unique ((hdV _ hbase).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hdBase] with x hx using hk x hx))
  -- Uniqueness for the ODE carries the equality back to the entire half-line.
  exact (ODE.eqOn_of_linear_ode (p := fun _ => (0 : ℝ)) isOpen_Ioi (convex_Ioi b).ordConnected
      hbase continuousOn_const hq.continuousOn
      (fun x _ => ⟨hd x, by simpa only [zero_smul, zero_add, Complex.real_smul] using hd' x⟩)
      (fun x hx => ⟨hdV x hx, by
        simpa only [zero_smul, zero_add, Complex.real_smul] using hdV' x hx⟩)
      (hk _ hdBase) hcDeriv).1

/-- Both canonical relative-error components satisfy the explicit finite-variation bound
at every real point. Olver, Chapter 6, §6. -/
theorem norm_error_le {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖error u t‖ ≤ Real.exp (tailVariation t / (2 * u)) - 1 ∧
      ‖deriv (error u) t‖ / (2 * u * Real.sqrt (1 + t ^ 2)) ≤
        Real.exp (tailVariation t / (2 * u)) - 1 := by
  let μ := Real.sqrt u
  have hμ : 0 < μ := Real.sqrt_pos.2 hu
  have hμu : μ ^ 2 = u := Real.sq_sqrt hu.le
  let A := CylinderUniformExpansion.posAmplitude
  let U : ℝ → ℂ := fun x => parabolicCylinderU (μ ^ 2 / 2) (μ * x * Real.sqrt 2)
  let U' : ℝ → ℂ := fun x => (μ : ℂ) * Real.sqrt 2 *
    parabolicCylinderUDeriv (μ ^ 2 / 2) (μ * x * Real.sqrt 2)
  let H := (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹
  let L : ℝ → ℝ := fun x => A x * Real.exp (-(u * parabolicCylinderXiBar x))
  let q : ℝ → ℝ := fun x => u ^ 2 * (A x ^ 4)⁻¹
  let b := t - 1
  have hA (x : ℝ) : 0 < A x := CylinderUniformExpansion.posAmplitude_pos x
  have hL (x : ℝ) : 0 < L x := mul_pos (hA x) (Real.exp_pos _)
  have hH : 0 < H := by
    dsimp [H]
    exact inv_pos.2 (mul_pos (by positivity) (CylinderLiouvilleGreen.normalizer_pos hμ))
  have hd (x : ℝ) : HasDerivAt U (U' x) x := CylinderUniformExpansion.hasDerivAt_posU μ x
  have hd' (x : ℝ) : HasDerivAt U' ((q x : ℂ) * U x) x := by
    convert CylinderUniformExpansion.hasDerivAt_posU' μ x using 1
    simp only [q, A, U, CylinderUniformExpansion.posAmplitude_pow_four_recip, ← hμu]
    push_cast
    ring
  -- Construct the Liouville–Green solution on a half-line containing the test point.
  obtain ⟨ε, ε', W', he⟩ := exists_lg_solution hu b
  let W : ℝ → ℝ := fun x => L x * (1 + ε x)
  have hbound (x : ℝ) (hx : b < x) := (he x hx).2.2.2
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_of_abs_le_tailVariation fun x hx => (hbound x hx).1
  have hLt : Tendsto L atTop (𝓝 0) := tendsto_leading hu
  have hε1 : Tendsto (fun x => 1 + ε x) atTop (𝓝 1) := by simpa using hε.const_add 1
  have hWt : Tendsto W atTop (𝓝 0) := by simpa only [zero_mul] using hLt.mul hε1
  have hUt : Tendsto (fun x => U x / (L x : ℂ)) atTop (𝓝 (H : ℂ)) := by
    simpa only [U, L, H, A, hμu] using CylinderUniformExpansion.tendsto_posU_div hμ
  have hrat : Tendsto (fun x => U x / (W x : ℂ)) atTop (𝓝 (H : ℂ)) := by
    have hεc : Tendsto (fun x => ((1 + ε x : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hε1
      rw [Complex.ofReal_one] at h
      exact h
    have h := hUt.div hεc one_ne_zero
    rw [div_one] at h
    refine h.congr fun x => ?_
    simp only [Pi.div_apply, div_div, W, Complex.ofReal_mul]
  -- The solution is nonvanishing far to the right, where recessive uniqueness applies.
  have hWnz : ∀ᶠ x in atTop, W x ≠ 0 :=
    (hε1.eventually_ne one_ne_zero).mono fun x hx => mul_ne_zero (hL x).ne' hx
  have hq : Continuous q := by
    have hqeq : q = fun x => u ^ 2 * (x ^ 2 + 1) := by
      funext x
      simp only [q, A, CylinderUniformExpansion.posAmplitude_pow_four_recip]
    rw [hqeq]
    fun_prop
  -- Uniqueness for the ODE carries the equality back to the entire half-line.
  have hUV : EqOn U (fun x => (H : ℂ) * W x) (Ioi b) := eqOn_mul_of_tendsto_div hq hd hd'
    (fun x hx => (he x hx).2.1) (fun x hx => (he x hx).2.2.1) hWnz hWt hrat
  have harg : Real.sqrt (2 * u) = μ * Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_comm _ _
  have heq (x : ℝ) (hx : b < x) : error u x = (ε x : ℂ) := by
    have hUx : parabolicCylinderU (u / 2) ((μ * Real.sqrt 2 : ℝ) * x) = U x := by
      simp only [U, ← hμu, Complex.ofReal_mul, Complex.ofReal_pow]
      congr 1
      ring
    have hlead : leadingFactor u x = H * L x := by
      conv_lhs => rw [← hμu]
      rw [leadingFactor_eq_normalizer hμ, hμu]
    rw [error_def, harg, hUx, hlead, hUV (show x ∈ Ioi b from hx)]
    have hHL : (H : ℂ) * L x ≠ 0 := by
      simpa only [Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (mul_pos hH (hL x)).ne'
    simp only [W, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hHL, add_sub_cancel_left]
  have ht : b < t := by dsimp [b]; linarith
  have hderiv : HasDerivAt (error u) (ε' t : ℂ) t :=
    ((he t ht).1.ofReal_comp).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with x hx using heq x hx)
  rw [heq t ht, hderiv.deriv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  refine ⟨(hbound t ht).1, ?_⟩
  have hs : Real.sqrt (1 + t ^ 2) = (A t ^ 2)⁻¹ := by
    rw [add_comm, ← CylinderUniformExpansion.posAmplitude_sq_recip]
  rw [hs, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div]
  have hnorm : |A t ^ 2 * ε' t| = |ε' t| * A t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  rw [← hnorm, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using (hbound t ht).2

/-- The error is uniformly `O(1/u)` on the entire real line and is `O(t⁻²)` at fixed
positive parameter. Olver, Chapter 6, §6. -/
theorem error_uniform_parameter_and_tail :
    (∃ C > 0, ∀ u ≥ 1, ∀ t : ℝ, ‖error u t‖ ≤ C / u) ∧
      (∀ u > 0, (error u) =O[atTop] fun t : ℝ => t ^ (-(2 : ℤ))) := by
  let C : ℝ := (∫ t : ℝ, |density t|) + 1
  have hC : 0 < C := by
    dsimp only [C]
    linarith [integral_nonneg (μ := volume) (fun t => abs_nonneg (density t))]
  have hV (t : ℝ) : tailVariation t ≤ C := by
    have h := setIntegral_le_integral (s := Ici t) integrable_density.abs
      (Eventually.of_forall fun x => abs_nonneg (density x))
    dsimp only [C]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨⟨C / 2 * Real.exp (C / 2), mul_pos (half_pos hC) (Real.exp_pos _),
    fun u hu t => ?_⟩, fun u hu => ?_⟩
  · have hu0 : 0 < u := zero_lt_one.trans_le hu
    calc
      ‖error u t‖ ≤ Real.exp (tailVariation t / (2 * u)) - 1 := (norm_error_le hu0 t).1
      _ ≤ tailVariation t / (2 * u) * Real.exp (tailVariation t / (2 * u)) :=
        Real.exp_sub_one_le_mul_exp _
      _ ≤ C / (2 * u) * Real.exp (C / 2) := by
        gcongr
        · exact hV t
        · exact hV t
        · linarith
      _ = _ := by ring
  · let K : ℝ := 3 / (16 * u)
    have hK : 0 < K := by dsimp only [K]; positivity
    refine IsBigO.of_bound (K * Real.exp K) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hB : tailVariation t / (2 * u) ≤ K * (t ^ 2)⁻¹ := by
      calc
        _ ≤ (3 / (8 * t ^ 2)) / (2 * u) :=
          div_le_div_of_nonneg_right (integrable_density_and_variation.2.2 t ht) (by positivity)
        _ = _ := by dsimp only [K]; ring
    have hinv : (t ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (sq_pos_of_pos ht0)]
      exact one_le_pow₀ ht
    have he : tailVariation t / (2 * u) ≤ K := by
      calc
        _ ≤ K * (t ^ 2)⁻¹ := hB
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hinv hK.le
        _ = K := mul_one _
    calc
      ‖error u t‖ ≤ Real.exp (tailVariation t / (2 * u)) - 1 := (norm_error_le hu t).1
      _ ≤ tailVariation t / (2 * u) * Real.exp (tailVariation t / (2 * u)) :=
        Real.exp_sub_one_le_mul_exp _
      _ ≤ (K * (t ^ 2)⁻¹) * Real.exp K := by
        gcongr
      _ = _ := by
        have hnon : 0 ≤ (t ^ 2)⁻¹ := by positivity
        rw [Real.norm_eq_abs, zpow_neg, zpow_two, ← pow_two, abs_of_nonneg hnon]
        ac_rfl

end DLMF.Confluent.PositiveCylinderError
