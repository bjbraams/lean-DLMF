/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.LiouvilleGreenReal
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import DLMFMathlib.Analysis.Calculus.SecondDerivative
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import DLMFMathlib.Analysis.Asymptotics.IntegralPowerSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiated power conditions for finite Liouville–Green error variation

Olver, *Asymptotics and Special Functions*, Chapter 6, §4.1–4.2,
(4.01)–(4.06), pp. 200–201, synopsis O-6.06. The source's statement that
an asymptotic relation can be differentiated twice means control of the first
two derivatives, not merely twice differentiability of its left side. The inverse-square
split cancels the singular density exactly and leaves a bounded local error density
whenever its perturbation is of inverse-linear order. The differentiated-power criteria
give the local density order and the corresponding initial or tail norm-integral order
at a finite endpoint or infinity. Mathlib’s `IsTheta.rpow` controls the negative amplitude
powers; the integral bounds use the actual power majorants.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics Complex
open scoped Real Topology

namespace LiouvilleGreen

/-- The fourth-root amplitude gives the explicit differentiated coefficient density. -/
theorem mul_iteratedDeriv_two_rpow_neg_quarter {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (ht : 0 < f t) :
    f t ^ (-(1 : ℝ) / 4) * iteratedDeriv 2 (fun s => f s ^ (-(1 : ℝ) / 4)) t =
      5 / 16 * deriv f t ^ 2 * f t ^ (-(5 : ℝ) / 2) -
        1 / 4 * iteratedDeriv 2 f t * f t ^ (-(3 : ℝ) / 2) := by
  let A := f t ^ (-(1 : ℝ) / 4)
  have hA2 : A ^ 2 = f t ^ (-(1 : ℝ) / 2) := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hdiv1 : A ^ 2 / f t = f t ^ (-(3 : ℝ) / 2) := by
    rw [hA2, ← Real.rpow_sub_one ht.ne']
    norm_num
  have hdiv2 : A ^ 2 / f t ^ 2 = f t ^ (-(5 : ℝ) / 2) := by
    rw [hA2, ← Real.rpow_sub_natCast ht.ne' (-(1 : ℝ) / 2) 2]
    norm_num
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [Real.deriv_deriv_rpow_const_comp hf ht.ne']
  change A * ((_ + _) * A) = _
  calc
    _ = (-(1 : ℝ) / 4 * (-(1 : ℝ) / 4 - 1)) * deriv f t ^ 2 * (A ^ 2 / f t ^ 2) +
        (-(1 : ℝ) / 4) * deriv (deriv f) t * (A ^ 2 / f t) := by ring
    _ = _ := by rw [hdiv1, hdiv2]; norm_num; ring

/-- Differentiated power control gives the two natural power majorants for the complex
Liouville–Green error density, on any filter approaching positive coefficient points. -/
theorem isBigO_errorDensity_of_power {l : Filter ℝ} {f : ℝ → ℝ} {g : ℝ → ℂ}
    {p q c : ℝ} (hc : 0 < c)
    (hpoints : ∀ᶠ t in l, 0 < t ∧ 0 < f t ∧ ContDiffAt ℝ 2 f t)
    (hfeq : f ~[l] fun t => c * t ^ p)
    (hf' : deriv f =O[l] fun t => t ^ (p - 1))
    (hf'' : iteratedDeriv 2 f =O[l] fun t => t ^ (p - 2))
    (hgb : g =O[l] fun t => t ^ q) :
    (fun t : ℝ =>
      ((f t ^ (-(1 / 4 : ℝ)) *
        iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
          g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)) =O[l]
      (fun t => t ^ (-p / 2 - 2) + t ^ (q - p / 2)) := by
  have hpow (s : ℝ) : (fun t => f t ^ s) =O[l] fun t => t ^ (p * s) := by
    have hfn : 0 ≤ᶠ[l] f := hpoints.mono fun _ ht => ht.2.1.le
    have hgn : 0 ≤ᶠ[l] (fun t => c * t ^ p) :=
      hpoints.mono fun _ ht => mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _)
    have hp := (Asymptotics.IsTheta.rpow (r := s) hfn hgn hfeq.isTheta).isBigO
    have hp' : (fun t => f t ^ s) =O[l] fun t => c ^ s * t ^ (p * s) := by
      apply hp.congr' EventuallyEq.rfl
      filter_upwards [hpoints] with t ht
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]
    exact hp'.trans ((isBigO_refl _ _).const_mul_left (c ^ s))
  have h1 : (fun t => deriv f t ^ 2 * f t ^ (-(5 : ℝ) / 2)) =O[l]
      fun t => t ^ (-p / 2 - 2) := by
    apply ((hf'.pow 2).mul (hpow (-(5 : ℝ) / 2))).congr' EventuallyEq.rfl
    filter_upwards [hpoints] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
    congr 1
    ring
  have h2 : (fun t => iteratedDeriv 2 f t * f t ^ (-(3 : ℝ) / 2)) =O[l]
      fun t => t ^ (-p / 2 - 2) := by
    apply (hf''.mul (hpow (-(3 : ℝ) / 2))).congr' EventuallyEq.rfl
    filter_upwards [hpoints] with t ht
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  have hA : (fun t =>
      (((5 / 16 : ℝ) * (deriv f t ^ 2 * f t ^ (-(5 : ℝ) / 2)) -
        (1 / 4 : ℝ) * (iteratedDeriv 2 f t * f t ^ (-(3 : ℝ) / 2)) : ℝ) : ℂ)) =O[l]
      fun t => t ^ (-p / 2 - 2) :=
    Complex.isBigO_ofReal_left.mpr ((h1.const_mul_left (5 / 16)).sub (h2.const_mul_left (1 / 4)))
  have hgpow : (fun t => ((f t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) =O[l]
      fun t => t ^ (p * (-(1 : ℝ) / 2)) :=
    Complex.isBigO_ofReal_left.mpr (hpow (-(1 : ℝ) / 2))
  have hG : (fun t => g t * ((f t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) =O[l]
      fun t => t ^ (q - p / 2) := by
    apply (hgb.mul hgpow).congr' EventuallyEq.rfl
    filter_upwards [hpoints] with t ht
    rw [← Real.rpow_add ht.1]
    congr 1
    ring
  apply (hA.add_add hG.neg_left).congr'
  · filter_upwards [hpoints] with t ht
    rw [show (-(1 / 4 : ℝ)) = -(1 : ℝ) / 4 by ring,
      show (-(1 / 2 : ℝ)) = -(1 : ℝ) / 2 by ring,
      mul_iteratedDeriv_two_rpow_neg_quarter ht.2.2 ht.2.1]
    push_cast
    ring
  · filter_upwards [hpoints] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _), abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]

/-- The complex Liouville–Green error density is continuous on every open interval
where the positive leading coefficient is twice continuously differentiable. -/
theorem continuousOn_errorDensity_of_contDiffOn {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} {g : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f U)
    (hpos : ∀ t ∈ U, 0 < f t) (hg : ContinuousOn g U) :
    ContinuousOn (fun t : ℝ =>
      ((f t ^ (-(1 / 4 : ℝ)) *
        iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
          g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)) U := by
  have hA : ContDiffOn ℝ 2 (fun t => f t ^ (-(1 / 4 : ℝ))) U :=
    hf.rpow_const_of_ne fun t ht => (hpos t ht).ne'
  have hhalf : ContinuousOn (fun t => f t ^ (-(1 / 2 : ℝ))) U :=
    (hf.rpow_const_of_ne fun t ht => (hpos t ht).ne').continuousOn
  have hA2 : ContinuousOn (iteratedDeriv 2 (fun t => f t ^ (-(1 / 4 : ℝ)))) U :=
    (hA.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hU.uniqueDiffOn).congr
      fun t ht => (iteratedDerivWithin_of_isOpen hU ht).symm
  exact (Complex.continuous_ofReal.comp_continuousOn (hA.continuousOn.mul hA2)).sub
    (hg.mul (Complex.continuous_ofReal.comp_continuousOn hhalf))

/-- Sufficient differentiated-power conditions at a finite singular endpoint, with a
quantitative local density and tail bound. Olver, Chapter 6, §4.1, (4.01)–(4.05),
pp. 200–201, synopsis O-6.06. The coordinate is distance `t>0` from the endpoint. -/
theorem integrable_errorDensity_of_power_at_zero {f : ℝ → ℝ} {g : ℝ → ℂ}
    {α β c b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b)
    (hf : ContDiffOn ℝ 2 f (Ioo 0 b)) (hpos : ∀ t ∈ Ioo 0 b, 0 < f t)
    (hg : ContinuousOn g (Ioo 0 b))
    (hfeq : IsEquivalent (𝓝[>] (0 : ℝ)) f (fun t => c * t ^ (-2 * α - 2)))
    (hf' : IsBigO (𝓝[>] (0 : ℝ)) (deriv f) (fun t => t ^ (-2 * α - 3)))
    (hf'' : IsBigO (𝓝[>] (0 : ℝ)) (iteratedDeriv 2 f) (fun t => t ^ (-2 * α - 4)))
    (hgb : IsBigO (𝓝[>] (0 : ℝ)) g (fun t => t ^ (-α - 2 + β))) :
    let D := fun t : ℝ =>
      ((f t ^ (-(1 / 4 : ℝ)) *
        iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
          g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ IntegrableOn D (Ioo 0 δ)) ∧
      IsBigO (𝓝[>] (0 : ℝ)) D (fun t => t ^ (min α β - 1)) ∧
      IsBigO (𝓝[>] (0 : ℝ)) (fun t => ∫ s : ℝ in Ioo 0 t, ‖D s‖)
        (fun t => t ^ min α β) := by
  let D := fun t : ℝ =>
    ((f t ^ (-(1 / 4 : ℝ)) *
      iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
        g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)
  have hpoints : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < f t ∧ ContDiffAt ℝ 2 f t := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact ⟨ht.1, hpos t ht, hf.contDiffAt (isOpen_Ioo.mem_nhds ht)⟩
  have h1 : deriv f =O[𝓝[>] (0 : ℝ)] fun t => t ^ ((-2 * α - 2) - 1) := by
    rw [show (-2 * α - 2) - 1 = -2 * α - 3 by ring]
    exact hf'
  have h2 : iteratedDeriv 2 f =O[𝓝[>] (0 : ℝ)] fun t => t ^ ((-2 * α - 2) - 2) := by
    rw [show (-2 * α - 2) - 2 = -2 * α - 4 by ring]
    exact hf''
  have hd := isBigO_errorDensity_of_power (p := -2 * α - 2) (q := -α - 2 + β)
    hc hpoints hfeq h1 h2 hgb
  rw [show -(-2 * α - 2) / 2 - 2 = α - 1 by ring,
    show (-α - 2 + β) - (-2 * α - 2) / 2 = β - 1 by ring] at hd
  have hcompare (s : ℝ) (hs : min α β ≤ s) :
      (fun t : ℝ => t ^ (s - 1)) =O[𝓝[>] (0 : ℝ)] fun t => t ^ (min α β - 1) := by
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (sub_le_sub_right hs 1)
  have hD : D =O[𝓝[>] (0 : ℝ)] fun t => t ^ (min α β - 1) :=
    hd.trans ((hcompare α (min_le_left _ _)).add (hcompare β (min_le_right _ _)))
  have hDc : ContinuousOn D (Ioo 0 b) :=
    continuousOn_errorDensity_of_contDiffOn isOpen_Ioo hf hpos hg
  have hp : -1 < min α β - 1 := by linarith [lt_min hα hβ]
  obtain ⟨δ, hδ, hδb, hi⟩ := hD.exists_integrableOn_Ioo_zero_of_rpow hb
    (hDc.aestronglyMeasurable measurableSet_Ioo) hp
  refine ⟨⟨δ, hδ, hδb, hi⟩, hD, ?_⟩
  have hI := hD.norm_left.integral_Ioo_zero_rpow hδ hi.norm hp
  simpa only [sub_add_cancel] using hI

/-- Sufficient differentiated-power conditions at infinity, with an explicit integrable
power majorant and tail order. Olver, Chapter 6, §4.2, (4.06), p. 201,
synopsis O-6.06. -/
theorem integrable_errorDensity_of_power_atTop {f : ℝ → ℝ} {g : ℝ → ℂ}
    {α β c b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hf : ContDiffOn ℝ 2 f (Ioi b)) (hpos : ∀ t ∈ Ioi b, 0 < f t)
    (hg : ContinuousOn g (Ioi b))
    (hfeq : IsEquivalent atTop f (fun t => c * t ^ (2 * α - 2)))
    (hf' : IsBigO atTop (deriv f) (fun t => t ^ (2 * α - 3)))
    (hf'' : IsBigO atTop (iteratedDeriv 2 f) (fun t => t ^ (2 * α - 4)))
    (hgb : IsBigO atTop g (fun t => t ^ (α - 2 - β))) :
    let D := fun t : ℝ =>
      ((f t ^ (-(1 / 4 : ℝ)) *
        iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
          g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)
    (∃ R : ℝ, b ≤ R ∧ IntegrableOn D (Ioi R)) ∧
      IsBigO atTop D (fun t => t ^ (-min α β - 1)) ∧
      IsBigO atTop (fun t => ∫ s : ℝ in Ioi t, ‖D s‖)
        (fun t => t ^ (-min α β)) := by
  let D := fun t : ℝ =>
    ((f t ^ (-(1 / 4 : ℝ)) *
      iteratedDeriv 2 (fun s => f s ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) -
        g t * (f t ^ (-(1 / 2 : ℝ)) : ℝ)
  have hpoints : ∀ᶠ t in atTop, 0 < t ∧ 0 < f t ∧ ContDiffAt ℝ 2 f t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop b] with t ht htb
    exact ⟨ht, hpos t htb, hf.contDiffAt (isOpen_Ioi.mem_nhds htb)⟩
  have h1 : deriv f =O[atTop] fun t => t ^ ((2 * α - 2) - 1) := by
    rw [show (2 * α - 2) - 1 = 2 * α - 3 by ring]
    exact hf'
  have h2 : iteratedDeriv 2 f =O[atTop] fun t => t ^ ((2 * α - 2) - 2) := by
    rw [show (2 * α - 2) - 2 = 2 * α - 4 by ring]
    exact hf''
  have hd := isBigO_errorDensity_of_power (p := 2 * α - 2) (q := α - 2 - β)
    hc hpoints hfeq h1 h2 hgb
  rw [show -(2 * α - 2) / 2 - 2 = -α - 1 by ring,
    show (α - 2 - β) - (2 * α - 2) / 2 = -β - 1 by ring] at hd
  have hcompare (s : ℝ) (hs : min α β ≤ s) :
      (fun t : ℝ => t ^ (-s - 1)) =O[atTop] fun t => t ^ (-min α β - 1) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _)]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hD : D =O[atTop] fun t => t ^ (-min α β - 1) :=
    hd.trans ((hcompare α (min_le_left _ _)).add (hcompare β (min_le_right _ _)))
  have hDc : ContinuousOn D (Ioi b) :=
    continuousOn_errorDensity_of_contDiffOn isOpen_Ioi hf hpos hg
  have hp : -min α β - 1 < -1 := by linarith [lt_min hα hβ]
  obtain ⟨R, hR, hi⟩ := hD.exists_integrableOn_Ioi_of_rpow
    (hDc.aestronglyMeasurable measurableSet_Ioi) hp
  refine ⟨⟨R, hR, hi⟩, hD, ?_⟩
  have hI := hD.norm_left.integral_Ioi_rpow hp
  simpa only [sub_add_cancel] using hI

/-- The inverse-square Liouville–Green split cancels its singular density exactly. -/
theorem errorDensity_inverseSquare {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (r : ℝ → ℂ) :
    let A := fun t : ℝ => (c / t ^ 2) ^ (-(1 : ℝ) / 4)
    ((A t * iteratedDeriv 2 A t : ℝ) : ℂ) -
      (-(4 * (t : ℂ) ^ 2)⁻¹ + r t) / Real.sqrt (c / t ^ 2) =
        -(t : ℂ) * r t / Real.sqrt c := by
  let S := fun t : ℝ => c / t ^ 2
  let A := fun t : ℝ => (S t) ^ (-(1 : ℝ) / 4)
  have htn : t ≠ 0 := ht.ne'
  have hS (x : ℝ) (hx : x ≠ 0) : HasDerivAt S (-2 * c / x ^ 3) x := by
    apply ((hasDerivAt_const x c).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)).congr_deriv
    simp only [Pi.pow_apply, _root_.id]
    field_simp [hx]
    ring
  have hSc : ContDiffAt ℝ 2 S t :=
    contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 htn)
  have hSd : deriv S t = -2 * c / t ^ 3 := (hS t htn).deriv
  have hSdd : deriv (deriv S) t = 6 * c / t ^ 4 := by
    have heq : deriv S =ᶠ[𝓝 t] (fun x => -2 * c / x ^ 3) := by
      filter_upwards [eventually_ne_nhds htn] with x hx
      exact (hS x hx).deriv
    have hd := (hasDerivAt_const t (-2 * c)).div ((hasDerivAt_id t).pow 3)
      (pow_ne_zero 3 htn)
    have hfun : ((fun x : ℝ => -2 * c) / id ^ 3) = fun x => -2 * c / x ^ 3 := by
      funext x
      simp only [Pi.div_apply, Pi.pow_apply, _root_.id]
    rw [hfun] at hd
    rw [heq.deriv_eq, hd.deriv]
    simp only [Pi.pow_apply, _root_.id]
    field_simp [htn]
    ring
  have hSp : 0 < S t := div_pos hc (sq_pos_of_pos ht)
  have hA2 : A t ^ 2 = (Real.sqrt (S t))⁻¹ := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSp.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hSp.le]
    norm_num
  have hroot : Real.sqrt (S t) = Real.sqrt c / t := by
    rw [Real.sqrt_div hc.le, Real.sqrt_sq ht.le]
  have hAd := Real.deriv_deriv_rpow_const_comp (p := -(1 : ℝ) / 4) hSc hSp.ne'
  rw [hSd, hSdd] at hAd
  change deriv (deriv A) t = _ at hAd
  have hA'' : deriv (deriv A) t = (-1 / (4 * t ^ 2)) * A t := by
    rw [hAd]
    change _ * A t = _ * A t
    congr 1
    dsimp only [S]
    field_simp [htn, hc.ne']
    ring
  have hA2' : A t ^ 2 = t / Real.sqrt c := by rw [hA2, hroot, inv_div]
  have hrc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hAeq : A t * deriv (deriv A) t = -(1 : ℝ) / (4 * t * Real.sqrt c) := by
    calc
      _ = (-1 / (4 * t ^ 2)) * A t ^ 2 := by rw [hA'']; ring
      _ = _ := by rw [hA2']; field_simp [htn, hrc0]
  change ((A t * iteratedDeriv 2 A t : ℝ) : ℂ) - _ = _
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hAeq, hroot]
  have hrc : (Real.sqrt c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr htn
  push_cast
  field_simp [hrc, htc]
  ring

/-- The inverse-square split cancels the nonintegrable error term exactly. This is the
`-1/4` correction that reproduces the two distinct Frobenius exponents; either the
exponential or oscillatory sign uses the same positive `c`.
Olver, Chapter 6, §4.3, pp. 201–202, synopsis O-6.06. -/
theorem integrable_errorDensity_inverseSquare_split {r : ℝ → ℂ} {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hr : ContinuousOn r (Ioo 0 b))
    (hrb : r =O[𝓝[>] (0 : ℝ)] fun t => t⁻¹) :
    let A := fun t : ℝ => (c / t ^ 2) ^ (-(1 : ℝ) / 4)
    let D := fun t : ℝ => ((A t * iteratedDeriv 2 A t : ℝ) : ℂ) -
      (-(4 * (t : ℂ) ^ 2)⁻¹ + r t) / Real.sqrt (c / t ^ 2)
    (∀ t ∈ Ioo 0 b, D t = -(t : ℂ) * r t / Real.sqrt c) ∧
      (∃ δ : ℝ, 0 < δ ∧ δ ≤ b ∧ IntegrableOn D (Ioo 0 δ)) := by
  let A := fun t : ℝ => (c / t ^ 2) ^ (-(1 : ℝ) / 4)
  let D := fun t : ℝ => ((A t * iteratedDeriv 2 A t : ℝ) : ℂ) -
    (-(4 * (t : ℂ) ^ 2)⁻¹ + r t) / Real.sqrt (c / t ^ 2)
  let F := fun t : ℝ => -(t : ℂ) * r t / Real.sqrt c
  have hres {t : ℝ} (ht : 0 < t) : D t = F t := errorDensity_inverseSquare hc ht r
  refine ⟨fun t ht => hres ht.1, ?_⟩
  obtain ⟨C, hC, hCr⟩ := hrb.exists_pos
  obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hCr.bound)
  let δ := min b (e / 2)
  have hδ : 0 < δ := lt_min hb (by positivity)
  have hδb : δ ≤ b := min_le_left _ _
  have hδe : δ ≤ e / 2 := min_le_right _ _
  have hsubset : Ioo (0 : ℝ) δ ⊆ Ioo 0 b := Ioo_subset_Ioo le_rfl hδb
  have hFc : ContinuousOn F (Ioo 0 b) :=
    ((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).neg.mul hr).div_const _
  have hbound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) : ‖F t‖ ≤ C / Real.sqrt c := by
    have hd : dist t 0 < e := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    have hrn := heb hd ht.1
    dsimp only [F]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hc)]
    calc
      t * ‖r t‖ / Real.sqrt c ≤ t * (C * ‖t⁻¹‖) / Real.sqrt c :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrn ht.1.le)
          (Real.sqrt_nonneg c)
      _ = C / Real.sqrt c := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
        field_simp [ht.1.ne']
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioo 0 δ)) :=
    (hFc.mono hsubset).aestronglyMeasurable measurableSet_Ioo
  have hFi : IntegrableOn F (Ioo 0 δ) := by
    apply (integrableOn_const (C := C / Real.sqrt c)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' hFm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbound ht
  refine ⟨δ, hδ, hδb, ?_⟩
  exact IntegrableOn.congr_fun hFi (fun t ht => (hres ht.1).symm) measurableSet_Ioo

end LiouvilleGreen
