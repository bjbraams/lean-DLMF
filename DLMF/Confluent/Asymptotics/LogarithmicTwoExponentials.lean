/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Confluent.Asymptotics.LogarithmicSector
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Confluent.BasicProperties.Wronskians
public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import DLMF.Confluent.Basic.TricomiLogarithmic
import DLMF.Confluent.Regularized
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The full two-exponential regularized Kummer expansion on lifted sectors

Olver, *Asymptotics and Special Functions*, Chapter 7, §§9–10,
pp. 255–262. Each exact connection identity
continues globally in the logarithmic coordinate. Its two corresponding
closed sectors retain both absolute remainder scales, including exceptional
parameters where either reciprocal-Gamma coefficient vanishes.
-/

public noncomputable section

open Complex Filter Asymptotics DLMF.Hypergeometric
open scoped Real Topology BigOperators

namespace DLMF.Confluent

/-- Both continued upper/lower Tricomi connection identities hold on the entire
logarithmic plane, with correlated shifts rather than principal reevaluation at `-z`.
Olver, Chapter 7, §9. -/
theorem regularizedConfluent_eq_tricomi_continued (a b w : ℂ) (upper : Bool) :
    let s : ℂ := if upper then 1 else -1
    regularizedHGFun {a} {b} (exp w) =
      exp (s * π * I * a) * kummerUContinuedOnLog a b w / Gamma (b - a) +
      exp (s * π * I * (a - b) + exp w) *
        kummerUContinuedOnLog (b - a) b (w - s * π * I) / Gamma a := by
  intro s
  let L := fun v : ℂ => regularizedHGFun {a} {b} (exp v)
  let R := fun v : ℂ =>
    exp (s * π * I * a) * kummerUContinuedOnLog a b v / Gamma (b - a) +
    exp (s * π * I * (a - b) + exp v) *
      kummerUContinuedOnLog (b - a) b (v - s * π * I) / Gamma a
  have hL : AnalyticOnNhd ℂ L Set.univ := by
    have hM : Differentiable ℂ (fun z => regularizedHGFun {a} {b} z) :=
      fun z => differentiableAt_regularizedConfluent a b z
    exact analyticOnNhd_univ_iff_differentiable.mpr (hM.comp differentiable_exp)
  have hR : AnalyticOnNhd ℂ R Set.univ := by
    intro v _
    have hU := (analyticAt_kummerUContinuedOnLog a b v).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have hV := (analyticAt_kummerUContinuedOnLog (b - a) b (v - s * π * I)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.sub analyticAt_const))) rfl
    refine ((analyticAt_const.fun_mul hU).div_const).fun_add ?_
    exact (((analyticAt_const.fun_add analyticAt_cexp).cexp).fun_mul hV).div_const
  have hflip : (if !upper then (1 : ℂ) else -1) = -s := by cases upper <;> simp [s]
  have hsre : s.re = 1 ∨ s.re = -1 := by cases upper <;> simp [s]
  let v₀ : ℂ := ((s.re * π / 2 : ℝ) : ℂ) * I
  have hv₀ : v₀.im = s.re * π / 2 := by simp [v₀]
  have hπ := Real.pi_pos
  have h₁ : |v₀.im| < π := by
    rw [hv₀, abs_lt]
    rcases hsre with h | h <;> rw [h] <;> constructor <;> linarith
  have h₂ : |(v₀ - s * π * I).im| < π := by
    rw [sub_im, hv₀, mul_I_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, abs_lt]
    rcases hsre with h | h <;> rw [h] <;> constructor <;> linarith
  have h₃ : 0 < s.re * v₀.im := by
    rw [hv₀]
    rcases hsre with h | h <;> rw [h] <;> nlinarith
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ (Set.mem_univ v₀) ?_
    (Set.mem_univ w)
  filter_upwards [
    (continuous_im.abs.continuousAt.eventually (Iio_mem_nhds h₁)),
    ((continuous_im.comp (continuous_id.sub continuous_const)).abs.continuousAt.eventually
      (Iio_mem_nhds h₂)),
    ((continuous_const.mul continuous_im).continuousAt.eventually (Ioi_mem_nhds h₃))]
      with v hv₁ hv₂ hv₃
  have hv₁' : |v.im| < π := hv₁
  have hv₂' : |(v - s * π * I).im| < π := hv₂
  have hv₃' : 0 < s.re * v.im := hv₃
  have hlog := log_exp (abs_lt.mp hv₁').1 (abs_lt.mp hv₁').2.le
  have harg : (exp v).arg = v.im := by simpa only [log_im] using congrArg Complex.im hlog
  have hz : exp v ∈ slitPlane :=
    mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; exact (abs_lt.mp hv₁').2.ne, exp_ne_zero _⟩
  have hsign : if !upper then (exp v).arg ≤ 0 else 0 < (exp v).arg := by
    cases upper <;> simp [s, harg] at hv₃' ⊢ <;> linarith
  dsimp only [L, R]
  rw [kummerUContinuedOnLog_eq_principal a b hv₁',
    kummerUContinuedOnLog_eq_principal (b - a) b hv₂',
    regularizedHGFun_eq_kummerU_connection a b hz (!upper) hsign, hflip, exp_add]
  have hev : exp (-s * π * I) * exp v = exp (v - s * π * I) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hev]
  rw [show - -s * a * π * I = s * π * I * a by ring,
    show -s * (b - a) * π * I = s * π * I * (a - b) by ring]
  ring

/-- Full two-exponential asymptotics on either lifted sector of opening `2π-2δ`.
The bound is absolute relative to both exponential scales and remains valid at zeros
of the combined leading expression. Olver, Chapter 7, §9. -/
theorem isBigO_regularizedConfluentOnLog_two_exponentials (a b : ℂ) (upper : Bool)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) (N : ℕ) :
    let s : ℂ := if upper then 1 else -1
    let l := if upper then
        DLMF.Core.logSectorFilter (-π / 2 + δ) (3 * π / 2 - δ) 0
      else DLMF.Core.logSectorFilter (-3 * π / 2 + δ) (π / 2 - δ) 0
    (fun w : ℂ => regularizedHGFun {a} {b} (exp w) -
      (exp (exp w + (a - b) * w) / Gamma a *
        ∑ n ∈ Finset.range N, pochhammer (1 - a) n * pochhammer (b - a) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w) +
      exp (s * π * I * a - a * w) / Gamma (b - a) *
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * pochhammer a n * pochhammer (1 + a - b) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w)))
      =O[l] (fun w : ℂ =>
        Real.exp ((a.re - b.re - N) * w.re + (exp w).re) +
          Real.exp ((-a.re - N) * w.re)) := by
  intro s l
  let α : ℝ := 3 * π / 2 - δ
  let W : ℂ → ℂ := fun w => w - s * π * I
  have hWre (w : ℂ) : (W w).re = w.re := by cases upper <;> simp [W, s, mul_re]
  have hstrip : ∀ᶠ w in l, |w.im| ≤ α ∧ |(W w).im| ≤ α := by
    cases upper <;> refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    all_goals
      simp only [Set.mem_ofPred_eq, add_zero] at hw
      simp only [α, W, s, sub_im, mul_I_im, ofReal_re, neg_re, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, abs_le]
      exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩,
        ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  let R1 : ℂ → ℝ := fun w => Real.exp ((-a.re - N) * w.re)
  let R2 : ℂ → ℝ := fun w => Real.exp ((a.re - b.re - N) * w.re + (exp w).re)
  have htop : Tendsto (fun w : ℂ => Real.exp w.re) l atTop := by
    cases upper <;> exact tendsto_comap.mono_left inf_le_left
  have hl : l ≤ DLMF.Core.logSector α := by
    refine le_inf ?_ (le_principal_iff.mpr (hstrip.mono fun _ hw => hw.1))
    cases upper <;> exact inf_le_left
  have hW : Tendsto W l (DLMF.Core.logSector α) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
    · exact htop.congr' (Eventually.of_forall fun w => by simp only [Function.comp_apply, hWre])
    · exact hstrip.mono fun _ hw => hw.2
  have h1 := (hasAsymptoticExpansion_kummerUContinuedOnLog a b hδ
    (by linarith [Real.pi_pos])).mono hl
  have h2 := (hasAsymptoticExpansion_kummerUContinuedOnLog (b - a) b hδ
    (by linarith [Real.pi_pos])).comp_tendsto hW
  have hexp_bound (c w : ℂ) (hw : |w.im| ≤ α) : ‖exp (c * w)‖ ≤
      Real.exp (|c.im| * α) * Real.exp (c.re * w.re) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [mul_re]
    have hn : -(c.im * w.im) ≤ |c.im| * α :=
      (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
    linarith
  have hb₁ : (fun w : ℂ => exp (-((N : ℂ) + a) * w)) =O[l] R1 := by
    refine IsBigO.of_bound (Real.exp (|a.im| * α)) ?_
    filter_upwards [hstrip] with w hw
    have h := hexp_bound (-((N : ℂ) + a)) w hw.1
    have hre : (-((N : ℂ) + a)).re = -a.re - N := by simp; ring
    simpa only [R1, hre, neg_im, add_im, natCast_im, zero_add, abs_neg, Real.norm_eq_abs,
      Real.abs_exp] using h
  have hb₂ : (fun w : ℂ => exp (exp w) * exp (-((N : ℂ) + (b - a)) * W w)) =O[l] R2 := by
    refine IsBigO.of_bound (Real.exp (|(b - a).im| * α)) ?_
    filter_upwards [hstrip] with w hw
    have h := hexp_bound (-((N : ℂ) + (b - a))) (W w) hw.2
    have hre : (-((N : ℂ) + (b - a))).re = a.re - b.re - N := by simp; ring
    simp only [hre, hWre, neg_im, add_im, natCast_im, zero_add, abs_neg] at h
    dsimp only [R2]
    rw [norm_mul, Complex.norm_exp (exp w), Real.norm_eq_abs, Real.abs_exp, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
  have hr₁ : R1 =O[l] (fun w => R2 w + R1 w) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
    have h₁ : 0 ≤ R1 w := (Real.exp_pos _).le
    have h₂ : 0 ≤ R2 w := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h₁, Real.norm_of_nonneg (add_nonneg h₂ h₁), one_mul]
    exact le_add_of_nonneg_left h₂
  have hr₂ : R2 =O[l] (fun w => R2 w + R1 w) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
    have h₁ : 0 ≤ R1 w := (Real.exp_pos _).le
    have h₂ : 0 ≤ R2 w := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg h₂, Real.norm_of_nonneg (add_nonneg h₂ h₁), one_mul]
    exact le_add_of_nonneg_right h₁
  let A := exp (s * π * I * a) / Gamma (b - a)
  let B := exp (s * π * I * (a - b)) / Gamma a
  let S1 (w : ℂ) := ∑ n ∈ Finset.range N, exp (-((n : ℂ) + a) * w) * tricomiCoeff a b n
  let S2 (w : ℂ) := ∑ n ∈ Finset.range N,
    exp (-((n : ℂ) + (b - a)) * W w) * tricomiCoeff (b - a) b n
  have hA := (((h1 N).const_mul_left A).trans hb₁).trans hr₁
  have hB := ((((isBigO_refl (fun w : ℂ => exp (exp w)) l).mul (h2 N)).const_mul_left B).trans
    hb₂).trans hr₂
  have hsum₁ (w : ℂ) : A * S1 w =
      exp (s * π * I * a - a * w) / Gamma (b - a) *
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * pochhammer a n * pochhammer (1 + a - b) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w) := by
    simp only [A, S1, Finset.mul_sum, tricomiCoeff]
    apply Finset.sum_congr rfl
    intro n _
    have he₁ : exp (-((n : ℂ) + a) * w) = exp (-(n : ℂ) * w) * exp (-a * w) := by
      rw [← exp_add]
      congr 1
      ring
    have he₂ : exp (s * π * I * a - a * w) = exp (s * π * I * a) * exp (-a * w) := by
      rw [← exp_add]
      congr 1
      ring
    rw [he₁, he₂, show 1 + a - b = a - b + 1 by ring]
    ring
  have hsign : exp (s * π * I) = -1 := by
    cases upper <;> simp [s, neg_mul, exp_neg, exp_pi_mul_I]
  have hphase (n : ℕ) (w : ℂ) :
      exp (s * π * I * (a - b)) * exp (-((n : ℂ) + (b - a)) * W w) =
        exp ((a - b) * w) * exp (-(n : ℂ) * w) * (-1 : ℂ) ^ n := by
    rw [← hsign, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    dsimp [W]
    ring
  have hsum₂ (w : ℂ) : B * (exp (exp w) * S2 w) =
      exp (exp w + (a - b) * w) / Gamma a *
        ∑ n ∈ Finset.range N, pochhammer (1 - a) n * pochhammer (b - a) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w) := by
    simp only [B, S2, Finset.mul_sum, tricomiCoeff]
    apply Finset.sum_congr rfl
    intro n _
    rw [show (b - a) - b + 1 = 1 - a by ring, exp_add]
    calc
      _ = (exp (exp w) / Gamma a) *
          (exp (s * π * I * (a - b)) * exp (-((n : ℂ) + (b - a)) * W w)) *
          ((-1 : ℂ) ^ n * pochhammer (b - a) n * pochhammer (1 - a) n / n.factorial) := by
        ring
      _ = _ := by
        rw [hphase]
        have he : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
        linear_combination
          (exp (exp w) * exp ((a - b) * w) * exp (-(n : ℂ) * w) *
            pochhammer (b - a) n * pochhammer (1 - a) n / (Gamma a * n.factorial)) * he
  refine (hA.add hB).congr_left fun w => ?_
  simp only [smul_eq_mul, Function.comp_apply]
  -- Use the two connection sums as abbreviations for the remaining algebra.
  change A * (kummerUContinuedOnLog a b w - S1 w) +
    B * (exp (exp w) * (kummerUContinuedOnLog (b - a) b (W w) - S2 w)) = _
  rw [← hsum₁, ← hsum₂, regularizedConfluent_eq_tricomi_continued a b w upper]
  dsimp only [A, B, W, s]
  rw [exp_add]
  ring

end DLMF.Confluent
