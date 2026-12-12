/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.AsymptoticData
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Modified.Properties
import DLMF.Mathieu.Modified.Equation
import all DLMF.Mathieu.Modified.AsymptoticLeading
import all DLMF.Mathieu.Modified.AsymptoticDifferentialEquation
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Complex.StripDerivatives

/-!
# Modified Mathieu functions: asymptotics (DLMF §§28.25–28.26)

The asymptotic expansions of `M^{(3)}_ν`, `M^{(4)}_ν` for large `Re z` (DLMF 28.25.1–28.25.5),
with the coefficients `D^±_m` of the recurrence 28.25.3 (`modMathieuAsymptoticD`), and Goldstein's
representations and expansions for large `h` (DLMF 28.26.1–28.26.5).

## Main results

* `modMathieuAsymptoticD_zero`, `modMathieuAsymptoticD_recurrence`, `modMathieuAsymptoticDPair_fst`:
  the initial values and the recurrence of `D^±_m` (DLMF 28.25.2–28.25.3).
* `modMathieuM_three_hasAsymptoticExpansion`, `modMathieuM_four_hasAsymptoticExpansion`: the
  expansions of `M^{(3)}_ν` and `M^{(4)}_ν` (DLMF 28.25.1, 28.25.4–28.25.5).
* `radialMathieuMc_three_eq_goldstein`, `radialMathieuMs_three_eq_goldstein`: Goldstein's
  representations (DLMF 28.26.1–28.26.2), from the definitions of `Fc_m`, `Gc_m`, `Fs_m`,
  `Gs_m` and 28.20.13.
* `goldsteinFc_isBigO`, `goldsteinGc_isBigO`, `goldsteinFs_Gs_isBigO`: Goldstein's expansions
  (DLMF 28.26.4–28.26.5 and §28.26(i)).

## Implementation notes

The expansion 28.25.1 and Goldstein's expansions 28.26.4–28.26.5 (with `Fs`, `Gs`) were
checked numerically (`ν = 0.3`, `h = 1.2`, `Re z ∈ {2.5, 3.5}`; `m ≤ 1`, `h ∈ {4, 8}`,
`z = 0.5`: the errors after the `h⁻³` terms scale like `h⁻⁴`).
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### §28.25 Asymptotic expansions for large `Re z` -/

/-- `D^±_{0} = 1` (DLMF 28.25.2). -/
@[dlmf 28.25.E2]
theorem modMathieuAsymptoticD_zero (σ a h : ℂ) : modMathieuAsymptoticD σ a h 0 = 1 := rfl

/-- The recurrence 28.25.3 for `m ≥ 0`, with `D_{-1} = 0` (DLMF 28.25.2):
`(m+1) D_{m+1} + ((m+½)² ± (m+¼) 8ih + 2h² - a) D_m ± (m-½)(8ihm) D_{m-1} = 0`, written with
`σ = ±1` and `D_{-1}` the first component of `modMathieuAsymptoticDPair σ a h m`. -/
@[dlmf 28.25.E3, dlmf 28.25.E2]
theorem modMathieuAsymptoticD_recurrence (σ a h : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * modMathieuAsymptoticD σ a h (m + 1) +
        (((m : ℂ) + 1 / 2) ^ 2 + σ * ((m : ℂ) + 1 / 4) * (8 * I * h) + 2 * h ^ 2 - a) *
          modMathieuAsymptoticD σ a h m +
        σ * ((m : ℂ) - 1 / 2) * (8 * I * h * m) * (modMathieuAsymptoticDPair σ a h m).1 = 0 := by
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [modMathieuAsymptoticD, modMathieuAsymptoticDPair]
  field_simp
  ring

/-- `D_{m-1}` in the recurrence is the previous coefficient: the first component of the pair at
`m + 1` is `D_m`, and at `0` it is `D_{-1} = 0` (DLMF 28.25.2). -/
@[dlmf 28.25.E2]
theorem modMathieuAsymptoticDPair_fst (σ a h : ℂ) (m : ℕ) :
    (modMathieuAsymptoticDPair σ a h (m + 1)).1 = modMathieuAsymptoticD σ a h m ∧
      (modMathieuAsymptoticDPair σ a h 0).1 = 0 :=
  ⟨rfl, rfl⟩

namespace RadialExpansion

/-- After applying the normalized differential operator to the first `n + 1` terms,
only the last two powers survive. -/
private theorem operator_partialSum {σ a h z : ℂ} (hb : phaseCoefficient σ h ≠ 0)
    (hz : 0 < z.re) (n : ℕ) :
    operator σ a h (partialSum σ a h (n + 1)) z =
      -((n : ℂ) + 1) * modMathieuAsymptoticD σ a h (n + 1) * scale σ h z ^ n +
        4 * phaseCoefficient σ h * ((n : ℂ) + 1) * ((n : ℂ) + 1 / 2) *
          modMathieuAsymptoticD σ a h n * scale σ h z ^ (n + 1) := by
  induction n with
  | zero =>
    have hp : partialSum σ a h 1 = fun w => scale σ h w ^ 0 := by
      funext w
      simp [partialSum, modMathieuAsymptoticD_zero]
    have hr := modMathieuAsymptoticD_recurrence σ a h 0
    rw [(modMathieuAsymptoticDPair_fst σ a h 0).2, modMathieuAsymptoticD_zero] at hr
    rw [hp, operator_scale_pow hb hz, modMathieuAsymptoticD_zero]
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, pow_one, mul_one] at hr ⊢
    unfold phaseCoefficient
    linear_combination hr
  | succ n ih =>
    have hp : partialSum σ a h (n + 1 + 1) = fun w => partialSum σ a h (n + 1) w +
        modMathieuAsymptoticD σ a h (n + 1) * scale σ h w ^ (n + 1) := by
      funext w
      simp only [partialSum, Finset.sum_range_succ]
    have hr := modMathieuAsymptoticD_recurrence σ a h (n + 1)
    rw [(modMathieuAsymptoticDPair_fst σ a h n).1] at hr
    rw [hp, operator_add_const_mul (analyticOnNhd_partialSum hb _) (by
      intro w hw
      exact ((analyticOnNhd_scale hb) w hw).pow _) hz,
      ih, operator_scale_pow hb hz]
    simp only [Nat.cast_succ, Nat.add_one_sub_one] at hr ⊢
    unfold phaseCoefficient
    linear_combination scale σ h z ^ (n + 1) * hr

/-- The order `N` exponential weight on the right half-plane. -/
private def weight (N : ℕ) (z : ℂ) : ℝ := Real.exp (-(N : ℝ) * z.re)

/-- The weight of order N is the Nth power of the first weight. -/
private theorem weight_eq_pow (N : ℕ) (z : ℂ) : weight N z = Real.exp (-z.re) ^ N := by
  rw [weight, show -(N : ℝ) * z.re = (N : ℝ) * (-z.re) by ring, Real.exp_nat_mul]

/-- Multiplying weights adds their orders. -/
private theorem weight_mul (m n : ℕ) (z : ℂ) : weight m z * weight n z = weight (m + n) z := by
  simp only [weight_eq_pow, pow_add]

/-- A higher order weight is bounded by a lower order weight at infinity. -/
private theorem isBigO_weight_of_le {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {m n : ℕ} (hmn : m ≤ n) : weight n =O[l] weight m := by
  apply IsBigO.of_bound 1
  filter_upwards [hre.eventually (eventually_ge_atTop (0 : ℝ))] with z hz
  rw [one_mul, weight, weight, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  gcongr

/-- Every positive order weight tends to zero. -/
private theorem tendsto_weight {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) {N : ℕ}
    (hN : 0 < N) : Tendsto (weight N) l (𝓝 0) := by
  have ht := hre.const_mul_atTop (show 0 < (N : ℝ) from by exact_mod_cast hN)
  change Tendsto (fun z : ℂ => Real.exp (-(N : ℝ) * z.re)) l (𝓝 0)
  simpa only [Function.comp_def, ← neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

/-- The exponential of the negated argument tends to zero. -/
private theorem tendsto_exp_neg_re {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) :
    Tendsto (fun z : ℂ => exp (-z)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Complex.norm_exp, Complex.neg_re] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hre

/-- Factor cosh z plus one using exponentials. -/
private theorem cosh_add_one_eq (z : ℂ) :
    cosh z + 1 = exp z * (1 + exp (-z)) ^ 2 / 2 := by
  have h := calc
    exp z * exp (-z) = exp (z + -z) := (Complex.exp_add _ _).symm
    _ = 1 := by simp
  rw [Complex.cosh]
  linear_combination -(exp (-z) + 2) / 2 * h

/-- Factor the asymptotic scale into a bounded factor and a decaying exponential. -/
private theorem scale_eq (σ h z : ℂ) :
    scale σ h z = ((-phaseCoefficient σ h)⁻¹ / (1 + exp (-z)) ^ 2) * exp (-z) := by
  rw [scale, cosh_add_one_eq, show -2 * phaseCoefficient σ h *
      (exp z * (1 + exp (-z)) ^ 2 / 2) =
        (-phaseCoefficient σ h) * (1 + exp (-z)) ^ 2 * exp z by ring,
    mul_inv, mul_inv, Complex.exp_neg, div_eq_mul_inv]

/-- Limit of the scale after removing its decaying exponential. -/
private theorem tendsto_scale_factor {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    (σ h : ℂ) : Tendsto (fun z : ℂ => (-phaseCoefficient σ h)⁻¹ / (1 + exp (-z)) ^ 2)
      l (𝓝 ((-phaseCoefficient σ h)⁻¹)) := by
  have ht := (tendsto_exp_neg_re hre).const_add (1 : ℂ)
  simpa only [Pi.div_def, add_zero, one_pow, div_one] using
    (tendsto_const_nhds (x := (-phaseCoefficient σ h)⁻¹)).div (ht.pow 2) (by simp)

/-- The asymptotic scale tends to zero. -/
private theorem tendsto_scale {l : Filter ℂ} (hre : Tendsto Complex.re l atTop) (σ h : ℂ) :
    Tendsto (scale σ h) l (𝓝 0) := by
  simpa only [mul_zero] using
    ((tendsto_scale_factor hre σ h).mul (tendsto_exp_neg_re hre)).congr
      (fun z => (scale_eq σ h z).symm)

/-- The first weight is the norm of the decaying exponential. -/
private theorem weight_one_eq_norm_exp (z : ℂ) : weight 1 z = ‖exp (-z)‖ := by
  simp [weight, norm_exp]

/-- Powers of the scale are bounded by the corresponding weights. -/
private theorem isBigO_scale_pow_weight {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    (σ h : ℂ) (N : ℕ) : (fun z => scale σ h z ^ N) =O[l] weight N := by
  have hbound := (tendsto_scale_factor hre σ h).isBigO_one ℂ |>.mul
    (isBigO_refl (fun z : ℂ => exp (-z)) l)
  have hO : scale σ h =O[l] (fun z => exp (-z)) :=
    hbound.congr (fun z => (scale_eq σ h z).symm) (fun z => one_mul _)
  refine (hO.pow N).norm_right.congr_right (fun z => ?_)
  rw [norm_pow, ← weight_one_eq_norm_exp, weight_eq_pow, weight_eq_pow, pow_one]

/-- Bound the weights by the corresponding powers of the scale. -/
private theorem isBigO_weight_scale_pow {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {σ h : ℂ} (hb : phaseCoefficient σ h ≠ 0) (N : ℕ) :
    weight N =O[l] (fun z => scale σ h z ^ N) := by
  let k := fun z : ℂ => (-phaseCoefficient σ h)⁻¹ / (1 + exp (-z)) ^ 2
  have ht : Tendsto k l (𝓝 ((-phaseCoefficient σ h)⁻¹)) := tendsto_scale_factor hre σ h
  have hk := inv_ne_zero (neg_ne_zero.mpr hb)
  have hbound := ((ht.inv₀ hk).isBigO_one ℂ).mul (isBigO_refl (scale σ h) l)
  have hO : (fun z : ℂ => exp (-z)) =O[l] scale σ h := by
    refine hbound.congr' ?_ (Eventually.of_forall fun z => one_mul (scale σ h z))
    filter_upwards [ht.eventually (eventually_ne_nhds hk)] with z hz
    change (k z)⁻¹ * scale σ h z = exp (-z)
    rw [scale_eq, show (-phaseCoefficient σ h)⁻¹ / (1 + exp (-z)) ^ 2 = k z from rfl,
      inv_mul_cancel_left₀ hz]
  refine (hO.pow N).norm_left.congr_left (fun z => ?_)
  rw [norm_pow, ← weight_one_eq_norm_exp, weight_eq_pow, weight_eq_pow, pow_one]

/-- Express the drift times the decaying exponential using negative exponentials. -/
private theorem drift_mul_exp_neg_eq {σ h z : ℂ} (hz : 0 < z.re) : drift σ h z * exp (-z) =
    phaseCoefficient σ h * (1 - exp (-z) ^ 2) -
      exp (-z) * (1 - exp (-z)) / (1 + exp (-z)) := by
  have hn := HankelExpansion.one_add_exp_neg_ne_zero hz
  have hE : exp z * exp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hS : sinh z = exp z * (1 - exp (-z)) * (1 + exp (-z)) / 2 := by
    rw [Complex.sinh]
    linear_combination exp (-z) / 2 * hE
  rw [drift, cosh_add_one_eq]
  have hr : sinh z / (exp z * (1 + exp (-z)) ^ 2 / 2) =
      (1 - exp (-z)) / (1 + exp (-z)) := by
    rw [hS]
    field_simp [exp_ne_zero, hn]
  rw [hr, Complex.sinh]
  linear_combination phaseCoefficient σ h * hE

/-- The exponentially rescaled drift tends to the phase coefficient. -/
private theorem tendsto_drift_mul_exp_neg {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    (σ h : ℂ) :
    Tendsto (fun z => drift σ h z * exp (-z)) l (𝓝 (phaseCoefficient σ h)) := by
  have he := tendsto_exp_neg_re hre
  have hd := (((he.pow 2).const_sub (1 : ℂ)).const_mul (phaseCoefficient σ h)).sub
    ((he.mul (he.const_sub (1 : ℂ))).div (he.const_add (1 : ℂ)) (by simp))
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_one, zero_div, add_zero] at hd
  apply hd.congr' _
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  rw [drift_mul_exp_neg_eq hz]
  rfl

/-- The reciprocal drift is bounded by the first weight. -/
private theorem isBigO_inv_drift {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {σ h : ℂ} (hb : phaseCoefficient σ h ≠ 0) :
    (fun z => (drift σ h z)⁻¹) =O[l] weight 1 := by
  have hd := tendsto_drift_mul_exp_neg hre σ h
  have h := ((hd.inv₀ hb).isBigO_one ℂ).mul (isBigO_refl (fun z : ℂ => exp (-z)) l)
  refine (h.congr (fun z => ?_) (fun z => one_mul _)).norm_right.congr_right
    (fun z => (weight_one_eq_norm_exp z).symm)
  rw [mul_inv, inv_mul_cancel_right₀ (exp_ne_zero _)]

/-- The drift is eventually nonzero. -/
private theorem eventually_drift_ne_zero {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {σ h : ℂ} (hb : phaseCoefficient σ h ≠ 0) : ∀ᶠ z in l, drift σ h z ≠ 0 := by
  filter_upwards [(tendsto_drift_mul_exp_neg hre σ h).eventually (eventually_ne_nhds hb)] with z hz
  exact fun h => hz (by rw [h, zero_mul])

/-- The transformed potential is asymptotically bounded. -/
private theorem isBigO_potential_one {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    (σ a h : ℂ) : potential σ a h =O[l] (fun _ => (1 : ℝ)) := by
  have h := (tendsto_scale hre σ h).const_mul (2 * phaseCoefficient σ h) |>.const_add
    (1 / 4 + phaseCoefficient σ h + 2 * h ^ 2 - a)
  exact h.isBigO_one _

open HankelExpansion

/-- Estimate the differential equation residual of a truncated expansion. -/
private theorem isBigO_operator_partialSum {l : Filter ℂ} (hre : Tendsto Complex.re l atTop)
    {σ a h : ℂ} (hb : phaseCoefficient σ h ≠ 0) (n : ℕ) :
    operator σ a h (partialSum σ a h (n + 1)) =O[l] weight n := by
  have h₀ := (isBigO_scale_pow_weight hre σ h n).const_mul_left
    (-((n : ℂ) + 1) * modMathieuAsymptoticD σ a h (n + 1))
  have h₁ := ((isBigO_scale_pow_weight hre σ h (n + 1)).trans
    (isBigO_weight_of_le hre (Nat.le_succ n))).const_mul_left
    (4 * phaseCoefficient σ h * ((n : ℂ) + 1) * ((n : ℂ) + 1 / 2) *
      modMathieuAsymptoticD σ a h n)
  refine (h₀.add h₁).congr' ?_ EventuallyEq.rfl
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  exact (operator_partialSum hb hz n).symm

/-- Express the parameter sector in logarithmic coordinates as a half strip. -/
private theorem parameterSector_eq_halfStrip (first : Bool) (h : ℂ) (δ : ℝ) :
    parameterSector first h δ = comap Complex.re atTop ⊓
      𝓟 {z : ℂ | |z.im - (sign first * π / 2 - Complex.arg h)| ≤ 3 * π / 2 - δ} := by
  rw [parameterSector, modMathieuAsymptoticFilter_def]
  congr 2
  ext z
  change (_ ≤ Complex.arg h + z.im ∧ Complex.arg h + z.im ≤ _) ↔ |_ - _| ≤ _
  rw [abs_le]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩

/-- A holomorphic derivative retains the weight estimate on smaller sectors. -/
private theorem isBigO_deriv_weight {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re}) (first : Bool) (h : ℂ) (N : ℕ)
    (hO : ∀ δ > 0, f =O[parameterSector first h δ] weight N) :
    ∀ δ > 0, deriv f =O[parameterSector first h δ] weight N := by
  intro δ hδ
  have ht := hO (δ / 2) (half_pos hδ)
  rw [parameterSector_eq_halfStrip] at ht ⊢
  exact Complex.isBigO_deriv_exp_halfStrip (by linarith : 3 * π / 2 - δ < 3 * π / 2 - δ / 2)
    (N : ℝ) (hf.mono (fun _ hz => hz.1)) ht

/-- Advance the normalized remainder estimate by one term. -/
private theorem normalized_sub_partialSum_succ {ν h : ℂ} (hadm : ModMathieuAdmissible ν h)
    (hh : h ≠ 0) (first : Bool) (N : ℕ) :
    ∀ δ > 0,
      (fun z => modMathieuM (kind first) ν z h / modMathieuAsymptoticPrefactor (sign first) ν h z -
        partialSum (sign first) (mathieuLambda ν (h ^ 2)) h (N + 1) z)
      =O[parameterSector first h δ] weight (N + 1) := by
  let σ : ℂ := sign first
  let a := mathieuLambda ν (h ^ 2)
  let F := fun z => modMathieuM (kind first) ν z h / modMathieuAsymptoticPrefactor σ ν h z
  let P := partialSum σ a h
  have hσ : σ ^ 2 = 1 := by cases first <;> simp [σ, sign]
  have hb : phaseCoefficient σ h ≠ 0 := phaseCoefficient_ne_zero hσ hh
  have hj₁ : 1 ≤ kind first := by cases first <;> decide
  have hj₄ : kind first ≤ 4 := by cases first <;> decide
  have hM := isModMathieuSolution_modMathieuM _ hj₁ hj₄ hadm hh
  have hFd : Differentiable ℂ F := differentiable_normalized hM σ ν
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hFA := hFd.differentiableOn.analyticOnNhd hopen
  change ∀ δ > 0, (fun z => F z - P (N + 1) z) =O[parameterSector first h δ] weight (N + 1)
  induction N with
  | zero =>
    intro δ hδ
    have hP (z : ℂ) : P 1 z = 1 := by simp [P, partialSum, modMathieuAsymptoticD_zero]
    refine (Complex.isBigO_ofReal_right.mp (normalized_sub_one_isBigO hadm hh first hδ)).congr
      (fun z => ?_) (fun z => by simp [weight])
    rw [hP]
  | succ n ih =>
    let g := fun z => F z - P (n + 1 + 1) z
    have hgA : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} :=
      hFA.sub (analyticOnNhd_partialSum hb _)
    have hp (z : ℂ) : P (n + 1 + 1) z = P (n + 1) z +
        modMathieuAsymptoticD σ a h (n + 1) * scale σ h z ^ (n + 1) := by
      simp only [P, partialSum, Finset.sum_range_succ]
    have hsmall : ∀ δ > 0, g =O[parameterSector first h δ] weight (n + 1) := by
      intro δ hδ
      have hre := tendsto_re_parameterSector first h δ
      exact ((ih δ hδ).sub ((isBigO_scale_pow_weight hre σ h _).const_mul_left _)).congr_left
        (fun z => by
          change _ = F z - P (n + 1 + 1) z
          rw [hp]
          ring)
    have hd := isBigO_deriv_weight hgA.differentiableOn first h (n + 1) hsmall
    have hdd := isBigO_deriv_weight hgA.deriv.differentiableOn first h (n + 1) hd
    intro δ hδ
    let l := parameterSector first h δ
    have hre : Tendsto Complex.re l atTop := tendsto_re_parameterSector first h δ
    have hlim : Tendsto g l (𝓝 0) := (hsmall δ hδ).trans_tendsto
      (tendsto_weight hre (Nat.succ_pos n))
    have hF (z : ℂ) (hz : 0 < z.re) : operator σ a h g z =
        -operator σ a h (P (n + 1 + 1)) z := by
      have hg : g = fun u => F u + (-1 : ℂ) * P (n + 1 + 1) u := by
        funext u; simp [g, sub_eq_add_neg]
      rw [hg, operator_add_const_mul hFA (analyticOnNhd_partialSum hb _) hz,
        show operator σ a h F z = 0 from operator_normalized_eq_zero hσ hh hM hz]
      ring
    have hsource : (fun z => -deriv (deriv g) z - potential σ a h z * g z -
        operator σ a h (P (n + 1 + 1)) z) =O[l] weight (n + 1) := by
      have hpot := ((isBigO_potential_one hre σ a h).mul (hsmall δ hδ)).congr_right
        (fun z => one_mul (weight (n + 1) z))
      exact (((hdd δ hδ).neg_left.sub hpot).sub (isBigO_operator_partialSum hre hb _))
    have hgderiv : deriv g =O[l] weight (n + 1 + 1) := by
      have H := hsource.mul (isBigO_inv_drift hre hb)
      refine H.congr' ?_ (Eventually.of_forall fun z => weight_mul _ _ z)
      filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ)), eventually_drift_ne_zero hre hb]
        with z hz hB
      change (_ - _ - _) * (drift σ h z)⁻¹ = deriv g z
      have H := hF z hz
      rw [operator] at H
      field_simp [hB]
      linear_combination -H
    change g =O[parameterSector first h δ] weight (n + 1 + 1)
    change Tendsto g (parameterSector first h δ) (𝓝 0) at hlim
    change deriv g =O[parameterSector first h δ] weight (n + 1 + 1) at hgderiv
    rw [parameterSector_eq_halfStrip] at hlim hgderiv ⊢
    exact Complex.isBigO_exp_halfStrip_of_deriv (by positivity : 0 < ((n + 1 + 1 : ℕ) : ℝ))
      hgA.differentiableOn hlim hgderiv

/-- Asymptotic expansion of the selected modified Mathieu solution. -/
private theorem modMathieuM_hasAsymptoticExpansion {ν h : ℂ} (hadm : ModMathieuAdmissible ν h)
    (hh : h ≠ 0) (first : Bool) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (parameterSector first h δ)
      (fun m z => modMathieuAsymptoticPrefactor (sign first) ν h z * scale (sign first) h z ^ m)
      (modMathieuAsymptoticD (sign first) (mathieuLambda ν (h ^ 2)) h)
      (fun z => modMathieuM (kind first) ν z h) := by
  let σ : ℂ := sign first
  let a := mathieuLambda ν (h ^ 2)
  let l := parameterSector first h δ
  let P := modMathieuAsymptoticPrefactor σ ν h
  let F := fun z => modMathieuM (kind first) ν z h / P z
  have hre : Tendsto Complex.re l atTop := tendsto_re_parameterSector first h δ
  have hσ : σ ^ 2 = 1 := by cases first <;> simp [σ, sign]
  have hb := phaseCoefficient_ne_zero hσ hh
  have hF : HasAsymptoticExpansion l (fun m z => scale σ h z ^ m)
      (modMathieuAsymptoticD σ a h) F := by
    intro N
    cases N with
    | zero =>
      have hlead := Complex.isBigO_ofReal_right.mp (normalized_sub_one_isBigO hadm hh first hδ)
      have hW : (fun z : ℂ => Real.exp (-z.re)) =O[l] (fun _ : ℂ => (1 : ℂ)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hre).isBigO_one ℂ
      have h := ((isBigO_refl (fun _ : ℂ => (1 : ℂ)) l).sub_iff_left).mp (hlead.trans hW)
      simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero] using h
    | succ n =>
      refine ((normalized_sub_partialSum_succ hadm hh first n δ hδ).trans
        (isBigO_weight_scale_pow hre hb (n + 1))).congr_left (fun z => ?_)
      dsimp only [partialSum]
      simp only [smul_eq_mul, mul_comm]
      rfl
  refine (hF.smul_left P).congr' ?_
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  exact mul_div_cancel₀ _ (asymptoticPrefactor_ne_zero hh hz)

end RadialExpansion

/-- **Asymptotic expansion of `M^{(3)}_ν`** for large `Re z` (DLMF 28.25.1, 28.25.4), fixed
`h ≠ 0` and `ν` (admissible), `δ > 0`:
`M^{(3)}_ν(z, h) ~ e^{i(2h cosh z - (ν/2+1/4)π)} (πh(cosh z+1))^{-1/2} ∑_m D^+_m (-4ih(cosh
z+1))^{-m}`
as `Re z → +∞` with `-π + δ ≤ ph h + Im z ≤ 2π - δ`, `a = λ_ν(h²)`. -/
@[dlmf 28.25.E1, dlmf 28.25.E4]
theorem modMathieuM_three_hasAsymptoticExpansion {ν h : ℂ} (hν : ModMathieuAdmissible ν h)
    (hh : h ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (modMathieuAsymptoticFilter h (-π + δ) (2 * π - δ))
      (fun m z => modMathieuAsymptoticPrefactor 1 ν h z * (-4 * I * h * (Complex.cosh z + 1))⁻¹ ^ m)
      (modMathieuAsymptoticD 1 (mathieuLambda ν (h ^ 2)) h) (fun z => modMathieuM 3 ν z h) := by
  have hs : HankelExpansion.parameterSector true h δ =
      modMathieuAsymptoticFilter h (-π + δ) (2 * π - δ) := by
    simp only [HankelExpansion.parameterSector, HankelExpansion.sign, ↓reduceIte]
    congr 2 <;> ring
  have ht (z : ℂ) : RadialExpansion.scale 1 h z = (-4 * I * h * (Complex.cosh z + 1))⁻¹ := by
    unfold RadialExpansion.scale RadialExpansion.phaseCoefficient
    congr 1
    ring
  simpa only [hs, HankelExpansion.sign, HankelExpansion.kind, ↓reduceIte, Complex.ofReal_one, ht]
    using RadialExpansion.modMathieuM_hasAsymptoticExpansion hν hh true hδ

/-- **Asymptotic expansion of `M^{(4)}_ν`** for large `Re z` (DLMF 28.25.1, 28.25.5):
`M^{(4)}_ν(z, h) ~ e^{-i(2h cosh z - (ν/2+1/4)π)} (πh(cosh z+1))^{-1/2} ∑_m D^-_m (4ih(cosh
z+1))^{-m}`
as `Re z → +∞` with `-2π + δ ≤ ph h + Im z ≤ π - δ`. -/
@[dlmf 28.25.E1, dlmf 28.25.E5]
theorem modMathieuM_four_hasAsymptoticExpansion {ν h : ℂ} (hν : ModMathieuAdmissible ν h)
    (hh : h ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (modMathieuAsymptoticFilter h (-2 * π + δ) (π - δ))
      (fun m z => modMathieuAsymptoticPrefactor (-1) ν h z *
          (4 * I * h * (Complex.cosh z + 1))⁻¹ ^ m)
      (modMathieuAsymptoticD (-1) (mathieuLambda ν (h ^ 2)) h) (fun z => modMathieuM 4 ν z h) := by
  have hs : HankelExpansion.parameterSector false h δ =
      modMathieuAsymptoticFilter h (-2 * π + δ) (π - δ) := by
    simp only [HankelExpansion.parameterSector, HankelExpansion.sign, Bool.false_eq_true,
      ↓reduceIte]
    congr 2 <;> ring
  have ht (z : ℂ) : RadialExpansion.scale (-1) h z = (4 * I * h * (Complex.cosh z + 1))⁻¹ := by
    unfold RadialExpansion.scale RadialExpansion.phaseCoefficient
    congr 1
    ring
  simpa only [hs, HankelExpansion.sign, HankelExpansion.kind, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_neg, Complex.ofReal_one, ht] using
    RadialExpansion.modMathieuM_hasAsymptoticExpansion hν hh false hδ

/-! ### §28.26 Asymptotic approximations for large `q` -/

/-- **Goldstein's representation** (DLMF 28.26.1), `h ≠ 0`, `cosh z ≠ 0`:
`Mc^{(3)}_m(z, h) = e^{iφ} (πh cosh z)^{-1/2} (Fc_m(z, h) - i Gc_m(z, h))` (from the
definitions of `Fc_m`, `Gc_m` and 28.20.13). -/
@[dlmf 28.26.E1]
theorem radialMathieuMc_three_eq_goldstein (m : ℕ) {h : ℝ} (hh : h ≠ 0) {z : ℂ}
    (hz : Complex.cosh z ≠ 0) :
    radialMathieuMc 3 m z h = Complex.exp (I * goldsteinPhase m z h) /
      (π * h * Complex.cosh z) ^ (1 / 2 : ℂ) * (goldsteinFc m z h - I * goldsteinGc m z h) := by
  have hP : (π * (h : ℂ) * Complex.cosh z) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h' => hz (by
      have := h'.1
      simp only [mul_eq_zero, ofReal_eq_zero, Real.pi_ne_zero, hh, false_or] at this
      exact this)
  have hadm : ModMathieuAdmissible (m : ℂ) (h : ℂ) := Or.inr ⟨⟨m, by simp⟩, by
    rw [← ofReal_pow]; exact ofReal_im _⟩
  rw [radialMathieuMc, modMathieuM_three hadm (by exact_mod_cast hh)]
  simp only [goldsteinFc, goldsteinGc, radialMathieuMc]
  set φ := goldsteinPhase m z h
  have he : Complex.exp (I * φ) * (Complex.cos φ - I * Complex.sin φ) = 1 := by
    have hc : Complex.cos φ - I * Complex.sin φ = Complex.exp (-φ * I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hc, ← Complex.exp_add]
    ring_nf
    simp
  rw [div_mul_eq_mul_div, eq_div_iff hP]
  linear_combination (-(modMathieuM 1 (m : ℂ) z h + I * modMathieuM 2 (m : ℂ) z h) *
    (π * (h : ℂ) * Complex.cosh z) ^ (1 / 2 : ℂ)) * he -
    (modMathieuM 2 (m : ℂ) z h * (π * (h : ℂ) * Complex.cosh z) ^ (1 / 2 : ℂ) *
      Complex.exp (I * φ) * Complex.sin φ) * I_sq

/-- **Goldstein's representation** (DLMF 28.26.2), `h ≠ 0`, `cosh z ≠ 0`:
`i Ms^{(3)}_{m+1}(z, h) = e^{iφ} (πh cosh z)^{-1/2} (Fs_m(z, h) - i Gs_m(z, h))`. -/
@[dlmf 28.26.E2]
theorem radialMathieuMs_three_eq_goldstein (m : ℕ) {h : ℝ} (hh : h ≠ 0) {z : ℂ}
    (hz : Complex.cosh z ≠ 0) :
    I * radialMathieuMs 3 (m + 1) z h = Complex.exp (I * goldsteinPhase m z h) /
      (π * h * Complex.cosh z) ^ (1 / 2 : ℂ) * (goldsteinFs m z h - I * goldsteinGs m z h) := by
  have hP : (π * (h : ℂ) * Complex.cosh z) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h' => hz (by
      have := h'.1
      simp only [mul_eq_zero, ofReal_eq_zero, Real.pi_ne_zero, hh, false_or] at this
      exact this)
  have hadm : ModMathieuAdmissible (-((m + 1 : ℕ) : ℂ)) (h : ℂ) :=
    Or.inr ⟨⟨-((m + 1 : ℕ) : ℤ), by push_cast; ring⟩, by rw [← ofReal_pow]; exact ofReal_im _⟩
  rw [radialMathieuMs, modMathieuM_three hadm (by exact_mod_cast hh)]
  simp only [goldsteinFs, goldsteinGs, radialMathieuMs]
  set φ := goldsteinPhase m z h
  set P := (π * (h : ℂ) * Complex.cosh z) ^ (1 / 2 : ℂ)
  have he : Complex.exp (I * φ) * (Complex.cos φ - I * Complex.sin φ) = 1 := by
    have hc : Complex.cos φ - I * Complex.sin φ = Complex.exp (-φ * I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hc, ← Complex.exp_add]
    ring_nf
    simp
  set X1 := (-1 : ℂ) ^ (m + 1) * modMathieuM 1 (-((m + 1 : ℕ) : ℂ)) z h
  set X2 := (-1 : ℂ) ^ (m + 1) * modMathieuM 2 (-((m + 1 : ℕ) : ℂ)) z h
  rw [div_mul_eq_mul_div, eq_div_iff hP]
  linear_combination (-(I * X1 - X2) * P) * he +
    (modMathieuM 1 (-((m + 1 : ℕ) : ℂ)) z h * P * Complex.exp (I * φ) * Complex.sin φ *
      (-1) ^ m - modMathieuM 2 (-((m + 1 : ℕ) : ℂ)) z h * P * (-1) ^ m) * I_sq

/-- **Goldstein's expansion of `Fc_m`** (DLMF 28.26.4): as `h → +∞` with fixed `m` and fixed
`z`, `Re z > 0`, `Fc_m(z, h) = 1 + s/(8h cosh² z) + … + O(h⁻⁴)`, `s = 2m + 1`. Stated for
`|Im z| < π/2`, where the principal branches of `(πh cosh z)^{1/2}` and `arctan(sinh z)` are the
continuations from the real axis. -/
@[dlmf 28.26.E4]
theorem goldsteinFc_isBigO (m : ℕ) {z : ℂ} (hz : 0 < z.re) (hz' : |z.im| < π / 2) :
    (fun h : ℝ => goldsteinFc m z h - goldsteinFcApprox m z h) =O[atTop]
      (fun h : ℝ => h ^ (-4 : ℤ)) := by
  sorry

/-- **Goldstein's expansion of `Gc_m`** (DLMF 28.26.5), hypotheses as for 28.26.4:
`Gc_m(z, h) = (sinh z / cosh² z)((s²+3)/(2⁵h) + …) + O(h⁻⁴)`. -/
@[dlmf 28.26.E5]
theorem goldsteinGc_isBigO (m : ℕ) {z : ℂ} (hz : 0 < z.re) (hz' : |z.im| < π / 2) :
    (fun h : ℝ => goldsteinGc m z h - goldsteinGcApprox m z h) =O[atTop]
      (fun h : ℝ => h ^ (-4 : ℤ)) := by
  sorry

/-- **Goldstein's expansions of `Fs_m`, `Gs_m`** (DLMF §28.26(i): "also given by the
right-hand sides of 28.26.4 and 28.26.5"), hypotheses as for 28.26.4. -/
@[dlmf 28.26.i]
theorem goldsteinFs_Gs_isBigO (m : ℕ) {z : ℂ} (hz : 0 < z.re) (hz' : |z.im| < π / 2) :
    (fun h : ℝ => goldsteinFs m z h - goldsteinFcApprox m z h) =O[atTop]
        (fun h : ℝ => h ^ (-4 : ℤ)) ∧
      (fun h : ℝ => goldsteinGs m z h - goldsteinGcApprox m z h) =O[atTop]
        (fun h : ℝ => h ^ (-4 : ℤ)) := by
  sorry

end DLMF.Mathieu
