/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Bessel.Basic.Definitions
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Coulomb.RhoEtaEquation
import DLMF.Bessel.RegularizedSeries
import DLMF.Bessel.Asymptotics
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import Mathlib.Analysis.SpecialFunctions.Stirling
import DLMF.Coulomb.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Coulomb.RhoEtaSmallRho
import DLMF.Bessel.Elementary
import DLMF.Coulomb.RhoEtaAsymptotics
import DLMF.Coulomb.RhoEtaRate

/-!
# Coulomb functions: limiting forms

This file proves the limiting forms of `F_ℓ(η,ρ)`, `G_ℓ(η,ρ)`, `H^±_ℓ(η,ρ)` and of `C_ℓ(η)`,
`σ_ℓ(η)` for small `|η|`, for large `ℓ` (DLMF §33.5), as `ρ → ∞` and as `η → ±∞` with `ηρ`
fixed (DLMF §33.10). The forms for small `ρ` and at `η = 0` live in
`DLMF.Coulomb.RhoEtaSmallRho`.

## Main results

* `phaseShift_zero_isEquivalent`: `σ_0(η) ∼ -γη` as `η → 0` (DLMF 33.5.7).
* `coulomb_isEquivalent_large_ell`, `coulombC_isEquivalent_large_ell`: large `ℓ`
  (DLMF 33.5.8–33.5.9).
* `tendsto_coulombHMinus_sub_exp`: `H^-_ℓ(η,ρ) - e^{-iθ_ℓ(η,ρ)} → 0` as `ρ → ∞` (DLMF 33.10.2).
* `coulomb_isEquivalent_eta_atTop`, `coulomb_zero_isEquivalent_eta_atTop`,
  `coulomb_zero_deriv_isEquivalent_eta_atTop`, `phaseShift_coulombC_eta_atTop`: `η → +∞`
  (DLMF 33.10.3–33.10.6).
* `coulomb_eta_atBot`, `coulomb_zero_eta_atBot`, `coulomb_zero_deriv_eta_atBot`,
  `phaseShift_coulombC_eta_atBot`: `η → -∞` (DLMF 33.10.7–33.10.10).
* `coulomb_eta_atBot'`, `coulomb_zero_eta_atBot'`: 33.10.7 with error `o(1)` and 33.10.8 with
  error `o(|η|^{-1/2})`, stronger than the printed `o(|η|^{1/4})` and `o(|η|^{-1/4})`.

## Implementation notes

The large-`ρ` limits 33.10.1–33.10.2 for `F_ℓ`, `G_ℓ` and `H^+_ℓ` are
`tendsto_coulombF_sub_sin_and_coulombG_sub_cos` and `tendsto_coulombHPlus_sub_exp` in
`DLMF.Coulomb.Irregular`.

`∼` is `Asymptotics.IsEquivalent`. In §33.10 the limit `η → ±∞` with `ηρ = c` fixed is the limit
of the function `η ↦ X(η, c/η)` along `atTop` (`atBot`); derivatives are in `ρ`, evaluated at
`ρ = c/η`. The phase shift in 33.5.7, 33.10.6 and 33.10.10 is DLMF's continuous branch
`phaseShift`; the principal-branch `coulombSigma` does not satisfy 33.10.6 or 33.10.10.
Bessel functions are Mathlib's `Complex.besselJ` and the project's `DLMF.Bessel.besselY`,
`besselI`, `besselK`; the spherical `j_ℓ` is `DLMF.Bessel.sphericalJ`, and the spherical `y_ℓ` is
written out by DLMF 10.47.3, `y_ℓ(ρ) = (π/(2ρ))^{1/2} Y_{ℓ+1/2}(ρ)`.
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel

/-! ### §33.5(iii) Small `|η|` -/

/-- `0 ≤ x - arctan x ≤ x³/3` for `x ≥ 0`. -/
private lemma sub_arctan_nonneg_and_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have hg : Monotone (fun x : ℝ => x - Real.arctan x) := by
    refine monotone_of_deriv_nonneg ((differentiable_id).sub Real.differentiable_arctan) ?_
    intro t
    have : HasDerivAt (fun x : ℝ => x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [this.deriv]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    rw [sub_nonneg, div_le_one h1]; nlinarith [sq_nonneg t]
  have hh : Monotone (fun x : ℝ => x ^ 3 / 3 - x + Real.arctan x) := by
    refine monotone_of_deriv_nonneg (((differentiable_pow 3).div_const 3).sub differentiable_id
      |>.add Real.differentiable_arctan) ?_
    intro t
    have : HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x + Real.arctan x)
        ((3 : ℕ) * t ^ (3 - 1) / 3 - 1 + 1 / (1 + t ^ 2)) t :=
      (((hasDerivAt_pow 3 t).div_const 3).sub (hasDerivAt_id t)).add (Real.hasDerivAt_arctan t)
    rw [this.deriv]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have : ((3 : ℕ) * t ^ (3 - 1) / 3 - 1 + 1 / (1 + t ^ 2) : ℝ) = t ^ 4 / (1 + t ^ 2) := by
      field_simp; ring
    rw [this]; positivity
  constructor
  · have := hg hx; simpa using this
  · have := hh hx; simp at this; linarith

/-- `|x - arctan x| ≤ |x|³/3`. -/
private lemma abs_sub_arctan_le_abs_pow_three_div_three (x : ℝ) : |x -
    Real.arctan x| ≤ |x| ^ 3 / 3 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := sub_arctan_nonneg_and_le hx
    rw [abs_of_nonneg h1, abs_of_nonneg hx]; exact h2
  · obtain ⟨h1, h2⟩ := sub_arctan_nonneg_and_le (neg_nonneg.mpr hx)
    rw [Real.arctan_neg] at h1 h2
    rw [abs_of_nonpos hx, ← abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- The Weierstrass series in `phaseShift` is `O(|η|³)`. -/
private lemma abs_tsum_div_sub_arctan_le (η : ℝ) :
    |∑' n : ℕ, (η / (n + 1) - Real.arctan (η / (n + 1)))| ≤
      |η| ^ 3 / 3 * ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 3) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).congr
      fun n => by push_cast; rfl
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_div_succ_sub_arctan η).norm).trans ?_
  refine (summable_div_succ_sub_arctan η).norm.tsum_le_tsum (fun n => ?_) (hs.mul_left _)
  rw [Real.norm_eq_abs]
  refine (abs_sub_arctan_le_abs_pow_three_div_three _).trans_eq ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  field_simp

/-- **DLMF 33.5.7**: `σ_0(η) ∼ -γη` as `η → 0` (continuous branch). -/
@[dlmf 33.5.E7]
theorem phaseShift_zero_isEquivalent :
    phaseShift 0 ~[𝓝[≠] 0] (fun η => -Real.eulerMascheroniConstant * η) := by
  have hγ : Real.eulerMascheroniConstant ≠ 0 :=
    (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant).ne'
  set C := ∑' n : ℕ, (1 / ((n : ℝ) + 1) ^ 3)
  have hO : (fun η => phaseShift 0 η - -Real.eulerMascheroniConstant * η)
      =O[𝓝[≠] 0] (fun η : ℝ => η ^ 3) := by
    refine IsBigO.of_bound (1 / 3 * C) (Eventually.of_forall fun η => ?_)
    simp only [phaseShift, Finset.range_zero, Finset.sum_empty, add_zero,
      add_sub_cancel_left, Real.norm_eq_abs, abs_pow]
    refine (abs_tsum_div_sub_arctan_le η).trans_eq ?_
    ring
  refine hO.trans_isLittleO ?_
  have h3 : (fun η : ℝ => η ^ 3) =o[𝓝 0] (fun η : ℝ => η ^ 1) := isLittleO_pow_pow (by norm_num)
  simpa using (h3.mono nhdsWithin_le_nhds).const_mul_right (neg_ne_zero.mpr hγ)

/-! ### §33.5(iv) Large `ℓ` -/

section Pochhammer
open DLMF.Hypergeometric

/-- `(a)_n = ∏_{j<n} (a + j)`. -/
private lemma pochhammer_eq_prod_range (a : ℂ) (n : ℕ) : pochhammer a n = ∏ j ∈
    Finset.range n, (a + j) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih => rw [pochhammer_succ, ih, Finset.prod_range_succ]

/-- The terms of `M(ℓ+1-iη, 2ℓ+2, z)` as products of ratios. -/
private lemma kummerM_term_eq_prod_ratio (ℓ n : ℕ) (η : ℝ) (z : ℂ) :
    pochhammer ((ℓ : ℂ) + 1 - I * η) n / (pochhammer (2 * ℓ + 2) n * n !) * z ^ n =
      (∏ j ∈ Finset.range n, (((ℓ : ℂ) + 1 - I * η + j) / (2 * ℓ + 2 + j))) * (z ^ n / n !) := by
  have hb : ∀ j ∈ Finset.range n, (2 * (ℓ : ℂ) + 2 + j) ≠ 0 := fun j _ => by
    have : (0 : ℝ) < 2 * ℓ + 2 + j := by positivity
    exact_mod_cast this.ne'
  rw [Finset.prod_div_distrib, pochhammer_eq_prod_range, pochhammer_eq_prod_range]
  have : ∏ j ∈ Finset.range n, (2 * (ℓ : ℂ) + 2 + j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hb
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- `M(ℓ+1-iη, 2ℓ+2, 2iρ) → e^{iρ}` as `ℓ → ∞` (Tannery's theorem). -/
private lemma tendsto_kummerM_coulomb_atTop_ell (η ρ : ℝ) :
    Tendsto (fun ℓ : ℕ => kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ρ)) atTop
      (𝓝 (exp (I * ρ))) := by
  have hexp : exp (I * ρ) = ∑' n : ℕ, (I * ρ) ^ n / n ! := by
    simpa [exp_eq_exp_ℂ] using (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (I * ρ))
  rw [hexp]
  unfold kummerM
  simp_rw [kummerM_term_eq_prod_ratio]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖(2 * I * ρ : ℂ)‖ ^ n / n !)
    (Real.summable_pow_div_factorial _) (fun n => ?_) ?_
  · have hj : ∀ j ∈ Finset.range n, Tendsto (fun ℓ : ℕ => ((ℓ : ℂ) + 1 - I * η + j) /
        (2 * ℓ + 2 + j)) atTop (𝓝 (1 / 2)) := by
      intro j _
      have hinv : Tendsto (fun ℓ : ℕ => (((2 * (2 * ℓ + 2 + j) : ℝ) : ℂ))⁻¹) atTop (𝓝 0) := by
        have : Tendsto (fun ℓ : ℕ => (2 * (2 * (ℓ : ℝ) + 2 + j))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
            (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
              (by norm_num))) |>.const_mul_atTop (by norm_num))
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        rw [ofReal_zero] at h2
        exact h2.congr fun ℓ => by simp
      have := (hinv.const_mul ((j : ℂ) - 2 * I * η)).const_add (1 / 2 : ℂ)
      rw [mul_zero, add_zero] at this
      refine this.congr fun ℓ => ?_
      have : (2 * (ℓ : ℂ) + 2 + j) ≠ 0 := by
        have : (0 : ℝ) < 2 * ℓ + 2 + j := by positivity
        exact_mod_cast this.ne'
      rw [show ((2 * (2 * (ℓ : ℝ) + 2 + j) : ℝ) : ℂ) = 2 * (2 * (ℓ : ℂ) + 2 + j) by
        push_cast; ring]
      set D : ℂ := 2 * (ℓ : ℂ) + 2 + j with hD
      rw [show (ℓ : ℂ) + 1 - I * η + j = (D + (j - 2 * I * η)) / 2 by rw [hD]; ring, mul_inv,
        div_div]
      field_simp
    have hp := (tendsto_finsetProd _ hj).mul_const ((2 * I * ρ : ℂ) ^ n / n !)
    rw [Finset.prod_const, Finset.card_range] at hp
    convert hp using 2
    rw [show (2 * I * ρ : ℂ) = 2 * (I * ρ) by ring, mul_pow, div_pow, one_pow]
    have : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
    rw [mul_pow, mul_pow]; ring
  · filter_upwards [eventually_ge_atTop (Nat.ceil (η ^ 2))] with ℓ hℓ n
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hle : ‖∏ j ∈ Finset.range n, (((ℓ : ℂ) + 1 - I * η + j) / (2 * ℓ + 2 + j))‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      have hpos : (0 : ℝ) < 2 * ℓ + 2 + j := by positivity
      rw [norm_div, div_le_one (by
        rw [show (2 * (ℓ : ℂ) + 2 + j) = ((2 * ℓ + 2 + j : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real]; simp; positivity)]
      rw [show (2 * (ℓ : ℂ) + 2 + j) = ((2 * ℓ + 2 + j : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hpos.le,
        show ((ℓ : ℂ) + 1 - I * η + j) = ((ℓ + 1 + j : ℝ) : ℂ) + (-η : ℝ) * I by push_cast; ring,
        norm_add_mul_I]
      have hη : η ^ 2 ≤ ℓ := (Nat.le_ceil _).trans (by exact_mod_cast hℓ)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
    calc _ ≤ 1 * (‖(2 * I * ρ : ℂ)‖ ^ n / n !) := by
          apply mul_le_mul hle le_rfl (by positivity) zero_le_one
      _ = _ := one_mul _

/-- `F_ℓ(η,ρ)/(C_ℓ(η) ρ^{ℓ+1}) → 1` as `ℓ → ∞`. -/
private lemma tendsto_coulombF_div_coulombC_mul_pow (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ℓ : ℕ => coulombF ℓ η ρ / (coulombC ℓ η * ρ ^ (ℓ + 1))) atTop (𝓝 1) := by
  have h := ((Complex.continuous_re.tendsto _).comp
    ((tendsto_kummerM_coulomb_atTop_ell η ρ).const_mul (exp (-I * ρ))))
  rw [Function.comp_def, ← Complex.exp_add, show -I * (ρ : ℂ) + I * ρ = 0 by ring,
    Complex.exp_zero, one_re] at h
  refine h.congr fun ℓ => ?_
  have hc : coulombC ℓ η * ρ ^ (ℓ + 1) ≠ 0 := (mul_pos (coulombC_pos ℓ η) (by positivity)).ne'
  rw [eq_div_iff hc]
  have h1 := ofReal_coulombF ℓ η ρ
  rw [coulombWave] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h2
  rw [h2, show (coulombC ℓ η : ℂ) * ((ρ : ℂ) ^ (ℓ + 1) * exp (-I * ρ) *
      kummerM (↑ℓ + 1 - I * ↑η) (2 * ↑ℓ + 2) (2 * I * ↑ρ)) =
      ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ) *
        (exp (-I * ρ) * kummerM (↑ℓ + 1 - I * ↑η) (2 * ↑ℓ + 2) (2 * I * ↑ρ)) by
      push_cast; ring, re_ofReal_mul]
  ring

/-- If `ε_n → 0` and `g_{n+1} = 1 + ε_n g_n`, then `g_n → 1`. -/
private lemma tendsto_one_of_eq_one_add_mul {g ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ n, g (n + 1) = 1 + ε n * g n) : Tendsto g atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hε.eventually (Metric.ball_mem_nhds 0
    (by norm_num : (0 : ℝ) < 1 / 2)))
  set B := max |g N| 2
  have hB : ∀ n, N ≤ n → |g n| ≤ B := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      have he : |ε n| < 1 / 2 := by simpa [Real.dist_eq] using hN n hn
      rw [hg n]
      calc |1 + ε n * g n| ≤ 1 + |ε n| * |g n| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_mul]
        _ ≤ 1 + 1 / 2 * B := by gcongr
        _ ≤ B := by have := le_max_right |g N| 2; linarith
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖g n‖) :=
    ⟨B, eventually_map.mpr (eventually_atTop.mpr ⟨N, fun n hn => hB n hn⟩)⟩
  have := (hε.zero_mul_isBoundedUnder_le hbd).const_add 1
  rw [add_zero] at this
  rw [← tendsto_add_atTop_iff_nat 1]
  exact this.congr fun n => (hg n).symm

end Pochhammer
/-- **DLMF 33.5.8**: as `ℓ → ∞` with `η` and `ρ > 0` fixed, `F_ℓ(η,ρ) ∼ C_ℓ(η) ρ^{ℓ+1}` and
`G_ℓ(η,ρ) ∼ ρ^{-ℓ}/((2ℓ+1) C_ℓ(η))`. -/
@[dlmf 33.5.E8]
theorem coulomb_isEquivalent_large_ell (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun ℓ : ℕ => coulombF ℓ η ρ) ~[atTop] (fun ℓ => coulombC ℓ η * ρ ^ (ℓ + 1)) ∧
      (fun ℓ : ℕ => coulombG ℓ η ρ) ~[atTop]
        (fun ℓ => (ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η)) := by
  have hq := tendsto_coulombF_div_coulombC_mul_pow η hρ
  refine ⟨isEquivalent_of_tendsto_one hq, ?_⟩
  set q : ℕ → ℝ := fun ℓ => coulombF ℓ η ρ / (coulombC ℓ η * ρ ^ (ℓ + 1)) with hqdef
  set R : ℕ → ℝ := fun ℓ => recurrenceR (ℓ + 1) η with hRdef
  set g : ℕ → ℝ := fun ℓ => R ℓ * coulombF ℓ η ρ * coulombG (ℓ + 1) η ρ with hgdef
  have hRpos : ∀ ℓ, 0 < R ℓ := fun ℓ => recurrenceR_succ_pos ℓ η
  have hR : ∀ ℓ, R ℓ * ((ℓ + 1) / Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2)) = 1 := fun ℓ => by
    simp only [hRdef]
    rw [recurrenceR_succ]
    have : 0 < Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hRC : ∀ ℓ, R ℓ * coulombC ℓ η = (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * coulombC (ℓ + 1) η :=
    fun ℓ => by
      simp only [hRdef]; rw [recurrenceR_eq_coulombC_div]
      field_simp [(coulombC_pos ℓ η).ne']
  have hF : ∀ ℓ, coulombF ℓ η ρ = q ℓ * (coulombC ℓ η * ρ ^ (ℓ + 1)) := fun ℓ => by
    simp only [hqdef]
    rw [div_mul_cancel₀ _ (mul_pos (coulombC_pos ℓ η) (pow_pos hρ (ℓ + 1))).ne']
  have hcross : ∀ ℓ, g ℓ = 1 + R ℓ * coulombF (ℓ + 1) η ρ * coulombG ℓ η ρ := fun ℓ => by
    have h := coulombF_mul_coulombG_sub ℓ η hρ
    have := hR ℓ
    rw [← h] at this
    simp only [hgdef]
    linear_combination this
  -- `R ℓ → 1`
  have hRt : Tendsto R atTop (𝓝 1) := by
    have h1 : Tendsto (fun ℓ : ℕ => η ^ 2 / ((ℓ + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have := ((Real.continuous_sqrt.tendsto _).comp (h1.const_add 1))
    rw [add_zero, Real.sqrt_one] at this
    exact this.congr fun ℓ => rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set ε : ℕ → ℝ := fun ℓ => R (ℓ + 1) ^ 2 * q (ℓ + 2) * ρ ^ 2 /
    (q ℓ * ((2 * ℓ + 3) * (2 * ℓ + 5))) with hεdef
  have hCl : ∀ ℓ, coulombC (ℓ + 1) η = R ℓ * coulombC ℓ η / (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) :=
    fun ℓ => by rw [hRC]; field_simp
  have hrec : ∀ n, g (n + N + 1) = 1 + ε (n + N) * g (n + N) := by
    intro n
    set ℓ := n + N
    have hqℓ : 0 < q ℓ := hN ℓ (by omega)
    have h1 := hcross (ℓ + 1)
    have hG : coulombG (ℓ + 1) η ρ = g ℓ / (R ℓ * coulombF ℓ η ρ) := by
      have : R ℓ * coulombF ℓ η ρ ≠ 0 := by
        rw [hF]; have := hRpos ℓ; have := coulombC_pos ℓ η; positivity
      rw [eq_div_iff this]; simp only [hgdef]; ring
    rw [h1, hG, hF (ℓ + 1 + 1), hF ℓ, hCl (ℓ + 1), hCl ℓ]
    simp only [hεdef]
    have := hRpos ℓ; have := coulombC_pos ℓ η; have := hRpos (ℓ + 1)
    push_cast
    field_simp
    ring
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have hinv : Tendsto (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 3) * (2 * ℓ + 5))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      refine Tendsto.atTop_mul_atTop₀ ?_ ?_ <;>
        exact tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h := ((((hRt.comp (tendsto_add_atTop_nat 1)).pow 2).mul
      (hq.comp (tendsto_add_atTop_nat 2))).mul_const (ρ ^ 2)).div hq one_ne_zero |>.mul hinv
    rw [mul_zero] at h
    refine h.congr fun ℓ => ?_
    simp only [hεdef, Function.comp_apply, Pi.div_apply, div_eq_mul_inv, mul_inv]
    ring
  have hgt : Tendsto g atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact tendsto_one_of_eq_one_add_mul ((tendsto_add_atTop_iff_nat N).mpr hεt) fun n => by
      rw [show n + 1 + N = n + N + 1 by ring]; exact hrec n
  refine isEquivalent_of_tendsto_one ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have := hgt.div hq one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop N] with ℓ hℓ
  have hqℓ : 0 < q ℓ := hN ℓ hℓ
  have hG : coulombG (ℓ + 1) η ρ = g ℓ / (R ℓ * coulombF ℓ η ρ) := by
    have : R ℓ * coulombF ℓ η ρ ≠ 0 := by
      rw [hF]; have := hRpos ℓ; have := coulombC_pos ℓ η; positivity
    rw [eq_div_iff this]; simp only [hgdef]; ring
  simp only [Pi.div_apply]
  rw [hG, hF, hCl ℓ]
  have := hRpos ℓ; have := coulombC_pos ℓ η
  push_cast
  field_simp

/-- Asymptotic equivalence of positive functions from their squares. -/
private lemma isEquivalent_of_tendsto_sq_div_sq {α : Type*} {l : Filter α} {u v : α → ℝ}
    (hu : ∀ᶠ x in l, 0 < u x) (hv : ∀ᶠ x in l, 0 < v x)
    (h : Tendsto (fun x => u x ^ 2 / v x ^ 2) l (𝓝 1)) : u ~[l] v := by
  refine isEquivalent_of_tendsto_one ?_
  have := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at this
  refine this.congr' ?_
  filter_upwards [hu, hv] with x hux hvx
  simp only [Function.comp_apply, Pi.div_apply, ← div_pow]
  exact Real.sqrt_sq (div_pos hux hvx).le

/-- Euler's product for `sinh(πη)/(πη)`. -/
private lemma tendsto_prod_one_add_sq_div_sq_sinh {η : ℝ} (hη : η ≠ 0) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1 + η ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (Real.sinh (π * η) / (π * η))) := by
  have h := (Complex.tendsto_euler_sin_prod (I * η)).div_const (π * (I * η))
  have hne : (π : ℂ) * (I * η) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (mul_ne_zero I_ne_zero (by exact_mod_cast hη))
  have h2 : Tendsto (fun n : ℕ => ((∏ j ∈ Finset.range n, (1 + η ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 ((Real.sinh (π * η) / (π * η) : ℝ) : ℂ)) := by
    convert h using 1
    · funext n
      rw [mul_comm, mul_div_assoc, div_self hne, mul_one]
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow, I_sq]; ring
    · rw [show (π : ℂ) * (I * η) = ((π * η : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I,
        ← Complex.ofReal_sinh]
      have : ((π * η : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero Real.pi_ne_zero hη
      push_cast
      field_simp
  have := (Complex.continuous_re.tendsto _).comp h2
  simp only [Function.comp_def, Complex.ofReal_re] at this
  exact this

/-- `∏_{k=1}^ℓ (η²+k²) = (ℓ!)² ∏_{k=1}^ℓ (1 + η²/k²)`. -/
private lemma prod_Icc_sq_add_sq_eq_factorial_sq_mul (η : ℝ) (ℓ : ℕ) :
    ∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2) =
      (ℓ ! : ℝ) ^ 2 * ∏ j ∈ Finset.range ℓ, (1 + η ^ 2 / ((j : ℝ) + 1) ^ 2) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ, Nat.factorial_succ]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `|Γ(ℓ+1+iη)|/ℓ! → 1` as `ℓ → ∞` (squared form). -/
private lemma tendsto_norm_Gamma_div_factorial_sq (η : ℝ) :
    Tendsto (fun ℓ : ℕ => (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ / ℓ !) ^ 2) atTop (𝓝 1) := by
  have hrw : ∀ ℓ : ℕ, (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ / ℓ !) ^ 2 =
      ‖Gamma (1 + I * η)‖ ^ 2 * ∏ j ∈ Finset.range ℓ, (1 + η ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    intro ℓ
    have hf : (ℓ ! : ℝ) ≠ 0 := by positivity
    rw [div_pow, norm_Gamma_nat_add_one_add_I_mul_sq, prod_Icc_sq_add_sq_eq_factorial_sq_mul]
    field_simp
  simp_rw [hrw]
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  have := (tendsto_prod_one_add_sq_div_sq_sinh hη).const_mul (‖Gamma (1 + I * η)‖ ^ 2)
  rw [norm_Gamma_one_add_I_mul_sq η hη] at this ⊢
  convert this using 2
  have hs : Real.sinh (π * η) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hη
  have hx : π * η ≠ 0 := mul_ne_zero Real.pi_ne_zero hη
  field_simp

/-- `C_ℓ(η) = e^{-πη/2}/(2ℓ+1)!! · |Γ(ℓ+1+iη)|/ℓ!`. -/
private lemma coulombC_eq_doubleFactorial_norm_Gamma (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η = Real.exp (-π * η / 2) / (2 * ℓ + 1)‼ *
      (‖Gamma ((ℓ : ℂ) + 1 + I * η)‖ / ℓ !) := by
  rw [coulombC, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  have h1 : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2 : (ℓ ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The ratio in DLMF 33.5.9 in terms of Stirling's sequence. -/
private lemma doubleFactorial_ratio_eq_stirlingSeq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.sqrt 2 * (2 * (ℓ : ℝ)) ^ (ℓ + 1) / ((2 * ℓ + 1)‼ * Real.exp ℓ) =
      Stirling.stirlingSeq ℓ / Stirling.stirlingSeq (2 * ℓ) * (2 * ℓ / (2 * ℓ + 1)) := by
  have h1 : ((2 * ℓ + 1)‼ : ℝ) = (2 * ℓ + 1) * (2 * ℓ)! / (2 ^ ℓ * ℓ !) := by
    have := Nat.factorial_eq_mul_doubleFactorial (2 * ℓ)
    rw [Nat.doubleFactorial_two_mul, Nat.factorial_succ] at this
    have h2 : (2 ^ ℓ * ℓ ! : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h2]
    exact_mod_cast this.symm
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hs : Real.sqrt (2 * ((2 * ℓ : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * ℓ) := by
    rw [← Real.sqrt_mul (by norm_num)]; push_cast; ring_nf
  have ha : 0 < Real.sqrt (2 * ℓ) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [Stirling.stirlingSeq, h1, hs, div_pow, Real.exp_one_pow]
  have hf1 : (ℓ ! : ℝ) ≠ 0 := by positivity
  have hf2 : ((2 * ℓ)! : ℝ) ≠ 0 := by positivity
  have he : Real.exp ℓ ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp ((2 * ℓ : ℕ) : ℝ) = Real.exp ℓ ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [he2]
  push_cast
  field_simp
  ring

/-- **DLMF 33.5.9**: `C_ℓ(η) ∼ e^{-πη/2}/(2ℓ+1)!! ∼ e^{-πη/2} e^ℓ/(√2 (2ℓ)^{ℓ+1})` as
`ℓ → ∞`. -/
@[dlmf 33.5.E9]
theorem coulombC_isEquivalent_large_ell (η : ℝ) :
    (fun ℓ : ℕ => coulombC ℓ η) ~[atTop] (fun ℓ => Real.exp (-π * η / 2) / (2 * ℓ + 1)‼) ∧
      (fun ℓ : ℕ => Real.exp (-π * η / 2) / ((2 * ℓ + 1)‼ : ℝ)) ~[atTop]
        (fun ℓ => Real.exp (-π * η / 2) *
          (Real.exp ℓ / (Real.sqrt 2 * (2 * (ℓ : ℝ)) ^ (ℓ + 1)))) := by
  constructor
  · refine isEquivalent_of_tendsto_sq_div_sq (Eventually.of_forall fun ℓ => coulombC_pos ℓ η)
      (Eventually.of_forall fun ℓ => by positivity) ?_
    refine (tendsto_norm_Gamma_div_factorial_sq η).congr fun ℓ => ?_
    rw [coulombC_eq_doubleFactorial_norm_Gamma, mul_pow]
    have : (Real.exp (-π * η / 2) / ((2 * ℓ + 1)‼ : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp
  · refine isEquivalent_of_tendsto_one ?_
    have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hs2 := hs.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have hq : Tendsto (fun ℓ : ℕ => 2 * (ℓ : ℝ) / (2 * ℓ + 1)) atTop (𝓝 1) := by
      have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 / 2 : ℝ)
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
      field_simp
    have hπ : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have := (hs.div hs2 hπ).mul hq
    rw [div_self hπ, one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    simp only [Pi.div_apply, Function.comp_apply, id]
    rw [← doubleFactorial_ratio_eq_stirlingSeq hℓ]
    have he := Real.exp_pos (-π * η / 2)
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have : (0 : ℝ) < (2 * ℓ : ℝ) := by linarith
    have h2 : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := by positivity
    field_simp

/-! ### The phase shift and `C_0` for large `|η|` (via Binet's formula) -/

section Binet
open DLMF.Gamma

/-- `1 + iη` lies in the slit plane. -/
private lemma one_add_I_mul_mem_slitPlane (η : ℝ) : (1 + I * η : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (by simp))

/-- `η ↦ Im` of Binet's exponent at `1 + iη` is continuous. -/
private lemma continuous_im_binetExponent_one_add_I_mul :
    Continuous (fun η : ℝ => (binetExponent (1 + I * η)).im) := by
  refine continuous_im.comp ?_
  rw [continuous_iff_continuousAt]
  intro η
  have h := (differentiableOn_binetExponent.differentiableAt
    (isOpen_slitPlane.mem_nhds (one_add_I_mul_mem_slitPlane η))).continuousAt
  exact ContinuousAt.comp (g := binetExponent) h
    ((by fun_prop : Continuous fun η : ℝ => (1 + I * η : ℂ)).continuousAt)

/-- Binet's exponent is real at `1`. -/
private lemma im_binetExponent_one : (binetExponent (1 + I * ((0 : ℝ) : ℂ))).im = 0 := by
  have := binetExponent_ofReal (x := 1) one_pos
  simp only [ofReal_zero, mul_zero, add_zero]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, this, ofReal_im]

/-- The continuous-branch phase shift `σ_0(η)` is the imaginary part of Binet's Stirling
exponent at `1 + iη`. -/
private lemma phaseShift_zero_eq_im_binetExponent (η : ℝ) :
    phaseShift 0 η = (binetExponent (1 + I * η)).im := by
  obtain ⟨hspec, h0, hc⟩ := phaseShift_spec 0
  set f : ℝ → ℝ := fun η => phaseShift 0 η - (binetExponent (1 + I * η)).im with hf
  have hmaps : MapsTo f univ (AddSubgroup.zmultiples (2 * π) : Set ℝ) := by
    intro t _
    have hs := hspec t
    simp only [Nat.cast_zero, zero_add] at hs
    rw [Gamma_eq_exp_binetExponent (one_add_I_mul_mem_slitPlane t)] at hs
    set B := binetExponent (1 + I * t)
    have hB : exp B = (Real.exp B.re : ℂ) * exp (I * B.im) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext <;> simp
    rw [Complex.norm_exp, hB] at hs
    have hne : (Real.exp B.re : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have he := mul_left_cancel₀ hne hs
    have h1 : exp (I * (phaseShift 0 t : ℂ) - I * B.im) = 1 := by
      rw [Complex.exp_sub, ← he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp only [hf, zsmul_eq_mul]
    linarith
  have hcont : Continuous f := hc.sub continuous_im_binetExponent_one_add_I_mul
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * π) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π))))
  have := (isPreconnected_univ (α := ℝ)).constant_of_mapsTo hdisc hcont.continuousOn hmaps
    (mem_univ η) (mem_univ 0)
  have hf0 : f 0 = 0 := by simp only [hf, h0, im_binetExponent_one, sub_zero]
  rw [hf0] at this
  simp only [hf] at this
  linarith

/-- The imaginary part of Binet's exponent at `1 + iη`. -/
private lemma im_binetExponent_one_add_I_mul (η : ℝ) :
    (binetExponent (1 + I * η)).im = arg (1 + I * η) / 2 + η * Real.log ‖1 + I * (η : ℂ)‖ - η +
      (binetMu (1 + I * η)).im := by
  have h2 : (log (2 * π : ℂ)).im = 0 := by
    rw [log_im, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_nonneg (by positivity)]
  simp only [binetExponent, add_im, sub_im, mul_im, h2, log_re, log_im]
  simp
  ring

/-- `ph(1 + iη) = arctan η`. -/
private lemma arg_one_add_I_mul (η : ℝ) : arg (1 + I * η) = Real.arctan η := by
  have hre : 0 < (1 + I * (η : ℂ)).re := by simp
  have habs := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at habs
  have ht : Real.tan (arg (1 + I * η)) = η := by rw [tan_arg]; simp
  calc arg (1 + I * η) = Real.arctan (Real.tan (arg (1 + I * η))) :=
        (Real.arctan_tan habs.1 habs.2).symm
    _ = Real.arctan η := by rw [ht]

/-- `|1 + iη| = √(1 + η²)`. -/
private lemma norm_one_add_I_mul (η : ℝ) : ‖1 + I * (η : ℂ)‖ = Real.sqrt (1 + η ^ 2) := by
  rw [show (1 + I * η : ℂ) = ((1 : ℝ) : ℂ) + η * I by push_cast; ring, norm_add_mul_I]
  norm_num

/-- Stieltjes' bound at `1 + iη`. -/
private lemma norm_binetMu_one_add_I_mul_le {η : ℝ} (hη : η ≠ 0) : ‖binetMu (1 + I * η)‖ ≤ 1 /
    (6 * |η|) := by
  refine (norm_binetMu_le (one_add_I_mul_mem_slitPlane η)).trans ?_
  have hre : (1 + I * (η : ℂ)).re = 1 := by simp
  have : |η| ≤ ‖1 + I * (η : ℂ)‖ := by
    rw [norm_one_add_I_mul]
    exact Real.abs_le_sqrt (by linarith)
  rw [hre]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

/-- The phase part of DLMF 33.10.6. -/
private lemma tendsto_phaseShift_zero_sub_atTop :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log η - 1) + π / 4)) atTop (𝓝 0) := by
  have hA : Tendsto (fun η : ℝ => Real.arctan η / 2 - π / 4) atTop (𝓝 0) := by
    have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const 2 |>.sub_const
      (π / 4)
    convert this using 2; ring
  have hL : Tendsto (fun η : ℝ => η * (Real.log (Real.sqrt (1 + η ^ 2)) - Real.log η))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun η : ℝ => 1 / η) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with η hη
      apply mul_nonneg hη.le
      rw [sub_nonneg]
      apply Real.log_le_log hη
      exact (le_abs_self η).trans (Real.abs_le_sqrt (by linarith))
    · filter_upwards [eventually_gt_atTop 0] with η hη
      have hs : 0 < Real.sqrt (1 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [← Real.log_div hs.ne' hη.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs hη)
      have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + η ^ 2)
      have hge : η ≤ Real.sqrt (1 + η ^ 2) :=
        (le_abs_self η).trans (Real.abs_le_sqrt (by linarith))
      calc η * Real.log (Real.sqrt (1 + η ^ 2) / η)
          ≤ η * (Real.sqrt (1 + η ^ 2) / η - 1) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = Real.sqrt (1 + η ^ 2) - η := by field_simp
        _ ≤ 1 / η := by
          rw [le_div_iff₀ hη]
          nlinarith
  have hM : Tendsto (fun η : ℝ => (binetMu (1 + I * η)).im) atTop (𝓝 0) := by
    have hup : Tendsto (fun η : ℝ => 1 / (6 * |η|)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_abs_atTop_atTop.comp tendsto_id).const_mul_atTop (by norm_num))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun η => abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    exact (abs_im_le_norm _).trans (norm_binetMu_one_add_I_mul_le hη.ne')
  have := (hA.add hL).add hM
  rw [add_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [phaseShift_zero_eq_im_binetExponent, im_binetExponent_one_add_I_mul, arg_one_add_I_mul,
      norm_one_add_I_mul]
  ring

/-- `σ_0` is odd. -/
private lemma phaseShift_zero_neg (η : ℝ) : phaseShift 0 (-η) = -phaseShift 0 η := by
  simp only [phaseShift, Finset.range_zero, Finset.sum_empty, add_zero, neg_div,
    Real.arctan_neg, sub_neg_eq_add]
  rw [show (fun n : ℕ => -(η / (n + 1)) + Real.arctan (η / (n + 1))) =
    fun n : ℕ => -(η / (n + 1) - Real.arctan (η / (n + 1))) by funext n; ring, tsum_neg]
  ring

/-- The phase part of DLMF 33.10.10. -/
private lemma tendsto_phaseShift_zero_sub_atBot :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log (-η) - 1) - π / 4)) atBot (𝓝 0) := by
  have := (tendsto_phaseShift_zero_sub_atTop.comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at this
  refine this.congr fun η => ?_
  simp only [Function.comp_apply, phaseShift_zero_neg]
  ring

/-- `C_0(η)² = 2πη/(e^{2πη} - 1)`, `η ≠ 0`. -/
private lemma coulombC_zero_sq {η : ℝ} (hη : η ≠ 0) :
    coulombC 0 η ^ 2 = 2 * π * η / (Real.exp (π * η) ^ 2 - 1) := by
  rw [coulombC_sq_eq_prod 0 hη, ← Real.exp_nat_mul]
  simp
  ring_nf

/-- The `C_0` part of DLMF 33.10.6. -/
private lemma coulombC_zero_isEquivalent_atTop :
    (fun η => coulombC 0 η) ~[atTop] (fun η => Real.sqrt (2 * π * η) * Real.exp (-π * η)) := by
  refine isEquivalent_of_tendsto_sq_div_sq (Eventually.of_forall fun η => coulombC_pos 0 η) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with η hη
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  have he : Tendsto (fun η : ℝ => Real.exp (-π * η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) |>.congr fun η => rfl)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)).inv₀ (by norm_num)
  rw [zero_pow two_ne_zero, sub_zero, inv_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [coulombC_zero_sq hη.ne', mul_pow, Real.sq_sqrt (by positivity)]
  rw [show -π * η = -(π * η) by ring, Real.exp_neg]
  have hE1 : Real.exp (π * η) ^ 2 - 1 ≠ 0 := by
    have : 1 < Real.exp (π * η) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hp : 2 * π * η ≠ 0 := by positivity
  have hE2 : Real.exp (π * η) ≠ 0 := (Real.exp_pos _).ne'
  have hE3 : 1 - (Real.exp (π * η))⁻¹ ^ 2 ≠ 0 := by
    rw [inv_pow, sub_ne_zero, ne_comm, inv_ne_one]
    intro h; apply hE1; rw [h]; ring
  field_simp

/-- The `C_0` part of DLMF 33.10.10. -/
private lemma coulombC_zero_isEquivalent_atBot :
    (fun η => coulombC 0 η) ~[atBot] (fun η => Real.sqrt (-2 * π * η)) := by
  refine isEquivalent_of_tendsto_sq_div_sq (Eventually.of_forall fun η => coulombC_pos 0 η) ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with η hη
    exact Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos])
  have he : Tendsto (fun η : ℝ => Real.exp (π * η)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)).inv₀ (by norm_num)
  rw [zero_pow two_ne_zero, sub_zero, inv_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  rw [coulombC_zero_sq hη.ne, Real.sq_sqrt (by nlinarith [Real.pi_pos])]
  have hE1 : Real.exp (π * η) ^ 2 - 1 ≠ 0 := by
    have : Real.exp (π * η) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    nlinarith [Real.exp_pos (π * η)]
  have hE3 : 1 - Real.exp (π * η) ^ 2 ≠ 0 := by
    intro h; apply hE1; linarith
  have hp : η ≠ 0 := hη.ne
  field_simp
  ring

end Binet
/-! ### §33.10(i) Large `ρ` -/

/-- **DLMF 33.10.2**, lower sign: `H^-_ℓ(η,ρ) ∼ e^{-iθ_ℓ(η,ρ)}` as `ρ → ∞`, in the form
`H^-_ℓ - e^{-iθ_ℓ} → 0` (`|e^{-iθ_ℓ}| = 1`). -/
@[dlmf 33.10.E2]
theorem tendsto_coulombHMinus_sub_exp (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => coulombHMinus ℓ η ρ - exp (-(I * coulombTheta ℓ η ρ))) atTop (𝓝 0) := by
  have h := (continuous_conj.tendsto 0).comp (tendsto_coulombHPlus_sub_exp ℓ η)
  rw [map_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  simp only [Function.comp_apply, map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [coulombHMinus_eq_conj ℓ η hρ, neg_mul]

/-! ### §33.10(ii) Large positive `η` -/

/-- The factors of the Kummer series of `F_ℓ(η, c/η)`. -/
private lemma coulomb_eta_factor_eq (ℓ j : ℕ) (c : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ((ℓ : ℂ) + 1 - I * η + j) * (2 * I * ((c / η : ℝ) : ℂ)) =
      2 * c + 2 * I * c * (ℓ + 1 + j) * ((η⁻¹ : ℝ) : ℂ) := by
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  push_cast
  rw [div_eq_mul_inv]
  linear_combination (-2 * c * η * (η : ℂ)⁻¹) * I_sq + 2 * c * (mul_inv_cancel₀ hη')

/-- `‖∏ x_j - ∏ y_j‖ ≤ n A^n ε` when all factors have norm `≤ A` and `‖x_j - y_j‖ ≤ A ε`. -/
private lemma norm_prod_range_sub_prod_le {x y : ℕ → ℂ} {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hx : ∀ j, ‖x j‖ ≤ A) (hy : ∀ j, ‖y j‖ ≤ A) (hxy : ∀ j, ‖x j - y j‖ ≤ A * ε) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, x j - ∏ j ∈ Finset.range n, y j‖ ≤ n * A ^ n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show (∏ j ∈ Finset.range n, x j) * x n - (∏ j ∈ Finset.range n, y j) * y n =
        (∏ j ∈ Finset.range n, x j) * (x n - y n) +
          (∏ j ∈ Finset.range n, x j - ∏ j ∈ Finset.range n, y j) * y n by ring]
    have hP : ‖∏ j ∈ Finset.range n, x j‖ ≤ A ^ n := by
      rw [norm_prod]
      calc _ ≤ ∏ _j ∈ Finset.range n, A := by gcongr with j; exact hx j
        _ = A ^ n := by rw [Finset.prod_const, Finset.card_range]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ A ^ n * (A * ε) + n * A ^ n * ε * A := by gcongr; exacts [hxy n, hy n]
      _ = _ := by push_cast; ring

/-- `M(ℓ+1-iη, 2ℓ+2, 2ic/η) - ∑ₙ ∏_{j<n} 2c/(2ℓ+2+j) / n! = O(1/η)` as `1/η → 0`. -/
private lemma isBigO_kummerM_coulomb_eta (ℓ : ℕ) (c : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0)) (hl0 : ∀ᶠ η in l, η ≠ 0) :
    (fun η : ℝ => kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ((c / η : ℝ) : ℂ)) -
      ∑' n : ℕ, (∏ j ∈ Finset.range n, ((2 * c : ℂ) / (2 * ℓ + 2 + j))) * (1 / n !))
      =O[l] (fun η : ℝ => η⁻¹) := by
  set g : ℝ → ℕ → ℂ := fun η n => (∏ j ∈ Finset.range n,
    ((2 * c + 2 * I * c * (ℓ + 1 + j) * ((η⁻¹ : ℝ) : ℂ)) / (2 * ℓ + 2 + j))) * (1 / n !)
  set g₀ : ℕ → ℂ := fun n => (∏ j ∈ Finset.range n, ((2 * c : ℂ) / (2 * ℓ + 2 + j))) * (1 / n !)
  have hx : ∀ᶠ η in l, |η⁻¹| ≤ 1 := hl.eventually
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) |>.mono fun η h => by
      simpa [Real.dist_eq] using h
  have hpos (j : ℕ) : (0 : ℝ) < 2 * ℓ + 2 + j := by positivity
  have hcast (j : ℕ) : (2 * (ℓ : ℂ) + 2 + j) = ((2 * ℓ + 2 + j : ℝ) : ℂ) := by push_cast; ring
  have hy (j : ℕ) : ‖(2 * c : ℂ) / (2 * ℓ + 2 + j)‖ ≤ 2 * |c| := by
    rw [hcast, norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos j).le, div_le_iff₀ (hpos j),
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have : (1 : ℝ) ≤ 2 * ℓ + 2 + j := by
      have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    nlinarith [abs_nonneg c]
  have hxy (u : ℝ) (j : ℕ) :
      ‖(2 * c + 2 * I * c * (ℓ + 1 + j) * (u : ℂ)) / (2 * ℓ + 2 + j) -
        (2 * c : ℂ) / (2 * ℓ + 2 + j)‖ ≤ 2 * |c| * |u| := by
    rw [← sub_div, add_sub_cancel_left, hcast, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hpos j).le, div_le_iff₀ (hpos j),
      show (2 * I * c * (ℓ + 1 + j) * (u : ℂ)) = ((2 * c * (ℓ + 1 + j) * u : ℝ) : ℂ) * I by
        push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < ℓ + 1 + j)]
    have := mul_nonneg (abs_nonneg c) (abs_nonneg u)
    nlinarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hs : Summable (fun n : ℕ => (8 * |c|) ^ n / n !) := Real.summable_pow_div_factorial _
  refine IsBigO.of_bound (∑' n : ℕ, (8 * |c|) ^ n / n !) ?_
  filter_upwards [hl0, hx] with η hη hu
  have hM : kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ((c / η : ℝ) : ℂ)) =
      ∑' n, g η n := by
    unfold kummerM
    refine tsum_congr fun n => ?_
    rw [kummerM_term_eq_prod_ratio]
    simp only [g, ← coulomb_eta_factor_eq ℓ _ c hη]
    simp_rw [mul_div_right_comm _ (2 * I * ((c / η : ℝ) : ℂ))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  have hxn {u : ℝ} (hu : |u| ≤ 1) (j : ℕ) :
      ‖(2 * c + 2 * I * c * (ℓ + 1 + j) * (u : ℂ)) / (2 * ℓ + 2 + j)‖ ≤ 4 * |c| := by
    have := norm_le_insert' ((2 * c + 2 * I * c * (ℓ + 1 + j) * (u : ℂ)) / (2 * ℓ + 2 + j))
      ((2 * c : ℂ) / (2 * ℓ + 2 + j))
    nlinarith [hy j, hxy u j, abs_nonneg c, mul_le_of_le_one_right (abs_nonneg c) hu]
  have hb (n : ℕ) : ‖g η n - g₀ n‖ ≤ (8 * |c|) ^ n / n ! * |η⁻¹| := by
    simp only [g, g₀]
    rw [← sub_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have h1 := norm_prod_range_sub_prod_le (by positivity) (abs_nonneg _) (hxn hu)
      (fun j => (hy j).trans (by linarith [abs_nonneg c]))
      (fun j => (hxy _ j).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c])
        (abs_nonneg _))) n
    have h2 : (n : ℝ) * (4 * |c|) ^ n ≤ (8 * |c|) ^ n := by
      rw [show (8 : ℝ) * |c| = 2 * (4 * |c|) by ring, mul_pow (2 : ℝ) (4 * |c|) n]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.lt_two_pow_self.le) (by positivity)
    calc _ ≤ n * (4 * |c|) ^ n * |η⁻¹| * (1 / n !) := by gcongr
      _ ≤ (8 * |c|) ^ n * |η⁻¹| * (1 / n !) := by gcongr
      _ = _ := by ring
  have hgs (u : ℝ) (hu : |u| ≤ 1) : Summable (fun n : ℕ => (∏ j ∈ Finset.range n,
      ((2 * c + 2 * I * c * (ℓ + 1 + j) * (u : ℂ)) / (2 * ℓ + 2 + j))) * (1 / n !)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (4 * |c|)) fun n => ?_
    rw [norm_mul, norm_prod, norm_div, norm_one, Complex.norm_natCast, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ ∏ _j ∈ Finset.range n, 4 * |c| := by gcongr with j; exact hxn hu j
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have hg₀ : Summable g₀ := by simpa [g₀] using hgs 0 (by simp)
  rw [hM, ← (hgs _ hu).tsum_sub hg₀, Real.norm_eq_abs (η⁻¹), ← tsum_mul_right]
  exact tsum_of_norm_bounded (hs.mul_right _).hasSum hb

/-- `∑ₙ ∏_{j<n} 2c/(2ℓ+2+j) / n! = (2ℓ+1)! ₀F̃₁(;2ℓ+2;2c)`. -/
private lemma tsum_coulomb_eta_eq (ℓ : ℕ) (c : ℝ) :
    ∑' n : ℕ, (∏ j ∈ Finset.range n, ((2 * c : ℂ) / (2 * ℓ + 2 + j))) * (1 / n !) =
      (2 * ℓ + 1)! * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c) := by
  have hb : ∀ k : ℕ, (2 * ℓ + 2 : ℂ) ≠ -k := fun k h => by
    have := congrArg re h
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      neg_re] at this
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hΓ : Gamma (2 * ℓ + 2) = (2 * ℓ + 1)! := by
    rw [show (2 * ℓ + 2 : ℂ) = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [regularized0F1_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hp := Gamma_add_nat_div_Gamma_eq (n := n) _ hb
  have hΓ0 : Gamma (2 * ℓ + 2) ≠ 0 := Gamma_ne_zero hb
  have hΓn : Gamma (2 * ℓ + 2 + n) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
    positivity)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← pochhammer_eq_prod_range, Hypergeometric.pochhammer, ← hp, ← hΓ]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp [hΓ0, hΓn, hf]

/-- `F_ℓ(η, c/η)/(C_ℓ(η) (c/η)^{ℓ+1}) - (2ℓ+1)! ₀F̃₁(;2ℓ+2;2c) = O(1/η)`. -/
private lemma isBigO_coulombF_eta (ℓ : ℕ) {c : ℝ} (hc : c ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0)) (hl0 : ∀ᶠ η in l, η ≠ 0) :
    (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) / ((coulombC ℓ η * (c / η) ^ (ℓ + 1) : ℝ) : ℂ) -
      (2 * ℓ + 1)! * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c))
      =O[l] (fun η : ℝ => η⁻¹) := by
  set S : ℂ := (2 * ℓ + 1)! * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c)
  have hρ : Tendsto (fun η : ℝ => ((c / η : ℝ) : ℂ)) l (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (by simpa [div_eq_mul_inv] using hl.const_mul c :
      Tendsto (fun η : ℝ => c / η) l (𝓝 0))
    rwa [ofReal_zero] at this
  have hE1 : (fun η : ℝ => exp (-I * ((c / η : ℝ) : ℂ)) - 1) =O[l] (fun η : ℝ => η⁻¹) := by
    refine IsBigO.of_bound (2 * |c|) ?_
    have hsmall : ∀ᶠ η in l, ‖-I * ((c / η : ℝ) : ℂ)‖ ≤ 1 := by
      have := ((hρ.const_mul (-I)).norm)
      rw [mul_zero, norm_zero] at this
      exact this.eventually (eventually_le_nhds one_pos)
    filter_upwards [hsmall] with η hη
    refine (norm_exp_sub_one_le hη).trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    ring
  have hM := isBigO_kummerM_coulomb_eta ℓ c hl hl0
  rw [tsum_coulomb_eta_eq] at hM
  have h1 := ((tendsto_sub_nhds_zero_iff.1 (hE1.trans_tendsto hl)).isBigO_one ℝ).mul hM
  have h2 := hE1.mul (isBigO_const_const S one_ne_zero l)
  simp only [one_mul, mul_one] at h1 h2
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hl0] with η hη
  have hD : ((coulombC ℓ η * (c / η) ^ (ℓ + 1) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_ne_zero (coulombC_pos ℓ η).ne' (pow_ne_zero _ (div_ne_zero hc hη)))
  have hX : (coulombF ℓ η (c / η) : ℂ) / ((coulombC ℓ η * (c / η) ^ (ℓ + 1) : ℝ) : ℂ) =
      exp (-I * ((c / η : ℝ) : ℂ)) *
        kummerM ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) (2 * I * ((c / η : ℝ) : ℂ)) := by
    rw [div_eq_iff hD, ofReal_coulombF, coulombWave]
    push_cast
    ring
  rw [hX]
  ring

/-- `F_ℓ(η, c/η)/(C_ℓ(η) (c/η)^{ℓ+1}) → (2ℓ+1)! ₀F̃₁(;2ℓ+2;2c)` as `1/η → 0`. -/
private lemma tendsto_coulombF_eta (ℓ : ℕ) {c : ℝ} (hc : c ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun η : ℝ => η⁻¹) l (𝓝 0)) (hl0 : ∀ᶠ η in l, η ≠ 0) :
    Tendsto (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) /
        ((coulombC ℓ η * (c / η) ^ (ℓ + 1) : ℝ) : ℂ)) l
      (𝓝 ((2 * ℓ + 1)! * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c))) :=
  tendsto_sub_nhds_zero_iff.1 ((isBigO_coulombF_eta ℓ hc hl hl0).trans_tendsto hl)

/-- `(2c)^{1/2} I_{2ℓ+1}((8c)^{1/2}) = (2c)^{ℓ+1} ₀F̃₁(;2ℓ+2;2c)` for `c > 0`. -/
private lemma sqrt_mul_besselI_eq (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (2 * c) : ℂ) * besselI (2 * ℓ + 1) (Real.sqrt (8 * c)) =
      ((2 * c) ^ (ℓ + 1) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c) := by
  have h8 : Real.sqrt (8 * c) = 2 * Real.sqrt (2 * c) := by
    rw [show 8 * c = 2 ^ 2 * (2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs : (Real.sqrt (2 * c) : ℂ) ^ 2 = 2 * c := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [besselI_def, h8, show (2 * (ℓ : ℂ) + 1 + 1) = 2 * ℓ + 2 by ring]
  push_cast
  rw [show (2 * (Real.sqrt (2 * c) : ℂ)) ^ 2 / 4 = 2 * c by rw [mul_pow, hs]; ring,
    show 2 * (Real.sqrt (2 * c) : ℂ) / 2 = Real.sqrt (2 * c) by ring,
    show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    ← mul_assoc, ← pow_succ', show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul, hs]

/-- The contiguous relation `₀F̃₁(;b-1;w) = (b-1) ₀F̃₁(;b;w) + w ₀F̃₁(;b+1;w)`. -/
private lemma regularized0F1_contiguous {b : ℂ} (hb : ∀ n : ℕ, b - 1 + n ≠ 0) (w : ℂ) :
    regularizedHGFun (∅ : Multiset ℂ) {b - 1} w =
      (b - 1) * regularizedHGFun (∅ : Multiset ℂ) {b} w +
        w * regularizedHGFun (∅ : Multiset ℂ) {b + 1} w := by
  have hs (c : ℂ) : HasSum (fun n : ℕ => 1 / (n ! * Gamma (c + n)) * w ^ n)
      (regularizedHGFun (∅ : Multiset ℂ) {c} w) := by
    simpa only [regularizedHGFunCoeff_empty] using hasSum_regularized0F1 c w
  have h3 : HasSum (fun n : ℕ => (n : ℂ) * (1 / (n ! * Gamma (b + n)) * w ^ n))
      (w * regularizedHGFun (∅ : Multiset ℂ) {b + 1} w) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    convert (hs (b + 1)).mul_left w using 1
    funext n
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    rw [show b + ((n : ℂ) + 1) = b + 1 + n by ring, pow_succ]
    field_simp
  refine (hs (b - 1)).unique ?_
  convert ((hs b).mul_left (b - 1)).add h3 using 1
  funext n
  have hΓ : Gamma (b + n) = (b - 1 + n) * Gamma (b - 1 + n) := by
    rw [show b + n = (b - 1 + n) + 1 by ring, Gamma_add_one _ (hb n)]
  rw [hΓ]
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have := hb n
  by_cases hg : Gamma (b - 1 + n) = 0
  · simp [hg]
  · field_simp

/-- `F_0'(c/η) = C_0(η) ((1+c) X_0 - (1+η^{-2}) (c²/3) X_1)` with
`X_ℓ = F_ℓ(η,c/η)/(C_ℓ(η) (c/η)^{ℓ+1})` (DLMF 33.4.4 at `ℓ = 0` and 33.13.2). -/
private lemma deriv_coulombF_zero_eta_eq {c η : ℝ} (hc : c ≠ 0) (hη0 : η ≠ 0) (hρ : 0 < c / η) :
    ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) = (coulombC 0 η : ℂ) *
      ((1 + c : ℂ) * ((coulombF 0 η (c / η) : ℂ) /
        ((coulombC 0 η * (c / η) ^ (0 + 1) : ℝ) : ℂ)) - (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) *
        ((c : ℂ) ^ 2 / 3) * ((coulombF 1 η (c / η) : ℂ) /
        ((coulombC 1 η * (c / η) ^ (1 + 1) : ℝ) : ℂ))) := by
  symm
  have h0 := (coulombC_pos 0 η).ne'
  have hR : coulombC 1 η = recurrenceR 1 η * coulombC 0 η / 3 := by
    have := recurrenceR_eq_coulombC_div 0 η
    rw [this]
    field_simp
    norm_num
  have hR2 : ((recurrenceR 1 η : ℝ) : ℂ) ^ 2 = 1 + (η : ℂ) ^ 2 := by
    rw [← ofReal_pow, recurrenceR_def, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hR0 : recurrenceR 1 η ≠ 0 := by
    rw [recurrenceR_def]; exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [deriv_coulombF_upper 0 η hρ, recurrenceS_def]
  simp only [zero_add, Nat.cast_one, div_one, pow_one]
  rw [hR]
  have h0' : (coulombC 0 η : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have hR0' : (recurrenceR 1 η : ℂ) ≠ 0 := ofReal_ne_zero.2 hR0
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη0
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  push_cast
  field_simp
  linear_combination (c : ℂ) * (coulombF 1 η (c / η) : ℂ) * hR2

/-- `(1+c) 1! ₀F̃₁(;2;2c) - (c²/3) 3! ₀F̃₁(;4;2c) = ₀F̃₁(;1;2c)`. -/
private lemma coulomb_eta_deriv_limit (c : ℝ) :
    (1 + c : ℂ) * (((2 * 0 + 1)! : ℕ) * regularizedHGFun (∅ : Multiset ℂ)
      {(2 * ((0 : ℕ) : ℂ) + 2 : ℂ)} (2 * c)) - (c : ℂ) ^ 2 / 3 * (((2 * 1 + 1)! : ℕ) *
      regularizedHGFun (∅ : Multiset ℂ) {(2 * ((1 : ℕ) : ℂ) + 2 : ℂ)} (2 * c)) =
      regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (2 * c) := by
  have e1 := regularized0F1_contiguous (b := 2) (fun n => by
    rw [show (2 : ℂ) - 1 + n = ((1 + n : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast (by omega : 1 + n ≠ 0)) (2 * c)
  have e2 := regularized0F1_contiguous (b := 3) (fun n => by
    rw [show (3 : ℂ) - 1 + n = ((2 + n : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast (by omega : 2 + n ≠ 0)) (2 * c)
  rw [show (2 : ℂ) - 1 = 1 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num] at e1
  rw [show (3 : ℂ) - 1 = 2 by norm_num, show (3 : ℂ) + 1 = 4 by norm_num] at e2
  rw [Multiset.empty_eq_zero] at e1 e2
  norm_num [Nat.factorial]
  linear_combination c * e2 - e1

/-- **DLMF 33.10.3**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_ℓ ∼ (2ℓ+1)! C_ℓ(η)/(2η)^{ℓ+1} (2ηρ)^{1/2} I_{2ℓ+1}((8ηρ)^{1/2})` and
`G_ℓ ∼ 2(2η)^ℓ/((2ℓ+1)! C_ℓ(η)) (2ηρ)^{1/2} K_{2ℓ+1}((8ηρ)^{1/2})`. -/
@[dlmf 33.10.E3]
theorem coulomb_isEquivalent_eta_atTop (ℓ : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ)) ~[atTop]
      (fun η => ((2 * ℓ + 1)! * coulombC ℓ η / (2 * η) ^ (ℓ + 1) * Real.sqrt (2 * c) : ℝ) *
        besselI (2 * ℓ + 1) (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ)) ~[atTop]
      (fun η => (2 * (2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) * Real.sqrt (2 * c) : ℝ) *
        besselK (2 * ℓ + 1) (Real.sqrt (8 * c))) := by
  refine ⟨?_, coulombG_isEquivalent_eta_atTop ℓ hc⟩
  have hl0 : ∀ᶠ η : ℝ in atTop, η ≠ 0 := (eventually_gt_atTop 0).mono fun η h => h.ne'
  have h := (tendsto_coulombF_eta ℓ hc.ne' tendsto_inv_atTop_zero hl0).const_mul
    (((2 * c) ^ (ℓ + 1) : ℂ) / (2 * ℓ + 1)!)
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * ℓ + 1).factorial_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hf, ← sqrt_mul_besselI_eq ℓ hc] at h
  set K : ℂ := (Real.sqrt (2 * c) : ℂ) * besselI (2 * ℓ + 1) (Real.sqrt (8 * c)) with hK
  have hK0 : K ≠ 0 := by
    obtain ⟨r, hr, hI⟩ := besselI_ofReal_pos (ν := 2 * ℓ + 1) (x := Real.sqrt (8 * c))
      (by have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith) (Real.sqrt_pos.2 (by positivity))
    push_cast at hI
    rw [hK, hI]
    exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
      (ofReal_ne_zero.2 hr.ne')
  refine isEquivalent_of_tendsto_one ?_
  have h' := h.div_const K
  rw [div_self hK0] at h'
  refine h'.congr' ?_
  filter_upwards [hl0] with η hη
  have := right_ne_zero_of_mul hK0
  have := ofReal_ne_zero.2 (coulombC_pos ℓ η).ne'
  have := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity : 0 < 2 * c)).ne'
  have := ofReal_ne_zero.2 hc.ne'
  have := ofReal_ne_zero.2 hη
  simp only [Pi.div_apply, hK]
  push_cast
  field_simp
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- A real asymptotic equivalence `p ∼ q` gives `p K ∼ q K` for complex constants `K`. -/
theorem isEquivalent_ofReal_mul_const {α : Type*} {l : Filter α} {p q : α → ℝ} (h : p ~[l] q)
    (K : ℂ) : (fun x => (p x : ℂ) * K) ~[l] (fun x => (q x : ℂ) * K) := by
  have h1 : (fun x => ((p x : ℂ) - (q x : ℂ))) =o[l] (fun x => (q x : ℂ)) := by
    have := isLittleO_ofReal_left.2 (isLittleO_ofReal_right.2 h.isLittleO)
    exact this.congr_left fun x => by simp
  exact IsEquivalent.mul h1 IsEquivalent.refl

/-- The square-root algebra behind DLMF 33.10.4. -/
private lemma sqrt_two_pi_mul_sqrt_two_div {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    Real.sqrt (2 * π * η) * Real.sqrt (2 * c) / (2 * η) = Real.sqrt (π * (c / η)) := by
  rw [← Real.sqrt_mul (by positivity), div_eq_iff (by positivity),
    show 2 * π * η * (2 * c) = π * (c / η) * (2 * η) ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **DLMF 33.10.4**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_0 ∼ e^{-πη} (πρ)^{1/2} I_1((8ηρ)^{1/2})` and `G_0 ∼ 2 e^{πη} (ρ/π)^{1/2} K_1((8ηρ)^{1/2})`. -/
@[dlmf 33.10.E4]
theorem coulomb_zero_isEquivalent_eta_atTop {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ)) ~[atTop]
      (fun η => (Real.exp (-π * η) * Real.sqrt (π * (c / η)) : ℝ) *
        besselI 1 (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ)) ~[atTop]
      (fun η => (2 * Real.exp (π * η) * Real.sqrt (c / η / π) : ℝ) *
        besselK 1 (Real.sqrt (8 * c))) := by
  obtain ⟨hF, hG⟩ := coulomb_isEquivalent_eta_atTop 0 hc
  have hC := coulombC_zero_isEquivalent_atTop
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hF hG
  refine ⟨hF.trans (isEquivalent_ofReal_mul_const ?_ _), hG.trans
    (isEquivalent_ofReal_mul_const ?_ _)⟩
  · refine (hC.mul (IsEquivalent.refl (u := fun η : ℝ => Real.sqrt (2 * c) / (2 * η)))).congr_left
      ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring
    · filter_upwards [eventually_gt_atTop 0] with η hη
      simp only [Pi.mul_apply]
      rw [← sqrt_two_pi_mul_sqrt_two_div hη hc]
      ring
  · refine (hC.inv.mul (IsEquivalent.refl (u := fun _ : ℝ => 2 * Real.sqrt (2 * c)))).congr_left
      ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun η => by simp only [Pi.mul_apply, Pi.inv_apply]; ring
    · filter_upwards [eventually_gt_atTop 0] with η hη
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [show c / η / π = 2 * c / (2 * π * η) by field_simp, Real.sqrt_div (by positivity),
        show -π * η = -(π * η) by ring, Real.exp_neg]
      have : 0 < Real.sqrt (2 * π * η) := Real.sqrt_pos.2 (by positivity)
      field_simp

/-- **DLMF 33.10.5**: as `η → ∞` with `ηρ = c > 0` fixed,
`F_0' ∼ e^{-πη} (2πη)^{1/2} I_0((8ηρ)^{1/2})` and
`G_0' ∼ -2 e^{πη} (2η/π)^{1/2} K_0((8ηρ)^{1/2})` (derivatives in `ρ` at `ρ = c/η`). -/
@[dlmf 33.10.E5]
theorem coulomb_zero_deriv_isEquivalent_eta_atTop {c : ℝ} (hc : 0 < c) :
    (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ)) ~[atTop]
      (fun η => (Real.exp (-π * η) * Real.sqrt (2 * π * η) : ℝ) *
        besselI 0 (Real.sqrt (8 * c))) ∧
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ)) ~[atTop]
      (fun η => (-2 * Real.exp (π * η) * Real.sqrt (2 * η / π) : ℝ) *
        besselK 0 (Real.sqrt (8 * c))) := by
  refine ⟨?_, coulombG_zero_deriv_isEquivalent_eta_atTop hc coulombC_zero_isEquivalent_atTop⟩
  have hl0 : ∀ᶠ η : ℝ in atTop, η ≠ 0 := (eventually_gt_atTop 0).mono fun η h => h.ne'
  have hX0 := tendsto_coulombF_eta 0 hc.ne' tendsto_inv_atTop_zero hl0
  have hX1 := tendsto_coulombF_eta 1 hc.ne' tendsto_inv_atTop_zero hl0
  have hr : Tendsto (fun η : ℝ => (1 : ℂ) + ((η⁻¹ : ℝ) : ℂ) ^ 2) atTop (𝓝 1) := by
    simpa using (((continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).pow 2).const_add
      (1 : ℂ)
  set Q : ℝ → ℂ := fun η => (1 + c : ℂ) * ((coulombF 0 η (c / η) : ℂ) /
      ((coulombC 0 η * (c / η) ^ (0 + 1) : ℝ) : ℂ)) - (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) *
      ((c : ℂ) ^ 2 / 3) * ((coulombF 1 η (c / η) : ℂ) /
      ((coulombC 1 η * (c / η) ^ (1 + 1) : ℝ) : ℂ))
  have hI : besselI 0 (Real.sqrt (8 * c)) =
      regularizedHGFun (∅ : Multiset ℂ) {(1 : ℂ)} (2 * c) := by
    rw [besselI_def, cpow_zero, one_mul, zero_add, ← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring_nf
  have hQ : Tendsto Q atTop (𝓝 (besselI 0 (Real.sqrt (8 * c)))) := by
    have := (hX0.const_mul (1 + c : ℂ)).sub ((hr.mul_const ((c : ℂ) ^ 2 / 3)).mul hX1)
    convert this using 2
    rw [hI, one_mul, coulomb_eta_deriv_limit]
  have hQe : ∀ᶠ η in atTop, (coulombC 0 η : ℂ) * Q η = ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) :=
    (eventually_gt_atTop 0).mono fun η hη =>
      (deriv_coulombF_zero_eta_eq hc.ne' hη.ne' (div_pos hc hη)).symm
  have hC := coulombC_zero_isEquivalent_atTop
  have hCc : (fun η => (coulombC 0 η : ℂ)) ~[atTop]
      (fun η => ((Real.exp (-π * η) * Real.sqrt (2 * π * η) : ℝ) : ℂ)) := by
    have := isEquivalent_ofReal_mul_const hC 1
    simp only [mul_one] at this
    exact this.congr_right (Eventually.of_forall fun η => by push_cast; ring)
  have hI0 : besselI 0 (Real.sqrt (8 * c)) ≠ 0 := by
    obtain ⟨r, hr, hI'⟩ := besselI_ofReal_pos (ν := 0) (x := Real.sqrt (8 * c)) (by norm_num)
      (Real.sqrt_pos.2 (by positivity))
    push_cast at hI'
    exact hI' ▸ ofReal_ne_zero.2 hr.ne'
  exact (hCc.mul ((isEquivalent_const_iff_tendsto hI0).2 hQ)).congr_left hQe

/-- **DLMF 33.10.6**: `σ_0(η) = η(ln η - 1) + π/4 + o(1)` and `C_0(η) ∼ (2πη)^{1/2} e^{-πη}`
as `η → ∞` (continuous branch of `σ_0`). -/
@[dlmf 33.10.E6]
theorem phaseShift_coulombC_eta_atTop :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log η - 1) + π / 4)) atTop (𝓝 0) ∧
      (fun η => coulombC 0 η) ~[atTop] (fun η => Real.sqrt (2 * π * η) * Real.exp (-π * η)) :=
  ⟨tendsto_phaseShift_zero_sub_atTop, coulombC_zero_isEquivalent_atTop⟩

/-! ### §33.10(iii) Large negative `η` -/

/-- `1 = O(|η|^{1/4})` as `η → -∞`. -/
private theorem isBigO_one_abs_rpow_quarter_atBot :
    (fun _ : ℝ => (1 : ℝ)) =O[atBot] (fun η : ℝ => |η| ^ (1 / 4 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _)]
  exact Real.one_le_rpow (by rw [abs_of_neg (by linarith : η < 0)]; linarith) (by norm_num)

/-- `|η|^{-1/2} = O(|η|^{-1/4})` as `η → -∞`. -/
private theorem isBigO_abs_rpow_neg_half_quarter_atBot :
    (fun η : ℝ => |η| ^ (-(1 / 2) : ℝ)) =O[atBot] (fun η : ℝ => |η| ^ (-(1 / 4) : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _)]
  exact Real.rpow_le_rpow_of_exponent_le
    (by rw [abs_of_neg (by linarith : η < 0)]; linarith) (by norm_num)

/-- `(-2c)^{1/2} J_{2ℓ+1}((-8c)^{1/2}) = (-2c)^{ℓ+1} ₀F̃₁(;2ℓ+2;2c)` for `c < 0`. -/
private lemma sqrt_mul_besselJ_eq (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (Real.sqrt (-2 * c) : ℂ) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)) =
      ((-2 * c) ^ (ℓ + 1) : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(2 * ℓ + 2 : ℂ)} (2 * c) := by
  have h8 : Real.sqrt (-8 * c) = 2 * Real.sqrt (-2 * c) := by
    rw [show -8 * c = 2 ^ 2 * (-2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs : (Real.sqrt (-2 * c) : ℂ) ^ 2 = -2 * c := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  rw [besselJ_eq_regularized, h8, show (2 * (ℓ : ℂ) + 1 + 1) = 2 * ℓ + 2 by ring]
  push_cast
  rw [show -((2 * (Real.sqrt (-2 * c) : ℂ)) ^ 2 / 4) = 2 * c by rw [mul_pow, hs]; ring,
    show 2 * (Real.sqrt (-2 * c) : ℂ) / 2 = Real.sqrt (-2 * c) by ring,
    show (2 * (ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    ← mul_assoc, ← pow_succ', show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by ring, pow_mul, hs]

/-- Stronger than DLMF 33.10.7, which has the error `o(|η|^{1/4})`: as `η → -∞` with
`ηρ = c < 0` fixed, `F_ℓ (-2η)^{ℓ+1}/((2ℓ+1)! C_ℓ(η)) → (-2c)^{1/2} J_{2ℓ+1}((-8c)^{1/2})` and
`G_ℓ (2ℓ+1)! C_ℓ(η)/(-π(-2η)^ℓ) → (-2c)^{1/2} Y_{2ℓ+1}((-8c)^{1/2})`. -/
@[dlmf 33.10.E7 "stronger than DLMF: error o(1) in place of o(|η|^{1/4})"]
theorem coulomb_eta_atBot' (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ)) atBot
      (𝓝 (Real.sqrt (-2 * c) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)))) ∧
    Tendsto (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
        ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ)) atBot
      (𝓝 (Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c)))) := by
  refine ⟨?_, tendsto_coulombG_eta_atBot ℓ hc⟩
  have hl0 : ∀ᶠ η : ℝ in atBot, η ≠ 0 := (eventually_lt_atBot 0).mono fun η h => h.ne
  have h := (tendsto_coulombF_eta ℓ hc.ne tendsto_inv_atBot_zero hl0).const_mul
    (((-2 * c) ^ (ℓ + 1) : ℂ) / (2 * ℓ + 1)!)
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * ℓ + 1).factorial_ne_zero
  rw [← mul_assoc, div_mul_cancel₀ _ hf] at h
  rw [sqrt_mul_besselJ_eq ℓ hc]
  refine h.congr' ?_
  filter_upwards [hl0] with η hη
  have := ofReal_ne_zero.2 (coulombC_pos ℓ η).ne'
  have := ofReal_ne_zero.2 hc.ne
  have := ofReal_ne_zero.2 hη
  push_cast
  rw [div_pow, mul_pow, mul_pow]
  field_simp

/-- **DLMF 33.10.7**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_ℓ = (2ℓ+1)! C_ℓ(η)/(-2η)^{ℓ+1} ((-2ηρ)^{1/2} J_{2ℓ+1}((-8ηρ)^{1/2}) + o(|η|^{1/4}))` and
`G_ℓ = -π(-2η)^ℓ/((2ℓ+1)! C_ℓ(η)) ((-2ηρ)^{1/2} Y_{2ℓ+1}((-8ηρ)^{1/2}) + o(|η|^{1/4}))`
(as printed). The bracketed main terms do not depend on `η`, so the error term
`o(|η|^{1/4})` exceeds them and this form says only that the brackets are `o(|η|^{1/4})`;
`coulomb_eta_atBot'` has the error `o(1)`. -/
@[dlmf 33.10.E7]
theorem coulomb_eta_atBot (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF ℓ η (c / η) : ℂ) /
        (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) : ℝ) : ℂ) -
        Real.sqrt (-2 * c) * Complex.besselJ (2 * ℓ + 1) (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) ∧
    (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
        ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ) -
        Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_eta_atBot' ℓ hc
  exact ⟨((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hF)).trans_isBigO
      isBigO_one_abs_rpow_quarter_atBot,
    ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hG)).trans_isBigO
      isBigO_one_abs_rpow_quarter_atBot⟩

/-- If `u/D → L` with `D ∼ D₀` and `D₀ = O(w)`, then `u - D₀ L = o(w)`. -/
private lemma sub_ofReal_mul_isLittleO {l : Filter ℝ} {u : ℝ → ℂ} {D D₀ w : ℝ → ℝ} {L : ℂ}
    (hD : D ~[l] D₀) (hD₀ : D₀ =O[l] w) (hne : ∀ᶠ η in l, D η ≠ 0)
    (hu : Tendsto (fun η => u η / D η) l (𝓝 L)) :
    (fun η => u η - (D₀ η : ℂ) * L) =o[l] w := by
  have h1 : (fun η => (D η : ℂ) * (u η / D η - L)) =o[l] (fun η => w η * 1) :=
    (isBigO_ofReal_left.2 (hD.isBigO.trans hD₀)).mul_isLittleO
      ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hu))
  have h2 : (fun η => ((D η - D₀ η : ℝ) : ℂ) * L) =o[l] (fun η => w η * 1) :=
    (isLittleO_ofReal_left.2 (hD.isLittleO.trans_isBigO hD₀)).mul_isBigO (isBigO_const_const _
      one_ne_zero _)
  simp only [mul_one] at h1 h2
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with η hη
  have : (D η : ℂ) ≠ 0 := by exact_mod_cast hη
  push_cast
  field_simp
  ring

/-- `√(-2πη)/(-2η) = O(|η|^{-1/2})` as `η → -∞`. -/
private lemma sqrt_div_isBigO_atBot :
    (fun η : ℝ => Real.sqrt (-2 * π * η) / (-2 * η)) =O[atBot]
      (fun η : ℝ => |η| ^ (-(1 / 2) : ℝ)) := by
  refine IsBigO.of_bound (Real.sqrt (2 * π)) ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  have h0 : 0 < -η := by linarith
  rw [abs_of_neg hη, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow,
    show -2 * π * η = 2 * π * -η by ring, Real.sqrt_mul (by positivity),
    abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  have hs : 0 < Real.sqrt (-η) := Real.sqrt_pos.2 h0
  rw [div_le_iff₀ (by linarith), show -2 * η = 2 * (Real.sqrt (-η) * Real.sqrt (-η)) by
    rw [Real.mul_self_sqrt h0.le]; ring]
  field_simp
  nlinarith [Real.sqrt_nonneg (2 * π)]

/-- The square-root algebra behind DLMF 33.10.8. -/
private lemma sqrt_div_mul_sqrt_atBot {η c : ℝ} (hη : η < 0) (hc : c < 0) :
    Real.sqrt (-2 * π * η) / (-2 * η) * Real.sqrt (-2 * c) = Real.sqrt (π * (c / η)) := by
  have h0 : 0 < -2 * η := by linarith
  rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by nlinarith [Real.pi_pos]), div_eq_iff h0.ne',
    show -2 * π * η * (-2 * c) = π * (c / η) * (-2 * η) ^ 2 by field_simp,
    Real.sqrt_mul (mul_nonneg Real.pi_pos.le (div_nonneg_of_nonpos hc.le hη.le)),
    Real.sqrt_sq h0.le]

/-- Stronger than DLMF 33.10.8, which has the error `o(|η|^{-1/4})`: as `η → -∞` with `ηρ = c < 0`
fixed, `F_0 = (πρ)^{1/2} J_1((-8ηρ)^{1/2}) + o(|η|^{-1/2})` and
`G_0 = -(πρ)^{1/2} Y_1((-8ηρ)^{1/2}) + o(|η|^{-1/2})`, so the error is smaller than the main
terms. -/
@[dlmf 33.10.E8 "stronger than DLMF: error o(|η|^{-1/2}) in place of o(|η|^{-1/4})"]
theorem coulomb_zero_eta_atBot' {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ) -
        Real.sqrt (π * (c / η)) * Complex.besselJ 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 2) : ℝ)) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ) +
        Real.sqrt (π * (c / η)) * besselY 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_eta_atBot' 0 hc
  have hC := coulombC_zero_isEquivalent_atBot
  simp only [CharP.cast_eq_zero, mul_zero, zero_add] at hF hG
  have hneg : ∀ᶠ η : ℝ in atBot, η < 0 := eventually_lt_atBot 0
  constructor
  · have hD : (fun η => (2 * 0 + 1)! * coulombC 0 η / (-2 * η) ^ (0 + 1)) ~[atBot]
        (fun η => Real.sqrt (-2 * π * η) / (-2 * η)) :=
      (hC.mul (IsEquivalent.refl (u := fun η : ℝ => 1 / (-2 * η)))).congr_left
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring) |>.congr_right
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply]; ring)
    have h := sub_ofReal_mul_isLittleO hD sqrt_div_isBigO_atBot ?_ hF
    · refine h.congr' ?_ EventuallyEq.rfl
      filter_upwards [hneg] with η hη
      rw [← mul_assoc, ← ofReal_mul, sqrt_div_mul_sqrt_atBot hη hc]
    · filter_upwards [hneg] with η hη
      have := coulombC_pos 0 η
      have : 0 < -2 * η := by linarith
      positivity
  · have hE : (fun η => -π * (-2 * η) ^ 0 / ((2 * 0 + 1)! * coulombC 0 η)) ~[atBot]
        (fun η => -(Real.sqrt (-2 * π * η) / (-2 * η))) := by
      refine (hC.inv.mul (IsEquivalent.refl (u := fun _ : ℝ => -π))).congr_left
        (Eventually.of_forall fun η => by simp only [Pi.mul_apply, Pi.inv_apply]; ring)
        |>.congr_right ?_
      filter_upwards [hneg] with η hη
      simp only [Pi.mul_apply, Pi.inv_apply]
      have hp : 0 < -2 * π * η := by nlinarith [Real.pi_pos]
      have key : -2 * η = Real.sqrt (-2 * π * η) * Real.sqrt (-2 * π * η) / π := by
        rw [Real.mul_self_sqrt hp.le]; field_simp
      rw [key]
      field_simp
    have h := sub_ofReal_mul_isLittleO hE sqrt_div_isBigO_atBot.neg_left ?_ hG
    · refine h.congr' ?_ EventuallyEq.rfl
      filter_upwards [hneg] with η hη
      rw [← mul_assoc, ← ofReal_mul, neg_mul, sqrt_div_mul_sqrt_atBot hη hc]
      push_cast
      ring
    · filter_upwards with η
      have := coulombC_pos 0 η
      have := Real.pi_pos
      simp
      positivity

/-- **DLMF 33.10.8**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_0 = (πρ)^{1/2} J_1((-8ηρ)^{1/2}) + o(|η|^{-1/4})` and
`G_0 = -(πρ)^{1/2} Y_1((-8ηρ)^{1/2}) + o(|η|^{-1/4})`, as printed. Since `ρ = c/η`, the main
terms are `O(|η|^{-1/2})`, smaller than the error term, so this form only says that `F_0` and `G_0`
are `o(|η|^{-1/4})`; `coulomb_zero_eta_atBot'` has the error `o(|η|^{-1/2})`. -/
@[dlmf 33.10.E8]
theorem coulomb_zero_eta_atBot {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => (coulombF 0 η (c / η) : ℂ) -
        Real.sqrt (π * (c / η)) * Complex.besselJ 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 4) : ℝ)) ∧
    (fun η : ℝ => (coulombG 0 η (c / η) : ℂ) +
        Real.sqrt (π * (c / η)) * besselY 1 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨hF, hG⟩ := coulomb_zero_eta_atBot' hc
  exact ⟨hF.trans_isBigO isBigO_abs_rpow_neg_half_quarter_atBot,
    hG.trans_isBigO isBigO_abs_rpow_neg_half_quarter_atBot⟩

/-- `C_0(η) - (-2πη)^{1/2} → 0` as `η → -∞` (the difference is exponentially small). -/
private lemma tendsto_coulombC_zero_sub_sqrt_atBot :
    Tendsto (fun η => coulombC 0 η - Real.sqrt (-2 * π * η)) atBot (𝓝 0) := by
  have hx : Tendsto (fun η : ℝ => -2 * π * η) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by linarith [Real.pi_pos]) |>.congr fun η => rfl
  have ha : Tendsto (fun η : ℝ => (1 + 2 * (-2 * π * η)) * Real.exp (-(-2 * π * η))) atBot
      (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hx
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
    have := h0.add (h1.const_mul 2)
    rw [mul_zero, add_zero] at this
    refine this.congr fun η => ?_
    simp only [Function.comp, pow_zero, pow_one]
    ring
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_lt_atBot (-1)] with η hη
  set x := -2 * π * η with hxdef
  set q := Real.exp (-x) with hq
  have hxpos : 1 ≤ x := by nlinarith [Real.two_le_pi]
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 / 2 := by
    have : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_two]
    linarith
  set C := coulombC 0 η
  have hC : 0 < C := coulombC_pos 0 η
  have hC2 : C ^ 2 * (1 - q) = x := by
    have h := coulombC_zero_sq (show η ≠ 0 by linarith)
    have he : Real.exp (π * η) ^ 2 = q := by
      rw [← Real.exp_nat_mul, hq, hxdef]; congr 1; push_cast; ring
    rw [he] at h
    have hq1' : q - 1 ≠ 0 := by linarith
    rw [h, hxdef]
    field_simp
    ring
  set s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hCs : s ≤ C := by
    have : x ≤ C ^ 2 := by nlinarith
    calc s ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt this
      _ = C := Real.sqrt_sq hC.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h1 : C - s ≤ C * q := by
    have : (C - s) * (C + s) = C ^ 2 * q := by nlinarith
    nlinarith
  have h2 : C ≤ 1 + 2 * x := by nlinarith
  calc C - s ≤ C * q := h1
    _ ≤ (1 + 2 * x) * q := by gcongr

/-- **DLMF 33.10.9**: as `η → -∞` with `ηρ = c < 0` fixed,
`F_0' = (-2πη)^{1/2} J_0((-8ηρ)^{1/2}) + o(|η|^{1/4})` and
`G_0' = -(-2πη)^{1/2} Y_0((-8ηρ)^{1/2}) + o(|η|^{1/4})` (derivatives in `ρ` at `ρ = c/η`). -/
@[dlmf 33.10.E9]
theorem coulomb_zero_deriv_eta_atBot {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) -
        Real.sqrt (-2 * π * η) * Complex.besselJ 0 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) ∧
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ) +
        Real.sqrt (-2 * π * η) * besselY 0 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) := by
  refine ⟨?_, coulombG_zero_deriv_eta_atBot hc⟩
  have hl0 : ∀ᶠ η : ℝ in atBot, η ≠ 0 := (eventually_lt_atBot 0).mono fun η h => h.ne
  have hX0 := isBigO_coulombF_eta 0 hc.ne tendsto_inv_atBot_zero hl0
  have hX1 := isBigO_coulombF_eta 1 hc.ne tendsto_inv_atBot_zero hl0
  have hT1 := tendsto_coulombF_eta 1 hc.ne tendsto_inv_atBot_zero hl0
  set X0 : ℝ → ℂ := fun η => (coulombF 0 η (c / η) : ℂ) /
    ((coulombC 0 η * (c / η) ^ (0 + 1) : ℝ) : ℂ)
  set X1 : ℝ → ℂ := fun η => (coulombF 1 η (c / η) : ℂ) /
    ((coulombC 1 η * (c / η) ^ (1 + 1) : ℝ) : ℂ)
  set L0 : ℂ := ((2 * 0 + 1)! : ℕ) * regularizedHGFun (∅ : Multiset ℂ)
    {(2 * ((0 : ℕ) : ℂ) + 2 : ℂ)} (2 * c) with hL0
  set L1 : ℂ := ((2 * 1 + 1)! : ℕ) * regularizedHGFun (∅ : Multiset ℂ)
    {(2 * ((1 : ℕ) : ℂ) + 2 : ℂ)} (2 * c) with hL1
  set Jv : ℂ := Complex.besselJ 0 (Real.sqrt (-8 * c)) with hJv
  have hJ : (1 + c : ℂ) * L0 - (c : ℂ) ^ 2 / 3 * L1 = Jv := by
    have h8 : (Real.sqrt (-8 * c) : ℂ) ^ 2 = -8 * c := by
      rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
    rw [hJv, besselJ_eq_regularized, cpow_zero, one_mul, zero_add, h8,
      show -(-8 * (c : ℂ) / 4) = 2 * c by ring, hL0, hL1]
    exact coulomb_eta_deriv_limit c
  -- the rate `Q - J_0 = O(1/η)`
  have hQ : (fun η : ℝ => ((1 + c : ℂ) * X0 η - (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) * ((c : ℂ) ^ 2 / 3) *
      X1 η) - Jv) =O[atBot] (fun η : ℝ => η⁻¹) := by
    have hinv : (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) =O[atBot] (fun η : ℝ => η⁻¹) :=
      isBigO_ofReal_left.2 (isBigO_refl _ _)
    have h2 := hinv.mul ((((continuous_ofReal.tendsto 0).comp tendsto_inv_atBot_zero).mul
      hT1).isBigO_one ℝ)
    simp only [mul_one] at h2
    have := ((hX0.const_mul_left (1 + c : ℂ)).sub (hX1.const_mul_left ((c : ℂ) ^ 2 / 3))).sub
      (h2.const_mul_left ((c : ℂ) ^ 2 / 3))
    refine this.congr' (Eventually.of_forall fun η => ?_) EventuallyEq.rfl
    simp only [X0, X1, Function.comp_apply]
    rw [← hJ]
    ring
  have hsq : Tendsto (fun η : ℝ => Real.sqrt (-2 * π * η) * η⁻¹) atBot (𝓝 0) := by
    have h := (sqrt_div_isBigO_atBot.const_mul_left (-2)).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_abs_atBot_atTop)
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with η hη
    have : -2 * η ≠ 0 := by linarith
    field_simp
  have hCd := tendsto_coulombC_zero_sub_sqrt_atBot
  have hCinv : Tendsto (fun η : ℝ => coulombC 0 η * η⁻¹) atBot (𝓝 0) := by
    simpa [sub_mul] using (hCd.mul tendsto_inv_atBot_zero).add hsq
  have hmain : Tendsto (fun η : ℝ => ((deriv (coulombF 0 η) (c / η) : ℝ) : ℂ) -
      Real.sqrt (-2 * π * η) * Jv) atBot (𝓝 0) := by
    have hA : Tendsto (fun η : ℝ => (coulombC 0 η : ℂ) * ((1 + c : ℂ) * X0 η -
        (1 + ((η⁻¹ : ℝ) : ℂ) ^ 2) * ((c : ℂ) ^ 2 / 3) * X1 η - Jv)) atBot (𝓝 0) :=
      ((isBigO_ofReal_left.2 (isBigO_refl (fun η => coulombC 0 η) atBot)).mul hQ).trans_tendsto
        hCinv
    have hB : Tendsto (fun η : ℝ => ((coulombC 0 η - Real.sqrt (-2 * π * η) : ℝ) : ℂ) * Jv)
        atBot (𝓝 0) := by simpa using ((continuous_ofReal.tendsto 0).comp hCd).mul_const Jv
    refine (add_zero (0 : ℂ) ▸ hA.add hB).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with η hη
    rw [deriv_coulombF_zero_eta_eq hc.ne hη.ne (div_pos_of_neg_of_neg hc hη)]
    simp only [X0, X1]
    push_cast
    ring
  exact ((isLittleO_one_iff ℝ).2 hmain).trans_isBigO isBigO_one_abs_rpow_quarter_atBot

/-- **DLMF 33.10.10**: `σ_0(η) = η(ln(-η) - 1) - π/4 + o(1)` and `C_0(η) ∼ (-2πη)^{1/2}` as
`η → -∞` (continuous branch of `σ_0`). -/
@[dlmf 33.10.E10]
theorem phaseShift_coulombC_eta_atBot :
    Tendsto (fun η => phaseShift 0 η - (η * (Real.log (-η) - 1) - π / 4)) atBot (𝓝 0) ∧
      (fun η => coulombC 0 η) ~[atBot] (fun η => Real.sqrt (-2 * π * η)) :=
  ⟨tendsto_phaseShift_zero_sub_atBot, coulombC_zero_isEquivalent_atBot⟩

end DLMF.Coulomb
