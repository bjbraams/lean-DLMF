/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import DLMF.Coulomb.RhoEtaEquation
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Coulomb.Basic.Properties
import DLMF.Coulomb.KummerRepresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Coulomb phase at small parameter and waves at large order

For real `η`, `phaseShift_zero_isEquivalent` gives the first-order term of the continuous
phase `σ₀(η)` at zero (DLMF 33.5.7). At fixed `η` and `ρ > 0`,
`coulomb_isEquivalent_large_ell` and `coulombC_isEquivalent_large_ell` give the large-order
equivalents of the regular and irregular waves and their normalization (DLMF 33.5.8–9).
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent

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

end DLMF.Coulomb
