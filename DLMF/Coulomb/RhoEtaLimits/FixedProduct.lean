/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
import all DLMF.Coulomb.RhoEtaLimits.SmallParameterAndLargeOrder
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Coulomb.Basic.Properties
import DLMF.Coulomb.KummerRepresentation
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Fixed-product estimates for the regular Coulomb wave

With `ηρ = c ≠ 0` fixed, `isBigO_coulombF_eta` bounds the difference between the normalized
wave and its regularized hypergeometric limit by `O(1/η)` as `1/η → 0`.
The radial derivative at order zero uses the recurrence for adjacent orders and
`DLMF.Bessel.regularized0F1_contiguous` (DLMF §33.10(ii)–(iii)).
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel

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
  have e1 := DLMF.Bessel.regularized0F1_contiguous 1 (2 * c)
  have e2 := DLMF.Bessel.regularized0F1_contiguous 2 (2 * c)
  norm_num [Nat.factorial] at e1 e2 ⊢
  linear_combination c * e2 - e1

end DLMF.Coulomb
