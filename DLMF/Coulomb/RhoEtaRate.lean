/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Bessel.Basic.Definitions
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Coulomb.RhoEtaAsymptotics
import DLMF.Coulomb.Irregular
import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import DLMF.Coulomb.Basic.Properties
import DLMF.Bessel.Basic.RealCylinder
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Coulomb functions: the rate of the confluent limit as `η → -∞`

As `η → -∞` with `ηρ = c < 0` fixed, `Γ(a-n) U(a, n+1, -2iρ)` (`a = ℓ+1+iη`, `n = 2ℓ+1`)
converges to its confluent limit (DLMF 13.2.9 termwise) with error `O(1/η)`. This gives the
`G` conjunct of DLMF 33.10.9, `G_0' = -(-2πη)^{1/2} Y_0((-8ηρ)^{1/2}) + o(|η|^{1/4})`, which
needs the rate because the error scale `|η|^{1/4}` lies below the size `|η|^{1/2}` of `G_0'`.

## Main results

* `coulombG_zero_deriv_eta_atBot`: the `G` conjunct of DLMF 33.10.9.
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Hypergeometric MeasureTheory DLMF.Gamma DLMF.Bessel

section RateHelpers

/-- `ψ(z) = log z - 1/(2z) + μ'(z)` on the slit plane, with Binet's `μ` in Stieltjes form. -/
private theorem digamma_eq_log_sub_add_binetMu_deriv {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.digamma z = log z - 1 / (2 * z) +
      ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hLG := ((TauCeti.differentiableOn_logGamma z hz).differentiableAt
    (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  rw [TauCeti.deriv_logGamma hz] at hLG
  have hd := (((((hasDerivAt_id z).sub_const (1 / 2)).mul
    (hasDerivAt_log hz)).sub (hasDerivAt_id z)).add_const
      ((1 / 2 : ℂ) * log (2 * Real.pi))).add (hasDerivAt_binetMu hz)
  have he : TauCeti.logGamma =ᶠ[𝓝 z] binetExponent := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact logGamma_eq_binetExponent hw
  rw [hLG.unique (hd.congr_of_eventuallyEq he)]
  simp only [id_eq]
  field_simp
  ring

/-- `‖z‖ ≤ ‖z + t‖` for `Re z ≥ 0`, `t ≥ 0`. -/
private theorem norm_le_norm_add_ofReal {z : ℂ} (hre : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + t‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith


/-- `‖ψ(z) - log z‖ ≤ 1/(2‖z‖) + 1/(4‖z‖)` for `Re z ≥ 1`. -/
private theorem norm_digamma_sub_log_le {z : ℂ} (hre : 1 ≤ z.re) :
    ‖Complex.digamma z - log z‖ ≤ 1 / (2 * ‖z‖) + 1 / (4 * ‖z‖) := by
  have hz : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by linarith))
  rw [digamma_eq_log_sub_add_binetMu_deriv hz,
    show (log z - 1 / (2 * z) + ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3) -
      log z = -(1 / (2 * z)) + ∫ t in Ioi (0 : ℝ), -2 * (binetWeight t : ℂ) / (z + t) ^ 3 by ring]
  refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
  have hy : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hb : ∀ t : ℝ, 0 ≤ t → ‖-2 * (binetWeight t : ℂ) / (z + t) ^ 3‖ ≤
      (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ := by
    intro t ht
    have h1 : 1 + t ≤ ‖z + t‖ := by
      have := re_le_norm (z + t); simp at this; linarith
    have h2 : ‖z‖ ≤ ‖z + t‖ := norm_le_norm_add_ofReal (by linarith) ht
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (binetWeight_nonneg t), norm_pow]
    have hw := binetWeight_le t
    have hden : ‖z‖ * (1 + t) ^ 2 ≤ ‖z + t‖ ^ 3 := by
      rw [show ‖z + t‖ ^ 3 = ‖z + t‖ * ‖z + t‖ ^ 2 by ring]
      exact mul_le_mul h2 (pow_le_pow_left₀ (by linarith) h1 2) (by positivity) (norm_nonneg _)
    rw [div_le_iff₀ (by have := hy.trans_le h2; positivity)]
    calc 2 * binetWeight t ≤ 2 * (1 / 8) := by linarith
      _ = 1 / (4 * ‖z‖) * ((1 + t) ^ 2)⁻¹ * (‖z‖ * (1 + t) ^ 2) := by
        field_simp; norm_num
      _ ≤ _ := by gcongr
  have hint : ∫ t in Ioi (0 : ℝ), (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ = 1 / (4 * ‖z‖) := by
    rw [integral_const_mul]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t : ℝ => -(1 + t)⁻¹)
      (f' := fun t : ℝ => ((1 + t) ^ 2)⁻¹) (a := 0) (m := 0)
      ((continuous_const.add continuous_id).continuousAt.inv₀
        (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg.continuousWithinAt
      (fun t ht => by
        have : (1 + t) ≠ 0 := by simp at ht; linarith
        convert ((((hasDerivAt_id t).const_add 1).inv this).neg) using 1
        · ext; simp
        · simp; ring)
      integrableOn_recip_one_add_sq
      (by
        have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
        rw [neg_zero] at this
        exact this)
    rw [h]; norm_num
  calc _ ≤ ∫ t in Ioi (0 : ℝ), (1 / (4 * ‖z‖)) * ((1 + t) ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrableOn_recip_one_add_sq.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t (le_of_lt ht))
    _ = _ := hint

/-- `‖ψ(m+1)‖ ≤ m + 2` for natural `m`. -/
private theorem norm_digamma_nat_add_one_le (m : ℕ) : ‖Complex.digamma ((m : ℂ) + 1)‖ ≤ m + 2 := by
  rw [Complex.digamma_nat_add_one]
  have h1 : (0 : ℝ) ≤ harmonic m := by
    rw [harmonic]; push_cast; positivity
  have h2 : (harmonic m : ℝ) ≤ 1 + m := by
    have := harmonic_le_one_add_log m
    have := Real.log_le_sub_one_of_pos (x := m)
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · linarith [this (by exact_mod_cast hm)]
  have h3 := Real.one_half_lt_eulerMascheroniConstant
  have h4 := Real.eulerMascheroniConstant_lt_two_thirds
  rw [show ((harmonic m : ℚ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) =
    (((harmonic m : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- `‖∏ xⱼ‖ ≤ Rᵏ k!` and `‖∏ xⱼ - ∏ yⱼ‖ ≤ k Rᵏ k! δ` when `‖xⱼ‖, ‖yⱼ‖ ≤ R (j+1)` and
`‖xⱼ - yⱼ‖ ≤ R (j+1) δ`. -/
private theorem norm_prod_sub_prod_le_factorial {x y : ℕ → ℂ} {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hx : ∀ j : ℕ, ‖x j‖ ≤ R * (j + 1)) (hy : ∀ j : ℕ, ‖y j‖ ≤ R * (j + 1))
    (hxy : ∀ j : ℕ, ‖x j - y j‖ ≤ R * (j + 1) * δ) (k : ℕ) :
    ‖∏ j ∈ Finset.range k, x j‖ ≤ R ^ k * k ! ∧
      ‖∏ j ∈ Finset.range k, x j - ∏ j ∈ Finset.range k, y j‖ ≤ k * R ^ k * k ! * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ R ^ k * k ! * (R * (k + 1)) := by gcongr; exact hx k
        _ = _ := by push_cast [Nat.factorial_succ]; ring
    · rw [show (∏ j ∈ Finset.range k, x j) * x k - (∏ j ∈ Finset.range k, y j) * y k =
        (∏ j ∈ Finset.range k, x j) * (x k - y k) +
          (∏ j ∈ Finset.range k, x j - ∏ j ∈ Finset.range k, y j) * y k by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ R ^ k * k ! * (R * (k + 1) * δ) + k * R ^ k * k ! * δ * (R * (k + 1)) := by
            gcongr; exacts [hxy k, hy k]
        _ = _ := by push_cast [Nat.factorial_succ]; ring

/-- `‖λ - ψ(1+k) - ψ(n+k+1)‖ ≤ ‖λ‖ + n + 2k + 4`. -/
private theorem norm_lam_sub_digamma_le (lam : ℂ) (n k : ℕ) :
    ‖lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)‖ ≤ ‖lam‖ + n + 2 * k + 4 := by
  have h1 := norm_digamma_nat_add_one_le k
  have h2 := norm_digamma_nat_add_one_le (n + k)
  rw [show ((n + k : ℕ) : ℝ) = n + k by push_cast; ring] at h2
  rw [add_comm (1 : ℂ), show (n : ℂ) + k + 1 = ((n + k : ℕ) : ℂ) + 1 by push_cast; ring]
  have := norm_sub_le (lam - Complex.digamma ((k : ℂ) + 1))
    (Complex.digamma (((n + k : ℕ) : ℂ) + 1))
  have := norm_sub_le lam (Complex.digamma ((k : ℂ) + 1))
  linarith

/-- The terms of the confluent limit series are bounded by `(‖λ‖ + n + 12) (4R)ᵏ/k!`. -/
private theorem norm_tricomi_limit_term_le {w lam : ℂ} {R : ℝ} (n k : ℕ) (hR : ‖w‖ + 1 ≤ R) :
    ‖w ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
        (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1))‖ ≤
      (‖lam‖ + n + 12) * (4 * R) ^ k / k ! := by
  have hfac : (1 : ℝ) ≤ (k ! : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  have hQb : (k ! : ℝ) ≤ ‖pochhammer (n + 1 : ℂ) k * (k ! : ℂ)‖ := by
    rw [norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (by positivity)
      (hfac.trans (factorial_le_norm_pochhammer_nat_add_one n k))
  have hD := norm_lam_sub_digamma_le lam n k
  have hk : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h4 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hw : ‖w‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  rw [norm_mul, norm_div, norm_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀
    ((by positivity : (0 : ℝ) < k !).trans_le hQb) (by positivity)]
  have hL : (0 : ℝ) ≤ ‖lam‖ + n := by positivity
  have hD' : ‖lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)‖ ≤
      (‖lam‖ + n + 12) * 4 ^ k := by nlinarith [mul_le_mul_of_nonneg_left h4 hL]
  have hR0 : 0 ≤ R := by linarith [norm_nonneg w]
  calc ‖w‖ ^ k * ‖lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1)‖ * k ! ≤
      R ^ k * ((‖lam‖ + n + 12) * 4 ^ k) * ‖pochhammer (n + 1 : ℂ) k * (k ! : ℂ)‖ := by
        gcongr
    _ = _ := by ring

/-- `‖(a)ₖ zᵏ‖ ≤ Rᵏ k!` and `‖(a)ₖ zᵏ - wᵏ‖ ≤ k Rᵏ k! δ` when `‖az - w‖, ‖z‖ ≤ δ ≤ 1` and
`‖w‖ + 1 ≤ R`. -/
private theorem norm_pochhammer_mul_pow_sub_le {a z w : ℂ} {R δ : ℝ} (k : ℕ)
    (hR : ‖w‖ + 1 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : ‖a * z - w‖ ≤ δ) (hz : ‖z‖ ≤ δ) :
    ‖pochhammer a k * z ^ k‖ ≤ R ^ k * k ! ∧
      ‖pochhammer a k * z ^ k - w ^ k‖ ≤ k * R ^ k * k ! * δ := by
  have hR1 : 1 ≤ R := by linarith [norm_nonneg w]
  have hx : ∀ j : ℕ, ‖(a + j) * z‖ ≤ R * (j + 1) := fun j => by
    calc ‖(a + j) * z‖ = ‖(a * z - w) + w + (j : ℂ) * z‖ := by ring_nf
      _ ≤ δ + ‖w‖ + j * δ := by
        refine (norm_add₃_le).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        gcongr
      _ ≤ R * (j + 1) := by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hy : ∀ j : ℕ, ‖w‖ ≤ R * (j + 1) := fun j => by
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j), norm_nonneg w]
  have hxy : ∀ j : ℕ, ‖(a + j) * z - w‖ ≤ R * (j + 1) * δ := fun j => by
    calc ‖(a + j) * z - w‖ = ‖(a * z - w) + (j : ℂ) * z‖ := by ring_nf
      _ ≤ δ + j * δ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        gcongr
      _ ≤ R * (j + 1) * δ := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hR1)
          (by positivity : (0 : ℝ) ≤ j + 1)) hδ]
  have h := norm_prod_sub_prod_le_factorial (by linarith) hδ hx hy hxy k
  simp only [Finset.prod_const, Finset.card_range] at h
  rwa [← pochhammer_mul_pow] at h

/-- `‖(log a + log z - λ) + (ψ(a) - log a) + ∑_{j<k} (a+j)⁻¹‖ ≤ (k+2) δ`. -/
private theorem norm_digamma_error_le {a z lam : ℂ} {δ : ℝ} (k : ℕ) (hre : 1 ≤ a.re)
    (hlam : ‖log a + log z - lam‖ ≤ δ) (hD : ‖Complex.digamma a - log a‖ ≤ δ)
    (ha : ‖a‖⁻¹ ≤ δ) :
    ‖(log a + log z - lam) + (Complex.digamma a - log a) + ∑ j ∈ Finset.range k, (a + j)⁻¹‖ ≤
      (k + 2) * δ := by
  have hk0 : ∀ m : ℕ, a + m ≠ 0 := fun m hm => by
    have := congrArg re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have ha0 : a ≠ 0 := by simpa using hk0 0
  have hsum : ‖∑ j ∈ Finset.range k, (a + j)⁻¹‖ ≤ k * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => δ) fun j _ => ?_).trans
      (by simp))
    rw [norm_inv]
    exact (inv_anti₀ (norm_pos_iff.2 ha0)
      (norm_le_norm_add_ofReal (by linarith) (Nat.cast_nonneg j))).trans ha
  have := norm_add₃_le (a := log a + log z - lam) (b := Complex.digamma a - log a)
    (c := ∑ j ∈ Finset.range k, (a + j)⁻¹)
  linarith

/-- The difference of the `k`-th terms of the logarithmic series of `U(a, n+1, z)` and of its
confluent limit, in terms of the errors `δ` of `az ≈ w`, `log a + log z ≈ λ`, `ψ(a) ≈ log a`. -/
private theorem norm_tricomi_term_sub_le {a z w lam : ℂ} {R δ : ℝ} (n k : ℕ) (hre : 1 ≤ a.re)
    (hR : ‖w‖ + 1 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : ‖a * z - w‖ ≤ δ) (hz : ‖z‖ ≤ δ) (hlam : ‖log a + log z - lam‖ ≤ δ)
    (hD : ‖Complex.digamma a - log a‖ ≤ δ) (ha : ‖a‖⁻¹ ≤ δ) :
    ‖pochhammer a k / (pochhammer (n + 1 : ℂ) k * k !) * z ^ k *
        (log z + Complex.digamma (a + k) - Complex.digamma (1 + k) -
          Complex.digamma (n + k + 1)) -
      w ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
        (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1))‖ ≤
      (‖lam‖ + n + 12) * (4 * R) ^ k / k ! * δ := by
  obtain ⟨hP1, hP2⟩ := norm_pochhammer_mul_pow_sub_le k hR hδ hδ1 hw hz
  set E := (log a + log z - lam) + (Complex.digamma a - log a) +
    ∑ j ∈ Finset.range k, (a + j)⁻¹ with hEdef
  have hE : ‖E‖ ≤ (k + 2) * δ := norm_digamma_error_le k hre hlam hD ha
  set D := lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1) with hDdef
  have hDb : ‖D‖ ≤ ‖lam‖ + n + 2 * k + 4 := norm_lam_sub_digamma_le lam n k
  have hDD : log z + Complex.digamma (a + k) - Complex.digamma (1 + k) -
      Complex.digamma (n + k + 1) = D + E := by
    rw [Complex.digamma_apply_add_nat (fun m hm => by
      have := congrArg re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]),
      hDdef, hEdef]
    ring
  set Q := pochhammer (n + 1 : ℂ) k * k ! with hQ
  have hQb : (k ! : ℝ) * k ! ≤ ‖Q‖ := by
    rw [hQ, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (factorial_le_norm_pochhammer_nat_add_one n k)
      (by positivity)
  have hfac : (0 : ℝ) < k ! := by positivity
  rw [hDD, show pochhammer a k / Q * z ^ k * (D + E) - w ^ k / Q * D =
    ((pochhammer a k * z ^ k - w ^ k) * D + pochhammer a k * z ^ k * E) / Q by ring, norm_div]
  have hR0 : 0 ≤ R := by linarith [norm_nonneg w]
  have hRk : (0 : ℝ) ≤ R ^ k := pow_nonneg hR0 k
  have hnum : ‖(pochhammer a k * z ^ k - w ^ k) * D + pochhammer a k * z ^ k * E‖ ≤
      k * R ^ k * k ! * δ * (‖lam‖ + n + 2 * k + 4) + R ^ k * k ! * ((k + 2) * δ) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul hP2 hDb (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hRk) (Nat.cast_nonneg _)) hδ)
    · exact mul_le_mul hP1 hE (norm_nonneg _) (mul_nonneg hRk (Nat.cast_nonneg _))
  have hk4 : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by
    have : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k : ℝ) + 1) ^ 2 ≤ (2 ^ k) ^ 2 := by gcongr
      _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hL : (0 : ℝ) ≤ ‖lam‖ + n := by positivity
  rw [div_le_iff₀ (hfac.trans_le (le_mul_of_one_le_left hfac.le (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))) |>.trans_le hQb)]
  calc _ ≤ k * R ^ k * k ! * δ * (‖lam‖ + n + 2 * k + 4) + R ^ k * k ! * ((k + 2) * δ) := hnum
    _ ≤ (‖lam‖ + n + 12) * (4 ^ k * R ^ k) / k ! * δ * (k ! * k !) := by
      rw [show (‖lam‖ + n + 12) * (4 ^ k * R ^ k) / k ! * δ * (k ! * k !) =
        (‖lam‖ + n + 12) * 4 ^ k * (R ^ k * k ! * δ) by field_simp]
      have hX : 0 ≤ R ^ k * k ! * δ := by positivity
      have hk : (k : ℝ) ≤ 4 ^ k := by nlinarith
      have hb : (k : ℝ) * (‖lam‖ + n + 2 * k + 4) + (k + 2) ≤ (‖lam‖ + n + 12) * 4 ^ k := by
        nlinarith [mul_le_mul_of_nonneg_left hk hL]
      have := mul_le_mul_of_nonneg_left hb hX
      linarith
    _ ≤ _ := by
      rw [mul_pow]
      gcongr

end RateHelpers

section CoulombRate

/-- `f(1/η) - f(0) = O(1/η)` as `η → -∞` for `f` differentiable at `0`. -/
private theorem isBigO_comp_inv_sub {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    (fun η : ℝ => f ((η⁻¹ : ℝ) : ℂ) - f 0) =O[atBot] (fun η : ℝ => η⁻¹) := by
  have h := hf.hasDerivAt.isBigO_sub
  have ht : Tendsto (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) atBot (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atBot_zero
    rwa [ofReal_zero] at this
  refine (h.comp_tendsto ht).trans (IsBigO.of_bound 1 (Eventually.of_forall fun η => ?_))
  simp

/-- `‖log(ℓ+1+iη) + log(-2ic/η) - (log(-2c) - iπ)‖ ≤ 2(ℓ+1)/|η|` for `c, η < 0`. -/
private theorem norm_log_add_log_coulomb_sub_le (ℓ : ℕ) {c η : ℝ} (hc : c < 0) (hη : η < 0) :
    ‖log ((ℓ : ℂ) + 1 + I * η) + log (-2 * I * ((c / η : ℝ) : ℂ)) -
      ((Real.log (-2 * c) : ℂ) - π * I)‖ ≤ 2 * (ℓ + 1) * |η|⁻¹ := by
  set a : ℂ := (ℓ : ℂ) + 1 + I * η with ha
  have hρ : 0 < c / η := div_pos_of_neg_of_neg hc hη
  have hre : a.re = ℓ + 1 := by simp [ha]
  have him : a.im = η := by simp [ha]
  have hn2 : ‖a‖ ^ 2 = (ℓ + 1) ^ 2 + η ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hre, him]; ring
  have hna : -η < ‖a‖ := by nlinarith [norm_nonneg a]
  have hna2 : ‖a‖ ≤ ℓ + 1 - η := by nlinarith [norm_nonneg a]
  have ha0 : 0 < ‖a‖ := by linarith
  rw [log_neg_two_I_mul hρ, abs_of_neg hη]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hre' : (log a + ((Real.log (2 * (c / η)) : ℂ) - π / 2 * I) -
      ((Real.log (-2 * c) : ℂ) - π * I)).re = Real.log (‖a‖ / -η) := by
    simp only [sub_re, add_re, log_re, ofReal_re, mul_re, I_re, I_im, mul_zero, mul_one,
      sub_zero, ofReal_im]
    rw [Real.log_div ha0.ne' (by linarith), show 2 * (c / η) = (-2 * c) / -η by
      field_simp, Real.log_div (by linarith) (by linarith)]
    norm_num
    ring
  have him' : (log a + ((Real.log (2 * (c / η)) : ℂ) - π / 2 * I) -
      ((Real.log (-2 * c) : ℂ) - π * I)).im = Real.arccos (-η / ‖a‖) := by
    simp only [sub_im, add_im, log_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one,
      ofReal_re, div_ofNat_im, div_ofNat_re]
    rw [arg_of_re_nonneg (by rw [hre]; positivity), him, Real.arccos_eq_pi_div_two_sub_arcsin,
      neg_div, Real.arcsin_neg]
    norm_num
    ring
  rw [hre', him']
  have hq : 1 ≤ ‖a‖ / -η := by rw [le_div_iff₀ (by linarith)]; linarith
  have hlog : |Real.log (‖a‖ / -η)| ≤ (ℓ + 1) * (-η)⁻¹ := by
    rw [abs_of_nonneg (Real.log_nonneg hq)]
    refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq)).trans ?_
    rw [div_sub_one (by linarith), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (by linarith))
  have hx : 0 < -η / ‖a‖ := div_pos (by linarith) ha0
  have hac : Real.arccos (-η / ‖a‖) = Real.arctan ((ℓ + 1) * (-η)⁻¹) := by
    rw [Real.arccos_eq_arctan hx]
    congr 1
    have h1 : 1 - (-η / ‖a‖) ^ 2 = ((ℓ + 1) / ‖a‖) ^ 2 := by
      field_simp; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
  have hpos : 0 ≤ (ℓ + 1) * (-η)⁻¹ := by
    have : 0 < -η := by linarith
    positivity
  have harc : |Real.arccos (-η / ‖a‖)| ≤ (ℓ + 1) * (-η)⁻¹ := by
    rw [hac, abs_of_nonneg (Real.arctan_nonneg.2 hpos)]
    exact Real.arctan_le_self hpos
  linarith

/-- The parameter errors at `a = ℓ+1+iη`, `z = -2ic/η`, `w = 2c` for `η ≤ -M`. -/
private theorem coulomb_param_bounds (ℓ : ℕ) {c η : ℝ} (hη : η < 0) :
    ‖((ℓ : ℂ) + 1 + I * η) * (-2 * I * ((c / η : ℝ) : ℂ)) - 2 * c‖ ≤
        2 * |c| * (ℓ + 1) * |η|⁻¹ ∧
      ‖-2 * I * ((c / η : ℝ) : ℂ)‖ ≤ 2 * |c| * |η|⁻¹ ∧
      ‖Complex.digamma ((ℓ : ℂ) + 1 + I * η) - log ((ℓ : ℂ) + 1 + I * η)‖ ≤ |η|⁻¹ ∧
      ‖(ℓ : ℂ) + 1 + I * η‖⁻¹ ≤ |η|⁻¹ := by
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη.ne
  have hηa : 0 < |η| := abs_pos.2 hη.ne
  have hna : |η| ≤ ‖(ℓ : ℂ) + 1 + I * η‖ := by
    simpa using abs_im_le_norm ((ℓ : ℂ) + 1 + I * η)
  have hinv : ‖(ℓ : ℂ) + 1 + I * η‖⁻¹ ≤ |η|⁻¹ := inv_anti₀ hηa hna
  refine ⟨?_, ?_, ?_, hinv⟩
  · rw [show ((ℓ : ℂ) + 1 + I * η) * (-2 * I * ((c / η : ℝ) : ℂ)) - 2 * c =
      (-2 * I * c * (ℓ + 1) : ℂ) * ((η⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp; linear_combination (-(c * η) : ℂ) * I_sq]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_inv]
    gcongr
    rw [show (-2 * I * c * (ℓ + 1) : ℂ) = ((-2 * c * (ℓ + 1) : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < ℓ + 1)]
    norm_num
  · rw [show (-2 * I * ((c / η : ℝ) : ℂ)) = ((-2 * (c / η) : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_div]
    rw [div_eq_mul_inv]
    norm_num [mul_assoc]
  · refine (norm_digamma_sub_log_le (by simp)).trans ?_
    have h0 : 0 < ‖(ℓ : ℂ) + 1 + I * η‖ := hηa.trans_le hna
    calc 1 / (2 * ‖(ℓ : ℂ) + 1 + I * η‖) + 1 / (4 * ‖(ℓ : ℂ) + 1 + I * η‖) =
        3 / 4 * ‖(ℓ : ℂ) + 1 + I * η‖⁻¹ := by field_simp; norm_num
      _ ≤ 1 * |η|⁻¹ := by gcongr; norm_num
      _ = _ := one_mul _

/-- The series part of DLMF 13.2.9 for `U(ℓ+1+iη, 2ℓ+2, -2ic/η)` converges to its confluent
limit with error `O(1/η)` as `η → -∞` (`c < 0`). -/
private theorem isBigO_tricomi_series_coulomb (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => ∑' k : ℕ, pochhammer ((ℓ : ℂ) + 1 + I * η) k /
        (pochhammer ((2 * ℓ + 1 : ℕ) + 1 : ℂ) k * k !) * (-2 * I * ((c / η : ℝ) : ℂ)) ^ k *
        (log (-2 * I * ((c / η : ℝ) : ℂ)) + Complex.digamma ((ℓ : ℂ) + 1 + I * η + k) -
          Complex.digamma (1 + k) - Complex.digamma ((2 * ℓ + 1 : ℕ) + k + 1)) -
      ∑' k : ℕ, (2 * c : ℂ) ^ k / (pochhammer ((2 * ℓ + 1 : ℕ) + 1 : ℂ) k * k !) *
        (((Real.log (-2 * c) : ℂ) - π * I) - Complex.digamma (1 + k) -
          Complex.digamma ((2 * ℓ + 1 : ℕ) + k + 1)))
      =O[atBot] (fun η : ℝ => η⁻¹) := by
  set n := 2 * ℓ + 1
  set lam : ℂ := (Real.log (-2 * c) : ℂ) - π * I
  set R : ℝ := ‖(2 * c : ℂ)‖ + 1
  set M : ℝ := 2 * (|c| + 1) * (ℓ + 2)
  set b : ℕ → ℝ := fun k => (‖lam‖ + n + 12) * (4 * R) ^ k / (k ! : ℝ)
  have hb : Summable b := by
    simpa [b, mul_div_assoc] using
      (Real.summable_pow_div_factorial (4 * R)).mul_left (‖lam‖ + n + 12)
  have hT : Summable (fun k : ℕ => (2 * c : ℂ) ^ k / (pochhammer (n + 1 : ℂ) k * k !) *
      (lam - Complex.digamma (1 + k) - Complex.digamma (n + k + 1))) :=
    Summable.of_norm_bounded hb fun k => norm_tricomi_limit_term_le n k le_rfl
  have hM1 : 1 ≤ M := by
    have h1 : (0 : ℝ) ≤ |c| * (ℓ + 2) := by positivity
    rw [show M = 2 * (|c| * (ℓ + 2)) + 2 * ℓ + 4 by simp only [M]; ring]
    linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  refine IsBigO.of_bound ((∑' k, b k) * M) ?_
  filter_upwards [eventually_le_atBot (-M)] with η hη
  have hη0 : η < 0 := by linarith
  have hηa : M ≤ |η| := by rw [abs_of_neg hη0]; linarith
  have hηpos : 0 < |η| := by linarith
  set δ := M * |η|⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, ← div_eq_mul_inv, div_le_one hηpos]; exact hηa
  have hi : 0 ≤ |η|⁻¹ := by positivity
  obtain ⟨hw, hz, hD, ha⟩ := coulomb_param_bounds ℓ (c := c) hη0
  have hlam := norm_log_add_log_coulomb_sub_le ℓ hc hη0
  have hM : 2 * |c| * (ℓ + 1) ≤ M ∧ 2 * |c| ≤ M ∧ 2 * (ℓ + 1) ≤ M := by
    simp only [M]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg c, (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hterm := fun k => norm_tricomi_term_sub_le (w := 2 * c) (lam := lam) (R := R) (δ := δ) n k
    (by simp) le_rfl hδ0 hδ1
    (hw.trans (by rw [hδ]; gcongr; exact hM.1))
    (hz.trans (by rw [hδ]; gcongr; exact hM.2.1))
    (hlam.trans (by rw [hδ]; gcongr; exact hM.2.2))
    (hD.trans (by rw [hδ]; exact le_mul_of_one_le_left hi hM1))
    (ha.trans (by rw [hδ]; exact le_mul_of_one_le_left hi hM1))
  have hsd := Summable.of_norm_bounded (hb.mul_right δ) hterm
  have hTη := (hsd.add hT).congr fun k => sub_add_cancel _ _
  rw [← hTη.tsum_sub hT, Real.norm_eq_abs, abs_inv,
    show (∑' k, b k) * M * |η|⁻¹ = (∑' k, b k) * δ by rw [hδ]; ring, ← tsum_mul_right]
  exact tsum_of_norm_bounded (hb.mul_right δ).hasSum hterm


/-- The singular part of DLMF 13.2.9 in product form:
`Γ(x)/Γ(x+n) (1-(x+n)+k)_{n-k} z^{-k} = (-1)^{n-k}/((x+n-k)_k z^k)`. -/
private theorem gamma_div_mul_pochhammer_finite {x z : ℂ} {n k : ℕ} (hk : k ≤ n)
    (hx : ∀ j : ℕ, x ≠ -j) (hz : z ≠ 0) :
    Gamma x / Gamma (x + n) * pochhammer (1 - (x + n) + k) (n - k) * z ^ (-(k : ℂ)) =
      (-1) ^ (n - k) / (pochhammer (x + n - k) k * z ^ k) := by
  have hG := Gamma_add_nat_div_Gamma_eq (n := n) x hx
  have hΓ : Gamma x ≠ 0 := Gamma_ne_zero hx
  have hr := pochhammer_reflect x (n - k)
  rw [show 1 - x - ((n - k : ℕ) : ℂ) = 1 - (x + n) + k by push_cast [hk]; ring] at hr
  have hadd := pochhammer_add x (n - k) k
  rw [Nat.sub_add_cancel hk, show x + ((n - k : ℕ) : ℂ) = x + n - k by push_cast [hk]; ring]
    at hadd
  have hp0 := pochhammer_ne_zero_of_not_neg_nat hx (n - k)
  have hpk : pochhammer (x + n - k) k ≠ 0 := by
    intro h
    have := pochhammer_ne_zero_of_not_neg_nat hx n
    rw [hadd, h, mul_zero] at this
    exact this rfl
  rw [div_eq_iff hΓ, ← pochhammer_def, hadd] at hG
  rw [hG, hr, cpow_neg, cpow_natCast]
  field_simp


/-- The singular part of DLMF 13.2.9 for `U(ℓ+1+iη, 2ℓ+2, -2ic/η)` as a function of
`t = 1/η`. -/
private def tricomiFinite (ℓ : ℕ) (c : ℝ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (2 * ℓ + 1), ((k - 1)! : ℂ) / ((2 * ℓ + 1 - k)! : ℂ) *
    ((-1) ^ (2 * ℓ + 1 - k) /
      ∏ j ∈ Finset.range k, (2 * c - 2 * I * c * ((ℓ : ℂ) + 1 - k + j) * t))

/-- `tricomiFinite` is differentiable at `t = 0` (`c ≠ 0`). -/
private theorem differentiableAt_tricomiFinite (ℓ : ℕ) {c : ℝ} (hc : c ≠ 0) :
    DifferentiableAt ℂ (tricomiFinite ℓ c) 0 := by
  unfold tricomiFinite
  refine DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul
    ((differentiableAt_const _).div (by fun_prop) ?_)
  rw [Finset.prod_ne_zero_iff]
  intro j _
  simpa using hc

/-- DLMF 13.2.9 for `Γ(a-n) U(a, n+1, z)` at `a = ℓ+1+iη`, `n = 2ℓ+1`, `z = -2ic/η`. -/
private theorem Gamma_mul_kummerU_coulomb_eq (ℓ : ℕ) {c η : ℝ} (hc : c < 0) (hη : η < 0) :
    Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) *
      kummerU ((ℓ : ℂ) + 1 + I * η) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ)) =
    (-1 : ℂ) ^ (2 * ℓ + 1 + 1) / ((2 * ℓ + 1)! : ℂ) *
      ∑' k : ℕ, pochhammer ((ℓ : ℂ) + 1 + I * η) k /
        (pochhammer ((2 * ℓ + 1 : ℕ) + 1 : ℂ) k * k !) * (-2 * I * ((c / η : ℝ) : ℂ)) ^ k *
        (log (-2 * I * ((c / η : ℝ) : ℂ)) + Complex.digamma ((ℓ : ℂ) + 1 + I * η + k) -
          Complex.digamma (1 + k) - Complex.digamma ((2 * ℓ + 1 : ℕ) + k + 1)) +
      tricomiFinite ℓ c ((η⁻¹ : ℝ) : ℂ) := by
  set n := 2 * ℓ + 1
  set a : ℂ := (ℓ : ℂ) + 1 + I * η
  set z : ℂ := -2 * I * ((c / η : ℝ) : ℂ)
  have hρ : 0 < c / η := div_pos_of_neg_of_neg hc hη
  have hzs : z ∈ slitPlane := neg_two_I_mul_mem_slitPlane hρ
  have hx : ∀ j : ℕ, a - n ≠ -j := fun j h => by
    have := congrArg im h
    simp [a] at this
    exact hη.ne this
  have hΓ := Gamma_ne_zero hx
  rw [kummerU_nat_denom a n hzs hx, mul_add, Finset.mul_sum, tricomiFinite, Finset.mul_sum]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := (Finset.mem_Icc.1 hk).2
    have h := gamma_div_mul_pochhammer_finite hkn hx (slitPlane_ne_zero hzs)
    rw [sub_add_cancel] at h
    have hp : pochhammer (a - k) k * z ^ k =
        ∏ j ∈ Finset.range k, (2 * c - 2 * I * c * ((ℓ : ℂ) + 1 - k + j) * ((η⁻¹ : ℝ) : ℂ)) := by
      rw [pochhammer_mul_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη.ne
      simp only [a, z]
      push_cast
      field_simp
      linear_combination (-(c * η) : ℂ) * I_sq
    rw [← hp, ← h]
    ring

/-- `H^+_ℓ(η,ρ) (2ℓ+1)! C_ℓ(η) = 2^{2ℓ+1} (-1)^ℓ (-i) (a-n)_n ρ^{ℓ+1} e^{iρ} Γ(a-n) U(a, n+1, -2iρ)`
with `a = ℓ+1+iη`, `n = 2ℓ+1`. -/
private theorem coulombHPlus_mul_coulombC_eq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ * (((2 * ℓ + 1)! * coulombC ℓ η : ℝ) : ℂ) =
      2 ^ (2 * ℓ + 1) * (-1) ^ ℓ * (-I) *
        pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) (2 * ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1) *
        exp (I * ρ) * (Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) *
          kummerU ((ℓ : ℂ) + 1 + I * η) (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ρ)) := by
  set x : ℂ := (ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)
  have hx : ∀ j : ℕ, x ≠ -j := fun j h => hη (by simpa [x] using congrArg im h)
  have hG := Gamma_add_nat_div_Gamma_eq (n := 2 * ℓ + 1) x hx
  rw [show x + ((2 * ℓ + 1 : ℕ) : ℂ) = (ℓ : ℂ) + 1 + I * η by simp [x],
    div_eq_iff (Gamma_ne_zero hx), ← pochhammer_def] at hG
  rw [coulombHPlus_eq ℓ η hρ, coulombAPlus, coulombC,
    show (((2 * ℓ + 1 : ℕ) : ℂ) + 1) = 2 * ℓ + 2 by push_cast; ring]
  have hn := norm_mul_exp_arg_mul_I (Gamma ((ℓ : ℂ) + 1 + I * η))
  rw [mul_comm _ I] at hn
  have he : exp (η * π / 2) * exp (-(η * π / 2)) = 1 := by rw [← exp_add]; simp
  have hf : (((2 * ℓ + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [coulombSigma_def]
  push_cast at hf ⊢
  field_simp
  linear_combination (-(2 : ℂ) ^ (2 * ℓ + 1) * (ρ : ℂ) ^ (ℓ + 1) *
    kummerU (↑ℓ + 1 + I * ↑η) ((↑ℓ + 1) * 2) (-(I * 2 * ↑ρ))) *
    (exp (I * ↑(Gamma (↑ℓ + 1 + I * ↑η)).arg) * ‖Gamma (↑ℓ + 1 + I * ↑η)‖ * he + hn + hG)

/-- The prefactor of `Γ(a-n) U(a, n+1, -2ic/η)` in `H^+_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ`, as a
function of `t = 1/η`. -/
private def coulombPrefactor (ℓ : ℕ) (c : ℝ) (t : ℂ) : ℂ :=
  2 ^ (2 * ℓ + 1) * (-1) ^ ℓ * (-I) * (c : ℂ) ^ (ℓ + 1) *
    (∏ j ∈ Finset.range (2 * ℓ + 1), (I + ((ℓ : ℂ) + 1 - (2 * ℓ + 1 : ℕ) + j) * t)) *
    exp (I * c * t)

/-- `coulombPrefactor` is differentiable. -/
private theorem differentiable_coulombPrefactor (ℓ : ℕ) (c : ℝ) :
    Differentiable ℂ (coulombPrefactor ℓ c) := by
  unfold coulombPrefactor
  fun_prop

/-- `H^+_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ = p(1/η) Γ(a-n) U(a, n+1, -2ic/η)`. -/
private theorem coulombHPlus_mul_eq_prefactor (ℓ : ℕ) {c η : ℝ} (hρ : 0 < c / η) :
    coulombHPlus ℓ η (c / η) * (((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ : ℝ) : ℂ) =
      coulombPrefactor ℓ c ((η⁻¹ : ℝ) : ℂ) *
        (Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) * kummerU ((ℓ : ℂ) + 1 + I * η)
          (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ))) := by
  have hη : η ≠ 0 := fun h => by simp [h] at hρ
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  have h := coulombHPlus_mul_coulombC_eq ℓ hη hρ
  have hP : pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) (2 * ℓ + 1) *
      ((η⁻¹ : ℝ) : ℂ) ^ (2 * ℓ + 1) = ∏ j ∈ Finset.range (2 * ℓ + 1),
        (I + ((ℓ : ℂ) + 1 - (2 * ℓ + 1 : ℕ) + j) * ((η⁻¹ : ℝ) : ℂ)) := by
    rw [pochhammer_mul_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    field_simp
    ring
  rw [show (((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ : ℝ) : ℂ) =
    (((2 * ℓ + 1)! * coulombC ℓ η : ℝ) : ℂ) / (η : ℂ) ^ ℓ by push_cast; ring, ← mul_div_assoc, h,
    coulombPrefactor, ← hP]
  generalize Gamma ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) * kummerU ((ℓ : ℂ) + 1 + I * η)
    (((2 * ℓ + 1 : ℕ) : ℂ) + 1) (-2 * I * ((c / η : ℝ) : ℂ)) = GU
  generalize pochhammer ((ℓ : ℂ) + 1 + I * η - (2 * ℓ + 1 : ℕ)) (2 * ℓ + 1) = P
  push_cast
  rw [show I * (c : ℂ) * (η : ℂ)⁻¹ = I * ((c : ℂ) / η) by ring]
  field_simp
  have hk : (η : ℂ) ^ ℓ * ((η : ℂ)⁻¹) ^ (ℓ * 2) = ((η : ℂ)⁻¹) ^ ℓ := by
    rw [show ℓ * 2 = ℓ + ℓ by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hη',
      one_pow, one_mul]
  linear_combination ((c : ℂ) * (c : ℂ) ^ ℓ * P * (η : ℂ)⁻¹ * GU) * hk

/-- **The rate of the `G` limit of DLMF 33.10.7**: as `η → -∞` with `ηρ = c < 0` fixed,
`G_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ` converges with error `O(1/η)`. -/
theorem exists_isBigO_coulombG_mul_eta_atBot (ℓ : ℕ) {c : ℝ} (hc : c < 0) :
    ∃ L : ℝ, (fun η : ℝ => coulombG ℓ η (c / η) * ((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ) - L)
      =O[atBot] (fun η : ℝ => η⁻¹) := by
  have hS := isBigO_tricomi_series_coulomb ℓ hc
  set Sinf : ℂ := ∑' k : ℕ, (2 * c : ℂ) ^ k / (pochhammer ((2 * ℓ + 1 : ℕ) + 1 : ℂ) k * k !) *
    (((Real.log (-2 * c) : ℂ) - π * I) - Complex.digamma (1 + k) -
      Complex.digamma ((2 * ℓ + 1 : ℕ) + k + 1))
  set κ : ℂ := (-1 : ℂ) ^ (2 * ℓ + 1 + 1) / ((2 * ℓ + 1)! : ℂ)
  set Φ : ℂ → ℂ := fun t => coulombPrefactor ℓ c t * (κ * Sinf + tricomiFinite ℓ c t) with hΦ
  refine ⟨(Φ 0).re, ?_⟩
  have ht : Tendsto (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) atBot (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atBot_zero
    rwa [ofReal_zero] at this
  have hp : (fun η : ℝ => coulombPrefactor ℓ c ((η⁻¹ : ℝ) : ℂ)) =O[atBot] (fun _ => (1 : ℝ)) :=
    (((differentiable_coulombPrefactor ℓ c).continuous.tendsto 0).comp ht).isBigO_one ℝ
  have h1 := (hp.mul (hS.const_mul_left κ)).congr_right fun η => one_mul η⁻¹
  have h2 := isBigO_comp_inv_sub (f := Φ)
    (((differentiable_coulombPrefactor ℓ c) 0).mul
      ((differentiableAt_const _).add (differentiableAt_tricomiFinite ℓ hc.ne)))
  have hW := h1.add h2
  refine (IsBigO.of_bound 1 ?_).trans hW
  filter_upwards [eventually_lt_atBot 0] with η hη
  have hρ : 0 < c / η := div_pos_of_neg_of_neg hc hη
  rw [one_mul, coulombG_def, ← re_mul_ofReal, ← sub_re,
    coulombHPlus_mul_eq_prefactor ℓ hρ, Gamma_mul_kummerU_coulomb_eq ℓ hc hη]
  refine (abs_re_le_norm _).trans (le_of_eq ?_)
  simp only [hΦ]
  congr 1
  push_cast
  ring

/-- `(1+c)/c (-π u Y_1(2u)) - π u Y_3(2u) = 2π Y_0(2u)` for `u = (-2c)^{1/2}`, `c < 0`
(DLMF 10.6.1). -/
private theorem besselY_coulomb_deriv_identity {c : ℝ} (hc : c < 0) :
    (1 + c) / c * (-π * Real.sqrt (-2 * c) * besselY 1 (Real.sqrt (-8 * c))) -
      2 * π * Real.sqrt (-2 * c) * besselY 3 (Real.sqrt (-8 * c)) / 2 =
      2 * π * besselY 0 (Real.sqrt (-8 * c)) := by
  set u : ℝ := Real.sqrt (-2 * c) with hudef
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have h8 : Real.sqrt (-8 * c) = 2 * u := by
    rw [hudef, show -8 * c = 2 ^ 2 * (-2 * c) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hz : ((2 * u : ℝ) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simp [hu0]
  have h1 := besselY_add_sub 1 hz
  have h2 := besselY_add_sub 2 hz
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) - 1 = 0 by norm_num] at h1
  rw [show (2 : ℂ) + 1 = 3 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num] at h2
  have hc' : (c : ℂ) = -(u : ℂ) ^ 2 / 2 := by
    rw [← ofReal_pow, hudef, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
  rw [h8, hc']
  push_cast at h1 h2 ⊢
  field_simp at h1 h2 ⊢
  linear_combination 2 * h1 + (u : ℂ) * h2

/-- `C_0(η)² = 2πη/(e^{2πη} - 1)`, `η ≠ 0`. -/
private lemma coulombC_zero_sq {η : ℝ} (hη : η ≠ 0) :
    coulombC 0 η ^ 2 = 2 * π * η / (Real.exp (π * η) ^ 2 - 1) := by
  rw [coulombC_sq_eq_prod 0 hη, ← Real.exp_nat_mul]
  simp
  ring_nf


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


/-- The limit `L` of `G_ℓ(η, c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ` as `η → -∞` (`c < 0`) is
`-π (-2)^ℓ (-2c)^{1/2} Y_{2ℓ+1}((-8c)^{1/2})`. -/
private theorem coulombG_mul_eta_limit_eq (ℓ : ℕ) {c : ℝ} (hc : c < 0) {L : ℝ}
    (hL : (fun η : ℝ => coulombG ℓ η (c / η) * ((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ) - L)
      =O[atBot] (fun η : ℝ => η⁻¹)) :
    (L : ℂ) = -π * (-2) ^ ℓ *
      (Real.sqrt (-2 * c) * besselY (2 * ℓ + 1) (Real.sqrt (-8 * c))) := by
  have h1 : Tendsto (fun η : ℝ => coulombG ℓ η (c / η) * ((2 * ℓ + 1)! * coulombC ℓ η / η ^ ℓ))
      atBot (𝓝 L) := by
    simpa using (hL.trans_tendsto tendsto_inv_atBot_zero).add_const L
  have hne : (-π * (-2) ^ ℓ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2
    Real.pi_ne_zero)) (pow_ne_zero _ (by norm_num))
  have h3 : Tendsto (fun η : ℝ => (coulombG ℓ η (c / η) : ℂ) /
      ((-π * (-2 * η) ^ ℓ / ((2 * ℓ + 1)! * coulombC ℓ η) : ℝ) : ℂ)) atBot
      (𝓝 ((L : ℂ) / (-π * (-2) ^ ℓ))) := by
    refine (((continuous_ofReal.tendsto _).comp h1).div_const _).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with η hη
    have := (coulombC_pos ℓ η).ne'
    have := hη.ne
    have := Real.pi_ne_zero
    simp only [Function.comp_apply]
    push_cast
    simp only [mul_pow]
    field_simp
  have := tendsto_nhds_unique h3 (tendsto_coulombG_eta_atBot ℓ hc)
  rw [div_eq_iff hne] at this
  rw [this]
  ring

/-- `G_0'(c/η) = (η/C_0) ((1+c)/c A_0 - A_1/2)` with `A_ℓ = G_ℓ(η,c/η) (2ℓ+1)! C_ℓ(η)/η^ℓ`
(DLMF 33.4.4 at `ℓ = 0` and 33.13.2). -/
private theorem deriv_coulombG_zero_eta_eq {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0)
    (hρ : 0 < c / η) :
    deriv (coulombG 0 η) (c / η) = η / coulombC 0 η *
      ((1 + c) / c * (coulombG 0 η (c / η) * ((2 * 0 + 1)! * coulombC 0 η / η ^ 0)) -
        coulombG 1 η (c / η) * ((2 * 1 + 1)! * coulombC 1 η / η ^ 1) / 2) := by
  have h0 := (coulombC_pos 0 η).ne'
  have hR : recurrenceR 1 η = 3 * coulombC 1 η / coulombC 0 η := by
    rw [recurrenceR_eq_coulombC_div 0 η]; norm_num
  rw [deriv_coulombG_upper 0 η hρ, recurrenceS_def, hR]
  norm_num
  field_simp
  ring

/-- `1/C_0(η) → 0` and `(-2πη)^{1/2}/C_0(η) (C_0(η) - (-2πη)^{1/2}) → 0` as `η → -∞`. -/
private theorem tendsto_coulombC_zero_atBot_aux :
    Tendsto (fun η => (coulombC 0 η)⁻¹) atBot (𝓝 0) ∧
      Tendsto (fun η : ℝ => Real.sqrt (-2 * π * η) / coulombC 0 η *
        (coulombC 0 η - Real.sqrt (-2 * π * η))) atBot (𝓝 0) := by
  have hx : Tendsto (fun η : ℝ => -2 * π * η) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (by linarith [Real.pi_pos]) |>.congr fun η => rfl
  have hs : Tendsto (fun η : ℝ => Real.sqrt (-2 * π * η)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp hx
  have hCd := tendsto_coulombC_zero_sub_sqrt_atBot
  have hCtop : Tendsto (fun η => coulombC 0 η) atBot atTop :=
    (hs.atTop_add hCd).congr fun η => by ring
  have hCinv : Tendsto (fun η => (coulombC 0 η)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hCtop
  refine ⟨hCinv, ?_⟩
  have h1 : Tendsto (fun η : ℝ => Real.sqrt (-2 * π * η) / coulombC 0 η) atBot (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hCd.mul hCinv)
    rw [zero_mul, sub_zero] at this
    refine this.congr fun η => ?_
    have := (coulombC_pos 0 η).ne'
    field_simp
    ring
  simpa using h1.mul hCd

/-- `1 = O(|η|^{1/4})` as `η → -∞`. -/
private theorem isBigO_one_abs_rpow_quarter_atBot :
    (fun _ : ℝ => (1 : ℝ)) =O[atBot] (fun η : ℝ => |η| ^ (1 / 4 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg η) _)]
  exact Real.one_le_rpow (by rw [abs_of_neg (by linarith : η < 0)]; linarith) (by norm_num)

/-- **The `G` conjunct of DLMF 33.10.9**: as `η → -∞` with `ηρ = c < 0` fixed,
`G_0' = -(-2πη)^{1/2} Y_0((-8ηρ)^{1/2}) + o(|η|^{1/4})` (derivative in `ρ` at `ρ = c/η`). -/
theorem coulombG_zero_deriv_eta_atBot {c : ℝ} (hc : c < 0) :
    (fun η : ℝ => ((deriv (coulombG 0 η) (c / η) : ℝ) : ℂ) +
        Real.sqrt (-2 * π * η) * besselY 0 (Real.sqrt (-8 * c)))
      =o[atBot] (fun η => |η| ^ (1 / 4 : ℝ)) := by
  obtain ⟨L0, hL0⟩ := exists_isBigO_coulombG_mul_eta_atBot 0 hc
  obtain ⟨L1, hL1⟩ := exists_isBigO_coulombG_mul_eta_atBot 1 hc
  have hY0 := coulombG_mul_eta_limit_eq 0 hc hL0
  have hY1 := coulombG_mul_eta_limit_eq 1 hc hL1
  set Y0 : ℂ := besselY 0 (Real.sqrt (-8 * c))
  set Tinf : ℝ := (1 + c) / c * L0 - L1 / 2 with hTinf
  have hT : (fun η : ℝ => (1 + c) / c *
      (coulombG 0 η (c / η) * ((2 * 0 + 1)! * coulombC 0 η / η ^ 0)) -
        coulombG 1 η (c / η) * ((2 * 1 + 1)! * coulombC 1 η / η ^ 1) / 2 - Tinf)
      =O[atBot] (fun η : ℝ => η⁻¹) := by
    refine ((hL0.const_mul_left ((1 + c) / c)).sub
      (hL1.const_mul_left (1 / 2))).congr_left fun η => ?_
    rw [hTinf]; ring
  have hTc : (Tinf : ℂ) = 2 * π * Y0 := by
    rw [← besselY_coulomb_deriv_identity hc, hTinf]
    push_cast
    rw [hY0, hY1]
    norm_num
    ring
  obtain ⟨hCinv, hB⟩ := tendsto_coulombC_zero_atBot_aux
  -- the rate term
  have hA : Tendsto (fun η : ℝ => ((1 + c) / c *
      (coulombG 0 η (c / η) * ((2 * 0 + 1)! * coulombC 0 η / η ^ 0)) -
        coulombG 1 η (c / η) * ((2 * 1 + 1)! * coulombC 1 η / η ^ 1) / 2 - Tinf) *
        (η / coulombC 0 η)) atBot (𝓝 0) := by
    refine (hT.mul (isBigO_refl (fun η : ℝ => η / coulombC 0 η) atBot)).trans_tendsto
      (hCinv.congr' ?_)
    filter_upwards [eventually_lt_atBot 0] with η hη
    field_simp [hη.ne]
  have hmain := ((continuous_ofReal.tendsto 0).comp hA).add
    (((continuous_ofReal.tendsto 0).comp hB).mul_const Y0)
  rw [ofReal_zero, zero_mul, add_zero] at hmain
  refine ((isLittleO_one_iff ℝ).2 (hmain.congr' ?_)).trans_isBigO
    isBigO_one_abs_rpow_quarter_atBot
  filter_upwards [eventually_lt_atBot 0] with η hη
  have hρ : 0 < c / η := div_pos_of_neg_of_neg hc hη
  have h0 := (coulombC_pos 0 η).ne'
  set s := Real.sqrt (-2 * π * η) with hsdef
  have hs2 : (s : ℂ) ^ 2 = -2 * π * η := by
    rw [← ofReal_pow, hsdef, Real.sq_sqrt (by nlinarith [Real.pi_pos])]; push_cast; ring
  have hC' : (coulombC 0 η : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  simp only [Function.comp_apply]
  rw [deriv_coulombG_zero_eta_eq hc.ne hη.ne hρ]
  push_cast
  rw [hTc]
  field_simp
  rw [show Real.sqrt (-(η * 2 * π)) = s by rw [hsdef]; ring_nf]
  linear_combination (-2 * Y0) * hs2

end CoulombRate

end DLMF.Coulomb
