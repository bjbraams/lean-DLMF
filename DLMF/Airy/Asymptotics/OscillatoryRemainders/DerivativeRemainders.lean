/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.SectorRemainders
public import DLMF.Airy.Asymptotics.OscillatoryForms
public import DLMF.Airy.StieltjesForm
import DLMF.Airy.Asymptotics.OscillatoryRemainders.FunctionRemainders
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Airy.Relations.BesselIJRepresentations
import DLMF.Airy.Basic.Properties

/-!
# Signed oscillatory remainders for Airy derivatives

The binomial remainder of `(1+t)^(1/6)` gives the derivative ray integral and
its signed even and odd bounds. The combined error theorem covers the real
oscillatory Airy families of DLMF §9.7(iii).

## Main results

* `DerivativeRemainders.binom_remainder`.
* `DerivativeRemainders.aiDeriv_ratio`.
* `DerivativeRemainders.oscillatory_even_deriv`.
* `airy_oscillatory_real_error`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology Interval

namespace DLMF.Airy

/-- The binomial coefficients of `(1+t)^{1/6}`: `d_k = (-1)^k (-1/6)_k / k!`. -/
@[expose]
def DerivativeRemainders.d (k : ℕ) : ℝ :=
  (-1) ^ k * (ascPochhammer ℝ k).eval (-1 / 6) / k.factorial

/-- The defining equation of `d`. -/
theorem DerivativeRemainders.d_def (k : ℕ) :
    DerivativeRemainders.d k = (-1) ^ k * (ascPochhammer ℝ k).eval (-1 / 6) / k.factorial := rfl

/-- The binomial coefficient of `(1+t)^{-5/6}` is `(-1)^k (5/6)_k / k!`. -/
theorem DerivativeRemainders.c_eq (k : ℕ) :
    StieltjesBounds.coeff (5 / 6) k = (-1) ^ k * (ascPochhammer ℝ k).eval (5 / 6) /
        k.factorial := by
  have h := StieltjesBounds.gamma_ratio_real k (x := 5 / 6) (by norm_num)
  have g := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  unfold StieltjesBounds.coeff
  rw [Real.Gamma_nat_eq_factorial, ← h]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

/-- `d_0 = 1`. -/
theorem DerivativeRemainders.d_zero : DerivativeRemainders.d 0 = 1 := by
    simp [DerivativeRemainders.d]

/-- The zeroth binomial coefficient of `(1+t)^{-5/6}` is `1`. -/
theorem DerivativeRemainders.c_zero : StieltjesBounds.coeff (5 / 6) 0 = 1 := by
    simp [DerivativeRemainders.c_eq]

/-- `d_{k+1} = c_{k+1} + c_k`, from `(1+t)^{1/6} = (1+t)(1+t)^{-5/6}`. -/
theorem DerivativeRemainders.d_succ (k : ℕ) :
    DerivativeRemainders.d (k + 1) = StieltjesBounds.coeff (5 / 6) (k + 1) +
        StieltjesBounds.coeff (5 / 6) k := by
  rw [DerivativeRemainders.c_eq, DerivativeRemainders.c_eq]
  unfold DerivativeRemainders.d
  have h1 : (ascPochhammer ℝ (k + 1)).eval (-1 / 6) = (-1 / 6) *
      (ascPochhammer ℝ k).eval (5 / 6) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  rw [h1, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- `Σ_{k≤N} d_k t^k = (1+t) Σ_{k≤N} c_k t^k - c_N t^{N+1}`. -/
theorem DerivativeRemainders.sum_id (t : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (DerivativeRemainders.d k : ℂ) * t ^ k =
      (1 + t) * ∑ k ∈ Finset.range (N + 1), (StieltjesBounds.coeff (5 / 6) k : ℂ) * t ^ k -
        (StieltjesBounds.coeff (5 / 6) N : ℂ) * t ^ (N + 1) := by
  induction N with
  | zero => simp [DerivativeRemainders.d_zero, DerivativeRemainders.c_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun k => (StieltjesBounds.coeff (5 / 6) k : ℂ) * t ^ k)
      (N + 1), DerivativeRemainders.d_succ]
    push_cast; ring

/-- The weight `τ^N (1-τ) τ^{-1/6} (1-τ)^{-5/6}` of the `(1+t)^{1/6}` remainder, normalized. -/
@[expose]
def DerivativeRemainders.g (N : ℕ) (τ : ℝ) : ℝ :=
  1 / (Real.Gamma (5 / 6) * Real.Gamma (1 - 5 / 6)) *
      (τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ)

/-- The weight `DerivativeRemainders.g N` is nonnegative on `(0,1)`. -/
theorem DerivativeRemainders.g_nonneg (N : ℕ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : 0 ≤
    DerivativeRemainders.g N τ := by
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 - 5 / 6 by norm_num)
  unfold DerivativeRemainders.g
  exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg hτ.1.le _)
    (by linarith [hτ.2])) (StieltjesBounds.w_nonneg _ hτ))

/-- The weight `DerivativeRemainders.g N` is measurable. -/
theorem DerivativeRemainders.g_measurable (N : ℕ) : Measurable (DerivativeRemainders.g N) := by
  unfold DerivativeRemainders.g StieltjesBounds.w; fun_prop

/-- `τ^N (1-τ) w(τ) = τ^N w(τ) - τ^{N+1} w(τ)`. -/
theorem DerivativeRemainders.g_eq (N : ℕ) {τ : ℝ} :
    τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ = τ ^ N * StieltjesBounds.w (5 / 6) τ -
      τ ^ (N + 1) * StieltjesBounds.w (5 / 6) τ := by ring

/-- `τ^N (1-τ) w_{5/6}(τ)` is integrable on `(0,1)`. -/
theorem DerivativeRemainders.integrableOn_g0 (N : ℕ) :
    IntegrableOn (fun τ : ℝ => τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ) (Ioo 0 1) := by
  have h := (StieltjesBounds.integrableOn_w (a := 5 / 6) (by norm_num) (by norm_num) N).sub
    (StieltjesBounds.integrableOn_w (a := 5 / 6) (by norm_num) (by norm_num) (N + 1))
  exact h.congr_fun (fun τ _ => (DerivativeRemainders.g_eq N).symm) measurableSet_Ioo

/-- The weight `DerivativeRemainders.g N` is integrable on `(0,1)`. -/
theorem DerivativeRemainders.integrableOn_g (N : ℕ) : IntegrableOn
    (DerivativeRemainders.g N) (Ioo 0 1) :=
  (DerivativeRemainders.integrableOn_g0 N).const_mul _

/-- **The `(1+t)^{1/6}` binomial remainder in Stieltjes form**: after `N+1` terms it is
`-(-t)^{N+1} ∫₀¹ g_N(τ) (1+tτ)⁻¹ dτ` with the nonnegative weight `g_N`. -/
theorem DerivativeRemainders.binom_remainder {t : ℂ} (ht : 1 + t ∈ slitPlane) (N : ℕ) :
    (1 + t) ^ (((1 / 6 : ℝ)) : ℂ) - ∑ k ∈ Finset.range (N + 1),
        (DerivativeRemainders.d k : ℂ) * t ^ k =
      -((-t) ^ (N + 1) * ∫ τ in Ioo (0 : ℝ) 1, (DerivativeRemainders.g N τ : ℂ) *
          (1 + t * τ)⁻¹) := by
  have h1t : 1 + t ≠ 0 := slitPlane_ne_zero ht
  have hpow : (1 + t) ^ (((1 / 6 : ℝ)) : ℂ) = (1 + t) * (1 + t) ^ (-(((5 / 6 : ℝ)) : ℂ)) := by
    rw [show (((1 / 6 : ℝ)) : ℂ) = 1 + -(((5 / 6 : ℝ)) : ℂ) by push_cast; ring, cpow_add _ _ h1t,
      cpow_one]
  have hb := StieltjesBounds.binom_remainder (a := 5 / 6) (by norm_num) (by norm_num) ht (N + 1)
  set c' : ℝ := 1 / (Real.Gamma (5 / 6) * Real.Gamma (1 - 5 / 6)) with hc'
  have hne : ∀ τ ∈ Ioo (0 : ℝ) 1, 1 + t * τ ≠ 0 := fun τ hτ =>
    slitPlane_ne_zero (StieltjesBounds.one_add_mul_mem ht (Ioo_subset_Icc_self hτ))
  have hcont : ContinuousOn (fun τ : ℝ => (1 + t * τ)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun τ hτ =>
        slitPlane_ne_zero (StieltjesBounds.one_add_mul_mem ht hτ)
  have hi1 : IntegrableOn
      (fun τ : ℝ => ((τ ^ N * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ)) (Ioo 0 1) :=
    (StieltjesBounds.integrableOn_w (by norm_num) (by norm_num) N).ofReal
  have hi2 : IntegrableOn (fun τ : ℝ => ((τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) *
      (1 + t * τ)⁻¹) (Ioo 0 1) :=
    ((DerivativeRemainders.integrableOn_g0 N).ofReal).mul_continuousOn_of_subset hcont
        measurableSet_Ioo
      isCompact_Icc Ioo_subset_Icc_self
  have hkey : (1 + t) * ∫ τ in Ioo (0 : ℝ) 1,
      ((τ ^ (N + 1) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) *
      (1 + t * τ)⁻¹ = (∫ τ in Ioo (0 : ℝ) 1, ((τ ^ N * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ)) -
        ∫ τ in Ioo (0 : ℝ) 1, ((τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) *
          (1 + t * τ)⁻¹ := by
    rw [← integral_const_mul, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have h := hne τ hτ
    push_cast
    field_simp
    ring
  have hmom : (c' : ℂ) * ∫ τ in Ioo (0 : ℝ) 1, ((τ ^ N * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) =
      (-1) ^ N * (StieltjesBounds.coeff (5 / 6) N : ℂ) := by
    have h1 : Real.Gamma (1 - 5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h2 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.Gamma (N + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hr : c' * (Real.Gamma (5 / 6 + N) * Real.Gamma (1 - 5 / 6) / Real.Gamma (N + 1)) =
        (-1) ^ N * StieltjesBounds.coeff (5 / 6) N := by
      rw [StieltjesBounds.coeff, show (-1 : ℝ) ^ N * ((-1) ^ N * Real.Gamma (5 / 6 + N) /
          (Real.Gamma (5 / 6) * Real.Gamma (N + 1))) = ((-1) ^ N * (-1) ^ N) *
            Real.Gamma (5 / 6 + N) / (Real.Gamma (5 / 6) * Real.Gamma (N + 1)) by ring,
        ← mul_pow, hc']
      norm_num
      field_simp
    rw [integral_complex_ofReal, StieltjesBounds.moment (by norm_num) (by norm_num) N]
    exact_mod_cast hr
  have hg : ∫ τ in Ioo (0 : ℝ) 1, (DerivativeRemainders.g N τ : ℂ) * (1 + t * τ)⁻¹ = (c' : ℂ) *
      ∫ τ in Ioo (0 : ℝ) 1, ((τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) *
          (1 + t * τ)⁻¹ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [DerivativeRemainders.g, hc']; push_cast; ring
  rw [hpow, DerivativeRemainders.sum_id, hg]
  have hb' : (1 + t) ^ (-(((5 / 6 : ℝ)) : ℂ)) = ∑ k ∈ Finset.range (N + 1),
      (StieltjesBounds.coeff (5 / 6) k : ℂ) * t ^ k + (-t) ^ (N + 1) * ((c' : ℂ) *
        ∫ τ in Ioo (0 : ℝ) 1, ((τ ^ (N + 1) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) *
            (1 + t * τ)⁻¹) := by
    rw [← hb]; ring
  rw [hb']
  have e : (1 + t) * ((-t) ^ (N + 1) * ((c' : ℂ) * ∫ τ in Ioo (0 : ℝ) 1,
      ((τ ^ (N + 1) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) * (1 + t * τ)⁻¹)) =
      (-t) ^ (N + 1) * ((c' : ℂ) * ∫ τ in Ioo (0 : ℝ) 1,
          ((τ ^ N * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ)) -
      (-t) ^ (N + 1) * ((c' : ℂ) * ∫ τ in Ioo (0 : ℝ) 1,
        ((τ ^ N * (1 - τ) * StieltjesBounds.w (5 / 6) τ : ℝ) : ℂ) * (1 + t * τ)⁻¹) := by
    rw [← mul_sub, ← mul_sub, ← hkey]; ring
  have hm : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [mul_add, e, hmom, neg_pow t (N + 1)]
  linear_combination (-(StieltjesBounds.coeff (5 / 6) N : ℂ) * t ^ (N + 1)) * hm

/-- `2 · 3^{1/6} e^{(4/3)L} = e^{(7/6)(log 2 + L)} z^{1/4}`. -/
theorem DerivativeRemainders.norm_const {z : ℂ} (hz : z ≠ 0) :
    2 * (3 : ℂ) ^ (1 / 6 : ℂ) * exp (4 / 3 * airyLogZeta z) =
      exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta z)) * z ^ (1 / 4 : ℂ) := by
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), airyLogZeta,
    log_two_thirds]
  calc 2 * exp (log 3 * (1 / 6)) * exp (4 / 3 * (log 2 - log 3 + 3 / 2 * log z))
      = exp (log 2) * exp (log 3 * (1 / 6)) * exp (4 / 3 * (log 2 - log 3 + 3 / 2 * log z)) := by
        rw [exp_log two_ne_zero]
    _ = _ := by simp only [← exp_add]; congr 1; ring

/-- **The normalized `Ai'` as a rotated Laplace integral** of `t^{1/6}(1+t)^{1/6}`. -/
theorem DerivativeRemainders.G_eq {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| < π)
    (hzθ : |3 / 2 * arg z + θ| < π / 2) :
    airyAiDeriv z / airyPrefactor .aiDeriv z = exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
      (1 / Gamma ((7 / 6 : ℝ) : ℂ) * (exp (θ * I) *
        RotatedExpansions.laplace (7 / 6) (1 / 6) θ (exp (log 2 + airyLogZeta z + θ * I)))) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  rw [RotatedExpansions.eq_of_anchor
      (hf := fun w => (hasDerivAt_airyAiDeriv w).differentiableAt) _ _
    (7 / 6) (1 / 6) (by norm_num)
        (fun w hw harg => RotatedExpansions.airyAiDeriv_anchor hw harg) hθ hz hzθ]
  have hN : exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta z)) =
      2 * (3 : ℂ) ^ (1 / 6 : ℂ) * exp (4 / 3 * airyLogZeta z) / z ^ (1 / 4 : ℂ) :=
    (eq_div_iff hq).mpr (DerivativeRemainders.norm_const hz).symm
  rw [hN]
  simp only [airyPrefactor]
  generalize RotatedExpansions.laplace (7 / 6) (1 / 6) θ (exp (log 2 + airyLogZeta z + θ * I)) = K
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  rw [exp_sub, exp_neg]
  have hE : exp (airyZetaComplex z) ≠ 0 := exp_ne_zero _
  field_simp

/-- The `Ai'` coefficients: `d_k Γ(7/6+k)/Γ(7/6) = (-1)^k v_k 2^k`. -/
theorem DerivativeRemainders.d_mul_gamma_div (k : ℕ) :
    DerivativeRemainders.d k * Real.Gamma (7 / 6 + k) / Real.Gamma (7 / 6) = (-1) ^ k *
        airyV k * 2 ^ k := by
  have h1 := StieltjesBounds.gamma_ratio_real k (x := 7 / 6) (by norm_num)
  rw [mul_div_assoc, h1, RotatedExpansions.pochhammer_seven_sixths]
  unfold DerivativeRemainders.d airyV airyU
  rw [← RotatedExpansions.pochhammer_neg_sixth]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h6 : (1 - 6 * (k : ℝ)) ≠ 0 := by
    intro h
    have h' : (6 * k : ℝ) = 1 := by linarith
    have : (6 * k : ℕ) = 1 := by exact_mod_cast h'
    omega
  field_simp

/-- The terms of the `Ai'` ray expansion. -/
@[expose]
def DerivativeRemainders.term (θ W : ℝ) (k : ℕ) : ℂ :=
  (DerivativeRemainders.d k : ℂ) * exp (θ * I * (((7 / 6 : ℝ) : ℂ) - 1 + k)) *
    (Gamma (((7 / 6 : ℝ) : ℂ) + k) * (W : ℂ) ^ (-(((7 / 6 : ℝ) : ℂ) + k)))

/-- The `Ai'` ray Laplace integral of `t^{1/6}(1+t)^{1/6}`. -/
@[expose]
def DerivativeRemainders.laplaceIntegral (θ W : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) *
    (1 + (r : ℂ) * exp (θ * I)) ^ (((1 / 6 : ℝ)) : ℂ))

/-- The rotated Laplace integral of `t^{1/6}(1+t)^{1/6}` is `DerivativeRemainders.laplaceIntegral`.
-/
theorem DerivativeRemainders.laplace_eq (θ W : ℝ) :
    RotatedExpansions.laplace (7 / 6) (1 / 6) θ (W : ℂ) = DerivativeRemainders.laplaceIntegral θ W
      := by
  unfold RotatedExpansions.laplace DerivativeRemainders.laplaceIntegral RotatedExpansions.kernel
  rfl

/-- Integrability of `e^{-Wr} t^{1/6} (1+t)^{1/6}`, `t = r e^{iθ}`, for `|θ| < π`. -/
theorem DerivativeRemainders.integrable_kernel {θ W : ℝ} (hθ : |θ| < π) (hW : 0 < W) :
    IntegrableOn (fun r : ℝ => Complex.exp (-(W * r)) *
      (((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) *
        (1 + (r : ℂ) * exp (θ * I)) ^ (((1 / 6 : ℝ)) : ℂ))) (Ioi 0) := by
  have h := RotatedExpansions.integrableOn (7 / 6) (1 / 6) (by norm_num) hθ hW
  refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [RotatedExpansions.kernel, Complex.real_smul, ofReal_exp]
  push_cast; ring_nf

/-- **Exact remainder of the `Ai'` ray expansion** after `N+1` terms. -/
theorem DerivativeRemainders.remainder_representation {W θ : ℝ} (hW : 0 < W)
    (hθ : |θ| < π) (N : ℕ) :
    DerivativeRemainders.laplaceIntegral θ W - ∑ k ∈ Finset.range (N + 1), DerivativeRemainders.term
      θ W k =
      -∫ r in Ioi (0 : ℝ), Complex.exp (-(W * r)) *
        (((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) *
        ((-((r : ℂ) * exp (θ * I))) ^ (N + 1) * ∫ τ in Ioo (0 : ℝ) 1,
          (DerivativeRemainders.g N τ : ℂ) * (1 + ((r : ℂ) * exp (θ * I)) * τ)⁻¹)) := by
  have hb : (0 : ℝ) < 7 / 6 := by norm_num
  have hT : ∀ k, DerivativeRemainders.term θ W k = ∫ r in Ioi (0 : ℝ), (DerivativeRemainders.d k :
    ℂ) *
      (Complex.exp (-(W * r)) * (((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) *
        ((r : ℂ) * exp (θ * I)) ^ k)) := by
    intro k
    rw [integral_const_mul, StieltjesBounds.term_integral hb hW hθ k, DerivativeRemainders.term]
    ring
  simp_rw [hT]
  rw [← integral_finsetSum _
      (fun k _ => (StieltjesBounds.term_integrableOn hb hW hθ k).const_mul _),
    DerivativeRemainders.laplaceIntegral, ← integral_neg,
        ← integral_sub (DerivativeRemainders.integrable_kernel hθ hW)
            (integrable_finsetSum _ fun k _ =>
      (StieltjesBounds.term_integrableOn hb hW hθ k).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr : (0 : ℝ) ≤ r := le_of_lt hr
  have h := DerivativeRemainders.binom_remainder (StieltjesBounds.one_add_mem hr hθ) N
  have hs : ∑ k ∈ Finset.range (N + 1), (DerivativeRemainders.d k : ℂ) * (Complex.exp (-(W * r)) *
      (((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) * ((r : ℂ) * exp (θ * I)) ^ k)) =
      Complex.exp (-(W * r)) * ((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1) *
        ∑ k ∈ Finset.range (N + 1), (DerivativeRemainders.d k : ℂ) *
            ((r : ℂ) * exp (θ * I)) ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  linear_combination (Complex.exp (-(W * r)) *
    ((r : ℂ) * exp (θ * I)) ^ (((7 / 6 : ℝ) : ℂ) - 1)) * h

/-- **Ai' remainder as a ray remainder** on `|arg z| < 2π/3`, with ray `θ = -(3/2) arg z`. -/
theorem DerivativeRemainders.aiDeriv_remainder {z : ℂ} (hz : z ≠ 0)
    (harg : |arg z| < 2 * π / 3) (N : ℕ) :
    airyRemainder .aiDeriv N z = exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
        (1 / Gamma ((7 / 6 : ℝ) : ℂ)) * exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) *
      (DerivativeRemainders.laplaceIntegral (-(3 / 2 * arg z)) (Real.exp (log 2 + airyLogZeta z).re)
        -
        ∑ k ∈ Finset.range N, DerivativeRemainders.term (-(3 / 2 * arg z))
          (Real.exp (log 2 + airyLogZeta z).re) k) ∧
    ∀ k : ℕ, airyExpansionCoeff .aiDeriv k / airyZetaComplex z ^ k =
      exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta z)) *
        (1 / Gamma ((7 / 6 : ℝ) : ℂ)) * exp (((-(3 / 2 * arg z) : ℝ) : ℂ) * I) *
      DerivativeRemainders.term (-(3 / 2 * arg z)) (Real.exp (log 2 + airyLogZeta z).re) k := by
  set θ : ℝ := -(3 / 2 * arg z) with hθdef
  set ℓ := log 2 + airyLogZeta z with hℓdef
  set W : ℝ := Real.exp ℓ.re with hWdef
  have hθ : |θ| < π := by
    rw [hθdef, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hzθ : |3 / 2 * arg z + θ| < π / 2 := by
    rw [hθdef, add_neg_cancel, abs_zero]; positivity
  have hF := DerivativeRemainders.G_eq hz hθ hzθ
  rw [StieltjesBounds.W_real, DerivativeRemainders.laplace_eq] at hF
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hcT : ∀ k : ℕ, airyExpansionCoeff .aiDeriv k / airyZetaComplex z ^ k =
      exp ((7 / 6 : ℂ) * ℓ) * (1 / Gamma ((7 / 6 : ℝ) : ℂ)) * exp (θ * I) *
        DerivativeRemainders.term θ W k := by
    intro k
    have hℓ : ℓ = (ℓ.re : ℂ) + ((-θ : ℝ) : ℂ) * I := by
      have h := im_log_two_add_airyLogZeta z
      simp only [add_im] at h
      apply Complex.ext
      · simp
      · simp [hℓdef, hθdef, h]
    have hWc : (W : ℂ) ^ (-(((7 / 6 : ℝ) : ℂ) + k)) =
        exp (-(((7 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) := by
      rw [hWdef, ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp [Real.pi_pos])
        (by simp [Real.pi_pos.le]), mul_comm]
    have hζ : airyZetaComplex z = exp ℓ / 2 := by
      rw [hℓdef, exp_log_two_add_airyLogZeta hz]; ring
    have hc := DerivativeRemainders.d_mul_gamma_div k
    have hgk : Gamma (((7 / 6 : ℝ) : ℂ) + k) = ((Real.Gamma (7 / 6 + k) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hg0 : Gamma ((7 / 6 : ℝ) : ℂ) = ((Real.Gamma (7 / 6) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]
    have hc' : ((-1 : ℂ) ^ k * (airyV k : ℂ)) = (DerivativeRemainders.d k : ℂ) *
        Gamma (((7 / 6 : ℝ) : ℂ) + k) / Gamma ((7 / 6 : ℝ) : ℂ) / 2 ^ k := by
      rw [hgk, hg0]
      have : ((DerivativeRemainders.d k * Real.Gamma (7 / 6 + k) / Real.Gamma (7 / 6) : ℝ) : ℂ) =
          (((-1) ^ k * airyV k * 2 ^ k : ℝ) : ℂ) := by rw [hc]
      push_cast at this
      rw [this]; field_simp
    have key : exp ((7 / 6 : ℂ) * ℓ) * exp (θ * I) * exp (θ * I * (((7 / 6 : ℝ) : ℂ) - 1 + k)) *
        exp (-(((7 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) * exp (k * ℓ) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
      convert exp_zero using 2
      generalize ℓ.re = R at hℓ ⊢
      rw [hℓ]; push_cast; ring
    simp only [airyExpansionCoeff, DerivativeRemainders.term]
    rw [hc', hWc, hζ, div_pow, ← Complex.exp_nat_mul]
    generalize exp ((7 / 6 : ℂ) * ℓ) = E1 at key ⊢
    generalize exp (θ * I) = E2 at key ⊢
    generalize exp (θ * I * (((7 / 6 : ℝ) : ℂ) - 1 + k)) = E3 at key ⊢
    generalize exp (-(((7 / 6 : ℝ) : ℂ) + k) * (ℓ.re : ℂ)) = E4 at key ⊢
    have hE5 : exp (k * ℓ) ≠ 0 := exp_ne_zero _
    generalize exp (k * ℓ) = E5 at key hE5 ⊢
    field_simp
    linear_combination (-((DerivativeRemainders.d k : ℂ) * Gamma (((7 / 6 : ℝ) : ℂ) + k))) * key
  refine ⟨?_, hcT⟩
  rw [airyRemainder, airyFunction, hF, airyExponentialSum]
  simp_rw [hcT]
  rw [← Finset.mul_sum]
  ring

/-- `∫ g_N = (-1)^N d_{N+1}`. -/
theorem DerivativeRemainders.integral_g (N : ℕ) :
    ∫ τ in Ioo (0 : ℝ) 1, DerivativeRemainders.g N τ = (-1) ^ N *
        DerivativeRemainders.d (N + 1) := by
  unfold DerivativeRemainders.g
  rw [integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioo (fun τ _ => DerivativeRemainders.g_eq N),
    integral_sub (StieltjesBounds.integrableOn_w (by norm_num) (by norm_num) N)
      (StieltjesBounds.integrableOn_w (by norm_num) (by norm_num) (N + 1)),
    StieltjesBounds.moment (by norm_num) (by norm_num),
        StieltjesBounds.moment (by norm_num) (by norm_num)]
  have h1 := StieltjesBounds.gamma_ratio_real N (x := 5 / 6) (by norm_num)
  have h2 := StieltjesBounds.gamma_ratio_real (N + 1) (x := 5 / 6) (by norm_num)
  have g1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have g2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 - 5 / 6 by norm_num)
  rw [div_eq_iff g1.ne'] at h1 h2
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  unfold DerivativeRemainders.d
  have h3 : (ascPochhammer ℝ (N + 1)).eval (-1 / 6) =
      (-1 / 6) * (ascPochhammer ℝ N).eval (5 / 6) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  rw [h3, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hm : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  push_cast
  field_simp
  linear_combination (-(ascPochhammer ℝ N).eval (5 / 6)) * hm

/-- **The Ai' remainder on `|arg z| ≤ π/3`** after `N+1` terms is `(A + iB)` times the first
neglected term, `0 ≤ A ≤ 1`. -/
theorem DerivativeRemainders.aiDeriv_ratio {z : ℂ} (hz : z ≠ 0) (harg : |arg z| ≤ π / 3) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ airyRemainder .aiDeriv (N + 1) z =
      (A + B * I) * (airyExpansionCoeff .aiDeriv (N + 1) / airyZetaComplex z ^ (N + 1)) := by
  have hπ := Real.pi_pos
  have harg' : |arg z| < 2 * π / 3 := by linarith
  obtain ⟨h1, h2⟩ := DerivativeRemainders.aiDeriv_remainder hz harg' (N + 1)
  have hθ := StieltjesBounds.theta_lt harg'
  have hcos : 0 ≤ Real.cos (-(3 / 2 * arg z)) := by
    rw [Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp harg).1],
      by linarith [(abs_le.mp harg).2]⟩
  have hW : 0 < Real.exp (log 2 + airyLogZeta z).re := Real.exp_pos _
  rw [h1, h2, DerivativeRemainders.remainder_representation hW hθ N]
  obtain ⟨A, B, hA0, hA1, hE⟩ :=
      DerivativeRemainders.ray_ratio (b := 7 / 6) (by norm_num) hW hθ hcos (N + 1)
    (DerivativeRemainders.g_measurable N) (fun τ hτ => DerivativeRemainders.g_nonneg N hτ)
        (DerivativeRemainders.integrableOn_g N)
  refine ⟨A, B, hA0, hA1, ?_⟩
  have hs : ((-1 : ℝ) ^ (N + 1) * ((-1) ^ N * DerivativeRemainders.d (N + 1))) =
      -DerivativeRemainders.d (N + 1) := by
    rw [pow_succ, show (-1 : ℝ) ^ N * -1 * ((-1) ^ N * DerivativeRemainders.d (N + 1)) =
      -(((-1) ^ N * (-1) ^ N) * DerivativeRemainders.d (N + 1)) by ring, ← mul_pow]
    norm_num
  rw [hE, DerivativeRemainders.integral_g, hs]
  unfold DerivativeRemainders.term
  push_cast
  ring

/-- `cos (w - π/4)` and `-sin (w - π/4)` through `e^{∓iw}`, second form. -/
theorem DerivativeRemainders.cos_sin' (w : ℂ) :
    cos (w - π / 4) = I * (exp (-(π * I / 4)) / 2 * exp (-(w * I)) -
        exp (π * I / 4) / 2 * exp (w * I)) ∧
      -sin (w - π / 4) = exp (-(π * I / 4)) / 2 * exp (-(w * I)) +
        exp (π * I / 4) / 2 * exp (w * I) := by
  rw [show cos (w - π / 4) = sin (w - π / 4 + π / 2) from (Complex.sin_add_pi_div_two _).symm,
    show sin (w - π / 4) = -cos (w - π / 4 + π / 2) by rw [Complex.cos_add_pi_div_two]; ring]
  simp only [Complex.cos, Complex.sin]
  have e1 : exp ((w - π / 4 + π / 2) * I) = exp (π * I / 4) * exp (w * I) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(w - π / 4 + π / 2) * I) = exp (-(π * I / 4)) * exp (-(w * I)) := by
    rw [← exp_add]; congr 1; ring
  rw [e1, e2]
  constructor
  · field_simp
  · ring

/-- `Ai'(-z)` through the even and odd parts of the normalized `Ai'`, exactly (DLMF 9.7.10). -/
theorem DerivativeRemainders.airyAiDeriv_neg {z : ℂ} (hz0 : z ≠ 0) (hz3 : |arg z| < 2 * π / 3) :
    airyAiDeriv (-z) = airyOscillatoryPrefactor .aiDeriv z *
      (sin (airyZetaComplex z - π / 4) *
          RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z -
        cos (airyZetaComplex z - π / 4) *
          RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  obtain ⟨hc, hs⟩ := DerivativeRemainders.cos_sin' (airyZetaComplex z)
  rw [show sin (airyZetaComplex z - π / 4) = -(-sin (airyZetaComplex z - π / 4)) by ring, hs, hc]
  rw [RotatedExpansions.airyAiDeriv_neg z]
  rw [show airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) *
      (airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I))) by field_simp,
    show airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
  rw [← mul_assoc, ← mul_assoc]
  rw [RotatedExpansions.decomposition (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
  have ep : exp (-π * I / 3) * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
      airyOscillatoryPrefactor .aiDeriv z *
        (-(exp (-(π * I / 4)) / 2) * exp (-(airyZetaComplex z * I))) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d1, d3, ← hu, um4, um3]
    field_simp
  have em : exp (π * I / 3) * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
      airyOscillatoryPrefactor .aiDeriv z *
          (-(exp (π * I / 4) / 2) * exp (airyZetaComplex z * I)) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d2, d4, ← hu, u4, u3, neg_neg]
    field_simp
  rw [ep, em]
  ring

/-- `Bi'(-z)` through the even and odd parts of the normalized `Ai'`, exactly (DLMF 9.7.12). -/
theorem DerivativeRemainders.airyBiDeriv_neg {z : ℂ} (hz0 : z ≠ 0) (hz3 : |arg z| < 2 * π / 3) :
    airyBiDeriv (-z) = airyOscillatoryPrefactor .aiDeriv z *
      (cos (airyZetaComplex z - π / 4) *
          RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z +
        sin (airyZetaComplex z - π / 4) *
          RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  obtain ⟨hc, hs⟩ := DerivativeRemainders.cos_sin (airyZetaComplex z)
  rw [hc, hs]
  rw [RotatedExpansions.airyBiDeriv_neg z]
  rw [show airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) *
      (airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I))) by field_simp,
    show airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
  rw [← mul_assoc, ← mul_assoc]
  rw [RotatedExpansions.decomposition (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
  have ep : -exp (π * I / 6) * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
      airyOscillatoryPrefactor .aiDeriv z *
        (exp (π * I / 4) / 2 * exp (-(airyZetaComplex z * I))) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d1, d3, ← hu, u2, u3]
    field_simp
  have em : -exp (-π * I / 6) * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
      airyOscillatoryPrefactor .aiDeriv z *
          (exp (-(π * I / 4)) / 2 * exp (airyZetaComplex z * I)) := by
    simp only [airyPrefactor, airyOscillatoryPrefactor]
    rw [d2, d4, ← hu, um2, um3, neg_neg]
    field_simp
  rw [ep, em]
  ring

/-- The derivative components are the even and odd parts of the normalized `Ai'`. -/
theorem DerivativeRemainders.comp_true {x : ℝ} (hx : 0 < x) :
    airyOscillatoryComponent true 0 x =
        RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) x ∧
    airyOscillatoryComponent true 1 x =
        RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < 2 * π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hA := DerivativeRemainders.airyAiDeriv_neg hx0 harg
  have hB := DerivativeRemainders.airyBiDeriv_neg hx0 harg
  rw [RealRemainders.zeta_ofReal hx] at hA hB
  have hP : airyOscillatoryPrefactor .aiDeriv (x : ℂ) ≠ 0 := by
    simp only [airyOscillatoryPrefactor]
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : (x : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
    exact div_ne_zero hq hπs
  have hcs := Complex.cos_sq_add_sin_sq (((airyZeta x : ℝ) : ℂ) - π / 4)
  simp only [airyOscillatoryComponent, ite_true, Fin.val_zero, Fin.val_one, one_ne_zero, ite_false]
  rw [hA, hB]
  constructor
  · rw [div_eq_iff hP]
    linear_combination (airyOscillatoryPrefactor .aiDeriv (x : ℂ) *
      RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) x) * hcs
  · rw [div_eq_iff hP]
    linear_combination (airyOscillatoryPrefactor .aiDeriv (x : ℂ) *
      RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) x) * hcs

/-- The `Ai'` coefficients: even ones are `v_{2j}`, odd ones `-v_{2j+1}`. -/
theorem DerivativeRemainders.coeff_aiDeriv (j : ℕ) :
    airyExpansionCoeff .aiDeriv (2 * j) = airyV (2 * j) ∧
      airyExpansionCoeff .aiDeriv (2 * j + 1) = -(airyV (2 * j + 1) : ℂ) := by
  have h := RotatedExpansions.coeff_parity .aiDeriv (Or.inr rfl) j
  simpa using h

/-- For `|arg w| ≤ π/3` and `M ≥ 1` the `Ai'` remainder is `(A + iB)` times the first
neglected term with `0 ≤ A ≤ 1`. -/
theorem DerivativeRemainders.aiDeriv_ratio' {w : ℂ} (hw : w ≠ 0) (harg : |arg w| ≤ π / 3)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ airyAiDeriv w / airyPrefactor .aiDeriv w -
      ∑ k ∈ Finset.range M, airyExpansionCoeff .aiDeriv k / airyZetaComplex w ^ k =
        (A + B * I) * (airyExpansionCoeff .aiDeriv M / airyZetaComplex w ^ M) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  obtain ⟨A, B, h0, h1, h⟩ := DerivativeRemainders.aiDeriv_ratio hw harg K
  exact ⟨A, B, h0, h1, by rw [← h]; rfl⟩

/-- DLMF §9.7(iii) for the even subseries of the `Ai'`, `Bi'` oscillatory expansions. -/
theorem DerivativeRemainders.oscillatory_even_deriv {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    ‖airyOscillatoryComponent true 0 x - airyOscillatorySum true 0 N x‖ ≤
        ‖(-1 : ℂ) ^ N * (airyV (2 * N) : ℂ) / airyZetaComplex x ^ (2 * N)‖ ∧
      0 ≤ (airyOscillatoryComponent true 0 x - airyOscillatorySum true 0 N x).re *
        ((-1 : ℝ) ^ N * airyV (2 * N)) := by
  obtain ⟨hp0, hpa, hm0, hma⟩ := DerivativeRemainders.rotation_data hx
  have hS : airyOscillatorySum true 0 N x = ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (airyV (2 * j) : ℂ) / airyZetaComplex x ^ (2 * j) := by
    simp [airyOscillatorySum]
  have hre := (DerivativeRemainders.comp_im true 0 hx)
  have hre' := DerivativeRemainders.oscSum_im true 0 N hx
  rw [hS] at hre'
  rw [(DerivativeRemainders.comp_true hx).1] at hre ⊢
  rw [hS]
  exact DerivativeRemainders.even_bound _ (airyExpansionCoeff .aiDeriv) airyV
    (fun j => (DerivativeRemainders.coeff_aiDeriv j).1) hx N
    (DerivativeRemainders.aiDeriv_ratio' hp0 hpa (by omega))
        (DerivativeRemainders.aiDeriv_ratio' hm0 hma (by omega))
    (by rw [sub_im, hre, hre', sub_zero])

/-- DLMF §9.7(iii) for the odd subseries of the `Ai'`, `Bi'` oscillatory expansions. -/
theorem DerivativeRemainders.oscillatory_odd_deriv {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ‖airyOscillatoryComponent true 1 x - airyOscillatorySum true 1 N x‖ ≤
        ‖(-1 : ℂ) ^ N * (airyV (2 * N + 1) : ℂ) / airyZetaComplex x ^ (2 * N + 1)‖ ∧
      0 ≤ (airyOscillatoryComponent true 1 x - airyOscillatorySum true 1 N x).re *
        ((-1 : ℝ) ^ N * airyV (2 * N + 1)) := by
  obtain ⟨hp0, hpa, hm0, hma⟩ := DerivativeRemainders.rotation_data hx
  have hS : airyOscillatorySum true 1 N x = ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * (airyV (2 * j + 1) : ℂ) / airyZetaComplex x ^ (2 * j + 1) := by
    simp [airyOscillatorySum]
  have hre := (DerivativeRemainders.comp_im true 1 hx)
  have hre' := DerivativeRemainders.oscSum_im true 1 N hx
  rw [hS] at hre'
  rw [(DerivativeRemainders.comp_true hx).2] at hre ⊢
  rw [hS]
  exact DerivativeRemainders.odd_bound _ (airyExpansionCoeff .aiDeriv) airyV
    (fun j => (DerivativeRemainders.coeff_aiDeriv j).2) hx N
    (DerivativeRemainders.aiDeriv_ratio' hp0 hpa (by omega))
        (DerivativeRemainders.aiDeriv_ratio' hm0 hma (by omega))
    (by rw [sub_im, hre, hre', sub_zero])

/-- `v_2 < 0`. -/
theorem DerivativeRemainders.airyV_two_neg : airyV 2 < 0 := by
  have h := StieltjesBounds.airyU_pos 2
  unfold airyV
  norm_num
  linarith

/-- The signed first-neglected-term bound for each real oscillatory subseries, 9.7(iii).
The hypothesis explicitly retains the source's condition on the following term. -/
theorem airy_oscillatory_real_error (derivative : Bool) (parity : Fin 2)
    {x : ℝ} (hx : 0 < x) (N : ℕ)
    (hopposite : ((-1 : ℝ) ^ N *
        (if derivative then airyV (2 * N + parity.val) else airyU (2 * N + parity.val))) *
      ((-1 : ℝ) ^ (N + 1) *
          (if derivative then airyV (2 * (N + 1) + parity.val) else
          airyU (2 * (N + 1) + parity.val))) < 0) :
    ‖airyOscillatoryComponent derivative parity x - airyOscillatorySum derivative parity.val N x‖ ≤
      ‖(-1 : ℂ) ^ N * (if derivative then airyV (2 * N + parity.val) else
          airyU (2 * N + parity.val)) /
        airyZetaComplex x ^ (2 * N + parity.val)‖ ∧
    0 ≤ (airyOscillatoryComponent derivative parity x -
        airyOscillatorySum derivative parity.val N x).re *
      ((-1 : ℝ) ^ N * (if derivative then airyV (2 * N + parity.val) else
          airyU (2 * N + parity.val))) := by
  cases derivative
  · fin_cases parity
    · simpa using DerivativeRemainders.oscillatory_even hx N
    · simpa using DerivativeRemainders.oscillatory_odd hx N
  · fin_cases parity
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · exfalso
        have h0 : airyV 0 = 1 := by simp [airyV, airyU]
        simp [h0] at hopposite
        linarith [DerivativeRemainders.airyV_two_neg]
      · simpa using DerivativeRemainders.oscillatory_even_deriv hx hN
    · simpa using DerivativeRemainders.oscillatory_odd_deriv hx N

end DLMF.Airy
