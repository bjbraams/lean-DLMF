/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.QuadraticConnections
public import DLMF.Hypergeometric.CubicTools
public import DLMFMathlib.Analysis.Complex.SegmentPrimitive
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Parameter differentiation for logarithmic Gauss connections

The logarithmic limits in DLMF 15.8.9–15.8.11 follow by differentiating the
regularized connection formulas in a denominator parameter. Reciprocal Gamma
derivatives cover all parameters; the digamma identities apply away from poles.
Finite sums retain their empty-sum meaning at index zero.

## Main results

* `hasSum_deriv_regularizedGaussHypergeometricFun_comp`: termwise parameter differentiation.
* `hasDerivAt_sin_mul_regularizedGaussHypergeometricFun_c`: the sine-factor derivative.
* `regularized_connection_one_sub_recip'`: a common reciprocal-argument connection.
* `hasDerivAt_recip_Gamma` and `hasDerivAt_pochhammer`: nonpole derivative identities.
-/

public noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Hypergeometric

/-! ### Parameter derivatives for the logarithmic cases -/

/-- `(1/Γ)' = -ψ/Γ` away from the poles. -/
theorem hasDerivAt_recip_Gamma {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    HasDerivAt (fun y => (Gamma y)⁻¹) (-(digamma x) * (Gamma x)⁻¹) x := by
  have hG := (differentiableAt_Gamma x hx).hasDerivAt
  have h0 := Gamma_ne_zero hx
  refine (hG.inv h0).congr_deriv ?_
  rw [digamma_def, logDeriv_apply]
  field_simp

/-- `(1/Γ)'(-p) = (-1)^p p!`. -/
theorem hasDerivAt_recip_Gamma_neg_nat (p : ℕ) :
    HasDerivAt (fun y => (Gamma y)⁻¹) ((-1 : ℂ) ^ p * (p.factorial : ℂ)) (-(p : ℂ)) := by
  have heq : (fun y => (Gamma y)⁻¹) = fun y => pochhammer y p * (y + p) *
      (Gamma (y + (p + 1 : ℕ)))⁻¹ := by
    funext y; rw [recip_Gamma_eq_pochhammer_mul p y, pochhammer_succ]
  rw [heq]
  have hp := (Polynomial.hasDerivAt (ascPochhammer ℂ p) (-(p : ℂ)))
  have h1 : HasDerivAt (fun y : ℂ => y + p) 1 (-(p : ℂ)) := (hasDerivAt_id _).add_const _
  have hpole : ∀ m : ℕ, -(p : ℂ) + ((p + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have := congrArg re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 := (hasDerivAt_recip_Gamma hpole).comp (-(p : ℂ)) ((hasDerivAt_id (-(p : ℂ))).add_const
    ((p + 1 : ℕ) : ℂ))
  have h := (hp.mul h1).mul h2
  refine h.congr_deriv ?_
  have e1 : -(p : ℂ) + ((p + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  simp only [_root_.id, e1, Gamma_one, inv_one, mul_one, Function.comp_apply, Pi.mul_apply]
  rw [show (Polynomial.eval (-(p : ℂ)) (ascPochhammer ℂ p)) = pochhammer (-(p : ℂ)) p from rfl,
    pochhammer_neg_coe_nat, Nat.descFactorial_self]
  ring

/-- Logarithmic derivative of the Pochhammer symbol. -/
theorem hasDerivAt_pochhammer {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) (n : ℕ) :
    HasDerivAt (fun y => pochhammer y n) (pochhammer x n * (digamma (x + n) - digamma x)) x := by
  induction n with
  | zero => simpa [pochhammer_zero] using hasDerivAt_const x (1 : ℂ)
  | succ n ih =>
    have h := ih.mul ((hasDerivAt_id x).add_const (n : ℂ))
    have hfun : (fun y => pochhammer y (n + 1)) = fun y => pochhammer y n * (_root_.id y + n) := by
      funext y; rw [pochhammer_succ]; rfl
    rw [hfun]
    refine h.congr_deriv ?_
    have hxn : x + n ≠ 0 := by simpa using not_neg_nat_add_nat hx n 0
    rw [pochhammer_succ, show x + ((n + 1 : ℕ) : ℂ) = (x + n) + 1 by push_cast; ring,
      digamma_apply_add_one _ (not_neg_nat_add_nat hx n)]
    simp only [_root_.id]
    field_simp
    ring

/-- Termwise differentiation of the regularized Gauss series along entire parameter curves. -/
theorem hasSum_deriv_regularizedGaussHypergeometricFun_comp {A B C : ℂ → ℂ}
    (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (hC : Differentiable ℂ C) {z : ℂ} (hz : ‖z‖ < 1) (w₀ : ℂ) :
    HasSum (fun n : ℕ =>
        deriv (fun w => pochhammer (A w) n * pochhammer (B w) n * z ^ n / n.factorial *
        (Gamma (C w + n))⁻¹) w₀)
      (deriv (fun w => regularizedGaussHGFun (A w) (B w) (C w) z) w₀) := by
  set T : ℕ → ℂ → ℂ := fun n w => pochhammer (A w) n * pochhammer (B w) n * z ^ n / n.factorial *
    (Gamma (C w + n))⁻¹ with hT
  have hTd : ∀ n, Differentiable ℂ (T n) := by
    intro n
    have h1 : Differentiable ℂ fun w => (ascPochhammer ℂ n).eval (A w) :=
      (Polynomial.differentiable (ascPochhammer ℂ n)).comp hA
    have h2 : Differentiable ℂ fun w => (ascPochhammer ℂ n).eval (B w) :=
      (Polynomial.differentiable (ascPochhammer ℂ n)).comp hB
    exact (((h1.mul h2).mul_const _).div_const _).mul
      (differentiable_one_div_Gamma.comp (hC.add_const _))
  have hfun : (fun w => regularizedGaussHGFun (A w) (B w) (C w) z) = fun w => ∑' n, T n w := by
    funext w; rw [regularizedGaussHypergeometricFun_eq_tsum]
  rw [hfun]
  -- domination near `w₀`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 - (C w₀).re ≤ N := exists_nat_ge _
  have hre0 : 2 ≤ (C w₀ + N).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  obtain ⟨V, hVopen, hc₀V, hV⟩ := exists_open_norm_Gamma_add_nat_gt hre0
  have hevA : ∀ᶠ w in 𝓝 w₀, ‖A w‖ < ‖A w₀‖ + 1 :=
    hA.continuous.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  have hevB : ∀ᶠ w in 𝓝 w₀, ‖B w‖ < ‖B w₀‖ + 1 :=
    hB.continuous.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  have hevC : ∀ᶠ w in 𝓝 w₀, (C w₀).re - 1 < (C w).re :=
    (Complex.continuous_re.comp hC.continuous).continuousAt.eventually
      (lt_mem_nhds (by show (C w₀).re - 1 < (C w₀).re; linarith))
  have hevV : ∀ᶠ w in 𝓝 w₀, C w ∈ V := hC.continuous.continuousAt (hVopen.mem_nhds hc₀V)
  have hevF : ∀ᶠ w in 𝓝 w₀, ∀ n ∈ Finset.range N, ‖T n w‖ < ‖T n w₀‖ + 1 := by
    rw [Finset.eventually_all]
    intro n _
    exact (hTd n).continuous.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨U, hU, hUopen, hw₀U⟩ :=
    eventually_nhds_iff.mp (hevA.and (hevB.and (hevC.and (hevV.and hevF))))
  set p := regularizedGaussHGFunSeries ((‖A w₀‖ + 1 : ℝ) : ℂ) ((‖B w₀‖ + 1 : ℝ) : ℂ) (1 - N)
    with hp
  have hz' : (‖z‖₊ : ENNReal) < p.radius := by
    refine lt_of_lt_of_le ?_ (radius_regularizedGaussHGFunSeries_ge_one _ _ _)
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hz
  have hm : 0 < ‖Gamma (C w₀ + N)‖ / 2 := by
    have hpole : ∀ k : ℕ, C w₀ + N ≠ -k := fun k h => by
      have := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := norm_pos_iff.mpr (Gamma_ne_zero hpole)
    positivity
  set u : ℕ → ℝ := fun n => if n < N then ‖T n w₀‖ + 1 else
    (‖Gamma (C w₀ + N)‖ / 2)⁻¹ * (‖p n‖ * (‖z‖₊ : ℝ) ^ n) with hu
  have hus : Summable u := by
    refine (summable_nat_add_iff N).mp ?_
    have := ((p.summable_norm_mul_pow hz').mul_left ((‖Gamma (C w₀ + N)‖ / 2)⁻¹))
    refine ((summable_nat_add_iff N).mpr this).congr fun n => ?_
    simp only [hu, show ¬ n + N < N by omega, ite_false]
  refine hasSum_deriv_of_summable_norm hus (fun n => (hTd n).differentiableOn) hUopen
    (fun n w hw => ?_) hw₀U
  obtain ⟨hAw, hBw, hCw, hVw, hFw⟩ := hU w hw
  by_cases hn : n < N
  · simp only [hu, hn, ite_true]
    exact (hFw n (Finset.mem_range.mpr hn)).le
  · simp only [hu, hn, ite_false]
    have hre : 1 ≤ (C w + N).re := by
      simp only [Complex.add_re, Complex.natCast_re] at hre0 ⊢
      linarith
    simpa only [coe_nnnorm] using
      norm_term_le_majorant hAw.le hBw.le hre hm (hV _ hVw).le (not_lt.mp hn)

/-- Away from the poles, `(1/Γ)'(x) = -ψ(x)/Γ(x)`. -/
theorem deriv_recip_Gamma_eq {x : ℂ} (hx : ∀ m : ℕ, x ≠ -(m : ℂ)) :
    deriv (fun y => (Gamma y)⁻¹) x = -(digamma x) * (Gamma x)⁻¹ := (hasDerivAt_recip_Gamma hx).deriv

/-- At `x = -p`, `(1/Γ)'(-p) = (-1)^p p!`. -/
theorem deriv_recip_Gamma_neg_nat (p : ℕ) :
    deriv (fun y => (Gamma y)⁻¹) (-(p : ℂ)) = (-1 : ℂ) ^ p * (p.factorial : ℂ) :=
  (hasDerivAt_recip_Gamma_neg_nat p).deriv

/-- `1/Γ` is differentiable everywhere, with derivative `deriv (1/Γ)`. -/
theorem hasDerivAt_recip_Gamma_any (x : ℂ) :
    HasDerivAt (fun y => (Gamma y)⁻¹) (deriv (fun y => (Gamma y)⁻¹) x) x :=
  (differentiable_one_div_Gamma x).hasDerivAt

/-- `Γ(m + 1 + k) = (k + m)!`. -/
theorem Gamma_natCast_add_one_add_natCast (m k : ℕ) :
    Gamma ((m : ℂ) + 1 + k) = ((k + m).factorial : ℂ) := by
  rw [show (m : ℂ) + 1 + k = ((k + m : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]

/-- `Γ(1 - m + (k + m)) = k!`. -/
theorem Gamma_one_sub_natCast_add_natCast (m k : ℕ) :
    Gamma (1 - (m : ℂ) + ((k + m : ℕ) : ℂ)) = (k.factorial : ℂ) := by
  rw [show 1 - (m : ℂ) + ((k + m : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]

/-- At `c = a + b + m`, the `c`-derivative of `sin(π(c - a - b))/π · 𝐅(a, b; c; z)` is
`(-1)^m 𝐅(a, b; a + b + m; z)`; this is the left side in the limit `c - a - b → m`. -/
theorem hasDerivAt_sin_mul_regularizedGaussHypergeometricFun_c {a b z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    HasDerivAt (fun c => sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z)
      ((-1) ^ m * regularizedGaussHGFun a b (a + b + m) z) (a + b + m) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hRc := (analyticOnNhd_regularizedGaussHypergeometricFun_c a b hz (a + b + m)
    (Set.mem_univ _)).differentiableAt
  have hsin : HasDerivAt (fun c : ℂ => sin (Real.pi * (c - a - b)) / Real.pi)
      (cos (Real.pi * (a + b + m - a - b)) * (Real.pi * 1) / Real.pi) (a + b + m) :=
    ((((hasDerivAt_id _).sub_const a).sub_const b).const_mul (Real.pi : ℂ)).csin.div_const _
  have hm1 : a + b + (m : ℂ) - a - b = m := by ring
  have hL := hsin.mul hRc.hasDerivAt
  have hcos : cos ((m : ℂ) * Real.pi) = (-1) ^ m := by
    rw [show ((m : ℂ) * Real.pi) = ((m * Real.pi : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_nat_mul_pi]
    push_cast; ring
  rw [hm1, mul_comm (Real.pi : ℂ) (m : ℂ), hcos, Complex.sin_nat_mul_pi, zero_div, zero_mul,
    add_zero, mul_one, mul_div_cancel_right₀ _ hπ] at hL
  exact hL

/-- The regularized function is symmetric in its numerator parameters. -/
theorem regularizedGaussHypergeometricFun_comm (a b c z : ℂ) :
    regularizedGaussHGFun a b c z = regularizedGaussHGFun b a c z := by
  rw [regularizedGaussHypergeometricFun_eq_tsum, regularizedGaussHypergeometricFun_eq_tsum]
  exact tsum_congr fun n => by ring

/-- 15.8.5 with the second series Euler-transformed, so that both series share their
logarithmic limits termwise. -/
theorem regularized_connection_one_sub_recip' (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (ht : ‖1 - 1 / z‖ < 1) :
    sin (Real.pi * (c - a - b)) / Real.pi * regularizedGaussHGFun a b c z =
      z ^ (-a) / (Gamma (c - a) * Gamma (c - b)) * regularizedGaussHGFun a (a - c + 1)
        (a + b - c + 1) (1 - 1 / z) - z ^ (-a) * ((1 - z) / z) ^ (c - a - b) / (Gamma a * Gamma b) *
        regularizedGaussHGFun (c - b) (1 - b) (c - a - b + 1) (1 - 1 / z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at ht
  have h1z : 1 - z ≠ 0 := by rintro h; rw [sub_eq_zero] at h; rw [← h] at hz; simp at hz
  rw [regularized_connection_one_sub_recip a b c hz ht,
    regularized_euler (c - a) (1 - a) (c - a - b + 1) ht,
    regularizedGaussHypergeometricFun_comm (c - a - b + 1 - (c - a)),
    show c - a - b + 1 - (c - a) = 1 - b by ring, show c - a - b + 1 - (1 - a) = c - b by ring,
    show 1 - b - (1 - a) = a - b by ring, show (1 : ℂ) - (1 - 1 / z) = z⁻¹ by ring]
  -- the elementary factors
  have hre : 0 < z.re := by
    have h1 : ‖z - 1‖ < ‖z‖ := by
      have : ‖(z - 1) / z‖ < 1 := by rw [show (z - 1) / z = 1 - 1 / z by field_simp]; exact ht
      rwa [norm_div, div_lt_one (norm_pos_iff.mpr hz0)] at this
    by_contra hneg
    rw [not_lt] at hneg
    have : ‖z‖ ≤ ‖z - 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        normSq_apply, normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero]
      nlinarith
    linarith
  have hre1 : 0 < (1 - z).re := by
    have := (re_le_norm z).trans_lt hz
    simp only [sub_re, one_re]; linarith
  have hargz : z.arg ≠ Real.pi := by
    intro h; have := (arg_eq_pi_iff.mp h).1; linarith
  have habs : ∀ w : ℂ, 0 < w.re → |w.arg| < Real.pi / 2 := fun w hw =>
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hlog : log ((1 - z) / z) = log (1 - z) + log z⁻¹ := by
    rw [div_eq_mul_inv]
    refine log_mul h1z (inv_ne_zero hz0) ?_
    have h1 := habs _ hre1
    have h2 := habs z⁻¹ (by rw [inv_re]; exact div_pos hre (normSq_pos.mpr hz0))
    rw [abs_lt] at h1 h2
    constructor <;> linarith [Real.pi_pos]
  have hfac : (1 - z) ^ (c - a - b) * z ^ (a - c) * z⁻¹ ^ (a - b) =
      z ^ (-a) * ((1 - z) / z) ^ (c - a - b) := by
    have hq : (1 - z) / z ≠ 0 := div_ne_zero h1z hz0
    rw [cpow_def_of_ne_zero hq, hlog, add_mul, exp_add, ← cpow_def_of_ne_zero h1z,
      ← cpow_def_of_ne_zero (inv_ne_zero hz0), inv_cpow _ _ hargz, inv_cpow _ _ hargz,
      ← cpow_neg, ← cpow_neg]
    have e : z ^ (a - c) * z ^ (-(a - b)) = z ^ (-a) * z ^ (-(c - a - b)) := by
      rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]; congr 1; ring
    linear_combination (1 - z) ^ (c - a - b) * e
  rw [← hfac]
  ring

/-- If `x` is not an integer, then neither is `x - n`; in particular it is not a nonpositive
  integer. -/
theorem not_neg_nat_of_not_int_sub {x : ℂ} (hx : ∀ k : ℤ, x ≠ (k : ℂ)) (n : ℕ) :
    ∀ j : ℕ, x - n ≠ -(j : ℂ) := fun j h => hx (n - j) (by push_cast; linear_combination h)

/-- `(1-x)_n = (-1)^n Γ(x)/Γ(x-n)`. -/
theorem pochhammer_one_sub_eq {x : ℂ} (hx : ∀ k : ℤ, x ≠ (k : ℂ)) (n : ℕ) :
    pochhammer (1 - x) n = (-1) ^ n * Gamma x / Gamma (x - n) := by
  induction n with
  | zero => simp [pochhammer_zero, Gamma_ne_zero (not_neg_nat_of_not_int_sub hx 0 |> fun h j => by
      simpa using h j)]
  | succ n ih =>
    have h1 := Gamma_ne_zero (not_neg_nat_of_not_int_sub hx n)
    have h2 := Gamma_ne_zero (not_neg_nat_of_not_int_sub hx (n + 1))
    have hrec : Gamma (x - n) = (x - (n + 1 : ℕ)) * Gamma (x - (n + 1 : ℕ)) := by
      rw [← Gamma_add_one _ (fun h => by
        have := not_neg_nat_of_not_int_sub hx (n + 1) 0; simp_all)]
      congr 1; push_cast; ring
    have hxn1 : x - ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h => hx (n + 1) (by
      push_cast at h ⊢; linear_combination h)
    rw [pochhammer_succ, ih, hrec]
    push_cast at hxn1 h2 ⊢
    field_simp
    ring

/-- `ψ(1-x+n) - ψ(1-x) = ψ(x-n) - ψ(x)`. -/
theorem digamma_one_sub_add_nat {x : ℂ} (hx : ∀ k : ℤ, x ≠ (k : ℂ)) (n : ℕ) :
    digamma (1 - x + n) - digamma (1 - x) = digamma (x - n) - digamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1x : ∀ j : ℕ, 1 - x + n ≠ -(j : ℂ) := fun j h => hx (1 + n + j) (by
      push_cast; linear_combination -h)
    have hxn : ∀ j : ℕ, x - (n + 1 : ℕ) ≠ -(j : ℂ) := not_neg_nat_of_not_int_sub hx (n + 1)
    have e1 : digamma (1 - x + ((n + 1 : ℕ) : ℂ)) = digamma (1 - x + n) + (1 - x + n)⁻¹ := by
      rw [show 1 - x + ((n + 1 : ℕ) : ℂ) = (1 - x + n) + 1 by push_cast; ring]
      exact digamma_apply_add_one _ h1x
    have e2 : digamma (x - n) = digamma (x - ((n + 1 : ℕ) : ℂ)) + (x - ((n + 1 : ℕ) : ℂ))⁻¹ := by
      rw [show x - (n : ℂ) = (x - ((n + 1 : ℕ) : ℂ)) + 1 by push_cast; ring]
      exact digamma_apply_add_one _ hxn
    have e3 : (x - ((n + 1 : ℕ) : ℂ))⁻¹ = -(1 - x + n)⁻¹ := by
      rw [show x - ((n + 1 : ℕ) : ℂ) = -(1 - x + n) by push_cast; ring, inv_neg]
    rw [e1]
    linear_combination ih + e2 + e3


end DLMF.Hypergeometric
