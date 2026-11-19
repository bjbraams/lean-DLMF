/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real Liouville changes of variable and coordinate sensitivity

Olver, *Asymptotics and Special Functions*, Chapter 6, Theorem 1.1,
pp. 190–191, and Lemma 8.1, p. 214, synopsis O-6.01/O-6.11.
The Schwarzian is displayed in derivatives, avoiding a second definition of
an already existing operator. Real coordinates require only `C³` regularity.
Mathlib's second- and third-order
composition formulas give the explicit Schwarzian chain rule.
-/

@[expose] public noncomputable section

open Set

namespace Real

/-- The real `C³` Schwarzian chain rule, with its complete explicit derivative formula.
Olver, Chapter 6, Theorem 1.1, synopsis O-6.01. -/
theorem schwarzian_quotient_comp {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 3 f (g t)) (hg : ContDiffAt ℝ 3 g t)
    (hfg : deriv f (g t) ≠ 0) (hgt : deriv g t ≠ 0) :
    iteratedDeriv 3 (f ∘ g) t / deriv (f ∘ g) t -
        3 / 2 * (iteratedDeriv 2 (f ∘ g) t / deriv (f ∘ g) t) ^ 2 =
      deriv g t ^ 2 * (iteratedDeriv 3 f (g t) / deriv f (g t) -
        3 / 2 * (iteratedDeriv 2 f (g t) / deriv f (g t)) ^ 2) +
      (iteratedDeriv 3 g t / deriv g t -
        3 / 2 * (iteratedDeriv 2 g t / deriv g t) ^ 2) := by
  have hd := ((hf.differentiableAt (by norm_num)).hasDerivAt.comp t
    (hg.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [iteratedDeriv_comp_three hf hg,
    iteratedDeriv_comp_two (hf.of_le (by norm_num)) (hg.of_le (by norm_num)), hd]
  field_simp
  ring

/-- The inverse-coordinate Liouville identity for a merely `C³` real coordinate.
The positive amplitude `|x'|^(-1/2)` also handles orientation reversal; it differs
from a fixed square-root choice only by a constant phase.
Olver, Chapter 6, Theorem 1.1, pp. 190–191, synopsis O-6.01. -/
theorem iteratedDeriv_liouville_inverse {x : ℝ → ℝ} {w f : ℝ → ℂ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hdx : deriv x t ≠ 0)
    (hw : ContDiffAt ℝ 2 w (x t)) (hode : iteratedDeriv 2 w (x t) = f (x t) * w (x t)) :
    let W := fun s : ℝ => ((|deriv x s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w (x s)
    iteratedDeriv 2 W t =
      (f (x t) * ((deriv x t : ℝ) : ℂ) ^ 2 -
        ((iteratedDeriv 3 x t / deriv x t -
          3 / 2 * (iteratedDeriv 2 x t / deriv x t) ^ 2 : ℝ) : ℂ) / 2) * W t := by
  let q := deriv x
  let S : ℝ → ℝ := fun s => q s ^ 2
  let A : ℝ → ℝ := fun s => |q s| ^ (-(1 / 2 : ℝ))
  have hq : ContDiffAt ℝ 2 q t := hx.derivWithin (by norm_num)
  have hq0 : q t ≠ 0 := hdx
  have hS : ContDiffAt ℝ 2 S t := hq.pow 2
  have hSpos : 0 < S t := sq_pos_of_ne_zero hq0
  have hA : ContDiffAt ℝ 2 A t := (hq.abs hq0).rpow_const_of_ne (abs_ne_zero.mpr hq0)
  have hAeq : A = fun s => S s ^ (-1 / 4 : ℝ) := by
    funext s
    dsimp only [A, S]
    calc
      |q s| ^ (-(1 / 2 : ℝ)) = |q s| ^ ((2 : ℝ) * (-1 / 4 : ℝ)) := by norm_num
      _ = (q s ^ 2) ^ (-1 / 4 : ℝ) := by rw [rpow_mul (abs_nonneg _), rpow_two, sq_abs]
  have hqd := hq.differentiableAt (by norm_num)
  have hSd : deriv S t = 2 * q t * deriv q t := by
    have heq : q ^ 2 = S := by funext s; simp only [Pi.pow_apply, S]
    rw [← heq]
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (hqd.hasDerivAt.pow 2).deriv
  have hSdd : deriv (deriv S) t = 2 * (deriv q t ^ 2 + q t * deriv (deriv q) t) := by
    have hprod := deriv_deriv_smul_scomp hq contDiffAt_id hq
    simp only [deriv_id', deriv_const', id_eq, smul_eq_mul, one_pow, mul_one, mul_zero,
      add_zero] at hprod
    have heq : S = fun s => q s * q s := by funext s; dsimp only [S]; ring
    rw [heq, hprod]
    ring
  have hAd : deriv A t = -(deriv q t) / (2 * q t) * A t := by
    rw [hAeq, (hS.differentiableAt (by norm_num)).hasDerivAt.rpow_const
      (p := (-1 / 4 : ℝ)) (Or.inl hSpos.ne') |>.deriv,
      rpow_sub_one hSpos.ne', hSd]
    dsimp only [S]
    field_simp
    ring
  have hAdd : deriv (deriv A) t =
      ((3 / 4 : ℝ) * (deriv q t / q t) ^ 2 - (1 / 2 : ℝ) * deriv (deriv q) t / q t) * A t := by
    rw [hAeq, Real.deriv_deriv_rpow_const_comp hS hSpos.ne', hSd, hSdd]
    dsimp only [S]
    field_simp
    ring
  have hcross : 2 * deriv A t * deriv x t + A t * deriv (deriv x) t = 0 := by
    dsimp only [q] at hAd
    rw [hAd]
    field_simp
    ring
  have hww := deriv_deriv_smul_scomp hA (hx.of_le (by norm_num)) hw
  rw [hcross, zero_smul, add_zero, hAdd] at hww
  have hwfn : (fun s : ℝ => ((|deriv x s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * w (x s)) =
      fun s => A s • w (x s) := by
    funext s
    exact Complex.real_smul.symm
  dsimp only
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hode ⊢
  rw [hwfn, hww, hode]
  dsimp only [A, q]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

-- Keep the continuity premise in the public comparison API.
set_option linter.unusedVariables false in
/-- A bounded logarithmic derivative controls the multiplicative sensitivity of a
positive coordinate, including the stronger exponential bounds and the source's
rational bounds. Endpoints use within-interval derivatives.
Olver, Chapter 6, Lemma 8.1, p. 214, synopsis O-6.11. -/
theorem exp_mul_le_of_abs_logDeriv_le {X X' : ℝ → ℝ} {a b K s t : ℝ}
    (hX : ContinuousOn X (Icc a b))
    (hX' : ∀ x ∈ Icc a b, HasDerivWithinAt X (X' x) (Icc a b) x)
    (hpos : ∀ x ∈ Icc a b, 0 < X x) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ Icc a b, |X' x / X x| ≤ K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    exp (-K * |s - t|) * X t ≤ X s ∧ X s ≤ exp (K * |s - t|) * X t ∧
      (K * |s - t| < 1 →
        (1 - K * |s - t|) * X t ≤ X s ∧ X s ≤ X t / (1 - K * |s - t|)) := by
  have hlog (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => log (X y)) (X' x / X x) (Icc a b) x :=
    (hX' x hx).log (hpos x hx).ne'
  have hn := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hlog
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hbound x hx :
      ‖X' x / X x‖ ≤ K).trans (le_abs_self K)) ht hs
  have hln : |log (X s) - log (X t)| ≤ K * |s - t| := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hK] using hn
  have hu : X s ≤ exp (K * |s - t|) * X t := by
    have he := exp_le_exp.mpr (by linarith [(abs_le.mp hln).2] :
      log (X s) ≤ K * |s - t| + log (X t))
    simpa only [exp_add, exp_log (hpos s hs), exp_log (hpos t ht)] using he
  have hl : exp (-K * |s - t|) * X t ≤ X s := by
    have he := exp_le_exp.mpr (by linarith [(abs_le.mp hln).1] :
      -K * |s - t| + log (X t) ≤ log (X s))
    simpa only [exp_add, exp_log (hpos s hs), exp_log (hpos t ht)] using he
  refine ⟨hl, hu, fun hlt => ?_⟩
  have he : 1 - K * |s - t| ≤ exp (-K * |s - t|) := by
    linarith [add_one_le_exp (-K * |s - t|)]
  have heup : exp (K * |s - t|) ≤ 1 / (1 - K * |s - t|) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - K * |s - t|)).mpr
    calc
      _ ≤ exp (K * |s - t|) * exp (-K * |s - t|) :=
        mul_le_mul_of_nonneg_left he (exp_pos _).le
      _ = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  refine ⟨(mul_le_mul_of_nonneg_right he (hpos t ht).le).trans hl, ?_⟩
  exact hu.trans (by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right heup (hpos t ht).le)

end Real
