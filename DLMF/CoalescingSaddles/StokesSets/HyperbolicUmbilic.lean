/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
import DLMFMathlib.Analysis.Complex.PolynomialPath
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hyperbolic umbilic Stokes set

The hyperbolic umbilic sheet of DLMF 36.5(iii) is described by 36.5.15–36.5.21.
The threshold separates real–complex saddle connections from complex–complex
connections. Continuous square roots of polynomials give level paths for both parts.
-/

public noncomputable section

open Complex Set Polynomial
open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-- The function `Y(u, X) = 8u - 24u² + X(u - 1/6)/(u(u - 1/3))^{1/2}` of the hyperbolic umbilic
Stokes set (DLMF 36.5.16). -/
@[expose,
  dlmf 36.5.E16]
def hyperbolicStokesY (u X : ℝ) : ℝ :=
  8 * u - 24 * u ^ 2 + X * (u - 1 / 6) / Real.sqrt (u * (u - 1 / 3))

/-- Defining equation of `hyperbolicStokesY`. -/
theorem hyperbolicStokesY_def (u X : ℝ) :
    hyperbolicStokesY u X =
      8 * u - 24 * u ^ 2 + X * (u - 1 / 6) / Real.sqrt (u * (u - 1 / 3)) :=
  rfl

/-- The function `f(u, X) = 16u³ - 4u² - |X|(u/(u - 1/3))^{1/2}/6` of the hyperbolic umbilic
Stokes set (DLMF 36.5.16). -/
@[expose,
  dlmf 36.5.E16]
def hyperbolicStokesF (u X : ℝ) : ℝ :=
  16 * u ^ 3 - 4 * u ^ 2 - 1 / 6 * |X| * Real.sqrt (u / (u - 1 / 3))

/-- Defining equation of `hyperbolicStokesF`. -/
theorem hyperbolicStokesF_def (u X : ℝ) :
    hyperbolicStokesF u X =
      16 * u ^ 3 - 4 * u ^ 2 - 1 / 6 * |X| * Real.sqrt (u / (u - 1 / 3)) :=
  rfl

/-- The auxiliary quantity
`w = (1/3 + u)(1 - (1 - |X|/(12u^{1/2}(1/3 + u)^{3/2}))^{1/2})` of the hyperbolic umbilic Stokes
set (DLMF 36.5.21). -/
@[expose,
  dlmf 36.5.E21]
def hyperbolicStokesW (u X : ℝ) : ℝ :=
  (1 / 3 + u) *
    (1 - Real.sqrt (1 - |X| / (12 * Real.sqrt u * (1 / 3 + u) ^ ((3 : ℝ) / 2))))

/-- Defining equation of `hyperbolicStokesW`. -/
theorem hyperbolicStokesW_def (u X : ℝ) :
    hyperbolicStokesW u X =
      (1 / 3 + u) *
        (1 - Real.sqrt (1 - |X| / (12 * Real.sqrt u * (1 / 3 + u) ^ ((3 : ℝ) / 2)))) :=
  rfl

/-- Cubic polynomial determining the hyperbolic threshold parameter. -/
private def hyperbolicThresholdPolynomial (u : ℝ) : ℝ :=
  432 * u ^ 3 + 216 * u ^ 2 + 27 * u

/-- Abscissa associated with a threshold parameter. -/
private def hyperbolicThresholdCoordinate (u : ℝ) : ℝ :=
  12 * (u + 1 / 3) * Real.sqrt (u * (u + 1 / 3))

/-- The threshold equation has a solution between zero and 1/24. -/
private lemma exists_hyperbolicThresholdParameter :
    ∃ U ∈ Ioo (0 : ℝ) (1 / 24), hyperbolicThresholdPolynomial U = 1 := by
  have hcont : Continuous hyperbolicThresholdPolynomial := by
    unfold hyperbolicThresholdPolynomial
    fun_prop
  have hh : (1 : ℝ) ∈ Icc (hyperbolicThresholdPolynomial 0)
      (hyperbolicThresholdPolynomial (1 / 24)) := by norm_num [hyperbolicThresholdPolynomial]
  obtain ⟨U, hU, hval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 24)
    hcont.continuousOn hh
  refine ⟨U, ⟨lt_of_le_of_ne hU.1 ?_, lt_of_le_of_ne hU.2 ?_⟩, hval⟩ <;>
    intro h <;> subst U <;> norm_num [hyperbolicThresholdPolynomial] at hval

/-- Squaring the threshold coordinate removes the radical. -/
private lemma hyperbolicThresholdCoordinate_sq {U : ℝ} (hU : 0 ≤ U) :
    hyperbolicThresholdCoordinate U ^ 2 = 144 * U * (U + 1 / 3) ^ 3 := by
  rw [hyperbolicThresholdCoordinate, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- A positive parameter gives a positive threshold. -/
private lemma hyperbolicThresholdCoordinate_pos {U : ℝ} (hU : 0 < U) :
    0 < hyperbolicThresholdCoordinate U := by unfold hyperbolicThresholdCoordinate; positivity

/-- For a parameter below 1/24 the positive threshold is less than one. -/
private lemma hyperbolicThresholdCoordinate_lt_one {U : ℝ} (hU : U ∈ Ioo 0 (1 / 24)) :
    hyperbolicThresholdCoordinate U < 1 := by
  have hU₀ := hU.1
  have hB : U + 1 / 3 ≤ 3 / 8 := by linarith [hU.2]
  have hbound : 144 * U * (U + 1 / 3) ^ 3 ≤ 144 * (1 / 24) * (3 / 8) ^ 3 := by
    gcongr
    exact hU.2.le
  by_contra! h
  have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
  rw [hyperbolicThresholdCoordinate_sq hU₀.le] at ht
  linarith

/-- The threshold coordinate increases weakly on the positive range. -/
private lemma monotone_hyperbolicThresholdCoordinate : MonotoneOn hyperbolicThresholdCoordinate
    (Ici 0) := by
  intro a ha b hb hab
  have ha₀ : 0 ≤ a := ha
  have hb₀ : 0 ≤ b := hb
  unfold hyperbolicThresholdCoordinate
  gcongr

/-- Squared modulus prescribed for the complex critical parameter. -/
private def hyperbolicCriticalNormSq (u X : ℝ) : ℝ :=
  |X| / 12 * Real.sqrt (u / (u - 1 / 3))

/-- Expression of the Stokes function through the squared critical modulus. -/
private lemma hyperbolicStokesF_eq_sub_normSq (u X : ℝ) :
    hyperbolicStokesF u X = 16 * u ^ 3 - 4 * u ^ 2 - 2 * hyperbolicCriticalNormSq u X := by
  rw [hyperbolicStokesF_def, hyperbolicCriticalNormSq]
  ring

/-- Algebraic relation between the squared critical modulus and the abscissa. -/
private lemma hyperbolicCriticalNormSq_identity {u X : ℝ} (hu : 0 < u / (u - 1 / 3)) :
    X ^ 2 * u = 144 * (u - 1 / 3) * hyperbolicCriticalNormSq u X ^ 2 := by
  have hne : u - 1 / 3 ≠ 0 := by intro h; rw [h, div_zero] at hu; linarith
  rw [hyperbolicCriticalNormSq, mul_pow, div_pow, sq_abs, Real.sq_sqrt hu.le]
  set b := u - 1 / 3
  field_simp [hne]
  norm_num

/-- Transformation of the squared modulus under reflection about 1/6. -/
private lemma hyperbolicCriticalNormSq_flip {u X : ℝ} (hu : 1 / 3 < u) :
    hyperbolicCriticalNormSq (1 / 3 - u) X =
      (u - 1 / 3) * hyperbolicCriticalNormSq u X / u := by
  let b := u - 1 / 3
  have hb : 0 < b := sub_pos.mpr hu
  have _hu₀ : 0 < u := by linarith
  have hrad : (1 / 3 - u) / (1 / 3 - u - 1 / 3) = b / u := by
    dsimp [b]
    rw [show 1 / 3 - u - 1 / 3 = -u by ring, show 1 / 3 - u = -(u - 1 / 3) by ring, neg_div_neg_eq]
  have hsq : (b / u * Real.sqrt (u / b)) ^ 2 = (Real.sqrt (b / u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hs
  rw [hyperbolicCriticalNormSq, hrad, hyperbolicCriticalNormSq, ← hs]
  dsimp [b]
  ring

/-- Above threshold the critical modulus exceeds the prescribed real part in magnitude. -/
private lemma hyperbolicCriticalNormSq_large {U u X : ℝ} (hU : 0 < U)
    (hval : hyperbolicThresholdPolynomial U = 1) (hu : 1 / 3 < u)
    (hX : hyperbolicThresholdCoordinate U < |X|)
    (heq : hyperbolicStokesF u X = hyperbolicStokesF (1 / 3 - u) X) :
    u ^ 2 < hyperbolicCriticalNormSq u X := by
  let q := hyperbolicCriticalNormSq u X
  let v := u - 1 / 6
  let v₀ := U + 1 / 6
  have hv : 0 < v := by dsimp [v]; linarith
  have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
  have hu₀ : 0 < u := by linarith
  have hUrel : 48 * v₀ ^ 3 = U + 1 / 3 := by
    dsimp [v₀]
    unfold hyperbolicThresholdPolynomial at hval
    linear_combination hval / 9
  simp only [hyperbolicStokesF_eq_sub_normSq, hyperbolicCriticalNormSq_flip hu] at heq
  -- Fold the local abbreviation `q` in `heq`.
  change 16 * u ^ 3 - 4 * u ^ 2 - 2 * q =
    16 * (1 / 3 - u) ^ 3 - 4 * (1 / 3 - u) ^ 2 - 2 * ((u - 1 / 3) * q / u) at heq
  have hq : q = 48 * u * v ^ 3 := by
    field_simp [hu₀.ne'] at heq
    dsimp [v]
    linear_combination -heq / 18
  have habs : |X| = 576 * v ^ 3 * Real.sqrt (u * (u - 1 / 3)) := by
    let b := u - 1 / 3
    have hb : 0 < b := sub_pos.mpr hu
    have hs : Real.sqrt (u / b) * Real.sqrt (u * b) = u := by
      rw [← Real.sqrt_mul (by positivity), show u / b * (u * b) = u ^ 2 by field_simp,
        Real.sqrt_sq hu₀.le]
    have hp : q * Real.sqrt (u * b) = |X| * u / 12 := by
      calc
        _ = |X| / 12 * (Real.sqrt (u / b) * Real.sqrt (u * b)) := by
          rw [show q = |X| / 12 * Real.sqrt (u / b) from rfl, mul_assoc]
        _ = _ := by rw [hs]; ring
    rw [hq] at hp
    apply mul_right_cancel₀ hu₀.ne'
    linear_combination -12 * hp
  have hUu : U + 1 / 3 < u := by
    by_contra! hh
    have hvs : v ≤ v₀ := by dsimp [v, v₀]; linarith
    have hrad : u * (u - 1 / 3) ≤ (U + 1 / 3) * U := by gcongr; linarith
    have hbound : 576 * v ^ 3 * Real.sqrt (u * (u - 1 / 3)) ≤
        576 * v₀ ^ 3 * Real.sqrt ((U + 1 / 3) * U) := by gcongr
    rw [habs] at hX
    have hval' : 576 * v₀ ^ 3 * Real.sqrt ((U + 1 / 3) * U) = hyperbolicThresholdCoordinate U := by
      rw [show (576 : ℝ) = 12 * 48 from by norm_num, mul_assoc, mul_assoc, ← mul_assoc 48, hUrel]
      simp only [hyperbolicThresholdCoordinate, ← mul_assoc]
      rw [mul_comm U (U + 1 / 3)]
    exact (not_le_of_gt hX) (hbound.trans_eq hval')
  have hvlt : v₀ < v := by dsimp [v₀, v]; linarith
  have hvlarge : (1 / 6 : ℝ) ≤ v := by dsimp [v]; linarith
  have hfactor : 0 < 48 * (v ^ 2 + v * v₀ + v₀ ^ 2) - 1 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6) hvlarge 2
    nlinarith [mul_nonneg hv.le hv₀.le, sq_nonneg v₀]
  have hpos := mul_pos (sub_pos.mpr hvlt) hfactor
  have hh : 48 * v ^ 3 - u = (v - v₀) * (48 * (v ^ 2 + v * v₀ + v₀ ^ 2) - 1) := by
    have hsub : v - v₀ = u - (U + 1 / 3) := by dsimp [v, v₀]; ring
    linear_combination hUrel + hsub
  have hgt : u < 48 * v ^ 3 := by linarith [hh]
  have hfinal : u ^ 2 < 48 * u * v ^ 3 := by nlinarith [mul_lt_mul_of_pos_left hgt hu₀]
  exact hfinal.trans_eq hq.symm

/-- At `-u` the squared critical modulus is `|X|/12 · √(u/(u + 1/3))`. -/
private lemma hyperbolicCriticalNormSq_neg_eq (u X : ℝ) :
    hyperbolicCriticalNormSq (-u) X = |X| / 12 * Real.sqrt (u / (u + 1 / 3)) := by
  rw [hyperbolicCriticalNormSq, show -u - 1 / 3 = -(u + 1 / 3) by ring, neg_div_neg_eq]

/-- For `u > 0` and `X ≠ 0` the squared critical modulus at `-u` is positive. -/
private lemma hyperbolicCriticalNormSq_neg_pos {u X : ℝ} (hu : 0 < u) (hX : X ≠ 0) :
    0 < hyperbolicCriticalNormSq (-u) X := by
  rw [hyperbolicCriticalNormSq_neg_eq]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- At `-u` the algebraic relation reads `X² u = 144 (u + 1/3) q²`. -/
private lemma sq_mul_eq_hyperbolicCriticalNormSq_neg {u : ℝ} (X : ℝ) (hu : 0 < u) :
    X ^ 2 * u = 144 * (u + 1 / 3) * hyperbolicCriticalNormSq (-u) X ^ 2 := by
  have hh := hyperbolicCriticalNormSq_identity (X := X) (u := -u)
    (by rw [show -u - 1 / 3 = -(u + 1 / 3) by ring, neg_div_neg_eq]; positivity)
  linear_combination -hh

/-- For `u > 0`, the quantity `w` of DLMF 36.5.21 in terms of the squared critical modulus
`q` at `-u`: `w = (u + 1/3)(1 - √(1 - q/(u(u + 1/3))))`. -/
private lemma hyperbolicStokesW_eq_of_pos {u : ℝ} (X : ℝ) (hu : 0 < u) :
    hyperbolicStokesW u X = (u + 1 / 3) *
      (1 - Real.sqrt (1 - hyperbolicCriticalNormSq (-u) X / (u * (u + 1 / 3)))) := by
  rw [hyperbolicCriticalNormSq_neg_eq, hyperbolicStokesW_def, add_comm (1 / 3 : ℝ) u]
  set b := u + 1 / 3
  have hb : 0 < b := by positivity
  have hbpow : b ^ ((3 : ℝ) / 2) = b * Real.sqrt b := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hb,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hs : Real.sqrt (u / b) * Real.sqrt (u * b) = u := by
    rw [← Real.sqrt_mul (by positivity), show u / b * (u * b) = u ^ 2 by field_simp,
      Real.sqrt_sq hu.le]
  have hsb := (Real.sqrt_pos.mpr (mul_pos hu hb)).ne'
  congr 3
  rw [hbpow, show 12 * Real.sqrt u * (b * Real.sqrt b) = 12 * Real.sqrt (u * b) * b by
    rw [Real.sqrt_mul hu.le]; ring]
  field_simp
  linear_combination |X| * hs

/-- In the small branch the parameter `X` is nonzero: for `X = 0` the left side of the
defining equation is negative while the right side vanishes. -/
private lemma ne_zero_of_hyperbolicStokes_small {u X : ℝ} (hu : 0 < u)
    (heq : hyperbolicStokesF (-u) X = X ^ 2 / (12 * hyperbolicStokesW u X) +
      4 * hyperbolicStokesW u X ^ 3 - 2 * hyperbolicStokesW u X ^ 2) : X ≠ 0 := by
  have hleftneg : 16 * (-u) ^ 3 - 4 * (-u) ^ 2 < 0 := by nlinarith [pow_pos hu 3]
  intro h
  simp only [h, hyperbolicStokesW_def, hyperbolicStokesF_def, abs_zero, zero_div,
    sub_zero, Real.sqrt_one, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_add] at heq
  linarith

/-- If `q > u(u + 1/3)` and `X² u = 144 (u + 1/3) q²`, then the threshold coordinate at `u`
lies below `|X|`. -/
private lemma hyperbolicThresholdCoordinate_lt_abs {u q X : ℝ} (hu : 0 < u)
    (hXsq : X ^ 2 * u = 144 * (u + 1 / 3) * q ^ 2) (hbad : u * (u + 1 / 3) < q) :
    hyperbolicThresholdCoordinate u < |X| := by
  have hh := (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbad (by positivity)
    (by decide : 2 ≠ 0)) (show 0 < 144 * (u + 1 / 3) by positivity))
  have hsq : hyperbolicThresholdCoordinate u ^ 2 < |X| ^ 2 := by
    rw [sq_abs, hyperbolicThresholdCoordinate_sq hu.le]
    by_contra! ht
    have ht' := mul_le_mul_of_nonneg_right ht hu.le
    nlinarith only [ht', hXsq, hh]
  exact lt_of_not_ge (fun hh => (not_le_of_gt hsq) (pow_le_pow_left₀ (abs_nonneg _) hh 2))

/-- The balance function `F(t, A) = A²/(12(t + 1/3)) + (A/6)√(t/(t + 1/3)) + 20t³ + 6t²`
separating the two branches of the hyperbolic umbilic Stokes set. -/
private def hyperbolicThresholdBalance (t A : ℝ) : ℝ :=
  A ^ 2 / (12 * (t + 1 / 3)) + A / 6 * Real.sqrt (t / (t + 1 / 3)) + 20 * t ^ 3 + 6 * t ^ 2

/-- At the threshold parameter, `F(U, H(U)) = 2/27`. -/
private lemma hyperbolicThresholdBalance_threshold {U : ℝ} (hU : 0 < U)
    (hval : hyperbolicThresholdPolynomial U = 1) :
    hyperbolicThresholdBalance U (hyperbolicThresholdCoordinate U) = 2 / 27 := by
  set B := U + 1 / 3
  set H := hyperbolicThresholdCoordinate U with hH_def
  have hB : 0 < B := by positivity
  have hh₁ : H ^ 2 / (12 * B) = 12 * U * B ^ 2 := by
    rw [show H ^ 2 = 144 * U * B ^ 3 from hyperbolicThresholdCoordinate_sq hU.le]
    field_simp
    ring
  have hh₂ : H / 6 * Real.sqrt (U / B) = 2 * U * B := by
    have hsq : Real.sqrt (U * B) * Real.sqrt (U / B) = U := by
      rw [← Real.sqrt_mul (by positivity), show U * B * (U / B) = U ^ 2 by field_simp,
        Real.sqrt_sq hU.le]
    calc
      _ = 2 * B * (Real.sqrt (U * B) * Real.sqrt (U / B)) := by
        rw [hH_def, hyperbolicThresholdCoordinate]
        ring
      _ = _ := by rw [hsq]; ring
  rw [hyperbolicThresholdBalance, hh₁, hh₂]
  unfold hyperbolicThresholdPolynomial at hval
  linear_combination 2 / 27 * hval

/-- `F(t, A)` is strictly increasing in `A ≥ 0` for `t > 0`. -/
private lemma hyperbolicThresholdBalance_lt_of_lt {t A A' : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hAA' : A < A') : hyperbolicThresholdBalance t A < hyperbolicThresholdBalance t A' := by
  have hpow := pow_lt_pow_left₀ hAA' hA (by decide : 2 ≠ 0)
  have hterm₂ : A / 6 * Real.sqrt (t / (t + 1 / 3)) ≤ A' / 6 * Real.sqrt (t / (t + 1 / 3)) := by
    gcongr
  have hterm₁ := div_lt_div_of_pos_right hpow (show 0 < 12 * (t + 1 / 3) by positivity)
  unfold hyperbolicThresholdBalance
  linarith only [hterm₁, hterm₂]

/-- For a threshold parameter `U ∈ (0, 1/24)` with threshold `H < 1`, `F(t, H)` increases on
`(0, U]`. -/
private lemma hyperbolicThresholdBalance_le_threshold {U t : ℝ} (hU : U ∈ Ioo 0 (1 / 24))
    (ht : 0 < t) (htU : t ≤ U) :
    hyperbolicThresholdBalance t (hyperbolicThresholdCoordinate U) ≤
      hyperbolicThresholdBalance U (hyperbolicThresholdCoordinate U) := by
  set B := U + 1 / 3
  set H := hyperbolicThresholdCoordinate U
  have hB : 0 < B := by have := hU.1; positivity
  have hH : 0 < H := hyperbolicThresholdCoordinate_pos hU.1
  have hH₁ : H < 1 := hyperbolicThresholdCoordinate_lt_one hU
  set r := Real.sqrt (t / (t + 1 / 3))
  set R := Real.sqrt (U / B)
  have hRT : R ^ 2 = U / B := Real.sq_sqrt (by have := hU.1; positivity)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ≤ R := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) hB]
    dsimp only [B]
    linarith [htU]
  have hR' : R ≤ 1 / 3 := by
    by_contra! hh
    have hpow := pow_lt_pow_left₀ hh (by norm_num : (0 : ℝ) ≤ 1 / 3) (by decide : 2 ≠ 0)
    rw [hRT, lt_div_iff₀ hB] at hpow
    dsimp only [B] at hpow
    linarith [hU.2]
  have hrewrite (s : ℝ) (hs : 0 < s) :
      H ^ 2 / (12 * (s + 1 / 3)) = H ^ 2 / 4 * (1 - (Real.sqrt (s / (s + 1 / 3))) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have heuler : H ^ 2 / 4 * (1 - r ^ 2) + H / 6 * r ≤ H ^ 2 / 4 * (1 - R ^ 2) + H / 6 * R := by
    have hcoef : 0 ≤ H / 6 - H ^ 2 / 4 * (R + r) := by
      have hh : H * (R + r) ≤ 2 / 3 := by
        calc
          _ ≤ 1 * (R + r) := mul_le_mul_of_nonneg_right hH₁.le (by positivity)
          _ ≤ _ := by linarith
      linarith [mul_nonneg hH.le (sub_nonneg.mpr hh)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrr) hcoef]
  rw [hyperbolicThresholdBalance, hyperbolicThresholdBalance, hrewrite t ht, hrewrite U hU.1]
  gcongr

/-- In the small branch, `q ≤ u(u + 1/3)`: otherwise `w = u + 1/3`, the balance function would
take the value `2/27` at `(u, |X|)` with `u ≤ U` and `|X| < H(U)`, contradicting its
monotonicity. -/
private lemma hyperbolicCriticalNormSq_neg_le {U u X : ℝ} (hU : U ∈ Ioo 0 (1 / 24))
    (hval : hyperbolicThresholdPolynomial U = 1) (hu : 0 < u)
    (hX : |X| < hyperbolicThresholdCoordinate U)
    (heq : hyperbolicStokesF (-u) X = X ^ 2 / (12 * hyperbolicStokesW u X) +
      4 * hyperbolicStokesW u X ^ 3 - 2 * hyperbolicStokesW u X ^ 2) :
    hyperbolicCriticalNormSq (-u) X ≤ u * (u + 1 / 3) := by
  by_contra! hbad
  have hwbad : hyperbolicStokesW u X = u + 1 / 3 := by
    rw [hyperbolicStokesW_eq_of_pos X hu, Real.sqrt_eq_zero_of_nonpos, sub_zero, mul_one]
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    simpa only [one_mul] using hbad.le
  have huU : u ≤ U := by
    by_contra! hbad'
    have hh := monotone_hyperbolicThresholdCoordinate hU.1.le hu.le hbad'.le
    linarith only [hyperbolicThresholdCoordinate_lt_abs hu
      (sq_mul_eq_hyperbolicCriticalNormSq_neg X hu) hbad, hh, hX]
  have hFu : hyperbolicThresholdBalance u |X| = 2 / 27 := by
    rw [hyperbolicStokesF_eq_sub_normSq, hwbad] at heq
    have hh : |X| / 6 * Real.sqrt (u / (u + 1 / 3)) = 2 * hyperbolicCriticalNormSq (-u) X := by
      rw [hyperbolicCriticalNormSq_neg_eq]; ring
    rw [hyperbolicThresholdBalance, sq_abs, hh]
    linear_combination -heq
  linarith only [hFu, hyperbolicThresholdBalance_threshold hU.1 hval,
    hyperbolicThresholdBalance_lt_of_lt hu (abs_nonneg X) hX,
    hyperbolicThresholdBalance_le_threshold hU hu huU]

/-- For `0 < q ≤ u b` with `b = u + 1/3`, the quantity `w = b(1 - √(1 - q/(ub)))` satisfies
`0 < w ≤ b` and `w² - 2bw = -bq/u`. -/
private lemma hyperbolicStokesW_bounds {u q w : ℝ} (hu : 0 < u) (hq : 0 < q)
    (hqb : q ≤ u * (u + 1 / 3))
    (hwdef : w = (u + 1 / 3) * (1 - Real.sqrt (1 - q / (u * (u + 1 / 3))))) :
    0 < w ∧ w ≤ u + 1 / 3 ∧ w ^ 2 - 2 * (u + 1 / 3) * w = -(u + 1 / 3) * q / u := by
  set b := u + 1 / 3
  have hb : 0 < b := by positivity
  have hrad₀ : 0 ≤ 1 - q / (u * b) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact hqb
  have hrad₁ : 1 - q / (u * b) < 1 := by
    linarith [div_pos hq (show 0 < u * b by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · have hh := Real.sqrt_lt_sqrt hrad₀ hrad₁
    rw [Real.sqrt_one] at hh
    rw [hwdef]
    positivity
  · rw [hwdef]
    exact mul_le_of_le_one_right hb.le (by linarith [Real.sqrt_nonneg (1 - q / (u * b))])
  · calc
      _ = b ^ 2 * (Real.sqrt (1 - q / (u * b)) ^ 2 - 1) := by rw [hwdef]; ring
      _ = _ := by
        rw [Real.sq_sqrt hrad₀]
        field_simp [hu.ne', hb.ne']
        ring

/-- The algebraic core of the small branch: the relations between `q`, `w` and `X` force
`u² < q`. -/
private lemma sq_lt_of_hyperbolicStokes_small {u q w X : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hwb : w ≤ u + 1 / 3) (hwrel : w ^ 2 - 2 * (u + 1 / 3) * w = -(u + 1 / 3) * q / u)
    (hXsq : X ^ 2 * u = 144 * (u + 1 / 3) * q ^ 2)
    (he : 16 * (-u) ^ 3 - 4 * (-u) ^ 2 - 2 * q = X ^ 2 / (12 * w) + 4 * w ^ 3 - 2 * w ^ 2) :
    u ^ 2 < q := by
  set b := u + 1 / 3
  have hb : 0 < b := by positivity
  have hleftneg : 16 * (-u) ^ 3 - 4 * (-u) ^ 2 < 0 := by nlinarith [pow_pos hu 3]
  by_contra! hbad
  have hwrel' : u * (w ^ 2 - 2 * b * w) + b * q = 0 := by
    linear_combination (eq_div_iff hu.ne').mp hwrel
  have hwu : u * w ≤ q := by
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * (u * w) = u * w * b := by ring
      _ ≤ u * w * (2 * b - w) :=
        mul_le_mul_of_nonneg_left (by linarith only [hwb]) (mul_nonneg hu.le hw.le)
      _ = b * q := by linear_combination -hwrel'
  have hwle : w ≤ u := (mul_le_mul_iff_right₀ hu).mp (by nlinarith only [hwu, hbad])
  have hwsq : w ^ 2 ≤ q := (by nlinarith [mul_le_mul_of_nonneg_right hwle hw.le] :
    w ^ 2 ≤ u * w).trans hwu
  have hquot : X ^ 2 / (12 * w) = 12 * q * (2 * b - w) := by
    rw [div_eq_iff (by positivity : 12 * w ≠ 0)]
    apply (mul_left_injective₀ hu.ne')
    linear_combination hXsq + 144 * q * hwrel'
  have hq : 0 < q := lt_of_lt_of_le (mul_pos hu hw) hwu
  have hterm : 4 * q ≤ 12 * q * (2 * b - w) := by
    have hb₀ : 1 / 3 ≤ 2 * b - w := by dsimp only [b] at hwb ⊢; linarith
    calc
      _ = 12 * q * (1 / 3) := by ring
      _ ≤ _ := by gcongr
  rw [hquot] at he
  linarith [pow_pos hw 3, hleftneg]

/-- The order parameter in the small-`|X|` branch is in the real radical domain. -/
private lemma hyperbolicCriticalNormSq_small {U u X : ℝ} (hU : U ∈ Ioo 0 (1 / 24))
    (hval : hyperbolicThresholdPolynomial U = 1) (hu : 0 < u)
    (hX : |X| < hyperbolicThresholdCoordinate U)
    (heq : hyperbolicStokesF (-u) X = X ^ 2 / (12 * hyperbolicStokesW u X) +
      4 * hyperbolicStokesW u X ^ 3 - 2 * hyperbolicStokesW u X ^ 2) :
    ∃ (q w : ℝ), u ^ 2 < q ∧ 0 < w ∧
      q = hyperbolicCriticalNormSq (-u) X ∧ w = hyperbolicStokesW u X ∧
      w ^ 2 - 2 * (u + 1 / 3) * w = -(u + 1 / 3) * q / u := by
  have hq := hyperbolicCriticalNormSq_neg_pos hu (ne_zero_of_hyperbolicStokes_small hu heq)
  have hqb := hyperbolicCriticalNormSq_neg_le hU hval hu hX heq
  obtain ⟨hw, hwb, hwrel⟩ := hyperbolicStokesW_bounds hu hq hqb (hyperbolicStokesW_eq_of_pos X hu)
  have he : 16 * (-u) ^ 3 - 4 * (-u) ^ 2 - 2 * hyperbolicCriticalNormSq (-u) X =
      X ^ 2 / (12 * hyperbolicStokesW u X) + 4 * hyperbolicStokesW u X ^ 3 -
        2 * hyperbolicStokesW u X ^ 2 := by
    simpa only [hyperbolicStokesF_eq_sub_normSq] using heq
  exact ⟨_, _, sq_lt_of_hyperbolicStokes_small hu hw hwb hwrel
    (sq_mul_eq_hyperbolicCriticalNormSq_neg X hu) he, hw, rfl, rfl, hwrel⟩

/-- The shifted sum and difference saddle coordinates of the hyperbolic phase. -/
private def hyperbolicUmbilicCoordinates (p d : ℂ) : ℂ × ℂ :=
  (p + 1 / 6 + d, p + 1 / 6 - d)

/-- Saddle coordinates reconstructed from a complex parameter. -/
private def hyperbolicUmbilicSaddle (X : ℝ) (p : ℂ) : ℂ × ℂ :=
  hyperbolicUmbilicCoordinates p (-(X : ℂ) / (12 * p))

/-- Reduced polynomial equation for the hyperbolic umbilic saddles. -/
private def hyperbolicUmbilicReducedPolynomial (x y : ℝ) : ℂ[X] :=
  C 2 * X ^ 3 + C 2 * X ^ 2 + C (1 / 2 + (x : ℂ) + y) * X + C (1 / 27 + ((x : ℂ) + y) / 6)

/-- The potential in the reduced saddle coordinates. -/
private lemma hyperbolicUmbilicPotential_reduced (p d : ℂ) (x y : ℝ) :
    hyperbolicUmbilicPotential (hyperbolicUmbilicCoordinates p d).1
      (hyperbolicUmbilicCoordinates p d).2 x y 1 =
        (hyperbolicUmbilicReducedPolynomial x y).eval p + 6 * p * d ^ 2 + ((x : ℂ) - y) * d := by
  simp [hyperbolicUmbilicPotential_def, hyperbolicUmbilicCoordinates,
    hyperbolicUmbilicReducedPolynomial]
  ring

/-- Evaluation of the potential at a parametrized saddle. -/
private lemma hyperbolicUmbilicPotential_saddle (x y : ℝ) {p : ℂ} (hp : p ≠ 0) :
    hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) p).1
      (hyperbolicUmbilicSaddle (x - y) p).2 x y 1 =
        (hyperbolicUmbilicReducedPolynomial x y).eval p - ((x : ℂ) - y) ^ 2 / (24 * p) := by
  rw [hyperbolicUmbilicSaddle, hyperbolicUmbilicPotential_reduced]
  push_cast
  field_simp
  ring

/-- First partial derivative of the hyperbolic potential. -/
private lemma hyperbolicUmbilicPotential_deriv_fst (s t : ℂ) (x y z : ℝ) :
    deriv (fun v => hyperbolicUmbilicPotential v t x y z) s = 3 * s ^ 2 + (z : ℂ) * t + x := by
  have hD := (((((hasDerivAt_id s).pow 3).add_const (t ^ 3)).add
    ((hasDerivAt_id s).const_mul ((z : ℂ) * t))).add_const ((y : ℂ) * t)).add
      ((hasDerivAt_id s).const_mul (x : ℂ))
  have he : (fun v => hyperbolicUmbilicPotential v t x y z) =
      fun v : ℂ => v ^ 3 + t ^ 3 + (z * t) * v + y * t + x * v := by
    funext v
    simp only [hyperbolicUmbilicPotential_def]
    ring
  rw [he]
  have hh := hD.deriv
  simp only [Pi.add_apply, Pi.pow_apply, id_eq] at hh
  convert hh using 1
  norm_num

/-- Second partial derivative of the hyperbolic potential. -/
private lemma hyperbolicUmbilicPotential_deriv_snd (s t : ℂ) (x y z : ℝ) :
    deriv (fun v => hyperbolicUmbilicPotential s v x y z) t = 3 * t ^ 2 + (z : ℂ) * s + y := by
  have he : (fun v => hyperbolicUmbilicPotential s v x y z) =
      fun v => hyperbolicUmbilicPotential v s y x z := by
    funext v
    simp only [hyperbolicUmbilicPotential_def]
    ring
  rw [he, hyperbolicUmbilicPotential_deriv_fst]

/-- A suitable quartic root yields a critical point of the hyperbolic potential. -/
private lemma hyperbolicUmbilicPotential_criticalPoint_of_quartic {x y : ℝ} {p : ℂ} (hp : p ≠ 0)
    (h : p ^ 4 + 2 / 3 * p ^ 3 + (1 / 2 + (x : ℂ) + y) / 6 * p ^ 2 +
      ((x : ℂ) - y) ^ 2 / 144 = 0) :
    IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t x y 1)
      (hyperbolicUmbilicSaddle (x - y) p).1 (hyperbolicUmbilicSaddle (x - y) p).2 ∧
      hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) p).1
        (hyperbolicUmbilicSaddle (x - y) p).2 x y 1 =
        -4 * p ^ 3 - 2 * p ^ 2 - ((x : ℂ) - y) ^ 2 / (12 * p) + (1 / 27 + ((x : ℂ) + y) / 6) := by
  let S := (hyperbolicUmbilicSaddle (x - y) p).1
  let T := (hyperbolicUmbilicSaddle (x - y) p).2
  have hcoef : 1 / 2 + (x : ℂ) + y = -6 * p ^ 2 - 4 * p - ((x : ℂ) - y) ^ 2 / (24 * p ^ 2) := by
    field_simp
    linear_combination 288 * h
  have hSum : (3 * S ^ 2 + T + (x : ℂ)) + (3 * T ^ 2 + S + (y : ℂ)) = 0 := by
    dsimp only [S, T, hyperbolicUmbilicSaddle, hyperbolicUmbilicCoordinates]
    push_cast
    field_simp
    linear_combination 31104 * h
  have hDiff : (3 * S ^ 2 + T + (x : ℂ)) - (3 * T ^ 2 + S + (y : ℂ)) = 0 := by
    dsimp only [S, T, hyperbolicUmbilicSaddle, hyperbolicUmbilicCoordinates]
    push_cast
    field_simp
    ring
  constructor
  · rw [isCriticalPoint₂_iff, hyperbolicUmbilicPotential_deriv_fst,
      hyperbolicUmbilicPotential_deriv_snd]
    simp only [Complex.ofReal_one, one_mul]
    constructor
    · linear_combination (hSum + hDiff) / 2
    · linear_combination (hSum - hDiff) / 2
  · rw [hyperbolicUmbilicPotential_saddle x y hp]
    simp only [hyperbolicUmbilicReducedPolynomial, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, hcoef]
    field_simp
    ring

/-- The sum of the two coordinates determines the saddle parameter. -/
private lemma hyperbolicUmbilicSaddle_sum (X : ℝ) (p : ℂ) :
    (hyperbolicUmbilicSaddle X p).1 + (hyperbolicUmbilicSaddle X p).2 = 2 * p + 1 / 3 := by
  dsimp only [hyperbolicUmbilicSaddle, hyperbolicUmbilicCoordinates]
  ring

/-- A nonreal parameter gives a nonreal saddle. -/
private lemma hyperbolicUmbilicSaddle_nonreal {X : ℝ} {p : ℂ} (hp : p.im ≠ 0) :
    (hyperbolicUmbilicSaddle X p).1.im ≠ 0 ∨ (hyperbolicUmbilicSaddle X p).2.im ≠ 0 := by
  by_contra! h
  have hh := congrArg Complex.im (hyperbolicUmbilicSaddle_sum X p)
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im, h.1, h.2] at hh
  exact hp hh

/-- Different real parts of parameters distinguish the saddles. -/
private lemma hyperbolicUmbilicSaddle_distinct_of_re {X : ℝ} {a b : ℂ} (hne : a.re ≠ b.re) :
    hyperbolicUmbilicSaddle X a ≠ hyperbolicUmbilicSaddle X b := by
  intro h
  have hh := congrArg (fun z : ℂ × ℂ => (z.1 + z.2).re) h
  -- Beta-reduce the congruence before rewriting the saddle sums.
  change ((hyperbolicUmbilicSaddle X a).1 + (hyperbolicUmbilicSaddle X a).2).re =
    ((hyperbolicUmbilicSaddle X b).1 + (hyperbolicUmbilicSaddle X b).2).re at hh
  rw [hyperbolicUmbilicSaddle_sum, hyperbolicUmbilicSaddle_sum] at hh
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    at hh
  exact hne (by linarith)

/-- Saddles with different parameter real parts cannot be conjugate. -/
private lemma hyperbolicUmbilicSaddle_not_conj_of_re {X : ℝ} {a b : ℂ} (hne : a.re ≠ b.re) :
    hyperbolicUmbilicSaddle X b ≠
      ((starRingEnd ℂ) (hyperbolicUmbilicSaddle X a).1,
        (starRingEnd ℂ) (hyperbolicUmbilicSaddle X a).2) := by
  intro h
  have hh := congrArg (fun z : ℂ × ℂ => (z.1 + z.2).re) h
  have hha : ((hyperbolicUmbilicSaddle X b).1 + (hyperbolicUmbilicSaddle X b).2).re =
      ((hyperbolicUmbilicSaddle X a).1 + (hyperbolicUmbilicSaddle X a).2).re := by
    simpa only [Complex.add_re, Complex.conj_re] using hh
  rw [hyperbolicUmbilicSaddle_sum, hyperbolicUmbilicSaddle_sum] at hha
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    at hha
  exact hne (by linarith)

/-- Lift an affine path in the first reduced coordinate to a constant-real-phase path
between the corresponding saddles. -/
private lemma hyperbolicUmbilicSaddle_connection {x y : ℝ} {a b : ℂ} (hne : a.re ≠ b.re)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, a + (b - a) * (t : ℂ) ≠ 0)
    (ha : IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t x y 1)
      (hyperbolicUmbilicSaddle (x - y) a).1 (hyperbolicUmbilicSaddle (x - y) a).2)
    (hb : IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t x y 1)
      (hyperbolicUmbilicSaddle (x - y) b).1 (hyperbolicUmbilicSaddle (x - y) b).2)
    (hlevel : (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) a).1
      (hyperbolicUmbilicSaddle (x - y) a).2 x y 1).re =
      (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) b).1
        (hyperbolicUmbilicSaddle (x - y) b).2 x y 1).re) :
    IsSaddleConnection₂ (fun s t => hyperbolicUmbilicPotential s t x y 1)
      (hyperbolicUmbilicSaddle (x - y) a) (hyperbolicUmbilicSaddle (x - y) b) := by
  have ha₀ : a ≠ 0 := by simpa using havoid 0 (by norm_num)
  have hb₀ : b ≠ 0 := by simpa using havoid 1 (by norm_num)
  rw [hyperbolicUmbilicPotential_saddle x y ha₀,
    hyperbolicUmbilicPotential_saddle x y hb₀] at hlevel
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγp⟩ := Complex.exists_phasePath_of_polynomial_quadratic
    (hyperbolicUmbilicReducedPolynomial x y) (k := 6) (e := (x : ℂ) - y) (by norm_num) havoid
    (by norm_num at hlevel ⊢; exact hlevel)
  let Γ (t : ℝ) := hyperbolicUmbilicCoordinates (γ t).1 (γ t).2
  refine ⟨ha, hb, hyperbolicUmbilicSaddle_distinct_of_re hne, Γ, ?_, ?_, ?_, ?_⟩
  · exact ((show Continuous (fun p : ℂ × ℂ => hyperbolicUmbilicCoordinates p.1 p.2) by
        unfold hyperbolicUmbilicCoordinates; fun_prop).comp_continuousOn hγ)
  · simp [Γ, hγ₀, hyperbolicUmbilicSaddle, Complex.ofReal_sub]
    congr 1
    ring
  · simp [Γ, hγ₁, hyperbolicUmbilicSaddle, Complex.ofReal_sub]
    congr 1
    ring
  · intro t ht
    dsimp only [Γ]
    rw [hyperbolicUmbilicPotential_saddle x y ha₀]
    rw [hyperbolicUmbilicPotential_reduced]
    norm_num at hγp ⊢
    exact hγp t ht.1 ht.2

/-- Parametric ordinate expressed using the squared critical modulus. -/
private lemma hyperbolicStokesY_eq_of_normSq {u X : ℝ} (hu : u < 0 ∨ 1 / 3 < u) :
    hyperbolicStokesY u (if u < 0 then -|X| else |X|) =
      8 * u - 24 * u ^ 2 + 12 * hyperbolicCriticalNormSq u X * (u - 1 / 6) / u := by
  let q := hyperbolicCriticalNormSq u X
  let b := u - 1 / 3
  let c := if u < 0 then -|X| else |X|
  have hpos : 0 < u * b := by
    rcases hu with hu | hu
    · exact mul_pos_of_neg_of_neg hu (by dsimp [b]; linarith)
    · exact mul_pos (by linarith) (sub_pos.mpr hu)
  have hdiv : 0 < u / b := by
    rcases hu with hu | hu
    · exact div_pos_of_neg_of_neg hu (by dsimp [b]; linarith)
    · exact div_pos (by linarith) (sub_pos.mpr hu)
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').2
  have hu₀ : u ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').1
  have hs : Real.sqrt (u / b) * Real.sqrt (u * b) = |u| := by
    rw [← Real.sqrt_mul hdiv.le, show u / b * (u * b) = u ^ 2 by field_simp,
      Real.sqrt_sq_eq_abs]
  have hcu : c * u = |X| * |u| := by
    dsimp [c]
    rcases hu with hu | hu
    · rw [ite_eq_left hu, abs_of_neg hu]; ring
    · have hpos : 0 < u := by linarith
      rw [ite_eq_right hpos.not_gt, abs_of_pos hpos]
  have he : c / Real.sqrt (u * b) = 12 * q / u := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hpos).ne' hu₀, hcu,
      show q = |X| / 12 * Real.sqrt (u / b) from rfl, ← hs]
    ring
  rw [hyperbolicStokesY_def]
  -- Fold the local abbreviations `c`, `b` and `q`.
  change 8 * u - 24 * u ^ 2 + c * (u - 1 / 6) / Real.sqrt (u * b) =
    8 * u - 24 * u ^ 2 + 12 * q * (u - 1 / 6) / u
  rw [show c * (u - 1 / 6) / Real.sqrt (u * b) = (c / Real.sqrt (u * b)) * (u - 1 / 6) by ring, he]
  ring

/-- Transformation of the Stokes ordinate under parameter reflection. -/
private lemma hyperbolicStokesY_flip {u X : ℝ} (hu : 1 / 3 < u) :
    hyperbolicStokesY (1 / 3 - u) (-|X|) = hyperbolicStokesY u |X| := by
  have hu₀ : 0 < u := by linarith
  have huv := sub_neg.mpr hu
  have h₀ := hyperbolicStokesY_eq_of_normSq (X := X) (Or.inr hu)
  have h₁ := hyperbolicStokesY_eq_of_normSq (X := X) (Or.inl huv)
  rw [ite_eq_right hu₀.not_gt] at h₀
  rw [ite_eq_left huv] at h₁
  rw [h₀, h₁, hyperbolicCriticalNormSq_flip hu]
  have hratio : (u - 1 / 3) / (1 / 3 - u) = -1 := by
    rw [show 1 / 3 - u = -(u - 1 / 3) by ring, div_neg, div_self (sub_ne_zero.mpr hu.ne')]
  calc
    _ = 8 * (1 / 3 - u) - 24 * (1 / 3 - u) ^ 2 +
        12 * ((u - 1 / 3) / (1 / 3 - u)) * hyperbolicCriticalNormSq u X *
          (1 / 3 - u - 1 / 6) / u := by ring
    _ = _ := by rw [hratio]; ring

/-- Factorization of the hyperbolic saddle quartic. -/
private lemma hyperbolicUmbilicQuartic_factor {x y u : ℝ} (hu : u < 0 ∨ 1 / 3 < u)
    (hY : 1 / 2 + x + y = hyperbolicStokesY u (if u < 0 then -|x - y| else |x - y|)) (p : ℂ) :
    p ^ 4 + 2 / 3 * p ^ 3 + (1 / 2 + (x : ℂ) + y) / 6 * p ^ 2 + ((x : ℂ) - y) ^ 2 / 144 =
      (p ^ 2 + 2 * (u : ℂ) * p + hyperbolicCriticalNormSq u (x - y)) *
        (p ^ 2 + 2 * (1 / 3 - (u : ℂ)) * p +
          ((u : ℂ) - 1 / 3) * hyperbolicCriticalNormSq u (x - y) / u) := by
  let q := hyperbolicCriticalNormSq u (x - y)
  have hu₀ : u ≠ 0 := by rcases hu with hu | hu <;> linarith
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₀
  have hdiv : 0 < u / (u - 1 / 3) := by
    rcases hu with hu | hu
    · exact div_pos_of_neg_of_neg hu (by linarith)
    · exact div_pos (by linarith) (sub_pos.mpr hu)
  have hXsq := hyperbolicCriticalNormSq_identity (X := x - y) hdiv
  have hXC := congrArg Complex.ofReal hXsq
  push_cast at hXC
  rw [hyperbolicStokesY_eq_of_normSq hu] at hY
  have hYC := congrArg Complex.ofReal hY
  push_cast at hYC
  -- Fold the local abbreviations in the cast equation.
  change (1 / 2 : ℂ) + x + y = 8 * (u : ℂ) - 24 * (u : ℂ) ^ 2 +
    12 * (q : ℂ) * ((u : ℂ) - 1 / 6) / u at hYC
  rw [hYC]
  field_simp
  linear_combination 108 * hXC

/-- Existence of a saddle parameter in the upper half-plane with prescribed real part. -/
private lemma hyperbolicUmbilicSaddle_exists_complex_of_param {x y u : ℝ}
    (hu : u < 0 ∨ 1 / 3 < u)
    (hq : u ^ 2 < hyperbolicCriticalNormSq u (x - y))
    (hY : 1 / 2 + x + y = hyperbolicStokesY u (if u < 0 then -|x - y| else |x - y|)) :
    ∃ p : ℂ, p.re = -u ∧ 0 < p.im ∧
      IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t x y 1)
        (hyperbolicUmbilicSaddle (x - y) p).1 (hyperbolicUmbilicSaddle (x - y) p).2 ∧
      (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) p).1
        (hyperbolicUmbilicSaddle (x - y) p).2 x y 1).re =
          hyperbolicStokesF u (x - y) + (1 / 27 + (x + y) / 6) := by
  let q := hyperbolicCriticalNormSq u (x - y)
  let v := Real.sqrt (q - u ^ 2)
  have hqpos : 0 < q := (sq_nonneg u).trans_lt hq
  have hv : 0 < v := Real.sqrt_pos.2 (sub_pos.mpr hq)
  have hvsq : v ^ 2 = q - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hq.le)
  let p : ℂ := -(u : ℂ) + I * (v : ℂ)
  have hp_re : p.re = -u := by simp [p, Complex.add_re, Complex.mul_re]
  have hp_im : p.im = v := by simp [p, Complex.add_im, Complex.mul_im]
  have hp_im_pos : 0 < p.im := hp_im ▸ hv
  have hp : p ≠ 0 := fun h => hp_im_pos.ne' (by simp [h])
  have hpquad : p ^ 2 + 2 * (u : ℂ) * p + q = 0 := by
    have hh := congrArg Complex.ofReal hvsq
    push_cast at hh
    dsimp only [p]
    linear_combination -hh + (v : ℂ) ^ 2 * Complex.I_sq
  have hpol := (hyperbolicUmbilicQuartic_factor hu hY p).trans (by rw [hpquad, zero_mul])
  obtain ⟨hpcrit, hpphase⟩ := hyperbolicUmbilicPotential_criticalPoint_of_quartic hp hpol
  refine ⟨p, hp_re, hp_im_pos, hpcrit, ?_⟩
  have hns : Complex.normSq p = q := by
    rw [Complex.normSq_apply, hp_re, hp_im]
    nlinarith only [hvsq]
  have hdiv : 0 < u / (u - 1 / 3) := by
    rcases hu with hu | hu
    · exact div_pos_of_neg_of_neg hu (by linarith)
    · exact div_pos (by linarith) (sub_pos.mpr hu)
  have hXsq := hyperbolicCriticalNormSq_identity (X := x - y) hdiv
  have hquot : (-((x : ℂ) - y) ^ 2 / (12 * p)).re = 12 * (u - 1 / 3) * q := by
    have he : -((x : ℂ) - y) ^ 2 / (12 * p) = (↑(-((x - y) ^ (2 : ℕ)) / 12 : ℝ) : ℂ) * p⁻¹ := by
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [he]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re, hp_re, hns]
    field_simp [hqpos.ne']
    linear_combination 3 * hXsq
  rw [hpphase, sub_eq_add_neg, ← neg_div, Complex.add_re, Complex.add_re, hquot,
    hyperbolicStokesF_eq_sub_normSq]
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.add_re,
    Complex.div_re, hp_re, hp_im]
  linear_combination (2 - 12 * u) * hvsq

/-- Sufficient conditions for the normalized complex Stokes set. -/
private lemma mem_umbilicComplexStokesSet_hyperbolic_normalized {U x y u : ℝ} (hU : 0 < U)
    (hval : hyperbolicThresholdPolynomial U = 1) (hu : 1 / 3 < u)
    (hX : hyperbolicThresholdCoordinate U < |x - y|)
    (heq : hyperbolicStokesF u (x - y) = hyperbolicStokesF (1 / 3 - u) (x - y))
    (hY : 1 / 2 + x + y = hyperbolicStokesY u |x - y|) :
    (x, y, 1) ∈ umbilicComplexStokesSet hyperbolicUmbilicPotential := by
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 / 3 - u < 0 := sub_neg.mpr hu
  have hq := hyperbolicCriticalNormSq_large hU hval hu hX heq
  have hq' : (1 / 3 - u) ^ 2 < hyperbolicCriticalNormSq (1 / 3 - u) (x - y) := by
    rw [hyperbolicCriticalNormSq_flip hu, lt_div_iff₀ hu₀]
    have hp := mul_lt_mul_of_pos_left hq (sub_pos.mpr hu)
    have hh := mul_pos hu₀ (sub_pos.mpr hu)
    have hl := mul_pos hh (by norm_num : (0 : ℝ) < 1 / 3)
    nlinarith only [hp, hl]
  obtain ⟨p, hpr, hpi, hpcrit, hplevel⟩ :=
    hyperbolicUmbilicSaddle_exists_complex_of_param (Or.inr hu) hq (by simpa [hu₀.not_gt] using hY)
  obtain ⟨q, hqr, hqi, hqcrit, hqlevel⟩ :=
    hyperbolicUmbilicSaddle_exists_complex_of_param (Or.inl hu₁) hq' (by
      simpa only [ite_eq_left hu₁, hyperbolicStokesY_flip hu] using hY)
  have hpq : p.re ≠ q.re := by rw [hpr, hqr]; linarith
  have hphas : (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) p).1
      (hyperbolicUmbilicSaddle (x - y) p).2 x y 1).re =
      (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) q).1
        (hyperbolicUmbilicSaddle (x - y) q).2 x y 1).re := by
    rw [hplevel, hqlevel, heq]
  have hav (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + (q - p) * (t : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.zero_im] at him
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · rw [he] at him
      linarith
    · have hpos := mul_pos (sub_pos.mpr hlt) hpi
      nlinarith [mul_nonneg ht.1 hqi.le]
  exact ⟨hyperbolicUmbilicSaddle (x - y) p, hyperbolicUmbilicSaddle (x - y) q,
    hyperbolicUmbilicSaddle_nonreal hpi.ne', hyperbolicUmbilicSaddle_nonreal hqi.ne',
    hyperbolicUmbilicSaddle_not_conj_of_re hpq,
    hyperbolicUmbilicSaddle_connection hpq hav hpcrit hqcrit hphas⟩

/-- Sufficient conditions for the normalized hyperbolic Stokes set. -/
private lemma mem_umbilicStokesSet_hyperbolic_normalized {U x y u : ℝ} (hU : U ∈ Ioo 0 (1 / 24))
    (hval : hyperbolicThresholdPolynomial U = 1) (hu : 0 < u)
    (hX : |x - y| < hyperbolicThresholdCoordinate U)
    (heq : hyperbolicStokesF (-u) (x - y) = (x - y) ^ 2 / (12 * hyperbolicStokesW u (x - y)) +
      4 * hyperbolicStokesW u (x - y) ^ 3 - 2 * hyperbolicStokesW u (x - y) ^ 2)
    (hY : 1 / 2 + x + y = hyperbolicStokesY (-u) (-|x - y|)) :
    (x, y, 1) ∈ umbilicStokesSet hyperbolicUmbilicPotential := by
  obtain ⟨q, w, hq, hw, hqeq, hweq, hwrel⟩ := hyperbolicCriticalNormSq_small hU hval hu hX heq
  have huneg : -u < 0 := neg_neg_of_pos hu
  have hY' : 1 / 2 + x + y = hyperbolicStokesY (-u) (if -u < 0 then -|x - y| else |x - y|) := by
    simpa only [ite_eq_left huneg] using hY
  have hqu : (-u) ^ 2 < hyperbolicCriticalNormSq (-u) (x - y) := by rw [neg_sq, ← hqeq]; exact hq
  obtain ⟨p, hpr, hpi, hpcrit, hplevel⟩ :=
    hyperbolicUmbilicSaddle_exists_complex_of_param (Or.inl huneg) hqu hY'
  let a := -(w : ℂ)
  have ha : a ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hw.ne')
  have haquad : a ^ 2 + 2 * (1 / 3 - ((-u : ℝ) : ℂ)) * a +
      (((-u : ℝ) : ℂ) - 1 / 3) * hyperbolicCriticalNormSq (-u) (x - y) / ((-u : ℝ) : ℂ) = 0 := by
    have hh := congrArg Complex.ofReal hwrel
    push_cast at hh ⊢
    rw [← hqeq]
    dsimp only [a]
    have he : (-(u : ℂ) - 1 / 3) * q / -(u : ℂ) = ((u : ℂ) + 1 / 3) * q / u := by
      rw [show -(u : ℂ) - 1 / 3 = -((u : ℂ) + 1 / 3) by ring, neg_mul, neg_div_neg_eq]
    rw [he]
    linear_combination hh
  have hapol := (hyperbolicUmbilicQuartic_factor (Or.inl huneg) hY' a).trans
    (by rw [haquad, mul_zero])
  obtain ⟨hacrit, haphase⟩ := hyperbolicUmbilicPotential_criticalPoint_of_quartic ha hapol
  have hphas : (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) a).1
      (hyperbolicUmbilicSaddle (x - y) a).2 x y 1).re =
      (hyperbolicUmbilicPotential (hyperbolicUmbilicSaddle (x - y) p).1
        (hyperbolicUmbilicSaddle (x - y) p).2 x y 1).re := by
    rw [haphase, hplevel, heq, ← hweq]
    have hval : -4 * a ^ 3 - 2 * a ^ 2 - ((x : ℂ) - y) ^ 2 / (12 * a) +
        (1 / 27 + ((x : ℂ) + y) / 6) =
          (( (x - y) ^ (2 : ℕ) / (12 * w) + 4 * w ^ (3 : ℕ) - 2 * w ^ (2 : ℕ) +
            (1 / 27 + (x + y) / 6) : ℝ) : ℂ) := by
      dsimp only [a]
      push_cast
      have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      field_simp
      ring
    rw [hval, Complex.ofReal_re]
  have hap : a.re ≠ p.re := by rw [hpr]; simp [a]; linarith
  have hav (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + (p - a) * (t : ℂ) ≠ 0 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simpa [← h] using ha
    · intro he
      have hh := congrArg Complex.im he
      simp [a, Complex.add_im, Complex.mul_im, hpi.ne', h.ne'] at hh
  let s : ℝ := -w + 1 / 6 + (-(x - y)) / (12 * (-w))
  let t : ℝ := -w + 1 / 6 - (-(x - y)) / (12 * (-w))
  refine ⟨s, t, hyperbolicUmbilicSaddle (x - y) p, hyperbolicUmbilicSaddle_nonreal hpi.ne', ?_⟩
  have hst : ((s : ℂ), (t : ℂ)) = hyperbolicUmbilicSaddle (x - y) a := by
    dsimp [s, t, a, hyperbolicUmbilicSaddle, hyperbolicUmbilicCoordinates]
    push_cast
    rfl
  rw [hst]
  exact hyperbolicUmbilicSaddle_connection hap hav hacrit hpcrit hphas

/-- Simultaneous scaling of both saddle coordinates. -/
private def hyperbolicSaddleScale (ρ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((ρ : ℂ) * p.1, (ρ : ℂ) * p.2)

/-- Nonzero saddle scaling is injective. -/
private lemma injective_hyperbolicSaddleScale {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (hyperbolicSaddleScale ρ) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  intro p q h
  exact Prod.ext (mul_left_cancel₀ hρ' (congrArg Prod.fst h))
    (mul_left_cancel₀ hρ' (congrArg Prod.snd h))

/-- Scaling by a nonzero real preserves nonreal saddles. -/
private lemma hyperbolicSaddleScale_nonreal {ρ : ℝ} (hρ : ρ ≠ 0) {p : ℂ × ℂ}
    (hp : p.1.im ≠ 0 ∨ p.2.im ≠ 0) :
    (hyperbolicSaddleScale ρ p).1.im ≠ 0 ∨ (hyperbolicSaddleScale ρ p).2.im ≠ 0 := by
  dsimp [hyperbolicSaddleScale]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact hp.imp (mul_ne_zero hρ) (mul_ne_zero hρ)

/-- Transport of a hyperbolic saddle connection under scaling. -/
private lemma isSaddleConnection₂_hyperbolic_scale {x y ρ : ℝ} (hρ : ρ ≠ 0) {p q : ℂ × ℂ}
    (h : IsSaddleConnection₂ (fun s t => hyperbolicUmbilicPotential s t x y 1) p q) :
    IsSaddleConnection₂ (fun s t => hyperbolicUmbilicPotential s t (ρ ^ 2 * x) (ρ ^ 2 * y) ρ)
      (hyperbolicSaddleScale ρ p) (hyperbolicSaddleScale ρ q) := by
  obtain ⟨hp, hq, hne, γ, hγ, hγ₀, hγ₁, hlevel⟩ := h
  let scale := hyperbolicSaddleScale ρ
  have hphase (s t : ℂ) :
      hyperbolicUmbilicPotential ((ρ : ℂ) * s) ((ρ : ℂ) * t) (ρ ^ 2 * x) (ρ ^ 2 * y) ρ =
        (ρ : ℂ) ^ 3 * hyperbolicUmbilicPotential s t x y 1 := by
    simp only [hyperbolicUmbilicPotential_def, Complex.ofReal_one]
    push_cast
    ring
  have hcrit (s t : ℂ)
      (hp : IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t x y 1) s t) :
      IsCriticalPoint₂ (fun s t => hyperbolicUmbilicPotential s t (ρ ^ 2 * x) (ρ ^ 2 * y) ρ)
        ((ρ : ℂ) * s) ((ρ : ℂ) * t) := by
    rw [isCriticalPoint₂_iff, hyperbolicUmbilicPotential_deriv_fst,
      hyperbolicUmbilicPotential_deriv_snd] at hp ⊢
    simp only [Complex.ofReal_one] at hp
    constructor <;> push_cast
    · linear_combination (ρ : ℂ) ^ 2 * hp.1
    · linear_combination (ρ : ℂ) ^ 2 * hp.2
  refine ⟨hcrit _ _ hp, hcrit _ _ hq, (injective_hyperbolicSaddleScale hρ).ne hne, scale ∘ γ,
    (show Continuous scale by
      dsimp only [scale]
      unfold hyperbolicSaddleScale
      fun_prop).comp_continuousOn hγ,
    by simp [scale, hγ₀], by simp [scale, hγ₁], ?_⟩
  intro t ht
  dsimp only [Function.comp_apply, scale, hyperbolicSaddleScale]
  rw [hphase, hphase, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hlevel t ht]

/-- Scaling law for membership in the hyperbolic Stokes set. -/
private lemma mem_umbilicStokesSet_hyperbolic_scale {x y ρ : ℝ} (hρ : ρ ≠ 0)
    (h : (x, y, 1) ∈ umbilicStokesSet hyperbolicUmbilicPotential) :
    (ρ ^ 2 * x, ρ ^ 2 * y, ρ) ∈ umbilicStokesSet hyperbolicUmbilicPotential := by
  rw [umbilicStokesSet_def, Set.mem_ofPred_eq] at h ⊢
  obtain ⟨s, t, p, hp, h⟩ := h
  refine ⟨ρ * s, ρ * t, hyperbolicSaddleScale ρ p, hyperbolicSaddleScale_nonreal hρ hp, ?_⟩
  have hcoord : hyperbolicSaddleScale ρ ((s : ℂ), (t : ℂ)) =
      ((↑(ρ * s) : ℂ), (↑(ρ * t) : ℂ)) := by
    simp only [hyperbolicSaddleScale, Complex.ofReal_mul]
  have hs := isSaddleConnection₂_hyperbolic_scale hρ h
  rw [hcoord] at hs
  exact hs

/-- Scaling law for membership in the complex hyperbolic Stokes set. -/
private lemma mem_umbilicComplexStokesSet_hyperbolic_scale {x y ρ : ℝ} (hρ : ρ ≠ 0)
    (h : (x, y, 1) ∈ umbilicComplexStokesSet hyperbolicUmbilicPotential) :
    (ρ ^ 2 * x, ρ ^ 2 * y, ρ) ∈ umbilicComplexStokesSet hyperbolicUmbilicPotential := by
  rw [umbilicComplexStokesSet_def, Set.mem_ofPred_eq] at h ⊢
  obtain ⟨p, q, hp, hq, hconj, h⟩ := h
  refine ⟨hyperbolicSaddleScale ρ p, hyperbolicSaddleScale ρ q, hyperbolicSaddleScale_nonreal hρ hp,
    hyperbolicSaddleScale_nonreal hρ hq, ?_, isSaddleConnection₂_hyperbolic_scale hρ h⟩
  have he : hyperbolicSaddleScale ρ ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) =
      ((starRingEnd ℂ) (hyperbolicSaddleScale ρ p).1,
        (starRingEnd ℂ) (hyperbolicSaddleScale ρ p).2) := by
    simp [hyperbolicSaddleScale]
  rw [← he]
  exact (injective_hyperbolicSaddleScale hρ).ne hconj

/-- The hyperbolic umbilic Stokes set (DLMF 36.5.15–36.5.21), in the coordinates
`X = (x - y)/z²`, `Y = 1/2 + (x + y)/z²` (36.5.15), with `Y(u, X)` and `f(u, X)` from 36.5.16.
There is a threshold `X₂ > 0` (DLMF: `X₂ = 0.45148`) such that

* for `|X| > X₂` the Stokes set is `Y = Y(u, |X|)` (36.5.17), with `u > 1/3` a root of
  `f(u, X) = f(1/3 - u, X)` (36.5.18); this part connects two complex saddles;
* for `|X| < X₂` it is `Y = Y(-u, -|X|)` (36.5.19), with `u > 0` a root of
  `f(-u, X) = X²/(12w) + 4w³ - 2w²` (36.5.20), `w` from 36.5.21 (`hyperbolicStokesW`). -/
@[dlmf 36.5.E15, dlmf 36.5.E17, dlmf 36.5.E18, dlmf 36.5.E19, dlmf 36.5.E20,
  dlmf 36.5.iii]
theorem umbilicStokesSet_hyperbolic_param :
    ∃ X₂ : ℝ, 0 < X₂ ∧
      (∀ x y z u : ℝ, z ≠ 0 → X₂ < |(x - y) / z ^ 2| → 1 / 3 < u →
        hyperbolicStokesF u ((x - y) / z ^ 2) =
          hyperbolicStokesF (1 / 3 - u) ((x - y) / z ^ 2) →
        1 / 2 + (x + y) / z ^ 2 = hyperbolicStokesY u |(x - y) / z ^ 2| →
        (x, y, z) ∈ umbilicComplexStokesSet hyperbolicUmbilicPotential) ∧
      (∀ x y z u : ℝ, z ≠ 0 → |(x - y) / z ^ 2| < X₂ → 0 < u →
        hyperbolicStokesF (-u) ((x - y) / z ^ 2) =
          ((x - y) / z ^ 2) ^ 2 / (12 * hyperbolicStokesW u ((x - y) / z ^ 2)) +
            4 * hyperbolicStokesW u ((x - y) / z ^ 2) ^ 3 -
            2 * hyperbolicStokesW u ((x - y) / z ^ 2) ^ 2 →
        1 / 2 + (x + y) / z ^ 2 = hyperbolicStokesY (-u) (-|(x - y) / z ^ 2|) →
        (x, y, z) ∈ umbilicStokesSet hyperbolicUmbilicPotential) := by
  obtain ⟨U, hU, hval⟩ := exists_hyperbolicThresholdParameter
  refine ⟨hyperbolicThresholdCoordinate U, hyperbolicThresholdCoordinate_pos hU.1, ?_, ?_⟩
  · intro x y z u hz hX hu heq hY
    let x₀ := x / z ^ 2
    let y₀ := y / z ^ 2
    have hdiff : x₀ - y₀ = (x - y) / z ^ 2 := by rw [sub_div]
    have hsum : 1 / 2 + x₀ + y₀ = 1 / 2 + (x + y) / z ^ 2 := by
      rw [add_div]
      dsimp [x₀, y₀]
      ring
    have hsx : z ^ 2 * x₀ = x := by dsimp [x₀]; field_simp
    have hsy : z ^ 2 * y₀ = y := by dsimp [y₀]; field_simp
    rw [← hdiff] at hX heq hY
    rw [← hsum] at hY
    have h := mem_umbilicComplexStokesSet_hyperbolic_scale hz
      (mem_umbilicComplexStokesSet_hyperbolic_normalized hU.1 hval hu hX heq hY)
    rwa [hsx, hsy] at h
  · intro x y z u hz hX hu heq hY
    let x₀ := x / z ^ 2
    let y₀ := y / z ^ 2
    have hdiff : x₀ - y₀ = (x - y) / z ^ 2 := by rw [sub_div]
    have hsum : 1 / 2 + x₀ + y₀ = 1 / 2 + (x + y) / z ^ 2 := by
      rw [add_div]
      dsimp [x₀, y₀]
      ring
    have hsx : z ^ 2 * x₀ = x := by dsimp [x₀]; field_simp
    have hsy : z ^ 2 * y₀ = y := by dsimp [y₀]; field_simp
    rw [← hdiff] at hX heq hY
    rw [← hsum] at hY
    have h := mem_umbilicStokesSet_hyperbolic_scale hz
      (mem_umbilicStokesSet_hyperbolic_normalized hU hval hu hX heq hY)
    rwa [hsx, hsy] at h

end DLMF.CoalescingSaddles
