/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.RamanujanCongruences
import DLMF.Theta.Identities.AdditionAndLanden
import Mathlib.Algebra.BigOperators.Intervals
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Series
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import DLMF.Elliptic.Basic.ThetaPeriodicity
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy

/-!
# Ramanujan's congruence modulo eleven (DLMF §27.14(v))

In the unit disc the tenth power of Euler's product has a double series indexed by integers
of opposite parity. A theta addition formula and the Fourier series of two theta products
give the identity via the fourth derivative at zero. Both integer factors of a term with
index `n` vanish modulo 11 when `n ≡ 6 (mod 11)`, since their squares sum to `12n + 5`.
The coefficient congruence passes to the partition generating function.

The theta argument uses Liu, *Addition formulas for Jacobi theta functions, Dedekind's eta
function, and Ramanujan's congruences*, Corollary 1.4 and §§7–8.
-/

public noncomputable section

open Complex DLMF.Elliptic DLMF.Theta PowerSeries
open scoped Real

namespace DLMF.NumberTheory.RamanujanCongruences

/-! ## The addition identity at half the lattice parameter -/

/-- Express θ₄ at τ as a difference of θ₃ and θ₂ at 4τ. -/
private lemma jacobiThetaFourTau_eq_four_mul_tau (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiThetaFourTau z τ =
      jacobiThetaThreeTau (2 * z) (4 * τ) - jacobiThetaTwoTau (2 * z) (4 * τ) := by
  have h := jacobiThetaThreeTau_eq_four_mul_tau (z + π / 2) τ hτ
  rw [← jacobiThetaFourTau_def, show 2 * (z + (π : ℂ) / 2) = 2 * z + π by ring,
    jacobiThetaThreeTau_add_pi, jacobiThetaTwoTau_add_pi, ← sub_eq_add_neg] at h
  exact h

/-- Addition formula for the product of θ₁ at the sum and difference of two arguments. -/
private lemma two_mul_jacobiThetaOneTau_add_sub (x y τ : ℂ) (hτ : 0 < τ.im) :
    2 * jacobiThetaOneTau (x + y) τ * jacobiThetaOneTau (x - y) τ =
      jacobiThetaThreeTau y (τ / 2) * jacobiThetaFourTau x (τ / 2) -
        jacobiThetaThreeTau x (τ / 2) * jacobiThetaFourTau y (τ / 2) := by
  have ht : 0 < (τ / 2).im := by
    rw [show (2 : ℂ) = ofReal (2 : ℝ) by norm_num, div_ofReal_im]
    exact half_pos hτ
  rw [jacobiThetaThreeTau_eq_four_mul_tau y _ ht, jacobiThetaThreeTau_eq_four_mul_tau x _ ht,
    jacobiThetaFourTau_eq_four_mul_tau y _ ht, jacobiThetaFourTau_eq_four_mul_tau x _ ht,
    show 4 * (τ / 2) = 2 * τ by ring]
  have h := jacobiThetaOneTau_mul_jacobiThetaOneTau (x + y) (x - y) τ hτ
  rw [show x + y + (x - y) = 2 * x by ring, show x + y - (x - y) = 2 * y by ring] at h
  linear_combination 2 * h

/-! ## Fourier expansion of the theta products -/

/-- The exponential exp(2πiτa), with the exponent specified before passing to the nome. -/
private def nomePower (τ a : ℂ) : ℂ := cexp (2 * π * I * τ * a)

/-- Addition of nome exponents corresponds to multiplication. -/
private lemma nomePower_add (τ a b : ℂ) :
    nomePower τ (a + b) = nomePower τ a * nomePower τ b := by
  rw [nomePower, mul_add, exp_add]
  rfl

/-- A natural exponent gives an ordinary power of the nome. -/
private lemma nomePower_natCast (τ : ℂ) (n : ℕ) :
    nomePower τ n = nomePower τ 1 ^ n := by
  rw [nomePower, nomePower, mul_one, ← exp_nat_mul]
  congr 1
  ring

/-- The integer parity sign equals the complex exponential at πin. -/
private lemma negOnePow_eq_exp (n : ℤ) :
    (n.negOnePow : ℂ) = cexp (π * I * n) := by
  rw [Int.coe_negOnePow, ← neg_one_zpow_eq_exp]
  cases n with
  | ofNat m => simp
  | negSucc m => rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one]; rfl

/-- Exponential series for the first Jacobi theta function. -/
private lemma hasSum_jacobiThetaOneTau_exp (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℤ => -I * (m.negOnePow : ℂ) *
      nomePower τ (((m : ℂ) + 1 / 2) ^ 2 / 2) * cexp ((2 * (m : ℂ) + 1) * I * z))
      (jacobiThetaOneTau z τ) := by
  rw [jacobiThetaOneTau_def, jacobiThetaTwoTau_def]
  let w := z + (π : ℂ) / 2
  have h := (hasSum_jacobiThetaThreeTau (w + π * τ / 2) hτ).mul_left
    (cexp (π * I * τ / 4 + I * w))
  refine h.neg.congr_fun ?_
  intro m
  have he :
      cexp (π * I * τ / 4 + I * w) *
        cexp (π * I * (m : ℂ) ^ 2 * τ + 2 * I * m * (w + π * τ / 2)) =
      nomePower τ (((m : ℂ) + 1 / 2) ^ 2 / 2) *
        cexp ((2 * (m : ℂ) + 1) * I * z) *
        (cexp (π * I * m) * cexp (π / 2 * I)) := by
    simp only [nomePower, ← exp_add]
    congr 1
    dsimp [w]
    ring
  rw [he, ← negOnePow_eq_exp, exp_pi_div_two_mul_I]
  ring

/-- Exponential series for the third Jacobi theta function with scaled parameter. -/
private lemma hasSum_jacobiThetaThreeTau_half (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => nomePower τ ((n : ℂ) ^ 2 / 4) * cexp (2 * I * n * z))
      (jacobiThetaThreeTau z (τ / 2)) := by
  have ht : 0 < (τ / 2).im := by
    rw [show (2 : ℂ) = ofReal (2 : ℝ) by norm_num, div_ofReal_im]
    exact half_pos hτ
  refine (hasSum_jacobiThetaThreeTau z ht).congr_fun ?_
  intro n
  simp only [nomePower, ← exp_add]
  congr 1
  ring

/-- Integer change of variables separating the frequency in the product of two theta series. -/
private def thetaProductReindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - (2 * p.2 + 1))
  invFun p := (2 * p.1 + 1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Quadratic exponent of the nome after the change of variables. -/
private def thetaProductExponent (k m : ℤ) : ℂ :=
  (3 / 2) * (m : ℂ) ^ 2 + (3 / 2 - k) * m + (k : ℂ) ^ 2 / 4 - k / 2 + 3 / 8

/-- The reindexed theta product summand at frequency 2k. -/
private def thetaProductTerm (z τ : ℂ) (k m : ℤ) : ℂ :=
  -I * (m.negOnePow : ℂ) * nomePower τ (thetaProductExponent k m) *
    cexp (2 * I * k * z)

set_option maxHeartbeats 600000 in
/-- The reindexed double series sums to the product of theta functions. -/
private lemma hasSum_thetaProduct (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : ℤ × ℤ => thetaProductTerm z τ p.1 p.2)
      (jacobiThetaOneTau (2 * z) τ * jacobiThetaThreeTau z (τ / 2)) := by
  let f : ℤ → ℂ := fun m => -I * (m.negOnePow : ℂ) *
    nomePower τ (((m : ℂ) + 1 / 2) ^ 2 / 2) * cexp ((2 * (m : ℂ) + 1) * I * (2 * z))
  let g : ℤ → ℂ := fun n => nomePower τ ((n : ℂ) ^ 2 / 4) * cexp (2 * I * n * z)
  have h1 : HasSum f (jacobiThetaOneTau (2 * z) τ) := hasSum_jacobiThetaOneTau_exp (2 * z) hτ
  have h3 : HasSum g (jacobiThetaThreeTau z (τ / 2)) := hasSum_jacobiThetaThreeTau_half z hτ
  have hs : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) :=
    summable_mul_of_summable_norm (summable_norm_iff.mpr h1.summable)
      (summable_norm_iff.mpr h3.summable)
  have hr : HasSum ((fun p : ℤ × ℤ => f p.1 * g p.2) ∘ thetaProductReindex)
      (jacobiThetaOneTau (2 * z) τ * jacobiThetaThreeTau z (τ / 2)) :=
    (thetaProductReindex.hasSum_iff).mpr (h1.mul h3 hs)
  refine hr.congr_fun ?_
  rintro ⟨k, m⟩
  simp only [Function.comp_apply, thetaProductReindex, Equiv.coe_fn_mk, thetaProductTerm,
    thetaProductExponent, f, g]
  push_cast
  simp only [nomePower, mul_assoc, ← exp_add]
  congr 3
  ring

/-- Quadratic exponent of the nome in the sine expansion. -/
private def sineExponent (r : ℤ) : ℂ := 3 * (r : ℂ) ^ 2 / 4 + r + 3 / 8

/-- The nome has norm less than one for τ in the upper half-plane. -/
private lemma norm_nomePower_one_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖nomePower τ 1‖ < 1 := by
  rw [nomePower, mul_one, norm_exp, Real.exp_lt_one_iff]
  have h : (2 * (π : ℂ) * I * τ).re = -(2 * π * τ.im) := by
    simp [mul_re, mul_im, I_re, I_im]
  rw [h]
  exact neg_neg_of_pos (by positivity)

/-- Complex polynomial expression for the generalized pentagonal number. -/
private lemma cast_pentagonal_eq (n : ℤ) :
    (pentagonal n : ℂ) = (n : ℂ) * (3 * n - 1) / 2 := by
  apply (eq_div_iff (by norm_num)).mpr
  have h := two_mul_natCast_pentagonal n
  exact_mod_cast (show (pentagonal n : ℤ) * 2 = n * (3 * n - 1) by linarith)

/-- Sum the row of frequency index 3r + 2 using Euler’s pentagonal series. -/
private lemma hasSum_thetaProduct_row_mul_three_add_two (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im)
    (r : ℤ) :
    HasSum (thetaProductTerm z τ (3 * r + 2))
      (-I * (r.negOnePow : ℂ) * nomePower τ (sineExponent r) *
        cexp (2 * I * (3 * (r : ℂ) + 2) * z) * eulerFunction (nomePower τ 1)) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => r + n
      invFun := fun n => n - r
      left_inv := fun n => by dsimp; omega
      right_inv := fun n => by dsimp; omega }
  refine e.hasSum_iff.mp ?_
  have h := hasSum_eulerFunction_pentagonal (norm_nomePower_one_lt_one hτ)
  have hc := h.mul_left (-I * (r.negOnePow : ℂ) * nomePower τ (sineExponent r) *
    cexp (2 * I * (3 * (r : ℂ) + 2) * z))
  refine hc.congr_fun ?_
  intro n
  change thetaProductTerm z τ (3 * r + 2) (r + n) = _
  have hex : thetaProductExponent (3 * r + 2) (r + n) =
      sineExponent r + (pentagonal n : ℂ) := by
    rw [thetaProductExponent, sineExponent, cast_pentagonal_eq]
    push_cast
    ring
  rw [thetaProductTerm, hex, nomePower_add, Int.negOnePow_add]
  simp only [Units.val_mul, Int.cast_mul, ← nomePower_natCast]
  push_cast
  ring

/-- Reflection of the integer lattice by n ↦ r − n. -/
private def reflection (r : ℤ) : ℤ ≃ ℤ where
  toFun n := r - n
  invFun n := r - n
  left_inv n := by dsimp; omega
  right_inv n := by dsimp; omega

/-- Reflection transforms the parity sign by a constant factor. -/
private lemma negOnePow_reflection (r m : ℤ) (hr : Odd r) :
    ((r - m).negOnePow : ℂ) = -(m.negOnePow : ℂ) := by
  rw [Int.negOnePow_sub, Int.negOnePow_odd r hr]
  simp only [Units.val_neg, Int.cast_neg, neg_one_mul]

/-- Cancellation of the row with frequency index divisible by three. -/
private lemma hasSum_thetaProduct_row_mul_three (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (r : ℤ) :
    HasSum (thetaProductTerm z τ (3 * r)) 0 := by
  have hs : Summable (thetaProductTerm z τ (3 * r)) :=
    (hasSum_thetaProduct z hτ).summable.comp_injective (i := fun m : ℤ => (3 * r, m))
      (fun _ _ h => congrArg Prod.snd h)
  let e := reflection (2 * r - 1)
  have hterm (m : ℤ) : thetaProductTerm z τ (3 * r) (e m) =
      -thetaProductTerm z τ (3 * r) m := by
    change thetaProductTerm z τ (3 * r) (2 * r - 1 - m) = _
    have hex : thetaProductExponent (3 * r) (2 * r - 1 - m) =
        thetaProductExponent (3 * r) m := by
      unfold thetaProductExponent
      push_cast
      ring
    rw [thetaProductTerm, hex, negOnePow_reflection _ _ ⟨r - 1, by ring⟩, thetaProductTerm]
    ring
  have h₁ := e.hasSum_iff.mpr hs.hasSum
  have h₂ : HasSum ((thetaProductTerm z τ (3 * r)) ∘ e)
      (-(∑' m : ℤ, thetaProductTerm z τ (3 * r) m)) := hs.hasSum.neg.congr_fun
    hterm
  have hzero : (∑' m : ℤ, thetaProductTerm z τ (3 * r) m) = 0 := by
    linear_combination (h₁.unique h₂) / 2
  simpa only [hzero] using hs.hasSum

/-- Opposite frequency rows have opposite sums. -/
private lemma hasSum_thetaProduct_row_neg (z : ℂ) {τ : ℂ} (k : ℤ) {a : ℂ}
    (h : HasSum (thetaProductTerm (-z) τ k) a) :
    HasSum (thetaProductTerm z τ (-k)) (-a) := by
  let e := reflection (-1)
  refine e.hasSum_iff.mp (h.neg.congr_fun ?_)
  intro m
  change thetaProductTerm z τ (-k) (-1 - m) = -thetaProductTerm (-z) τ k m
  have hex : thetaProductExponent (-k) (-1 - m) = thetaProductExponent k m := by
    unfold thetaProductExponent
    push_cast
    ring
  simp only [thetaProductTerm, hex, negOnePow_reflection _ _ (by decide : Odd (-1 : ℤ))]
  push_cast
  rw [show 2 * I * -(k : ℂ) * z = 2 * I * k * -z by ring]
  ring

/-- Partition of the integer lattice into three residue classes modulo three. -/
private def thetaResidueEquiv : (ℤ ⊕ (ℤ ⊕ ℤ)) ≃ ℤ :=
  Equiv.ofBijective
    (Sum.elim (fun r : ℤ => 3 * r)
      (Sum.elim (fun r : ℤ => 3 * r + 2) (fun r : ℤ => -(3 * r + 2))))
    ⟨by
      rintro (a | a | a) (b | b | b) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
          Sum.inl_ne_inr, Sum.inr_ne_inl] at *
      all_goals omega,
     by
      intro k
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
      · exact ⟨Sum.inl (k / 3), by change 3 * (k / 3) = k; omega⟩
      · exact ⟨Sum.inr (Sum.inr ((-k) / 3)), by dsimp; omega⟩
      · exact ⟨Sum.inr (Sum.inl (k / 3)), by dsimp; omega⟩⟩

/-- The frequency 6r + 4 appearing in the sine expansion. -/
private def sineFrequency (r : ℤ) : ℂ := 6 * (r : ℂ) + 4

set_option maxHeartbeats 600000 in
/-- Pair the nonzero residue classes to obtain the sine expansion. -/
private lemma hasSum_thetaProduct_sin (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun r : ℤ => 2 * eulerFunction (nomePower τ 1) * (r.negOnePow : ℂ) *
      nomePower τ (sineExponent r) * sin (sineFrequency r * z))
      (jacobiThetaOneTau (2 * z) τ * jacobiThetaThreeTau z (τ / 2)) := by
  let row : ℤ → ℂ := fun k => ∑' m : ℤ, thetaProductTerm z τ k m
  have hr (k : ℤ) : Summable (thetaProductTerm z τ k) :=
    (hasSum_thetaProduct z hτ).summable.comp_injective (i := fun m : ℤ => (k, m))
      (fun _ _ h => congrArg Prod.snd h)
  have hrows : HasSum row (jacobiThetaOneTau (2 * z) τ * jacobiThetaThreeTau z (τ / 2)) :=
    (hasSum_thetaProduct z hτ).prod_fiberwise (fun k => (hr k).hasSum)
  let f : ℤ → ℂ := fun r => row (3 * r + 2)
  let g : ℤ → ℂ := fun r => row (-(3 * r + 2))
  have hs : Summable f := hrows.summable.comp_injective (i := fun r => 3 * r + 2)
    (fun _ _ h => by dsimp at h; omega)
  have ht : Summable g := hrows.summable.comp_injective (i := fun r => -(3 * r + 2))
    (fun _ _ h => by dsimp at h; omega)
  have hzero : HasSum (fun _ : ℤ => (0 : ℂ)) 0 := hasSum_zero
  have hinner : HasSum (Sum.elim f g) ((∑' r, f r) + (∑' r, g r)) :=
    .sum (f := Sum.elim f g) hs.hasSum ht.hasSum
  let split : ℤ ⊕ (ℤ ⊕ ℤ) → ℂ := Sum.elim (fun _ => 0) (Sum.elim f g)
  have hsplit : HasSum split (0 + ((∑' r, f r) + (∑' r, g r))) :=
    .sum (f := split) hzero hinner
  have htotal := (thetaResidueEquiv.hasSum_iff).mpr hrows
  have htotal' : HasSum (row ∘ thetaResidueEquiv) (0 + ((∑' r, f r) + (∑' r, g r))) := by
    refine hsplit.congr_fun ?_
    rintro (r | r | r)
    · exact (hasSum_thetaProduct_row_mul_three z hτ r).tsum_eq
    · rfl
    · rfl
  have ha := htotal.unique htotal'
  simp only [zero_add] at ha
  rw [ha]
  refine (hs.hasSum.add ht.hasSum).congr_fun ?_
  intro r
  have hp := (hasSum_thetaProduct_row_mul_three_add_two z hτ r).tsum_eq
  have hm := (hasSum_thetaProduct_row_neg z (3 * r + 2)
    (hasSum_thetaProduct_row_mul_three_add_two (-z) hτ r)).tsum_eq
  change _ = (∑' m, thetaProductTerm z τ (3 * r + 2) m) +
    (∑' m, thetaProductTerm z τ (-(3 * r + 2)) m)
  rw [hp, hm, sin,
    show -(sineFrequency r * z) * I = 2 * I * (3 * (r : ℂ) + 2) * -z by
      unfold sineFrequency
      ring,
    show sineFrequency r * z * I = 2 * I * (3 * (r : ℂ) + 2) * z by
      unfold sineFrequency
      ring]
  ring

/-- Translation by half a period contributes a parity sign at frequency 6r + 4. -/
private lemma sin_sineFrequency_add_half_pi (z : ℂ) (r : ℤ) :
    sin (sineFrequency r * (z + π / 2)) =
      (r.negOnePow : ℂ) * sin (sineFrequency r * z) := by
  let w := sineFrequency r * z
  let k : ℤ := 3 * r + 2
  have hw : sineFrequency r * (z + π / 2) = w + (k : ℂ) * π := by
    dsimp [w, k, sineFrequency]
    push_cast
    ring
  have hs : k.negOnePow = r.negOnePow := by
    have hk : k = r + 2 * (r + 1) := by dsimp [k]; omega
    rw [hk, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  have hpos : cexp ((k : ℂ) * π * I) = (r.negOnePow : ℂ) := by
    rw [show (k : ℂ) * π * I = π * I * k by ring, ← negOnePow_eq_exp, hs]
  have hneg : cexp (-((k : ℂ) * π) * I) = (r.negOnePow : ℂ) := by
    rw [show -((k : ℂ) * π) * I = π * I * ((-k : ℤ) : ℂ) by push_cast; ring,
      ← negOnePow_eq_exp, Int.negOnePow_neg, hs]
  rw [hw, sin, sin, neg_add, add_mul, add_mul, exp_add, exp_add, hpos, hneg]
  ring

/-- Sine expansion of the theta product with the fourth theta function. -/
private lemma hasSum_thetaProduct_four_sin (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun r : ℤ => -2 * eulerFunction (nomePower τ 1) *
      nomePower τ (sineExponent r) * sin (sineFrequency r * z))
      (jacobiThetaOneTau (2 * z) τ * jacobiThetaFourTau z (τ / 2)) := by
  have h := (hasSum_thetaProduct_sin (z + π / 2) hτ).neg
  rw [show 2 * (z + (π : ℂ) / 2) = 2 * z + π by ring, jacobiThetaOneTau_add_pi,
    ← jacobiThetaFourTau_def, neg_mul, neg_neg] at h
  refine h.congr_fun ?_
  intro r
  simp only [sin_sineFrequency_add_half_pi]
  have hs : (r.negOnePow : ℂ) * (r.negOnePow : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  linear_combination (2 * eulerFunction (nomePower τ 1) * nomePower τ (sineExponent r) *
    sin (sineFrequency r * z)) * hs

/-! ## Derivatives and Gaussian bounds -/

/-- Scaling the argument multiplies the nth derivative at zero by the nth power of the scale. -/
private lemma iteratedDeriv_scalar_comp_at_zero {f : ℂ → ℂ} (h : ContDiff ℂ ⊤ f)
    (n : ℕ) (c : ℂ) :
    iteratedDeriv n (fun z => f (c * z)) 0 = c ^ n * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_comp_const_mul (h.of_le le_top)]
  simp only [mul_zero]

/-- First derivative of a product at zero. -/
private lemma iteratedDeriv_one_product_at_zero {f g : ℂ → ℂ}
    (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    iteratedDeriv 1 (fun z => f z * g z) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, hf0, hg0]

/-- Second derivative of a product at zero. -/
private lemma iteratedDeriv_two_product_at_zero {f g : ℂ → ℂ}
    (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    iteratedDeriv 2 (fun z => f z * g z) 0 = 2 * iteratedDeriv 1 f 0 * iteratedDeriv 1 g 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, hf0, hg0, Nat.choose]

/-- Fourth derivative of a product at zero. -/
private lemma iteratedDeriv_four_product_at_zero {f g : ℂ → ℂ}
    (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    iteratedDeriv 4 (fun z => f z * g z) 0 =
      4 * iteratedDeriv 1 f 0 * iteratedDeriv 3 g 0 +
      6 * iteratedDeriv 2 f 0 * iteratedDeriv 2 g 0 +
      4 * iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, hf0, hg0, Nat.choose]

/-- Differentiate the four-factor identity to relate the first and third derivatives at zero. -/
private lemma fourth_derivative_identity {f g θ : ℂ → ℂ}
    (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) (hθ : ContDiff ℂ ⊤ θ)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hθ0 : θ 0 = 0)
    (heq : (fun z : ℂ => 2 * ((θ (2 * z) * θ (4 * z)) * (θ (3 * z) * θ (-1 * z)))) =
      fun z => f (2 * z) * g z - f z * g (2 * z)) :
    iteratedDeriv 3 f 0 * iteratedDeriv 1 g 0 - iteratedDeriv 1 f 0 * iteratedDeriv 3 g 0 =
      -48 * iteratedDeriv 1 θ 0 ^ 4 := by
  let pair (a b : ℂ) : ℂ → ℂ := fun z => θ (a * z) * θ (b * z)
  have hc (c : ℂ) : ContDiff ℂ ⊤ (fun z => θ (c * z)) :=
    hθ.comp (contDiff_const.mul contDiff_id)
  have hp (a b : ℂ) : ContDiff ℂ ⊤ (pair a b) := (hc a).mul (hc b)
  have hz (a b : ℂ) : pair a b 0 = 0 := by simp [pair, hθ0]
  have hfirst (a b : ℂ) : iteratedDeriv 1 (pair a b) 0 = 0 := by
    exact iteratedDeriv_one_product_at_zero (hc a) (hc b) (by simp [hθ0]) (by simp [hθ0])
  have hsecond (a b : ℂ) : iteratedDeriv 2 (pair a b) 0 = 2 * a * b * iteratedDeriv 1 θ 0 ^ 2 := by
    unfold pair
    rw [iteratedDeriv_two_product_at_zero (hc a) (hc b) (by simp [hθ0]) (by simp [hθ0]),
      iteratedDeriv_scalar_comp_at_zero hθ, iteratedDeriv_scalar_comp_at_zero hθ]
    ring
  have hf' : ContDiff ℂ ⊤ (fun z => f (2 * z)) := hf.comp (contDiff_const.mul contDiff_id)
  have hg' : ContDiff ℂ ⊤ (fun z => g (2 * z)) := hg.comp (contDiff_const.mul contDiff_id)
  have hd := congrArg (fun h : ℂ → ℂ => iteratedDeriv 4 h 0) heq
  change iteratedDeriv 4 (fun z => 2 * (pair 2 4 z * pair 3 (-1) z)) 0 =
    iteratedDeriv 4 (fun z => f (2 * z) * g z - f z * g (2 * z)) 0 at hd
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_four_product_at_zero (hp 2 4) (hp 3 (-1)) (hz 2 4) (hz 3 (-1)),
    iteratedDeriv_fun_sub ((hf'.mul hg).of_le le_top).contDiffAt
      ((hf.mul hg').of_le le_top).contDiffAt,
    iteratedDeriv_four_product_at_zero hf' hg (by simp [hf0]) hg0,
    iteratedDeriv_four_product_at_zero hf hg' hf0 (by simp [hg0])] at hd
  simp only [hfirst, hsecond, iteratedDeriv_scalar_comp_at_zero hf,
    iteratedDeriv_scalar_comp_at_zero hg] at hd
  linear_combination -hd / 24

/-- Gaussian majorant for the sine terms on the disk of radius R. -/
private def sineMajorant (τ : ℂ) (R : ℝ) (r : ℤ) : ℝ :=
  Real.exp (-π * (τ.im * (r : ℝ) ^ 2 - 2 * (τ.im + 3 * R / π) * |(r : ℝ)|))

/-- Polynomial multiples of the Gaussian majorant are summable. -/
private lemma summable_sineMajorant_mul_pow {τ : ℂ} (hτ : 0 < τ.im) (R : ℝ) (j : ℕ) :
    Summable (fun r : ℤ => |(r : ℝ)| ^ j * sineMajorant τ R r) := by
  unfold sineMajorant
  simp only [← Int.cast_abs]
  exact summable_pow_mul_jacobiTheta₂_term_bound (τ.im + 3 * R / π) hτ j

/-- Linear growth bound for the sine frequencies. -/
private lemma norm_sineFrequency_le (r : ℤ) :
    ‖sineFrequency r‖ ≤ 6 * |(r : ℝ)| + 4 := by
  have he : sineFrequency r = ((6 * (r : ℝ) + 4 : ℝ) : ℂ) := by
    simp [sineFrequency]
  rw [he, norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |6 * (r : ℝ)| + |(4 : ℝ)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]

/-- Norm of a real power of the nome in terms of the imaginary part of τ. -/
private lemma norm_nomePower_real (τ : ℂ) (x : ℝ) :
    ‖nomePower τ x‖ = Real.exp (-(2 * π * τ.im * x)) := by
  rw [nomePower, norm_exp]
  congr 1
  simp [mul_re, mul_im, I_re, I_im]

/-- Bound the nome factor times exponential growth in the frequency by the Gaussian majorant. -/
private lemma norm_nomePower_mul_exp_le {τ : ℂ} (hτ : 0 < τ.im) (r : ℤ) {R : ℝ}
    (hR : 0 ≤ R) :
    ‖nomePower τ (sineExponent r)‖ * Real.exp (R * ‖sineFrequency r‖) ≤
      Real.exp (4 * R) * sineMajorant τ R r := by
  have he : sineExponent r = ((3 * (r : ℝ) ^ 2 / 4 + r + 3 / 8 : ℝ) : ℂ) := by
    simp [sineExponent]
  rw [he, norm_nomePower_real, sineMajorant, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (norm_sineFrequency_le r) hR
  have h₂ : 0 ≤ π * τ.im := by positivity
  calc
    _ ≤ -(π * τ.im) * (r : ℝ) ^ 2 + 2 * (π * τ.im) * |(r : ℝ)| +
        R * (6 * |(r : ℝ)| + 4) := by
      nlinarith only [h₁, h₂, mul_nonneg h₂ (sq_nonneg (r : ℝ)),
        mul_nonneg h₂ (show 0 ≤ (r : ℝ) + |(r : ℝ)| by linarith [neg_le_abs (r : ℝ)])]
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

/-- Summability of the nome factors weighted by powers of the frequency. -/
private lemma summable_norm_nomePower_mul_pow_frequency {τ : ℂ} (hτ : 0 < τ.im) (j : ℕ) :
    Summable (fun r : ℤ => ‖nomePower τ (sineExponent r) * sineFrequency r ^ j‖) := by
  have hs := ((summable_sineMajorant_mul_pow hτ 0 j).add
      (summable_sineMajorant_mul_pow hτ 0 0)).mul_left (10 ^ j)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro r
  have he : ‖sineFrequency r‖ ^ j ≤ 10 ^ j * (|(r : ℝ)| ^ j + 1) := by
    by_cases hr : |(r : ℝ)| ≤ 1
    · have h : ‖sineFrequency r‖ ≤ 10 := by linarith [norm_sineFrequency_le r]
      calc
        _ ≤ (10 : ℝ) ^ j := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
    · have h : ‖sineFrequency r‖ ≤ 10 * |(r : ℝ)| := by
        linarith [norm_sineFrequency_le r, le_of_lt (lt_of_not_ge hr)]
      calc
        _ ≤ (10 * |(r : ℝ)|) ^ j := by gcongr
        _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact le_add_of_nonneg_right zero_le_one
  have hM : ‖nomePower τ (sineExponent r)‖ ≤ sineMajorant τ 0 r := by
    simpa only [zero_mul, mul_zero, Real.exp_zero, one_mul, mul_one] using
      norm_nomePower_mul_exp_le hτ r (le_refl (0 : ℝ))
  rw [norm_mul, norm_pow]
  calc
    _ ≤ sineMajorant τ 0 r * (10 ^ j * (|(r : ℝ)| ^ j + 1)) :=
      mul_le_mul hM he (pow_nonneg (norm_nonneg _) _) (by unfold sineMajorant; positivity)
    _ = _ := by simp only [pow_zero, one_mul]; ring

/-- Iterated differentiation of the weighted Fourier sine series. -/
private lemma iteratedDeriv_fourier_sine_series {τ : ℂ} (hτ : 0 < τ.im) (c : ℤ → ℂ)
    (hc : ∀ r, ‖c r‖ ≤ 1) (j : ℕ) :
    iteratedDeriv j (fun z => ∑' r : ℤ,
      c r * nomePower τ (sineExponent r) * sin (sineFrequency r * z)) 0 =
      ∑' r : ℤ, c r * nomePower τ (sineExponent r) *
        (sineFrequency r ^ j * iteratedDeriv j sin 0) := by
  let f : ℤ → ℂ → ℂ := fun r z =>
    c r * nomePower τ (sineExponent r) * sin (sineFrequency r * z)
  have hs : Summable (fun r : ℤ => Real.exp 4 * sineMajorant τ 1 r) := by
    simpa only [pow_zero, one_mul] using (summable_sineMajorant_mul_pow hτ 1 0).mul_left
      (Real.exp 4)
  have hbound (r : ℤ) (z : ℂ) (hz : z ∈ Metric.ball 0 1) :
      ‖f r z‖ ≤ Real.exp 4 * sineMajorant τ 1 r := by
    have hz' : ‖z‖ ≤ 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using le_of_lt (by
        simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < 1)
    have hsin : ‖sin (sineFrequency r * z)‖ ≤ Real.exp ‖sineFrequency r‖ := by
      refine (Complex.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      calc
        _ ≤ ‖sineFrequency r * z‖ := abs_im_le_norm _
        _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz'
    dsimp [f]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 1 * ‖nomePower τ (sineExponent r)‖ * Real.exp ‖sineFrequency r‖ := by
        gcongr
        exact hc r
      _ ≤ _ := by
        simpa only [one_mul, mul_one, mul_comm 4 1] using norm_nomePower_mul_exp_le hτ r zero_le_one
  have hD := Complex.iteratedDeriv_tsum_of_locally_dominated Metric.isOpen_ball
    (f := f) (fun r => by dsimp [f]; fun_prop)
    (fun z hz => ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz,
      fun r => Real.exp 4 * sineMajorant τ 1 r, hs, hbound⟩) j (Metric.mem_ball_self one_pos)
  rw [show (fun z => ∑' r : ℤ, c r * nomePower τ (sineExponent r) *
    sin (sineFrequency r * z)) = fun z => ∑' r : ℤ, f r z from rfl, hD]
  apply tsum_congr
  intro r
  dsimp only [f]
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_scalar_comp_at_zero (by fun_prop : ContDiff ℂ ⊤ sin)]

/-! ## Integer coefficients of the double series -/

/-- Integer pairs whose coordinates have opposite parity. -/
private def oppositeParity : Type := {p : ℤ × ℤ // p.1 % 2 ≠ p.2 % 2}

/-- Degree of the term indexed by u and v in the tenth power expansion. -/
private def tenthPowerIndex (u v : ℤ) : ℕ :=
  ((3 * u ^ 2 + 3 * v ^ 2 + 4 * u + 4 * v + 1) / 4).toNat

/-- Signed integer weight of the term indexed by u and v. -/
private def tenthPowerWeight (u v : ℤ) : ℤ :=
  ((u.negOnePow : ℤ) - v.negOnePow) * (3 * u + 2) * (3 * v + 2) ^ 3

/-- Completing squares expresses the degree in terms of two squared linear forms. -/
private lemma square_sum_of_tenthPowerIndex (u v : ℤ) (hp : u % 2 ≠ v % 2) :
    (3 * u + 2) ^ 2 + (3 * v + 2) ^ 2 = 12 * (tenthPowerIndex u v : ℤ) + 5 := by
  set S : ℤ := 3 * u ^ 2 + 3 * v ^ 2 + 4 * u + 4 * v + 1
  have hbound (n : ℤ) : -1 ≤ 3 * n ^ 2 + 4 * n := by
    have hn' : 0 ≤ (n + 1) * (3 * n + 1) := by
      by_cases h : 0 ≤ n
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith
  have he (n : ℤ) (h : n % 2 = 0) : n = 2 * (n / 2) := by omega
  have ho (n : ℤ) (h : n % 2 = 1) : n = 2 * (n / 2) + 1 := by omega
  have hboundEven (n : ℤ) (heven : n % 2 = 0) : 0 ≤ 3 * n ^ 2 + 4 * n := by
    have hn' : 0 ≤ n * (3 * n + 4) := by
      by_cases h : 0 ≤ n
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith
  have hS : 0 ≤ S := by
    dsimp [S]
    by_cases h : u % 2 = 0
    · linarith [hboundEven u h, hbound v]
    · linarith [hbound u, hboundEven v (by omega)]
  have hdiv : 4 ∣ S := by
    rcases (by omega : (u % 2 = 0 ∧ v % 2 = 1) ∨ (u % 2 = 1 ∧ v % 2 = 0)) with h | h
    · have hEq : S =
          4 * (3 * (u / 2) ^ 2 + 3 * (v / 2) ^ 2 + 2 * (u / 2) + 5 * (v / 2) + 2) := by
        dsimp [S]
        conv_lhs => rw [he u h.1, ho v h.2]
        ring
      exact ⟨_, hEq⟩
    · have hEq : S =
          4 * (3 * (u / 2) ^ 2 + 3 * (v / 2) ^ 2 + 5 * (u / 2) + 2 * (v / 2) + 2) := by
        dsimp [S]
        conv_lhs => rw [ho u h.1, he v h.2]
        ring
      exact ⟨_, hEq⟩
  have hd := Int.ediv_mul_cancel hdiv
  have hc : (tenthPowerIndex u v : ℤ) = S / 4 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hS (by norm_num))
  rw [hc]
  dsimp [S] at hd
  nlinarith

/-- Weights of opposite-parity pairs in degree 6 modulo 11 are divisible by 11. -/
private lemma eleven_dvd_tenthPowerWeight (u v : ℤ) (hp : u % 2 ≠ v % 2)
    (hi : tenthPowerIndex u v % 11 = 6) : (11 : ℤ) ∣ tenthPowerWeight u v := by
  have h : ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hcast : ((tenthPowerIndex u v : ℤ) : ZMod 11) = 6 := by
    rw [← ZMod.intCast_mod]
    norm_cast
    rw [hi]
    norm_num
  have hsq := congrArg (Int.castRingHom (ZMod 11)) (square_sum_of_tenthPowerIndex u v hp)
  simp only [map_add, map_mul, map_pow, map_ofNat] at hsq
  change (3 * (u : ZMod 11) + 2) ^ 2 + (3 * (v : ZMod 11) + 2) ^ 2 =
    12 * ((tenthPowerIndex u v : ℤ) : ZMod 11) + 5 at hsq
  rw [hcast, show (12 : ZMod 11) * 6 + 5 = 0 by decide] at hsq
  have hu := (h _ _ hsq).1
  have hu' : ((3 * u + 2 : ℤ) : ZMod 11) = 0 := by exact_mod_cast hu
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu'
  unfold tenthPowerWeight
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

/-- Degree of a pair of opposite parity. -/
private def pairIndex (p : oppositeParity) : ℕ := tenthPowerIndex p.1.1 p.1.2

/-- Signed weight of a pair of opposite parity. -/
private def pairWeight (p : oppositeParity) : ℤ := tenthPowerWeight p.1.1 p.1.2

/-- Pairs of opposite parity contributing to degree n. -/
private abbrev indexFiber (n : ℕ) := {p : oppositeParity // pairIndex p = n}

/-- A nonnegative integer bounding the square also bounds the absolute value. -/
private lemma abs_le_of_sq_le {x B : ℤ} (hB : 0 ≤ B) (h : x ^ 2 ≤ B) : |x| ≤ B := by
  by_contra! hn
  have hx : 0 ≤ |x| - 1 := by omega
  have hxs : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [mul_nonneg (abs_nonneg x) hx]

/-- Bound both coordinates of a pair in a fixed degree. -/
private lemma indexFiber_bound {n : ℕ} (p : indexFiber n) :
    |p.1.1.1| ≤ 12 * (n : ℤ) + 7 ∧ |p.1.1.2| ≤ 12 * (n : ℤ) + 7 := by
  obtain ⟨⟨⟨u, v⟩, huv⟩, hp⟩ := p
  have h := square_sum_of_tenthPowerIndex u v huv
  change tenthPowerIndex u v = n at hp
  rw [hp] at h
  have hu : |3 * u + 2| ≤ 12 * (n : ℤ) + 5 :=
    abs_le_of_sq_le (by positivity) (by linarith [sq_nonneg (3 * v + 2)])
  have hv : |3 * v + 2| ≤ 12 * (n : ℤ) + 5 :=
    abs_le_of_sq_le (by positivity) (by linarith [sq_nonneg (3 * u + 2)])
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  change |u| ≤ _ ∧ |v| ≤ _
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

private noncomputable instance (n : ℕ) : Fintype (indexFiber n) := by
  let B : ℤ := 12 * (n : ℤ) + 7
  let f : indexFiber n → ↥(Finset.Icc (-B) B) × ↥(Finset.Icc (-B) B) :=
    fun p => (⟨p.1.1.1, Finset.mem_Icc.mpr (abs_le.mp (indexFiber_bound p).1)⟩,
      ⟨p.1.1.2, Finset.mem_Icc.mpr (abs_le.mp (indexFiber_bound p).2)⟩)
  apply Fintype.ofInjective f
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun w => w.1.1) h) (congrArg (fun w => w.2.1) h)

/-- Sum of the integer weights in degree n. -/
private def tenthPowerCoefficient (n : ℕ) : ℤ :=
  ∑ p : indexFiber n, pairWeight p.1

/-- The sum of weights in degree 6 modulo 11 is divisible by 11. -/
private lemma eleven_dvd_tenthPowerCoefficient {n : ℕ} (hn : n % 11 = 6) :
    (11 : ℤ) ∣ tenthPowerCoefficient n := by
  unfold tenthPowerCoefficient
  apply Finset.dvd_sum
  intro p _
  apply eleven_dvd_tenthPowerWeight _ _ p.1.2
  change pairIndex p.1 % 11 = 6
  rw [p.2, hn]

/-- Group the pair expansion by degree to obtain the coefficient series. -/
private lemma hasSum_tenthPowerCoefficient_of_pair {q w : ℂ}
    (h : HasSum (fun p : oppositeParity => (pairWeight p : ℂ) * q ^ pairIndex p) w) :
    HasSum (fun n : ℕ => (tenthPowerCoefficient n : ℂ) * q ^ n) w := by
  have hs := ((Equiv.sigmaFiberEquiv pairIndex).hasSum_iff).mpr h
  refine hs.sigma ?_
  intro n
  have hf := hasSum_fintype (fun p : indexFiber n => (pairWeight p.1 : ℂ) * q ^ n)
  simp only [← Finset.sum_mul, ← Int.cast_sum] at hf
  refine hf.congr_fun ?_
  intro p
  have he : pairIndex p.1 = n := p.2
  simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, he]

set_option maxHeartbeats 600000 in
/-- Power series agreeing on a punctured neighborhood of zero have equal coefficients. -/
private lemma eq_of_hasSum_mul_pow_punctured {c d : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun n => c n * z ^ n) (g z))
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun n => d n * z ^ n) (g z)) : c = d := by
  let shift (a : ℕ → ℂ) : ℕ → ℂ := fun n =>
    match n with
    | 0 => 0
    | n + 1 => a n
  have hs (a : ℕ → ℂ)
      (ha : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (g z))
      (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n => shift a n * z ^ n) (g z * z) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp only [mul_zero]
      refine hasSum_zero.congr_fun ?_
      rintro (_ | n) <;> simp [shift]
    · have htail : HasSum (fun n => shift a (n + 1) * z ^ (n + 1)) (g z * z) := by
        refine ((ha z hz0 hz).mul_right z).congr_fun ?_
        intro n
        simp [shift, pow_succ, mul_assoc]
      apply (hasSum_nat_add_iff' (f := fun n => shift a n * z ^ n) 1).mp
      simpa only [shift, Finset.sum_range_one, zero_mul, sub_zero] using htail
  have hh := Complex.eq_of_hasSum_mul_pow_ball (ρ := 1) one_pos (hs c hc) (hs d hd)
  funext n
  exact congrFun hh (n + 1)

/-! ## The tenth power identity -/

/-- The jth frequency moment summand of the weighted sine series. -/
private def sineMoment (τ : ℂ) (c : ℤ → ℂ) (j : ℕ) (r : ℤ) : ℂ :=
  c r * nomePower τ (sineExponent r) * sineFrequency r ^ j

/-- The complex parity sign has norm one. -/
private lemma norm_cast_negOnePow (r : ℤ) : ‖(r.negOnePow : ℂ)‖ = 1 := by
  simp [Int.coe_negOnePow]

/-- Absolute summability of the frequency moments. -/
private lemma summable_norm_sineMoment {τ : ℂ} (hτ : 0 < τ.im) (c : ℤ → ℂ)
    (hc : ∀ r, ‖c r‖ ≤ 1) (j : ℕ) :
    Summable (fun r : ℤ => ‖sineMoment τ c j r‖) := by
  refine (summable_norm_nomePower_mul_pow_frequency hτ j).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro r
  rw [sineMoment, mul_assoc, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc r)

/-- Express the iterated derivative at zero as a sum of frequency moments. -/
private lemma iteratedDeriv_eq_sine_moment {τ : ℂ} (hτ : 0 < τ.im) (c : ℤ → ℂ)
    (hc : ∀ r, ‖c r‖ ≤ 1) (A : ℂ) {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun r : ℤ =>
      A * (c r * nomePower τ (sineExponent r) * sin (sineFrequency r * z))) (f z)) (j : ℕ) :
    iteratedDeriv j f 0 = A * iteratedDeriv j sin 0 * ∑' r : ℤ, sineMoment τ c j r := by
  have he : f = fun z =>
      A * ∑' r : ℤ, c r * nomePower τ (sineExponent r) * sin (sineFrequency r * z) := by
    funext z
    rw [← tsum_mul_left]
    exact (hf z).tsum_eq.symm
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fourier_sine_series hτ c hc]
  calc
    _ = A * ∑' r : ℤ, iteratedDeriv j sin 0 * sineMoment τ c j r := by
      congr 1
      apply tsum_congr
      intro r
      unfold sineMoment
      ring
    _ = _ := by rw [tsum_mul_left, mul_assoc]

/-- Raising a nome power to a natural power multiplies its exponent. -/
private lemma nomePower_pow (τ a : ℂ) (n : ℕ) :
    nomePower τ a ^ n = nomePower τ ((n : ℂ) * a) := by
  rw [nomePower, nomePower, ← exp_nat_mul]
  congr 1
  ring

/-- Euler’s product has no zeros in the open unit disk. -/
private lemma eulerFunction_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    eulerFunction q ≠ 0 := by
  rw [← (hasProd_eulerFunction hq).tprod_eq]
  simp only [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(q ^ (n + 1))) ?_ ?_
  · intro n hzero
    have h : q ^ (n + 1) = 1 := by linear_combination -hzero
    have h' := congrArg norm h
    simp only [norm_pow, norm_one] at h'
    exact (ne_of_lt (pow_lt_one₀ (norm_nonneg q) hq (by omega : n + 1 ≠ 0))) h'
  · simp only [norm_neg, norm_pow]
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg q) hq)

/-- First derivative of the first Jacobi theta function at zero. -/
private lemma iteratedDeriv_one_jacobiThetaOneTau {τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 1 (fun z => jacobiThetaOneTau z τ) 0 =
      2 * nomePower τ (1 / 8) * eulerFunction (nomePower τ 1) ^ 3 := by
  rw [iteratedDeriv_one]
  change jacobiThetaOneDerivNullTau τ = _
  obtain ⟨-, hprod, -⟩ := jacobiThetaOneDerivNullTau_prod hτ
  have hn : cexp (π * I * τ) ^ 2 = nomePower τ 1 := by
    rw [← exp_nat_mul, nomePower]
    congr 1
    push_cast
    ring
  have hP : ∏' k : ℕ, (1 - cexp (π * I * τ) ^ (2 * (k + 1))) ^ 3 =
      eulerFunction (nomePower τ 1) ^ 3 := by
    have h := (hasProd_eulerFunction (norm_nomePower_one_lt_one hτ)).pow 3
    refine (tprod_congr ?_).trans h.tprod_eq
    intro k
    rw [pow_mul, hn]
  rw [hprod, hP]
  have he : cexp (π * I * τ / 4) = nomePower τ (1 / 8) := by
    rw [nomePower]
    congr 1
    ring
  rw [he]

/-- Integers of the same parity have the same sign factor. -/
private lemma sameParity_negOnePow {m n : ℤ} (h : m % 2 = n % 2) :
    m.negOnePow = n.negOnePow :=
  (Int.negOnePow_eq_iff _ _).mpr ⟨(m - n) / 2, by omega⟩

/-- The two sine exponents add to the pair degree plus a half. -/
private lemma sineExponent_add_eq {m n : ℤ} (hp : m % 2 ≠ n % 2) :
    sineExponent m + sineExponent n = (tenthPowerIndex m n : ℂ) + 1 / 2 := by
  have hc : (3 * (m : ℂ) + 2) ^ 2 + (3 * (n : ℂ) + 2) ^ 2 =
      12 * (tenthPowerIndex m n : ℂ) + 5 := by
    exact_mod_cast square_sum_of_tenthPowerIndex m n hp
  unfold sineExponent
  linear_combination hc / 12

/-- The sum over pairs represents twelve times the tenth power of Euler’s function. -/
private lemma hasSum_nomePower_tenth {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : oppositeParity => (pairWeight p : ℂ) * (nomePower τ 1) ^ pairIndex p)
      (12 * eulerFunction (nomePower τ 1) ^ 10) := by
  let F := eulerFunction (nomePower τ 1)
  let c : ℤ → ℂ := fun r => r.negOnePow
  let u := sineMoment τ c
  let v := sineMoment τ (fun _ => 1)
  have hc (r : ℤ) : ‖c r‖ ≤ 1 := (norm_cast_negOnePow r).le
  have hv (r : ℤ) : ‖(fun _ : ℤ => (1 : ℂ)) r‖ ≤ 1 := by simp
  have huS (j : ℕ) : Summable (fun r => ‖u j r‖) := summable_norm_sineMoment hτ c hc j
  have hvS (j : ℕ) : Summable (fun r => ‖v j r‖) := summable_norm_sineMoment hτ _ hv j
  let θ : ℂ → ℂ := fun z => jacobiThetaOneTau z τ
  let f : ℂ → ℂ := fun z => θ (2 * z) * jacobiThetaThreeTau z (τ / 2)
  let g : ℂ → ℂ := fun z => θ (2 * z) * jacobiThetaFourTau z (τ / 2)
  have hθ : ContDiff ℂ ⊤ θ := (differentiable_jacobiThetaTau 1 hτ).contDiff
  have hτ' : 0 < (τ / 2).im := by
    rw [show (2 : ℂ) = ofReal (2 : ℝ) by norm_num, div_ofReal_im]
    exact half_pos hτ
  have hf : ContDiff ℂ ⊤ f :=
    (hθ.comp (contDiff_const.mul contDiff_id)).mul (differentiable_jacobiThetaTau 3 hτ').contDiff
  have hg : ContDiff ℂ ⊤ g :=
    (hθ.comp (contDiff_const.mul contDiff_id)).mul (differentiable_jacobiThetaTau 4 hτ').contDiff
  have hθ0 : θ 0 = 0 := DLMF.JacobiElliptic.jacobiThetaOneTau_zero τ
  have hf0 : f 0 = 0 := by simp [f, hθ0]
  have hg0 : g 0 = 0 := by simp [g, hθ0]
  have hadd :
      (fun z : ℂ => 2 * (θ (2 * z) * θ (4 * z) * (θ (3 * z) * θ (-1 * z)))) =
      fun z => f (2 * z) * g z - f z * g (2 * z) := by
    funext z
    have h := two_mul_jacobiThetaOneTau_add_sub z (2 * z) τ hτ
    rw [show z + 2 * z = 3 * z by ring, show z - 2 * z = -1 * z by ring] at h
    simp only [f, g, show (2 : ℂ) * (2 * z) = 4 * z by ring]
    linear_combination (θ (2 * z) * θ (4 * z)) * h
  have hjet := fourth_derivative_identity hf hg hθ hf0 hg0 hθ0 hadd
  have hfu (j : ℕ) : iteratedDeriv j f 0 =
      2 * F * iteratedDeriv j sin 0 * ∑' r, u j r := by
    refine iteratedDeriv_eq_sine_moment hτ c hc (2 * F) (fun z => ?_) j
    refine (hasSum_thetaProduct_sin z hτ).congr_fun ?_
    intro r
    simp only [c, F]
    ring
  have hgv (j : ℕ) : iteratedDeriv j g 0 =
      -2 * F * iteratedDeriv j sin 0 * ∑' r, v j r := by
    refine iteratedDeriv_eq_sine_moment hτ (fun _ => 1) hv (-2 * F) (fun z => ?_) j
    refine (hasSum_thetaProduct_four_sin z hτ).congr_fun ?_
    intro r
    simp only [F, one_mul]
    ring
  have hD1 : iteratedDeriv 1 sin 0 = 1 := by simp
  have hD3 : iteratedDeriv 3 sin 0 = -1 := by
    simp
  rw [hfu 3, hfu 1, hgv 3, hgv 1, hD1, hD3] at hjet
  have hθD : iteratedDeriv 1 θ 0 = 2 * nomePower τ (1 / 8) * F ^ 3 :=
    iteratedDeriv_one_jacobiThetaOneTau hτ
  rw [hθD] at hjet
  have hu' (j : ℕ) : Summable (u j) := summable_norm_iff.mp (huS j)
  have hv' (j : ℕ) : Summable (v j) := summable_norm_iff.mp (hvS j)
  let H : ℂ := (∑' r, u 1 r) * (∑' r, v 3 r) - (∑' r, v 1 r) * (∑' r, u 3 r)
  have hUV := (hu' 1).hasSum.mul (hv' 3).hasSum
    (summable_mul_of_summable_norm (huS 1) (hvS 3))
  have hVU := (hv' 1).hasSum.mul (hu' 3).hasSum
    (summable_mul_of_summable_norm (hvS 1) (huS 3))
  let pTerm : ℤ × ℤ → ℂ := fun p => u 1 p.1 * v 3 p.2 - v 1 p.1 * u 3 p.2
  have hraw : HasSum pTerm H := hUV.sub hVU
  have hs : Function.support pTerm ⊆ {p : ℤ × ℤ | p.1 % 2 ≠ p.2 % 2} := by
    intro p hp
    change p.1 % 2 ≠ p.2 % 2
    by_cases h : p.1 % 2 = p.2 % 2
    · exfalso
      change pTerm p ≠ 0 at hp
      apply hp
      have hsign' := sameParity_negOnePow h
      have hsign : c p.1 = c p.2 := by simp only [c, hsign']
      simp only [pTerm, u, v, sineMoment, one_mul, hsign]
      ring
    · exact h
  have hsub : HasSum (fun p : oppositeParity => pTerm p.1) H :=
    (hasSum_subtype_iff_of_support_subset hs).mpr hraw
  have hE : nomePower τ (1 / 8) ^ 4 = nomePower τ (1 / 2) := by
    rw [nomePower_pow]
    norm_num
  have hF0 : F ≠ 0 := eulerFunction_ne_zero_of_norm_lt_one (norm_nomePower_one_lt_one hτ)
  have hvalue : H = 16 * nomePower τ (1 / 2) * (12 * F ^ 10) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hF0)
    have hjet' : 4 * F ^ 2 * H = 768 * (nomePower τ (1 / 8)) ^ 4 * F ^ 12 := by
      unfold H
      linear_combination -hjet
    rw [hE] at hjet'
    linear_combination hjet' / 4
  let C := 16 * nomePower τ (1 / 2)
  have hC0 : C ≠ 0 := mul_ne_zero (by norm_num) (exp_ne_zero _)
  have hC : HasSum (fun p : oppositeParity =>
      C * ((pairWeight p : ℂ) * (nomePower τ 1) ^ pairIndex p)) (C * (12 * F ^ 10)) := by
    rw [← show H = C * (12 * F ^ 10) from hvalue]
    refine hsub.congr_fun ?_
    intro p
    have he := sineExponent_add_eq p.2
    have hnome : nomePower τ (sineExponent p.1.1) * nomePower τ (sineExponent p.1.2) =
        nomePower τ (1 / 2) * (nomePower τ 1) ^ pairIndex p := by
      rw [← nomePower_add, he, add_comm, nomePower_add, nomePower_natCast]
      rfl
    simp only [pTerm, u, v, c, sineMoment, one_mul, pow_one, C, pairWeight,
      tenthPowerWeight, sineFrequency, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow,
      Int.cast_ofNat]
    linear_combination -16 * ((p.1.1.negOnePow : ℂ) - p.1.2.negOnePow) *
      (3 * (p.1.1 : ℂ) + 2) * (3 * (p.1.2 : ℂ) + 2) ^ 3 * hnome
  exact (hasSum_mul_left_iff hC0).mp hC

/-! ## The partition congruence -/

/-- Represent a nonzero point of the open unit disk by a nome in the upper half-plane. -/
private lemma exists_nomePower_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ τ : ℂ, 0 < τ.im ∧ nomePower τ 1 = q := by
  let τ : ℂ := Complex.log q / (2 * π * I)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτI : 2 * π * I * τ = Complex.log q := by dsimp [τ]; field_simp
  have ht : τ = -(I * Complex.log q) / (2 * π) := by
    dsimp [τ]
    field_simp
    rw [show I ^ 2 = -1 from I_sq]
    ring
  refine ⟨τ, ?_, ?_⟩
  · rw [ht, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]
    simp only [neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, log_re]
    have hl := Real.log_neg (norm_pos_iff.mpr hq0) hq
    exact div_pos (by linarith) (by positivity)
  · rw [nomePower, mul_one, hτI, exp_log hq0]

/-- The grouped coefficient series sums to twelve times the tenth power of Euler’s function. -/
private lemma hasSum_tenthPowerCoefficient {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (tenthPowerCoefficient n : ℂ) * q ^ n) (12 * eulerFunction q ^ 10) := by
  obtain ⟨τ, hτ, rfl⟩ := exists_nomePower_eq hq0 hq
  exact hasSum_tenthPowerCoefficient_of_pair (hasSum_nomePower_tenth hτ)

/-- Identify the degree weights with twelve times the coefficients of the tenth power. -/
private lemma twelve_mul_coeff_pentagonalSeries_pow_ten (n : ℕ) :
    12 * PowerSeries.coeff n (pentagonalSeries ℤ ^ 10) = tenthPowerCoefficient n := by
  let P : PowerSeries ℤ := pentagonalSeries ℤ ^ 10
  have hq (q : ℂ) (_ : q ≠ 0) (hq : ‖q‖ < 1) :
      HasSum (fun n : ℕ => (12 * ((PowerSeries.coeff n P : ℤ) : ℂ)) * q ^ n)
        (12 * eulerFunction q ^ 10) := by
    have hu : PowerSeries.HasSumAt P q (eulerFunction q ^ 10) :=
      (hasSumAt_pentagonalSeries hq).pow 10
    have huc : HasSum (fun n : ℕ => ((PowerSeries.coeff n P : ℤ) : ℂ) * q ^ n)
        (eulerFunction q ^ 10) := PowerSeries.hasSumAt_int_iff.mp hu
    simpa only [mul_assoc] using huc.mul_left (12 : ℂ)
  have he := eq_of_hasSum_mul_pow_punctured hq (fun q hq0 hq => hasSum_tenthPowerCoefficient hq0 hq)
  have hn := congrFun he n
  change 12 * ((PowerSeries.coeff n P : ℤ) : ℂ) = (tenthPowerCoefficient n : ℂ) at hn
  change 12 * PowerSeries.coeff n P = _
  exact_mod_cast hn

/-- Divisibility by eleven of the tenth power coefficients in degree 6 modulo 11. -/
private lemma eleven_dvd_coeff_pentagonalSeries_pow_ten {n : ℕ} (hn : n % 11 = 6) :
    (11 : ℤ) ∣ PowerSeries.coeff n (pentagonalSeries ℤ ^ 10) := by
  have h := eleven_dvd_tenthPowerCoefficient hn
  rw [← twelve_mul_coeff_pentagonalSeries_pow_ten] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h
  rw [Int.cast_mul, show ((12 : ℤ) : ZMod 11) = 1 by decide, one_mul] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hz

/-- Ramanujan's congruence `p(11n + 6) ≡ 0 (mod 11)`. -/
theorem eleven_dvd_card_partition (n : ℕ) :
    11 ∣ Fintype.card (Nat.Partition (11 * n + 6)) :=
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  prime_dvd_card_partition_of_dvd_coeff (ℓ := 11) (r := 6) (by norm_num)
    (fun _ hi => eleven_dvd_coeff_pentagonalSeries_pow_ten hi) n

end DLMF.NumberTheory.RamanujanCongruences
