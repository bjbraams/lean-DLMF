/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.JacobiODE
public import DLMF.JacobiElliptic.PeriodsPolesZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.JacobiElliptic.SpecialValues.DerivativesAndResidues
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.JacobiElliptic.Basic.Properties
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import DLMF.JacobiElliptic.QuarterPeriodShifts
import DLMF.JacobiElliptic.SpecialValues.SpecialDerivatives

/-!
# The Eisenstein-type series for `ns` and `ds`

The Eisenstein-type series `G_ε(t) = ∑ₙ εⁿ π/sin(π(t - nτ))` (`ε = ±1`, `Im τ > 0`), its terms,
pole lattice and strip, and its characterization by quasi-periodicity, used in
`DLMF.JacobiElliptic.EisensteinSeries` for the series of DLMF §22.11 and §22.12.

## Main definitions

* `eisensteinSinTerm`, `eisensteinSinSeries`: the terms and the sum of the series.
* `eisensteinSinLattice`: the lattice `m + nτ` of poles.
* `eisensteinSinRegularPart`: the series without its `n = 0` term.
* `eisensteinSinStrip`: the strip `|Im t| < 3 Im τ/4`.

## Main results

* `summable_eisensteinSinTerm`: the series converges absolutely off the lattice.
* `eq_eisensteinSinSeries_of_quasiPeriodic`: a function with the same quasi-periods, oddness,
  poles and residue at `0` as `G_ε` equals it off the lattice.

## Implementation notes

The series converges absolutely, is meromorphic with simple poles on the lattice `m + nτ`, is
odd, and satisfies `G(t + 1) = -G(t)`, `G(t + τ) = ε G(t)`. A Liouville argument (via
`DLMF.Weierstrass.exists_eq_const_of_periodic_of_order_nonneg` on the lattice `⟨2, 2τ⟩`)
identifies any function with the same quasi-periods, oddness, poles and residue at `0` with
`eisensteinSinSeries`.

-/

public section

open Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- Lower bound `‖sin w‖ ≥ (e^{|Im w|} - e^{-|Im w|})/2`. -/
private lemma sinh_abs_im_le_norm_sin (w : ℂ) :
    (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖sin w‖ := by
  have hs : sin w = (cexp (-w * I) - cexp (w * I)) * I / 2 := by rw [Complex.sin]
  have h1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have key : |Real.exp w.im - Real.exp (-w.im)| ≤ ‖cexp (-w * I) - cexp (w * I)‖ := by
    rw [← h1, ← h2]; exact abs_norm_sub_norm_le _ _
  have hn : ‖sin w‖ = ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
    rw [hs, norm_div, norm_mul, Complex.norm_I, mul_one]; simp
  rw [hn]
  have : Real.exp |w.im| - Real.exp (-|w.im|) ≤ |Real.exp w.im - Real.exp (-w.im)| := by
    rcases abs_cases w.im with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact le_abs_self _
    · rw [h, neg_neg, abs_sub_comm]; exact le_abs_self _
  linarith

/-- If `|Im w| ≥ a > 0`, then `‖1/sin w‖ ≤ (2/(1 - e^{-2a})) e^{-|Im w|}`. -/
private lemma norm_one_div_sin_le {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : a ≤ |w.im|) :
    ‖1 / sin w‖ ≤ 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|w.im|) := by
  have hea : Real.exp (-(2 * a)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(2 * a) < 0 by linarith); simpa using this
  have hd : 0 < 1 - Real.exp (-(2 * a)) := by linarith
  have hy := Real.exp_pos |w.im|
  have h2 : Real.exp (-(2 * |w.im|)) ≤ Real.exp (-(2 * a)) := Real.exp_le_exp.mpr (by linarith)
  have hlow : Real.exp |w.im| * (1 - Real.exp (-(2 * a))) / 2 ≤ ‖sin w‖ := by
    refine le_trans ?_ (sinh_abs_im_le_norm_sin w)
    have : Real.exp (-|w.im|) = Real.exp |w.im| * Real.exp (-(2 * |w.im|)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    nlinarith
  have hpos : 0 < Real.exp |w.im| * (1 - Real.exp (-(2 * a))) / 2 := by positivity
  rw [norm_div, norm_one]
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hlow)]
  calc (1 : ℝ) = 2 / (1 - Real.exp (-(2 * a))) * Real.exp (-|w.im|) *
        (Real.exp |w.im| * (1 - Real.exp (-(2 * a))) / 2) := by
          have e : Real.exp (-|w.im|) * Real.exp |w.im| = 1 := by
            rw [← Real.exp_add]; simp
          field_simp
          linear_combination (-1 : ℝ) * e
    _ ≤ _ := by gcongr

/-- Iterating a quasi-periodicity `g(t + a) = s g(t)` over the integers. -/
lemma add_intCast_mul_eq_zpow_mul_of_quasiPeriodic {g : ℂ → ℂ} {a s : ℂ} (hs : s ≠ 0)
    (h : ∀ t, g (t + a) = s * g t) (m : ℤ)
    (t : ℂ) : g (t + m * a) = s ^ m * g t := by
  induction m using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℂ) * a = (t + ((n : ℤ) : ℂ) * a) + a by push_cast; ring, h,
      ih, zpow_add_one₀ hs]; ring
  | pred n ih =>
    have := h (t + ((-(n : ℤ) - 1 : ℤ) : ℂ) * a)
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℂ) * a + a = t + ((-(n : ℤ) : ℤ) : ℂ) * a by push_cast; ring,
      ih] at this
    rw [zpow_sub_one₀ hs]
    field_simp
    linear_combination this.symm

/-- The terms `εⁿ π / sin(π(t - nτ))` of the Eisenstein-type series of DLMF §22.12. -/
@[expose]
def eisensteinSinTerm (ε τ : ℂ) (n : ℤ) (t : ℂ) : ℂ := ε ^ n * π / sin (π * (t - n * τ))

/-- The defining equation of `eisensteinSinTerm`. -/
theorem eisensteinSinTerm_def (ε τ : ℂ) (n : ℤ) (t : ℂ) :
    eisensteinSinTerm ε τ n t = ε ^ n * π / sin (π * (t - n * τ)) := rfl

/-- The Eisenstein-type series `∑ₙ εⁿ π / sin(π(t - nτ))`. -/
@[expose]
def eisensteinSinSeries (ε τ t : ℂ) : ℂ := ∑' n : ℤ, eisensteinSinTerm ε τ n t

/-- The defining equation of `eisensteinSinSeries`. -/
theorem eisensteinSinSeries_def (ε τ t : ℂ) :
    eisensteinSinSeries ε τ t = ∑' n : ℤ, eisensteinSinTerm ε τ n t := rfl

/-- The points `m + nτ` (poles of the series). -/
@[expose]
def eisensteinSinLattice (τ : ℂ) : Set ℂ := {t | ∃ m n : ℤ, t = m + n * τ}

/-- Membership in `eisensteinSinLattice`. -/
theorem mem_eisensteinSinLattice (τ : ℂ) {t} :
    t ∈ eisensteinSinLattice τ ↔ ∃ m n : ℤ, t = m + n * τ := Iff.rfl

/-- `ε = ±1` is nonzero. -/
lemma sign_ne_zero_of_eq_one_or_eq_neg_one {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num

/-- `ε⁻ⁿ = εⁿ` for `ε = ±1`. -/
lemma sign_zpow_neg {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (n : ℤ) : ε ^ (-n) = ε ^ n := by
  rcases hε with rfl | rfl
  · simp
  · rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- `‖εⁿ‖ = 1` for `ε = ±1`. -/
lemma norm_sign_zpow {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (n : ℤ) : ‖ε ^ n‖ = 1 := by
  rcases hε with rfl | rfl <;> simp [norm_zpow]

/-- Shifting `t` by `jτ` reindexes the terms. -/
private lemma eisensteinSinTerm_add_intCast_mul (ε τ : ℂ) (hε : ε ≠ 0) (n j : ℤ) (t : ℂ) :
    eisensteinSinTerm ε τ n (t + j * τ) = ε ^ j * eisensteinSinTerm ε τ (n - j) t := by
  simp only [eisensteinSinTerm]
  rw [show t + j * τ - n * τ = t - ((n - j : ℤ) : ℂ) * τ by push_cast; ring,
    show ε ^ n = ε ^ j * ε ^ (n - j) by rw [← zpow_add₀ hε]; ring_nf]
  ring

/-- The terms change sign under `t ↦ t + 1`. -/
private lemma eisensteinSinTerm_add_one (ε τ : ℂ) (n : ℤ) (t : ℂ) :
    eisensteinSinTerm ε τ n (t + 1) = -eisensteinSinTerm ε τ n t := by
  simp only [eisensteinSinTerm]
  rw [show π * (t + 1 - n * τ) = π * (t - n * τ) + π by ring, Complex.sin_add_pi]
  rw [div_neg]

/-- The terms are odd up to `n ↦ -n`. -/
private lemma eisensteinSinTerm_neg {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (τ : ℂ) (n : ℤ) (t : ℂ) :
    eisensteinSinTerm ε τ n (-t) = -eisensteinSinTerm ε τ (-n) t := by
  simp only [eisensteinSinTerm, sign_zpow_neg hε]
  rw [show π * (-t - n * τ) = -(π * (t - ((-n : ℤ) : ℂ) * τ)) by push_cast; ring,
    Complex.sin_neg, div_neg]

/-- Exponential bound on the terms with `n ≠ 0` in the strip `|Im t| ≤ 3 Im τ/4`. -/
lemma norm_eisensteinSinTerm_le {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1) (hτ : 0 < τ.im)
    {n : ℤ} (hn : n ≠ 0)
    {t : ℂ} (ht : |t.im| ≤ 3 / 4 * τ.im) :
    ‖eisensteinSinTerm ε τ n t‖ ≤ π * (2 / (1 - Real.exp (-(2 * (π * τ.im / 4))))) *
      Real.exp (-(π * τ.im / 4)) ^ n.natAbs := by
  set w := π * (t - n * τ) with hw
  have hwim : w.im = π * (t.im - n * τ.im) := by simp [hw]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hb : π * τ.im / 4 * n.natAbs ≤ |w.im| := by
    rw [hwim, abs_mul, abs_of_pos Real.pi_pos]
    have h1 : |(n : ℝ)| * τ.im - |t.im| ≤ |t.im - n * τ.im| := by
      have := abs_sub_abs_le_abs_sub (n * τ.im) t.im
      rw [abs_mul, abs_of_pos hτ, abs_sub_comm] at this
      linarith
    have h2 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    have h3 : |(n : ℝ)| * τ.im / 4 ≤ |t.im - n * τ.im| := by nlinarith
    nlinarith [Real.pi_pos]
  have ha : 0 < π * τ.im / 4 := by positivity
  have hw1 : π * τ.im / 4 ≤ |w.im| := by
    refine le_trans ?_ hb
    have : (1 : ℝ) ≤ n.natAbs := by
      have := Int.natAbs_pos.mpr hn; exact_mod_cast this
    nlinarith
  have hs := norm_one_div_sin_le ha hw1
  have he : Real.exp (-|w.im|) ≤ Real.exp (-(π * τ.im / 4)) ^ n.natAbs := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith
  have hC : 0 ≤ 2 / (1 - Real.exp (-(2 * (π * τ.im / 4)))) := by
    have : Real.exp (-(2 * (π * τ.im / 4))) < 1 := by
      have := Real.exp_lt_exp.mpr (show -(2 * (π * τ.im / 4)) < 0 by linarith); simpa using this
    have : 0 < 1 - Real.exp (-(2 * (π * τ.im / 4))) := by linarith
    positivity
  simp only [eisensteinSinTerm]
  rw [← hw, mul_div_assoc, norm_mul, norm_sign_zpow hε, one_mul, div_eq_mul_one_div,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  gcongr
  exact hs.trans (mul_le_mul_of_nonneg_left he hC)

/-- `∑_{n ∈ ℤ} r^{|n|}` converges for `0 ≤ r < 1`. -/
lemma summable_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℤ => r ^ n.natAbs := by
  apply Summable.of_nat_of_neg
  · simpa using summable_geometric_of_lt_one hr0 hr
  · simpa using summable_geometric_of_lt_one hr0 hr

/-- The series without its `n = 0` term. -/
@[expose]
def eisensteinSinRegularPart (ε τ t : ℂ) : ℂ := ∑' n : ℤ, if n = 0 then 0 else
    eisensteinSinTerm ε τ n t

/-- The defining equation of `eisensteinSinRegularPart`. -/
theorem eisensteinSinRegularPart_def (ε τ t : ℂ) :
    eisensteinSinRegularPart ε τ t = ∑' n : ℤ, if n = 0 then 0 else eisensteinSinTerm ε τ n t := rfl

/-- The geometric ratio `exp(-π Im τ/4)` lies in `[0, 1)`. -/
lemma exp_neg_pi_im_div_four_mem_Ico {τ : ℂ} (hτ : 0 < τ.im) :
    0 ≤ Real.exp (-(π * τ.im / 4)) ∧ Real.exp (-(π * τ.im / 4)) < 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have := Real.exp_lt_exp.mpr (show -(π * τ.im / 4) < 0 by
    have := Real.pi_pos; nlinarith)
  simpa using this

/-- Geometric bound for the terms with `n ≠ 0` on the strip. -/
private lemma norm_ite_eisensteinSinTerm_le {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1) (hτ : 0 < τ.im)
    (n : ℤ) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) :
    ‖(if n = 0 then 0 else eisensteinSinTerm ε τ n t)‖ ≤ π *
        (2 / (1 - Real.exp (-(2 * (π * τ.im / 4))))) *
      Real.exp (-(π * τ.im / 4)) ^ n.natAbs := by
  split_ifs with hn
  · rw [norm_zero]
    have : Real.exp (-(2 * (π * τ.im / 4))) < 1 := by
      have := Real.exp_lt_exp.mpr (show -(2 * (π * τ.im / 4)) < 0 by
        have := Real.pi_pos; nlinarith); simpa using this
    have : 0 < 1 - Real.exp (-(2 * (π * τ.im / 4))) := by linarith
    have := (exp_neg_pi_im_div_four_mem_Ico hτ).1
    positivity
  · exact norm_eisensteinSinTerm_le hε hτ hn ht

/-- The terms with `n ≠ 0` are summable on the strip. -/
private lemma summable_eisensteinSinTerm_ne_zero {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) :
    Summable fun n : ℤ => if n = 0 then 0 else eisensteinSinTerm ε τ n t :=
  Summable.of_norm_bounded
      (((summable_pow_natAbs (exp_neg_pi_im_div_four_mem_Ico hτ).1
      (exp_neg_pi_im_div_four_mem_Ico hτ).2).mul_left _))
    fun n => norm_ite_eisensteinSinTerm_le hε hτ n ht

/-- On the strip the series is `π/sin(πt)` plus the regular part `eisensteinSinRegularPart`. -/
private lemma hasSum_eisensteinSinTerm_of_strip {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) :
    HasSum (fun n => eisensteinSinTerm ε τ n t)
        (π / sin (π * t) + eisensteinSinRegularPart ε τ t) := by
  have h1 := (summable_eisensteinSinTerm_ne_zero hε hτ ht).hasSum
  have h2 := hasSum_ite_eq (0 : ℤ) (eisensteinSinTerm ε τ 0 t)
  have := h2.add h1
  convert this using 1
  · funext n; split_ifs with hn <;> simp [hn]
  · simp [eisensteinSinTerm, eisensteinSinRegularPart]

/-- Every point can be translated by a multiple of `τ` into the strip `|Im t| ≤ Im τ/2`. -/
lemma exists_abs_im_sub_intCast_mul_le {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have : (t - (round (t.im / τ.im) : ℂ) * τ).im = τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp; field_simp
  rw [this, abs_mul, abs_of_pos hτ]
  nlinarith

/-- The series converges for every `t`. -/
lemma summable_eisensteinSinTerm {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1) (hτ : 0 < τ.im) (t : ℂ) :
    Summable fun n => eisensteinSinTerm ε τ n t := by
  obtain ⟨j, hj⟩ := exists_abs_im_sub_intCast_mul_le hτ t
  have hs := (hasSum_eisensteinSinTerm_of_strip hε hτ (t := t - j * τ) (by linarith)).summable
  have e : ∀ n, eisensteinSinTerm ε τ n t = ε ^ j * eisensteinSinTerm ε τ (n - j) (t - j * τ) := by
    intro n
    rw [← eisensteinSinTerm_add_intCast_mul ε τ (sign_ne_zero_of_eq_one_or_eq_neg_one hε),
        sub_add_cancel]
  simp_rw [e]
  refine Summable.mul_left _ ?_
  exact (Equiv.subRight j).summable_iff.mpr hs

/-- `G(t + jτ) = εʲ G(t)`. -/
private lemma eisensteinSinSeries_add_intCast_mul {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1) (j : ℤ) (t : ℂ) :
    eisensteinSinSeries ε τ (t + j * τ) = ε ^ j * eisensteinSinSeries ε τ t := by
  simp only [eisensteinSinSeries,
      eisensteinSinTerm_add_intCast_mul ε τ
      (sign_ne_zero_of_eq_one_or_eq_neg_one hε), tsum_mul_left]
  congr 1
  exact (Equiv.subRight j).tsum_eq fun n => eisensteinSinTerm ε τ n t

/-- `G(t + 1) = -G(t)`. -/
private lemma eisensteinSinSeries_add_one (ε τ t : ℂ) : eisensteinSinSeries ε τ (t + 1) =
    -eisensteinSinSeries ε τ t := by
  simp only [eisensteinSinSeries, eisensteinSinTerm_add_one, tsum_neg]

/-- `G` is odd. -/
private lemma eisensteinSinSeries_neg {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (τ t : ℂ) : eisensteinSinSeries
    ε τ (-t) = -eisensteinSinSeries ε τ t := by
  simp only [eisensteinSinSeries, eisensteinSinTerm_neg hε, tsum_neg]
  congr 1
  exact (Equiv.neg ℤ).tsum_eq fun n => eisensteinSinTerm ε τ n t

/-- The open strip `|Im t| < 3 Im τ/4`. -/
@[expose]
def eisensteinSinStrip (τ : ℂ) : Set ℂ := {t | |t.im| < 3 / 4 * τ.im}

/-- Membership in `eisensteinSinStrip`. -/
theorem mem_eisensteinSinStrip (τ : ℂ) {t} :
    t ∈ eisensteinSinStrip τ ↔ |t.im| < 3 / 4 * τ.im := Iff.rfl

/-- The strip is open. -/
lemma isOpen_eisensteinSinStrip (τ : ℂ) : IsOpen (eisensteinSinStrip τ) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- No term with `n ≠ 0` has a pole on the strip. -/
lemma sin_pi_mul_sub_ne_zero_of_strip {τ : ℂ} (hτ : 0 < τ.im) {n : ℤ} (hn : n ≠ 0) {t : ℂ}
    (ht : |t.im| ≤ 3 / 4 * τ.im) : sin (π * (t - n * τ)) ≠ 0 := by
  intro h0
  have := norm_eisensteinSinTerm_le (ε := 1) (Or.inl rfl) hτ hn ht
  set w := π * (t - n * τ)
  have hwim : w.im = π * (t.im - n * τ.im) := by simp [w]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hpos : 0 < |w.im| := by
    rw [hwim, abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_abs_le_abs_sub (n * τ.im) t.im
    rw [abs_mul, abs_of_pos hτ, abs_sub_comm] at this
    have : 0 < |t.im - n * τ.im| := by nlinarith
    positivity
  have hlow := sinh_abs_im_le_norm_sin w
  rw [h0, norm_zero] at hlow
  have : Real.exp (-|w.im|) < Real.exp |w.im| := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- The regular part is holomorphic on the strip. -/
private lemma differentiableOn_eisensteinSinRegularPart {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (eisensteinSinRegularPart ε τ) (eisensteinSinStrip τ) := by
  refine differentiableOn_tsum_of_summable_norm
    ((summable_pow_natAbs (exp_neg_pi_im_div_four_mem_Ico hτ).1
        (exp_neg_pi_im_div_four_mem_Ico hτ).2).mul_left _) (fun n => ?_)
    (isOpen_eisensteinSinStrip τ)
        (fun n w hw => norm_ite_eisensteinSinTerm_le hε hτ n (le_of_lt hw))
  by_cases hn : n = 0
  · simp only [hn, ite_true]; exact differentiableOn_const _
  · simp only [hn, ite_false, eisensteinSinTerm]
    refine DifferentiableOn.div (differentiableOn_const _) (by fun_prop) fun w hw => ?_
    exact sin_pi_mul_sub_ne_zero_of_strip hτ hn (le_of_lt hw)

/-- Local form of the series near a point, after translating into the strip. -/
private lemma eisensteinSinSeries_eventuallyEq_translate {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) (t₀ : ℂ) :
    ∃ j : ℤ, |(t₀ - j * τ).im| ≤ 1 / 2 * τ.im ∧ eisensteinSinSeries ε τ =ᶠ[𝓝 t₀]
      fun s => ε ^ j * (π / sin (π * (s - j * τ)) + eisensteinSinRegularPart ε τ (s - j * τ)) := by
  obtain ⟨j, hj⟩ := exists_abs_im_sub_intCast_mul_le hτ t₀
  refine ⟨j, hj, ?_⟩
  have hU : (fun s => s - j * τ) ⁻¹' eisensteinSinStrip τ ∈ 𝓝 t₀ := by
    refine (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_eisensteinSinStrip τ).mem_nhds ?_)
    show |(t₀ - j * τ).im| < 3 / 4 * τ.im
    linarith
  filter_upwards [hU] with s hs
  have e := eisensteinSinSeries_add_intCast_mul (τ := τ) hε j (s - j * τ)
  rw [sub_add_cancel] at e
  rw [e, eisensteinSinSeries,
      (hasSum_eisensteinSinTerm_of_strip hε hτ (t := s - j * τ) (le_of_lt hs)).tsum_eq]

/-- `G` is meromorphic. -/
private lemma meromorphicAt_eisensteinSinSeries {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) (t₀ : ℂ) :
    MeromorphicAt (eisensteinSinSeries ε τ) t₀ := by
  obtain ⟨j, hj, he⟩ := eisensteinSinSeries_eventuallyEq_translate hε hτ t₀
  have hR : AnalyticAt ℂ (fun s => eisensteinSinRegularPart ε τ (s - j * τ)) t₀ := by
    have hin : t₀ - j * τ ∈ eisensteinSinStrip τ := by
      show |(t₀ - j * τ).im| < 3 / 4 * τ.im; linarith
    have := ((differentiableOn_eisensteinSinRegularPart hε hτ).analyticAt
      ((isOpen_eisensteinSinStrip τ).mem_nhds hin))
    exact this.comp_of_eq (by fun_prop) rfl
  have hm : MeromorphicAt (fun s => ε ^ j * (π / sin (π * (s - j * τ)) +
      eisensteinSinRegularPart ε τ (s - j * τ))) t₀ := by
    refine MeromorphicAt.mul (MeromorphicAt.const _ _) (MeromorphicAt.add ?_ hR.meromorphicAt)
    exact (MeromorphicAt.const _ _).div (by fun_prop : AnalyticAt ℂ (fun s =>
      sin (π * (s - j * τ))) t₀).meromorphicAt
  exact hm.congr (he.symm.filter_mono nhdsWithin_le_nhds)

/-- `G` is analytic off the lattice. -/
private lemma analyticAt_eisensteinSinSeries {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) {t₀ : ℂ}
    (ht : t₀ ∉ eisensteinSinLattice τ) : AnalyticAt ℂ (eisensteinSinSeries ε τ) t₀ := by
  obtain ⟨j, hj, he⟩ := eisensteinSinSeries_eventuallyEq_translate hε hτ t₀
  have hR : AnalyticAt ℂ (fun s => eisensteinSinRegularPart ε τ (s - j * τ)) t₀ := by
    have hin : t₀ - j * τ ∈ eisensteinSinStrip τ := by
      show |(t₀ - j * τ).im| < 3 / 4 * τ.im; linarith
    have := ((differentiableOn_eisensteinSinRegularPart hε hτ).analyticAt
      ((isOpen_eisensteinSinStrip τ).mem_nhds hin))
    exact this.comp_of_eq (by fun_prop) rfl
  have hsin : sin (π * (t₀ - j * τ)) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h0
    apply ht
    refine ⟨m, j, ?_⟩
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : t₀ - j * τ = m := by
      apply mul_left_cancel₀ hpi; rw [hm]; ring
    linear_combination this
  have hm : AnalyticAt ℂ (fun s => ε ^ j * (π / sin (π * (s - j * τ)) +
      eisensteinSinRegularPart ε τ (s - j * τ))) t₀ := by
    refine analyticAt_const.mul (AnalyticAt.add ?_ hR)
    exact analyticAt_const.div (by fun_prop) hsin
  exact hm.congr he.symm

/-- `S = t · dslope S 0 t` near `0` when `S 0 = 0`. -/
private lemma eq_mul_dslope_zero {S : ℂ → ℂ} (hS : S 0 = 0) (t : ℂ) : S t = t * dslope S 0 t := by
  by_cases ht : t = 0
  · rw [ht, hS, zero_mul]
  · rw [dslope_of_ne _ ht, slope_def_field, hS, sub_zero, sub_zero]; field_simp

/-- The slope function of an analytic function at `0` is analytic. -/
private lemma analyticAt_dslope_zero {S : ℂ → ℂ} (hS : AnalyticAt ℂ S 0) : AnalyticAt ℂ
    (dslope S 0) 0 := by
  obtain ⟨U, hU, hUo, h0U⟩ := mem_nhds_iff.mp hS.eventually_analyticAt
  have hd : DifferentiableOn ℂ S U := fun z hz => (hU hz).differentiableAt.differentiableWithinAt
  have := (Complex.differentiableOn_dslope (hUo.mem_nhds h0U)).mpr hd
  exact this.analyticAt (hUo.mem_nhds h0U)

/-- Two quotients with simple poles at `0` and equal residues differ by a function with a
removable singularity. -/
lemma exists_analyticAt_eq_div_sub_div_of_residue_eq {a b c₁ c₂ : ℂ} {N₁ S₁ N₂ S₂ : ℂ → ℂ}
    (hN₁ : AnalyticAt ℂ N₁ 0)
    (hN₂ : AnalyticAt ℂ N₂ 0) (hS₁ : AnalyticAt ℂ S₁ 0) (hS₂ : AnalyticAt ℂ S₂ 0)
    (h0₁ : S₁ 0 = 0) (h0₂ : S₂ 0 = 0) (hn₁ : N₁ 0 = 1) (hn₂ : N₂ 0 = 1)
    (hd₁ : HasDerivAt S₁ c₁ 0) (hd₂ : HasDerivAt S₂ c₂ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hab : a * c₂ = b * c₁) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun t => a * N₁ t / S₁ t - b * N₂ t / S₂ t) =ᶠ[𝓝[≠] 0] A := by
  set g₁ := dslope S₁ 0
  set g₂ := dslope S₂ 0
  have hg₁ := analyticAt_dslope_zero hS₁
  have hg₂ := analyticAt_dslope_zero hS₂
  have hg₁0 : g₁ 0 = c₁ := by simp [g₁, dslope_same, hd₁.deriv]
  have hg₂0 : g₂ 0 = c₂ := by simp [g₂, dslope_same, hd₂.deriv]
  set φ := fun t => a * N₁ t * g₂ t - b * N₂ t * g₁ t
  have hφ : AnalyticAt ℂ φ 0 := ((analyticAt_const.mul hN₁).mul hg₂).sub
    ((analyticAt_const.mul hN₂).mul hg₁)
  have hφ0 : φ 0 = 0 := by simp only [φ, hn₁, hn₂, hg₁0, hg₂0]; linear_combination hab
  refine ⟨fun t => dslope φ 0 t / (g₁ t * g₂ t), (analyticAt_dslope_zero hφ).div
    (hg₁.mul hg₂) (by rw [hg₁0, hg₂0]; exact mul_ne_zero hc₁ hc₂), ?_⟩
  have e1 : ∀ᶠ t in 𝓝 0, g₁ t ≠ 0 :=
    hg₁.continuousAt.eventually_ne (by change g₁ 0 ≠ 0; rw [hg₁0]; exact hc₁)
  have e2 : ∀ᶠ t in 𝓝 0, g₂ t ≠ 0 :=
    hg₂.continuousAt.eventually_ne (by change g₂ 0 ≠ 0; rw [hg₂0]; exact hc₂)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
    with t ht1 ht2 ht0
  have ht0' : t ≠ 0 := ht0
  rw [eq_mul_dslope_zero h0₁ t, eq_mul_dslope_zero h0₂ t]
  have := eq_mul_dslope_zero hφ0 t
  have hφt : φ t = a * N₁ t * g₂ t - b * N₂ t * g₁ t := rfl
  change a * N₁ t / (t * g₁ t) - b * N₂ t / (t * g₂ t) = dslope φ 0 t / (g₁ t * g₂ t)
  rw [div_sub_div _ _ (mul_ne_zero ht0' ht1) (mul_ne_zero ht0' ht2),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero ht0' ht1) (mul_ne_zero ht0' ht2))
      (mul_ne_zero ht1 ht2)]
  linear_combination (t * g₁ t * g₂ t) * (hφt.symm.trans this)

/-- For `Im τ > 0` and real `a ≠ 0`, the periods `a, aτ` are linearly independent over `ℝ`. -/
theorem linearIndependent_ofReal_pair_mul_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) {a : ℝ}
    (ha : a ≠ 0) : LinearIndependent ℝ ![(a : ℂ), a * τ] := by
  refine LinearIndependent.pair_iff.mpr fun s u h => ?_
  have hu : u = 0 := by simpa [ha, hτ.ne'] using congrArg Complex.im h
  subst hu
  have hs : s = 0 := by simpa [ha] using congrArg Complex.re h
  exact ⟨hs, rfl⟩

/-- Liouville core for the Eisenstein-type series: a function with the same quasi-periods,
oddness, poles and residue at `0` as `∑ₙ εⁿ π/sin(π(t - nτ))` equals it off the lattice. -/
lemma eq_eisensteinSinSeries_of_quasiPeriodic {ε τ : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 < τ.im) {f : ℂ → ℂ}
    (hf : HasPoleDichotomy f) (hf1 : ∀ t, f (t + 1) = -f t) (hfτ : ∀ t, f (t + τ) = ε * f t)
    (hfodd : ∀ t, f (-t) = -f t) (hfan : ∀ t ∉ eisensteinSinLattice τ, AnalyticAt ℂ f t)
    (hf0 : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (fun t => f t - π / sin (π * t)) =ᶠ[𝓝[≠] 0] A) :
    ∀ t ∉ eisensteinSinLattice τ, f t = eisensteinSinSeries ε τ t := by
  set H := fun t => f t - eisensteinSinSeries ε τ t with hH
  have hε0 := sign_ne_zero_of_eq_one_or_eq_neg_one hε
  have hHm : Meromorphic H := fun t =>
    (hf.meromorphicAt t).sub (meromorphicAt_eisensteinSinSeries hε hτ t)
  have hH1 : ∀ t, H (t + 1) = -1 * H t := by
    intro t; simp only [hH, hf1, eisensteinSinSeries_add_one]; ring
  have hHτ : ∀ t, H (t + τ) = ε * H t := by
    intro t
    have := eisensteinSinSeries_add_intCast_mul (τ := τ) hε 1 t
    simp only [Int.cast_one, one_mul, zpow_one] at this
    simp only [hH, hfτ, this]; ring
  have hHmn : ∀ (m n : ℤ) t, H (t + (m + n * τ)) = (-1) ^ m * ε ^ n * H t := by
    intro m n t
    rw [← add_assoc, add_intCast_mul_eq_zpow_mul_of_quasiPeriodic hε0 hHτ n, show (t + (m : ℂ)) =
        t + m * 1 by ring,
      add_intCast_mul_eq_zpow_mul_of_quasiPeriodic (by norm_num) hH1 m]
    ring
  -- the lattice `⟨2, 2τ⟩`
  have hind : LinearIndependent ℝ ![(2 : ℂ), 2 * τ] := by
    simpa using linearIndependent_ofReal_pair_mul_of_im_pos hτ (a := 2) two_ne_zero
  let L : PeriodPair := ⟨2, 2 * τ, hind⟩
  have hper : ∀ z, ∀ l ∈ L.lattice, H (z + l) = H z := by
    intro z l hl
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
    have := hHmn (2 * m) (2 * n) z
    simp only [L] at this ⊢
    rw [show (m : ℂ) * 2 + n * (2 * τ) = ((2 * m : ℤ) : ℂ) + ((2 * n : ℤ) : ℂ) * τ by
      push_cast; ring, this]
    rw [zpow_mul, zpow_mul]
    rcases hε with rfl | rfl <;> norm_num
  -- orders
  have hord0 : 0 ≤ meromorphicOrderAt H 0 := by
    obtain ⟨A, hA, hfA⟩ := hf0
    obtain ⟨j, hj, he⟩ := eisensteinSinSeries_eventuallyEq_translate hε hτ 0
    have hR : AnalyticAt ℂ (eisensteinSinRegularPart ε τ) 0 :=
      (differentiableOn_eisensteinSinRegularPart hε hτ).analyticAt
          ((isOpen_eisensteinSinStrip τ).mem_nhds (by
        show |(0 : ℂ).im| < 3 / 4 * τ.im; simp; linarith))
    have hG0 : eisensteinSinSeries ε τ =ᶠ[𝓝 0] fun s => π / sin (π * s) +
        eisensteinSinRegularPart ε τ s := by
      have hU : eisensteinSinStrip τ ∈ 𝓝 (0 : ℂ) := (isOpen_eisensteinSinStrip τ).mem_nhds (by
        show |(0 : ℂ).im| < 3 / 4 * τ.im; simp; linarith)
      filter_upwards [hU] with s hs
      exact (hasSum_eisensteinSinTerm_of_strip hε hτ (le_of_lt hs)).tsum_eq
    have hev : H =ᶠ[𝓝[≠] 0] fun s => A s - eisensteinSinRegularPart ε τ s := by
      filter_upwards [hfA, nhdsWithin_le_nhds hG0] with s h1 h2
      simp only [hH, h2]
      rw [← h1]; ring
    rw [meromorphicOrderAt_congr hev]
    exact (hA.sub hR).meromorphicOrderAt_nonneg
  have hord : ∀ x, 0 ≤ meromorphicOrderAt H x := by
    intro x
    by_cases hx : x ∈ eisensteinSinLattice τ
    · obtain ⟨m, n, rfl⟩ := hx
      have e : H ∘ (· + ((m : ℂ) + n * τ)) = ((-1 : ℂ) ^ m * ε ^ n) • H := by
        funext t; simp [hHmn]
      have h1 := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ))
        (c := (m : ℂ) + n * τ) (f := H)
      rw [zero_add, e, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt
        (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hε0))] at h1
      rw [← h1]; exact hord0
    · exact ((hfan x hx).sub (analyticAt_eisensteinSinSeries hε hτ hx)).meromorphicOrderAt_nonneg
  obtain ⟨c, hc⟩ := DLMF.Weierstrass.exists_eq_const_of_periodic_of_order_nonneg L hHm hper hord
  have hhalf : ∀ s : ℂ, s = 1 / 2 ∨ s = -(1 / 2) → s ∉ eisensteinSinLattice τ := by
    rintro s hs ⟨m, n, hmn⟩
    have him := congrArg Complex.im hmn
    have hre := congrArg Complex.re hmn
    rcases hs with rfl | rfl <;> simp at him hre
    all_goals
      rcases him with h | h
      · subst h; simp at hre
        have h2 : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1 := by
          first | (left; linarith) | (right; linarith)
        rcases h2 with h2 | h2
        · have : (2 * m : ℤ) = 1 := by exact_mod_cast h2
          omega
        · have : (2 * m : ℤ) = -1 := by exact_mod_cast h2
          omega
      · exact absurd h hτ.ne'
  have hp := hhalf (1 / 2) (Or.inl rfl)
  have hn := hhalf (-(1 / 2)) (Or.inr rfl)
  have hHodd : H (-(1 / 2)) = -H (1 / 2) := by
    simp only [hH, hfodd, eisensteinSinSeries_neg hε]; ring
  have hc0 : c = 0 := by
    have e1 := hc _ ((hfan _ hp).sub (analyticAt_eisensteinSinSeries hε hτ hp))
    have e2 := hc _ ((hfan _ hn).sub (analyticAt_eisensteinSinSeries hε hτ hn))
    rw [hHodd, e1] at e2
    linear_combination -e2 / 2
  intro t ht
  have := hc t ((hfan t ht).sub (analyticAt_eisensteinSinSeries hε hτ ht))
  rw [hc0] at this
  exact sub_eq_zero.mp this

/-- Membership in the integer complement from a non-integrality hypothesis. -/
lemma mem_integerComplement_of_sub_intCast_ne_zero {w : ℂ} (hw : ∀ m : ℤ, w - m ≠ 0) : w ∈
    integerComplement := by
  rintro ⟨m, rfl⟩; exact hw m (sub_self _)

/-- Mittag-Leffler for the cotangent as a `HasSum` over `ℕ`. -/
lemma hasSum_cotTerm' {x : ℂ} (hx : x ∈ integerComplement) :
    HasSum (fun n : ℕ => cotTerm x n) (π * cot (π * x) - 1 / x) := by
  rw [cot_series_rep' hx]; exact (summable_cotTerm hx).hasSum

end DLMF.JacobiElliptic
