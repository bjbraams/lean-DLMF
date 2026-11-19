/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.Analysis.Analytic.Basic
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# Rogers and continuous q-Hermite recurrences and spectral equations

The continuous `q`-ultraspherical polynomials of DLMF §18.28(v) satisfy their spectral
`q`-difference equation after clearing the apparent poles at `z = ±1`. A chosen square
root of the complex base specifies the two shifts. The finite `q`-binomial coefficient
relation and Mathlib's `PowerSeries.rescale` give the equation with arbitrary complex
parameter. Laurent inversion preserves each polynomial, and the family is analytic off zero.

## Main results

* `qGegenbauer_zero`, `qGegenbauer_one`: the first two normalized Rogers polynomials.
* `qGegenbauer_recurrence`, `continuousQHermiteLaurent_recurrence`: the three-term recurrences.
* `qGegenbauer_difference_equation_mul`: the equation with its apparent poles cleared.
* `qGegenbauer_inv`: inversion symmetry, including the totalized origin.
* `analyticAt_qGegenbauer`: analyticity on the punctured Laurent plane.
-/

public noncomputable section

open Complex Finset DLMF.QSeries
open scoped Topology
namespace DLMF.OrthogonalPolynomials
/-- The Rogers spectral equation with any nonzero square root `r` of the base.
The equation is multiplied by `1-z²`, so `z = ±1` is included. The Laurent argument
is nonzero, the complex base has norm less than one, and the parameter is arbitrary. -/
theorem qGegenbauer_difference_equation_mul {q r z : ℂ} (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (hr0 : r ≠ 0) (hz : z ≠ 0) (β : ℂ) (n : ℕ) :
    r ^ n * ((1 - β * z ^ 2) * qGegenbauer β q n (r * z) +
      (β - z ^ 2) * qGegenbauer β q n (z / r)) =
      (1 + β * q ^ n) * (1 - z ^ 2) * qGegenbauer β q n z := by
  let a (k : ℕ) := qPochhammer β q k / qPochhammer q q k
  let F (w : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => a k * w ^ k
  have hF (w : ℂ) : (1 - PowerSeries.C w * PowerSeries.X) * F w =
      (1 - PowerSeries.C (β * w) * PowerSeries.X) * PowerSeries.rescale q (F w) := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_rescale, F,
        PowerSeries.coeff_mk, pow_zero, one_mul, mul_one, mul_zero, sub_zero]
    | succ k =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, F, PowerSeries.coeff_mk]
      dsimp only [a]
      rw [q_binomial_coeff_succ β q k (qPochhammer_self_ne_zero hq k)
        (qPochhammerInf_pow_succ_ne_zero hq k)]
      rw [pow_succ w]
      field_simp [qPochhammer_self_ne_zero hq k, qPochhammerInf_pow_succ_ne_zero hq k]
      ring_nf
  let G (w : ℂ) : PowerSeries ℂ := F w⁻¹ * F w
  have hC (w : ℂ) (hw : w ≠ 0) (k : ℕ) :
      PowerSeries.coeff k (G w) = qGegenbauer β q k w := by
    dsimp only [G]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (F w⁻¹) * PowerSeries.coeff j (F w))]
    simp only [F, PowerSeries.coeff_mk, qGegenbauer]
    apply Finset.sum_congr rfl
    intro j hj
    have hj : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hexp : (k : ℤ) - 2 * j = ((k - j : ℕ) : ℤ) - j := by omega
    rw [hexp, zpow_sub₀ hw, zpow_natCast, zpow_natCast]
    dsimp only [a]
    rw [div_eq_mul_inv (w ^ (k - j)), ← inv_pow]
    ring_nf
  have hscale (c w : ℂ) : PowerSeries.rescale c (F w) = F (c * w) := by
    apply PowerSeries.ext
    intro k
    simp only [PowerSeries.coeff_rescale, F, PowerSeries.coeff_mk, mul_pow]
    ring
  let L (w : ℂ) : PowerSeries ℂ := 1 - PowerSeries.C (β * w) * PowerSeries.X
  let M (w : ℂ) : PowerSeries ℂ := 1 - PowerSeries.C w * PowerSeries.X
  have hstep (w : ℂ) : M w * F w = L w * F (q * w) := by
    simpa only [M, L, hscale] using hF w
  have hL (w : ℂ) : L w ≠ 0 := by
    intro h
    have he := congrArg (PowerSeries.coeff 0) h
    simp [L] at he
  have hpoly : PowerSeries.C (1 - β * z ^ 2) * M z * L z⁻¹ +
      PowerSeries.C (β - z ^ 2) * M z⁻¹ * L z -
      PowerSeries.C (1 - z ^ 2) * (L z * L z⁻¹ + PowerSeries.C β * M z * M z⁻¹) = 0 := by
    have hzz : PowerSeries.C z * PowerSeries.C z⁻¹ = (1 : PowerSeries ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    dsimp only [L, M]
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination (PowerSeries.C z * (PowerSeries.C β - 1) ^ 2 * PowerSeries.X) * hzz
  let D : PowerSeries ℂ :=
    PowerSeries.C (1 - β * z ^ 2) * F z⁻¹ * F (q * z) +
      PowerSeries.C (β - z ^ 2) * F (q * z⁻¹) * F z -
      PowerSeries.C (1 - z ^ 2) * (G z + PowerSeries.C β * PowerSeries.rescale q (G z))
  have hD : L z * L z⁻¹ * D = 0 := by
    calc
      _ = PowerSeries.C (1 - β * z ^ 2) * F z⁻¹ * L z⁻¹ * (L z * F (q * z)) +
          PowerSeries.C (β - z ^ 2) * L z * F z * (L z⁻¹ * F (q * z⁻¹)) -
          PowerSeries.C (1 - z ^ 2) * L z * L z⁻¹ * F z⁻¹ * F z -
          PowerSeries.C β * PowerSeries.C (1 - z ^ 2) *
            (L z * F (q * z)) * (L z⁻¹ * F (q * z⁻¹)) := by
        dsimp only [D, G]
        rw [(PowerSeries.rescale q).map_mul, hscale, hscale]
        ring
      _ = F z⁻¹ * F z * (PowerSeries.C (1 - β * z ^ 2) * M z * L z⁻¹ +
          PowerSeries.C (β - z ^ 2) * M z⁻¹ * L z -
          PowerSeries.C (1 - z ^ 2) * (L z * L z⁻¹ + PowerSeries.C β * M z * M z⁻¹)) := by
        rw [← hstep z, ← hstep z⁻¹]
        ring
      _ = 0 := by rw [hpoly, mul_zero]
  have hD0 : D = 0 := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero (hL z) (hL z⁻¹))
  have hGr : PowerSeries.rescale r (G (r * z)) = F z⁻¹ * F (q * z) := by
    dsimp only [G]
    rw [(PowerSeries.rescale r).map_mul, hscale, hscale]
    congr 2
    · field_simp
    · rw [← hr]
      ring
  have hGri : PowerSeries.rescale r (G (z / r)) = F (q * z⁻¹) * F z := by
    dsimp only [G]
    rw [(PowerSeries.rescale r).map_mul, hscale, hscale]
    congr 2
    · rw [← hr]
      field_simp
    · field_simp
  have he := congrArg (PowerSeries.coeff n) hD0
  dsimp only [D] at he
  simp only [mul_assoc] at he
  rw [← hGr, ← hGri] at he
  simp only [map_sub, map_add, sub_mul, mul_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale,
    hC _ hz, hC _ (mul_ne_zero hr0 hz), hC _ (div_ne_zero hz hr0),
    map_zero] at he
  linear_combination he
/-- Inverting the Laurent variable preserves the Rogers polynomial for all complex
parameters and bases. At zero the identity retains the totalized integer-power convention. -/
theorem qGegenbauer_inv (β q z : ℂ) (n : ℕ) :
    qGegenbauer β q n z⁻¹ = qGegenbauer β q n z := by
  rw [qGegenbauer, qGegenbauer, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
  rw [inv_zpow]
  have he : -((n : ℤ) - 2 * (n - k : ℕ)) = (n : ℤ) - 2 * k := by omega
  rw [← zpow_neg, he]
  ring
/-- Rogers polynomials are analytic away from the origin of their Laurent variable. -/
theorem analyticAt_qGegenbauer (β q : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (qGegenbauer β q n) z := by
  unfold qGegenbauer
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul (analyticAt_id.zpow hz)
/-- The degree-zero Rogers polynomial is one for all complex parameters and Laurent arguments. -/
theorem qGegenbauer_zero (β q z : ℂ) : qGegenbauer β q 0 z = 1 := by
  simp [qGegenbauer, qPochhammer_zero]

/-- The degree-one Rogers polynomial at every Laurent argument. -/
theorem qGegenbauer_one (β q z : ℂ) : qGegenbauer β q 1 z =
    (1 - β) / (1 - q) * (z + z⁻¹) := by
  simp only [qGegenbauer, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, qPochhammer_zero, qPochhammer_one, one_mul, mul_one]
  norm_num
  ring

/-- The shifted Rogers recurrence without a negative-index polynomial.
Andrews–Askey–Roy, *Special Functions*, §6.11
(synopsis AAR-6.10–6.11 and AAR-10.11.1). -/
theorem qGegenbauer_recurrence {q : ℂ} (hq : ‖q‖ < 1) (β : ℂ)
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z + z⁻¹) * (1 - β * q ^ (n + 1)) * qGegenbauer β q (n + 1) z =
      (1 - q ^ (n + 2)) * qGegenbauer β q (n + 2) z +
        (1 - β ^ 2 * q ^ n) * qGegenbauer β q n z := by
  let a (k : ℕ) := qPochhammer β q k / qPochhammer q q k
  let F (w : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => a k * w ^ k
  have hF (w : ℂ) : (1 - PowerSeries.C w * PowerSeries.X) * F w =
      (1 - PowerSeries.C (β * w) * PowerSeries.X) * PowerSeries.rescale q (F w) := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_rescale, F,
        PowerSeries.coeff_mk, pow_zero, one_mul, mul_one, mul_zero, sub_zero]
    | succ k =>
      simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, F, PowerSeries.coeff_mk]
      dsimp only [a]
      rw [q_binomial_coeff_succ β q k (qPochhammer_self_ne_zero hq k)
        (qPochhammerInf_pow_succ_ne_zero hq k)]
      rw [pow_succ w]
      field_simp [qPochhammer_self_ne_zero hq k, qPochhammerInf_pow_succ_ne_zero hq k]
      ring_nf
  let G : PowerSeries ℂ := F z⁻¹ * F z
  have hC (k : ℕ) : PowerSeries.coeff k G = qGegenbauer β q k z := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (F z⁻¹) * PowerSeries.coeff j (F z))]
    simp only [F, PowerSeries.coeff_mk, qGegenbauer]
    apply Finset.sum_congr rfl
    intro j hj
    have hj : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hexp : (k : ℤ) - 2 * j = ((k - j : ℕ) : ℤ) - j := by omega
    rw [hexp, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    dsimp only [a]
    rw [div_eq_mul_inv (z ^ (k - j)), ← inv_pow]
    ring_nf
  have hl : (1 - PowerSeries.C z⁻¹ * PowerSeries.X) *
      (1 - PowerSeries.C z * PowerSeries.X) =
      (1 - PowerSeries.C (z + z⁻¹) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℂ) := by
    have hc : PowerSeries.C z⁻¹ * PowerSeries.C z = (1 : PowerSeries ℂ) := by
      rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    rw [map_add]
    linear_combination PowerSeries.X ^ 2 * hc
  have hr : (1 - PowerSeries.C (β * z⁻¹) * PowerSeries.X) *
      (1 - PowerSeries.C (β * z) * PowerSeries.X) =
      (1 - PowerSeries.C (β * (z + z⁻¹)) * PowerSeries.X +
        PowerSeries.C (β ^ 2) * PowerSeries.X ^ 2 : PowerSeries ℂ) := by
    have hc : PowerSeries.C (β * z⁻¹) * PowerSeries.C (β * z) =
        (PowerSeries.C (β ^ 2) : PowerSeries ℂ) := by
      rw [← map_mul]
      congr 1
      field_simp
    rw [mul_add, map_add]
    linear_combination PowerSeries.X ^ 2 * hc
  have hG : (1 - PowerSeries.C (z + z⁻¹) * PowerSeries.X + PowerSeries.X ^ 2) * G =
      (1 - PowerSeries.C (β * (z + z⁻¹)) * PowerSeries.X +
        PowerSeries.C (β ^ 2) * PowerSeries.X ^ 2) * PowerSeries.rescale q G := by
    rw [← hl, ← hr]
    calc
      _ = ((1 - PowerSeries.C z⁻¹ * PowerSeries.X) * F z⁻¹) *
          ((1 - PowerSeries.C z * PowerSeries.X) * F z) := by dsimp only [G]; ring_nf
      _ = ((1 - PowerSeries.C (β * z⁻¹) * PowerSeries.X) * PowerSeries.rescale q (F z⁻¹)) *
          ((1 - PowerSeries.C (β * z) * PowerSeries.X) * PowerSeries.rescale q (F z)) := by
        rw [hF, hF]
      _ = _ := by dsimp only [G]; rw [(PowerSeries.rescale q).map_mul]; ring_nf
  have he := congrArg (PowerSeries.coeff (n + 2)) hG
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_rescale, hC] at he
  linear_combination -he

/-- The continuous q-Hermite recurrence. Andrews–Askey–Roy,
*Special Functions*, §10.11 (synopsis AAR-10.11.1). -/
theorem continuousQHermiteLaurent_recurrence {q : ℂ} (hq : ‖q‖ < 1)
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z + z⁻¹) * continuousQHermiteLaurent q (n + 1) z =
      continuousQHermiteLaurent q (n + 2) z +
        (1 - q ^ (n + 1)) * continuousQHermiteLaurent q n z := by
  have hr := qGegenbauer_recurrence hq 0 n hz
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, one_mul] at hr
  have hp (k : ℕ) : qPochhammer q q (k + 1) =
      qPochhammer q q k * (1 - q ^ (k + 1)) := by
    rw [qPochhammer_succ, pow_succ']
  have he := congrArg (fun w : ℂ => qPochhammer q q (n + 1) * w) hr
  simp only [continuousQHermiteLaurent, hp] at he ⊢
  linear_combination he

end DLMF.OrthogonalPolynomials
