/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Basic.Solutions
public import DLMF.Painleve.Rational
public import DLMF.Painleve.Basic.Equations
import DLMF.Painleve.Basic.Transformations
import Mathlib.Analysis.Complex.Polynomial.Basic
import DLMF.Painleve.RationalPII

/-!
# Rational solutions of the Painlevé equations (DLMF §32.8)

Rational solutions of `PII`–`PVI` in the DLMF normalization (`DLMF.Painleve.Basic`): the
Yablonskii–Vorob'ev polynomials and the rational solutions of `PII`, special rational
solutions of `PIII`–`PVI`, and the classification of rational solutions. The explicit
solutions DLMF 32.8.1–32.8.4 and the polynomials of DLMF 32.8.7 live in
`DLMF.Painleve.RationalPII`; the rational forms for `PIII`–`PV` are proved in
`DLMF.Painleve.RationalForms`.

## Main results

* `yablonskiiVorobievQ_recurrence`, `rationalPainleveII_isPainleveIIOn`,
  `rationalPainleveII_isPainleveIIOn_int`: the Yablonskii–Vorob'ev recurrence and the rational
  solutions DLMF 32.8.5–32.8.6.
* `hasSum_yablonskiiVorobievP`, `yablonskiiVorobievTau_isPainleveIIOn'`: the generating
  function DLMF 32.8.8 and the Wronskian form DLMF 32.8.9–32.8.10.
* `painleveIII_rational_const`, `painleveIII_rational_linear`, `painleveIII_rational_mobius`,
  `painleveIII_exists_rational_iff`: `PIII` (DLMF 32.8.11–32.8.14).
* `painleveIV_rational_inv`, `painleveIV_rational_neg_inv`, `painleveIV_rational_neg_two_mul`,
  `painleveIV_rational_neg_two_thirds_mul`, `painleveIV_exists_rational_iff`: `PIV`
  (DLMF 32.8.16–32.8.18, 32.8.22–32.8.23).
* `painleveV_rational_linear`, `painleveV_rational_mobius`, `painleveV_rational_mobius'`,
  `painleveV_exists_rational_iff`: `PV` (DLMF 32.8.24–32.8.26 and §32.8(v)).

* `painleveVI_rational_linear`, `painleveVI_rational_sq`, `painleveVI_rational_inv`,
  `painleveVI_rational_inv_sq`, `painleveVI_rational_mobius`, `painleveVI_exists_rational`:
  `PVI` (DLMF 32.8.28–32.8.33).

## Implementation notes

The rational solutions of `PII` are bridged to the Beals–Wong construction of
`DLMF.Painleve.Rational` (`rationalPIIPair`), whose `PII(c)` is DLMF's `PII` with `α = -c`.
The general statements 32.8.5–32.8.6 (exactness of the recurrence, monicity, the rational
solutions for every `n`) rest on a bilinear invariant: `Q_n` and `Q_{n+1}` are monic with
simple zeros and satisfy the Hirota equations `D_z²(Q_{n+1}·Q_n) = 0` and
`(D_z³ - zD_z)(Q_n·Q_{n+1}) = (n+1)Q_nQ_{n+1}` (`yablonskiiVorobievQ_bilinear` in
`DLMF.Painleve.RationalPII`); divisibility

follows by checking the numerator at the simple zeros of `Q_n`. The special rational solutions
of `PIII`–`PVI` hold on every open set avoiding the singular points.
-/

public noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace DLMF.Painleve

local macro "poly_derivative_simp" : tactic =>
  `(tactic| (simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, derivative_one, derivative_zero, derivative_neg, map_natCast,
      mul_one, zero_mul, mul_zero, add_zero, zero_add, sub_zero]) <;>
    first | (norm_num; done) | (norm_num; ring) | ring)

/-! ## General statements on the Yablonskii–Vorob'ev polynomials (32.8.5–32.8.10) -/

/-- DLMF 32.8.6: the division in the recurrence is exact, `Q_{n+1}Q_{n-1} = zQ_n² + 4(Q_n')² -
4Q_nQ_n''` for `n ≥ 1` (here with `n + 1` in place of `n`), and every `Q_n` is monic.
Proved from the bilinear invariant `yablonskiiVorobievQ_bilinear`. -/
@[dlmf 32.8.E6]
theorem yablonskiiVorobievQ_recurrence (n : ℕ) :
    yablonskiiVorobievQ (n + 2) * yablonskiiVorobievQ n =
        X * yablonskiiVorobievQ (n + 1) ^ 2 +
          C 4 * (derivative (yablonskiiVorobievQ (n + 1))) ^ 2 -
          C 4 * yablonskiiVorobievQ (n + 1) *
            derivative (derivative (yablonskiiVorobievQ (n + 1))) ∧
      (yablonskiiVorobievQ (n + 2)).Monic := by
  obtain ⟨hv, hu, hsv, hsu, hD, hE⟩ := yablonskiiVorobievQ_bilinear n
  obtain ⟨h1, hm, -⟩ := yablonskiiVorobiev_invariant_step hv hu hsv hsu hD hE
  have hQ : yablonskiiVorobievQ (n + 2) = (X * yablonskiiVorobievQ (n + 1) ^ 2 +
      C 4 * (derivative (yablonskiiVorobievQ (n + 1))) ^ 2 -
      C 4 * yablonskiiVorobievQ (n + 1) *
        derivative (derivative (yablonskiiVorobievQ (n + 1)))) / yablonskiiVorobievQ n := by
    rw [yablonskiiVorobievQ]
  rw [hQ]
  exact ⟨h1, hm⟩

/-- DLMF 32.8.5: for `n ≥ 1`, `w(z; n) = d/dz ln(Q_{n-1}(z)/Q_n(z))` solves `PII` with `α = n`
on the set where `Q_{n-1}Q_n ≠ 0` (the logarithmic derivative is taken as
`Q_{n-1}'/Q_{n-1} - Q_n'/Q_n`, so no branch of `ln` enters). Proved for `n ≤ 4` in the explicit
forms `painleveII_rational_one` … `painleveII_rational_four`. -/
@[dlmf 32.8.E5]
theorem rationalPainleveII_isPainleveIIOn (n : ℕ) (hn : 1 ≤ n) :
    IsPainleveIIOn (n : ℂ) (rationalPainleveII n)
      {z | (yablonskiiVorobievQ (n - 1)).eval z ≠ 0 ∧ (yablonskiiVorobievQ n).eval z ≠ 0} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, -, hD, hE⟩ := yablonskiiVorobievQ_bilinear m
  set v := yablonskiiVorobievQ m
  set u := yablonskiiVorobievQ (m + 1)
  have h := isPainleveIIOn_logDeriv_sub_of_identity (α := (m : ℂ) + 1) (A := v) (B := u) rfl
      rfl rfl rfl rfl
    rfl (by
      linear_combination (-3 * v * derivative v * u ^ 2 + 3 * u * derivative u * v ^ 2) * hD +
        (u ^ 2 * v ^ 2) * hE)
  have hm : m + 1 - 1 = m := by omega
  rw [hm]
  push_cast
  convert h using 2 with z
  have h1 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := by omega
  rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
  simp only [rationalPainleveII, h1, h2, ite_true, hm, v, u]

/-- DLMF 32.8.5 for every integer `n`, including the seed `n = 0` and, for `n < 0`, the
symmetric solutions `w(z; n) = -w(z; -n)`. Proved from `rationalPainleveII_isPainleveIIOn`. -/
@[dlmf 32.8.E5]
theorem rationalPainleveII_isPainleveIIOn_int (n : ℤ) :
    IsPainleveIIOn (n : ℂ) (rationalPainleveII n)
      {z | (yablonskiiVorobievQ (n.natAbs - 1)).eval z ≠ 0 ∧
        (yablonskiiVorobievQ n.natAbs).eval z ≠ 0} := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have h := isPainleveIIOn_neg (rationalPainleveII_isPainleveIIOn (m + 1) (by omega))
    have habs : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    rw [habs]
    convert h using 1
    · push_cast; ring
    · funext z
      have h1 : ¬ (0 : ℤ) < -((m : ℤ) + 1) := by omega
      have h2 : -((m : ℤ) + 1) ≠ 0 := by omega
      have h3 : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
      have h4 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
      have h5 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := by omega
      simp only [rationalPainleveII, h1, h2, h3, h4, h5, ite_false, ite_true]
  · have he : rationalPainleveII 0 = fun _ => 0 := by
      funext z; simp [rationalPainleveII]
    rw [he]
    refine ⟨fun _ _ => differentiableAt_const _, fun z _ => ?_⟩
    simpa [painleveIIRhs] using hasDerivAt_const z (0 : ℂ)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    simpa using rationalPainleveII_isPainleveIIOn m (by omega)

open Nat in
/-- DLMF 32.8.8: the generating function `∑_{m ≥ 0} p_m(z) λ^m = exp(zλ - (4/3)λ³)`, for all
complex `z` and `λ`. -/
@[dlmf 32.8.E8]
theorem hasSum_yablonskiiVorobievP (z l : ℂ) :
    HasSum (fun m : ℕ => (yablonskiiVorobievP m).eval z * l ^ m)
      (Complex.exp (z * l - 4 / 3 * l ^ 3)) := by
  set a : ℕ → ℂ := fun k => if 3 ∣ k then (-4 / 3 * l ^ 3) ^ (k / 3) / ((k / 3)! : ℂ) else 0
    with ha_def
  set b : ℕ → ℂ := fun k => (z * l) ^ k / (k ! : ℂ) with hb_def
  have hinj : Function.Injective (fun j : ℕ => 3 * j) := fun i j h => by simpa using h
  have hcomp : a ∘ (fun j => 3 * j) = fun j => (-4 / 3 * l ^ 3) ^ j / (j ! : ℂ) := by
    funext j; simp [a]
  have hzero : ∀ k ∉ Set.range (fun j : ℕ => 3 * j), a k = 0 := by
    intro k hk
    simp only [a, ite_eq_right_iff]
    intro h; exact absurd ⟨k / 3, Nat.mul_div_cancel' h⟩ hk
  have ha : HasSum a (Complex.exp (-4 / 3 * l ^ 3)) := by
    rw [← hinj.hasSum_iff hzero, hcomp, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hna : Summable fun k => ‖a k‖ := by
    rw [← hinj.summable_iff (f := fun k => ‖a k‖) (fun k hk => by simp [hzero k hk])]
    have := NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) (-4 / 3 * l ^ 3)
    convert this using 2 with j
    simp [a]
  have hb : HasSum b (Complex.exp (z * l)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hnb : Summable fun k => ‖b k‖ := NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) _
  have H := hasSum_sum_range_mul_of_summable_norm hna hnb
  rw [ha.tsum_eq, hb.tsum_eq, ← Complex.exp_add] at H
  convert H using 1
  · funext m
    have hfil : (Finset.range (m + 1)).filter (fun k => 3 ∣ k) =
        (Finset.range (m / 3 + 1)).image (3 * ·) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, j, rfl⟩; exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, dvd_mul_right 3 j⟩
    have e1 : ∑ k ∈ Finset.range (m + 1), a k * b (m - k) =
        ∑ k ∈ Finset.range (m + 1), if 3 ∣ k then
          (-4 / 3 * l ^ 3) ^ (k / 3) / ((k / 3)! : ℂ) * b (m - k) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [a]; split_ifs <;> simp
    rw [e1, ← Finset.sum_filter, hfil, Finset.sum_image (fun i _ j _ h => hinj h)]
    simp only [yablonskiiVorobievP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : 3 * j ≤ m := by simp at hj; omega
    rw [Nat.mul_div_cancel_left j (by norm_num : 0 < 3)]
    have hl : l ^ m = (l ^ 3) ^ j * l ^ (m - 3 * j) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    simp only [b, hl, mul_pow]
    field_simp
  · congr 1; ring

/-- DLMF 32.8.9–32.8.10 for every `n ≥ 1`: the Wronskians `τ_n` of `p₁, p₃, …, p_{2n-1}` give
`w(z; n) = d/dz ln(τ_{n-1}(z)/τ_n(z))`, a solution of `PII` with `α = n` where `τ_{n-1}τ_n ≠ 0`.
At `n = 1`, `τ₀ = 1` and `τ₁ = z`, so `w = -1/z`. (In fact `τ_n` is a nonzero constant multiple of
`Q_n`.) -/
@[dlmf 32.8.E9]
theorem yablonskiiVorobievTau_isPainleveIIOn' (n : ℕ) (hn : 1 ≤ n) :
    IsPainleveIIOn (n : ℂ)
      (fun z => (derivative (yablonskiiVorobievTau (n - 1))).eval z /
          (yablonskiiVorobievTau (n - 1)).eval z -
        (derivative (yablonskiiVorobievTau n)).eval z / (yablonskiiVorobievTau n).eval z)
      {z | (yablonskiiVorobievTau (n - 1)).eval z ≠ 0 ∧ (yablonskiiVorobievTau n).eval z ≠ 0} := by
  sorry

/-- DLMF 32.8.9–32.8.10 for `n ≥ 2`: the case `n ≥ 2` of `yablonskiiVorobievTau_isPainleveIIOn'`,
which also covers `n = 1`. -/
@[dlmf 32.8.E9]
theorem yablonskiiVorobievTau_isPainleveIIOn (n : ℕ) (hn : 2 ≤ n) :
    IsPainleveIIOn (n : ℂ)
      (fun z => (derivative (yablonskiiVorobievTau (n - 1))).eval z /
          (yablonskiiVorobievTau (n - 1)).eval z -
        (derivative (yablonskiiVorobievTau n)).eval z / (yablonskiiVorobievTau n).eval z)
      {z | (yablonskiiVorobievTau (n - 1)).eval z ≠ 0 ∧ (yablonskiiVorobievTau n).eval z ≠ 0} :=
  yablonskiiVorobievTau_isPainleveIIOn' n (by omega)

/-! ## Special rational solutions of `PIII` (32.8.11–32.8.15) -/

/-- DLMF 32.8.11: the constant `w = κ` solves `PIII` with parameters `(μ, -μκ², λ, -λκ⁴)` on
every open set avoiding `z = 0`, for `κ ≠ 0` (`PIII` divides by `w`). -/
@[dlmf 32.8.E11]
theorem painleveIII_rational_const {μ κ l : ℂ} {U : Set ℂ} (hU : IsOpen U) (hκ : κ ≠ 0)
    (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIIIOn μ (-μ * κ ^ 2) l (-l * κ ^ 4) (fun _ => κ) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun _ => 0)
    (fun z _ => hasDerivAt_const z κ) (fun z hz => ?_), h0, fun _ _ => hκ⟩
  have hz' := h0 z hz
  convert hasDerivAt_const z (0 : ℂ) using 1
  simp only [painleveIIIRhs]
  field_simp
  ring

/-- DLMF 32.8.12: `w = κz` solves `PIII` with parameters `(0, -μ, 0, μκ)` on every open set
avoiding `z = 0`, for `κ ≠ 0`. -/
@[dlmf 32.8.E12]
theorem painleveIII_rational_linear {μ κ : ℂ} {U : Set ℂ} (hU : IsOpen U) (hκ : κ ≠ 0)
    (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIIIOn 0 (-μ) 0 (μ * κ) (fun z => κ * z) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun _ => κ)
    (fun z _ => by simpa using (hasDerivAt_id z).const_mul κ) (fun z hz => ?_), h0,
    fun z hz => mul_ne_zero hκ (h0 z hz)⟩
  have hz' := h0 z hz
  convert hasDerivAt_const z κ using 1
  simp only [painleveIIIRhs]
  field_simp
  ring

/-- DLMF 32.8.13: `w = (z + κ)/(z + κ + 1)` solves `PIII` with parameters
`(2κ + 3, -2κ + 1, 1, -1)` on every open set avoiding `z = 0`, `z = -κ` and `z = -κ - 1`. -/
@[dlmf 32.8.E13]
theorem painleveIII_rational_mobius {κ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z + κ ≠ 0) (h2 : ∀ z ∈ U, z + κ + 1 ≠ 0) :
    IsPainleveIIIOn (2 * κ + 3) (-2 * κ + 1) 1 (-1) (fun z => (z + κ) / (z + κ + 1)) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => 1 / (z + κ + 1) ^ 2)
    (fun z hz => ?_) (fun z hz => ?_), h0, fun z hz => div_ne_zero (h1 z hz) (h2 z hz)⟩
  · have h := ((hasDerivAt_id z).add_const κ).div (((hasDerivAt_id z).add_const κ).add_const 1)
      (h2 z hz)
    refine h.congr_deriv ?_
    have := h2 z hz
    simp only [id_eq]
    field_simp
    ring
  · have h := (hasDerivAt_const z (1 : ℂ)).div
      ((((hasDerivAt_id z).add_const κ).add_const 1).pow 2) (pow_ne_zero 2 (h2 z hz))
    refine h.congr_deriv ?_
    have := h2 z hz; have := h1 z hz; have := h0 z hz
    simp only [painleveIIIRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.14: with `γ = 1`, `δ = -1` (the normalization of §32.2(ii) when `γδ ≠ 0`),
`PIII` has a rational solution (on some nonempty open set) iff `α + β = 4n` or `α - β = 4n` for
some `n ∈ ℤ`. -/
@[dlmf 32.8.E14]
theorem painleveIII_exists_rational_iff (α β : ℂ) :
    (∃ (w : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ IsRationalOn w U ∧
        IsPainleveIIIOn α β 1 (-1) w U) ↔
      ∃ n : ℤ, α + β = 4 * n ∨ α - β = 4 * n := by
  sorry

/-! ## Special rational solutions of `PIV` (32.8.16–32.8.23) -/

/-- DLMF 32.8.16: `w₁ = 1/z` solves `PIV` with `(α, β) = (2, -2)` for `z ≠ 0`. -/
@[dlmf 32.8.E16]
theorem painleveIV_rational_inv {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIVOn 2 (-2) (fun z => 1 / z) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => -1 / z ^ 2) (fun z hz => ?_)
    (fun z hz => ?_), fun z hz => one_div_ne_zero (h0 z hz)⟩
  · have := h0 z hz
    exact ((hasDerivAt_inv this).congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => one_div y)
  · have := h0 z hz
    refine ((hasDerivAt_const z (-1 : ℂ)).div ((hasDerivAt_id z).pow 2)
      (pow_ne_zero 2 this)).congr_deriv ?_
    simp only [painleveIVRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.16: `w₁ = -1/z` solves `PIV` with `(α, β) = (-2, -2)` for `z ≠ 0`. -/
@[dlmf 32.8.E16]
theorem painleveIV_rational_neg_inv {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIVOn (-2) (-2) (fun z => -1 / z) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => 1 / z ^ 2) (fun z hz => ?_)
    (fun z hz => ?_), fun z hz => div_ne_zero (neg_ne_zero.mpr one_ne_zero) (h0 z hz)⟩
  · have := h0 z hz
    exact ((hasDerivAt_inv this).neg.congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [neg_div])
  · have := h0 z hz
    refine ((hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_id z).pow 2)
      (pow_ne_zero 2 this)).congr_deriv ?_
    simp only [painleveIVRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- A linear function `w = cz` solves `PIV` with `α = 0` and `β = -2c²(1 + c)(2 + 3c)/…`;
we only need the two cases of DLMF 32.8.17–32.8.18. -/
private lemma isPainleveIVOn_const_mul {c α β : ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : c ≠ 0)
    (h0 : ∀ z ∈ U, z ≠ 0)
    (H : ∀ z : ℂ, z ≠ 0 → (0 : ℂ) = painleveIVRhs α β z (c * z) c) :
    IsPainleveIVOn α β (fun z => c * z) U :=
  ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun _ => c)
    (fun z _ => by simpa using (hasDerivAt_id z).const_mul c)
    (fun z hz => (H z (h0 z hz)) ▸ hasDerivAt_const z c),
    fun z hz => mul_ne_zero hc (h0 z hz)⟩

/-- DLMF 32.8.17: `w₂ = -2z` solves `PIV` with `(α, β) = (0, -2)` for `z ≠ 0`. -/
@[dlmf 32.8.E17]
theorem painleveIV_rational_neg_two_mul {U : Set ℂ} (hU : IsOpen U) (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIVOn 0 (-2) (fun z => -2 * z) U :=
  isPainleveIVOn_const_mul hU (by norm_num) h0 fun z hz => by
    simp only [painleveIVRhs]; field_simp; ring

/-- DLMF 32.8.18: `w₃ = -(2/3)z` solves `PIV` with `(α, β) = (0, -2/9)` for `z ≠ 0`. -/
@[dlmf 32.8.E18]
theorem painleveIV_rational_neg_two_thirds_mul {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) :
    IsPainleveIVOn 0 (-2 / 9) (fun z => -2 / 3 * z) U :=
  isPainleveIVOn_const_mul hU (by norm_num) h0 fun z hz => by
    simp only [painleveIVRhs]; field_simp; ring

/-- DLMF 32.8.22–32.8.23: `PIV` has a rational solution iff `α = m`, `β = -2(1 + 2n - m)²` or
`α = m`, `β = -2(1/3 + 2n - m)²`, with `m, n ∈ ℤ`. -/
@[dlmf 32.8.E22, dlmf 32.8.E23]
theorem painleveIV_exists_rational_iff (α β : ℂ) :
    (∃ (w : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ IsRationalOn w U ∧
        IsPainleveIVOn α β w U) ↔
      ∃ m n : ℤ, α = m ∧ (β = -2 * (1 + 2 * n - m) ^ 2 ∨ β = -2 * (1 / 3 + 2 * n - m) ^ 2) := by
  sorry

/-! ## Special rational solutions of `PV` (32.8.24–32.8.27) -/

/-- DLMF 32.8.24: `w = κz + μ` solves `PV` with parameters `(1/2, -μ²/2, κ(2 - μ), -κ²/2)` on
every open set avoiding `z = 0` and the points where `w ∈ {0, 1}`. -/
@[dlmf 32.8.E24]
theorem painleveV_rational_linear {κ μ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, κ * z + μ ≠ 0) (h2 : ∀ z ∈ U, κ * z + μ ≠ 1) :
    IsPainleveVOn (1 / 2) (-μ ^ 2 / 2) (κ * (2 - μ)) (-κ ^ 2 / 2) (fun z => κ * z + μ) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun _ => κ)
    (fun z _ => by simpa using ((hasDerivAt_id z).const_mul κ).add_const μ)
    (fun z hz => ?_), h0, h1, h2⟩
  have hz' := h0 z hz; have hw := h1 z hz; have hw1 := sub_ne_zero.mpr (h2 z hz)
  convert hasDerivAt_const z κ using 1
  simp only [painleveVRhs]
  field_simp
  ring

/-- DLMF 32.8.25: `w = κ/(z + κ)` solves `PV` with parameters `(1/2, κ²μ, 2κμ, μ)` on every open
set avoiding `z = 0`, `z = -κ` and `z = 0` of `w - 1` (i.e. `z ≠ 0` again), for `κ ≠ 0`. -/
@[dlmf 32.8.E25]
theorem painleveV_rational_mobius {κ μ : ℂ} {U : Set ℂ} (hU : IsOpen U) (hκ : κ ≠ 0)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z + κ ≠ 0) :
    IsPainleveVOn (1 / 2) (κ ^ 2 * μ) (2 * κ * μ) μ (fun z => κ / (z + κ)) U := by
  have hw1 : ∀ z ∈ U, κ / (z + κ) ≠ 1 := by
    intro z hz h
    rw [div_eq_one_iff_eq (h1 z hz)] at h
    exact h0 z hz (by linear_combination -h)
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => -κ / (z + κ) ^ 2)
    (fun z hz => ?_) (fun z hz => ?_), h0, fun z hz => div_ne_zero hκ (h1 z hz), hw1⟩
  · refine ((hasDerivAt_const z κ).div ((hasDerivAt_id z).add_const κ) (h1 z hz)).congr_deriv ?_
    have := h1 z hz
    simp only [id_eq]
    field_simp
    ring
  · refine ((hasDerivAt_const z (-κ)).div (((hasDerivAt_id z).add_const κ).pow 2)
      (pow_ne_zero 2 (h1 z hz))).congr_deriv ?_
    have := h1 z hz; have hz' := h0 z hz
    have h3 : κ - (z + κ) ≠ 0 := by
      rw [show κ - (z + κ) = -z by ring]; exact neg_ne_zero.mpr hz'
    simp only [painleveVRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.26: `w = (κ + z)/(κ - z)` solves `PV` with parameters `(1/8, -1/8, -κμ, μ)` on
every open set avoiding `z = 0`, `z = κ` and `z = -κ`. -/
@[dlmf 32.8.E26]
theorem painleveV_rational_mobius' {κ μ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, κ - z ≠ 0) (h2 : ∀ z ∈ U, κ + z ≠ 0) :
    IsPainleveVOn (1 / 8) (-1 / 8) (-κ * μ) μ (fun z => (κ + z) / (κ - z)) U := by
  have hw1 : ∀ z ∈ U, (κ + z) / (κ - z) ≠ 1 := by
    intro z hz h
    rw [div_eq_one_iff_eq (h1 z hz)] at h
    exact h0 z hz (by linear_combination h / 2)
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => 2 * κ / (κ - z) ^ 2)
    (fun z hz => ?_) (fun z hz => ?_), h0, fun z hz => div_ne_zero (h2 z hz) (h1 z hz), hw1⟩
  · refine (((hasDerivAt_id z).const_add κ).div ((hasDerivAt_id z).const_sub κ)
      (h1 z hz)).congr_deriv ?_
    have := h1 z hz
    simp only [id_eq]
    field_simp
    ring
  · refine ((hasDerivAt_const z (2 * κ)).div (((hasDerivAt_id z).const_sub κ).pow 2)
      (pow_ne_zero 2 (h1 z hz))).congr_deriv ?_
    have := h1 z hz; have hz' := h0 z hz; have := h2 z hz
    have h3 : κ + z - (κ - z) ≠ 0 := by
      rw [show κ + z - (κ - z) = 2 * z by ring]; exact mul_ne_zero two_ne_zero hz'
    simp only [painleveVRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF §32.8(v), conditions (a)–(e): with `δ = -1/2` (the normalization of §32.2(ii) when
`δ ≠ 0`), `PV` has a rational solution iff, for some `m, n ∈ ℤ` and `ε = ±1`, one of
(a) `α = (m + εγ)²/2`, `β = -n²/2`, `n > 0`, `m + n` odd, and `α ≠ 0` when `|m| < n`;
(b) `α = n²/2`, `β = -(m + εγ)²/2`, `n > 0`, `m + n` odd, and `β ≠ 0` when `|m| < n`;
(c) `α = a²/2`, `β = -(a + n)²/2`, `γ = m`, `m + n` even (some `a ∈ ℂ`);
(d) `α = (b + n)²/2`, `β = -b²/2`, `γ = m`, `m + n` even (some `b ∈ ℂ`);
(e) `α = (2m + 1)²/8`, `β = -(2n + 1)²/8`, `γ ∉ ℤ`. -/
@[dlmf 32.8.v]
theorem painleveV_exists_rational_iff (α β γ : ℂ) :
    (∃ (w : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ IsRationalOn w U ∧
        IsPainleveVOn α β γ (-1 / 2) w U) ↔
      ∃ (m n : ℤ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
        ((α = (m + ε * γ) ^ 2 / 2 ∧ β = -(n : ℂ) ^ 2 / 2 ∧ 0 < n ∧ Odd (m + n) ∧
            (|m| < n → α ≠ 0)) ∨
          (α = (n : ℂ) ^ 2 / 2 ∧ β = -(m + ε * γ) ^ 2 / 2 ∧ 0 < n ∧ Odd (m + n) ∧
            (|m| < n → β ≠ 0)) ∨
          (∃ a : ℂ, α = a ^ 2 / 2 ∧ β = -(a + n) ^ 2 / 2 ∧ γ = m ∧ Even (m + n)) ∨
          (∃ b : ℂ, α = (b + n) ^ 2 / 2 ∧ β = -b ^ 2 / 2 ∧ γ = m ∧ Even (m + n)) ∨
          (α = (2 * m + 1) ^ 2 / 8 ∧ β = -(2 * n + 1) ^ 2 / 8 ∧ ∀ k : ℤ, γ ≠ k)) := by
  sorry

/-! ## Special rational solutions of `PVI` (32.8.28–32.8.33) -/

/-- DLMF 32.8.28: `w = κz` solves `PVI` with parameters `(μ, -μκ², 1/2, 1/2 - μ(κ - 1)²)` on
every open set avoiding `z ∈ {0, 1}` and the points where `κz ∈ {0, 1, z}`. -/
@[dlmf 32.8.E28]
theorem painleveVI_rational_linear {κ μ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hκ : κ ≠ 0) (hκ1 : κ ≠ 1)
    (hw1 : ∀ z ∈ U, κ * z ≠ 1) :
    IsPainleveVIOn μ (-μ * κ ^ 2) (1 / 2) (1 / 2 - μ * (κ - 1) ^ 2) (fun z => κ * z) U := by
  have hwz : ∀ z ∈ U, κ * z ≠ z := fun z hz h =>
    hκ1 (mul_right_cancel₀ (h0 z hz) (by rw [h, one_mul]))
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun _ => κ)
    (fun z _ => by simpa using (hasDerivAt_id z).const_mul κ) (fun z hz => ?_), h0, h1,
    fun z hz => mul_ne_zero hκ (h0 z hz), hw1, hwz⟩
  have hz' := h0 z hz; have hz1 := sub_ne_zero.mpr (h1 z hz)
  have ha := sub_ne_zero.mpr (hw1 z hz); have hb := sub_ne_zero.mpr (hwz z hz)
  have hk1 := sub_ne_zero.mpr hκ1
  convert hasDerivAt_const z κ using 1
  simp only [painleveVIRhs]
  field_simp
  ring

/-- DLMF 32.8.29: `w = κz²` solves `PVI` with parameters `(0, 0, 2, 0)` on every open set
avoiding `z ∈ {0, 1}` and the points where `κz² ∈ {0, 1, z}`. -/
@[dlmf 32.8.E29]
theorem painleveVI_rational_sq {κ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hκ : κ ≠ 0)
    (hw1 : ∀ z ∈ U, κ * z ^ 2 ≠ 1) (hwz : ∀ z ∈ U, κ * z ^ 2 ≠ z) :
    IsPainleveVIOn 0 0 2 0 (fun z => κ * z ^ 2) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => 2 * κ * z)
    (fun z _ => ?_) (fun z hz => ?_), h0, h1,
    fun z hz => mul_ne_zero hκ (pow_ne_zero 2 (h0 z hz)), hw1, hwz⟩
  · exact ((hasDerivAt_pow 2 z).const_mul κ).congr_deriv (by push_cast; ring)
  · have hz' := h0 z hz; have hz1 := sub_ne_zero.mpr (h1 z hz)
    have ha := sub_ne_zero.mpr (hw1 z hz); have hb := sub_ne_zero.mpr (hwz z hz)
    have hc : κ * z - 1 ≠ 0 := fun h => hb (by linear_combination z * h)
    refine ((hasDerivAt_id z).const_mul (2 * κ)).congr_deriv ?_
    simp only [painleveVIRhs]
    field_simp
    ring

/-- DLMF 32.8.30: `w = κ/z` solves `PVI` with parameters `(0, 0, 1/2, -3/2)` on every open set
avoiding `z ∈ {0, 1}` and the points where `κ/z ∈ {0, 1, z}`. -/
@[dlmf 32.8.E30]
theorem painleveVI_rational_inv {κ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hκ : κ ≠ 0)
    (hw1 : ∀ z ∈ U, κ / z ≠ 1) (hwz : ∀ z ∈ U, κ / z ≠ z) :
    IsPainleveVIOn 0 0 (1 / 2) (-3 / 2) (fun z => κ / z) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => -κ / z ^ 2)
    (fun z hz => ?_) (fun z hz => ?_), h0, h1,
    fun z hz => div_ne_zero hκ (h0 z hz), hw1, hwz⟩
  · refine ((hasDerivAt_const z κ).div (hasDerivAt_id z) (h0 z hz)).congr_deriv ?_
    simp only [id_eq]; ring
  · have hz' := h0 z hz; have hz1 := sub_ne_zero.mpr (h1 z hz)
    have ha : κ - z ≠ 0 := by
      intro h; apply hw1 z hz; rw [sub_eq_zero.mp h, div_self hz']
    have hb : κ - z ^ 2 ≠ 0 := by
      intro h; apply hwz z hz; rw [sub_eq_zero.mp h]; field_simp
    refine ((hasDerivAt_const z (-κ)).div ((hasDerivAt_id z).pow 2)
      (pow_ne_zero 2 hz')).congr_deriv ?_
    simp only [painleveVIRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.31: `w = κ/z²` solves `PVI` with parameters `(0, 0, 2, -4)` on every open set
avoiding `z ∈ {0, 1}` and the points where `κ/z² ∈ {0, 1, z}`. -/
@[dlmf 32.8.E31]
theorem painleveVI_rational_inv_sq {κ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hκ : κ ≠ 0)
    (hw1 : ∀ z ∈ U, κ / z ^ 2 ≠ 1) (hwz : ∀ z ∈ U, κ / z ^ 2 ≠ z) :
    IsPainleveVIOn 0 0 2 (-4) (fun z => κ / z ^ 2) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => -2 * κ / z ^ 3)
    (fun z hz => ?_) (fun z hz => ?_), h0, h1,
    fun z hz => div_ne_zero hκ (pow_ne_zero 2 (h0 z hz)), hw1, hwz⟩
  · have hz' := h0 z hz
    refine ((hasDerivAt_const z κ).div ((hasDerivAt_id z).pow 2)
      (pow_ne_zero 2 hz')).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; field_simp; ring
  · have hz' := h0 z hz; have hz1 := sub_ne_zero.mpr (h1 z hz)
    have ha : κ - z ^ 2 ≠ 0 := by
      intro h; apply hw1 z hz; rw [sub_eq_zero.mp h, div_self (pow_ne_zero 2 hz')]
    have hb : κ - z ^ 3 ≠ 0 := by
      intro h; apply hwz z hz; rw [sub_eq_zero.mp h]; field_simp
    refine ((hasDerivAt_const z (-2 * κ)).div ((hasDerivAt_id z).pow 3)
      (pow_ne_zero 3 hz')).congr_deriv ?_
    simp only [painleveVIRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.32: `w = z/(κ + μz)` solves `PVI` with parameters
`((κ + μ)²/2, -1/2, (μ - 1)²/2, κ(2 - κ)/2)` on every open set avoiding `z ∈ {0, 1}`,
`κ + μz = 0` and the points where `w ∈ {1, z}`. -/
@[dlmf 32.8.E32]
theorem painleveVI_rational_mobius {κ μ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hd : ∀ z ∈ U, κ + μ * z ≠ 0)
    (hw1 : ∀ z ∈ U, z / (κ + μ * z) ≠ 1) (hwz : ∀ z ∈ U, z / (κ + μ * z) ≠ z) :
    IsPainleveVIOn ((κ + μ) ^ 2 / 2) (-1 / 2) ((μ - 1) ^ 2 / 2) (κ * (2 - κ) / 2)
      (fun z => z / (κ + μ * z)) U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU (v := fun z => κ / (κ + μ * z) ^ 2)
    (fun z hz => ?_) (fun z hz => ?_), h0, h1,
    fun z hz => div_ne_zero (h0 z hz) (hd z hz), hw1, hwz⟩
  · refine ((hasDerivAt_id z).div (((hasDerivAt_id z).const_mul μ).const_add κ)
      (hd z hz)).congr_deriv ?_
    have := hd z hz
    simp only [id_eq]; field_simp; ring
  · have hz' := h0 z hz; have hz1 := sub_ne_zero.mpr (h1 z hz); have hdz := hd z hz
    have ha : z - (κ + μ * z) ≠ 0 := by
      intro h; apply hw1 z hz; rw [div_eq_one_iff_eq hdz]; linear_combination h
    have hb : 1 - (κ + μ * z) ≠ 0 := by
      intro h; apply hwz z hz; rw [div_eq_iff hdz]; linear_combination z * h
    refine ((hasDerivAt_const z κ).div ((((hasDerivAt_id z).const_mul μ).const_add κ).pow 2)
      (pow_ne_zero 2 hdz)).congr_deriv ?_
    simp only [painleveVIRhs, id_eq, Pi.pow_apply]
    field_simp
    ring

/-- DLMF 32.8.33: `PVI` has rational solutions if `a + b + c + d = 2n + 1` for some `n ∈ ℤ`,
where `a² = 2α`, `b² = -2β`, `c² = 2γ`, `d² = 1 - 2δ` (independent choices of signs) and at
least one of `a, b, c, d` is an integer. -/
@[dlmf 32.8.E33]
theorem painleveVI_exists_rational {α β γ δ a b c d : ℂ} (ha : a ^ 2 = 2 * α)
    (hb : b ^ 2 = -2 * β) (hc : c ^ 2 = 2 * γ) (hd : d ^ 2 = 1 - 2 * δ) {n : ℤ}
    (hn : a + b + c + d = 2 * n + 1)
    (hint : ∃ k : ℤ, a = k ∨ b = k ∨ c = k ∨ d = k) :
    ∃ (w : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ IsRationalOn w U ∧
      IsPainleveVIOn α β γ δ w U := by
  sorry

end DLMF.Painleve
