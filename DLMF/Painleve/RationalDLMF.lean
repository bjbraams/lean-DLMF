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
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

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

The Wronskian form 32.8.9 is reduced to 32.8.5. The operator `Λ = z²/2 - 4∂(z∂ - 4∂³)`
(`yvLam`) maps `p_k` to `(k+1)(k+2)/2 · p_{k+2} + 8 p_{k-4}`. Summing its action over the columns
and, equivalently, over the rows of the Wronskian matrix (`sum_det_updateCol_yvLam`) gives
`(2n+1) 𝒲{p₁, …, p_{2n-3}, p_{2n+1}} = (z²/2) τ_n - 4 τ_n'`
(`yablonskiiVorobiev_column_identity`). With the Desnanot–Jacobi identity this yields the
Yablonskii–Vorob'ev recurrence for `τ_n` (`yablonskiiVorobievTau_rec`), so `τ_n` is a nonzero
constant multiple of `Q_n` (`yablonskiiVorobievTau_eq_C_mul`).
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

/-! ### The Wronskian form 32.8.9: the column identity and the Yablonskii–Vorob'ev recurrence -/

/-- The coefficients of `p_m`. -/
theorem yablonskiiVorobievP_coeff (m k : ℕ) :
    (yablonskiiVorobievP m).coeff k = if k ≤ m ∧ 3 ∣ m - k then
      (-4 / 3 : ℂ) ^ ((m - k) / 3) / ((((m - k) / 3).factorial : ℂ) * (k.factorial : ℂ))
      else 0 := by
  rw [yablonskiiVorobievP_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ((m - k) / 3)]
    · have e : m - 3 * ((m - k) / 3) = k := by omega
      simp only [e, ite_true]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      rw [ite_eq_right_iff]
      intro h'
      omega
    · intro hj
      simp only [Finset.mem_range] at hj
      omega
  · refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [ite_eq_right_iff]
    intro h'
    omega

/-- `p_{m+1}' = p_m`. -/
theorem yablonskiiVorobievP_derivative (m : ℕ) :
    derivative (yablonskiiVorobievP (m + 1)) = yablonskiiVorobievP m := by
  ext k
  rw [coeff_derivative, yablonskiiVorobievP_coeff, yablonskiiVorobievP_coeff]
  have e : m + 1 - (k + 1) = m - k := by omega
  rw [e]
  by_cases h : k ≤ m ∧ 3 ∣ m - k
  · have h' : k + 1 ≤ m + 1 ∧ 3 ∣ m - k := ⟨by omega, h.2⟩
    simp only [h, h', and_self, ite_true, Nat.factorial_succ]
    push_cast
    field_simp
  · have h' : ¬ (k + 1 ≤ m + 1 ∧ 3 ∣ m - k) := by omega
    simp only [h, h', ite_false, zero_mul]

/-- `p₀ = 1`. -/
theorem yablonskiiVorobievP_zero : yablonskiiVorobievP 0 = 1 := by
  ext k
  rw [yablonskiiVorobievP_coeff, coeff_one]
  rcases k with _ | k
  · simp
  · simp

/-- The constant term of `p_m`. -/
theorem yablonskiiVorobievP_coeff_zero (m : ℕ) :
    (yablonskiiVorobievP m).coeff 0 = if 3 ∣ m then
      (-4 / 3 : ℂ) ^ (m / 3) / ((m / 3).factorial : ℂ) else 0 := by
  rw [yablonskiiVorobievP_coeff]
  simp

/-- The constant terms satisfy the three-term recurrence. -/
theorem yablonskiiVorobievP_coeff_zero_rec (m : ℕ) :
    ((m : ℂ) + 3) * (yablonskiiVorobievP (m + 3)).coeff 0 +
      4 * (yablonskiiVorobievP m).coeff 0 = 0 := by
  rw [yablonskiiVorobievP_coeff_zero, yablonskiiVorobievP_coeff_zero]
  by_cases h : 3 ∣ m
  · obtain ⟨t, rfl⟩ := h
    have e : (3 * t + 3) / 3 = t + 1 := by omega
    have e' : 3 * t / 3 = t := by omega
    simp only [show 3 ∣ 3 * t + 3 from ⟨t + 1, by ring⟩, dvd_mul_right, ite_true, e, e',
      Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · have h' : ¬ 3 ∣ m + 3 := by omega
    simp [h, h']

/-- The three-term recurrence `(m + 3) p_{m+3} = z p_{m+2} - 4 p_m`. -/
theorem yablonskiiVorobievP_rec (m : ℕ) :
    C ((m : ℂ) + 3) * yablonskiiVorobievP (m + 3) =
      X * yablonskiiVorobievP (m + 2) - 4 * yablonskiiVorobievP m := by
  induction m with
  | zero =>
    ext k
    rcases k with _ | _ | _ | _ | k <;>
      simp [yablonskiiVorobievP_coeff, coeff_X_mul, coeff_C_mul, Nat.factorial] <;> norm_num
  | succ m ih =>
    rw [← sub_eq_zero]
    set E := C (((m + 1 : ℕ) : ℂ) + 3) * yablonskiiVorobievP (m + 1 + 3) -
      (X * yablonskiiVorobievP (m + 1 + 2) - 4 * yablonskiiVorobievP (m + 1))
    have hd : derivative E = 0 := by
      have h4 : derivative (4 : ℂ[X]) = 0 := derivative_ofNat 4
      simp only [E, derivative_sub, derivative_mul, derivative_C, derivative_X, h4,
        yablonskiiVorobievP_derivative, zero_mul, zero_add, one_mul]
      have hc : C (((m + 1 : ℕ) : ℂ) + 3) = C ((m : ℂ) + 3) + 1 := by
        rw [← C_1, ← C_add]; congr 1; push_cast; ring
      rw [hc]
      linear_combination ih
    rw [eq_C_of_derivative_eq_zero hd]
    have h0 := yablonskiiVorobievP_coeff_zero_rec (m + 1)
    simp only [E, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_ofNat_mul]
    push_cast at h0 ⊢
    rw [← C_0]
    congr 1
    linear_combination h0

/-- The recurrence with polynomial coefficients. -/
theorem yablonskiiVorobievP_rec' (m : ℕ) :
    ((m : ℂ[X]) + 3) * yablonskiiVorobievP (m + 3) =
      X * yablonskiiVorobievP (m + 2) - 4 * yablonskiiVorobievP m := by
  rw [← yablonskiiVorobievP_rec, map_add, map_natCast, map_ofNat]

/-- `p₁ = z`. -/
theorem yablonskiiVorobievP_one : yablonskiiVorobievP 1 = X := by
  ext k
  rcases k with _ | _ | k <;> simp [yablonskiiVorobievP_coeff, coeff_X]

/-- `p₂ = z²/2`. -/
theorem yablonskiiVorobievP_two : yablonskiiVorobievP 2 = C (1 / 2) * X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k <;>
    simp [yablonskiiVorobievP_coeff, coeff_C_mul, Nat.factorial]

/-- `2 · (1/2) = 1` in `ℂ[X]`. -/
theorem two_mul_C_half_polynomial : (2 : ℂ[X]) * C (1 / 2) = 1 := by
  rw [← C_ofNat, ← C_mul]; norm_num

/-- The operator `Λ g = (z²/2) g - 4 g' - 4 z g'' + 16 g⁗`. -/
def yvLam (g : ℂ[X]) : ℂ[X] :=
  C (1 / 2) * (g * X * X) - C 4 * derivative g - C 4 * (derivative^[2] g * X) +
    C 16 * derivative^[4] g

/-- `p_{m+k}^{(k)} = p_m`. -/
theorem iterate_derivative_yablonskiiVorobievP (m k : ℕ) :
    derivative^[k] (yablonskiiVorobievP (m + k)) = yablonskiiVorobievP m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← add_assoc, yablonskiiVorobievP_derivative, ih]

/-- `p_m^{(k)} = 0` for `k > m`. -/
theorem iterate_derivative_yablonskiiVorobievP_eq_zero {m k : ℕ} (h : m < k) :
    derivative^[k] (yablonskiiVorobievP m) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 + m := ⟨k - m - 1, by omega⟩
  have h0 := iterate_derivative_yablonskiiVorobievP 0 m
  rw [zero_add] at h0
  rw [Function.iterate_add_apply, h0, Function.iterate_succ_apply,
    yablonskiiVorobievP_zero, derivative_one, iterate_map_zero]

/-- `Λ p_{m+4} = (m+5)(m+6)/2 · p_{m+6} + 8 p_m`. -/
theorem yvLam_yablonskiiVorobievP_add_four (m : ℕ) :
    yvLam (yablonskiiVorobievP (m + 4)) =
      C (1 / 2) * (((m : ℂ[X]) + 5) * ((m : ℂ[X]) + 6)) * yablonskiiVorobievP (m + 6) +
        8 * yablonskiiVorobievP m := by
  have h1 := iterate_derivative_yablonskiiVorobievP (m + 3) 1
  have h2 := iterate_derivative_yablonskiiVorobievP (m + 2) 2
  have h4 := iterate_derivative_yablonskiiVorobievP m 4
  simp only [Function.iterate_one] at h1
  rw [yvLam, map_ofNat C 4, map_ofNat C 16]
  rw [show m + 3 + 1 = m + 4 by ring] at h1
  rw [show m + 2 + 2 = m + 4 by ring] at h2
  rw [h1, h2, h4]
  have r3 := yablonskiiVorobievP_rec' (m + 3)
  have r2 := yablonskiiVorobievP_rec' (m + 2)
  have r0 := yablonskiiVorobievP_rec' m
  rw [show m + 3 + 3 = m + 6 from rfl, show m + 3 + 2 = m + 5 from rfl] at r3
  rw [show m + 2 + 3 = m + 5 from rfl, show m + 2 + 2 = m + 4 from rfl] at r2
  push_cast at r3 r2
  linear_combination (-(C (1 / 2) * ((m : ℂ[X]) + 5))) * r3 - C (1 / 2) * X * r2 + 2 * r0 +
    2 * (X * yablonskiiVorobievP (m + 2) + ((m : ℂ[X]) + 5) * yablonskiiVorobievP (m + 3)) *
      two_mul_C_half_polynomial

section Wronskian

open Matrix

/-- The sum over `j` of the determinants with column `j` replaced by column `j` of `N` equals the
sum over `i` of the determinants with row `i` replaced by row `i` of `N` (both are
`tr (adj M · N)`). -/
theorem sum_det_updateCol_eq_sum_det_updateRow {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M N : Matrix ι ι R) :
    ∑ j, (M.updateCol j fun i => N i j).det = ∑ i, (M.updateRow i (N i)).det := by
  simp_rw [← cramer_apply, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, mulVec,
    dotProduct, ← adjugate_transpose, transpose_apply]
  exact Finset.sum_comm

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Leibniz rule for a finite product. -/
theorem derivation_prod_eq_sum (D : Derivation R A A) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ k ∈ s, ∏ i ∈ s, Function.update f k (D (f k)) i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, Finset.prod_insert ha,
      Finset.smul_sum, Finset.prod_congr rfl fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ f]
    simp only [Function.update_self, smul_eq_mul]
    rw [add_comm, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.prod_insert ha, Function.update_of_ne (ne_of_mem_of_not_mem hk ha).symm]

/-- A derivation of a determinant is the sum of the determinants with one column
differentiated. -/
theorem derivation_det_eq_sum (D : Derivation R A A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) :
    D M.det = ∑ k, (M.updateCol k fun i => D (M i k)).det := by
  simp only [det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Units.smul_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.update_apply, updateCol_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The Wronskian matrix `(g_j^{(i)})_{i,j}` of a family of polynomials. -/
def polyWronskianMatrix {n : ℕ} (g : Fin n → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ[X] :=
  of fun i j => derivative^[i] (g j)

/-- The entries of `polyWronskianMatrix`. -/
theorem polyWronskianMatrix_apply {n : ℕ} (g : Fin n → ℂ[X]) (i j : Fin n) :
    polyWronskianMatrix g i j = derivative^[i] (g j) := by
  rw [polyWronskianMatrix, of_apply]

/-- Replacing row `i` of a Wronskian matrix by another of its rows `k ≠ i` gives determinant
zero. -/
theorem det_updateRow_polyWronskianMatrix_eq_zero {n : ℕ} (g : Fin n → ℂ[X]) (i : Fin n) {k : ℕ}
    (hk : k < n) (hki : k ≠ i) :
    ((polyWronskianMatrix g).updateRow i fun j => derivative^[k] (g j)).det = 0 := by
  have hne : i ≠ ⟨k, hk⟩ := fun h => hki (by rw [h])
  refine det_zero_of_row_eq hne ?_
  ext j
  rw [updateRow_self, updateRow_ne hne.symm, polyWronskianMatrix_apply]

/-- A row `i · c · g^{(i-l)}` (`l ≥ 1`) in place of row `i` gives determinant zero. -/
theorem det_updateRow_polyWronskianMatrix_mul_eq_zero {n : ℕ} (g : Fin n → ℂ[X]) (i : Fin n)
    (c : ℂ[X]) {l : ℕ} (hl : 0 < l) :
    ((polyWronskianMatrix g).updateRow i fun j =>
      ((i : ℕ) : ℂ[X]) * c * derivative^[i - l] (g j)).det = 0 := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · exact det_eq_zero_of_row_eq_zero i fun j => by simp [h]
  · have e : (fun j => ((i : ℕ) : ℂ[X]) * c * derivative^[i - l] (g j)) =
        (((i : ℕ) : ℂ[X]) * c) • fun j => derivative^[i - l] (g j) := by
      funext j; simp [mul_assoc]
    rw [e, det_updateRow_smul, det_updateRow_polyWronskianMatrix_eq_zero g i (by omega)
      (by omega), mul_zero]

/-- The derivative of a Wronskian is the sum of the determinants with row `i` raised to
`i + 1`. -/
theorem derivative_det_polyWronskianMatrix {n : ℕ} (g : Fin n → ℂ[X]) :
    derivative (polyWronskianMatrix g).det =
      ∑ i : Fin n, ((polyWronskianMatrix g).updateRow i fun j => derivative^[i + 1] (g j)).det := by
  have h := derivation_det_eq_sum (Polynomial.derivative' (R := ℂ)) (polyWronskianMatrix g)
  have h' := sum_det_updateCol_eq_sum_det_updateRow (polyWronskianMatrix g)
    (of fun i j : Fin n => derivative^[(i : ℕ) + 1] (g j))
  refine (h.trans ?_).trans h'
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  funext i
  simp [polyWronskianMatrix_apply, Function.iterate_succ_apply']


/-- The `i`-th derivative of `Λ g`, expanded by the Leibniz rule. -/
theorem iterate_derivative_yvLam (g : ℂ[X]) (i : ℕ) :
    derivative^[i] (yvLam g) = C (1 / 2) * X * X * derivative^[i] g +
      (i : ℂ[X]) * (C (1 / 2) * 2 * X) * derivative^[i - 1] g +
      (i : ℂ[X]) * (C (1 / 2) * ((i - 1 : ℕ) : ℂ[X])) * derivative^[i - 2] g +
      (-C 4 - C 4 * (i : ℂ[X])) * derivative^[i + 1] g +
      (-C 4 * X) * derivative^[i + 2] g + C 16 * derivative^[i + 4] g := by
  have h1 : (i : ℂ[X]) * derivative^[i - 1] (derivative^[2] g) =
      (i : ℂ[X]) * derivative^[i + 1] g := by
    rcases i with _ | i
    · simp
    · rw [Nat.add_sub_cancel, ← Function.iterate_add_apply]
  rw [yvLam, iterate_map_add, iterate_map_sub, iterate_map_sub, iterate_derivative_C_mul,
    iterate_derivative_C_mul, iterate_derivative_C_mul, iterate_derivative_C_mul,
    iterate_derivative_mul_X, iterate_derivative_mul_X, iterate_derivative_mul_X,
    iterate_derivative_mul_X, ← Function.iterate_succ_apply, ← Function.iterate_add_apply,
    show i - 1 - 1 = i - 2 by omega]
  simp only [nsmul_eq_mul]
  rw [← Function.iterate_add_apply derivative i 4, Nat.succ_eq_add_one]
  linear_combination (-C 4) * h1

/-- The determinant with row `i` replaced by the `i`-th derivatives of `Λ g_j`. -/
theorem det_updateRow_yvLam {n : ℕ} (g : Fin n → ℂ[X]) (i : Fin n) :
    ((polyWronskianMatrix g).updateRow i fun j => derivative^[i] (yvLam (g j))).det =
      C (1 / 2) * X * X * (polyWronskianMatrix g).det +
      C 4 * (n : ℂ[X]) *
        -((polyWronskianMatrix g).updateRow i fun j => derivative^[i + 1] (g j)).det +
      (-C 4 * X) * ((polyWronskianMatrix g).updateRow i fun j => derivative^[i + 2] (g j)).det +
      C 16 * ((polyWronskianMatrix g).updateRow i fun j => derivative^[i + 4] (g j)).det := by
  set M := polyWronskianMatrix g
  have e : (fun j => derivative^[i] (yvLam (g j))) =
      (C (1 / 2) * X * X : ℂ[X]) • (fun j => derivative^[i] (g j)) +
      (fun j => ((i : ℕ) : ℂ[X]) * (C (1 / 2) * 2 * X) * derivative^[i - 1] (g j)) +
      (fun j => ((i : ℕ) : ℂ[X]) * (C (1 / 2) * ((i - 1 : ℕ) : ℂ[X])) *
        derivative^[i - 2] (g j)) +
      (-C 4 - C 4 * ((i : ℕ) : ℂ[X]) : ℂ[X]) • (fun j => derivative^[i + 1] (g j)) +
      (-C 4 * X : ℂ[X]) • (fun j => derivative^[i + 2] (g j)) +
      (C 16 : ℂ[X]) • (fun j => derivative^[i + 4] (g j)) := by
    funext j
    simp only [iterate_derivative_yvLam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hM : M.updateRow i (fun j => derivative^[i] (g j)) = M := updateRow_eq_self M i
  have hn : (-C 4 - C 4 * ((i : ℕ) : ℂ[X])) *
      (M.updateRow i fun j => derivative^[i + 1] (g j)).det =
      C 4 * (n : ℂ[X]) * -(M.updateRow i fun j => derivative^[i + 1] (g j)).det := by
    by_cases h : (i : ℕ) + 1 < n
    · rw [det_updateRow_polyWronskianMatrix_eq_zero g i h (by omega)]; ring
    · have hni : n = (i : ℕ) + 1 := by omega
      have : (n : ℂ[X]) = ((i : ℕ) : ℂ[X]) + 1 := by exact_mod_cast hni
      rw [this]; ring
  rw [e]
  simp only [det_updateRow_add, det_updateRow_smul]
  rw [hM, det_updateRow_polyWronskianMatrix_mul_eq_zero g i _ one_pos,
    det_updateRow_polyWronskianMatrix_mul_eq_zero g i _ two_pos, hn]
  ring

/-- `B1` with the replacing entries given as a function of two indices. -/
theorem sum_det_updateCol_eq_sum_det_updateRow' {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (N : ι → ι → R) :
    ∑ j, (M.updateCol j fun i => N i j).det = ∑ i, (M.updateRow i fun j => N i j).det :=
  sum_det_updateCol_eq_sum_det_updateRow M (of N)

/-- The column-replacement sum for `Λ`: with `S_b = ∑_j det (g_j ↦ g_j^{(b)})`,
`∑_j det (g_j ↦ Λ g_j) = n ((z²/2) W - 4 W') - 4 z S₂ + 16 S₄`. -/
theorem sum_det_updateCol_yvLam {n : ℕ} (g : Fin n → ℂ[X]) :
    ∑ j, ((polyWronskianMatrix g).updateCol j fun i => derivative^[i] (yvLam (g j))).det =
      (n : ℂ[X]) * (C (1 / 2) * X * X * (polyWronskianMatrix g).det -
        C 4 * derivative (polyWronskianMatrix g).det) -
      C 4 * X * ∑ j, ((polyWronskianMatrix g).updateCol j fun i =>
        derivative^[i + 2] (g j)).det +
      C 16 * ∑ j, ((polyWronskianMatrix g).updateCol j fun i =>
        derivative^[i + 4] (g j)).det := by
  have h0 := sum_det_updateCol_eq_sum_det_updateRow' (polyWronskianMatrix g)
    (fun i j => derivative^[(i : ℕ)] (yvLam (g j)))
  have h2 := sum_det_updateCol_eq_sum_det_updateRow' (polyWronskianMatrix g)
    (fun i j => derivative^[(i : ℕ) + 2] (g j))
  have h4 := sum_det_updateCol_eq_sum_det_updateRow' (polyWronskianMatrix g)
    (fun i j => derivative^[(i : ℕ) + 4] (g j))
  rw [h0, h2, h4, derivative_det_polyWronskianMatrix]
  simp only [det_updateRow_yvLam, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
  ring

/-- `Λ p_{2j+1} = (j+1)(2j+3) p_{2j+3} + 8 p_{2j-3}` (the last term absent for `j < 2`). -/
theorem yvLam_yablonskiiVorobievP_odd (j : ℕ) :
    yvLam (yablonskiiVorobievP (2 * j + 1)) =
      C (1 / 2) * ((2 * (j : ℂ[X]) + 2) * (2 * (j : ℂ[X]) + 3)) *
        yablonskiiVorobievP (2 * j + 3) +
        8 * (if 2 ≤ j then yablonskiiVorobievP (2 * j - 3) else 0) := by
  have h2 := yablonskiiVorobievP_two
  rcases j with _ | _ | j
  · have r := yablonskiiVorobievP_rec' 0
    have d1 : derivative (yablonskiiVorobievP 1) = 1 := by
      rw [yablonskiiVorobievP_derivative, yablonskiiVorobievP_zero]
    rw [yablonskiiVorobievP_zero] at r
    rw [show 2 * 0 + 1 = 1 from rfl, yvLam, d1,
      iterate_derivative_yablonskiiVorobievP_eq_zero (show 1 < 2 by omega),
      iterate_derivative_yablonskiiVorobievP_eq_zero (show 1 < 4 by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_add, show ¬ (2 ≤ 0) by omega, ite_false,
      yablonskiiVorobievP_one, map_ofNat C 4] at r ⊢
    linear_combination (-2 * C (1 / 2)) * r + (-2 * C (1 / 2) * X) * h2 +
      (-C (1 / 2) * X ^ 3 + 4) * two_mul_C_half_polynomial
  · have r2 := yablonskiiVorobievP_rec' 2
    have r1 := yablonskiiVorobievP_rec' 1
    have d1 : derivative (yablonskiiVorobievP 3) = yablonskiiVorobievP 2 :=
      yablonskiiVorobievP_derivative 2
    have d2 : derivative^[2] (yablonskiiVorobievP 3) = yablonskiiVorobievP 1 :=
      iterate_derivative_yablonskiiVorobievP 1 2
    simp only [Nat.mul_one, Nat.cast_one, Nat.reduceAdd, show ¬ (2 ≤ 0 + 1) by omega, ite_false,
      yvLam, d1, d2, iterate_derivative_yablonskiiVorobievP_eq_zero (show 3 < 4 by omega),
      yablonskiiVorobievP_one, map_ofNat C 4, mul_zero, add_zero] at r1 r2 ⊢
    push_cast at r1 r2
    linear_combination (-4 * C (1 / 2)) * r2 + (-C (1 / 2) * X) * r1 + 4 * h2 +
      (8 * yablonskiiVorobievP 2 + 4 * X ^ 2) * two_mul_C_half_polynomial
  · rw [show 2 * (j + 1 + 1) + 1 = 2 * j + 1 + 4 by ring, yvLam_yablonskiiVorobievP_add_four,
      show 2 * (j + 1 + 1) - 3 = 2 * j + 1 by omega,
      show 2 * j + 1 + 6 = 2 * (j + 1 + 1) + 3 by ring]
    simp only [show 2 ≤ j + 1 + 1 by omega, ite_true]
    push_cast
    ring

/-- `yvLam_yablonskiiVorobievP_odd` with constant coefficients written through `C`. -/
theorem yvLam_yablonskiiVorobievP_odd' (j : ℕ) :
    yvLam (yablonskiiVorobievP (2 * j + 1)) =
      C (((j : ℂ) + 1) * (2 * j + 3)) * yablonskiiVorobievP (2 * j + 3) +
        C 8 * (if 2 ≤ j then yablonskiiVorobievP (2 * j - 3) else 0) := by
  rw [yvLam_yablonskiiVorobievP_odd, map_ofNat C 8]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
  linear_combination ((j : ℂ[X]) + 1) * (2 * (j : ℂ[X]) + 3) * yablonskiiVorobievP (2 * j + 3) *
    two_mul_C_half_polynomial

/-- Replacing column `j` of the Wronskian matrix of `p₁, p₃, …` by the column of another
`p_{2k+1}` (`k ≠ j` among the columns) gives determinant zero. -/
theorem det_updateCol_yablonskiiVorobiev_eq_zero {n : ℕ} (j : Fin n) {k : ℕ} (hk : k < n)
    (hkj : k ≠ j) :
    ((polyWronskianMatrix fun j : Fin n => yablonskiiVorobievP (2 * j + 1)).updateCol j
      fun i => derivative^[i] (yablonskiiVorobievP (2 * k + 1))).det = 0 := by
  have hne : j ≠ ⟨k, hk⟩ := fun h => hkj (by rw [h])
  refine det_zero_of_column_eq hne fun i => ?_
  rw [updateCol_self, updateCol_ne hne.symm, polyWronskianMatrix_apply]

/-- The column sums `S_{2c}` (`c ≥ 1`) vanish for the Wronskian matrix of `p₁, p₃, …`. -/
theorem sum_det_updateCol_yablonskiiVorobiev_shift (n c : ℕ) (hc : 0 < c) :
    ∑ j : Fin n, ((polyWronskianMatrix fun j : Fin n => yablonskiiVorobievP (2 * j + 1)).updateCol
      j fun i => derivative^[i + 2 * c] (yablonskiiVorobievP (2 * j + 1))).det = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : c ≤ j
  · have e : (fun i : Fin n => derivative^[i + 2 * c] (yablonskiiVorobievP (2 * j + 1))) =
        fun i : Fin n => derivative^[i] (yablonskiiVorobievP (2 * (j - c) + 1)) := by
      funext i
      rw [Function.iterate_add_apply, show 2 * (j : ℕ) + 1 = 2 * (j - c) + 1 + 2 * c by omega,
        iterate_derivative_yablonskiiVorobievP]
    rw [e]
    exact det_updateCol_yablonskiiVorobiev_eq_zero j (by omega) (by omega)
  · refine det_eq_zero_of_column_eq_zero j fun i => ?_
    rw [updateCol_self, iterate_derivative_yablonskiiVorobievP_eq_zero (by omega)]

/-- The term `8 p_{2j-3}` of `Λ p_{2j+1}` contributes nothing to the column sum. -/
theorem det_updateCol_yablonskiiVorobiev_ite {n : ℕ} (j : Fin n) :
    ((polyWronskianMatrix fun j : Fin n => yablonskiiVorobievP (2 * j + 1)).updateCol j
      fun i => derivative^[i] (C 8 * if 2 ≤ (j : ℕ) then
        yablonskiiVorobievP (2 * j - 3) else 0)).det = 0 := by
  split_ifs with h
  · have e : (fun i : Fin n => derivative^[i] (C 8 * yablonskiiVorobievP (2 * j - 3))) =
        (C 8 : ℂ[X]) • fun i : Fin n => derivative^[i] (yablonskiiVorobievP (2 * (j - 2) + 1)) := by
      funext i
      rw [iterate_derivative_C_mul, show 2 * (j : ℕ) - 3 = 2 * (j - 2) + 1 by omega]
      rfl
    rw [e, det_updateCol_smul, det_updateCol_yablonskiiVorobiev_eq_zero j (by omega) (by omega),
      mul_zero]
  · exact det_eq_zero_of_column_eq_zero j fun i => by simp

/-- The column sum for `Λ` on the Wronskian matrix of `p₁, …, p_{2n+1}`: only the last column
contributes, `(n+1)(2n+3) 𝒲{p₁, …, p_{2n-1}, p_{2n+3}}`. -/
theorem sum_det_updateCol_yvLam_yablonskiiVorobiev (n : ℕ) :
    ∑ j, ((polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).updateCol j
      fun i => derivative^[i] (yvLam (yablonskiiVorobievP (2 * j + 1)))).det =
      C (((n : ℂ) + 1) * (2 * n + 3)) *
        ((polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).updateCol
          (Fin.last n) fun i => derivative^[i] (yablonskiiVorobievP (2 * n + 3))).det := by
  set M := polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)
  have hcol : ∀ j : Fin (n + 1),
      (M.updateCol j fun i => derivative^[i] (yvLam (yablonskiiVorobievP (2 * j + 1)))).det =
      C (((j : ℂ) + 1) * (2 * j + 3)) *
        (M.updateCol j fun i => derivative^[i] (yablonskiiVorobievP (2 * j + 3))).det := by
    intro j
    have e : (fun i : Fin (n + 1) => derivative^[i] (yvLam (yablonskiiVorobievP (2 * j + 1)))) =
        C (((j : ℂ) + 1) * (2 * j + 3)) •
          (fun i : Fin (n + 1) => derivative^[i] (yablonskiiVorobievP (2 * j + 3))) +
        fun i : Fin (n + 1) => derivative^[i] (C 8 * if 2 ≤ (j : ℕ) then
          yablonskiiVorobievP (2 * j - 3) else 0) := by
      funext i
      simp only [yvLam_yablonskiiVorobievP_odd', iterate_map_add, iterate_derivative_C_mul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, det_updateCol_add, det_updateCol_smul, det_updateCol_yablonskiiVorobiev_ite, add_zero]
  rw [Finset.sum_eq_single (Fin.last n), hcol, Fin.val_last]
  · intro j _ hj
    rw [hcol, show 2 * (j : ℕ) + 3 = 2 * ((j : ℕ) + 1) + 1 by ring,
      det_updateCol_yablonskiiVorobiev_eq_zero j (by have := Fin.val_lt_last hj; omega)
        (by omega), mul_zero]
  · simp

/-- The key column identity (the Virasoro-type relation for the staircase Wronskian):
`(2n + 3) 𝒲{p₁, …, p_{2n-1}, p_{2n+3}} = (z²/2) τ_{n+1} - 4 τ_{n+1}'`. -/
theorem yablonskiiVorobiev_column_identity (n : ℕ) :
    (2 * (n : ℂ[X]) + 3) *
        ((polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).updateCol
          (Fin.last n) fun i => derivative^[i] (yablonskiiVorobievP (2 * n + 3))).det =
      C (1 / 2) * X * X *
          (polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).det -
        C 4 * derivative
          (polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).det := by
  set g : Fin (n + 1) → ℂ[X] := fun j => yablonskiiVorobievP (2 * j + 1)
  set M := polyWronskianMatrix g
  have hsum := sum_det_updateCol_yvLam g
  have h2 := sum_det_updateCol_yablonskiiVorobiev_shift (n + 1) 1 one_pos
  have h4 := sum_det_updateCol_yablonskiiVorobiev_shift (n + 1) 2 two_pos
  simp only [Nat.mul_one, Nat.reduceMul] at h2 h4
  rw [h2, h4] at hsum
  have hL := sum_det_updateCol_yvLam_yablonskiiVorobiev n
  rw [hL] at hsum
  have hn : ((n : ℂ[X]) + 1) * ((2 * (n : ℂ[X]) + 3) *
      (M.updateCol (Fin.last n) fun i => derivative^[i] (yablonskiiVorobievP (2 * n + 3))).det -
      (C (1 / 2) * X * X * M.det - C 4 * derivative M.det)) = 0 := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
      at hsum ⊢
    linear_combination hsum
  rcases mul_eq_zero.mp hn with h | h
  · exfalso
    have : ((n + 1 : ℕ) : ℂ[X]) = 0 := by push_cast; exact h
    exact Nat.succ_ne_zero n (Nat.cast_injective (R := ℂ[X]) (by simpa using this))
  · exact sub_eq_zero.mp h

/-- The derivative of a Wronskian replaces its last row `n` by the row `n + 1`. -/
theorem derivative_det_polyWronskianMatrix_eq {n : ℕ} (g : Fin (n + 1) → ℂ[X]) :
    derivative (polyWronskianMatrix g).det =
      (of fun i j : Fin (n + 1) =>
        derivative^[Function.update (fun k : Fin (n + 1) => (k : ℕ)) (Fin.last n) (n + 1) i]
          (g j)).det := by
  rw [derivative_det_polyWronskianMatrix, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · congr 1
    ext i j
    rw [updateRow_apply, of_apply, Function.update_apply]
    split_ifs with h
    · simp
    · rfl
  · intro i _
    exact det_updateRow_polyWronskianMatrix_eq_zero g _ (by simp) (by simp)

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- Jacobi's identity for the adjugate, multiplied by `det M`. -/
theorem det_mul_det_toBlocks₂₂_adjugate' {R : Type*} [CommRing R]
    (M : Matrix (m ⊕ p) (m ⊕ p) R) :
    M.det * (adjugate M).toBlocks₂₂.det = M.det ^ Fintype.card p * M.toBlocks₁₁.det := by
  set N := adjugate M
  have hMN : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      fromBlocks N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ =
      fromBlocks (M.det • 1) 0 0 (M.det • 1) := by
    rw [fromBlocks_toBlocks, fromBlocks_toBlocks, mul_adjugate, ← fromBlocks_one, fromBlocks_smul]
    simp only [smul_zero]
  rw [fromBlocks_multiply] at hMN
  obtain ⟨-, h12, -, h22⟩ := fromBlocks_inj.mp hMN
  have hX : M * fromBlocks 1 N.toBlocks₁₂ 0 N.toBlocks₂₂ =
      fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ (M.det • 1) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_multiply, h12, h22]
    simp
  have := congrArg det hX
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂, det_smul,
    det_one, mul_one] at this
  rw [this, mul_comm]

/-- The Desnanot–Jacobi identity `det (adj M)₂₂ = det M · det M₁₁` for a `2 × 2` corner. -/
theorem det_toBlocks₂₂_adjugate' {R : Type*} [CommRing R] (M : Matrix (m ⊕ p) (m ⊕ p) R)
    (hp : Fintype.card p = 2) :
    (adjugate M).toBlocks₂₂.det = M.det * M.toBlocks₁₁.det := by
  let A' := mvPolynomialX (m ⊕ p) (m ⊕ p) ℤ
  let f := MvPolynomial.aeval (R := ℤ) fun q : (m ⊕ p) × (m ⊕ p) => M q.1 q.2
  have hb : ∀ N : Matrix (m ⊕ p) (m ⊕ p) (MvPolynomial ((m ⊕ p) × (m ⊕ p)) ℤ),
      (f.mapMatrix N).toBlocks₂₂ = f.mapMatrix N.toBlocks₂₂ := fun N => rfl
  have hb1 : ∀ N : Matrix (m ⊕ p) (m ⊕ p) (MvPolynomial ((m ⊕ p) × (m ⊕ p)) ℤ),
      (f.mapMatrix N).toBlocks₁₁ = f.mapMatrix N.toBlocks₁₁ := fun N => rfl
  suffices h : (adjugate A').toBlocks₂₂.det = A'.det * A'.toBlocks₁₁.det by
    rw [← mvPolynomialX_mapMatrix_aeval ℤ M, ← AlgHom.map_adjugate, hb, hb1, ← AlgHom.map_det,
      ← AlgHom.map_det, ← AlgHom.map_det, h, map_mul]
  apply mul_left_cancel₀ (det_mvPolynomialX_ne_zero (m ⊕ p) ℤ)
  rw [det_mul_det_toBlocks₂₂_adjugate', hp]
  ring

/-- Removing the last index `n + 1` of `Fin (n + 2)` leaves the values `0, …, n`. -/
theorem succAbove_natAdd_one_val' {n : ℕ} (a : Fin (n + 1)) :
    ((Fin.natAdd n (1 : Fin 2)).succAbove a : ℕ) = a := by
  have : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := Fin.ext (by simp)
  rw [this, Fin.succAbove_last, Fin.val_castSucc]

/-- Removing the index `n` of `Fin (n + 2)` leaves the values `0, …, n - 1, n + 1`. -/
theorem succAbove_natAdd_zero_val' {n : ℕ} (a : Fin (n + 1)) :
    ((Fin.natAdd n (0 : Fin 2)).succAbove a : ℕ) =
      Function.update (fun j : Fin (n + 1) => (j : ℕ)) (Fin.last n) (n + 1) a := by
  rw [Function.update_apply]
  rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)]
    simp [(Fin.castSucc_lt_last b).ne]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)]
    simp

/-- The Desnanot–Jacobi identity for the Wronskians `τ_m` of `p₁, p₃, …`:
`τ_{n+2} τ_n = τ_{n+1} V' - τ_{n+1}' V` with `V = 𝒲{p₁, …, p_{2n-1}, p_{2n+3}}`. -/
theorem yablonskiiVorobievTau_desnanotJacobi (n : ℕ) :
    yablonskiiVorobievTau (n + 2) * yablonskiiVorobievTau n =
      yablonskiiVorobievTau (n + 1) * derivative (polyWronskianMatrix fun j : Fin (n + 1) =>
          yablonskiiVorobievP (2 * Function.update (fun k : Fin (n + 1) => (k : ℕ))
            (Fin.last n) (n + 1) j + 1)).det -
        derivative (yablonskiiVorobievTau (n + 1)) * (polyWronskianMatrix fun j : Fin (n + 1) =>
          yablonskiiVorobievP (2 * Function.update (fun k : Fin (n + 1) => (k : ℕ))
            (Fin.last n) (n + 1) j + 1)).det := by
  set s := Function.update (fun k : Fin (n + 1) => (k : ℕ)) (Fin.last n) (n + 1) with hs
  have hT : ∀ k, yablonskiiVorobievTau k =
      (polyWronskianMatrix fun j : Fin k => yablonskiiVorobievP (2 * j + 1)).det := fun k => rfl
  rw [hT, hT, hT, derivative_det_polyWronskianMatrix_eq, derivative_det_polyWronskianMatrix_eq]
  set H := polyWronskianMatrix fun j : Fin (n + 2) => yablonskiiVorobievP (2 * j + 1) with hH
  have key := det_toBlocks₂₂_adjugate' (H.submatrix finSumFinEquiv finSumFinEquiv) (by simp)
  rw [adjugate_submatrix_equiv_self, det_submatrix_equiv_self, det_fin_two] at key
  simp only [toBlocks₂₂, toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left] at key
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix,
    adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix] at key
  have e0 : H.submatrix (Fin.natAdd n (0 : Fin 2)).succAbove (Fin.natAdd n (0 : Fin 2)).succAbove
      = of fun i j : Fin (n + 1) => derivative^[s i] (yablonskiiVorobievP (2 * s j + 1)) := by
    ext i j; simp [hH, polyWronskianMatrix_apply, succAbove_natAdd_zero_val', hs]
  have e1 : H.submatrix (Fin.natAdd n (1 : Fin 2)).succAbove (Fin.natAdd n (1 : Fin 2)).succAbove
      = polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1) := by
    ext i j; simp [hH, polyWronskianMatrix_apply, succAbove_natAdd_one_val']
  have e01 : H.submatrix (Fin.natAdd n (0 : Fin 2)).succAbove (Fin.natAdd n (1 : Fin 2)).succAbove
      = of fun i j : Fin (n + 1) => derivative^[s i] (yablonskiiVorobievP (2 * j + 1)) := by
    ext i j
    simp [hH, polyWronskianMatrix_apply, succAbove_natAdd_zero_val', succAbove_natAdd_one_val', hs]
  have e10 : H.submatrix (Fin.natAdd n (1 : Fin 2)).succAbove (Fin.natAdd n (0 : Fin 2)).succAbove
      = polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * s j + 1) := by
    ext i j
    simp [hH, polyWronskianMatrix_apply, succAbove_natAdd_zero_val', succAbove_natAdd_one_val', hs]
  have e2 : (of fun i j : Fin n => H (Fin.castAdd 2 i) (Fin.castAdd 2 j)) =
      polyWronskianMatrix fun j : Fin n => yablonskiiVorobievP (2 * j + 1) := by
    ext i j; simp [hH, polyWronskianMatrix_apply]
  rw [e0, e1, e01, e10, e2] at key
  simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one] at key
  have hn0 : ((-1 : ℂ[X])) ^ (n + 0 + (n + 0)) = 1 := Even.neg_one_pow ⟨n, by ring⟩
  have hn1 : ((-1 : ℂ[X])) ^ (n + 1 + (n + 1)) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
  have hn2 : ((-1 : ℂ[X])) ^ (n + 1 + (n + 0)) = -1 := Odd.neg_one_pow ⟨n, by ring⟩
  have hn3 : ((-1 : ℂ[X])) ^ (n + 0 + (n + 1)) = -1 := Odd.neg_one_pow ⟨n, by ring⟩
  rw [hn0, hn1, hn2, hn3] at key
  rw [← hs]
  linear_combination -key

/-- The Yablonskii–Vorob'ev recurrence for the Wronskians:
`(2n + 3) τ_{n+2} τ_n = z τ_{n+1}² + 4 (τ_{n+1}')² - 4 τ_{n+1} τ_{n+1}''`. -/
theorem yablonskiiVorobievTau_rec (n : ℕ) :
    (2 * (n : ℂ[X]) + 3) * yablonskiiVorobievTau (n + 2) * yablonskiiVorobievTau n =
      X * yablonskiiVorobievTau (n + 1) ^ 2 +
        4 * derivative (yablonskiiVorobievTau (n + 1)) ^ 2 -
        4 * yablonskiiVorobievTau (n + 1) *
          derivative (derivative (yablonskiiVorobievTau (n + 1))) := by
  set s := Function.update (fun k : Fin (n + 1) => (k : ℕ)) (Fin.last n) (n + 1) with hs
  have hDJ := yablonskiiVorobievTau_desnanotJacobi n
  rw [← hs] at hDJ
  set V := (polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * s j + 1)).det
  have hcol : ((polyWronskianMatrix fun j : Fin (n + 1) =>
      yablonskiiVorobievP (2 * j + 1)).updateCol (Fin.last n) fun i =>
        derivative^[i] (yablonskiiVorobievP (2 * n + 3))) =
      polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * s j + 1) := by
    ext i j
    rw [updateCol_apply, polyWronskianMatrix_apply, polyWronskianMatrix_apply, hs,
      Function.update_apply]
    split_ifs with h
    · rfl
    · rfl
  have hstar := yablonskiiVorobiev_column_identity n
  rw [hcol] at hstar
  have hT : yablonskiiVorobievTau (n + 1) =
      (polyWronskianMatrix fun j : Fin (n + 1) => yablonskiiVorobievP (2 * j + 1)).det := rfl
  rw [← hT] at hstar
  have hd := congrArg derivative hstar
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_C, derivative_X,
    derivative_natCast, derivative_ofNat, zero_mul, mul_zero, zero_add, add_zero] at hd
  rw [map_ofNat C 4] at hd hstar
  linear_combination yablonskiiVorobievTau (n + 1) * hd -
    derivative (yablonskiiVorobievTau (n + 1)) * hstar + (2 * (n : ℂ[X]) + 3) * hDJ +
    X * yablonskiiVorobievTau (n + 1) ^ 2 * two_mul_C_half_polynomial

/-- `τ₁ = z`. -/
theorem yablonskiiVorobievTau_one : yablonskiiVorobievTau 1 = X := by
  rw [yablonskiiVorobievTau_def, det_unique]
  simp [yablonskiiVorobievP_one]

/-- Each Wronskian `τ_n` is a nonzero constant multiple of the Yablonskii–Vorob'ev polynomial
`Q_n` (stated for two consecutive indices, for the induction). -/
theorem yablonskiiVorobievTau_eq_C_mul (n : ℕ) :
    (∃ c : ℂ, c ≠ 0 ∧ yablonskiiVorobievTau n = C c * yablonskiiVorobievQ n) ∧
      ∃ c : ℂ, c ≠ 0 ∧ yablonskiiVorobievTau (n + 1) = C c * yablonskiiVorobievQ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨1, one_ne_zero, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
    · rw [yablonskiiVorobievTau_def, det_isEmpty, C_1, one_mul, yablonskiiVorobievQ]
    · rw [zero_add, yablonskiiVorobievTau_one, C_1, one_mul, yablonskiiVorobievQ]
  | succ n ih =>
    obtain ⟨⟨a, ha, hTa⟩, ⟨b, hb, hTb⟩⟩ := ih
    refine ⟨⟨b, hb, hTb⟩, ?_⟩
    have hrec := yablonskiiVorobievTau_rec n
    have hQ := (yablonskiiVorobievQ_recurrence n).1
    have hQn : yablonskiiVorobievQ n ≠ 0 := (yablonskiiVorobievQ_bilinear n).1.ne_zero
    have hk : ((2 * (n : ℂ) + 3) * a) ≠ 0 := by
      refine mul_ne_zero ?_ ha
      have : (2 * (n : ℂ) + 3) = ((2 * n + 3 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
    have key : C ((2 * (n : ℂ) + 3) * a) * yablonskiiVorobievTau (n + 1 + 1) =
        C (b ^ 2) * yablonskiiVorobievQ (n + 2) := by
      apply mul_right_cancel₀ hQn
      rw [hTa, hTb] at hrec
      simp only [derivative_mul, derivative_C, zero_mul, zero_add] at hrec
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_pow] at hrec ⊢
      rw [map_ofNat C 4] at hQ
      linear_combination hrec - C b ^ 2 * hQ
    refine ⟨b ^ 2 / ((2 * (n : ℂ) + 3) * a), div_ne_zero (pow_ne_zero 2 hb) hk, ?_⟩
    have e : yablonskiiVorobievTau (n + 1 + 1) =
        C ((2 * (n : ℂ) + 3) * a)⁻¹ * (C ((2 * (n : ℂ) + 3) * a) *
          yablonskiiVorobievTau (n + 1 + 1)) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
    rw [e, key, ← mul_assoc, ← C_mul, div_eq_mul_inv, mul_comm (b ^ 2)]

end Wronskian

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
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨a, ha, hTa⟩, ⟨b, hb, hTb⟩⟩ := yablonskiiVorobievTau_eq_C_mul m
  have h := rationalPainleveII_isPainleveIIOn (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at h ⊢
  rw [hTa, hTb]
  convert h using 1
  · funext z
    have h1 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
    simp only [rationalPainleveII, h1, ite_true, Int.toNat_natCast, Nat.add_sub_cancel,
      derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    rw [mul_div_mul_left _ _ ha, mul_div_mul_left _ _ hb]
  · ext z
    simp [eval_mul, ha, hb]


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
