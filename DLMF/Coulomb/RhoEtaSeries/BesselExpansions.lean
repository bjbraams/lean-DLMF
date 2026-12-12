/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.RhoEtaSeries.PowerSeries
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.ParameterDerivatives
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Bessel expansions of Coulomb functions

DLMF §33.9 expands `F_ℓ(η,ρ)` in spherical and ordinary Bessel functions and describes
the large-`η` asymptotic behavior of `G_ℓ`.

* `besselSeriesCoeffA_initial`, `besselSeriesCoeffA_recurrence`: the coefficients `a_k`
  (DLMF 33.9.2).
* `hasSum_coulombF_sphericalJ`: `F_ℓ(η,ρ) = ρ ∑_{k ≥ 0} a_k j_{ℓ+k}(ρ)` (DLMF 33.9.1).
* `besselSeriesCoeffB_initial`, `besselSeriesCoeffB_recurrence`: the coefficients `b_k`
  (DLMF 33.9.5).
* `coulombF_eq_besselI_series`: the `I`-Bessel expansion for `η > 0` (DLMF 33.9.3).
* `coulombF_eq_besselJ_series`: the `J`-Bessel expansion for `η < 0` (DLMF 33.9.4, corrected).
* `coulombG_isEquivalent_besselK`: the `K`-Bessel asymptotic form of `G_ℓ` as `η → +∞`
  (DLMF 33.9.6–33.9.7).

## Implementation notes

Series are stated with `HasSum` over all `k ∈ ℕ`; the coefficient functions vanish below the
first index of DLMF's sums. The statements were also checked numerically with mpmath.

DLMF 33.9.4 (`η < 0`) as printed, with the same coefficients `b_k` as 33.9.3, fails numerically
(for example `ℓ = 0`, `η = -0.7`, `ρ = 1.2`: the printed right side minus `F_0` is `-0.11`). The
correct expansion has the factor `(-1)^{k+1}`:
`F_ℓ = C_ℓ (2ℓ+1)!/(2|η|)^{2ℓ+1} ρ^{-ℓ} ∑_k (-1)^{k+1} b_k t^{k/2} J_k(2√t)` (residual `1e-31`
for `ℓ = 0, 1, 3`); it follows from 33.9.3 by `t ↦ -t`. Equivalently, `b_k` for `η < 0` obeys
33.9.5 with `+b_{k-2}` replaced by `-b_{k-2}`.
-/

public section

open Complex Filter Set Asymptotics
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.Bessel DLMF.Hypergeometric

/-! ### §33.9(i) Spherical Bessel functions -/

/-- **The recurrence for `a_k`** (DLMF 33.9.2) at `k = 1`, where `a_{-1} = 0`:
`(2ℓ+2)/(2ℓ+3) a_1 - 2η a_0 = 0`, and the value `a_0 = (2ℓ+1)!! C_ℓ(η)`. -/
@[dlmf 33.9.E2]
theorem besselSeriesCoeffA_initial (ℓ : ℕ) (η : ℝ) :
    besselSeriesCoeffA ℓ η 0 = ((2 * ℓ + 1)‼ : ℝ) * coulombC ℓ η ∧
      (1 : ℝ) * (1 + 2 * ℓ + 1) / (2 * 1 + 2 * ℓ + 1) * besselSeriesCoeffA ℓ η 1 -
        2 * η * besselSeriesCoeffA ℓ η 0 = 0 := by
  refine ⟨rfl, ?_⟩
  simp only [besselSeriesCoeffA]
  have h1 : (2 * (ℓ : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * 1 + 2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **The recurrence for `a_k`** (DLMF 33.9.2), stated at `k + 2`:
`(k+2)(k+2ℓ+3)/(2k+2ℓ+5) a_{k+2} - 2η a_{k+1} + k(k+2ℓ+1)/(2k+2ℓ+1) a_k = 0`. -/
@[dlmf 33.9.E2]
theorem besselSeriesCoeffA_recurrence (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) * (k + 2 * ℓ + 3) / (2 * k + 2 * ℓ + 5) * besselSeriesCoeffA ℓ η (k + 2) -
      2 * η * besselSeriesCoeffA ℓ η (k + 1) +
      (k : ℝ) * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) * besselSeriesCoeffA ℓ η k = 0 := by
  rw [besselSeriesCoeffA]
  have h1 : ((k : ℝ) + 2) * (k + 2 * ℓ + 3) ≠ 0 := by positivity
  have h2 : (2 * (k : ℝ) + 2 * ℓ + 5) ≠ 0 := by positivity
  have h3 : (2 * (k : ℝ) + 2 * ℓ + 1) ≠ 0 := by positivity
  field_simp
  ring

section SphericalBesselExpansion

open Finset

/-- The coefficients `w(n,m) = (-1)^m 2^n (n+m)!/(m! (2n+2m+1)!)` of
`j_n(ρ) = ∑_m w(n,m) ρ^{n+2m}`. -/
private def sphJCoeff (n m : ℕ) : ℝ :=
  (-1) ^ m * 2 ^ n * (n + m)! / (m ! * (2 * n + 2 * m + 1)!)

/-- `p_j = j(j+2ℓ+1)/(2j+2ℓ+1)`, the outer coefficients of DLMF 33.9.2. -/
private def sphP (ℓ j : ℕ) : ℝ := (j : ℝ) * (j + 2 * ℓ + 1) / (2 * j + 2 * ℓ + 1)

/-- The spherical Bessel coefficient identity at radial index zero. -/
private lemma sphJCoeff_identity_zero (ℓ j : ℕ) :
    ((j : ℝ) + 1) * (j + 1 + 2 * ℓ + 1) * sphJCoeff (ℓ + (j + 1)) 0 =
      sphP ℓ (j + 1) * sphJCoeff (ℓ + j) 0 := by
  simp only [sphJCoeff, sphP, pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one,
    mul_zero]
  have f1 : ((ℓ + (j + 1))! : ℝ) = (ℓ + j + 1) * (ℓ + j)! := by
    rw [show ℓ + (j + 1) = ℓ + j + 1 by ring]; push_cast [Nat.factorial_succ]; ring
  have f2 : ((2 * (ℓ + (j + 1)) + 1)! : ℝ) =
      (2 * ℓ + 2 * j + 3) * ((2 * ℓ + 2 * j + 2) * (2 * (ℓ + j) + 1)!) := by
    rw [show 2 * (ℓ + (j + 1)) + 1 = 2 * (ℓ + j) + 1 + 1 + 1 by ring]
    push_cast [Nat.factorial_succ]; ring
  rw [f1, f2, show ℓ + (j + 1) = ℓ + j + 1 by ring, pow_succ]
  push_cast
  field_simp
  ring

/-- The spherical Bessel coefficient identity at a successor radial index. -/
private lemma sphJCoeff_identity_succ (ℓ j m : ℕ) :
    ((j : ℝ) + 1 + 2 * (m + 1)) * (j + 1 + 2 * (m + 1) + 2 * ℓ + 1) *
        sphJCoeff (ℓ + (j + 1)) (m + 1) + sphJCoeff (ℓ + (j + 1)) m =
      sphP ℓ (j + 1) * (sphJCoeff (ℓ + j) (m + 1) + sphJCoeff (ℓ + (j + 1) + 1) m) := by
  simp only [sphJCoeff, sphP]
  set n := ℓ + j + m with hn'
  rw [show ℓ + (j + 1) + (m + 1) = n + 1 + 1 by omega, show ℓ + (j + 1) + m = n + 1 by omega,
    show ℓ + j + (m + 1) = n + 1 by omega, show ℓ + (j + 1) + 1 + m = n + 1 + 1 by omega,
    show 2 * (ℓ + (j + 1)) + 2 * (m + 1) + 1 = 2 * n + 3 + 1 + 1 by omega,
    show 2 * (ℓ + (j + 1)) + 2 * m + 1 = 2 * n + 3 by omega,
    show 2 * (ℓ + j) + 2 * (m + 1) + 1 = 2 * n + 3 by omega,
    show 2 * (ℓ + (j + 1) + 1) + 2 * m + 1 = 2 * n + 3 + 1 + 1 by omega]
  have hn : (n : ℝ) = ℓ + j + m := by simp only [hn']; push_cast; ring
  push_cast [Nat.factorial_succ, pow_succ]
  rw [hn]
  field_simp
  ring

/-- The boundary identity for spherical Bessel coefficients at the lowest order. -/
private lemma sphJCoeff_identity_left (ℓ m : ℕ) :
    (2 * ((m : ℝ) + 1)) * (2 * (m + 1) + 2 * ℓ + 1) * sphJCoeff ℓ (m + 1) +
      sphJCoeff ℓ m = 0 := by
  simp only [sphJCoeff]
  rw [show 2 * ℓ + 2 * (m + 1) + 1 = 2 * ℓ + 2 * m + 1 + 1 + 1 by omega,
    show ℓ + (m + 1) = ℓ + m + 1 by ring]
  push_cast [Nat.factorial_succ, pow_succ]
  field_simp
  ring

/-- The power series with coefficients sphJCoeff sums to the spherical Bessel function. -/
private lemma hasSum_sphericalJ_coeff (n : ℕ) (ρ : ℝ) :
    HasSum (fun m => ((sphJCoeff n m * ρ ^ (n + 2 * m) : ℝ) : ℂ)) (sphericalJ n ρ) := by
  have hs := (hasSum_regularized0F1 ((n : ℂ) + 3 / 2) (-(ρ : ℂ) ^ 2 / 4)).mul_left
    (Real.sqrt π * (ρ : ℂ) ^ n / 2 ^ (n + 1) : ℂ)
  rw [sphericalJ] at *
  refine hs.congr_fun fun m => ?_
  rw [regularizedHGFunCoeff_empty,
    show (n : ℂ) + 3 / 2 + m = (((n + m + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) by push_cast; ring,
    Complex.Gamma_ofReal, Real.Gamma_nat_add_half, show 2 * (n + m + 1) - 1 = 2 * n + 2 * m + 1 by
      omega]
  simp only [sphJCoeff]
  have hfac : ((2 * n + 2 * m + 1)! : ℝ) = (2 * n + 2 * m + 1)‼ * (2 ^ (n + m) * (n + m)!) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, show 2 * n + 2 * m = 2 * (n + m) by ring,
      Nat.doubleFactorial_two_mul]
    push_cast; ring
  rw [hfac]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hd : ((2 * n + 2 * m + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hf : ((m ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf' : (((n + m)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  rw [div_pow, neg_pow ((ρ : ℂ) ^ 2) m, ← pow_mul, show (4 : ℂ) ^ m = 2 ^ m * 2 ^ m by
    rw [← mul_pow]; norm_num, pow_add, pow_add, pow_add]
  field_simp
  ring

/-- A factorial bound for the spherical Bessel coefficients. -/
private lemma abs_sphJCoeff_le (n m : ℕ) : |sphJCoeff n m| ≤ 2 ^ n / (n ! * m !) := by
  simp only [sphJCoeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_two]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : n ! * m ! ≤ (n + m)! := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add n m)
  have h2 : (n + m)! * (n + m)! ≤ (2 * n + 2 * m + 1)! :=
    (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (n + m) (n + m))).trans
      (Nat.factorial_le (by omega))
  have h3 : ((n + m)! : ℝ) * (n ! * m !) ≤ (2 * n + 2 * m + 1)! := by
    have := Nat.mul_le_mul_left (n + m)! h1
    exact_mod_cast this.trans h2
  have hm : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3.trans (le_mul_of_one_le_left (by positivity) hm))
    (by positivity)

/-- The majorant sequence bounds the absolute values of the Coulomb expansion coefficients. -/
private lemma abs_besselSeriesCoeffA_le (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    |besselSeriesCoeffA ℓ η k| ≤ besselSeriesCoeffA ℓ η 0 * (3 * |η| + 1) ^ k := by
  have hA : 0 < besselSeriesCoeffA ℓ η 0 :=
    mul_pos (by exact_mod_cast Nat.doubleFactorial_pos _) (coulombC_pos ℓ η)
  set A := besselSeriesCoeffA ℓ η 0
  set B := 3 * |η| + 1 with hB
  have hB1 : 1 ≤ B := by simp only [hB]; linarith [abs_nonneg η]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simpa only [pow_zero, mul_one] using (abs_of_pos hA).le
    | 1, _ =>
      rw [show besselSeriesCoeffA ℓ η 1 = 2 * η * A * (2 * ℓ + 3) / (2 * ℓ + 2) from rfl, abs_div,
        abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hA,
        abs_of_pos (show (0 : ℝ) < 2 * ℓ + 3 by positivity),
        abs_of_pos (show (0 : ℝ) < 2 * ℓ + 2 by positivity), div_le_iff₀ (by positivity), pow_one,
        hB]
      have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
      nlinarith [abs_nonneg η, mul_nonneg (abs_nonneg η) hA.le,
        mul_nonneg (mul_nonneg (abs_nonneg η) hA.le) hl]
    | k + 2, ih =>
      have i1 := ih (k + 1) (by omega); have i0 := ih k (by omega)
      rw [show besselSeriesCoeffA ℓ η (k + 2) = (2 * η * besselSeriesCoeffA ℓ η (k + 1) -
        (k : ℝ) * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) * besselSeriesCoeffA ℓ η k) *
        (2 * k + 2 * ℓ + 5) / (((k : ℝ) + 2) * (k + 2 * ℓ + 3)) from rfl]
      have hD : (0 : ℝ) < ((k : ℝ) + 2) * (k + 2 * ℓ + 3) := by positivity
      have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have r1 : (2 * k + 2 * ℓ + 5) / (((k : ℝ) + 2) * (k + 2 * ℓ + 3)) ≤ 1 := by
        rw [div_le_one hD]; nlinarith
      have r2 : (k : ℝ) * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) *
          ((2 * k + 2 * ℓ + 5) / (((k : ℝ) + 2) * (k + 2 * ℓ + 3))) ≤ 1 := by
        rw [div_mul_div_comm, div_le_one (by positivity)]
        nlinarith [mul_nonneg hk hl, mul_nonneg (mul_nonneg hk hk) hl, mul_nonneg hk hk,
          mul_nonneg (mul_nonneg hk hl) hl]
      have r0 : 0 ≤ (2 * k + 2 * ℓ + 5) / (((k : ℝ) + 2) * (k + 2 * ℓ + 3)) := by positivity
      set c1 := (2 * k + 2 * ℓ + 5) / (((k : ℝ) + 2) * (k + 2 * ℓ + 3))
      set c2 := (k : ℝ) * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1)
      have hc2 : 0 ≤ c2 := by positivity
      rw [mul_div_assoc]
      calc |(2 * η * besselSeriesCoeffA ℓ η (k + 1) - c2 * besselSeriesCoeffA ℓ η k) * c1|
          ≤ (2 * |η| * |besselSeriesCoeffA ℓ η (k + 1)| +
              c2 * c1 * |besselSeriesCoeffA ℓ η k|) := by
            rw [sub_mul, mul_assoc c2, mul_comm _ c1, ← mul_assoc c2]
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg r0]
              exact mul_le_of_le_one_left (by positivity) r1
            · rw [abs_mul, abs_mul, abs_of_nonneg hc2, abs_of_nonneg r0]
              exact le_of_eq (by ring)
        _ ≤ 2 * |η| * (A * B ^ (k + 1)) + 1 * (A * B ^ k) := by
            gcongr
        _ ≤ A * B ^ (k + 2) := by
            have : 2 * |η| * B + 1 ≤ B ^ 2 := by simp only [hB]; nlinarith [abs_nonneg η]
            calc _ = A * B ^ k * (2 * |η| * B + 1) := by ring
              _ ≤ A * B ^ k * B ^ 2 := by gcongr
              _ = _ := by ring

/-- The term `a_{N-2m} w(ℓ+N-2m, m)` of the coefficient of `ρ^{N+ℓ+1}` in DLMF 33.9.1. -/
private def sphTerm (ℓ : ℕ) (η : ℝ) (N m : ℕ) : ℝ :=
  if 2 * m ≤ N then besselSeriesCoeffA ℓ η (N - 2 * m) * sphJCoeff (ℓ + (N - 2 * m)) m else 0

/-- First auxiliary term of the recurrence for `∑_m sphTerm ℓ η N m`. -/
private def sphU (ℓ : ℕ) (η : ℝ) (N m : ℕ) : ℝ :=
  if 2 * m ≤ N + 1 then sphP ℓ (N + 2 - 2 * m) * besselSeriesCoeffA ℓ η (N + 2 - 2 * m) *
    sphJCoeff (ℓ + (N + 1 - 2 * m)) m else 0

/-- Second auxiliary term of the recurrence for `∑_m sphTerm ℓ η N m`. -/
private def sphV (ℓ : ℕ) (η : ℝ) (N m : ℕ) : ℝ :=
  if 2 * m ≤ N then sphP ℓ (N - 2 * m) * besselSeriesCoeffA ℓ η (N - 2 * m) *
    sphJCoeff (ℓ + (N + 1 - 2 * m)) m else 0

/-- DLMF 33.9.2 with `p_j`: `p_{k+2} a_{k+2} - 2η a_{k+1} + p_k a_k = 0`. -/
private lemma besselSeriesCoeffA_rec_sphP (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    sphP ℓ (k + 2) * besselSeriesCoeffA ℓ η (k + 2) + sphP ℓ k * besselSeriesCoeffA ℓ η k =
      2 * η * besselSeriesCoeffA ℓ η (k + 1) := by
  have h := besselSeriesCoeffA_recurrence ℓ η k
  simp only [sphP]
  push_cast
  rw [show ((k : ℝ) + 2) * (k + 2 + 2 * ℓ + 1) / (2 * (k + 2) + 2 * ℓ + 1) =
    ((k : ℝ) + 2) * (k + 2 * ℓ + 3) / (2 * k + 2 * ℓ + 5) by ring]
  linear_combination h

/-- The first step of the recurrence for the spherical expansion coefficients. -/
private lemma sphP_one_mul (ℓ : ℕ) (η : ℝ) :
    sphP ℓ 1 * besselSeriesCoeffA ℓ η 1 = 2 * η * besselSeriesCoeffA ℓ η 0 := by
  rw [show besselSeriesCoeffA ℓ η 1 = 2 * η * besselSeriesCoeffA ℓ η 0 * (2 * ℓ + 3) /
    (2 * ℓ + 2) from rfl, sphP]
  push_cast
  field_simp
  ring

/-- The initial summand contributes the first auxiliary term in the radial recurrence. -/
private lemma sphTerm_T0 (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    ((N : ℝ) + 2) * (N + 2 * ℓ + 3) * sphTerm ℓ η (N + 2) 0 = sphU ℓ η N 0 := by
  simp only [sphTerm, sphU, mul_zero, Nat.zero_le, ite_true, Nat.sub_zero]
  have h := sphJCoeff_identity_zero ℓ (N + 1)
  push_cast at h
  rw [show N + 2 = N + 1 + 1 by ring]
  linear_combination besselSeriesCoeffA ℓ η (N + 1 + 1) * h

/-- The successor step splits the radial recurrence into two auxiliary terms. -/
private lemma sphTerm_T1 (ℓ : ℕ) (η : ℝ) (N m : ℕ) :
    ((N : ℝ) + 2) * (N + 2 * ℓ + 3) * sphTerm ℓ η (N + 2) (m + 1) + sphTerm ℓ η N m =
      sphU ℓ η N (m + 1) + sphV ℓ η N m := by
  simp only [sphTerm, sphU, sphV]
  by_cases hm : 2 * m ≤ N
  · obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 * m := ⟨N - 2 * m, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left hm, ite_eq_left hm,
      show j + 2 * m + 2 - 2 * (m + 1) = j by omega, show j + 2 * m - 2 * m = j by omega]
    rcases j with _ | j
    · rw [ite_eq_right (by omega), show sphP ℓ 0 = 0 by simp [sphP]]
      have h := sphJCoeff_identity_left ℓ m
      simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat, zero_add]
      linear_combination besselSeriesCoeffA ℓ η 0 * h
    · rw [ite_eq_left (by omega), show j + 1 + 2 * m + 1 - 2 * (m + 1) = j by omega,
        show j + 1 + 2 * m + 1 - 2 * m = j + 1 + 1 by omega]
      have h := sphJCoeff_identity_succ ℓ j m
      push_cast
      linear_combination besselSeriesCoeffA ℓ η (j + 1) * h
  · rw [ite_eq_right (by omega), ite_eq_right hm, ite_eq_right (by omega), ite_eq_right hm]
    ring

/-- Combining the auxiliary terms recovers the middle term of the radial recurrence. -/
private lemma sphTerm_T2 (ℓ : ℕ) (η : ℝ) (N m : ℕ) :
    sphU ℓ η N m + sphV ℓ η N m = 2 * η * sphTerm ℓ η (N + 1) m := by
  simp only [sphTerm, sphU, sphV]
  by_cases hm : 2 * m ≤ N + 1
  · obtain ⟨i, hi⟩ : ∃ i, N + 1 = i + 2 * m := ⟨N + 1 - 2 * m, by omega⟩
    rw [ite_eq_left hm, ite_eq_left hm, show N + 2 - 2 * m = i + 1 by omega,
      show N + 1 - 2 * m = i by omega]
    rcases i with _ | i
    · rw [ite_eq_right (by omega), sphP_one_mul]
      ring
    · rw [ite_eq_left (by omega), show N - 2 * m = i by omega]
      have h := besselSeriesCoeffA_rec_sphP ℓ η i
      linear_combination sphJCoeff (ℓ + (i + 1)) m * h
  · rw [ite_eq_right hm, ite_eq_right (by omega), ite_eq_right hm]
    ring


/-- Extending the diagonal sum past its support leaves its value unchanged. -/
private lemma sum_sphTerm_eq (ℓ : ℕ) (η : ℝ) (N K : ℕ) (hK : N + 1 ≤ K) :
    ∑ m ∈ range K, sphTerm ℓ η N m = ∑ m ∈ range (N + 1), sphTerm ℓ η N m := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hK) fun m _ hm => ?_).symm
  simp only [Finset.mem_range] at hm
  rw [sphTerm, ite_eq_right (by omega)]

/-- The diagonal sums satisfy the Coulomb power series recurrence. -/
private lemma sum_sphTerm_rec (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    ((N : ℝ) + 2) * (N + 2 * ℓ + 3) * ∑ m ∈ range (N + 3), sphTerm ℓ η (N + 2) m +
        ∑ m ∈ range (N + 1), sphTerm ℓ η N m =
      2 * η * ∑ m ∈ range (N + 2), sphTerm ℓ η (N + 1) m := by
  rw [← sum_sphTerm_eq ℓ η N (N + 3) (by omega), ← sum_sphTerm_eq ℓ η (N + 2) (N + 4) (by omega),
    ← sum_sphTerm_eq ℓ η (N + 1) (N + 3) (by omega),
    Finset.sum_range_succ' (fun m => sphTerm ℓ η (N + 2) m) (N + 3)]
  set c := ((N : ℝ) + 2) * (N + 2 * ℓ + 3)
  calc c * (∑ m ∈ range (N + 3), sphTerm ℓ η (N + 2) (m + 1) + sphTerm ℓ η (N + 2) 0) +
        ∑ m ∈ range (N + 3), sphTerm ℓ η N m
      = ∑ m ∈ range (N + 3), (c * sphTerm ℓ η (N + 2) (m + 1) + sphTerm ℓ η N m) +
          c * sphTerm ℓ η (N + 2) 0 := by
        rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ = ∑ m ∈ range (N + 3), (sphU ℓ η N (m + 1) + sphV ℓ η N m) + sphU ℓ η N 0 := by
        rw [sphTerm_T0]
        exact congrArg (· + _) (Finset.sum_congr rfl fun m _ => sphTerm_T1 ℓ η N m)
    _ = ∑ m ∈ range (N + 3), (sphU ℓ η N m + sphV ℓ η N m) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_right_comm,
          ← Finset.sum_range_succ' (fun m => sphU ℓ η N m) (N + 3), Finset.sum_range_succ,
          show sphU ℓ η N (N + 3) = 0 by rw [sphU, ite_eq_right (by omega)], add_zero]
    _ = 2 * η * ∑ m ∈ range (N + 3), sphTerm ℓ η (N + 1) m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => sphTerm_T2 ℓ η N m

/-- The diagonal sum equals the normalized Coulomb power series coefficient. -/
private lemma sum_sphTerm_eq_mul (ℓ : ℕ) (η : ℝ) (N : ℕ) :
    ∑ m ∈ range (N + 1), sphTerm ℓ η N m = coulombC ℓ η * powerSeriesCoeffTerm ℓ η N := by
  have hfac : ((2 * ℓ + 1)! : ℝ) = (2 * ℓ + 1)‼ * (2 ^ ℓ * ℓ !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
    push_cast; ring
  have hd : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N, ih with
    | 0, _ =>
      simp only [zero_add, Finset.sum_range_one, sphTerm, mul_zero, le_refl, ite_true,
        Nat.sub_zero, add_zero, sphJCoeff, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
        powerSeriesCoeffTerm, mul_one, besselSeriesCoeffA]
      rw [show 2 * ℓ + 0 + 1 = 2 * ℓ + 1 by ring, hfac]
      field_simp
    | 1, _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_one, sphTerm, sphTerm, ite_eq_left (by omega),
        ite_eq_right (by omega), add_zero]
      simp only [mul_zero, Nat.sub_zero, sphJCoeff, pow_zero, one_mul, add_zero,
        Nat.factorial_zero, Nat.cast_one, powerSeriesCoeffTerm]
      rw [show besselSeriesCoeffA ℓ η 1 = 2 * η * besselSeriesCoeffA ℓ η 0 * (2 * ℓ + 3) /
        (2 * ℓ + 2) from rfl, besselSeriesCoeffA,
        show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 1 + 1 by ring]
      have f1 : (((ℓ + 1)! : ℕ) : ℝ) = (ℓ + 1) * ℓ ! := by push_cast [Nat.factorial_succ]; ring
      have f2 : (((2 * ℓ + 1 + 1 + 1)! : ℕ) : ℝ) = (2 * ℓ + 3) * ((2 * ℓ + 2) * (2 * ℓ + 1)!) := by
        push_cast [Nat.factorial_succ]; ring
      rw [f1, f2, hfac, pow_succ]
      field_simp
    | N + 2, ih =>
      have h := sum_sphTerm_rec ℓ η N
      rw [ih N (by omega), ih (N + 1) (by omega)] at h
      rw [show powerSeriesCoeffTerm ℓ η (N + 2) = (2 * η * powerSeriesCoeffTerm ℓ η (N + 1) -
        powerSeriesCoeffTerm ℓ η N) / (((N : ℝ) + 2 * ℓ + 3) * ((N : ℝ) + 2)) from rfl]
      field_simp
      linear_combination h


/-- `F_ℓ(η,ρ)/C_ℓ(η) = ∑_n A_n ρ^{n+ℓ+1}` (DLMF 33.6.1, shifted). -/
private lemma hasSum_powerSeriesCoeffTerm (ℓ : ℕ) (η ρ : ℝ) :
    HasSum (fun n => powerSeriesCoeffTerm ℓ η n * ρ ^ (n + ℓ + 1))
      (coulombF ℓ η ρ / coulombC ℓ η) := by
  have h := (hasSum_coulombF ℓ η ρ).div_const (coulombC ℓ η)
  have hC := (coulombC_pos ℓ η).ne'
  rw [← hasSum_nat_add_iff' (ℓ + 1), Finset.sum_eq_zero (fun i hi => ?_), sub_zero] at h
  · convert h using 1
    funext n
    rw [powerSeriesCoeff, ite_eq_left (by omega), show n + (ℓ + 1) - (ℓ + 1) = n by omega,
      show n + (ℓ + 1) = n + ℓ + 1 by ring]
    field_simp
  · simp only [Finset.mem_range] at hi
    rw [powerSeriesCoeff, ite_eq_right (by omega)]
    simp

/-- The double family `a_k w(ℓ+k,m) ρ^{ℓ+k+2m+1}` behind DLMF 33.9.1. -/
private def sphFamily (ℓ : ℕ) (η ρ : ℝ) (x : ℕ × ℕ) : ℝ :=
  besselSeriesCoeffA ℓ η x.1 * sphJCoeff (ℓ + x.1) x.2 * ρ ^ (ℓ + x.1 + 2 * x.2 + 1)

/-- The double family in the spherical Bessel expansion is absolutely summable. -/
private lemma summable_sphFamily (ℓ : ℕ) (η ρ : ℝ) : Summable (sphFamily ℓ η ρ) := by
  have hA0 : 0 ≤ besselSeriesCoeffA ℓ η 0 :=
    (abs_nonneg _).trans (by simpa using abs_besselSeriesCoeffA_le ℓ η 0)
  have hB0 : (0 : ℝ) ≤ 3 * |η| + 1 := by positivity
  set A := besselSeriesCoeffA ℓ η 0
  set B := 3 * |η| + 1
  have hs := ((Real.summable_pow_div_factorial (2 * B * |ρ|)).mul_of_nonneg
    (Real.summable_pow_div_factorial (|ρ| ^ 2)) (fun _ => by positivity)
    (fun _ => by positivity)).mul_left (A * 2 ^ ℓ * |ρ| ^ (ℓ + 1))
  refine Summable.of_norm_bounded hs fun x => ?_
  obtain ⟨k, m⟩ := x
  have hA := abs_besselSeriesCoeffA_le ℓ η k
  have hW' : |sphJCoeff (ℓ + k) m| ≤ 2 ^ (ℓ + k) / (k ! * m !) := (abs_sphJCoeff_le _ m).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; omega))
  simp only [sphFamily, Real.norm_eq_abs, abs_mul, abs_pow]
  calc |besselSeriesCoeffA ℓ η k| * |sphJCoeff (ℓ + k) m| * |ρ| ^ (ℓ + k + 2 * m + 1)
      ≤ (A * B ^ k) * (2 ^ (ℓ + k) / (k ! * m !)) * |ρ| ^ (ℓ + k + 2 * m + 1) := by gcongr
    _ = A * 2 ^ ℓ * |ρ| ^ (ℓ + 1) * ((2 * B * |ρ|) ^ k / k ! * ((|ρ| ^ 2) ^ m / m !)) := by
        rw [mul_pow, mul_pow, ← pow_mul]
        field_simp
        ring

/-- **The spherical Bessel expansion of `F_ℓ`** (DLMF 33.9.1):
`F_ℓ(η,ρ) = ρ ∑_{k ≥ 0} a_k j_{ℓ+k}(ρ)`, convergent for all real `η`, `ρ`. -/
@[dlmf 33.9.E1]
theorem hasSum_coulombF_sphericalJ (ℓ : ℕ) (η ρ : ℝ) :
    HasSum (fun k : ℕ => (ρ : ℂ) * besselSeriesCoeffA ℓ η k * DLMF.Bessel.sphericalJ (ℓ + k) ρ)
      (coulombF ℓ η ρ) := by
  have hT := (summable_sphFamily ℓ η ρ).hasSum
  set T := ∑' x, sphFamily ℓ η ρ x
  have h1 : HasSum (fun k : ℕ => (ρ : ℂ) * besselSeriesCoeffA ℓ η k *
      DLMF.Bessel.sphericalJ (ℓ + k) ρ) (T : ℂ) := by
    refine (Complex.hasSum_ofReal.2 hT).prod_fiberwise fun k => ?_
    convert (hasSum_sphericalJ_coeff (ℓ + k) ρ).mul_left ((ρ : ℂ) * besselSeriesCoeffA ℓ η k)
      using 1
    funext m
    simp only [sphFamily]
    push_cast
    ring
  set G : ℕ × ℕ → ℝ := fun x => sphTerm ℓ η x.1 x.2 * ρ ^ (x.1 + ℓ + 1)
  have he : Function.Injective (fun x : ℕ × ℕ => (x.1 + 2 * x.2, x.2)) := fun x y h => by
    simp only [Prod.mk.injEq] at h; ext <;> omega
  have hG : HasSum G T := by
    refine (he.hasSum_iff fun y hy => ?_).1 ?_
    · simp only [G, sphTerm]
      rw [ite_eq_right fun h => hy ⟨(y.1 - 2 * y.2, y.2), by ext <;> simp; omega⟩, zero_mul]
    · convert hT using 1
      funext x
      simp only [Function.comp, G, sphTerm, sphFamily, ite_eq_left (Nat.le_add_left _ _),
        Nat.add_sub_cancel]
      ring_nf
  have h2 : HasSum (fun N => coulombC ℓ η * powerSeriesCoeffTerm ℓ η N * ρ ^ (N + ℓ + 1)) T := by
    refine hG.prod_fiberwise fun N => ?_
    have : HasSum (fun m => sphTerm ℓ η N m * ρ ^ (N + ℓ + 1))
        (∑ m ∈ range (N + 1), sphTerm ℓ η N m * ρ ^ (N + ℓ + 1)) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by
        simp only [Finset.mem_range] at hm
        rw [sphTerm, ite_eq_right (by omega), zero_mul]
    rwa [← Finset.sum_mul, sum_sphTerm_eq_mul] at this
  have h3 := (hasSum_powerSeriesCoeffTerm ℓ η ρ).mul_left (coulombC ℓ η)
  rw [mul_div_cancel₀ _ (coulombC_pos ℓ η).ne'] at h3
  simp only [← mul_assoc] at h3
  rwa [h2.unique h3] at h1

end SphericalBesselExpansion

/-! ### §33.9(ii) Bessel functions and modified Bessel functions -/

/-- The initial values `b_{2ℓ} = b_{2ℓ+2} = 0`, `b_{2ℓ+1} = 1` of DLMF 33.9.3–33.9.5. -/
@[dlmf 33.9.E5]
theorem besselSeriesCoeffB_initial (ℓ : ℕ) (η : ℝ) :
    besselSeriesCoeffB ℓ η (2 * ℓ) = 0 ∧ besselSeriesCoeffB ℓ η (2 * ℓ + 1) = 1 ∧
      besselSeriesCoeffB ℓ η (2 * ℓ + 2) = 0 := by
  simp [besselSeriesCoeffB, besselSeriesCoeffBTerm]

/-- **The recurrence for `b_k`** (DLMF 33.9.5): `4η²(k-2ℓ) b_{k+1} + k b_{k-1} + b_{k-2} = 0`
for `k = 2ℓ+2, 2ℓ+3, …`, `η ≠ 0`. -/
@[dlmf 33.9.E5]
theorem besselSeriesCoeffB_recurrence (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) {k : ℕ} (hk : 2 * ℓ + 2 ≤ k) :
    4 * η ^ 2 * ((k : ℝ) - 2 * ℓ) * besselSeriesCoeffB ℓ η (k + 1) +
      k * besselSeriesCoeffB ℓ η (k - 1) + besselSeriesCoeffB ℓ η (k - 2) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * ℓ + 2 + n := ⟨k - (2 * ℓ + 2), by omega⟩
  rw [besselSeriesCoeffB, besselSeriesCoeffB, besselSeriesCoeffB, ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega), show 2 * ℓ + 2 + n + 1 - 2 * ℓ = n + 3 by omega,
    show 2 * ℓ + 2 + n - 1 - 2 * ℓ = n + 1 by omega, show 2 * ℓ + 2 + n - 2 - 2 * ℓ = n by omega,
    besselSeriesCoeffBTerm]
  push_cast
  field_simp
  ring

/-! The proofs of DLMF 33.9.3–33.9.4 write `c_j = b_{2ℓ+1+j}` and show
`A_n = (2η)^n (2ℓ+1)!/(n+2ℓ+1)! ∑_{i+p=n} c_p/i!` by the recurrences 33.6.3 and 33.9.5; the double
series over `(j, m)` with `t^{k/2} I_k(2√t) = ∑_m t^{k+m}/(m!(k+m)!)` is then rearranged. -/

section BesselSeriesExpansion

open Finset

/-- The shifted coefficients `c_j = b_{2ℓ+1+j}` of DLMF 33.9.3. -/
private def besselShiftCoeff (ℓ : ℕ) (η : ℝ) (j : ℕ) : ℝ := besselSeriesCoeffBTerm ℓ η (j + 1)

/-- The recurrence `4η²(n+2) c_{n+2} = -(n+2+2ℓ) c_n - c_{n-1}` (`c_{-1} = 0`), `η ≠ 0`. -/
private lemma besselShiftCoeff_add_two (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (n : ℕ) :
    4 * η ^ 2 * ((n : ℝ) + 2) * besselShiftCoeff ℓ η (n + 2) =
      -((n + 2 + 2 * ℓ) * besselShiftCoeff ℓ η n +
        (if n = 0 then 0 else besselShiftCoeff ℓ η (n - 1))) := by
  have h : 4 * η ^ 2 * ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [besselShiftCoeff, besselSeriesCoeffBTerm]
  rcases n with _ | m
  · simp only [besselSeriesCoeffBTerm, ↓reduceIte]
    field_simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    field_simp

/-- The convolution `E_n = ∑_{i+p=n} c_p/i!`. -/
private def besselShiftConv (ℓ : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ antidiagonal n, (x.1 ! : ℝ)⁻¹ * besselShiftCoeff ℓ η x.2

/-- `(i+1)/(i+1)! = 1/i!`. -/
private lemma inv_factorial_succ_mul (i : ℕ) : ((i : ℝ) + 1) * ((i + 1)! : ℝ)⁻¹ = (i ! : ℝ)⁻¹ := by
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- An auxiliary identity for `besselShiftConv_add_two`. -/
private lemma besselShiftConv_mul_index_eq (ℓ : ℕ) (η : ℝ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, (x.1 : ℝ) * (x.1 ! : ℝ)⁻¹ * besselShiftCoeff ℓ η x.2 =
      ∑ x ∈ antidiagonal n, (x.1 ! : ℝ)⁻¹ *
        (if x.2 = 0 then 0 else besselShiftCoeff ℓ η (x.2 - 1)) := by
  rcases n with _ | m
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, zero_add, ↓reduceIte, mul_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← inv_factorial_succ_mul x.1]

/-- The recurrence `4η²(n+2) E_{n+2} = 4η² E_{n+1} - (n+2+2ℓ) E_n`, `η ≠ 0`. -/
private lemma besselShiftConv_add_two (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (n : ℕ) :
    4 * η ^ 2 * ((n : ℝ) + 2) * besselShiftConv ℓ η (n + 2) =
      4 * η ^ 2 * besselShiftConv ℓ η (n + 1) - (n + 2 + 2 * ℓ) * besselShiftConv ℓ η n := by
  have h1 : ((n : ℝ) + 2) * besselShiftConv ℓ η (n + 2) =
      ∑ x ∈ antidiagonal (n + 2), (x.1 : ℝ) * (x.1 ! : ℝ)⁻¹ * besselShiftCoeff ℓ η x.2 +
      ∑ x ∈ antidiagonal (n + 2), (x.1 ! : ℝ)⁻¹ * ((x.2 : ℝ) * besselShiftCoeff ℓ η x.2) := by
    rw [besselShiftConv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : (x.1 : ℝ) + x.2 = n + 2 := by
      rw [mem_antidiagonal] at hx; exact_mod_cast hx
    rw [← hx']
    ring
  have h2 : ∑ x ∈ antidiagonal (n + 2), (x.1 : ℝ) * (x.1 ! : ℝ)⁻¹ * besselShiftCoeff ℓ η x.2 =
      besselShiftConv ℓ η (n + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ, besselShiftConv]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    rw [inv_factorial_succ_mul]
  have hc1 : besselShiftCoeff ℓ η 1 = 0 := rfl
  have h3 : 4 * η ^ 2 * ∑ x ∈ antidiagonal (n + 2),
        (x.1 ! : ℝ)⁻¹ * ((x.2 : ℝ) * besselShiftCoeff ℓ η x.2) =
      ∑ x ∈ antidiagonal n, (x.1 ! : ℝ)⁻¹ * (-((x.2 + 2 + 2 * ℓ) * besselShiftCoeff ℓ η x.2 +
        (if x.2 = 0 then 0 else besselShiftCoeff ℓ η (x.2 - 1)))) := by
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, hc1, Nat.cast_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← besselShiftCoeff_add_two ℓ hη]
    push_cast
    ring
  have h4 : ∑ x ∈ antidiagonal n, (x.1 ! : ℝ)⁻¹ * (-((x.2 + 2 + 2 * ℓ) * besselShiftCoeff ℓ η x.2 +
        (if x.2 = 0 then 0 else besselShiftCoeff ℓ η (x.2 - 1)))) =
      -((n + 2 + 2 * ℓ) * besselShiftConv ℓ η n) +
        (∑ x ∈ antidiagonal n, (x.1 : ℝ) * (x.1 ! : ℝ)⁻¹ * besselShiftCoeff ℓ η x.2 -
          ∑ x ∈ antidiagonal n, (x.1 ! : ℝ)⁻¹ *
            (if x.2 = 0 then 0 else besselShiftCoeff ℓ η (x.2 - 1))) := by
    simp only [besselShiftConv, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : (x.2 : ℝ) = n - x.1 := by
      rw [mem_antidiagonal] at hx
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, hx]
    rw [hx']
    ring
  rw [besselShiftConv_mul_index_eq, sub_self, add_zero] at h4
  linear_combination 4 * η ^ 2 * h1 + 4 * η ^ 2 * h2 + h3 + h4

/-- `A_n = (2η)^n (2ℓ+1)!/(n+2ℓ+1)! E_n` (DLMF 33.6.3 against 33.9.5). -/
private lemma powerSeriesCoeffTerm_eq_besselShiftConv (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (n : ℕ) :
    powerSeriesCoeffTerm ℓ η n =
      (2 * η) ^ n * (2 * ℓ + 1)! / (n + 2 * ℓ + 1)! * besselShiftConv ℓ η n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      simp [powerSeriesCoeffTerm, besselShiftConv, besselShiftCoeff, besselSeriesCoeffBTerm]
      exact (div_self (by positivity)).symm
    | 1, _ =>
      simp only [powerSeriesCoeffTerm, besselShiftConv, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, besselShiftCoeff,
        besselSeriesCoeffBTerm, zero_add]
      have f1 : ((1 + 2 * ℓ + 1)! : ℝ) = (2 * ℓ + 2) * (2 * ℓ + 1)! := by
        rw [show 1 + 2 * ℓ + 1 = 2 * ℓ + 1 + 1 by ring]; push_cast [Nat.factorial_succ]; ring
      rw [f1]
      field_simp
      ring
    | k + 2, ih =>
      have hD := besselShiftConv_add_two ℓ hη k
      rw [powerSeriesCoeffTerm, ih (k + 1) (by omega), ih k (by omega)]
      have e1 : k + 1 + 2 * ℓ + 1 = k + 2 * ℓ + 1 + 1 := by ring
      have e2 : k + 2 + 2 * ℓ + 1 = k + 2 * ℓ + 1 + 1 + 1 := by ring
      have f1 : ((k + 2 * ℓ + 1 + 1)! : ℝ) = (k + 2 * ℓ + 2) * (k + 2 * ℓ + 1)! := by
        push_cast [Nat.factorial_succ]; ring
      have f2 : ((k + 2 * ℓ + 1 + 1 + 1)! : ℝ) =
          (k + 2 * ℓ + 3) * ((k + 2 * ℓ + 2) * (k + 2 * ℓ + 1)!) := by
        rw [← f1]; push_cast [Nat.factorial_succ]; ring
      rw [e1, e2, f2, f1]
      have hD' : besselShiftConv ℓ η (k + 2) = (4 * η ^ 2 * besselShiftConv ℓ η (k + 1) -
          (k + 2 + 2 * ℓ) * besselShiftConv ℓ η k) / (4 * η ^ 2 * ((k : ℝ) + 2)) := by
        field_simp; linear_combination hD
      rw [hD']
      field_simp
      ring

/-- `|c_j| ≤ (1 + (ℓ+1)/η²)^j`. -/
private lemma abs_besselShiftCoeff_le (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (n : ℕ) :
    |besselShiftCoeff ℓ η n| ≤ (1 + (ℓ + 1) / η ^ 2) ^ n := by
  set K := 1 + ((ℓ : ℝ) + 1) / η ^ 2 with hKdef
  have hη2 : 0 < η ^ 2 := by positivity
  have hK1 : 1 ≤ K := by
    simp only [hKdef]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ ℓ + 1) hη2.le]
  have hKη : (ℓ : ℝ) + 1 ≤ η ^ 2 * K := by
    rw [hKdef, mul_add, mul_one, mul_div_cancel₀ _ hη2.ne']; linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [besselShiftCoeff, besselSeriesCoeffBTerm]
    | 1, _ => simp only [besselShiftCoeff, besselSeriesCoeffBTerm, abs_zero]; positivity
    | k + 2, ih =>
      have hA := ih k (by omega)
      have hB : |if k = 0 then 0 else besselShiftCoeff ℓ η (k - 1)| ≤ K ^ k := by
        split_ifs
        · simp only [abs_zero]; positivity
        · exact (ih (k - 1) (by omega)).trans (pow_le_pow_right₀ hK1 (by omega))
      have hpos : (0 : ℝ) < 4 * η ^ 2 * ((k : ℝ) + 2) := by positivity
      have h1 : 4 * η ^ 2 * ((k : ℝ) + 2) * |besselShiftCoeff ℓ η (k + 2)| ≤
          (k + 3 + 2 * ℓ) * K ^ k := by
        rw [← abs_of_pos hpos, ← abs_mul, besselShiftCoeff_add_two ℓ hη, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 2 + 2 * ℓ)]
        nlinarith [abs_nonneg (besselShiftCoeff ℓ η k)]
      have h2 : ((k : ℝ) + 3 + 2 * ℓ) ≤ 4 * η ^ 2 * ((k : ℝ) + 2) * K ^ 2 := by
        have : (ℓ : ℝ) + 1 ≤ η ^ 2 * K ^ 2 := by nlinarith
        nlinarith
      refine le_of_mul_le_mul_left (h1.trans ?_) hpos
      rw [pow_add]
      nlinarith [pow_pos (zero_lt_one.trans_le hK1) k]

/-- The double series behind DLMF 33.9.3–33.9.4, indexed by `(n, j)` with `n = m + j`. -/
private def besselShiftFamily (ℓ : ℕ) (η x : ℝ) (y : ℕ × ℕ) : ℝ :=
  if y.2 ≤ y.1 then besselShiftCoeff ℓ η y.2 * x ^ (y.1 + 2 * ℓ + 1) /
    ((y.1 - y.2)! * (y.1 + 2 * ℓ + 1)!) else 0

/-- A summable bound for `besselShiftFamily`. -/
private lemma abs_besselShiftFamily_le (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (x : ℝ) (y : ℕ × ℕ) :
    |besselShiftFamily ℓ η x y| ≤ (2 * ((1 + (ℓ + 1) / η ^ 2) * (|x| + 1))) ^ y.1 / y.1 ! *
      (|x| + 1) ^ (2 * ℓ + 1) * (1 / 2 : ℝ) ^ y.2 := by
  obtain ⟨n, j⟩ := y
  simp only [besselShiftFamily]
  split_ifs with hjn
  swap
  · simp only [abs_zero]; positivity
  set K := 1 + ((ℓ : ℝ) + 1) / η ^ 2 with hKdef
  have hK1 : 1 ≤ K := by
    simp only [hKdef]; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ ℓ + 1) (sq_nonneg η)]
  have h1 : |besselShiftCoeff ℓ η j| ≤ K ^ n :=
    (abs_besselShiftCoeff_le ℓ hη j).trans (pow_le_pow_right₀ hK1 hjn)
  have h2 : |x| ^ (n + 2 * ℓ + 1) ≤ (|x| + 1) ^ n * (|x| + 1) ^ (2 * ℓ + 1) := by
    rw [← pow_add, show n + 2 * ℓ + 1 = n + (2 * ℓ + 1) by ring]
    gcongr
    linarith
  have h3 : (n ! : ℝ) ≤ (n - j)! * (n + 2 * ℓ + 1)! := by
    have := Nat.factorial_le (show n ≤ n + 2 * ℓ + 1 by omega)
    have h1' : (1 : ℝ) ≤ (n - j)! := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc (n ! : ℝ) ≤ (n + 2 * ℓ + 1)! := by exact_mod_cast this
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1'
  have h4 : (1 : ℝ) ≤ 2 ^ n * (1 / 2 : ℝ) ^ j := by
    calc (1 : ℝ) = 2 ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjn) (by positivity)
  rw [abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n - j)! : ℝ) * (n + 2 * ℓ + 1)!)]
  calc |besselShiftCoeff ℓ η j| * |x| ^ (n + 2 * ℓ + 1) / (((n - j)! : ℝ) * (n + 2 * ℓ + 1)!)
      ≤ K ^ n * ((|x| + 1) ^ n * (|x| + 1) ^ (2 * ℓ + 1)) / n ! := by
        gcongr
      _ ≤ K ^ n * ((|x| + 1) ^ n * (|x| + 1) ^ (2 * ℓ + 1)) / n ! * (2 ^ n * (1 / 2 : ℝ) ^ j) :=
        le_mul_of_one_le_right (by positivity) h4
      _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The double series is absolutely summable. -/
private lemma summable_besselShiftFamily (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    Summable (besselShiftFamily ℓ η x) := by
  have ha : Summable fun n : ℕ => (2 * ((1 + (ℓ + 1) / η ^ 2) * (|x| + 1))) ^ n / n ! *
      (|x| + 1) ^ (2 * ℓ + 1) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb := ha.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
  exact Summable.of_norm_bounded hb fun y => abs_besselShiftFamily_le ℓ hη x y

/-- The sum over `j` at fixed `n` of `besselShiftFamily` is
`A_n ρ^{n+ℓ+1} (2η)^{2ℓ+1} ρ^ℓ/(2ℓ+1)!`. -/
private lemma hasSum_besselShiftFamily_fiber (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (ρ : ℝ) (n : ℕ) :
    HasSum (fun j : ℕ => besselShiftFamily ℓ η (2 * η * ρ) (n, j))
      (powerSeriesCoeffTerm ℓ η n * ρ ^ (n + ℓ + 1) *
        ((2 * η) ^ (2 * ℓ + 1) * ρ ^ ℓ / (2 * ℓ + 1)!)) := by
  have hsupp : ∀ j ∉ range (n + 1), besselShiftFamily ℓ η (2 * η * ρ) (n, j) = 0 := by
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp only [besselShiftFamily, ite_eq_right_iff]
    intro h
    omega
  suffices heq : powerSeriesCoeffTerm ℓ η n * ρ ^ (n + ℓ + 1) *
      ((2 * η) ^ (2 * ℓ + 1) * ρ ^ ℓ / (2 * ℓ + 1)!) =
      ∑ j ∈ range (n + 1), besselShiftFamily ℓ η (2 * η * ρ) (n, j) from
    heq ▸ hasSum_sum_of_ne_finset_zero hsupp
  rw [powerSeriesCoeffTerm_eq_besselShiftConv ℓ hη, besselShiftConv,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simp at hj; omega
  simp only [Prod.swap, besselShiftFamily, hjn, ↓reduceIte]
  field_simp
  ring

/-- The rearranged double series behind DLMF 33.9.3–33.9.4: if
`V j = ∑_m x^{m+j+2ℓ+1}/(m!(m+j+2ℓ+1)!)` with `x = 2ηρ`, then
`∑_j c_j V j = F_ℓ(η,ρ) (2η)^{2ℓ+1} ρ^ℓ/(C_ℓ(η) (2ℓ+1)!)`. -/
private lemma hasSum_besselShift (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (ρ : ℝ) (V : ℕ → ℂ)
    (hV : ∀ j, HasSum (fun m : ℕ => (((2 * η * ρ) ^ (m + j + 2 * ℓ + 1) /
      (m ! * (m + j + 2 * ℓ + 1)!) : ℝ) : ℂ)) (V j)) :
    HasSum (fun j => (besselShiftCoeff ℓ η j : ℂ) * V j)
      ((coulombF ℓ η ρ / coulombC ℓ η * ((2 * η) ^ (2 * ℓ + 1) * ρ ^ ℓ / (2 * ℓ + 1)!) : ℝ) :
        ℂ) := by
  set x := 2 * η * ρ
  set Q := (2 * η) ^ (2 * ℓ + 1) * ρ ^ ℓ / (2 * ℓ + 1)!
  have hS : ∀ j, HasSum (fun m : ℕ => x ^ (m + j + 2 * ℓ + 1) / (m ! * (m + j + 2 * ℓ + 1)!))
      (∑' m : ℕ, x ^ (m + j + 2 * ℓ + 1) / (m ! * (m + j + 2 * ℓ + 1)!)) :=
    fun j => (Complex.summable_ofReal.1 (hV j).summable).hasSum
  have hVS : ∀ j, V j = ((∑' m : ℕ, x ^ (m + j + 2 * ℓ + 1) /
      (m ! * (m + j + 2 * ℓ + 1)!) : ℝ) : ℂ) :=
    fun j => (hV j).unique (Complex.hasSum_ofReal.2 (hS j))
  simp only [hVS, ← Complex.ofReal_mul]
  refine Complex.hasSum_ofReal.2 ?_
  have hG := summable_besselShiftFamily ℓ hη x
  have hF := hasSum_powerSeriesCoeffTerm ℓ η ρ
  have htot : ∑' y, besselShiftFamily ℓ η x y = coulombF ℓ η ρ / coulombC ℓ η * Q :=
    (hG.hasSum.prod_fiberwise (hasSum_besselShiftFamily_fiber ℓ hη ρ)).unique (hF.mul_right Q)
  let ψ : ℕ × ℕ → ℕ × ℕ := fun y => (y.2 + y.1, y.1)
  have hinj : Function.Injective ψ := by
    rintro ⟨j, m⟩ ⟨j', m'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  have hT : HasSum (besselShiftFamily ℓ η x ∘ ψ) (∑' y, besselShiftFamily ℓ η x y) := by
    refine (hinj.hasSum_iff fun y hy => ?_).2 hG.hasSum
    obtain ⟨n, j⟩ := y
    simp only [besselShiftFamily]
    refine ite_eq_right fun hjn => absurd ⟨(j, n - j), ?_⟩ hy
    simp only [ψ, Nat.sub_add_cancel hjn]
  rw [← htot]
  refine hT.prod_fiberwise fun j => ?_
  convert (hS j).mul_left (besselShiftCoeff ℓ η j) using 1
  funext m
  simp only [Function.comp_apply, ψ, besselShiftFamily, Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel]
  ring

/-- The series `y^k ₀F̃₁(;k+1;y) = ∑_m y^{m+k}/(m!(m+k)!)`. -/
private lemma hasSum_pow_mul_regularized0F1 (k : ℕ) (y : ℝ) :
    HasSum (fun m : ℕ => ((y ^ (m + k) / (m ! * (m + k)!) : ℝ) : ℂ))
      ((y : ℂ) ^ k * regularizedHGFun (∅ : Multiset ℂ) {((k + 1 : ℕ) : ℂ)} y) := by
  convert (hasSum_regularized0F1 ((k + 1 : ℕ) : ℂ) y).mul_left ((y : ℂ) ^ k) using 1
  funext m
  rw [regularizedHGFunCoeff_empty, show ((k + 1 : ℕ) : ℂ) + m = ((m + k : ℕ) : ℂ) + 1 by
    push_cast; ring, Complex.Gamma_nat_eq_factorial]
  push_cast
  ring

/-- `(√t)^k I_k(2√t) = t^k ₀F̃₁(;k+1;t)` for `t ≥ 0`. -/
private lemma sqrt_pow_mul_besselI {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((Real.sqrt t ^ k : ℝ) : ℂ) * besselI k (2 * Real.sqrt t) =
      (t : ℂ) ^ k * regularizedHGFun (∅ : Multiset ℂ) {((k + 1 : ℕ) : ℂ)} t := by
  have hs : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  rw [besselI, show (2 * (Real.sqrt t : ℂ)) / 2 = Real.sqrt t by ring, cpow_natCast,
    show (2 * (Real.sqrt t : ℂ)) ^ 2 / 4 = (Real.sqrt t : ℂ) ^ 2 by ring, hs, ← mul_assoc,
    Complex.ofReal_pow, ← mul_pow, ← pow_two, hs]
  push_cast
  ring_nf

/-- `(√t)^k J_k(2√t) = t^k ₀F̃₁(;k+1;-t)` for `t ≥ 0`. -/
private lemma sqrt_pow_mul_besselJ {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((Real.sqrt t ^ k : ℝ) : ℂ) * Complex.besselJ k (2 * Real.sqrt t) =
      (t : ℂ) ^ k * regularizedHGFun (∅ : Multiset ℂ) {((k + 1 : ℕ) : ℂ)} (-t) := by
  have hs : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = t := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  rw [Complex.besselJ, show (2 * (Real.sqrt t : ℂ)) / 2 = Real.sqrt t by ring, cpow_natCast, hs,
    ← mul_assoc, Complex.ofReal_pow, ← mul_pow, ← pow_two, hs, Multiset.empty_eq_zero]
  push_cast
  ring_nf

/-- `b_{j+2ℓ+1} = c_j`. -/
private lemma besselSeriesCoeffB_add (ℓ : ℕ) (η : ℝ) (j : ℕ) :
    besselSeriesCoeffB ℓ η (j + (2 * ℓ + 1)) = besselShiftCoeff ℓ η j := by
  rw [besselSeriesCoeffB, ite_eq_left (by omega), besselShiftCoeff,
    show j + (2 * ℓ + 1) - 2 * ℓ = j + 1 by omega]

end BesselSeriesExpansion

/-- **The `I`-Bessel expansion of `F_ℓ`** (DLMF 33.9.3), `η > 0`, `ρ > 0`, `t = 2ηρ`:
`F_ℓ(η,ρ) = C_ℓ(η) (2ℓ+1)!/(2η)^{2ℓ+1} ρ^{-ℓ} ∑_{k ≥ 2ℓ+1} b_k t^{k/2} I_k(2√t)`. -/
@[dlmf 33.9.E3]
theorem coulombF_eq_besselI_series (ℓ : ℕ) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    HasSum (fun k : ℕ => if 2 * ℓ + 1 ≤ k then
        (besselSeriesCoeffB ℓ η k * Real.sqrt (2 * η * ρ) ^ k : ℝ) *
          besselI k (2 * Real.sqrt (2 * η * ρ)) else 0)
      ((coulombF ℓ η ρ : ℂ) /
        ((coulombC ℓ η * (2 * ℓ + 1)! / (2 * η) ^ (2 * ℓ + 1) * (ρ ^ ℓ)⁻¹ : ℝ) : ℂ)) := by
  have ht : 0 ≤ 2 * η * ρ := by positivity
  have hcore := hasSum_besselShift ℓ hη.ne' ρ _ fun j => by
    simpa only [add_assoc] using hasSum_pow_mul_regularized0F1 (j + (2 * ℓ + 1)) (2 * η * ρ)
  rw [← hasSum_nat_add_iff' (2 * ℓ + 1), Finset.sum_eq_zero (fun i hi => ?_), sub_zero]
  · convert hcore using 1
    · funext j
      rw [ite_eq_left (by omega), besselSeriesCoeffB_add, Complex.ofReal_mul, mul_assoc,
        sqrt_pow_mul_besselI ht]
      simp only [add_assoc]
    · push_cast
      field_simp [(coulombC_pos ℓ η).ne']
  · simp only [Finset.mem_range] at hi
    exact ite_eq_right (by omega)

/-- **The `J`-Bessel expansion of `F_ℓ`** (DLMF 33.9.4, corrected), `η < 0`, `ρ > 0`,
`t = 2|η|ρ`: `F_ℓ(η,ρ) = C_ℓ(η) (2ℓ+1)!/(2|η|)^{2ℓ+1} ρ^{-ℓ}
∑_{k ≥ 2ℓ+1} (-1)^{k+1} b_k t^{k/2} J_k(2√t)`. DLMF prints the sum without the factor
`(-1)^{k+1}`, which is false (see the module docstring). -/
@[dlmf 33.9.E4]
theorem coulombF_eq_besselJ_series (ℓ : ℕ) {η ρ : ℝ} (hη : η < 0) (hρ : 0 < ρ) :
    HasSum (fun k : ℕ => if 2 * ℓ + 1 ≤ k then
        ((-1) ^ (k + 1) * besselSeriesCoeffB ℓ η k * Real.sqrt (2 * |η| * ρ) ^ k : ℝ) *
          Complex.besselJ k (2 * Real.sqrt (2 * |η| * ρ)) else 0)
      ((coulombF ℓ η ρ : ℂ) /
        ((coulombC ℓ η * (2 * ℓ + 1)! / (2 * |η|) ^ (2 * ℓ + 1) * (ρ ^ ℓ)⁻¹ : ℝ) : ℂ)) := by
  have ht : 0 ≤ 2 * |η| * ρ := by positivity
  have htx : ((2 * |η| * ρ : ℝ) : ℂ) = -((2 * η * ρ : ℝ) : ℂ) := by
    rw [abs_of_neg hη]; push_cast; ring
  have hcore := (hasSum_besselShift ℓ hη.ne ρ _ fun j => by
    simpa only [add_assoc] using hasSum_pow_mul_regularized0F1 (j + (2 * ℓ + 1)) (2 * η * ρ)).neg
  rw [← hasSum_nat_add_iff' (2 * ℓ + 1), Finset.sum_eq_zero (fun i hi => ?_), sub_zero]
  · convert hcore using 1
    · funext j
      rw [ite_eq_left (by omega), besselSeriesCoeffB_add, Complex.ofReal_mul, mul_assoc,
        sqrt_pow_mul_besselJ ht, htx, neg_neg, neg_pow, pow_succ]
      set X : ℂ := ((2 * η * ρ : ℝ) : ℂ)
      simp only [add_assoc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one]
      have h1 : ((-1 : ℂ) ^ (j + (2 * ℓ + 1))) * (-1) ^ (j + (2 * ℓ + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (-(besselShiftCoeff ℓ η j : ℂ) * X ^ (j + (2 * ℓ + 1)) *
        regularizedHGFun ∅ {((j + (2 * ℓ + (1 + 1)) : ℕ) : ℂ)} X) * h1
    · rw [abs_of_neg hη, show 2 * -η = -(2 * η) by ring, Odd.neg_pow ⟨ℓ, rfl⟩]
      push_cast
      field_simp [(coulombC_pos ℓ η).ne']
  · simp only [Finset.mem_range] at hi
    exact ite_eq_right (by omega)

/-- **The `K`-Bessel asymptotic form of `G_ℓ`** (DLMF 33.9.6–33.9.7): as `η → +∞` with `ρ > 0`
fixed, `G_ℓ(η,ρ) ∼ ρ^{-ℓ}/((ℓ+1/2) λ_ℓ(η) C_ℓ(η)) ∑_{k ≥ 2ℓ+1} (-1)^k b_k t^{k/2} K_k(2√t)`
with `λ_ℓ(η) ∼ ∑_{k ≥ 2ℓ+1} (-1)^k (k-1)! b_k`. Both series are asymptotic in `η`; the
statement takes the same number `N + 1` of terms in each, for every `N`. -/
@[dlmf 33.9.E6, dlmf 33.9.E7]
theorem coulombG_isEquivalent_besselK (ℓ N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun η : ℝ => (coulombG ℓ η ρ : ℂ)) ~[atTop]
      (fun η => (((ρ ^ ℓ)⁻¹ / ((ℓ + 1 / 2) *
          (∑ k ∈ Finset.Icc (2 * ℓ + 1) (2 * ℓ + 1 + N),
            (-1) ^ k * ((k - 1)! : ℝ) * besselSeriesCoeffB ℓ η k) * coulombC ℓ η) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (2 * ℓ + 1) (2 * ℓ + 1 + N),
          ((-1) ^ k * besselSeriesCoeffB ℓ η k * Real.sqrt (2 * η * ρ) ^ k : ℝ) *
            besselK k (2 * Real.sqrt (2 * η * ρ))) := by
  sorry

end DLMF.Coulomb
