/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Applications
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Vandermonde

import DLMF.Selberg.ConstrainedDiscriminant
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Electrostatic extrema and traces of totally positive algebraic integers

Andrews, Askey and Roy, *Special Functions*, §§8.5–8.7. Root discriminants here
are products of squared root differences, without a leading-coefficient factor.
The trace statements retain squarefreeness or irreducibility explicitly.

## Main definitions

* `jacobiElectrostaticProduct`: `∏ᵢ xᵢ^p (1-xᵢ)^q ∏_{i<j} |xᵢ - xⱼ|` on the unit cube.

## Main results

* `jacobiElectrostaticProduct_maximizes_iff`, `jacobiElectrostaticProduct_sq_maximum`: the
  maximizers are the zero sets of Jacobi polynomials, and the value of the maximum (AAR
  Theorems 8.5.1–8.5.2).
* `laguerreElectrostaticProduct_maximizes_iff`, `hermiteElectrostaticProduct_maximizes_iff`:
  the Laguerre and Hermite equilibria (AAR Theorems 8.5.4–8.5.5).
* `existsUnique_siegelParameter`, `siegel_inequality`, `discriminant_le_mean_pow`: Siegel's
  parameter, Siegel's refinement of the arithmetic–geometric mean inequality and Schur's
  trace–discriminant inequality (AAR Theorem 8.6.2, Corollary 8.6.4).
* `eventually_trace_gt_siegelConstant`, `trace_gt_three_halves`: Siegel's lower bounds for traces
  of totally positive algebraic integers (AAR Theorems 8.6.5 and 8.6.7).
* `prod_unitCircle_dist_le`, `prod_unitCircle_dist_eq_iff`: equally spaced points maximize the
  product of distances on the unit circle (AAR Theorem 8.7.1).

The electrostatic theorems are proved by Stieltjes' concavity argument (namespace
`Electrostatic` in `DLMF.Selberg.ConstrainedDiscriminant`): on each chamber of injective
configurations the logarithm of the energy is concave, the zeros of the classical polynomial
satisfy the equilibrium equations (from the differential equation), so they are the strict
maximum there, and the chambers are permuted into each other. The value of the Jacobi maximum
follows from the discriminant of the Jacobi polynomial (AAR Theorem 8.5.3) and its values at
`±1`.
`existsUnique_siegelParameter` and the unit-circle results are proved (the latter by Hadamard's
inequality for the Vandermonde matrix, from TauCeti). `siegel_inequality` and
`discriminant_le_mean_pow` are proved from Lemma 8.6.3
(`siegelDiscriminant_le_laguerre_maximum`): for Siegel's inequality, the Laguerre parameter `t`
of the configuration satisfies `P_n(t) ≤ P_n(μ)`, so `t ≤ μ` and `Q_n(μ) ≤ Q_n(t)`, with
equality `(∏ xᵢ) Q_n(t) = ((∑ xᵢ)/n)ⁿ`. For Theorem 8.6.5
(`eventually_trace_gt_siegelConstant`) the discriminant of the roots is at least `1` (it is, up
to sign, the resultant of the polynomial and its derivative, a nonzero integer) and so is their
product; the Laguerre electrostatic maximum then gives, for every `t > 0`,
`(N / ∑ xᵢ)^N ≤ ((t)_n)^t ∏_{j=1}^n j^j (t+j-1)^{j-1}` with `N = n(t+n-1)`, and the choice
`t = θn` together with the comparison of `∑ y log y` with `∫ y log y` gives the bound. Theorem
8.6.7 is admitted.
-/

public section

open Polynomial Finset
open scoped Real

noncomputable section

namespace DLMF.Selberg

/-- The Jacobi electrostatic product on the unit cube. Andrews–Askey–Roy,
*Special Functions*, Theorem 8.5.1, p. 415. -/
@[expose]
def jacobiElectrostaticProduct {n : ℕ} (p q : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, x i ^ p * (1 - x i) ^ q) *
    ∏ i, ∏ j, if i < j then |x i - x j| else 1

/-- The Jacobi electrostatic product, unfolded. -/
theorem jacobiElectrostaticProduct_def {n : ℕ} (p q : ℝ) (x : Fin n → ℝ) :
    jacobiElectrostaticProduct p q x = (∏ i, x i ^ p * (1 - x i) ^ q) *
      ∏ i, ∏ j, if i < j then |x i - x j| else 1 := rfl


/-- The maximizing configurations are exactly the Jacobi zero sets, including permutations.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.1, p. 415. -/
theorem jacobiElectrostaticProduct_maximizes_iff {n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      jacobiElectrostaticProduct p q y ≤ jacobiElectrostaticProduct p q x) ↔
      Function.Injective x ∧ ∀ i,
        DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ) (2 * q - 1 : ℂ)
          n (1 - 2 * (x i : ℂ)) = 0 := by
  obtain ⟨ξ, hξ, hξI, hroots, heq⟩ := Electrostatic.jacobi_zeros_equilibrium hp hq n
  have h := Electrostatic.energy_maximizes_iff (D := Set.Icc 0 1) (I := Set.Ioo 0 1)
    (w := fun t => t ^ p * (1 - t) ^ q) (L := fun t => p / t + q / (t - 1)) Set.Ioo_subset_Icc_self
    (fun t ht => mul_pos (Real.rpow_pos_of_pos ht.1 p)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) q))
    (fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) hne => ⟨lt_of_le_of_ne ht.1 (by
      rintro rfl; exact hne (by simp [Real.zero_rpow hp.ne'])), lt_of_le_of_ne ht.2 (by
      rintro rfl; exact hne (by simp [Real.zero_rpow hq.ne']))⟩)
    (fun x hx y hy => Electrostatic.jacobi_concave hp hq hx hy) hξ hξI heq (x := x) hx
  simp only [jacobiElectrostaticProduct_def]
  rw [h]
  simp only [hroots]

/-- Exact maximum of the squared Jacobi electrostatic product.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.2, p. 417. -/
theorem jacobiElectrostaticProduct_sq_maximum {n : ℕ} (hn : 0 < n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
        jacobiElectrostaticProduct p q y ≤ jacobiElectrostaticProduct p q x) ∧
      jacobiElectrostaticProduct p q x ^ 2 =
        ∏ j ∈ Icc 1 n,
          (2 * p + j - 1) ^ (2 * p + j - 1) *
            (2 * q + j - 1) ^ (2 * q + j - 1) * (j : ℝ) ^ j /
            (2 * p + 2 * q + n + j - 2) ^ (2 * p + 2 * q + n + j - 2) := by
  obtain ⟨ξ, hξ, hξI, hroots, -⟩ := Electrostatic.jacobi_zeros_equilibrium hp hq n
  have hroot : ∀ i, DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ)
      (2 * q - 1 : ℂ) n (1 - 2 * (ξ i : ℂ)) = 0 := fun i => (hroots _).2 ⟨i, rfl⟩
  refine ⟨ξ, fun i => Set.Ioo_subset_Icc_self (hξI i),
    (jacobiElectrostaticProduct_maximizes_iff hp hq
      fun i => Set.Ioo_subset_Icc_self (hξI i)).2 ⟨hξ.injective, hroot⟩, ?_⟩
  obtain ⟨hP1, hP2⟩ := Electrostatic.jacobi_prod_zeros hp hq hξ.injective hroot
  have hD := Electrostatic.jacobi_disc_zeros hp hq hξ.injective hroot
  have hpair : (∏ i, ∏ j, if i < j then |ξ i - ξ j| else 1) ^ 2 =
      ∏ i, ∏ j, if i < j then (ξ i - ξ j) ^ 2 else 1 := by
    rw [← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [sq_abs]
  have h0 : ∀ i, 0 ≤ ξ i := fun i => (hξI i).1.le
  have h1 : ∀ i, 0 ≤ 1 - ξ i := fun i => by linarith [(hξI i).2]
  have hw : (∏ i, ξ i ^ p * (1 - ξ i) ^ q) ^ 2 =
      (∏ i, ξ i) ^ (2 * p) * (∏ i, (1 - ξ i)) ^ (2 * q) := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ => h0 i), ← Real.finsetProd_rpow _ _ (fun i _ => h1 i),
      ← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (h0 i),
      ← Real.rpow_mul (h1 i), mul_comm p, mul_comm q]
    norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hApos : 0 < (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) :=
    ascPochhammer_pos n _ (by linarith)
  have hx1 : ∏ i, ξ i = (ascPochhammer ℝ n).eval (2 * p) /
      (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) := by
    rw [eq_div_iff hApos.ne', hP1]
  have hx2 : ∏ i, (1 - ξ i) = (ascPochhammer ℝ n).eval (2 * q) /
      (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) := by
    rw [eq_div_iff hApos.ne', hP2]
  have hk : ∀ k ∈ range n, (0 : ℝ) ≤ k := fun k _ => k.cast_nonneg
  rw [jacobiElectrostaticProduct_def, mul_pow, hw, hpair, hD, hx1, hx2,
    Electrostatic.prod_Icc_one_eq_prod_range_succ, eval_ascPochhammer_eq_prod,
    eval_ascPochhammer_eq_prod, eval_ascPochhammer_eq_prod, ← prod_div_distrib, ← prod_div_distrib,
    ← Real.finsetProd_rpow _ _ (fun k hk' => div_nonneg (by linarith [hk k hk'])
      (by linarith [hk k hk'])),
    ← Real.finsetProd_rpow _ _ (fun k hk' => div_nonneg (by linarith [hk k hk'])
      (by linarith [hk k hk'])),
    Fin.prod_univ_eq_prod_range (fun k : ℕ => ((k : ℝ) + 1) ^ (k + 1) *
      ((k : ℝ) + 1 + (2 * p - 1)) ^ k * ((k : ℝ) + 1 + (2 * q - 1)) ^ k /
        ((n : ℝ) + k + 1 + (2 * p - 1) + (2 * q - 1)) ^ (n + k - 1)) n,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => Electrostatic.jacobi_sq_factor hp hq hn

/-- Laguerre electrostatic equilibrium on the positive half-line.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.4, p. 418. -/
theorem laguerreElectrostaticProduct_maximizes_iff {n : ℕ}
    {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
      (∏ i, y i ^ p * Real.exp (-y i)) *
          (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, x i ^ p * Real.exp (-x i)) *
          (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i,
        DLMF.OrthogonalPolynomials.laguerrePolynomialL (2 * p - 1 : ℂ) n
          (2 * (x i : ℂ)) = 0 := by
  obtain ⟨ξ, hξ, hξpos, hroots, heq⟩ := Electrostatic.laguerre_zeros_equilibrium hp n
  have h := Electrostatic.energy_maximizes_iff (D := Set.Ici 0) (I := Set.Ioi 0)
    (w := fun t => t ^ p * Real.exp (-t)) (L := fun t => p / t - 1) Set.Ioi_subset_Ici_self
    (fun t ht => mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos _))
    (fun t (ht : 0 ≤ t) hne => lt_of_le_of_ne ht (by
      rintro rfl; exact hne (by simp [Real.zero_rpow hp.ne'])))
    (fun x hx y hy => Electrostatic.laguerre_concave hp hx hy) hξ hξpos heq (x := x) hx
  simp only [Set.mem_Ici] at h
  rw [h]
  simp only [hroots]

/-- Hermite electrostatic equilibrium on the real line.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.5, p. 419. -/
theorem hermiteElectrostaticProduct_maximizes_iff {n : ℕ}
    (x : Fin n → ℝ) :
    (∀ y : Fin n → ℝ,
      Real.exp (-(∑ i, y i ^ 2) / 2) *
          (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        Real.exp (-(∑ i, x i ^ 2) / 2) *
          (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i,
        (DLMF.OrthogonalPolynomials.hermitePolynomialH n).eval₂ (Int.castRingHom ℝ)
          (x i) = 0 := by
  have hexp : ∀ y : Fin n → ℝ, Real.exp (-(∑ i, y i ^ 2) / 2) =
      ∏ i, Real.exp (-y i ^ 2 / 2) := fun y => by
    rw [← Real.exp_sum, neg_div, sum_div, ← sum_neg_distrib]
    simp only [neg_div]
  simp only [hexp]
  obtain ⟨ξ, hξ, hroots, heq⟩ := Electrostatic.hermite_zeros_equilibrium n
  have h := Electrostatic.energy_maximizes_iff (D := Set.univ) (I := Set.univ)
    (w := fun t => Real.exp (-t ^ 2 / 2)) (L := fun t => -t) le_rfl
    (fun _ _ => Real.exp_pos _) (fun _ _ _ => trivial)
    (fun x _ y _ => Electrostatic.hermite_concave x y) hξ (fun _ => trivial) heq (x := x)
    (fun _ => trivial)
  simp only [Set.mem_univ, forall_const] at h
  rw [h]
  simp only [hroots]

/-- Siegel's polynomial vanishes at `t = 0` for `n ≥ 2` (the factor `(t/n)^{n-1}`). -/
theorem siegelP_zero {n : ℕ} (hn : 2 ≤ n) : siegelP n 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [siegelP_def, show m + 2 - 1 = m + 1 by omega, prod_range_succ']
  simp

/-- Siegel's polynomial is strictly increasing on `[0, ∞)` for `n ≥ 2`. -/
theorem siegelP_strictMonoOn {n : ℕ} (hn : 2 ≤ n) : StrictMonoOn (siegelP n) (Set.Ici 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hfac : (0 : ℝ) < 1 / ((m + 2).factorial : ℝ) := by positivity
  have hden : ∀ k ∈ range (m + 2 - 1), (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - k := fun k hk => by
    have := mem_range.mp hk
    rw [sub_pos]; exact_mod_cast (by omega : k < m + 2)
  rw [siegelP_def, siegelP_def]
  refine mul_lt_mul_of_pos_left ?_ hfac
  rcases hx.eq_or_lt with rfl | hx0
  · rw [show m + 2 - 1 = m + 1 by omega, prod_range_succ', prod_range_succ']
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.sub_zero]
    rw [zero_pow (by omega), mul_zero]
    refine mul_pos (prod_pos fun k hk => pow_pos (div_pos (by positivity) ?_) _)
      (pow_pos (div_pos hxy ?_) _)
    · have := mem_range.mp hk
      rw [sub_pos]; push_cast; exact_mod_cast (by omega : k + 1 < m + 2)
    · rw [sub_zero]; positivity
  · refine prod_lt_prod₀ (fun k hk => pow_pos (div_pos (by positivity) (hden k hk)) _)
      (fun k hk => pow_le_pow_left₀ (div_nonneg (by positivity) (hden k hk).le)
        (div_le_div_of_nonneg_right (by linarith) (hden k hk).le) _) ⟨0, by simp, ?_⟩
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by simpa using hxy)
      (hden 0 (by simp))) (by simp; positivity) (by omega)


/-- A linear lower bound for Siegel's polynomial: `t / (n · n!) ≤ P_n(t)` for `t ≥ n`. -/
theorem le_siegelP {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : (n : ℝ) ≤ t) :
    1 / (n.factorial : ℝ) * (t / n) ≤ siegelP n t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h1 : 1 ≤ t / ((m + 2 : ℕ) : ℝ) := by rw [le_div_iff₀ hn0]; linarith
  rw [siegelP_def, show m + 2 - 1 = m + 1 by omega, prod_range_succ']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Nat.cast_zero, add_zero, Nat.sub_zero, sub_zero]
  have hk : ∀ k ∈ range m,
      1 ≤ (t + ((k + 1 : ℕ) : ℝ)) / (((m + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have := mem_range.mp hk
    have hk0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      rw [sub_pos]; exact_mod_cast (by omega : k + 1 < m + 2)
    rw [le_div_iff₀ hk0]; push_cast at hk0 ht ⊢; linarith
  calc t / ((m + 2 : ℕ) : ℝ) = 1 * (t / ((m + 2 : ℕ) : ℝ)) ^ 1 := by ring
    _ ≤ _ := mul_le_mul (one_le_prod₀ fun k hk' => one_le_pow₀ (hk k hk'))
      (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      (prod_nonneg fun k hk' => pow_nonneg (zero_le_one.trans (hk k hk')) _)

/-- The positive Siegel parameter exists uniquely for every distinct positive configuration.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.6.2, p. 420. -/
theorem existsUnique_siegelParameter {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    ∃! t : ℝ, 0 < t ∧ siegelP n t = (∏ i, x i) ^ (n - 1) / siegelDiscriminant x := by
  set R := (∏ i, x i) ^ (n - 1) / siegelDiscriminant x
  have hΔ : 0 < siegelDiscriminant x := prod_pos fun i _ => prod_pos fun j _ => by
    split_ifs with h
    · exact lt_of_le_of_ne (sq_nonneg _)
        (pow_ne_zero 2 (sub_ne_zero.mpr (hinj.ne (Fin.ne_of_lt h)))).symm
    · exact one_pos
  have hR : 0 < R := div_pos (pow_pos (prod_pos fun i _ => hx i) _) hΔ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  set M : ℝ := n * (n.factorial * (R + 1)) with hMdef
  have hM : (n : ℝ) ≤ M := le_mul_of_one_le_right hn0.le (by nlinarith)
  have hRM : R < siegelP n M := by
    refine lt_of_lt_of_le ?_ (le_siegelP hn hM)
    rw [hMdef]
    field_simp
    linarith
  have hc : Continuous (siegelP n) := by unfold siegelP; fun_prop
  obtain ⟨t, ⟨ht0, -⟩, htR⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ M)
    hc.continuousOn ⟨by rw [siegelP_zero hn]; exact hR, hRM⟩
  exact ⟨t, ⟨ht0, htR⟩, fun s ⟨hs0, hsR⟩ => (siegelP_strictMonoOn hn).injOn
    (Set.mem_Ici.mpr hs0.le) (Set.mem_Ici.mpr ht0.le) (hsR.trans htR.symm)⟩


/-- `(1 + t/m)ᵐ ≤ (1 + t/(m+1))^{m+1}` for `t ≥ 0`, `m ≥ 1` (Bernoulli's inequality). -/
theorem one_add_div_pow_le_succ {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    (1 + t / m) ^ m ≤ (1 + t / (m + 1 : ℕ)) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set u : ℝ := 1 + t / m with hu
  set v : ℝ := 1 + t / (m + 1 : ℕ) with hv
  have hu0 : 0 < u := by positivity
  have ha : -2 ≤ -(t / ((m + 1) * (m + t))) := by
    have : t / ((m + 1) * (m + t)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hb := one_add_mul_le_pow ha (m + 1)
  have h1 : 1 + -(t / ((m + 1) * (m + t))) = v / u := by
    rw [hu, hv]; push_cast; field_simp; ring
  have h2 : 1 + ((m + 1 : ℕ) : ℝ) * -(t / ((m + 1) * (m + t))) = 1 / u := by
    rw [hu]; push_cast; field_simp; ring
  rw [h1, h2, div_pow, le_div_iff₀ (by positivity)] at hb
  calc u ^ m = 1 / u * u ^ (m + 1) := by field_simp; ring
    _ ≤ v ^ (m + 1) := hb

/-- `(1 + t/m)ᵐ` is increasing in `m ≥ 1` for `t ≥ 0`. -/
theorem one_add_div_pow_le {t : ℝ} (ht : 0 ≤ t) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (1 + t / m) ^ m ≤ (1 + t / N) ^ N := by
  induction N, hmN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih => exact ih.trans (one_add_div_pow_le_succ ht (hm.trans hN))


/-- `(m + t)ᵐ Nᴺ ≤ (N + t)ᴺ mᵐ` for `t ≥ 0` and `1 ≤ m ≤ N`. -/
theorem add_pow_mul_pow_le {t : ℝ} (ht : 0 ≤ t) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ((m : ℝ) + t) ^ m * (N : ℝ) ^ N ≤ ((N : ℝ) + t) ^ N * (m : ℝ) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hm.trans hmN
  have h := one_add_div_pow_le ht hm hmN
  have e1 : ((m : ℝ) + t) ^ m = (1 + t / m) ^ m * (m : ℝ) ^ m := by
    rw [← mul_pow]; congr 1; field_simp [hm0.ne']
  have e2 : ((N : ℝ) + t) ^ N = (1 + t / N) ^ N * (N : ℝ) ^ N := by
    rw [← mul_pow]; congr 1; field_simp [hN0.ne']
  rw [e1, e2]
  calc (1 + t / m) ^ m * (m : ℝ) ^ m * (N : ℝ) ^ N
      = (1 + t / m) ^ m * ((m : ℝ) ^ m * (N : ℝ) ^ N) := by ring
    _ ≤ (1 + t / N) ^ N * ((m : ℝ) ^ m * (N : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Strict AM–GM: for positive, not all equal `x`, `∏ xᵢ < ((∑ xᵢ)/n)ⁿ`. -/
theorem prod_lt_mean_pow {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {i j : Fin n}
    (hij : x i ≠ x j) : ∏ k, x k < ((∑ k, x k) / n) ^ n := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos univ (fun _ => (1 / n : ℝ)) x
    (fun _ _ => by positivity) (by simp; field_simp) (fun k _ => (hx k).le)).mpr
    ⟨i, mem_univ i, j, mem_univ j, hij⟩
  rw [← mul_sum, Real.finsetProd_rpow _ _ (fun k _ => (hx k).le)] at h
  have h0 : 0 ≤ ∏ k, x k := prod_nonneg fun k _ => (hx k).le
  calc ∏ k, x k = ((∏ k, x k) ^ (1 / n : ℝ)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; field_simp; simp
    _ < (1 / n * ∑ k, x k) ^ n := pow_lt_pow_left₀ h (by positivity) (Fin.pos i).ne'
    _ = _ := by rw [one_div_mul_eq_div]


/-- The product over `2 ≤ j ≤ n` of `(t + j - 1)^{j-1} (n-1)^{n-1} ≤ (n + t - 1)^{n-1} (j-1)^{j-1}`.
-/
theorem prod_Icc_two_add_pow_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1)) * ((n - 1 : ℕ) : ℝ) ^ ((n - 1) * (n - 1)) ≤
      ((n : ℝ) + t - 1) ^ ((n - 1) * (n - 1)) * ∏ j ∈ Icc 2 n, ((j - 1 : ℕ) : ℝ) ^ (j - 1) := by
  have hcard : (Icc 2 n).card = n - 1 := by simp
  have key : ∏ j ∈ Icc 2 n, ((t + j - 1) ^ (j - 1) * ((n - 1 : ℕ) : ℝ) ^ (n - 1)) ≤
      ∏ j ∈ Icc 2 n, (((n : ℝ) + t - 1) ^ (n - 1) * ((j - 1 : ℕ) : ℝ) ^ (j - 1)) := by
    refine prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
    · have := (mem_Icc.mp hj).1
      have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hj
      have h := add_pow_mul_pow_le ht (m := j - 1) (N := n - 1) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ n)] at h ⊢
      push_cast at h ⊢
      convert h using 2 <;> ring
  rwa [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, hcard, ← pow_mul,
    ← pow_mul] at key


/-- Schur's comparison `(n-1)^{n(n-1)} ∏ (t+j-1)^{j-1} ≤ (n+t-1)^{n(n-1)} ∏ (j-1)^{j-1}`
over `2 ≤ j ≤ n`, for `t ≥ 0`: the monotonicity of `R(t)` in AAR Corollary 8.6.4. -/
theorem schur_factor_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ((n - 1 : ℕ) : ℝ) ^ (n * (n - 1)) * ∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1) ≤
      ((n : ℝ) + t - 1) ^ (n * (n - 1)) * ∏ j ∈ Icc 2 n, ((j - 1 : ℕ) : ℝ) ^ (j - 1) := by
  set a : ℝ := ((n - 1 : ℕ) : ℝ)
  have ha : a = (n : ℝ) - 1 := by simp only [a]; rw [Nat.cast_sub (by omega)]; simp
  have ha0 : 0 < a := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hab : a ≤ (n : ℝ) + t - 1 := by linarith
  have hN : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [add_tsub_cancel_right]; ring
  rw [hN, pow_add, pow_add]
  calc a ^ ((n - 1) * (n - 1)) * a ^ (n - 1) * ∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1)
      = ((∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1)) * a ^ ((n - 1) * (n - 1))) * a ^ (n - 1) := by
        ring
    _ ≤ (((n : ℝ) + t - 1) ^ ((n - 1) * (n - 1)) *
          ∏ j ∈ Icc 2 n, ((j - 1 : ℕ) : ℝ) ^ (j - 1)) * ((n : ℝ) + t - 1) ^ (n - 1) :=
        mul_le_mul (prod_Icc_two_add_pow_le hn ht) (pow_le_pow_left₀ ha0.le hab _)
          (by positivity)
          (mul_nonneg (pow_nonneg (ha0.le.trans hab) _) (prod_nonneg fun _ _ => by positivity))
    _ = _ := by ring

/-- `(t)ₙ Q_n(t) = (t + n - 1)ⁿ` for `t > 0` and `n ≥ 1`. -/
theorem eval_ascPochhammer_mul_siegelQ {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (ascPochhammer ℝ n).eval t * siegelQ n t = (t + n - 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [siegelQ_def, eval_ascPochhammer_eq_prod, prod_range_succ, Nat.add_sub_cancel,
    Electrostatic.prod_Icc_one_eq_prod_range_succ, mul_right_comm, ← prod_mul_distrib,
    prod_congr rfl fun k _ => show (t + k) * (1 + (((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
      (t + ((k + 1 : ℕ) : ℝ) - 1)) = t + m by
        have : 0 < t + k := by positivity
        push_cast
        rw [show t + ((k : ℝ) + 1) - 1 = t + k by ring, mul_add, mul_one,
          mul_div_cancel₀ _ this.ne']
        ring,
    prod_const, card_range]
  push_cast
  ring

/-- `P_n(t) ∏_{j=1}^n j^j (t + j - 1)^{j-1} = ((t)ₙ)^{n-1}`. -/
theorem siegelP_mul_prod_eq (n : ℕ) (t : ℝ) :
    siegelP n t * ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1) =
      ((ascPochhammer ℝ n).eval t) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [siegelP_def]
  have hP : siegelP n t = 1 / (n.factorial : ℝ) *
      ((∏ k ∈ range n, (t + k) ^ (n - k - 1)) /
        ∏ k ∈ range n, ((n : ℝ) - k) ^ (n - k - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [siegelP_def, ← prod_div_distrib, prod_range_succ _ m, Nat.add_sub_cancel,
      show m + 1 - m - 1 = 0 by omega, pow_zero, pow_zero, div_one, mul_one]
    exact congrArg _ (prod_congr rfl fun k _ => _root_.div_pow _ _ _)
  have hB : (n.factorial : ℝ) * ∏ k ∈ range n, ((n : ℝ) - k) ^ (n - k - 1) =
      ∏ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← prod_range_reflect (fun k => ((n : ℝ) - k) ^ (n - k - 1)), ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have e : (n : ℝ) - ((n - 1 - k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, show n - (n - 1 - k) - 1 = k by omega, pow_succ, mul_comm]
  have hBpos : 0 < ∏ k ∈ range n, ((n : ℝ) - k) ^ (n - k - 1) :=
    prod_pos fun k hk => by
      have : (k : ℝ) < n := by exact_mod_cast mem_range.1 hk
      exact pow_pos (by linarith) _
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [hP, Electrostatic.prod_Icc_one_eq_prod_range_succ, prod_mul_distrib, ← hB,
    eval_ascPochhammer_eq_prod, ← prod_pow]
  have hD : (∏ k ∈ range n, (t + k) ^ (n - k - 1)) *
      ∏ k ∈ range n, (t + ((k + 1 : ℕ) : ℝ) - 1) ^ (k + 1 - 1) =
        ∏ k ∈ range n, (t + k) ^ (n - 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    push_cast
    rw [show t + ((k : ℝ) + 1) - 1 = t + k by ring, ← pow_add,
      show n - k - 1 + k = n - 1 by omega]
  rw [← hD]
  field_simp

/-- `P_n` is strictly increasing on `(0, ∞)` for `n ≥ 2`. -/
theorem siegelP_lt_siegelP {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    siegelP n a < siegelP n b := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [siegelP_def, siegelP_def]
  refine mul_lt_mul_of_pos_left (prod_lt_prod₀ (fun k hk => ?_) (fun k hk => ?_)
    ⟨0, by simp; omega, ?_⟩) (by positivity)
  · have : (k : ℝ) < n := by exact_mod_cast (by have := mem_range.1 hk; omega : k < n)
    have : (0 : ℝ) < n - k := by linarith
    positivity
  · have : (k : ℝ) < n := by exact_mod_cast (by have := mem_range.1 hk; omega : k < n)
    have : (0 : ℝ) < n - k := by linarith
    gcongr
  · simp only [Nat.cast_zero, add_zero, sub_zero, Nat.sub_zero]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hab hn0) (by positivity) (by omega)

/-- `Q_n` is antitone on `(0, ∞)`. -/
theorem siegelQ_le_siegelQ {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    siegelQ n b ≤ siegelQ n a := by
  rw [siegelQ_def, siegelQ_def]
  refine prod_le_prod₀ (fun k hk => ?_) fun k hk => ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
    exact add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith))
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
    gcongr
    · linarith
    · linarith

/-- Siegel's refinement of the arithmetic–geometric mean inequality, AAR Theorem 8.6.2,
p. 420. The positive parameter `μ` satisfies (8.6.4). -/
theorem siegel_inequality {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hΔ : siegelDiscriminant x ≠ 0)
    {μ : ℝ} (hμ : 0 < μ)
    (hroot : siegelP n μ = (∏ i, x i) ^ (n - 1) / siegelDiscriminant x) :
    (∏ i, x i) * siegelQ n μ ≤ ((∑ i, x i) / (n : ℝ)) ^ n := by
  set s := (∑ i, x i) / n with hsdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < s := div_pos (sum_pos (fun i _ => hx i) ⟨⟨0, by omega⟩, mem_univ _⟩) hn0
  have hne : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := fun h => hΔ <|
    prod_eq_zero (mem_univ ⟨0, by omega⟩) (prod_eq_zero (mem_univ ⟨1, by omega⟩) (by simp [h]))
  have hP : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have hPs := prod_lt_mean_pow hx hne
  obtain ⟨t, ⟨ht, htP⟩, -⟩ := existsUnique_laguerre_discriminant_parameter hn hs hP hPs
  have hM := (siegelDiscriminant_le_laguerre_maximum hn hs hP ht htP x hx
    (by rw [hsdef]; field_simp) rfl).1
  set c : ℝ := ((n : ℝ) + t - 1) / s with hc
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c := div_pos (by linarith) hs
  set R := ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1)
  have hR : 0 < R := prod_pos fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    exact mul_pos (by positivity) (pow_pos (by linarith) _)
  have hz : c ^ (-(n * (n - 1) : ℤ)) = ((c ^ n) ^ (n - 1))⁻¹ := by
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [show (-(n * (n - 1) : ℤ)) = -((n * (n - 1) : ℕ) : ℤ) by rw [Nat.cast_mul, hcast],
      zpow_neg, zpow_natCast, pow_mul]
  rw [hz] at hM
  have hΔpos : 0 < siegelDiscriminant x := by
    refine lt_of_le_of_ne ?_ (Ne.symm hΔ)
    rw [siegelDiscriminant_def]
    exact prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> positivity
  have htn : (ascPochhammer ℝ n).eval t = (∏ i, x i) * c ^ n := by
    rw [← htP]; field_simp
  -- `P_n(t) ≤ P_n(μ)`, hence `t ≤ μ`.
  have hPt : siegelP n t ≤ siegelP n μ := by
    have h1 := siegelP_mul_prod_eq n t
    rw [htn, mul_pow] at h1
    have h2 : siegelP n t = (∏ i, x i) ^ (n - 1) / (((c ^ n) ^ (n - 1))⁻¹ * R) := by
      rw [eq_div_iff (by positivity)]
      field_simp
      linarith [h1]
    rw [h2, hroot]
    exact div_le_div_of_nonneg_left (by positivity) hΔpos hM
  have htμ : t ≤ μ := not_lt.1 fun h => (siegelP_lt_siegelP hn hμ h).not_ge hPt
  have hQ := eval_ascPochhammer_mul_siegelQ (by omega : 1 ≤ n) ht
  rw [htn] at hQ
  calc (∏ i, x i) * siegelQ n μ ≤ (∏ i, x i) * siegelQ n t :=
        mul_le_mul_of_nonneg_left (siegelQ_le_siegelQ ht htμ) hP.le
    _ = s ^ n := by
        have hb : 0 < ((n : ℝ) + t - 1) ^ n := pow_pos (by linarith) n
        rw [hc, div_pow] at hQ
        field_simp at hQ
        apply mul_right_cancel₀ hb.ne'
        linear_combination hQ

/-- Schur's trace–discriminant inequality.
Andrews–Askey–Roy, *Special Functions*, Corollary 8.6.4, p. 423. -/
theorem discriminant_le_mean_pow {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    ((n - 1 : ℕ) : ℝ) ^ (n * (n - 1)) * siegelDiscriminant x /
        (∏ k ∈ Icc 2 n, (k : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) ^ (k - 1)) ≤
      ((∑ i, x i) / n) ^ (n * (n - 1)) := by
  set s := (∑ i, x i) / n with hsdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < s := div_pos (sum_pos (fun i _ => hx i) ⟨⟨0, by omega⟩, mem_univ _⟩) hn0
  have hden : 0 < ∏ k ∈ Icc 2 n, (k : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) ^ (k - 1) :=
    prod_pos fun k hk => by
      have := (mem_Icc.mp hk).1
      have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      positivity
  by_cases hΔ : siegelDiscriminant x = 0
  · rw [hΔ, mul_zero, zero_div]; positivity
  have hne : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := fun h => hΔ <|
    prod_eq_zero (mem_univ ⟨0, by omega⟩) (prod_eq_zero (mem_univ ⟨1, by omega⟩) (by simp [h]))
  have hP : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have hPs := prod_lt_mean_pow hx hne
  obtain ⟨t, ⟨ht, htP⟩, -⟩ := existsUnique_laguerre_discriminant_parameter hn hs hP hPs
  have hM := (siegelDiscriminant_le_laguerre_maximum hn hs hP ht htP x hx
    (by rw [hsdef]; field_simp) rfl).1
  set b : ℝ := (n : ℝ) + t - 1
  have hb0 : 0 < b := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz : (b / s) ^ (-(n * (n - 1) : ℤ)) = s ^ (n * (n - 1)) / b ^ (n * (n - 1)) := by
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [show (-(n * (n - 1) : ℤ)) = -((n * (n - 1) : ℕ) : ℤ) by rw [Nat.cast_mul, hcast],
      zpow_neg, zpow_natCast, div_pow, inv_div]
  rw [hz, ← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n), prod_insert (by simp)] at hM
  simp only [Nat.reduceAdd, Nat.cast_one, pow_one, add_sub_cancel_right, tsub_self,
    pow_zero, one_mul, prod_mul_distrib] at hM
  rw [prod_mul_distrib] at hden ⊢
  rw [div_le_iff₀ hden]
  set a : ℝ := ((n - 1 : ℕ) : ℝ)
  calc a ^ (n * (n - 1)) * siegelDiscriminant x
      ≤ a ^ (n * (n - 1)) * (s ^ (n * (n - 1)) / b ^ (n * (n - 1)) *
          ((∏ j ∈ Icc 2 n, (j : ℝ) ^ j) * ∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1))) := by gcongr
    _ = s ^ (n * (n - 1)) * (∏ j ∈ Icc 2 n, (j : ℝ) ^ j) *
          (a ^ (n * (n - 1)) * ∏ j ∈ Icc 2 n, (t + j - 1) ^ (j - 1)) / b ^ (n * (n - 1)) := by
        ring
    _ ≤ s ^ (n * (n - 1)) * (∏ j ∈ Icc 2 n, (j : ℝ) ^ j) *
          (b ^ (n * (n - 1)) * ∏ j ∈ Icc 2 n, ((j - 1 : ℕ) : ℝ) ^ (j - 1)) /
            b ^ (n * (n - 1)) := by have := schur_factor_le hn ht.le; gcongr
    _ = _ := by field_simp

/-- A monic integer polynomial that is squarefree over `ℤ` stays squarefree over `ℚ`. -/
theorem squarefree_map_rat_of_monic {P : ℤ[X]} (hmonic : P.Monic) (hsq : Squarefree P) :
    Squarefree (P.map (algebraMap ℤ ℚ)) := by
  intro f hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_dvd_iff] at hf
    exact (hmonic.map (algebraMap ℤ ℚ)).ne_zero hf
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  have hgm : (f * C f.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hf0
  set l := f.leadingCoeff
  set g := f * C l⁻¹ with hg
  have hgf : f = g * C l := by
    rw [hg, mul_assoc, ← C_mul, inv_mul_cancel₀ hl, C_1, mul_one]
  have hgg : g * g ∣ P.map (algebraMap ℤ ℚ) := by
    refine dvd_trans ⟨C l * C l, ?_⟩ hf
    rw [hgf]; ring
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hmonic
    (dvd_trans (dvd_mul_right g g) hgg)
  rw [hgm.leadingCoeff, C_1, mul_one] at hg'
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hg'm : g'.Monic := by
    have h := hgm
    rw [← hg', Monic, leadingCoeff_map_of_injective hinj] at h
    exact hinj (by rw [h, map_one])
  have hdvd : g' * g' ∣ P := by
    rw [← map_dvd_map (algebraMap ℤ ℚ) hinj (hg'm.mul hg'm), Polynomial.map_mul, hg']
    exact hgg
  have hu : IsUnit g := hg' ▸ (hsq g' hdvd).map (mapRingHom (algebraMap ℤ ℚ))
  rw [hgf]
  exact hu.mul (isUnit_C.2 hl.isUnit)

/-- The discriminant of the real roots of a squarefree monic integer polynomial is at least
`1`: up to sign it is the resultant of the polynomial and its derivative, a nonzero integer. -/
theorem one_le_siegelDiscriminant_of_squarefree {n : ℕ} {P : ℤ[X]} (hmonic : P.Monic)
    (hsq : Squarefree P) (x : Fin n → ℝ)
    (hfactor : P.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i))) :
    1 ≤ siegelDiscriminant x := by
  classical
  set Q : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hQn : Q = Lagrange.nodal univ x := by rw [hfactor, Lagrange.nodal]
  have hdeg : Q.natDegree = n := by
    rw [hfactor, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)]
    simp
  -- `Q` is separable, so the resultant of `Q` and `Q'` does not vanish.
  have hsep : Q.Separable := by
    have h := (PerfectField.separable_iff_squarefree.2
      (squarefree_map_rat_of_monic hmonic hsq)).map (f := algebraMap ℚ ℝ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℝ
      from RingHom.ext_int _ _] at h
  have hQ'deg : (derivative Q).natDegree = n - 1 := by rw [natDegree_derivative, hdeg]
  set R : ℤ := resultant P (derivative P) n (n - 1) with hR
  have hRQ : (R : ℝ) = resultant Q (derivative Q) n (n - 1) := by
    rw [hR, ← eq_intCast (Int.castRingHom ℝ), ← resultant_map_map, derivative_map]
  have hR0 : (R : ℝ) ≠ 0 := by
    have h := resultant_ne_zero _ _ hsep
    rwa [hdeg, hQ'deg, ← hRQ] at h
  have hRprod : (R : ℝ) = ∏ i, ∏ j ∈ univ.erase i, (x i - x j) := by
    have e := resultant_prod_left univ (fun i => X - C (x i)) (derivative Q) (n - 1) (by simp)
      hQ'deg.le
    rw [← hfactor, hdeg] at e
    rw [hRQ, e]
    refine prod_congr rfl fun i _ => ?_
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (hg := hQ'deg.le), hQn,
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  have hΔ : siegelDiscriminant x = |(R : ℝ)| := by
    rw [hRprod, abs_prod, siegelDiscriminant_def]
    simp only [← Fin.lt_def]
    rw [← Electrostatic.sq_prod_pairs_abs, Electrostatic.prod_pairs_abs_sq]
    refine prod_congr rfl fun i _ => ?_
    rw [abs_prod, ← prod_filter, filter_ne univ i]
  rw [hΔ, ← Int.cast_abs]
  have : (1 : ℤ) ≤ |R| := Int.one_le_abs (by exact_mod_cast hR0)
  exact_mod_cast this

/-- The product of the positive real roots of an integer polynomial that is monic over `ℝ`
is at least `1`: up to sign it is the constant coefficient, a nonzero integer. -/
theorem one_le_prod_of_int_roots {n : ℕ} {P : ℤ[X]} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hfactor : P.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i))) :
    1 ≤ ∏ i, x i := by
  have h0 := congrArg (eval 0) hfactor
  rw [eval_zero_map, ← coeff_zero_eq_eval_zero, eq_intCast, eval_prod] at h0
  simp only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_univ, Fintype.card_fin] at h0
  have hpos : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  have habs : |((P.coeff 0 : ℤ) : ℝ)| = ∏ i, x i := by
    rw [h0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
  have hne : P.coeff 0 ≠ 0 := by
    rintro h
    rw [h, Int.cast_zero, abs_zero] at habs
    exact hpos.ne habs
  rw [← habs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- `(cⁿ)ᵗ c^{n(n-1)} = c^{n(t+n-1)}` for `c > 0`. -/
theorem pow_rpow_mul_pow_eq_rpow {n : ℕ} (t : ℝ) {c : ℝ} (hc : 0 < c) :
    (c ^ n) ^ t * c ^ (n * (n - 1)) = c ^ ((n : ℝ) * (t + n - 1)) := by
  rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c (n * (n - 1)),
    ← Real.rpow_add hc]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring

/-- Stieltjes' electrostatic bound on the trace: if `n ≥ 1` positive reals have product and
discriminant at least `1`, then for every `t > 0`, with `N = n(t + n - 1)`,
`(N / ∑ xᵢ)^N ≤ ((t)_n)^t ∏_{j=1}^n j^j (t + j - 1)^{j-1}`. -/
theorem div_sum_rpow_le_of_one_le_discriminant {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hΔ : 1 ≤ siegelDiscriminant x)
    (hP : 1 ≤ ∏ i, x i) :
    ((n : ℝ) * (t + n - 1) / ∑ i, x i) ^ ((n : ℝ) * (t + n - 1)) ≤
      (ascPochhammer ℝ n).eval t ^ t * ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1) := by
  set N : ℝ := (n : ℝ) * (t + n - 1) with hN
  set S : ℝ := ∑ i, x i with hS
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : 0 < N := mul_pos (by linarith) (by linarith)
  have hSpos : 0 < S := sum_pos (fun i _ => hx i) ⟨⟨0, hn⟩, mem_univ _⟩
  set a : ℝ := N / S / 2 with ha
  have hapos : 0 < a := by positivity
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨ξ, hξ, hξpos, hroots, heq⟩ := Electrostatic.laguerre_zeros_equilibrium ht2 n
  have hroot : ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL
      (2 * ((t / 2 : ℝ) : ℂ) - 1) n (2 * (ξ i : ℂ)) = 0 := fun i => (hroots _).2 ⟨i, rfl⟩
  let F : (Fin n → ℝ) → ℝ := fun u => (∏ i, u i ^ (t / 2) * Real.exp (-u i)) *
    ∏ i, ∏ j, if i < j then |u i - u j| else 1
  have hFnn : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ F v := fun v hv =>
    mul_nonneg (prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hv i) _) (Real.exp_pos _).le)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> positivity)
  have hξnn : ∀ i, 0 ≤ ξ i := fun i => (hξpos i).le
  have hmax : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → F v ≤ F ξ :=
    (Electrostatic.laguerre_energy_maximizes_iff ht2 hξ hξpos heq hξnn).2
      ⟨hξ.injective, fun i => ⟨i, rfl⟩⟩
  have hu : ∀ i, 0 ≤ a * x i := fun i => mul_nonneg hapos.le (hx i).le
  have hle := pow_le_pow_left₀ (hFnn _ hu) (hmax _ hu) 2
  -- The squared energy at `a x`.
  have hFu : F (fun i => a * x i) ^ 2 = (a ^ n * ∏ i, x i) ^ t * Real.exp (-N) *
      a ^ (n * (n - 1)) * siegelDiscriminant x := by
    simp only [F]
    rw [Electrostatic.sq_laguerre_energy_mul_left t hapos (fun i => (hx i).le),
      siegelDiscriminant_def, ← hS, show 2 * a * S = N by rw [ha]; field_simp]
    simp only [Fin.lt_def]
  -- The squared energy at the Laguerre zeros.
  have hξ2 : ξ = fun i => (1 / 2 : ℝ) * (2 * ξ i) := funext fun i => by ring
  have hFξ : F ξ ^ 2 = ((1 / 2) ^ n * (ascPochhammer ℝ n).eval t) ^ t * Real.exp (-N) *
      (1 / 2) ^ (n * (n - 1)) * ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1) := by
    have h2 := Electrostatic.sum_of_laguerre_equilibrium hξ hξpos heq
    rw [hξ2]
    simp only [F]
    rw [Electrostatic.sq_laguerre_energy_mul_left t one_half_pos (fun i => by linarith [hξpos i]),
      Electrostatic.prod_of_laguerre_zeros ht2 hξ.injective hroot,
      Electrostatic.disc_of_laguerre_zeros ht2 hn hξ.injective hroot,
      show 2 * (t / 2) = t by ring, ← mul_sum,
      show 2 * (1 / 2 : ℝ) * (2 * ∑ i, ξ i) = N by rw [h2, hN]; ring]
  rw [hFu, hFξ] at hle
  set A : ℝ := (ascPochhammer ℝ n).eval t
  set D : ℝ := ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1)
  have hA : 0 < A := ascPochhammer_pos n t ht
  have hPpos : 0 < ∏ i, x i := prod_pos fun i _ => hx i
  rw [Real.mul_rpow (by positivity) hPpos.le, Real.mul_rpow (by positivity) hA.le] at hle
  have hPt : 1 ≤ (∏ i, x i) ^ t := Real.one_le_rpow hP ht.le
  have hlow : (a ^ n) ^ t * a ^ (n * (n - 1)) * Real.exp (-N) ≤
      (a ^ n) ^ t * (∏ i, x i) ^ t * Real.exp (-N) * a ^ (n * (n - 1)) *
        siegelDiscriminant x := by
    have h0 : 0 ≤ (a ^ n) ^ t * a ^ (n * (n - 1)) * Real.exp (-N) := by positivity
    nlinarith [mul_le_mul hPt hΔ zero_le_one (by linarith)]
  have h1 := hlow.trans hle
  rw [pow_rpow_mul_pow_eq_rpow t hapos,
    show ((1 / 2 : ℝ) ^ n) ^ t * A ^ t * Real.exp (-N) * (1 / 2) ^ (n * (n - 1)) * D =
      ((1 / 2 : ℝ) ^ n) ^ t * (1 / 2) ^ (n * (n - 1)) * (A ^ t * D) * Real.exp (-N) by ring,
    pow_rpow_mul_pow_eq_rpow t one_half_pos, ← hN] at h1
  have h2 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have hNS : N / S = 2 * a := by rw [ha]; ring
  rw [hNS, Real.mul_rpow zero_le_two hapos.le]
  calc (2 : ℝ) ^ N * a ^ N ≤ 2 ^ N * ((1 / 2) ^ N * (A ^ t * D)) := by gcongr
    _ = A ^ t * D := by
      rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by norm_num)]
      norm_num

/-- An antiderivative of `y log y`: `Φ(y) = y² log y / 2 - y² / 4`. -/
theorem hasDerivAt_sq_mul_log {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => y ^ 2 * Real.log y / 2 - y ^ 2 / 4) (y * Real.log y) y := by
  have h := (((hasDerivAt_pow 2 y).mul (Real.hasDerivAt_log hy.ne')).div_const 2).sub
    ((hasDerivAt_pow 2 y).div_const 4)
  convert h using 1
  field_simp
  ring

/-- `y log y ≤ Φ(y + 1) - Φ(y)` for `y ≥ 1`, where `Φ(y) = y² log y / 2 - y² / 4`. -/
theorem mul_log_le_sq_mul_log_sub {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y ≤ ((y + 1) ^ 2 * Real.log (y + 1) / 2 - (y + 1) ^ 2 / 4) -
      (y ^ 2 * Real.log y / 2 - y ^ 2 / 4) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun y => y ^ 2 * Real.log y / 2 - y ^ 2 / 4) (fun y => y * Real.log y)
    (lt_add_one y)
    (fun z hz => (hasDerivAt_sq_mul_log (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_sq_mul_log (by linarith [hz.1]))
  rw [add_sub_cancel_left, div_one] at hcd
  rw [← hcd]
  have h1 : 1 ≤ c := by linarith [hc.1]
  exact mul_le_mul hc.1.le (Real.log_le_log (by linarith) hc.1.le)
    (Real.log_nonneg hy) (by linarith)

/-- `∑_{j<m} (y + j) log (y + j) ≤ Φ(y + m) - Φ(y)` for `y ≥ 1`. -/
theorem sum_mul_log_le {y : ℝ} (hy : 1 ≤ y) (m : ℕ) :
    ∑ j ∈ range m, (y + j) * Real.log (y + j) ≤
      ((y + m) ^ 2 * Real.log (y + m) / 2 - (y + m) ^ 2 / 4) -
        (y ^ 2 * Real.log y / 2 - y ^ 2 / 4) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := mul_log_le_sq_mul_log_sub (y := y + m) (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    push_cast
    rw [← add_assoc]
    linarith

open Filter Topology in
/-- `log n / n → 0` and `n⁻¹ log n / n → 0`, combined: `(2/n + 1/(2n²)) log n → 0`. -/
theorem tendsto_log_mul_inv_atTop :
    Tendsto (fun n : ℝ => (2 * n⁻¹ + n⁻¹ ^ 2 / 2) * Real.log n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℝ => Real.log n / n) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := (h.const_mul 2).add ((tendsto_inv_atTop_zero.mul h).const_mul (1 / 2))
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only
  ring

open Filter Topology in
/-- The asymptotic comparison behind AAR Theorem 8.6.5: if `log λ` is below
`c(θ) = log(θ+1) - (θ+1)/2 · log(θ+1) + θ²/(2(θ+1)) · log θ + 1/2`, then eventually
`Φ(n+1) - Φ(1) + Φ(θn+n) - Φ(θn) < n(θn+n-1) log((θn+n-1)/λ)`, where
`Φ(y) = y² log y / 2 - y² / 4`. -/
theorem eventually_sq_mul_log_lt {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (hc : Real.log lam < Real.log (θ + 1) - (θ + 1) / 2 * Real.log (θ + 1) +
      θ ^ 2 / (2 * (θ + 1)) * Real.log θ + 1 / 2) :
    ∀ᶠ n : ℝ in atTop,
      ((n + 1) ^ 2 * Real.log (n + 1) / 2 - (n + 1) ^ 2 / 4) + 1 / 4 +
        ((θ * n + n) ^ 2 * Real.log (θ * n + n) / 2 - (θ * n + n) ^ 2 / 4) -
          ((θ * n) ^ 2 * Real.log (θ * n) / 2 - (θ * n) ^ 2 / 4) <
        n * (θ * n + n - 1) * Real.log ((θ * n + n - 1) / lam) := by
  set K : ℝ := -((θ + 1) ^ 2 / 2 * Real.log (θ + 1)) + (θ + 1) ^ 2 / 4 +
    θ ^ 2 / 2 * Real.log θ - θ ^ 2 / 4 with hK
  let F : ℝ → ℝ := fun e => (θ + 1 - e) * (Real.log (θ + 1 - e) - Real.log lam) -
    (1 + e) ^ 2 / 2 * Real.log (1 + e) + (1 + e) ^ 2 / 4 - e ^ 2 / 4 + K
  have hF : ContinuousAt F 0 := by
    have h1 : ContinuousAt (fun e : ℝ => Real.log (θ + 1 - e)) 0 :=
      (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    have h2 : ContinuousAt (fun e : ℝ => Real.log (1 + e)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    simp only [F]
    fun_prop
  have hL : 0 < F 0 := by
    simp only [F, hK, sub_zero, add_zero, Real.log_one, mul_zero]
    have h := mul_lt_mul_of_pos_left (sub_pos.2 hc) (by linarith : (0 : ℝ) < θ + 1)
    field_simp at h ⊢
    nlinarith [h]
  have hg := (hF.tendsto.comp tendsto_inv_atTop_zero).sub tendsto_log_mul_inv_atTop
  rw [sub_zero] at hg
  filter_upwards [(tendsto_order.1 hg).1 0 hL, eventually_gt_atTop (1 : ℝ)] with n hpos hn
  have hn0 : 0 < n := by linarith
  have he : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
  have hθe : 0 < θ + 1 - n⁻¹ := by
    have : n⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
    linarith
  have l1 : Real.log ((θ * n + n - 1) / lam) =
      Real.log n + Real.log (θ + 1 - n⁻¹) - Real.log lam := by
    rw [Real.log_div (by nlinarith) hlam.ne', show θ * n + n - 1 = n * (θ + 1 - n⁻¹) by
      rw [mul_sub, he]; ring, Real.log_mul hn0.ne' hθe.ne']
  have l2 : Real.log (n + 1) = Real.log n + Real.log (1 + n⁻¹) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    rw [mul_add, he, mul_one]
  have l3 : Real.log (θ * n + n) = Real.log n + Real.log (θ + 1) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    ring
  have l4 : Real.log (θ * n) = Real.log n + Real.log θ := by
    rw [Real.log_mul hθ.ne' hn0.ne', add_comm]
  rw [l1, l2, l3, l4]
  simp only [Function.comp, F, hK] at hpos
  have key := mul_pos (pow_pos hn0 2) hpos
  refine sub_pos.1 ?_
  convert key using 1
  field_simp
  ring

/-- `log (((t)_n)^t ∏_{j=1}^n j^j (t+j-1)^{j-1}) = ∑_{k<n} ((t+k) log (t+k) + (1+k) log (1+k))`
for `t > 0`. -/
theorem log_pochhammer_rpow_mul_prod {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Real.log ((ascPochhammer ℝ n).eval t ^ t *
        ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1)) =
      ∑ k ∈ range n, ((t + k) * Real.log (t + k) + (1 + k) * Real.log (1 + k)) := by
  have hA : 0 < (ascPochhammer ℝ n).eval t := ascPochhammer_pos n t ht
  have hlogA : Real.log ((ascPochhammer ℝ n).eval t) = ∑ k ∈ range n, Real.log (t + k) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, Real.log_mul (ascPochhammer_pos m t ht).ne' (by positivity),
        ih (ascPochhammer_pos m t ht), sum_range_succ]
  have hfac : ∀ k ∈ range n, ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (t + (k + 1 : ℕ) - 1) ^ (k + 1 - 1) ≠
      0 := fun k _ => by
    have : 0 < t + ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    positivity
  rw [Real.log_mul (by positivity) (by
      rw [Electrostatic.prod_Icc_one_eq_prod_range_succ]; exact prod_ne_zero_iff.2 hfac),
    Real.log_rpow hA, hlogA, Electrostatic.prod_Icc_one_eq_prod_range_succ, Real.log_prod hfac,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.log_mul (by positivity)
      (by push_cast; rw [show t + (k + 1) - 1 = t + k by ring]; positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  rw [show t + (k + 1) - 1 = t + k by ring, add_comm 1 (k : ℝ)]
  ring

/-- For the Siegel parameter `θ` of AAR (8.6.14), `log λ < c(θ)` whenever
`0 < λ < e (1 + 1/θ)^{-θ}`, where `c` is the constant of `eventually_sq_mul_log_lt`. -/
theorem log_lt_siegelExponent {θ lam : ℝ} (hθ : 0 < θ)
    (heq : (1 + θ) ^ 2 * Real.log (1 + 1 / θ) + Real.log θ - θ - 1 = 0)
    (hlam0 : 0 < lam) (hlam : lam < Real.exp 1 * (1 + 1 / θ) ^ (-θ)) :
    Real.log lam < Real.log (θ + 1) - (θ + 1) / 2 * Real.log (θ + 1) +
      θ ^ 2 / (2 * (θ + 1)) * Real.log θ + 1 / 2 := by
  have h1 : 1 + 1 / θ = (θ + 1) / θ := by field_simp
  have hl : Real.log (1 + 1 / θ) = Real.log (θ + 1) - Real.log θ := by
    rw [h1, Real.log_div (by linarith) hθ.ne']
  have hlt := Real.log_lt_log hlam0 hlam
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), hl] at hlt
  rw [hl] at heq
  have e : Real.log (θ + 1) - (θ + 1) / 2 * Real.log (θ + 1) +
      θ ^ 2 / (2 * (θ + 1)) * Real.log θ + 1 / 2 -
        (1 + -θ * (Real.log (θ + 1) - Real.log θ)) =
      ((1 + θ) ^ 2 * (Real.log (θ + 1) - Real.log θ) + Real.log θ - θ - 1) / (2 * (θ + 1)) := by
    field_simp
    ring
  rw [heq, zero_div, sub_eq_zero] at e
  linarith

/-- The Siegel constant gives an eventual lower bound for traces of squarefree monic
integer polynomials with positive roots. Andrews–Askey–Roy, *Special Functions*,
Theorem 8.6.5, p. 423. Squarefreeness excludes repeated-root
counterexamples to the standalone printed statement. -/
theorem eventually_trace_gt_siegelConstant {θ : ℝ} (hθ : 0 < θ)
    (heq : (1 + θ) ^ 2 * Real.log (1 + 1 / θ) + Real.log θ - θ - 1 = 0)
    {lam : ℝ} (hlam : lam < Real.exp 1 * (1 + 1 / θ) ^ (-θ)) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ P : ℤ[X], P.Monic → Squarefree P →
      ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
        P.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i)) →
          lam * n < ∑ i, x i := by
  rcases le_or_gt lam 0 with hlam0 | hlam0
  · refine ⟨0, fun n hn P _ _ x hx _ => ?_⟩
    have hS : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) ⟨⟨0, hn⟩, mem_univ _⟩
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc := log_lt_siegelExponent hθ heq hlam0 hlam
  have hev := tendsto_natCast_atTop_atTop.eventually (eventually_sq_mul_log_lt hθ hlam0 hc)
  have hev2 := tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 / θ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hev.and hev2)
  refine ⟨N, fun n hn P hmonic hsq x hx hfac => ?_⟩
  obtain ⟨hlt, hθn⟩ := hN n hn.le
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  rw [div_le_iff₀ hθ] at hθn
  set t : ℝ := θ * n with htdef
  have ht1 : 1 ≤ t := by rw [htdef, mul_comm]; exact hθn
  have ht : 0 < t := by linarith
  by_contra hS
  rw [not_lt] at hS
  have hSpos : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) ⟨⟨0, hn0⟩, mem_univ _⟩
  have hb := div_sum_rpow_le_of_one_le_discriminant hn0 ht hx
    (one_le_siegelDiscriminant_of_squarefree hmonic hsq x hfac) (one_le_prod_of_int_roots x hx hfac)
  have hNpos : 0 < (n : ℝ) * (t + n - 1) := mul_pos (by linarith) (by linarith)
  have hmono : ((n : ℝ) * (t + n - 1) / (lam * n)) ^ ((n : ℝ) * (t + n - 1)) ≤
      ((n : ℝ) * (t + n - 1) / ∑ i, x i) ^ ((n : ℝ) * (t + n - 1)) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hNpos.le hSpos hS) hNpos.le
  have hlog := Real.log_le_log (by positivity) (hmono.trans hb)
  rw [Real.log_rpow (by positivity), log_pochhammer_rpow_mul_prod ht, sum_add_distrib,
    show (n : ℝ) * (t + n - 1) / (lam * n) = (t + n - 1) / lam by field_simp] at hlog
  have hsum1 := sum_mul_log_le ht1 n
  have hsum2 := sum_mul_log_le (le_refl (1 : ℝ)) n
  simp only [Real.log_one, mul_zero, zero_div, one_pow] at hsum2
  rw [add_comm (1 : ℝ) n] at hsum2
  linarith

/-- The trace of a totally positive algebraic integer exceeds three halves of its degree,
apart from the three explicitly listed conjugate values.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.6.7, p. 425. Irreducible polynomials encode
conjugates without repetition. -/
theorem trace_gt_three_halves {n : ℕ} (hn : 0 < n) {P : ℤ[X]}
    (hmonic : P.Monic) (hirred : Irreducible P)
    (hlinear : P ≠ X - 1) (hquadratic : P ≠ X ^ 2 - C 3 * X + 1)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hfactor : P.map (Int.castRingHom ℝ) = ∏ i, (X - C (x i))) :
    3 * n / 2 < ∑ i, x i := by
  sorry

/-! ### Equally spaced points on the unit circle -/

/-- The product of squared pairwise distances is the squared norm of the Vandermonde
determinant. -/
theorem prod_dist_sq_eq_norm_det_vandermonde_sq {n : ℕ} (z : Fin n → ℂ) :
    (∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1) = ‖(Matrix.vandermonde z).det‖ ^ 2 := by
  rw [Matrix.det_vandermonde, norm_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← prod_pow, ← prod_filter]
  refine prod_congr (by ext j; simp) fun j _ => by rw [norm_sub_rev]

/-- On the unit circle, each Euclidean row `(1, zᵢ, …, zᵢⁿ⁻¹)` of the Vandermonde matrix has
norm `√n`. -/
theorem norm_toLp_vandermonde_row {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ = 1) (i : Fin n) :
    ‖WithLp.toLp 2 (Matrix.vandermonde z i)‖ = √n := by
  rw [EuclideanSpace.norm_eq]
  simp [Matrix.vandermonde_apply, norm_pow, hz]

/-- For `n > 0`, the geometric sum `∑_{k<n} uᵏ` vanishes exactly when `u` is an `n`-th root of
unity other than `1`. -/
theorem geom_sum_eq_zero_iff_of_pos {n : ℕ} (hn : 0 < n) {u : ℂ} :
    ∑ k ∈ range n, u ^ k = 0 ↔ u ^ n = 1 ∧ u ≠ 1 := by
  by_cases hu : u = 1
  · subst hu
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_eq_zero,
      ne_eq, not_true_eq_false, and_false, iff_false]
    omega
  · rw [geom_sum_eq hu, div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    tauto

/-- On the unit circle, `z̄ z = 1`. -/
theorem conj_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

/-- The inner product of two Vandermonde rows is the geometric sum in `z̄ᵢ zⱼ`. -/
theorem inner_toLp_vandermonde_row {n : ℕ} (z : Fin n → ℂ) (i j : Fin n) :
    inner ℂ (WithLp.toLp 2 (Matrix.vandermonde z i)) (WithLp.toLp 2 (Matrix.vandermonde z j)) =
      ∑ k ∈ range n, ((starRingEnd ℂ) (z i) * z j) ^ k := by
  rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp [Matrix.vandermonde_apply, mul_pow, mul_comm]

/-- On the unit circle, two Vandermonde rows are orthogonal exactly when `zᵢ ≠ zⱼ` and
`zᵢⁿ = zⱼⁿ`. -/
theorem orthogonal_rows_iff {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {i j : Fin n} :
    ∑ k ∈ range n, ((starRingEnd ℂ) (z i) * z j) ^ k = 0 ↔ z j ^ n = z i ^ n ∧ z i ≠ z j := by
  have hc := conj_mul_self_of_norm_eq_one (hz i)
  rw [geom_sum_eq_zero_iff_of_pos hn]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · calc z j ^ n = z i ^ n * ((starRingEnd ℂ) (z i) * z j) ^ n := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, mul_comm (z i), hc, one_pow, one_mul]
      _ = z i ^ n := by rw [h, mul_one]
  · rw [mul_pow, h, ← mul_pow, hc, one_pow]
  · calc z i = z i * ((starRingEnd ℂ) (z i) * z j) := by rw [h, mul_one]
      _ = z j := by rw [← mul_assoc, mul_comm (z i), hc, one_mul]
  · rw [← h, hc]


/-- Equally spaced unit-circle points maximize the product of pairwise distances.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.7.1, p. 425. The product formulation also covers
collisions. -/
theorem prod_unitCircle_dist_le {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) :
    (∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1) ≤ (n : ℝ) ^ n := by
  have h := Matrix.norm_det_le_prod_norm_toLp (Matrix.vandermonde z)
  simp_rw [norm_toLp_vandermonde_row hz, prod_const, card_univ, Fintype.card_fin] at h
  rw [prod_dist_sq_eq_norm_det_vandermonde_sq]
  calc ‖(Matrix.vandermonde z).det‖ ^ 2 ≤ (√n ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (n : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]


/-- Equality in the circle energy bound characterizes rotated regular polygons.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.7.1, p. 425. -/
theorem prod_unitCircle_dist_eq_iff {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) :
    (∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1) = (n : ℝ) ^ n ↔
      Function.Injective z ∧ ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i, z i ^ n = w := by
  have h := Matrix.norm_det_eq_prod_norm_toLp_iff (Matrix.vandermonde z)
  simp_rw [norm_toLp_vandermonde_row hz, prod_const, card_univ, Fintype.card_fin,
    inner_toLp_vandermonde_row, orthogonal_rows_iff hn hz] at h
  have hsq : (n : ℝ) ^ n = (√n ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnz : ¬ ∃ i, Matrix.vandermonde z i = 0 := by
    rintro ⟨i, hi⟩
    simpa [Matrix.vandermonde_apply] using congrFun hi ⟨0, hn⟩
  rw [prod_dist_sq_eq_norm_det_vandermonde_sq, hsq,
    pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, h, or_iff_right hnz]
  constructor
  · intro hp
    refine ⟨fun i j hij => by_contra fun hne => (hp hne).2 hij, z ⟨0, hn⟩ ^ n,
      by rw [norm_pow, hz, one_pow], fun i => ?_⟩
    by_cases hi : i = ⟨0, hn⟩
    · rw [hi]
    · exact (hp hi).1.symm
  · rintro ⟨hinj, w, -, hw⟩ i j hij
    exact ⟨by rw [hw, hw], hinj.ne hij⟩


end DLMF.Selberg
