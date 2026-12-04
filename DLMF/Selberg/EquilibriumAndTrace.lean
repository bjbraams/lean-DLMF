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
* `existsUnique_siegelParameter`, `discriminant_le_mean_pow`: Siegel's parameter and Schur's
  trace–discriminant inequality (AAR Theorem 8.6.2, Corollary 8.6.4).
* `eventually_trace_gt_siegelConstant`, `trace_gt_three_halves`: Siegel's lower bounds for traces
  of totally positive algebraic integers (AAR Theorems 8.6.5 and 8.6.7).
* `prod_unitCircle_dist_le`, `prod_unitCircle_dist_eq_iff`: equally spaced points maximize the
  product of distances on the unit circle (AAR Theorem 8.7.1).

`existsUnique_siegelParameter` and the unit-circle results are proved (the latter by Hadamard's
inequality for the Vandermonde matrix, from TauCeti). `discriminant_le_mean_pow` is proved from
the admitted Lemma 8.6.3 (`siegelDiscriminant_le_laguerre_maximum`); the other results of this
file are admitted.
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
theorem jacobiElectrostaticProduct_maximizes_iff {n : ℕ} (hn : 0 < n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      jacobiElectrostaticProduct p q y ≤ jacobiElectrostaticProduct p q x) ↔
      Function.Injective x ∧ ∀ i,
        DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ) (2 * q - 1 : ℂ)
          n (1 - 2 * (x i : ℂ)) = 0 := by
  sorry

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
  sorry

/-- Laguerre electrostatic equilibrium on the positive half-line.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.4, p. 418. -/
theorem laguerreElectrostaticProduct_maximizes_iff {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
      (∏ i, y i ^ p * Real.exp (-y i)) *
          (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, x i ^ p * Real.exp (-x i)) *
          (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i,
        DLMF.OrthogonalPolynomials.laguerrePolynomialL (2 * p - 1 : ℂ) n
          (2 * (x i : ℂ)) = 0 := by
  sorry

/-- Hermite electrostatic equilibrium on the real line.
Andrews–Askey–Roy, *Special Functions*, Theorem 8.5.5, p. 419. -/
theorem hermiteElectrostaticProduct_maximizes_iff {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) :
    (∀ y : Fin n → ℝ,
      Real.exp (-(∑ i, y i ^ 2) / 2) *
          (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        Real.exp (-(∑ i, x i ^ 2) / 2) *
          (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i,
        (DLMF.OrthogonalPolynomials.hermitePolynomialH n).eval₂ (Int.castRingHom ℝ)
          (x i) = 0 := by
  sorry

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

/-- Schur's trace–discriminant inequality.
Andrews–Askey–Roy, *Special Functions*, Corollary 8.6.4, p. 422. -/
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
  have hM := (siegelDiscriminant_le_laguerre_maximum hn hs hP hPs ht htP x hx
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
  sorry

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
theorem prod_unitCircle_dist_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) :
    (∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1) ≤ (n : ℝ) ^ n := by
  -- `hn` is not needed: for `n = 0` both sides are `1`.
  clear hn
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
