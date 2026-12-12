/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.QSeries.Basic.Multisection
public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.Theta.Products.InfiniteProducts
public import DLMF.Theta.Basic.Definitions
import DLMF.Theta.Basic.Series
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Products over the Weierstrass division grid

The Jacobi product in multiplicative coordinates and its product over the nonzero points of
a square division grid. The first and second moments of the grid supply the remaining
exponential factors of the sigma multiplication constant.
-/

public noncomputable section

open Complex Finset DLMF.Elliptic DLMF.QSeries DLMF.Theta
open scoped BigOperators Real

namespace DLMF.Weierstrass.SigmaDivisionProducts

/-- Factorization over powers of a primitive root. -/
private theorem prod_one_sub_root_pow {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (a : ℂ) :
    ∏ j ∈ range n, (1 - ζ ^ j * a) = 1 - a ^ n := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => ζ ^ j) (range n : Set ℕ) := by
    intro i hi j hj hij
    exact hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) hij
  have himg : (range n).image (fun j : ℕ => ζ ^ j) = Polynomial.nthRootsFinset n 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  calc
    _ = ∏ w ∈ (range n).image (fun j : ℕ => ζ ^ j), (1 - w * a) :=
      (Finset.prod_image hinj).symm
    _ = _ := by rw [himg, ← hζ.pow_sub_pow_eq_prod_sub_mul 1 a hn, one_pow]

/-- Collapse the infinite q-products over roots of unity. -/
private theorem prod_qPochhammerInf_root_pow {q ζ : ℂ} {n : ℕ} (hq : ‖q‖ < 1)
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a : ℂ) :
    ∏ j ∈ range n, qPochhammerInf (ζ ^ j * a) q = qPochhammerInf (a ^ n) (q ^ n) := by
  simp only [qPochhammerInf]
  rw [← Multipliable.tprod_finsetProd (fun j _ =>
    multipliable_one_sub_mul_pow (w := ζ ^ j * a) hq)]
  apply tprod_congr
  intro k
  simp only [mul_assoc]
  rw [prod_one_sub_root_pow hn hζ, mul_pow, ← pow_mul q k n, ← pow_mul q n k, Nat.mul_comm k n]

/-- The nonzero pairs in a square of division-point indices. -/
@[expose] def divisionIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).erase (0, 0)

/-- Reindex a finite product after deleting its zeroth term. -/
private theorem prod_erase_zero_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ j ∈ (range n).erase 0, f j = ∏ j ∈ range (n - 1), f (j + 1) := by
  symm
  refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_erase] at hj ⊢
    omega
  · intro a ha b hb h
    omega
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_erase] at hj
    refine ⟨j - 1, mem_range.mpr (by omega), by omega⟩

/-- Decompose the product over nonzero division indices. -/
private theorem prod_divisionIndices_eq {M : Type*} [CommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : ℕ × ℕ → M) :
    ∏ p ∈ divisionIndices n, f p =
      (∏ j ∈ (range n).erase 0, f (j, 0)) *
        ∏ l ∈ (range n).erase 0, ∏ j ∈ range n, f (j, l) := by
  have hS : divisionIndices n =
      ((range n).erase 0 ×ˢ {0}) ∪ (range n ×ˢ (range n).erase 0) := by
    ext p
    rcases p with ⟨j, l⟩
    have h0 : 0 ∈ range n := mem_range.mpr hn
    simp only [divisionIndices, mem_erase, mem_union, mem_product, mem_singleton, ne_eq,
      Prod.mk.injEq]
    by_cases h : l = 0 <;> simp [h, h0]
  rw [hS, prod_union]
  · rw [Finset.prod_product_right, Finset.prod_product_right]
    simp
  · refine Finset.disjoint_left.mpr fun p hp hq => ?_
    have h₁ := (mem_product.mp hp).2
    have h₂ := (mem_erase.mp (mem_product.mp hq).2).1
    exact h₂ (mem_singleton.mp h₁)

/-- The exponential factor at a point of the division grid in multiplicative coordinates. -/
@[expose] def divisionMultiplier (ζ ρ : ℂ) (p : ℕ × ℕ) : ℂ := ζ ^ p.1 * ρ ^ p.2

/-- Product of the shifted division multipliers. -/
private theorem prod_divisionMultiplier_sub {q ζ ρ : ℂ} {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (hρ : ρ ^ n = q) :
    ∏ p ∈ divisionIndices n, (1 - divisionMultiplier ζ ρ p) =
      (n : ℂ) * qPochhammer q q (n - 1) := by
  rw [prod_divisionIndices_eq hn, prod_erase_zero_range, prod_erase_zero_range]
  have hζ' : IsPrimitiveRoot ζ (n - 1 + 1) := by simpa only [Nat.sub_add_cancel hn] using hζ
  have he (l : ℕ) :
      ∏ j ∈ range n, (1 - divisionMultiplier ζ ρ (j, l + 1)) = 1 - q ^ (l + 1) := by
    simp only [divisionMultiplier]
    rw [prod_one_sub_root_pow hn hζ, ← pow_mul, mul_comm (l + 1) n, pow_mul, hρ]
  have hF : ∏ j ∈ range (n - 1), (1 - divisionMultiplier ζ ρ (j + 1, 0)) = (n : ℂ) := by
    simp only [divisionMultiplier, pow_zero, mul_one]
    rw [hζ'.prod_one_sub_pow_eq_order]
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hF]
  simp_rw [he]
  simp only [qPochhammer_eq_prod, pow_succ']

/-- Forward q-product over the division grid. -/
private theorem prod_qPochhammerInf_grid_forward {q ζ ρ : ℂ} {n : ℕ} (hn : 0 < n)
    (hq : ‖q‖ < 1) (hζ : IsPrimitiveRoot ζ n) (hρ : ρ ^ n = q) :
    ∏ p ∈ range n ×ˢ range n, qPochhammerInf (q * divisionMultiplier ζ ρ p) q =
      qPochhammerInf (q ^ n) q := by
  rw [Finset.prod_product_right, qPochhammerInf_eq_prod_pow_base hq (q ^ n) hn,
    Fin.prod_univ_eq_prod_range (fun l => qPochhammerInf (q ^ n * q ^ l) (q ^ n)) n]
  refine prod_congr rfl fun l _ => ?_
  simp only [divisionMultiplier]
  simp_rw [mul_left_comm q]
  rw [prod_qPochhammerInf_root_pow hq hn hζ, mul_pow, ← pow_mul, Nat.mul_comm l n,
    pow_mul, hρ]

/-- Reverse q-product over the division grid for nonzero nome. -/
private theorem prod_qPochhammerInf_grid_reverse {q ζ ρ : ℂ} {n : ℕ} (hn : 0 < n)
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hρ : ρ ^ n = q) :
    ∏ p ∈ range n ×ˢ range n, qPochhammerInf (q * (divisionMultiplier ζ ρ p)⁻¹) q =
      qPochhammerInf q q := by
  rw [Finset.prod_product_right, qPochhammerInf_eq_prod_pow_base hq q hn,
    Fin.prod_univ_eq_prod_range (fun l => qPochhammerInf (q * q ^ l) (q ^ n)) n]
  calc
    _ = ∏ l ∈ range n, qPochhammerInf (q ^ (n - l)) (q ^ n) := by
      refine prod_congr rfl fun l hl => ?_
      simp only [divisionMultiplier, mul_inv_rev, ← inv_pow]
      simp_rw [show ∀ x : ℂ, q * (ρ⁻¹ ^ l * x) = x * (q * ρ⁻¹ ^ l) by
        intro x; ring]
      rw [prod_qPochhammerInf_root_pow hq hn hζ.inv, mul_pow, ← pow_mul (ρ⁻¹) l n,
        Nat.mul_comm l n, pow_mul, inv_pow ρ n, hρ, inv_pow q l,
        ← pow_sub₀ q hq₀
          (Nat.le_of_lt (mem_range.mp hl))]
    _ = ∏ l ∈ range n, qPochhammerInf (q ^ ((n - 1 - l) + 1)) (q ^ n) := by
      refine prod_congr rfl fun l hl => ?_
      rw [show n - l = n - 1 - l + 1 by have := mem_range.mp hl; omega]
    _ = _ := by
      rw [Finset.prod_range_reflect (fun l => qPochhammerInf (q ^ (l + 1)) (q ^ n)) n]
      simp only [pow_succ']

/-- The product of the three variable Jacobi factors over the nonzero division grid. -/
theorem prod_theta_division_factors {q ζ ρ : ℂ} {n : ℕ} (hn : 0 < n)
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hρ : ρ ^ n = q) :
    ∏ p ∈ divisionIndices n, ((1 - divisionMultiplier ζ ρ p) *
      qPochhammerInf (q * divisionMultiplier ζ ρ p) q *
      qPochhammerInf (q * (divisionMultiplier ζ ρ p)⁻¹) q) = n := by
  let G := qPochhammerInf q q
  have hG : G ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h00 : (0, 0) ∈ (range n ×ˢ range n) := by simp [hn]
  have hP := Finset.prod_erase_mul (range n ×ˢ range n)
    (fun p => qPochhammerInf (q * divisionMultiplier ζ ρ p) q) h00
  have hM := Finset.prod_erase_mul (range n ×ˢ range n)
    (fun p => qPochhammerInf (q * (divisionMultiplier ζ ρ p)⁻¹) q) h00
  have hP' : (∏ p ∈ divisionIndices n, qPochhammerInf (q * divisionMultiplier ζ ρ p) q) =
      qPochhammerInf (q ^ n) q / G := by
    apply (eq_div_iff hG).mpr
    rw [prod_qPochhammerInf_grid_forward hn hq hζ hρ] at hP
    simpa only [divisionIndices, divisionMultiplier, pow_zero, mul_one, G] using hP
  have hM' : (∏ p ∈ divisionIndices n, qPochhammerInf (q * (divisionMultiplier ζ ρ p)⁻¹)
    q) = 1 := by
    apply mul_right_cancel₀ hG
    rw [prod_qPochhammerInf_grid_reverse hn hq hq₀ hζ hρ] at hM
    simpa only [divisionIndices, divisionMultiplier, pow_zero, mul_one, inv_one, G,
      one_mul] using hM
  have hQ : G = qPochhammer q q (n - 1) * qPochhammerInf (q ^ n) q := by
    simpa only [G, ← pow_succ', Nat.sub_add_cancel hn] using
      qPochhammerInf_mul_qPochhammer (a := q) hq (n - 1)
  simp only [Finset.prod_mul_distrib, prod_divisionMultiplier_sub hn hζ hρ, hP', hM', mul_one]
  rw [mul_assoc, ← mul_div_assoc, ← hQ, div_self hG, mul_one]

/-- Double sine as an exponential difference. -/
private theorem two_sin_eq_exp_difference (u : ℂ) :
    2 * sin u = I * cexp (-I * u) * (1 - cexp (2 * I * u)) := by
  rw [Complex.sin, mul_sub, mul_one, mul_assoc I, ← Complex.exp_add]
  rw [show -I * u + 2 * I * u = u * I by ring, show -I * u = -u * I by ring]
  ring

/-- The Jacobi product for theta one in multiplicative coordinates. -/
theorem thetaOneTau_eq_multiplicative_product (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := cexp (π * I * τ) ^ 2
    let t := cexp (2 * I * u)
    jacobiThetaOneTau u τ =
      I * cexp (π * I * τ / 4) * cexp (-I * u) * (1 - t) *
        (qPochhammerInf q q * qPochhammerInf (q * t) q * qPochhammerInf (q * t⁻¹) q) := by
  let e := cexp (π * I * τ)
  let q := e ^ 2
  let t := cexp (2 * I * u)
  have hq : ‖q‖ < 1 := norm_nome_sq_lt_one hτ
  have ht : t * t⁻¹ = 1 := mul_inv_cancel₀ (exp_ne_zero _)
  have hc : t + t⁻¹ = 2 * cos (2 * u) := by
    unfold t
    rw [← Complex.exp_neg, Complex.cos]
    rw [show 2 * I * u = 2 * u * I by ring, show -(2 * u * I) = -(2 * u) * I by ring]
    ring
  have hp (a : ℂ) : HasProd (fun k : ℕ => 1 - a * q ^ k) (qPochhammerInf a q) :=
    (multipliable_one_sub_mul_pow (w := a) hq).hasProd
  have hP := ((hp q).mul (hp (q * t))).mul (hp (q * t⁻¹))
  have he (k : ℕ) :
      (1 - q * q ^ k) * (1 - (q * t) * q ^ k) * (1 - (q * t⁻¹) * q ^ k) =
      (1 - e ^ (2 * (k + 1))) *
        (1 - 2 * e ^ (2 * (k + 1)) * cos (2 * u) + e ^ (4 * (k + 1))) := by
    have H₁ : e ^ (2 * (k + 1)) = q * q ^ k := by rw [pow_mul, pow_succ']
    have H₂ : e ^ (4 * (k + 1)) = (q * q ^ k) ^ 2 := by
      rw [← H₁, ← pow_mul]
      congr 1
      omega
    rw [H₁, H₂]
    linear_combination -(1 - q * q ^ k) * (q * q ^ k) * hc +
      (1 - q * q ^ k) * (q * q ^ k) ^ 2 * ht
  have hprod := (hP.congr_fun fun k => (he k).symm).tprod_eq
  have htheta := (jacobiThetaOneTau_hasProd u hτ).2
  change jacobiThetaOneTau u τ =
    I * cexp (π * I * τ / 4) * cexp (-I * u) * (1 - t) *
      (qPochhammerInf q q * qPochhammerInf (q * t) q * qPochhammerInf (q * t⁻¹) q)
  rw [htheta, hprod, show 2 * cexp (π * I * τ / 4) * sin u =
    cexp (π * I * τ / 4) * (2 * sin u) by ring, two_sin_eq_exp_difference]
  ring

/-- The cardinality of the division grid with the origin removed. -/
theorem card_divisionIndices {n : ℕ} (hn : 0 < n) :
    (divisionIndices n).card = n ^ 2 - 1 := by
  have h00 : (0, 0) ∈ (range n ×ˢ range n) := by simp [hn]
  rw [divisionIndices, card_erase_of_mem h00, card_product, card_range, pow_two]

/-- Restore the origin to a division sum whose summand vanishes there. -/
private theorem sum_divisionIndices_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (f : ℕ × ℕ → M) (h0 : f (0, 0) = 0) :
    ∑ p ∈ divisionIndices n, f p = ∑ j ∈ range n, ∑ l ∈ range n, f (j, l) := by
  have h00 : (0, 0) ∈ (range n ×ˢ range n) := by simp [hn]
  rw [← Finset.sum_product]
  simpa only [divisionIndices, h0, add_zero] using sum_erase_add (range n ×ˢ range n) f h00

/-- Sum of the complex casts of the first n naturals. -/
private theorem sum_complexCast_range (n : ℕ) :
    (∑ j ∈ range n, (j : ℂ)) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Sum of their complex squares. -/
private theorem sum_complexCast_sq_range (n : ℕ) :
    (∑ j ∈ range n, (j : ℂ) ^ 2) = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The first moment of a linear form over the nonzero division grid. -/
theorem sum_divisionIndices_linear {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    (∑ p ∈ divisionIndices n, ((p.1 : ℂ) * a + (p.2 : ℂ) * b)) =
      (n : ℂ) ^ 2 * (n - 1) / 2 * (a + b) := by
  rw [sum_divisionIndices_eq hn _ (by simp)]
  simp_rw [sum_add_distrib, ← sum_mul, sum_complexCast_range, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum, sum_complexCast_range]
  ring

/-- The second moment of a linear form over the nonzero division grid. -/
theorem sum_divisionIndices_sq {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    (∑ p ∈ divisionIndices n, ((p.1 : ℂ) * a + (p.2 : ℂ) * b) ^ 2) =
      (n : ℂ) ^ 2 * (n - 1) * (2 * n - 1) / 6 * (a ^ 2 + b ^ 2) +
        (n : ℂ) ^ 2 * (n - 1) ^ 2 / 2 * a * b := by
  rw [sum_divisionIndices_eq hn _ (by simp)]
  simp_rw [add_sq, mul_pow, show ∀ j l : ℕ,
    2 * ((j : ℂ) * a) * ((l : ℂ) * b) = ((j : ℂ) * (2 * a * b)) * (l : ℂ) by
      intro j l
      ring]
  simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_complexCast_range,
    sum_complexCast_sq_range, sum_const, card_range, nsmul_eq_mul]
  simp_rw [← mul_sum, ← sum_mul, sum_complexCast_range, sum_complexCast_sq_range]
  ring

end DLMF.Weierstrass.SigmaDivisionProducts
