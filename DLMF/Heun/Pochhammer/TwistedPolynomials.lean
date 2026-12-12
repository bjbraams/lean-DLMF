module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Polynomial primitives for the resonant Heun weight

If the sum of the three weight exponents is \(-m\), differentiation after multiplying
by the weight takes polynomials of degree at most \(m\) to polynomials of degree at most
\(m+1\). Nonresonance at zero makes this map injective. Consequently some nonzero linear
combination of a polynomial and its product with \(X\) has a primitive with the same weight.
-/

noncomputable section

open Polynomial

namespace DLMF.Heun

/-- Cubic denominator of the Heun differential equation. -/
private def heunPolynomialD (a : ℂ) : ℂ[X] := X * (X - 1) * (X - C a)

/-- Polynomial numerator of the first derivative coefficient in the Heun equation. -/
private def heunPolynomialS (a γ δ ε : ℂ) : ℂ[X] :=
  C γ * (X - 1) * (X - C a) + C δ * X * (X - C a) + C ε * X * (X - 1)

/-- Twisted derivative of a polynomial after clearing the Heun denominator. -/
private def heunPolynomialDerivative (a γ δ ε : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := heunPolynomialD a * p.derivative + heunPolynomialS a γ δ ε * p
  map_add' p q := by simp only [derivative_add, mul_add]; abel
  map_smul' c p := by simp

/-- Formula for the twisted polynomial derivative in terms of ordinary differentiation. -/
private theorem heunPolynomialDerivative_apply (a γ δ ε : ℂ) (p : ℂ[X]) :
    heunPolynomialDerivative a γ δ ε p =
      heunPolynomialD a * p.derivative + heunPolynomialS a γ δ ε * p := rfl

/-- Coefficient of a polynomial acted on by the Euler operator. -/
private theorem coeff_eulerPolynomial (p : ℂ[X]) (k : ℕ) :
    (X * p.derivative).coeff k = (k : ℂ) * p.coeff k := by
  cases k
  · simp
  · rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

/-- Coefficient formula for the twisted derivative. -/
private theorem coeff_heunPolynomialDerivative (a γ δ ε : ℂ) (p : ℂ[X]) (k : ℕ) :
    (heunPolynomialDerivative a γ δ ε p).coeff k =
      (if 2 ≤ k then (((k - 2 : ℕ) : ℂ) + (γ + δ + ε)) * p.coeff (k - 2) else 0) -
        (if 1 ≤ k then ((a + 1) * ((k - 1 : ℕ) : ℂ) + (γ * (a + 1) + δ * a + ε)) *
          p.coeff (k - 1) else 0) + a * ((k : ℂ) + γ) * p.coeff k := by
  let E := X * p.derivative
  have he : heunPolynomialDerivative a γ δ ε p =
      X ^ 2 * (E + C (γ + δ + ε) * p) -
        X ^ 1 * (C (a + 1) * E + C (γ * (a + 1) + δ * a + ε) * p) +
        C a * E + C (γ * a) * p := by
    simp only [heunPolynomialDerivative_apply, heunPolynomialD, heunPolynomialS, E, map_add,
      map_one, map_mul]
    ring
  rw [he]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', E, coeff_eulerPolynomial]
  split_ifs <;> ring

/-- The twisted derivative is injective under the nonresonance assumptions. -/
private theorem injective_heunPolynomialDerivative {a γ δ ε : ℂ} (ha : a ≠ 0)
    (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) :
    Function.Injective (heunPolynomialDerivative a γ δ ε) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  by_contra hn
  let k := p.natTrailingDegree
  have H := congrArg (fun q : ℂ[X] => q.coeff k) hp
  change (heunPolynomialDerivative a γ δ ε p).coeff k = 0 at H
  rw [coeff_heunPolynomialDerivative] at H
  have h₀ : (if 2 ≤ k then (((k - 2 : ℕ) : ℂ) + (γ + δ + ε)) * p.coeff (k - 2) else 0) = 0 := by
    split_ifs with hk
    · rw [coeff_eq_zero_of_lt_natTrailingDegree (by dsimp only [k]; omega), mul_zero]
    · rfl
  have h₁ : (if 1 ≤ k then ((a + 1) * ((k - 1 : ℕ) : ℂ) + (γ * (a + 1) + δ * a + ε)) *
        p.coeff (k - 1) else 0) = 0 := by
    split_ifs with hk
    · rw [coeff_eq_zero_of_lt_natTrailingDegree (by dsimp only [k]; omega), mul_zero]
    · rfl
  rw [h₀, h₁, sub_self, zero_add] at H
  have hkγ : (k : ℂ) + γ ≠ 0 := by
    intro he
    exact hγ k (by linear_combination he)
  exact (mul_ne_zero (mul_ne_zero ha hkγ) (coeff_natTrailingDegree_ne_zero.mpr hn)) H

/-- Coefficients above the degree bound for the twisted derivative vanish. -/
private theorem coeff_heunPolynomialDerivative_eq_zero_of_le {a γ δ ε : ℂ} {m k : ℕ}
    (hs : γ + δ + ε = -(m : ℂ)) {p : ℂ[X]} (hp : p.natDegree ≤ m) (hk : m + 2 ≤ k) :
    (heunPolynomialDerivative a γ δ ε p).coeff k = 0 := by
  have hp₁ : p.coeff (k - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp₂ : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_heunPolynomialDerivative, ite_eq_left (show 2 ≤ k by omega), hp₁, hp₂, mul_zero,
    mul_zero, ite_self, sub_zero, add_zero, hs]
  rcases eq_or_lt_of_le hk with rfl | hk'
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Linear map taking the first n coefficients of a polynomial. -/
private def heunPolynomialCoordinates (n : ℕ) : ℂ[X] →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i => lcoeff ℂ i

/-- Linear reconstruction of a polynomial from n coefficients. -/
private def heunPolynomialFromCoordinates (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ℂ[X] :=
  (degreeLT ℂ n).subtype.comp (degreeLTEquiv ℂ n).symm.toLinearMap

/-- Linear map multiplying a fixed polynomial by an affine factor. -/
private def heunPolynomialLinearFactor (P : ℂ[X]) : ℂ × ℂ →ₗ[ℂ] ℂ[X] where
  toFun c := (C c.1 + C c.2 * X) * P
  map_add' c d := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' c d := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, smul_eq_C_mul, RingHom.id_apply]
    ring

/-- Multiplication by an affine factor increases the degree by at most one. -/
private theorem heunPolynomialLinearFactor_natDegree_le (P : ℂ[X]) (c : ℂ × ℂ) :
    (heunPolynomialLinearFactor P c).natDegree ≤ P.natDegree + 1 := by
  have h : (C c.1 + C c.2 * (X : ℂ[X])).natDegree ≤ 1 := by
    refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le ..).trans (by simp)
  exact (natDegree_mul_le ..).trans (by omega)

/-- A nontrivial affine combination of the moments admits a twisted polynomial primitive. -/
private theorem exists_heunPolynomial_primitive {a γ δ ε : ℂ} (ha : a ≠ 0)
    (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) {m : ℕ} (hs : γ + δ + ε = -(m : ℂ))
    {P : ℂ[X]} (hP : P.natDegree ≤ m) :
    ∃ (c₀ c₁ : ℂ) (Q : ℂ[X]), (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      heunPolynomialDerivative a γ δ ε Q = (C c₀ + C c₁ * X) * P := by
  let D := heunPolynomialDerivative a γ δ ε
  let L := heunPolynomialFromCoordinates (m + 1)
  let T := heunPolynomialLinearFactor P
  let R := heunPolynomialCoordinates (m + 2)
  let W : ((Fin (m + 1) → ℂ) × (ℂ × ℂ)) →ₗ[ℂ] (Fin (m + 2) → ℂ) :=
    (R.comp (D.comp L)).coprod (-(R.comp T))
  have hW : ¬ Function.Injective W := fun hw => by
    have H := LinearMap.finrank_le_finrank_of_injective hw
    simp [Module.finrank_prod] at H
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hW
  let z := x - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hWz : W z = 0 := by rw [show z = x - y from rfl, map_sub, he, sub_self]
  let Q := L z.1
  let c := z.2
  have hQ : Q.natDegree ≤ m := by
    have H : Q ∈ degreeLT ℂ (m + 1) := ((degreeLTEquiv ℂ (m + 1)).symm z.1).2
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at H
    exact natDegree_le_of_degree_le H
  have hpol : D Q = T c := by
    ext k
    by_cases hk : k < m + 2
    · have H := congrFun hWz (⟨k, hk⟩ : Fin (m + 2))
      change (D Q).coeff k + -(T c).coeff k = 0 at H
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using H)
    · rw [coeff_heunPolynomialDerivative_eq_zero_of_le hs hQ (by omega),
        coeff_eq_zero_of_natDegree_lt ((heunPolynomialLinearFactor_natDegree_le P c).trans_lt
          (by omega))]
  have hc : c ≠ 0 := by
    intro he'
    rw [he', map_zero] at hpol
    have hDz := injective_heunPolynomialDerivative ha (δ := δ) (ε := ε) hγ
    have hz₀ : Q = 0 := hDz (hpol.trans (map_zero D).symm)
    have hL : Function.Injective L :=
      Subtype.val_injective.comp (degreeLTEquiv ℂ (m + 1)).symm.injective
    have hp : z.1 = 0 := hL (hz₀.trans (map_zero L).symm)
    apply hz
    exact Prod.ext hp he'
  refine ⟨c.1, c.2, Q, ?_, hpol⟩
  by_contra! h
  exact hc (Prod.ext h.1 h.2)

end DLMF.Heun
