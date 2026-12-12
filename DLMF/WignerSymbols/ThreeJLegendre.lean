/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.Legendre.Basic.Harmonics
import DLMF.WignerSymbols.LegendreProducts
import all DLMF.WignerSymbols.ThreeJLadder
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJSymmetric
import DLMF.Legendre.Harmonics
import DLMF.Legendre.HarmonicsRodrigues
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# `3j` symbols, Legendre polynomials and spherical harmonics

Products and integrals of Legendre polynomials and spherical harmonics in terms of `3j`
symbols (DLMF §34.3(vii)).

## Main results

* `legendrePolynomialP_mul_legendrePolynomialP`: DLMF 34.3.19, for every complex argument (stronger
  than DLMF).
* `sphericalHarmonic_mul_sphericalHarmonic`: DLMF 34.3.20.
* `integral_legendrePolynomialP_mul_mul`: DLMF 34.3.21.
* `integral_sphericalHarmonic_mul_mul`: Gaunt's integral, DLMF 34.3.22.

## Implementation notes

The Legendre polynomials `P_l` of §18.3 are `DLMF.OrthogonalPolynomials.legendrePolynomialP` and the
spherical harmonics `Y_{l,m}` of §14.30 are `DLMF.Legendre.sphericalHarmonic` (with
`Y_{l,m} = 0` for `|m| > l`). The sums over `l` run over `0, …, l₁ + l₂` and over
`m = -l, …, l`; the summands vanish outside the triangle conditions.

The proof of DLMF 34.3.20 (namespace `Gaunt`) works with the real angular parts
`H l m θ = Y_{l,m}(θ, 0)`, which are `sin^{|m|} θ` times polynomials in `cos θ`. The polar Gaunt
integral `∫₀^π H₁ H₂ H₃ sin θ dθ` is annihilated by the total raising operator: the raising
relation `(d/dθ - m cot θ) H_{l,m} = √((l-m)(l+m+1)) H_{l,m+1}` and an integration by parts
against `sin θ`. By the reversal symmetry it is annihilated by the total lowering operator too,
so it is a multiple of the `3j` symbol (`eq_mul_wigner3j_of_ladderInvariant`); the multiple
comes from DLMF 34.3.21 at zero projections and from parity. The product `H₁ H₂` is
`sin^{|m₁+m₂|} θ` times a polynomial in `cos θ` of degree `≤ l₁ + l₂ - |m₁ + m₂|`, hence a
combination of the `H_{l, m₁+m₂}`, `l ≤ l₁ + l₂`, whose coefficients are Gaunt integrals by
orthonormality (DLMF 14.30.8).
-/

public noncomputable section

open Finset MeasureTheory intervalIntegral
open scoped Real

namespace DLMF.WignerSymbols

open DLMF.OrthogonalPolynomials DLMF.Legendre

/-- DLMF 34.3.19, for every complex argument (stronger than DLMF, which takes `x = cos θ`):
`P_{l₁}(x) P_{l₂}(x) = ∑_l (2l+1) (l₁ l₂ l; 0 0 0)² P_l(x)`. -/
@[dlmf 34.3.E19]
theorem legendrePolynomialP_mul_legendrePolynomialP (l₁ l₂ : ℕ) (x : ℂ) :
    legendrePolynomialP l₁ x * legendrePolynomialP l₂ x =
      ∑ l ∈ range (l₁ + l₂ + 1),
        ((2 * (l : ℝ) + 1) * wigner3j l₁ l₂ l 0 0 0 ^ 2 : ℝ) * legendrePolynomialP l x := by
  exact LegendreProducts.linearization l₁ l₂ x

namespace Gaunt

/-- The `k`-th derivative of the real Legendre polynomial. -/
private noncomputable def dQ (l k : ℕ) : Polynomial ℝ := Polynomial.derivative^[k]
    (legendrePolynomial l)

/-- One more derivative of the Legendre polynomial. -/
private theorem dQ_succ (l k : ℕ) : dQ l (k + 1) = Polynomial.derivative (dQ l k) := by
  simp only [dQ, Function.iterate_succ_apply']

/-- The differentiated Legendre equation for the real Legendre polynomial. -/
private theorem legendre_ode_deriv (l k : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (dQ l (k + 2)).eval x - 2 * (k + 1) * x * (dQ l (k + 1)).eval x +
      ((l : ℝ) - k) * (l + k + 1) * (dQ l k).eval x = 0 := by
  have h := RodriguesOrder.ode l k (x : ℂ)
  have e : ∀ j, (((dQ l j).eval x : ℝ) : ℂ) = (2 ^ l * (l.factorial : ℂ))⁻¹ *
      iteratedDeriv (j + l) (fun z : ℂ => (z ^ 2 - 1) ^ l) x := by
    intro j
    rw [dQ, ← iteratedDeriv_legendrePolynomialP_ofReal, iteratedDeriv_legendrePolynomialP_rodrigues]
  have key : ((((1 - x ^ 2) * (dQ l (k + 2)).eval x - 2 * (k + 1) * x * (dQ l (k + 1)).eval x +
      ((l : ℝ) - k) * (l + k + 1) * (dQ l k).eval x : ℝ)) : ℂ) = 0 := by
    push_cast
    rw [e, e, e, show k + 2 + l = l + k + 2 by ring, show k + 1 + l = l + k + 1 by ring,
      show k + l = l + k by ring]
    linear_combination (-(2 ^ l * (l.factorial : ℂ))⁻¹) * h
  exact_mod_cast key

/-- The polynomial Ferrers function as a real function of the angle. -/
private noncomputable def g (l m : ℕ) (θ : ℝ) : ℝ :=
  (-1) ^ m * Real.sin θ ^ m * (dQ l m).eval (Real.cos θ)

/-- The derivative of the angular Ferrers function. -/
private theorem hasDerivAt_g (l m : ℕ) (θ : ℝ) :
    HasDerivAt (g l m) ((-1) ^ m * (m * Real.sin θ ^ (m - 1) * Real.cos θ *
      (dQ l m).eval (Real.cos θ)) + g l (m + 1) θ) θ := by
  have h1 := ((Real.hasDerivAt_sin θ).pow m)
  have h2 := (Polynomial.hasDerivAt (dQ l m) (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have h3 := (h1.mul h2).const_mul ((-1 : ℝ) ^ m)
  convert h3 using 1
  · ext t; simp [g, mul_assoc]
  · simp only [g, dQ_succ, pow_succ, Function.comp_apply, Pi.pow_apply]; ring

/-- `sin θ` times the derivative of `g l m`: the raising relation of the Ferrers functions. -/
private theorem sin_mul_deriv_g (l m : ℕ) (θ : ℝ) :
    Real.sin θ * ((-1) ^ m * (m * Real.sin θ ^ (m - 1) * Real.cos θ *
      (dQ l m).eval (Real.cos θ)) + g l (m + 1) θ) =
      m * Real.cos θ * g l m θ + Real.sin θ * g l (m + 1) θ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [g, Nat.add_sub_cancel, pow_succ]; ring

/-- The lowering three-term relation of the angular Ferrers functions. -/
private theorem g_three_term (l k : ℕ) (θ : ℝ) :
    Real.sin θ * g l (k + 2) θ + 2 * (k + 1) * Real.cos θ * g l (k + 1) θ +
      ((l : ℝ) - k) * (l + k + 1) * Real.sin θ * g l k θ = 0 := by
  have h := legendre_ode_deriv l k (Real.cos θ)
  have hs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
  rw [hs] at h
  simp only [g]
  linear_combination (-1) ^ k * Real.sin θ ^ (k + 1) * h

/-- The real Legendre polynomial has degree at most its index. -/
private theorem natDegree_legendrePolynomial_le' (n : ℕ) : (legendrePolynomial n).natDegree ≤ n :=
    by
  have hm : (((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ))).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (by simp)
  have ha : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hm ha).trans (by simp))

/-- The angular Ferrers function of order `l + 1` vanishes. -/
private theorem g_top (l : ℕ) (θ : ℝ) : g l (l + 1) θ = 0 := by
  have : dQ l (l + 1) = 0 :=
    Polynomial.iterate_derivative_eq_zero ((natDegree_legendrePolynomial_le' l).trans_lt (by omega))
  simp [g, this]

/-- The normalization of `Y_{l,k}`. -/
private noncomputable def N (l k : ℕ) : ℝ :=
  Real.sqrt (((l - k).factorial : ℝ) * (2 * l + 1) / (4 * π * (l + k).factorial))

/-- The ratio of consecutive normalizations is the raising coefficient. -/
private theorem N_succ {l k : ℕ} (hk : k + 1 ≤ l) :
    N l k = Real.sqrt (((l : ℝ) - k) * (l + k + 1)) * N l (k + 1) := by
  rw [N, N, ← Real.sqrt_mul (by nlinarith [show (k : ℝ) + 1 ≤ l by exact_mod_cast hk])]
  congr 1
  have h1 : (l - k).factorial = (l - k) * (l - (k + 1)).factorial := by
    rw [show l - k = l - (k + 1) + 1 by omega, Nat.factorial_succ]
  have h2 : (l + (k + 1)).factorial = (l + k + 1) * (l + k).factorial := by
    rw [show l + (k + 1) = l + k + 1 by omega, Nat.factorial_succ]
  rw [h1, h2]
  push_cast [Nat.cast_sub (show k ≤ l by omega), Nat.cast_sub hk]
  have : (0 : ℝ) < (l + k).factorial := by positivity
  field_simp

/-- The angular part of `Y_{l,m}` at `φ = 0`, as a real function of `θ ∈ ℝ`. -/
private noncomputable def H (l : ℕ) (m : ℤ) (θ : ℝ) : ℝ :=
  if l < m.natAbs then 0
  else if m < 0 then (-1) ^ m.natAbs * N l m.natAbs * g l m.natAbs θ
  else N l m.natAbs * g l m.natAbs θ

/-- The angular part for a nonnegative order `k ≤ l`. -/
private theorem H_nat {l k : ℕ} (hk : k ≤ l) (θ : ℝ) : H l k θ = N l k * g l k θ := by
  simp [H, show ¬ l < k by omega]

/-- The angular part for a negative order `-k`, `k ≤ l`. -/
private theorem H_neg {l k : ℕ} (hk : k ≤ l) (θ : ℝ) : H l (-k) θ = (-1) ^ k * N l k * g l k θ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [H]
  · simp [H, show ¬ l < k by omega, hk0]

/-- The angular part vanishes for `|m| > l`. -/
private theorem H_out {l : ℕ} {m : ℤ} (h : l < m.natAbs) (θ : ℝ) : H l m θ = 0 := by
  simp [H, h]

/-- The raising coefficient `√((l-m)(l+m+1))`. -/
private noncomputable def R (l : ℕ) (m : ℤ) : ℝ := Real.sqrt (((l : ℝ) - m) * (l + m + 1))

/-- The raising relation `(d/dθ - m cot θ) Y_{l,m} = √((l-m)(l+m+1)) Y_{l,m+1}`, multiplied
by `sin θ`. -/
private theorem H_ladder (l : ℕ) (m : ℤ) (θ : ℝ) : ∃ D, HasDerivAt (H l m) D θ ∧
    Real.sin θ * D = m * Real.cos θ * H l m θ + R l m * Real.sin θ * H l (m + 1) θ := by
  by_cases hout : l < m.natAbs
  · refine ⟨0, ?_, ?_⟩
    · have : H l m = fun _ => 0 := funext (H_out hout)
      rw [this]; exact hasDerivAt_const _ _
    rw [H_out hout]
    rcases lt_or_ge m 0 with hm | hm
    · by_cases he : m = -(l + 1)
      · subst he; simp [R]
      · rw [H_out (by omega)]; ring
    · rw [H_out (by omega)]; ring
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨m.natAbs - 1, by omega⟩
    have hk : k + 1 ≤ l := by omega
    have hH : H l (-((k + 1 : ℕ) : ℤ)) = fun t => (-1) ^ (k + 1) * N l (k + 1) * g l (k + 1) t :=
      funext (H_neg hk)
    refine ⟨_, hH ▸ (hasDerivAt_g l (k + 1) θ).const_mul ((-1) ^ (k + 1) * N l (k + 1)), ?_⟩
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, H_neg hk, H_neg (by omega),
      mul_left_comm, sin_mul_deriv_g, N_succ hk]
    have h3 := g_three_term l k θ
    have hR : R l (-((k + 1 : ℕ) : ℤ)) * Real.sqrt (((l : ℝ) - k) * (l + k + 1)) =
        ((l : ℝ) - k) * (l + k + 1) := by
      have hpos : 0 ≤ ((l : ℝ) - k) * (l + k + 1) := by
        nlinarith [show (k : ℝ) + 1 ≤ l by exact_mod_cast hk]
      have : R l (-((k + 1 : ℕ) : ℤ)) = Real.sqrt (((l : ℝ) - k) * (l + k + 1)) := by
        rw [R]; congr 1; push_cast; ring
      rw [this, Real.mul_self_sqrt hpos]
    push_cast at hR ⊢
    linear_combination (-1) ^ (k + 1) * N l (k + 1) * h3 -
      (-1) ^ k * N l (k + 1) * Real.sin θ * g l k θ * hR
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≤ l := by omega
    have hH : H l (k : ℤ) = fun t => N l k * g l k t := funext (H_nat hk)
    refine ⟨_, hH ▸ (hasDerivAt_g l k θ).const_mul (N l k), ?_⟩
    rw [H_nat hk, mul_left_comm, sin_mul_deriv_g]
    rcases hk.lt_or_eq with hk | rfl
    · rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, H_nat hk, N_succ hk, R]
      push_cast; ring
    · rw [g_top, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, H_out (by omega)]
      push_cast; ring

/-- The angular Ferrers function is continuous. -/
private theorem continuous_g (l m : ℕ) : Continuous (g l m) := by
  unfold g
  have := (dQ l m).continuous
  fun_prop

/-- The angular part is continuous. -/
private theorem continuous_H (l : ℕ) (m : ℤ) : Continuous (H l m) := by
  unfold H
  have := continuous_g l m.natAbs
  split_ifs <;> fun_prop

/-- The polar Gaunt integral `∫₀^π Y₁ Y₂ Y₃ sin θ dθ` of the angular parts. -/
private noncomputable def J (l₁ l₂ l₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ * Real.sin θ

/-- The polar Gaunt integral is annihilated by the total raising operator. -/
private theorem J_ladder (l₁ l₂ l₃ : ℕ) {m₁ m₂ m₃ : ℤ} (hm : m₁ + m₂ + m₃ = -1) :
    R l₁ m₁ * J l₁ l₂ l₃ (m₁ + 1) m₂ m₃ + R l₂ m₂ * J l₁ l₂ l₃ m₁ (m₂ + 1) m₃ +
      R l₃ m₃ * J l₁ l₂ l₃ m₁ m₂ (m₃ + 1) = 0 := by
  set F : ℝ → ℝ := fun θ => Real.sin θ * (H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ)
  set F' : ℝ → ℝ := fun θ =>
    R l₁ m₁ * (H l₁ (m₁ + 1) θ * H l₂ m₂ θ * H l₃ m₃ θ * Real.sin θ) +
    R l₂ m₂ * (H l₁ m₁ θ * H l₂ (m₂ + 1) θ * H l₃ m₃ θ * Real.sin θ) +
    R l₃ m₃ * (H l₁ m₁ θ * H l₂ m₂ θ * H l₃ (m₃ + 1) θ * Real.sin θ)
  have hd : ∀ θ, HasDerivAt F (F' θ) θ := by
    intro θ
    obtain ⟨D₁, h₁, e₁⟩ := H_ladder l₁ m₁ θ
    obtain ⟨D₂, h₂, e₂⟩ := H_ladder l₂ m₂ θ
    obtain ⟨D₃, h₃, e₃⟩ := H_ladder l₃ m₃ θ
    have h := (Real.hasDerivAt_sin θ).mul ((h₁.mul h₂).mul h₃)
    convert h using 1
    have hm' : (m₁ : ℝ) + m₂ + m₃ = -1 := by exact_mod_cast hm
    simp only [F', Pi.mul_apply]
    linear_combination (-(H l₂ m₂ θ * H l₃ m₃ θ)) * e₁ - H l₁ m₁ θ * H l₃ m₃ θ * e₂ -
      H l₁ m₁ θ * H l₂ m₂ θ * e₃ - Real.cos θ * H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ * hm'
  have hc : Continuous F' := by
    have := continuous_H l₁ m₁; have := continuous_H l₂ m₂; have := continuous_H l₃ m₃
    have := continuous_H l₁ (m₁ + 1); have := continuous_H l₂ (m₂ + 1)
    have := continuous_H l₃ (m₃ + 1)
    simp only [F']; fun_prop
  have hI := integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable 0 π)
  simp only [F, Real.sin_pi, Real.sin_zero, zero_mul, sub_zero] at hI
  have hi : ∀ (a b c : ℤ), IntervalIntegrable
      (fun θ => H l₁ a θ * H l₂ b θ * H l₃ c θ * Real.sin θ) volume 0 π := by
    intro a b c
    have := continuous_H l₁ a; have := continuous_H l₂ b; have := continuous_H l₃ c
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add ((hi _ _ _).const_mul _ |>.add ((hi _ _ _).const_mul _))
    ((hi _ _ _).const_mul _), intervalIntegral.integral_add ((hi _ _ _).const_mul _)
    ((hi _ _ _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  simpa only [J] using hI

/-- The angular part of order `-m` is `(-1)^m` times that of order `m`. -/
private theorem H_neg_eq (l : ℕ) (m : ℤ) (θ : ℝ) : H l (-m) θ = (-1 : ℝ) ^ m * H l m θ := by
  by_cases hout : l < m.natAbs
  · rw [H_out hout, H_out (by simpa using hout)]; ring
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≤ l := by omega
    rw [neg_neg, H_nat hk, H_neg hk, zpow_neg, zpow_natCast, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≤ l := by omega
    rw [H_nat hk, H_neg hk, zpow_natCast]; ring

/-- The polar Gaunt integral is invariant under reversal of the projections. -/
private theorem J_neg (l₁ l₂ l₃ : ℕ) {m₁ m₂ m₃ : ℤ} (hm : m₁ + m₂ + m₃ = 0) :
    J l₁ l₂ l₃ (-m₁) (-m₂) (-m₃) = J l₁ l₂ l₃ m₁ m₂ m₃ := by
  have hs : (-1 : ℝ) ^ m₁ * (-1) ^ m₂ * (-1) ^ m₃ = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hm, zpow_zero]
  simp only [J, H_neg_eq]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  linear_combination H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ * Real.sin θ * hs

/-- The polar Gaunt integral vanishes for `|m₁| > l₁`. -/
private theorem J_out₁ {l₁ : ℕ} (l₂ l₃ : ℕ) {m₁ : ℤ} (m₂ m₃ : ℤ) (h : l₁ < m₁.natAbs) :
    J l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
  simp [J, H_out h]

/-- The polar Gaunt integral vanishes for `|m₂| > l₂`. -/
private theorem J_out₂ (l₁ : ℕ) {l₂ : ℕ} (l₃ : ℕ) (m₁ : ℤ) {m₂ : ℤ} (m₃ : ℤ) (h : l₂ < m₂.natAbs) :
    J l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
  simp [J, H_out h]

/-- The polar Gaunt integral vanishes for `|m₃| > l₃`. -/
private theorem J_out₃ (l₁ l₂ : ℕ) {l₃ : ℕ} (m₁ m₂ : ℤ) {m₃ : ℤ} (h : l₃ < m₃.natAbs) :
    J l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
  simp [J, H_out h]

/-- Integrality of a rational. -/
private def IsInt (q : ℚ) : Prop := ∃ m : ℤ, q = m

/-- Integrality is invariant under adding one. -/
private theorem isInt_add_one {q : ℚ} : IsInt (q + 1) ↔ IsInt q :=
  ⟨fun ⟨m, h⟩ => ⟨m - 1, by push_cast; linarith⟩, fun ⟨m, h⟩ => ⟨m + 1, by push_cast; linarith⟩⟩

/-- Integrality is invariant under negation. -/
private theorem isInt_neg {q : ℚ} : IsInt (-q) ↔ IsInt q :=
  ⟨fun ⟨m, h⟩ => ⟨-m, by push_cast; linarith⟩, fun ⟨m, h⟩ => ⟨-m, by push_cast; linarith⟩⟩

open Classical in
/-- The polar Gaunt integral as a function of rational projections, cut to integer
projections with zero sum. -/
private noncomputable def Fq (l₁ l₂ l₃ : ℕ) (n₁ n₂ n₃ : ℚ) : ℝ :=
  if (IsInt n₁ ∧ IsInt n₂ ∧ IsInt n₃) ∧ n₁ + n₂ + n₃ = 0 then J l₁ l₂ l₃ ⌊n₁⌋ ⌊n₂⌋ ⌊n₃⌋ else 0

/-- `Fq` at integer projections. -/
private theorem Fq_int (l₁ l₂ l₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    Fq l₁ l₂ l₃ m₁ m₂ m₃ = if m₁ + m₂ + m₃ = 0 then J l₁ l₂ l₃ m₁ m₂ m₃ else 0 := by
  have hi : ∀ m : ℤ, IsInt (m : ℚ) := fun m => ⟨m, rfl⟩
  simp only [Fq, hi, Int.floor_intCast, true_and]
  congr 1
  exact propext ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- `Fq` vanishes off integer projections. -/
private theorem Fq_of_not {l₁ l₂ l₃ : ℕ} {n₁ n₂ n₃ : ℚ} (h : ¬(IsInt n₁ ∧ IsInt n₂ ∧ IsInt n₃)) :
    Fq l₁ l₂ l₃ n₁ n₂ n₃ = 0 := by
  simp [Fq, h]

/-- The ladder coefficient at an integer projection is the raising coefficient. -/
private theorem lowerCoeff_int (l : ℕ) (m : ℤ) : lowerCoeff l ((m : ℚ) + 1) = R l m := by
  rw [lowerCoeff, R]; congr 1; push_cast; ring

/-- `Fq` is annihilated by the total raising operator. -/
private theorem Fq_ladder_lower (l₁ l₂ l₃ : ℕ) :
    IsLadderInvariant (fun j n => lowerCoeff j (n + 1)) 1 l₁ l₂ l₃ (Fq l₁ l₂ l₃) := by
  intro n₁ n₂ n₃
  by_cases hi : IsInt n₁ ∧ IsInt n₂ ∧ IsInt n₃
  · obtain ⟨⟨m₁, rfl⟩, ⟨m₂, rfl⟩, ⟨m₃, rfl⟩⟩ := hi
    simp only [lowerCoeff_int]
    rw [show (m₁ : ℚ) + 1 = ((m₁ + 1 : ℤ) : ℚ) by push_cast; ring,
      show (m₂ : ℚ) + 1 = ((m₂ + 1 : ℤ) : ℚ) by push_cast; ring,
      show (m₃ : ℚ) + 1 = ((m₃ + 1 : ℤ) : ℚ) by push_cast; ring, Fq_int, Fq_int, Fq_int]
    by_cases hs : m₁ + m₂ + m₃ = -1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      exact J_ladder l₁ l₂ l₃ hs
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [Fq_of_not, Fq_of_not, Fq_of_not] <;> simp_all [isInt_add_one]

/-- `Fq` is invariant under reversal of the projections. -/
private theorem Fq_neg (l₁ l₂ l₃ : ℕ) (n₁ n₂ n₃ : ℚ) :
    Fq l₁ l₂ l₃ (-n₁) (-n₂) (-n₃) = Fq l₁ l₂ l₃ n₁ n₂ n₃ := by
  by_cases hi : IsInt n₁ ∧ IsInt n₂ ∧ IsInt n₃
  · obtain ⟨⟨m₁, rfl⟩, ⟨m₂, rfl⟩, ⟨m₃, rfl⟩⟩ := hi
    rw [show -(m₁ : ℚ) = ((-m₁ : ℤ) : ℚ) by push_cast; ring,
      show -(m₂ : ℚ) = ((-m₂ : ℤ) : ℚ) by push_cast; ring,
      show -(m₃ : ℚ) = ((-m₃ : ℤ) : ℚ) by push_cast; ring, Fq_int, Fq_int]
    by_cases hs : m₁ + m₂ + m₃ = 0
    · rw [ite_eq_left (by omega), ite_eq_left hs, J_neg l₁ l₂ l₃ hs]
    · rw [ite_eq_right (by omega), ite_eq_right hs]
  · rw [Fq_of_not hi, Fq_of_not (by simpa [isInt_neg] using hi)]

/-- `Fq` is annihilated by the total lowering operator. -/
private theorem Fq_ladder_raise (l₁ l₂ l₃ : ℕ) :
    IsLadderInvariant lowerCoeff (-1) l₁ l₂ l₃ (Fq l₁ l₂ l₃) := by
  intro n₁ n₂ n₃
  have h := Fq_ladder_lower l₁ l₂ l₃ (-n₁) (-n₂) (-n₃)
  dsimp only at h
  have e : ∀ l n, lowerCoeff l n = lowerCoeff l (-n + 1) := fun l n => by
    rw [← lowerCoeff_neg, neg_neg]
  have f1 : Fq l₁ l₂ l₃ (n₁ + -1) n₂ n₃ = Fq l₁ l₂ l₃ (-n₁ + 1) (-n₂) (-n₃) := by
    rw [← Fq_neg l₁ l₂ l₃ (n₁ + -1)]; congr 1; ring
  have f2 : Fq l₁ l₂ l₃ n₁ (n₂ + -1) n₃ = Fq l₁ l₂ l₃ (-n₁) (-n₂ + 1) (-n₃) := by
    rw [← Fq_neg l₁ l₂ l₃ n₁ (n₂ + -1)]; congr 1; ring
  have f3 : Fq l₁ l₂ l₃ n₁ n₂ (n₃ + -1) = Fq l₁ l₂ l₃ (-n₁) (-n₂) (-n₃ + 1) := by
    rw [← Fq_neg l₁ l₂ l₃ n₁ n₂ (n₃ + -1)]; congr 1; ring
  rw [f1, f2, f3, e l₁, e l₂, e l₃]
  exact h

/-- An integer `m` with `|m| ≤ l` is a projection of `l`. -/
private theorem isProjection_of_le {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) : IsProjection l m := by
  have e : ∀ z : ℤ, 0 ≤ z → (z : ℚ) = ((z.toNat : ℕ) : ℚ) := fun z hz => by
    rw [show ((z.toNat : ℕ) : ℚ) = ((z.toNat : ℤ) : ℚ) by norm_cast, Int.toNat_of_nonneg hz]
  exact ⟨⟨(l - m).toNat, by rw [← e _ (by omega)]; push_cast; ring⟩,
    ⟨(l + m).toNat, by rw [← e _ (by omega)]; push_cast; ring⟩⟩

/-- `Fq` has the support of a `3j` symbol. -/
private theorem Fq_supported (l₁ l₂ l₃ : ℕ) : IsThreeJSupported l₁ l₂ l₃ (Fq l₁ l₂ l₃) := by
  intro n₁ n₂ n₃ hne
  by_cases hi : IsInt n₁ ∧ IsInt n₂ ∧ IsInt n₃
  · obtain ⟨⟨m₁, rfl⟩, ⟨m₂, rfl⟩, ⟨m₃, rfl⟩⟩ := hi
    rw [Fq_int] at hne
    split_ifs at hne with hs
    refine ⟨isProjection_of_le ?_, isProjection_of_le ?_, isProjection_of_le ?_,
      by exact_mod_cast hs⟩
    · by_contra h; exact hne (J_out₁ _ _ _ _ (by omega))
    · by_contra h; exact hne (J_out₂ _ _ _ _ (by omega))
    · by_contra h; exact hne (J_out₃ _ _ _ _ (by omega))
    · exact absurd rfl hne
  · exact absurd (Fq_of_not hi) hne

/-- Parity of the derivatives of the Legendre polynomial. -/
private theorem dQ_neg (l k : ℕ) (x : ℝ) :
    (dQ l k).eval (-x) = (-1) ^ (l + k) * (dQ l k).eval x := by
  have hp : (dQ l k).comp (-Polynomial.X) = Polynomial.C ((-1) ^ (l + k)) * dQ l k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy => ?_)
    have h := ferrersPNat_neg l k y
    have hs : (Real.sqrt (1 - y ^ 2) : ℂ) ^ k ≠ 0 := by
      have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      exact pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 this).ne')
    simp only [ferrersPNat, Complex.ofReal_neg, neg_sq] at h
    rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring,
      iteratedDeriv_legendrePolynomialP_ofReal, iteratedDeriv_legendrePolynomialP_ofReal] at h
    have h' : (((dQ l k).eval (-y) : ℝ) : ℂ) = (((-1) ^ (l + k) * (dQ l k).eval y : ℝ) : ℂ) := by
      have hk : ((-1 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ (mul_ne_zero hk hs)
      push_cast
      simp only [dQ]
      linear_combination h
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact_mod_cast h'
  have := congrArg (Polynomial.eval x) hp
  simpa using this

/-- Parity of the angular Ferrers function under `θ ↦ π - θ`. -/
private theorem g_pi_sub (l k : ℕ) (θ : ℝ) : g l k (π - θ) = (-1) ^ (l + k) * g l k θ := by
  simp only [g, Real.sin_pi_sub, Real.cos_pi_sub, dQ_neg]; ring

/-- Parity of the angular part under `θ ↦ π - θ`. -/
private theorem H_pi_sub (l : ℕ) (m : ℤ) (θ : ℝ) :
    H l m (π - θ) = (-1) ^ (l + m.natAbs) * H l m θ := by
  unfold H; split_ifs <;> (try simp only [g_pi_sub]) <;> ring

/-- The polar Gaunt integral vanishes for odd `l₁ + l₂ + l₃`. -/
private theorem J_odd {l₁ l₂ l₃ : ℕ} (h : Odd (l₁ + l₂ + l₃)) {m₁ m₂ m₃ : ℤ}
    (hm : m₁ + m₂ + m₃ = 0) :
    J l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
  have key : ∀ z : ℤ, ((-1 : ℝ)) ^ z.natAbs = (-1 : ℝ) ^ z := by
    intro z
    rcases Int.natAbs_eq z with h | h
    · conv_rhs => rw [h]
      rw [zpow_natCast]
    · conv_rhs => rw [h]
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hs : ((-1 : ℝ) ^ (l₁ + m₁.natAbs)) * (-1) ^ (l₂ + m₂.natAbs) * (-1) ^ (l₃ + m₃.natAbs) =
      -1 := by
    simp only [pow_add, key]
    have h1 : (-1 : ℝ) ^ m₁ * (-1) ^ m₂ * (-1) ^ m₃ = 1 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hm, zpow_zero]
    have h2 : (-1 : ℝ) ^ l₁ * (-1) ^ l₂ * (-1) ^ l₃ = -1 := by
      rw [← pow_add, ← pow_add, h.neg_one_pow]
    linear_combination (-1 : ℝ) ^ m₁ * (-1) ^ m₂ * (-1) ^ m₃ * h2 - h1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ * Real.sin θ) π (a := 0) (b := π)
  simp only [sub_self, sub_zero, H_pi_sub, Real.sin_pi_sub] at hsub
  have hJ : J l₁ l₂ l₃ m₁ m₂ m₃ = -J l₁ l₂ l₃ m₁ m₂ m₃ := by
    conv_lhs => rw [J, ← hsub]
    rw [J, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    linear_combination H l₁ m₁ θ * H l₂ m₂ θ * H l₃ m₃ θ * Real.sin θ * hs
  linarith

/-- The angular part of order zero is a normalized Legendre polynomial. -/
private theorem H_zero (l : ℕ) (θ : ℝ) : H l 0 θ = N l 0 * (legendrePolynomial l).eval (Real.cos θ)
    := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, H_nat (Nat.zero_le _)]
  simp [g, dQ]

/-- The polar Gaunt integral at zero projections (DLMF 34.3.21). -/
private theorem J_zero (l₁ l₂ l₃ : ℕ) :
    J l₁ l₂ l₃ 0 0 0 = N l₁ 0 * N l₂ 0 * N l₃ 0 * (2 * wigner3j l₁ l₂ l₃ 0 0 0 ^ 2) := by
  have h := LegendreProducts.triple_integral_cos l₁ l₂ l₃
  have e : ∀ l θ, legendrePolynomialP l (Real.cos θ : ℂ) =
      (((legendrePolynomial l).eval (Real.cos θ) : ℝ) : ℂ) := fun l θ => by
    rw [legendrePolynomialP_eq_eval, Polynomial.eval_ofReal_map_ofRealHom]
  simp only [e] at h
  have h' : ∫ θ in (0 : ℝ)..π, (legendrePolynomial l₁).eval (Real.cos θ) *
      (legendrePolynomial l₂).eval (Real.cos θ) * (legendrePolynomial l₃).eval (Real.cos θ) *
          Real.sin θ =
      2 * wigner3j l₁ l₂ l₃ 0 0 0 ^ 2 := by
    apply Complex.ofReal_injective
    rw [← h, ← intervalIntegral.integral_ofReal]
    push_cast; rfl
  rw [J, ← h', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [H_zero]; ring

/-- The zero-projection `3j` symbol of a triad with even sum is nonzero. -/
private theorem wigner3j_zero_ne_zero {l₁ l₂ l₃ : ℕ} (hT : IsTriad l₁ l₂ l₃)
    (he : Even (l₁ + l₂ + l₃)) :
    wigner3j l₁ l₂ l₃ 0 0 0 ≠ 0 := by
  obtain ⟨n, hn⟩ := he
  rw [wigner3j_zero_zero_zero_of_even hT ⟨l₁, rfl⟩ ⟨l₂, rfl⟩ ⟨l₃, rfl⟩ n
    (by rw [two_mul]; exact_mod_cast hn)]
  have hr : ∀ x, 0 < ratFactorial x := fun x => by rw [ratFactorial_def]; positivity
  have h1 := hr (2 * n - 2 * (l₁ : ℚ)); have h2 := hr (2 * n - 2 * (l₂ : ℚ))
  have h3 := hr (2 * n - 2 * (l₃ : ℚ)); have h4 := hr (2 * n + 1)
  have h5 := hr (n - (l₁ : ℚ)); have h6 := hr (n - (l₂ : ℚ)); have h7 := hr (n - (l₃ : ℚ))
  have hs := Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos h1 h2) h3) h4)
  have : (0 : ℝ) < n.factorial := by positivity
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs.ne')
  positivity

/-- The polar Gaunt integral in terms of `3j` symbols. -/
private theorem J_eq (l₁ l₂ l₃ : ℕ) {m₁ m₂ m₃ : ℤ} (hm : m₁ + m₂ + m₃ = 0) :
    J l₁ l₂ l₃ m₁ m₂ m₃ = 2 * (N l₁ 0 * N l₂ 0 * N l₃ 0) * wigner3j l₁ l₂ l₃ 0 0 0 *
      wigner3j l₁ l₂ l₃ m₁ m₂ m₃ := by
  have hU := eq_mul_wigner3j_of_ladderInvariant (Fq_ladder_raise l₁ l₂ l₃)
    (Fq_ladder_lower l₁ l₂ l₃) (Fq_supported l₁ l₂ l₃)
  set C := ∑ a ∈ projections (l₁ : ℚ), ∑ b ∈ projections (l₂ : ℚ), ∑ c ∈ projections (l₃ : ℚ),
    wigner3j l₁ l₂ l₃ a b c * Fq l₁ l₂ l₃ a b c
  have hJ : J l₁ l₂ l₃ m₁ m₂ m₃ = C * wigner3j l₁ l₂ l₃ m₁ m₂ m₃ := by
    have := hU m₁ m₂ m₃
    rwa [Fq_int, ite_eq_left hm] at this
  have h0 : J l₁ l₂ l₃ 0 0 0 = C * wigner3j l₁ l₂ l₃ 0 0 0 := by
    have := hU ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ)
    rwa [Fq_int, ite_eq_left (by norm_num), Int.cast_zero] at this
  rw [J_zero] at h0
  by_cases hw : wigner3j l₁ l₂ l₃ 0 0 0 = 0
  · rw [hw, mul_zero, zero_mul]
    by_cases hT : IsTriad l₁ l₂ l₃
    · rcases Nat.even_or_odd (l₁ + l₂ + l₃) with he | ho
      · exact absurd hw (wigner3j_zero_ne_zero hT he)
      · exact J_odd ho hm
    · rw [hJ, wigner3j_of_not (fun h => hT h.1), mul_zero]
  · have hC : C = 2 * (N l₁ 0 * N l₂ 0 * N l₃ 0) * wigner3j l₁ l₂ l₃ 0 0 0 := by
      apply mul_right_cancel₀ hw
      linear_combination -h0
    rw [hJ, hC]

/-- On `[0, π]` the polynomial Ferrers function of `cos θ` is the angular Ferrers function. -/
private theorem ferrersPNat_cos {l k : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ferrersPNat l k (Real.cos θ) = (g l k θ : ℂ) := by
  rw [ferrersPNat, iteratedDeriv_legendrePolynomialP_ofReal,
    ← Real.sin_eq_sqrt_one_sub_cos_sq h0 hπ, g, dQ]
  push_cast; ring

/-- On `0 ≤ θ ≤ π`, `Y_{l,m}(θ, φ) = e^{imφ} H l m θ`. -/
private theorem sphericalHarmonic_eq_H (l : ℕ) (m : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (φ : ℝ) :
    sphericalHarmonic l m θ φ = Complex.exp (Complex.I * m * φ) * (H l m θ : ℂ) := by
  by_cases hout : l < m.natAbs
  · simp [sphericalHarmonic, hout, H_out hout]
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≤ l := by omega
    rw [H_neg hk]
    simp only [sphericalHarmonic, show ¬ l < k by omega, hm, ite_true, ite_false, Int.natAbs_neg,
      Int.natAbs_natCast, sphericalHarmonicNonneg, ferrersPNat_cos h0 hπ, N]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_natCast]
    push_cast; ring_nf
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    have hk : k ≤ l := by omega
    rw [H_nat hk]
    simp only [sphericalHarmonic, show ¬ l < k by omega, ite_false, Int.natAbs_natCast,
      sphericalHarmonicNonneg, ferrersPNat_cos h0 hπ, N, show ¬ (k : ℤ) < 0 by omega]
    push_cast; ring

/-- The normalization of `Y_{l,0}`. -/
private theorem N_zero (l : ℕ) : N l 0 = Real.sqrt ((2 * l + 1) / (4 * π)) := by
  rw [N]; congr 1; simp only [Nat.sub_zero, Nat.add_zero]
  have : (0 : ℝ) < l.factorial := by positivity
  field_simp

/-- The normalization constant of Gaunt's integral. -/
private theorem gaunt_const (l₁ l₂ l₃ : ℕ) :
    2 * π * (2 * (N l₁ 0 * N l₂ 0 * N l₃ 0)) =
      Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) := by
  have hπ : (0 : ℝ) < 4 * π := by positivity
  rw [N_zero, N_zero, N_zero, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  rw [show (2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π) =
      (2 * l₁ + 1) / (4 * π) * ((2 * l₂ + 1) / (4 * π)) * ((2 * l₃ + 1) / (4 * π)) *
        (4 * π) ^ 2 by field_simp]
  rw [Real.sqrt_mul (by positivity) ((4 * π) ^ 2), Real.sqrt_sq hπ.le,
    Real.sqrt_mul (by positivity) ((2 * (l₃ : ℝ) + 1) / (4 * π))]
  ring

/-- The leading coefficient of the real Legendre polynomial is nonzero. -/
private theorem coeff_legendrePolynomial_self_ne_zero (n : ℕ) : (legendrePolynomial n).coeff n ≠ 0
    := by
  have hq : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num),
      show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hp : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
      Polynomial.natDegree_shiftedLegendre]
  have hd : (legendrePolynomial n).natDegree = n := by
    rw [legendrePolynomial_def, Polynomial.natDegree_comp, hp, hq, mul_one]
  have hne : (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ) ≠ 0 := by
    intro h
    have := congrArg Polynomial.degree h
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
      Polynomial.degree_shiftedLegendre, Polynomial.degree_zero] at this
    exact WithBot.coe_ne_bot this
  have hlc : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).leadingCoeff ≠ 0 := by
    rw [Ne, Polynomial.leadingCoeff_eq_zero]
    intro h; rw [h, Polynomial.natDegree_zero] at hq; exact zero_ne_one hq
  have hL : (legendrePolynomial n).leadingCoeff ≠ 0 := by
    rw [legendrePolynomial_def, Polynomial.leadingCoeff_comp (by rw [hq]; exact one_ne_zero)]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hne) (pow_ne_zero _ hlc)
  have h := Polynomial.coeff_natDegree (p := legendrePolynomial n)
  rw [hd] at h
  rwa [h]

/-- The coefficients of the derivatives of the Legendre polynomial. -/
private theorem dQ_coeff (l μ m : ℕ) :
    (dQ l μ).coeff m = ((m + μ).descFactorial μ : ℝ) * (legendrePolynomial l).coeff (m + μ) := by
  rw [dQ, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]

/-- The top coefficient of `dQ (μ + d) μ` is nonzero. -/
private theorem dQ_coeff_top (μ d : ℕ) : (dQ (μ + d) μ).coeff d ≠ 0 := by
  rw [dQ_coeff, show d + μ = μ + d by ring]
  refine mul_ne_zero ?_ (coeff_legendrePolynomial_self_ne_zero _)
  exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'

/-- The coefficients of `dQ (μ + d) μ` above degree `d` vanish. -/
private theorem dQ_coeff_high (μ d m : ℕ) (h : d < m) : (dQ (μ + d) μ).coeff m = 0 := by
  rw [dQ_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_legendrePolynomial_le' _).trans_lt (by omega)), mul_zero]

/-- The degree of `dQ l k` is at most `l - k`. -/
private theorem natDegree_dQ_le (l k : ℕ) : (dQ l k).natDegree ≤ l - k :=
  (Polynomial.natDegree_iterate_derivative _ _).trans (Nat.sub_le_sub_right
    (natDegree_legendrePolynomial_le' l) k)

/-- Polynomials of degree `< d` are combinations of `dQ l μ`, `l < μ + d`. -/
private theorem exists_dQ_comb (μ : ℕ) : ∀ d : ℕ, ∀ q : Polynomial ℝ, q.degree < d →
    ∃ c : ℕ → ℝ, q = ∑ l ∈ range (μ + d), c l • dQ l μ := by
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, ?_⟩
    have : q = 0 := by
      ext m; rw [Polynomial.degree_lt_iff_coeff_zero] at hq; simpa using hq m (Nat.zero_le _)
    simp [this]
  | succ d ih =>
    intro q hq
    set α := q.coeff d / (dQ (μ + d) μ).coeff d
    obtain ⟨c, hc⟩ := ih (q - Polynomial.C α * dQ (μ + d) μ) (by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hq ⊢
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases hm.lt_or_eq with hm | rfl
      · rw [hq m (by omega), dQ_coeff_high μ d m hm]; ring
      · simp only [α]; field_simp [dQ_coeff_top μ d]; ring)
    refine ⟨fun l => if l = μ + d then α else c l, ?_⟩
    dsimp only
    rw [show μ + (d + 1) = μ + d + 1 by ring, sum_range_succ, ite_eq_left rfl,
      sum_congr rfl fun l hl => by rw [ite_eq_right (by simp at hl; omega)], ← hc,
      Polynomial.smul_eq_C_mul]
    ring

/-- The sign in `H l m = sgn m · N l |m| · g l |m|`. -/
private noncomputable def sgn (m : ℤ) : ℝ := if m < 0 then (-1) ^ m.natAbs else 1

/-- The sign `sgn m` is nonzero. -/
private theorem sgn_ne_zero (m : ℤ) : sgn m ≠ 0 := by
  unfold sgn; split_ifs <;> simp

/-- The angular part in terms of `sgn`, the normalization and the Ferrers function. -/
private theorem H_sgn {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) (θ : ℝ) :
    H l m θ = sgn m * N l m.natAbs * g l m.natAbs θ := by
  unfold H sgn; split_ifs <;> first | omega | ring

/-- The normalization is positive. -/
private theorem N_pos (l k : ℕ) : 0 < N l k := by
  unfold N; apply Real.sqrt_pos.2; positivity

/-- The angular Ferrers function vanishes for order above the degree. -/
private theorem g_of_lt {l k : ℕ} (h : l < k) (θ : ℝ) : g l k θ = 0 := by
  have : dQ l k = 0 :=
    Polynomial.iterate_derivative_eq_zero ((natDegree_legendrePolynomial_le' l).trans_lt h)
  simp [g, this]

/-- The degree bound for the polynomial part of a product of two angular parts. -/
private theorem natDegree_product_le (l₁ l₂ k₁ k₂ t : ℕ) :
    (dQ l₁ k₁ * dQ l₂ k₂ * (1 - Polynomial.X ^ 2) ^ t).natDegree ≤
      (l₁ - k₁) + (l₂ - k₂) + t * 2 := by
  have e0 : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have e3 := (Polynomial.natDegree_pow_le (p := (1 - Polynomial.X ^ 2 : Polynomial ℝ))
    (n := t)).trans (Nat.mul_le_mul_left t e0)
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ e3)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_dQ_le l₁ k₁)
    (natDegree_dQ_le l₂ k₂))

/-- The product of two angular parts is a combination of angular parts of degree
`≤ l₁ + l₂` and order `m₁ + m₂`. -/
private theorem H_mul_H_span (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) : ∃ a : ℕ → ℝ, ∀ θ,
    H l₁ m₁ θ * H l₂ m₂ θ = ∑ l ∈ range (l₁ + l₂ + 1), a l * H l (m₁ + m₂) θ := by
  by_cases hout : l₁ < m₁.natAbs ∨ l₂ < m₂.natAbs
  · refine ⟨0, fun θ => ?_⟩
    rcases hout with h | h <;> simp [H_out h]
  simp only [not_or, not_lt] at hout
  obtain ⟨h₁, h₂⟩ := hout
  set k₁ := m₁.natAbs; set k₂ := m₂.natAbs; set μ := (m₁ + m₂).natAbs
  obtain ⟨t, ht⟩ : ∃ t, k₁ + k₂ = μ + 2 * t := ⟨(k₁ + k₂ - μ) / 2, by omega⟩
  set q : Polynomial ℝ := dQ l₁ k₁ * dQ l₂ k₂ * (1 - Polynomial.X ^ 2) ^ t
  have hq : q.degree < ((l₁ + l₂ - μ + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_le_of_natDegree_le ?_).trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)
    refine (natDegree_product_le l₁ l₂ k₁ k₂ t).trans ?_
    omega
  obtain ⟨c, hc⟩ := exists_dQ_comb μ _ q hq
  have hμ : μ + (l₁ + l₂ - μ + 1) = l₁ + l₂ + 1 := by omega
  rw [hμ] at hc
  set K := sgn m₁ * N l₁ k₁ * (sgn m₂ * N l₂ k₂) * (-1) ^ (k₁ + k₂) * (-1) ^ μ
  refine ⟨fun l => K * c l / (sgn (m₁ + m₂) * N l μ), fun θ => ?_⟩
  have hev := congrArg (Polynomial.eval (Real.cos θ)) hc
  simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_smul,
    smul_eq_mul] at hev
  have hs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
  rw [hs] at hev
  have hS : ∑ l ∈ range (l₁ + l₂ + 1), c l * g l μ θ = (-1) ^ μ * Real.sin θ ^ μ *
      ∑ l ∈ range (l₁ + l₂ + 1), c l * (dQ l μ).eval (Real.cos θ) := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by simp only [g]; ring
  have hp : g l₁ k₁ θ * g l₂ k₂ θ = (-1) ^ (k₁ + k₂) * Real.sin θ ^ μ *
      ∑ l ∈ range (l₁ + l₂ + 1), c l * (dQ l μ).eval (Real.cos θ) := by
    rw [← hev]
    have e : Real.sin θ ^ k₁ * Real.sin θ ^ k₂ = Real.sin θ ^ μ * (Real.sin θ ^ 2) ^ t := by
      rw [← pow_add, ht, pow_add, pow_mul]
    simp only [g, pow_add]
    linear_combination (-1) ^ k₁ * (-1) ^ k₂ * (dQ l₁ k₁).eval (Real.cos θ) *
      (dQ l₂ k₂).eval (Real.cos θ) * e
  have hL : H l₁ m₁ θ * H l₂ m₂ θ = K * ∑ l ∈ range (l₁ + l₂ + 1), c l * g l μ θ := by
    have h1 : ((-1 : ℝ) ^ μ) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
    rw [H_sgn h₁, H_sgn h₂, hS]
    simp only [K]
    linear_combination sgn m₁ * N l₁ k₁ * (sgn m₂ * N l₂ k₂) * hp -
      sgn m₁ * N l₁ k₁ * (sgn m₂ * N l₂ k₂) * (-1) ^ (k₁ + k₂) * Real.sin θ ^ μ *
      (∑ l ∈ range (l₁ + l₂ + 1), c l * (dQ l μ).eval (Real.cos θ)) * h1
  rw [hL, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : μ ≤ l
  · rw [H_sgn hl, show (m₁ + m₂).natAbs = μ from rfl]
    have := N_pos l μ
    have := sgn_ne_zero (m₁ + m₂)
    field_simp
  · rw [g_of_lt (by omega), H_out (by omega)]; ring

/-- Orthogonality of the angular parts of equal order (from DLMF 14.30.8). -/
private theorem integral_H_mul_H {l l' : ℕ} {M : ℤ} (h : M.natAbs ≤ l) (h' : M.natAbs ≤ l') :
    ∫ θ in (0 : ℝ)..π, H l M θ * H l' M θ * Real.sin θ = if l = l' then 1 / (2 * π) else 0 := by
  have ho := sphericalHarmonic_orthonormal l l' M M h h'
  have hin : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..π, star (sphericalHarmonic l M θ φ) *
      sphericalHarmonic l' M θ φ * (Real.sin θ : ℂ) =
      ((∫ θ in (0 : ℝ)..π, H l M θ * H l' M θ * Real.sin θ : ℝ) : ℂ) := by
    intro φ
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    simp only [sphericalHarmonic_eq_H _ _ hθ.1 hθ.2, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_intCast]
    rw [show Complex.exp (-Complex.I * M * φ) = (Complex.exp (Complex.I * M * φ))⁻¹ by
      rw [← Complex.exp_neg]; ring_nf]
    have := Complex.exp_ne_zero (Complex.I * M * φ)
    field_simp
    push_cast; ring
  simp only [hin, intervalIntegral.integral_const, sub_zero, Complex.real_smul] at ho
  simp only [and_true] at ho
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  apply Complex.ofReal_injective
  split_ifs with hl
  · rw [ite_eq_left hl] at ho
    push_cast
    push_cast at ho
    field_simp
    linear_combination ho
  · rw [ite_eq_right hl] at ho
    simpa [hπ] using ho

/-- Orthogonality of the angular parts, with one order bound. -/
private theorem integral_H_mul_H' (l l' : ℕ) {M : ℤ} (h' : M.natAbs ≤ l') :
    ∫ θ in (0 : ℝ)..π, H l M θ * H l' M θ * Real.sin θ = if l = l' then 1 / (2 * π) else 0 := by
  by_cases h : M.natAbs ≤ l
  · exact integral_H_mul_H h h'
  · rw [ite_eq_right (by omega)]; simp [H_out (not_le.1 h)]

/-- The coefficients of the product expansion are Gaunt coefficients. -/
private theorem span_coeff {l₁ l₂ : ℕ} {m₁ m₂ : ℤ} {a : ℕ → ℝ}
    (ha : ∀ θ, H l₁ m₁ θ * H l₂ m₂ θ = ∑ l ∈ range (l₁ + l₂ + 1), a l * H l (m₁ + m₂) θ)
    {l₃ : ℕ} (h₃ : (m₁ + m₂).natAbs ≤ l₃) (hl₃ : l₃ < l₁ + l₂ + 1) :
    a l₃ = (-1 : ℝ) ^ (m₁ + m₂) *
      (Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) *
        wigner3j l₁ l₂ l₃ 0 0 0 * wigner3j l₁ l₂ l₃ m₁ m₂ (-(m₁ + m₂) : ℤ)) := by
  have hJ := J_eq l₁ l₂ l₃ (m₁ := m₁) (m₂ := m₂) (m₃ := -(m₁ + m₂)) (by ring)
  have hc : ∀ l, Continuous fun θ => a l * H l (m₁ + m₂) θ * H l₃ (m₁ + m₂) θ * Real.sin θ :=
    fun l => by
      have := continuous_H l (m₁ + m₂); have := continuous_H l₃ (m₁ + m₂); fun_prop
  have hJ' : J l₁ l₂ l₃ m₁ m₂ (-(m₁ + m₂)) = (-1 : ℝ) ^ (m₁ + m₂) * (a l₃ / (2 * π)) := by
    rw [J]
    simp only [H_neg_eq]
    rw [intervalIntegral.integral_congr (g := fun θ => (-1 : ℝ) ^ (m₁ + m₂) *
      ∑ l ∈ range (l₁ + l₂ + 1), a l * H l (m₁ + m₂) θ * H l₃ (m₁ + m₂) θ * Real.sin θ)
      (fun θ _ => by simp only [← sum_mul, ← ha]; ring)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun l _ => (hc l).intervalIntegrable _ _)]
    congr 1
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    simp only [← mul_assoc, integral_H_mul_H' _ _ h₃, mul_ite, mul_zero]
    rw [sum_ite_eq' _ _ (fun l => a l * (1 / (2 * π))), ite_eq_left (mem_range.2 hl₃)]
    ring
  rw [hJ'] at hJ
  have hs : ((-1 : ℝ) ^ (m₁ + m₂)) * (-1) ^ (m₁ + m₂) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [← gaunt_const]
  push_cast at hJ ⊢
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp at hJ
  linear_combination (-1 : ℝ) ^ (m₁ + m₂) * hJ - a l₃ * hs

/-- `Y_{l,m}(θ, φ)` depends on `θ` only through `cos θ`. -/
private theorem sphericalHarmonic_arccos (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonic l m θ φ = sphericalHarmonic l m (Real.arccos (Real.cos θ)) φ := by
  simp only [sphericalHarmonic_def, sphericalHarmonicNonneg_def,
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]

/-- `conj(Y_{l,-M}) = (-1)^M Y_{l,M}`. -/
private theorem star_sphericalHarmonic_neg (l : ℕ) (M : ℤ) (θ φ : ℝ) :
    starRingEnd ℂ (sphericalHarmonic l (-M) θ φ) = (-1 : ℂ) ^ M * sphericalHarmonic l M θ φ := by
  rw [sphericalHarmonic_negative_order, map_mul, map_zpow₀, map_neg, map_one]
  simp

/-- The product expansion in the closed range `0 ≤ θ ≤ π`. -/
private theorem product_expansion (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (φ : ℝ) :
    sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ =
      ∑ l ∈ range (l₁ + l₂ + 1), ∑ m ∈ Icc (-(l : ℤ)) l,
        ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
            wigner3j l₁ l₂ l m₁ m₂ m * wigner3j l₁ l₂ l 0 0 0 : ℝ) : ℂ) *
          starRingEnd ℂ (sphericalHarmonic l m θ φ) := by
  obtain ⟨a, ha⟩ := H_mul_H_span l₁ l₂ m₁ m₂
  have hL : sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ =
      ∑ l ∈ range (l₁ + l₂ + 1), (a l : ℂ) * sphericalHarmonic l (m₁ + m₂) θ φ := by
    simp only [sphericalHarmonic_eq_H _ _ h0 hπ]
    rw [show Complex.exp (Complex.I * m₁ * φ) * (H l₁ m₁ θ : ℂ) *
        (Complex.exp (Complex.I * m₂ * φ) * (H l₂ m₂ θ : ℂ)) =
        Complex.exp (Complex.I * ((m₁ + m₂ : ℤ) : ℂ) * φ) * ((H l₁ m₁ θ * H l₂ m₂ θ : ℝ) : ℂ) by
      push_cast
      rw [show Complex.I * (m₁ + m₂) * φ = Complex.I * m₁ * φ + Complex.I * m₂ * φ by ring,
        Complex.exp_add]
      ring, ha, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [hL]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_eq_single (-(m₁ + m₂))]
  · by_cases h3 : (m₁ + m₂).natAbs ≤ l
    · rw [span_coeff ha h3 (mem_range.1 hl), star_sphericalHarmonic_neg]
      push_cast; ring
    · have hY : ∀ M : ℤ, l < M.natAbs → sphericalHarmonic l M θ φ = 0 := fun M hM => by
        simp [sphericalHarmonic_def, hM]
      rw [hY _ (not_le.1 h3), hY _ (by rw [Int.natAbs_neg]; exact not_le.1 h3)]
      simp
  · intro m _ hm
    rw [wigner3j_eq_zero_of_add_add_ne_zero (m₁ := (m₁ : ℚ)) (m₂ := m₂) (m₃ := m)
      (by intro h; apply hm; exact_mod_cast (by linarith : (m : ℚ) = -(m₁ + m₂)))]
    simp
  · intro hm
    have hY : sphericalHarmonic l (-(m₁ + m₂)) θ φ = 0 := by
      have : l < (-(m₁ + m₂)).natAbs := by simp only [mem_Icc, not_and_or, not_le] at hm; omega
      rw [sphericalHarmonic_def, ite_eq_left this]
    rw [hY, map_zero, mul_zero]

end Gaunt

/-- DLMF 34.3.20: `Y_{l₁,m₁} Y_{l₂,m₂}`
`= ∑_{l,m} ((2l₁+1)(2l₂+1)(2l+1)/(4π))^{1/2} (l₁ l₂ l; m₁ m₂ m) conj(Y_{l,m}) (l₁ l₂ l; 0 0 0)`. -/
@[dlmf 34.3.E20]
theorem sphericalHarmonic_mul_sphericalHarmonic (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) (θ φ : ℝ) :
    sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ =
      ∑ l ∈ range (l₁ + l₂ + 1), ∑ m ∈ Icc (-(l : ℤ)) l,
        ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
            wigner3j l₁ l₂ l m₁ m₂ m * wigner3j l₁ l₂ l 0 0 0 : ℝ) : ℂ) *
          starRingEnd ℂ (sphericalHarmonic l m θ φ) := by
  simp only [Gaunt.sphericalHarmonic_arccos _ _ θ]
  exact Gaunt.product_expansion l₁ l₂ m₁ m₂ (Real.arccos_nonneg _) (Real.arccos_le_pi _) φ

/-- DLMF 34.3.21: `∫₀^π P_{l₁}(cos θ) P_{l₂}(cos θ) P_{l₃}(cos θ) sin θ dθ`
`= 2 (l₁ l₂ l₃; 0 0 0)²`. -/
@[dlmf 34.3.E21]
theorem integral_legendrePolynomialP_mul_mul (l₁ l₂ l₃ : ℕ) :
    ∫ θ in (0 : ℝ)..π, legendrePolynomialP l₁ (Real.cos θ) * legendrePolynomialP l₂ (Real.cos θ) *
        legendrePolynomialP l₃ (Real.cos θ) * (Real.sin θ : ℂ) =
      ((2 * wigner3j l₁ l₂ l₃ 0 0 0 ^ 2 : ℝ) : ℂ) := by
  exact LegendreProducts.triple_integral_cos l₁ l₂ l₃

/-- The spherical harmonic `Y_{l,m}(θ, φ)` is jointly continuous in `(φ, θ)`. -/
theorem continuous_sphericalHarmonic (l : ℕ) (m : ℤ) :
    Continuous fun p : ℝ × ℝ => sphericalHarmonic l m p.2 p.1 := by
  have hF (k : ℕ) : Continuous fun x : ℝ => ferrersPNat l k x := by
    simp only [ferrersPNat, iteratedDeriv_legendrePolynomialP_ofReal]
    have := Polynomial.continuous (Polynomial.derivative^[k] (legendrePolynomial l))
    fun_prop
  have hN (k : ℕ) : Continuous fun p : ℝ × ℝ => sphericalHarmonicNonneg l k p.2 p.1 := by
    simp only [sphericalHarmonicNonneg]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).mul
      ((hF k).comp (Real.continuous_cos.comp continuous_snd))
  simp only [sphericalHarmonic]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_star.comp (hN _))
  · exact hN _

/-- The interval integral of a finite double sum `∑ᵢ ∑ⱼ cᵢⱼ fᵢⱼ` of continuous functions is
`∑ᵢ ∑ⱼ cᵢⱼ ∫ fᵢⱼ`. -/
theorem integral_sum_sum_mul {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (c : ι → κ → ℂ)
    (f : ι → κ → ℝ → ℂ) (hf : ∀ i j, Continuous (f i j)) (a b : ℝ) :
    ∫ x in a..b, ∑ i ∈ s, ∑ j ∈ t i, c i j * f i j x =
      ∑ i ∈ s, ∑ j ∈ t i, c i j * ∫ x in a..b, f i j x := by
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    · exact fun j _ => (continuous_const.mul (hf i j)).intervalIntegrable _ _
  · exact fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hf i j)).intervalIntegrable _ _

/-- The coefficient sum in the proof of DLMF 34.3.22, after orthonormality. -/
private theorem sum_gaunt_coeff {l₁ l₂ l₃ : ℕ} {m₁ m₂ m₃ : ℤ} (h3 : m₃.natAbs ≤ l₃) :
    ∑ l ∈ range (l₁ + l₂ + 1), ∑ m ∈ Icc (-(l : ℤ)) l,
      ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
        wigner3j l₁ l₂ l m₁ m₂ m * wigner3j l₁ l₂ l 0 0 0 : ℝ) : ℂ) *
        (if l = l₃ ∧ m = m₃ then 1 else 0) =
      ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) *
          wigner3j l₁ l₂ l₃ 0 0 0 * wigner3j l₁ l₂ l₃ m₁ m₂ m₃ : ℝ) : ℂ) := by
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  by_cases hl : l₃ < l₁ + l₂ + 1
  · rw [Finset.sum_eq_single_of_mem l₃ (mem_range.mpr hl) (fun l _ hl' => by simp [hl'])]
    simp only [ite_true]
    rw [Finset.sum_ite_eq', ite_eq_left (by simp only [mem_Icc]; omega)]
    push_cast
    ring
  · have hw : wigner3j l₁ l₂ l₃ 0 0 0 = 0 := by
      refine wigner3j_of_not fun h => hl ?_
      obtain ⟨a, ha⟩ := h.1.1
      have ha' : (l₁ : ℤ) + l₂ - l₃ = a := by exact_mod_cast ha
      omega
    rw [Finset.sum_eq_zero fun l hl' => by
      simp [show l ≠ l₃ by simp only [mem_range] at hl'; omega], hw]
    simp

/-- DLMF 34.3.22 when `|m₃| > l₃`: both sides vanish. -/
private theorem integral_sphericalHarmonic_mul_mul_of_lt (l₁ l₂ l₃ : ℕ) (m₁ m₂ m₃ : ℤ)
    (h3 : ¬m₃.natAbs ≤ l₃) :
    ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
        sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ *
          sphericalHarmonic l₃ m₃ θ φ * (Real.sin θ : ℂ) =
      ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) *
          wigner3j l₁ l₂ l₃ 0 0 0 * wigner3j l₁ l₂ l₃ m₁ m₂ m₃ : ℝ) : ℂ) := by
  have hY (θ φ : ℝ) : sphericalHarmonic l₃ m₃ θ φ = 0 := by
    simp [sphericalHarmonic, not_le.mp h3]
  have hw : wigner3j l₁ l₂ l₃ m₁ m₂ m₃ = 0 := by
    refine wigner3j_of_not fun h => h3 ?_
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h.2.2.2.1
    have ha' : (l₃ : ℤ) - m₃ = a := by exact_mod_cast ha
    have hb' : (l₃ : ℤ) + m₃ = b := by exact_mod_cast hb
    omega
  simp [hY, hw]

/-- DLMF 34.3.22: Gaunt's integral
`∫₀^{2π} ∫₀^π Y_{l₁,m₁} Y_{l₂,m₂} Y_{l₃,m₃} sin θ dθ dφ`
`= ((2l₁+1)(2l₂+1)(2l₃+1)/(4π))^{1/2} (l₁ l₂ l₃; 0 0 0)(l₁ l₂ l₃; m₁ m₂ m₃)`. -/
@[dlmf 34.3.E22]
theorem integral_sphericalHarmonic_mul_mul (l₁ l₂ l₃ : ℕ) (m₁ m₂ m₃ : ℤ) :
    ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
        sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ *
          sphericalHarmonic l₃ m₃ θ φ * (Real.sin θ : ℂ) =
      ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l₃ + 1) / (4 * π)) *
          wigner3j l₁ l₂ l₃ 0 0 0 * wigner3j l₁ l₂ l₃ m₁ m₂ m₃ : ℝ) : ℂ) := by
  classical
  by_cases h3 : m₃.natAbs ≤ l₃
  swap
  · exact integral_sphericalHarmonic_mul_mul_of_lt l₁ l₂ l₃ m₁ m₂ m₃ h3
  have hF (l : ℕ) (m : ℤ) : Continuous fun p : ℝ × ℝ =>
      star (sphericalHarmonic l m p.2 p.1) * sphericalHarmonic l₃ m₃ p.2 p.1 *
        (Real.sin p.2 : ℂ) := by
    have h₁ := continuous_sphericalHarmonic l m
    have h₂ := continuous_sphericalHarmonic l₃ m₃
    fun_prop
  set c : ℕ → ℤ → ℂ := fun l m =>
    ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
      wigner3j l₁ l₂ l m₁ m₂ m * wigner3j l₁ l₂ l 0 0 0 : ℝ) : ℂ) with hc
  set F : ℕ → ℤ → ℝ → ℝ → ℂ := fun l m θ φ =>
    star (sphericalHarmonic l m θ φ) * sphericalHarmonic l₃ m₃ θ φ * (Real.sin θ : ℂ) with hFdef
  have hpt (θ φ : ℝ) : sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ *
      sphericalHarmonic l₃ m₃ θ φ * (Real.sin θ : ℂ) =
      ∑ l ∈ range (l₁ + l₂ + 1), ∑ m ∈ Icc (-(l : ℤ)) l, c l m * F l m θ φ := by
    rw [sphericalHarmonic_mul_sphericalHarmonic, sum_mul, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [hc, hFdef, Complex.star_def]
    ring
  have hθ (l : ℕ) (m : ℤ) (φ : ℝ) : Continuous fun θ : ℝ => F l m θ φ :=
    (hF l m).comp (continuous_const.prodMk continuous_id)
  have hφ (l : ℕ) (m : ℤ) : Continuous fun φ : ℝ => ∫ θ in (0 : ℝ)..π, F l m θ φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hF l m) 0 π
  have hin (φ : ℝ) := integral_sum_sum_mul (range (l₁ + l₂ + 1)) (fun l => Icc (-(l : ℤ)) l) c
    (fun l m θ => F l m θ φ) (fun l m => hθ l m φ) 0 π
  have hout := integral_sum_sum_mul (range (l₁ + l₂ + 1)) (fun l => Icc (-(l : ℤ)) l) c
    (fun l m φ => ∫ θ in (0 : ℝ)..π, F l m θ φ) hφ 0 (2 * π)
  simp_rw [hpt]
  rw [intervalIntegral.integral_congr (fun φ _ => hin φ), hout]
  have ho (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) : ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π,
      F l m θ φ = if l = l₃ ∧ m = m₃ then 1 else 0 :=
    sphericalHarmonic_orthonormal l l₃ m m₃ hm h3
  rw [sum_congr rfl fun l _ => sum_congr rfl fun m hm => by
    rw [ho l m (by simp only [mem_Icc] at hm; omega)]]
  exact sum_gaunt_coeff h3

end DLMF.WignerSymbols
