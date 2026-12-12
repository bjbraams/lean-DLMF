/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.Calculus.Deriv.Polynomial

public import DLMF.Legendre.Basic.Harmonics
public import DLMF.Legendre.IntegerTheory
public import DLMF.OrthogonalPolynomials.LegendreAddition
import DLMF.Legendre.HarmonicsTools
import DLMF.Legendre.Integrals.FerrersGreen
import DLMF.Legendre.SpecialValues.IntegerDegrees
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Ferrers
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.HarmonicsRodrigues
import DLMF.Legendre.Integer

/-!
# Normalized spherical harmonics and endpoint values

The spherical harmonics `Y_{l,m}(θ, φ)` of DLMF §14.30 are defined in
`DLMF.Legendre.Basic.Harmonics` (`ferrersPNat`, `sphericalHarmonicNonneg`, `sphericalHarmonic`,
`surfaceHarmonic`) through a polynomial form of the Ferrers functions of integer degree and order
(DLMF 14.7.8), which extends them continuously to both endpoints `x = ±1`. This file proves the
orthonormality and the addition theorem, and the Herglotz generating function of DLMF §14.30(ii).
The Ferrers and Rodrigues forms, the values at the north pole and the equator and the symmetry
relations live in `DLMF.Legendre.HarmonicsRodrigues`.

## Main definitions

* `herglotzNullVector`: the null vector in the Herglotz generating function.
* `scaledOblateR`, `scaledOblateT`: the scaled oblate harmonics of DLMF §14.30(i).

## Main results

* `sphericalHarmonic_orthonormal`: orthonormality on the sphere (DLMF 14.30.8).
* `sphericalHarmonic_addition`: the addition theorem (DLMF 14.30.9).
* `factorial_ratio_mul_sq_ferrersPNat_re_le_one`: the bound from its diagonal.
* `herglotz_generating`: the unnumbered Herglotz generating function of DLMF §14.30(ii).
* `scaledOblate_real`: the scaled oblate harmonics are real for `x > 0`.

## Implementation notes

`sphericalHarmonic l m` is defined as `0` when `|m| > l`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

open DLMF.OrthogonalPolynomials

/-- Sign factor of the negative-order spherical harmonics. -/
private def harmonicSign (m : ℤ) : ℂ := if m < 0 then (-1)^m.natAbs else 1

/-- The sign factor is real. -/
private lemma star_harmonicSign (m : ℤ) : star (harmonicSign m) = harmonicSign m := by
  unfold harmonicSign; split_ifs <;> simp

/-- The sign factor squares to one. -/
private lemma harmonicSign_mul_self (m : ℤ) : harmonicSign m * harmonicSign m = 1 := by
  unfold harmonicSign; split_ifs
  · rw [← mul_pow]; norm_num
  · simp

/-- Uniform product form of `Y_{l,m}` valid for all angles. -/
private lemma sphericalHarmonic_eq_sign_mul (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) (θ phi : ℝ) :
    sphericalHarmonic l m θ phi = harmonicSign m *
      (Real.sqrt (((l-m.natAbs).factorial:ℝ)*(2*l+1)/(4*π*(l+m.natAbs).factorial)) : ℂ) *
        exp (I*m*phi) * ferrersPNat l m.natAbs (Real.cos θ) := by
  rw [sphericalHarmonic, ite_eq_right (not_lt.2 hm), harmonicSign]
  split_ifs with h
  · rw [sphericalHarmonicNonneg]
    simp only [star_mul', star_ferrersPNat, Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj,
      map_mul, conj_I, conj_natCast]
    have : ((m.natAbs : ℕ) : ℂ) = -(m:ℂ) := by
      have h' : (m.natAbs : ℤ) = -m := by omega
      rw [← Int.cast_natCast, h']; push_cast; ring
    rw [this]; ring_nf
  · rw [sphericalHarmonicNonneg]
    have : ((m.natAbs : ℕ) : ℂ) = (m:ℂ) := by
      have h' : (m.natAbs : ℤ) = m := by omega
      rw [← Int.cast_natCast, h']
    rw [this]; ring

/-- Substitution `x = cos θ` in the polar-angle integral. -/
private lemma integral_ferrersPNat_mul_sin (l₁ l₂ k : ℕ) :
    (∫ θ : ℝ in 0..π, ferrersPNat l₁ k (Real.cos θ) * ferrersPNat l₂ k (Real.cos θ) * Real.sin θ) =
      ∫ x : ℝ in -1..1, ferrersPNat l₁ k x * ferrersPNat l₂ k x := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (a := 0) (b := π)
    (f := Real.cos) (f' := fun t => -Real.sin t)
    (g := fun x => ferrersPNat l₁ k x * ferrersPNat l₂ k x)
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
    (fun x hx => by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hx
      simp only [neg_nonpos]; exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le)
  rw [Real.cos_zero, Real.cos_pi] at h
  rw [intervalIntegral.integral_symm 1 (-1), ← h, ← intervalIntegral.integral_neg]
  congr 1; funext θ; simp only [Function.comp, real_smul]; push_cast; ring

/-- Orthogonality of the polynomial Ferrers functions, from DLMF 14.17.6. -/
private lemma integral_ferrersPNat_orth (l₁ l₂ k : ℕ) (h2 : k ≤ l₂) :
    (∫ x : ℝ in -1..1, ferrersPNat l₁ k x * ferrersPNat l₂ k x) =
      if l₁ = l₂ then ((l₂+k).factorial:ℂ)/((l₂-k).factorial*(l₂+1/2:ℂ)) else 0 := by
  rw [← ferrers_orthogonality_degree l₁ k l₂ h2]
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
  filter_upwards [this] with t ht htm
  rw [uIoc_of_le (by norm_num)] at htm
  have hx : t ∈ Ioo (-1:ℝ) 1 := ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩
  rw [one_mul, ferrersPNat_eq _ _ hx, ferrersPNat_eq _ _ hx]

/-- `∫₀^{2π} e^{inφ} dφ` for integer `n`. -/
private lemma integral_exp_I_int (n : ℤ) :
    (∫ phi : ℝ in 0..2*π, exp (I*n*phi)) = if n = 0 then (2*π:ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : I*(n:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : exp (I*n*((2*π:ℝ):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
    push_cast at this
    simp [this]

/-- DLMF 14.30.8: for `|m₁| ≤ l₁` and `|m₂| ≤ l₂`, `∫₀^{2π} ∫₀^π conj(Y_{l₁,m₁}(θ, φ)) Y_{l₂,m₂}(θ,
φ) sin θ dθ dφ = δ_{l₁,l₂} δ_{m₁,m₂}`. -/
@[dlmf 14.30.E8]
theorem sphericalHarmonic_orthonormal (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) (h1 : m₁.natAbs ≤ l₁)
    (h2 : m₂.natAbs ≤ l₂) :
    (∫ phi : ℝ in 0..2*π, ∫ θ : ℝ in 0..π,
        star (sphericalHarmonic l₁ m₁ θ phi)*sphericalHarmonic l₂ m₂ θ phi*Real.sin θ)=if l₁=l₂ ∧
        m₁=m₂ then 1 else 0 := by
  set c₁ : ℂ := (Real.sqrt
      (((l₁-m₁.natAbs).factorial:ℝ)*(2*l₁+1)/(4*π*(l₁+m₁.natAbs).factorial)) : ℂ)
  set c₂ : ℂ := (Real.sqrt
      (((l₂-m₂.natAbs).factorial:ℝ)*(2*l₂+1)/(4*π*(l₂+m₂.natAbs).factorial)) : ℂ)
  have hpt : ∀ phi θ : ℝ,
      star (sphericalHarmonic l₁ m₁ θ phi)*sphericalHarmonic l₂ m₂ θ phi*Real.sin θ =
      (harmonicSign m₁ * harmonicSign m₂ * c₁ * c₂ * exp (I*((m₂-m₁:ℤ):ℂ)*phi)) *
        (ferrersPNat l₁ m₁.natAbs (Real.cos θ) * ferrersPNat l₂ m₂.natAbs (Real.cos θ) *
            Real.sin θ) := by
    intro phi θ
    rw [sphericalHarmonic_eq_sign_mul l₁ m₁ h1, sphericalHarmonic_eq_sign_mul l₂ m₂ h2]
    simp only [star_mul', star_ferrersPNat, star_harmonicSign, c₁, Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, conj_I, map_intCast, conj_ofReal]
    have : exp (-I*m₁*phi) * exp (I*m₂*phi) = exp (I*((m₂-m₁:ℤ):ℂ)*phi) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [← this]; ring
  set J := ∫ θ : ℝ in 0..π, ferrersPNat l₁ m₁.natAbs (Real.cos θ) *
      ferrersPNat l₂ m₂.natAbs (Real.cos θ) * Real.sin θ with hJ
  rw [intervalIntegral.integral_congr (g := fun phi : ℝ =>
      (harmonicSign m₁ * harmonicSign m₂ * c₁ * c₂) * exp (I*((m₂-m₁:ℤ):ℂ)*phi) * J)
      (fun phi _ => by
        simp only [hpt]; rw [intervalIntegral.integral_const_mul])]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_exp_I_int, hJ]
  by_cases hm : m₂ = m₁
  · subst hm
    rw [sub_self, ite_eq_left rfl, integral_ferrersPNat_mul_sin,
        integral_ferrersPNat_orth _ _ _ h2]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [and_self, ite_true]
      have hss := harmonicSign_mul_self m₂
      have hX : 0 ≤ ((l₁-m₂.natAbs).factorial:ℝ)*(2*l₁+1)/(4*π*(l₁+m₂.natAbs).factorial) :=
          by positivity
      have hc : c₁ * c₁ = ((l₁-m₂.natAbs).factorial:ℂ)*(2*l₁+1)/(4*π*(l₁+m₂.natAbs).factorial) := by
        simp only [c₁]; rw [← ofReal_mul, Real.mul_self_sqrt hX]; push_cast; ring
      have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hf1 : ((l₁-m₂.natAbs).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : ((l₁+m₂.natAbs).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h2l : (2*(l₁:ℂ)+1) ≠ 0 := by exact_mod_cast (show (2*l₁+1:ℕ) ≠ 0 by omega)
      have hl2 : ((l₁:ℂ)+1/2) ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith [(l₁.cast_nonneg : (0:ℝ) ≤ l₁)]
      calc _ = (harmonicSign m₂ * harmonicSign m₂) * (c₁ * c₁) * (2*π) *
            (((l₁+m₂.natAbs).factorial:ℂ)/((l₁-m₂.natAbs).factorial*(l₁+1/2:ℂ))) := by ring
        _ = 1 := by rw [hss, hc]; field_simp; ring
    · simp [hl]
  · rw [ite_eq_right (sub_ne_zero.mpr hm), ite_eq_right (fun h => hm h.2.symm)]; simp

/-- A sum over a symmetric integer interval, paired by sign. -/
theorem sum_Icc_neg_pair (g : ℤ → ℂ) (l : ℕ) :
    ∑ m ∈ Finset.Icc (-(l:ℤ)) l, g m = g 0 + ∑ k ∈ Finset.range l, (g (k+1) + g (-(k+1))) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hs : Finset.Icc (-((l+1:ℕ):ℤ)) ((l+1:ℕ):ℤ) =
        insert ((l:ℤ)+1) (insert (-((l:ℤ)+1)) (Finset.Icc (-(l:ℤ)) l)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    ring

/-- Product of a conjugated and a plain nonnegative-order spherical harmonic. -/
theorem star_mul_sphericalHarmonicNonneg (l k : ℕ) {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Icc 0 π)
    (h2 : θ₂ ∈ Icc 0 π)
    (phi₁ phi₂ : ℝ) :
    star (sphericalHarmonicNonneg l k θ₁ phi₁) * sphericalHarmonicNonneg l k θ₂ phi₂ =
      (2*l+1)/(4*π) * LegendreAddition.coeff l k (Real.cos θ₁) (Real.cos θ₂) (Real.sin θ₁)
          (Real.sin θ₂) *
        exp (I*k*(phi₂-phi₁)) := by
  have hsin : ∀ θ ∈ Icc 0 π, Real.sqrt (1 - Real.cos θ^2) = Real.sin θ := fun θ h =>
    (Real.sin_eq_sqrt_one_sub_cos_sq h.1 h.2).symm
  simp only [sphericalHarmonicNonneg, star_mul', star_ferrersPNat, Complex.star_def, conj_ofReal,
    ← exp_conj, map_mul, conj_I, conj_natCast]
  simp only [ferrersPNat, hsin θ₁ h1, hsin θ₂ h2, LegendreAddition.coeff, LegendreAddition.weight,
    LegendreAddition.jet]
  have hX : 0 ≤ ((l-k).factorial:ℝ)*(2*l+1)/(4*π*(l+k).factorial) := by positivity
  have hc := Real.mul_self_sqrt hX
  have hcC : (Real.sqrt (((l-k).factorial:ℝ)*(2*l+1)/(4*π*(l+k).factorial)) : ℂ) *
      Real.sqrt (((l-k).factorial:ℝ)*(2*l+1)/(4*π*(l+k).factorial)) =
      ((l-k).factorial:ℂ)*(2*l+1)/(4*π*(l+k).factorial) := by
    rw [← ofReal_mul, hc]; push_cast; ring
  have he : exp (-I*k*phi₁) * exp (I*k*phi₂) = exp (I*k*(phi₂-phi₁)) := by
    rw [← exp_add]; ring_nf
  have hs : ((-1:ℂ))^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  rw [← he, mul_pow (Real.sin θ₁ : ℂ)]
  set Sq := (Real.sqrt (((l-k).factorial:ℝ)*(2*l+1)/(4*π*(l+k).factorial)) : ℂ)
  linear_combination
    ((-1:ℂ)^k*(-1)^k * (exp (-I*k*phi₁) * exp (I*k*phi₂) * (Real.sin θ₁:ℂ)^k * (Real.sin θ₂:ℂ)^k *
      iteratedDeriv k (legendrePolynomialP l) (Real.cos θ₁) *
          iteratedDeriv k (legendrePolynomialP l) (Real.cos θ₂))) * hcC +
    (((l-k).factorial:ℂ)*(2*l+1)/(4*π*(l+k).factorial) * (exp (-I*k*phi₁) * exp (I*k*phi₂) *
      (Real.sin θ₁:ℂ)^k * (Real.sin θ₂:ℂ)^k *
      iteratedDeriv k (legendrePolynomialP l) (Real.cos θ₁) *
          iteratedDeriv k (legendrePolynomialP l) (Real.cos θ₂))) * hs

/-- DLMF 14.30.9 (addition theorem): for `θ₁, θ₂ ∈ [0, π]`, `P_l(cos θ₁ cos θ₂ + sin θ₁ sin θ₂
cos(φ₁-φ₂)) = (4π/(2l+1)) Σ_{m=-l}^{l} conj(Y_{l,m}(θ₁, φ₁)) Y_{l,m}(θ₂, φ₂)`. -/
@[dlmf 14.30.E9]
theorem sphericalHarmonic_addition (l : ℕ) (θ₁ θ₂ phi₁ phi₂ : ℝ) (h1 : θ₁ ∈ Icc 0 π)
    (h2 : θ₂ ∈ Icc 0 π) :
    legendrePolynomialP l (Real.cos θ₁*Real.cos θ₂+Real.sin θ₁*Real.sin θ₂*Real.cos
        (phi₁-phi₂))=4*π/(2*l+1:ℂ)*∑ m ∈ Finset.Icc (-(l:ℤ)) l,
        star (sphericalHarmonic l m θ₁ phi₁)*sphericalHarmonic l m θ₂ phi₂ := by
  have hsin : ∀ θ ∈ Icc 0 π, Real.sqrt (1 - Real.cos θ^2) = Real.sin θ := fun θ h =>
    (Real.sin_eq_sqrt_one_sub_cos_sq h.1 h.2).symm
  have hk := LegendreAddition.legendre_eq_kernel l (Real.cos θ₁) (Real.cos θ₂) (Real.sin θ₁)
    (Real.sin θ₂) ((phi₁-phi₂:ℝ):ℂ)
        (by rw [← ofReal_pow, ← ofReal_pow, Real.sin_sq]; push_cast; ring)
    (by rw [← ofReal_pow, ← ofReal_pow, Real.sin_sq]; push_cast; ring)
  push_cast at hk ⊢
  rw [hk, sum_Icc_neg_pair, LegendreAddition.kernel, mul_add, Finset.mul_sum, Finset.mul_sum]
  -- the term for each order
  have hT : ∀ k : ℕ, k ≤ l → star (sphericalHarmonic l k θ₁ phi₁) * sphericalHarmonic l k θ₂ phi₂ =
      (2*l+1)/(4*π) * LegendreAddition.coeff l k (Real.cos θ₁) (Real.cos θ₂) (Real.sin θ₁)
          (Real.sin θ₂) *
        exp (I*k*(phi₂-phi₁)) := by
    intro k hkl
    have hY : ∀ θ phi, sphericalHarmonic l k θ phi = sphericalHarmonicNonneg l k θ phi := by
      intro θ phi; simp [sphericalHarmonic, not_lt.2 hkl]
    rw [hY, hY]; exact star_mul_sphericalHarmonicNonneg l k h1 h2 phi₁ phi₂
  have hTn : ∀ k : ℕ, 0 < k → k ≤ l → star (sphericalHarmonic l (-(k:ℤ)) θ₁ phi₁) *
      sphericalHarmonic l (-(k:ℤ)) θ₂ phi₂ =
      (2*l+1)/(4*π) * LegendreAddition.coeff l k (Real.cos θ₁) (Real.cos θ₂) (Real.sin θ₁)
          (Real.sin θ₂) *
        exp (I*k*(phi₁-phi₂)) := by
    intro k hk0 hkl
    have hY : ∀ θ phi, sphericalHarmonic l (-(k:ℤ)) θ phi =
        (-1)^k * star (sphericalHarmonicNonneg l k θ phi) := by
      intro θ phi; simp [sphericalHarmonic, not_lt.2 hkl, hk0]
    rw [hY, hY, star_mul', star_star, star_pow, star_neg, star_one,
      show ∀ a b c : ℂ, a * b * (a * c) = (a*a) * (c * b) by intros; ring, ← mul_pow,
      show (-1:ℂ)*(-1) = 1 by norm_num, one_pow, one_mul,
      star_mul_sphericalHarmonicNonneg l k h2 h1 phi₂ phi₁]
    simp only [LegendreAddition.coeff]; ring
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hl : (2*(l:ℂ)+1) ≠ 0 := by exact_mod_cast (show (2*l+1 : ℕ) ≠ 0 by omega)
  congr 1
  · have := hT 0 (Nat.zero_le _)
    push_cast at this
    rw [this]; field_simp; simp
  · apply Finset.sum_congr rfl
    intro k hk
    have hkl : k+1 ≤ l := by simp at hk; omega
    have h3 := hT (k+1) hkl
    have h4 := hTn (k+1) (by omega) hkl
    push_cast at h3 h4
    have hc : cos (((k:ℂ)+1)*(phi₁-phi₂)) =
        (exp (I*((k:ℂ)+1)*(phi₂-phi₁)) + exp (I*((k:ℂ)+1)*(phi₁-phi₂)))/2 := by
      rw [Complex.cos, add_comm]; congr 3 <;> ring
    rw [h3, h4, hc]
    field_simp

/-- The diagonal spherical-harmonic addition theorem bounds the squared Ferrers
function of integer degree and order by the reciprocal factorial weight. -/
theorem factorial_ratio_mul_sq_ferrersPNat_re_le_one {n m : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    (((n - m).factorial : ℝ) / (n + m).factorial) * (ferrersPNat n m x).re ^ 2 ≤ 1 := by
  let θ := Real.arccos x
  have hθ : θ ∈ Icc (0 : ℝ) π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let Y (m : ℤ) := sphericalHarmonic n m θ 0
  let V := (2 * (n : ℝ) + 1) / (4 * π)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hS := sphericalHarmonic_addition n θ θ 0 0 hθ hθ
  have harg : ((Real.cos θ : ℂ) * Real.cos θ +
      Real.sin θ * Real.sin θ * Real.cos ((0 : ℝ) - 0) : ℂ) = 1 := by
    have H : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ * Real.cos (0 - 0) = 1 := by
      simp only [sub_self, Real.cos_zero, mul_one, ← sq]
      rw [add_comm, Real.sin_sq_add_cos_sq]
    exact_mod_cast H
  rw [harg, legendrePolynomialP_one_eq] at hS
  have hY (k : ℤ) : star (Y k) * Y k = ((‖Y k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [show ∀ k : ℤ, sphericalHarmonic n k θ 0 = Y k from fun _ => rfl, hY,
    ← ofReal_sum] at hS
  have hsum : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖Y k‖ ^ 2 = V := by
    have hV0 : (2 * (n : ℂ) + 1) ≠ 0 := by
      exact ne_of_apply_ne re (by simp [mul_re]; positivity)
    apply Complex.ofReal_injective
    push_cast
    dsimp only [V]
    push_cast
    field_simp [hV0, Real.pi_ne_zero] at hS ⊢
    push_cast at hS
    linear_combination -hS
  have hm : (m : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by simp; omega
  have hle : ‖Y m‖ ^ 2 ≤ V := (Finset.single_le_sum (f := fun k : ℤ => ‖Y k‖ ^ 2)
    (fun k _ => sq_nonneg _) hm).trans_eq hsum
  have he : Y m = sphericalHarmonicNonneg n m θ 0 := by
    simp [Y, sphericalHarmonic_def, Nat.not_lt_of_ge hmn]
  rw [he, sphericalHarmonicNonneg_def, ofReal_zero, mul_zero, exp_zero, mul_one, hcos, norm_mul,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)] at hle
  have hratio : 0 ≤ (((n - m).factorial : ℝ) / (n + m).factorial) := by positivity
  have hfact : (((n - m).factorial : ℝ) * (2 * (n : ℝ) + 1) /
      (4 * π * (n + m).factorial)) = V * (((n - m).factorial : ℝ) / (n + m).factorial) := by
    dsimp only [V]
    ring
  rw [hfact, mul_assoc] at hle
  have hnorm : (ferrersPNat n m x).re ^ 2 ≤ ‖ferrersPNat n m x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) _
  have H : V * ((((n - m).factorial : ℝ) / (n + m).factorial) * ‖ferrersPNat n m x‖ ^ 2)
      ≤ V * 1 := by simpa only [mul_one] using hle
  exact (mul_le_mul_of_nonneg_left hnorm hratio).trans ((mul_le_mul_iff_right₀ hV).mp H)

/-- The null vector appearing in the unnumbered Herglotz generating function. -/
@[expose]
def herglotzNullVector (lam : ℂ) : ℂ × ℂ × ℂ :=
  (1/(2*lam)-lam/2,-I/(2*lam)-I*lam/2,1)

/-- The defining equation of `herglotzNullVector`. -/
theorem herglotzNullVector_def (lam : ℂ) :
    herglotzNullVector lam = (1/(2*lam)-lam/2,-I/(2*lam)-I*lam/2,1) := rfl

namespace HerglotzGenerating

/-- `(1-z²)P_n'(z) = (n+1)(z P_n(z) - P_{n+1}(z))`. -/
private lemma identity_zero (n : ℕ) (z : ℂ) :
    (1 - z^2) * LegendreAddition.jet n 1 z = (n+1) *
        (z * LegendreAddition.jet n 0 z - LegendreAddition.jet (n+1) 0 z) := by
  have h := jacobi_raising_derivative (α := 0) (β := 0) (by norm_num) n z
  simp only [LegendreAddition.jet, iteratedDeriv_one, iteratedDeriv_zero]
  change (1 - z^2) * deriv (jacobiPolynomialP 0 0 n) z = (n+1) *
      (z * jacobiPolynomialP 0 0 n z - jacobiPolynomialP 0 0 (n+1) z)
  have h2 : (2*(n:ℂ)+2) ≠ 0 := by exact_mod_cast (show (2*n+2:ℕ) ≠ 0 by omega)
  apply mul_left_cancel₀ h2
  simp only [add_zero, sub_self] at h
  linear_combination h

/-- The `k`-fold differentiated form of `identity_zero`. -/
private lemma identity_iterate (n k : ℕ) (z : ℂ) :
    (1 - z^2) * LegendreAddition.jet n (k+2) z - 2*(k+1)*z*LegendreAddition.jet n (k+1) z -
        (k+1)*k*LegendreAddition.jet n k z =
      (n+1) * (z * LegendreAddition.jet n (k+1) z + (k+1) * LegendreAddition.jet n k z -
          LegendreAddition.jet (n+1) (k+1) z) := by
  induction k generalizing z with
  | zero =>
    have hd := ((((hasDerivAt_pow 2 z).const_sub 1).mul
        (OrthogonalityIntegrals.hasDerivAt_jet n 1 z)).sub
      ((((hasDerivAt_id' z).mul (OrthogonalityIntegrals.hasDerivAt_jet n 0 z)).sub
          (OrthogonalityIntegrals.hasDerivAt_jet (n+1) 0 z)).const_mul ((n:ℂ)+1)))
    have h0 : HasDerivAt (fun z => (1 - z^2) * LegendreAddition.jet n 1 z -
        ((n:ℂ)+1) * (z * LegendreAddition.jet n 0 z - LegendreAddition.jet (n+1) 0 z)) 0 z := by
      rw [show (fun z => (1 - z^2) * LegendreAddition.jet n 1 z - ((n:ℂ)+1) *
          (z * LegendreAddition.jet n 0 z - LegendreAddition.jet (n+1) 0 z))
        = fun _ => 0 from funext fun w => by rw [identity_zero]; ring]
      exact hasDerivAt_const _ _
    have hu := hd.unique h0
    push_cast
    linear_combination hu
  | succ k ih =>
    have hd := (((((hasDerivAt_pow 2 z).const_sub 1).mul
        (OrthogonalityIntegrals.hasDerivAt_jet n (k+2) z)).sub
      (((hasDerivAt_id' z).const_mul (2*((k:ℂ)+1))).mul
          (OrthogonalityIntegrals.hasDerivAt_jet n (k+1) z))).sub
      ((OrthogonalityIntegrals.hasDerivAt_jet n k z).const_mul (((k:ℂ)+1)*k))).sub
      (((((hasDerivAt_id' z).mul (OrthogonalityIntegrals.hasDerivAt_jet n (k+1) z)).add
        ((OrthogonalityIntegrals.hasDerivAt_jet n k z).const_mul ((k:ℂ)+1))).sub
            (OrthogonalityIntegrals.hasDerivAt_jet (n+1) (k+1) z)).const_mul ((n:ℂ)+1))
    have h0 : HasDerivAt
        (fun z => (1 - z^2) * LegendreAddition.jet n (k+2) z -
        2*((k:ℂ)+1)*z*LegendreAddition.jet n (k+1) z
        - ((k:ℂ)+1)*k*LegendreAddition.jet n k z - ((n:ℂ)+1) *
            (z * LegendreAddition.jet n (k+1) z + ((k:ℂ)+1) * LegendreAddition.jet n k z
          - LegendreAddition.jet (n+1) (k+1) z)) 0 z := by
      rw [show (fun z => (1 - z^2) * LegendreAddition.jet n (k+2) z -
          2*((k:ℂ)+1)*z*LegendreAddition.jet n (k+1) z
        - ((k:ℂ)+1)*k*LegendreAddition.jet n k z - ((n:ℂ)+1) *
            (z * LegendreAddition.jet n (k+1) z + ((k:ℂ)+1) * LegendreAddition.jet n k z
          - LegendreAddition.jet (n+1) (k+1) z)) = fun _ => 0 from funext fun w =>
              by rw [sub_eq_zero]; exact ih w]
      exact hasDerivAt_const _ _
    have hu := hd.unique h0
    push_cast
    linear_combination hu

/-- Core three-term identity behind the Herglotz generating function. -/
private lemma core (n k : ℕ) (z : ℂ) :
    (n+1) * LegendreAddition.jet (n+1) (k+1) z / ((n+k+2).factorial : ℂ) =
      z * LegendreAddition.jet n (k+1) z / ((n+k+1).factorial : ℂ) +
        (LegendreAddition.jet n k z / ((n+k).factorial : ℂ) - (1 - z^2) *
            LegendreAddition.jet n (k+2) z / ((n+k+2).factorial : ℂ)) / 2 := by
  have hE := identity_iterate n k z
  have hO := OrthogonalityIntegrals.ode n k z
  have f1 : ((n+k+2).factorial : ℂ) = (n+k+2) * (n+k+1) * (n+k).factorial := by
    rw [show n+k+2 = (n+k+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f2 : ((n+k+1).factorial : ℂ) = (n+k+1) * (n+k).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h0 : ((n+k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : ((n:ℂ)+k+1) ≠ 0 := by exact_mod_cast (show (n+k+1:ℕ) ≠ 0 by omega)
  have h2 : ((n:ℂ)+k+2) ≠ 0 := by exact_mod_cast (show (n+k+2:ℕ) ≠ 0 by omega)
  rw [f1, f2]
  field_simp
  linear_combination 2 * hE - hO

/-- `P_n^{(k)} = 0` for `k > n`. -/
private lemma D_eq_zero (n k : ℕ) (hk : n < k) (z : ℂ) : LegendreAddition.jet n k z = 0 := by
  rw [LegendreAddition.jet, iteratedDeriv_legendrePolynomialP_rodrigues]
  set Pc : Polynomial ℂ := (Polynomial.X^2 - 1)^n
  have hf : (fun z : ℂ => (z^2-1)^n) = fun z => Pc.eval z := by funext w; simp [Pc]
  rw [hf, Polynomial.iteratedDeriv]
  have hdeg : Pc.natDegree < k + n := by
    calc Pc.natDegree ≤ n * (Polynomial.X^2 - 1 : Polynomial ℂ).natDegree :=
           Polynomial.natDegree_pow_le
      _ ≤ n * 2 := by
          gcongr
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ < k + n := by omega
  simp [Polynomial.iterate_derivative_eq_zero hdeg]

/-- Normalized coefficient of `wᵏ` in the Herglotz expansion. -/
private noncomputable def coeff (x s : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  (if k < 0 then s^k.natAbs else (-s)^k.natAbs) * LegendreAddition.jet n k.natAbs x /
      ((n + k.natAbs).factorial : ℂ)

/-- Coefficients of nonnegative index. -/
private lemma coeff_nat (x s : ℂ) (n k : ℕ) :
    coeff x s n (k:ℤ) = (-s)^k * LegendreAddition.jet n k x / ((n+k).factorial : ℂ) := by
  simp [coeff, show ¬ ((k:ℤ) < 0) by omega]

/-- Coefficients of nonpositive index. -/
private lemma coeff_neg_nat (x s : ℂ) (n k : ℕ) :
    coeff x s n (-(k:ℤ)) = s^k * LegendreAddition.jet n k x / ((n+k).factorial : ℂ) := by
  rcases k with _ | k
  · simp [coeff]
  · simp only [coeff, Int.natAbs_neg, Int.natAbs_natCast, show -((k+1:ℕ):ℤ) <
        0 by omega, ↓reduceIte]

/-- Coefficients vanish outside `[-n, n]`. -/
private lemma coeff_eq_zero (x s : ℂ) (n : ℕ) (k : ℤ) (hk : n < k.natAbs) : coeff x s n k = 0 := by
  simp [coeff, D_eq_zero n _ hk]

/-- Three-term recurrence of the coefficients in the degree. -/
private lemma coeff_recurrence (x s : ℂ) (hs : s^2 = 1 - x^2) (n : ℕ) (j : ℤ) :
    (n+1) * coeff x s (n+1) j = x * coeff x s n j + s/2 *
        (coeff x s n (j+1) - coeff x s n (j-1)) := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -((k+1:ℕ):ℤ) := ⟨j.natAbs - 1, by omega⟩
    have e1 : -((k+1:ℕ):ℤ) + 1 = -(k:ℤ) := by push_cast; ring
    have e2 : -((k+1:ℕ):ℤ) - 1 = -((k+2:ℕ):ℤ) := by push_cast; ring
    rw [e1, e2, coeff_neg_nat, coeff_neg_nat, coeff_neg_nat, coeff_neg_nat,
      show n+1+(k+1) = n+k+2 by ring, show n+(k+1) = n+k+1 by ring]
    have hc := core n k x
    linear_combination s^(k+1) * hc + (1/2) * s^(k+1) * LegendreAddition.jet n (k+2) x /
        ((n+k+2).factorial:ℂ) * hs
  · have e1 : (0:ℤ) + 1 = ((1:ℕ):ℤ) := by norm_num
    have e2 : (0:ℤ) - 1 = -((1:ℕ):ℤ) := by norm_num
    rw [e1, e2, coeff_nat, coeff_neg_nat, show (0:ℤ) = ((0:ℕ):ℤ) by norm_num, coeff_nat, coeff_nat]
    have h0 := identity_zero n x
    have f1 : ((n+1).factorial : ℂ) = (n+1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
    have f2 : ((n+1+0).factorial : ℂ) = (n+1) * n.factorial := by simpa using f1
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hn1 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    rw [f2, show n+0 = n by ring]
    field_simp
    linear_combination 2 * h0 + 2 * LegendreAddition.jet n 1 x * hs
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = ((k+1:ℕ):ℤ) := ⟨j.natAbs - 1, by omega⟩
    have e1 : ((k+1:ℕ):ℤ) + 1 = ((k+2:ℕ):ℤ) := by push_cast; ring
    have e2 : ((k+1:ℕ):ℤ) - 1 = ((k:ℕ):ℤ) := by push_cast; ring
    rw [e1, e2, coeff_nat, coeff_nat, coeff_nat, coeff_nat,
      show n+1+(k+1) = n+k+2 by ring, show n+(k+1) = n+k+1 by ring]
    have hc := core n k x
    linear_combination (-s)^(k+1) * hc + (1/2) * (-s)^(k+1) * LegendreAddition.jet n (k+2) x /
        ((n+k+2).factorial:ℂ) * hs

/-- Summing a function supported in `[-N, N]` over a larger window. -/
private lemma sum_window (f : ℤ → ℂ) (N : ℕ) (hf : ∀ k : ℤ, N < k.natAbs → f k = 0) {a b : ℤ}
    (ha : a ≤ -(N:ℤ)) (hb : (N:ℤ) ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Icc (-(N:ℤ)) N, f k := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc ha hb) (fun k hk hk' => hf k ?_)).symm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk'
  omega

/-- Shifting the summation index over an integer interval. -/
private lemma sum_shift (f : ℤ → ℂ) (a b c : ℤ) :
    ∑ k ∈ Finset.Icc a b, f (k + c) = ∑ k ∈ Finset.Icc (a + c) (b + c), f k := by
  rw [← Finset.map_add_right_Icc, Finset.sum_map]; rfl

/-- The Laurent expansion behind the Herglotz generating function. -/
private lemma sum (x s : ℂ) (hs : s^2 = 1 - x^2) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n:ℤ)) n, coeff x s n k * w^k = (x + s/2*(w⁻¹ - w))^n / n.factorial := by
  induction n with
  | zero =>
    simp [coeff, LegendreAddition.jet, legendrePolynomialP_zero]
  | succ n ih =>
    set A := x + s/2*(w⁻¹ - w)
    have hz : ∀ (g : ℤ → ℂ) (k : ℤ), n < k.natAbs → coeff x s n k * g k = 0 := fun g k hk => by
      rw [coeff_eq_zero x s n k hk, zero_mul]
    have h1 : ∑ k ∈ Finset.Icc (-((n+1:ℕ):ℤ)) (n+1:ℕ), coeff x s n k * w^k =
        ∑ k ∈ Finset.Icc (-(n:ℤ)) n, coeff x s n k * w^k :=
      sum_window _ n (hz _) (by push_cast; omega) (by push_cast; omega)
    have h2 : ∑ k ∈ Finset.Icc (-((n+1:ℕ):ℤ)) (n+1:ℕ), coeff x s n (k+1) * w^k =
        w⁻¹ * ∑ k ∈ Finset.Icc (-(n:ℤ)) n, coeff x s n k * w^k := by
      have := sum_shift (fun i => coeff x s n i * w^(i-1)) (-((n+1:ℕ):ℤ)) (n+1:ℕ) 1
      simp only [add_sub_cancel_right] at this
      rw [this, sum_window _ n (hz _) (by push_cast; omega) (by push_cast; omega),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_sub_one₀ hw]; ring
    have h3 : ∑ k ∈ Finset.Icc (-((n+1:ℕ):ℤ)) (n+1:ℕ), coeff x s n (k-1) * w^k =
        w * ∑ k ∈ Finset.Icc (-(n:ℤ)) n, coeff x s n k * w^k := by
      have := sum_shift (fun i => coeff x s n i * w^(i+1)) (-((n+1:ℕ):ℤ)) (n+1:ℕ) (-1)
      simp only [← sub_eq_add_neg, sub_add_cancel] at this
      rw [this, sum_window _ n (hz _) (by push_cast; omega) (by push_cast; omega),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_add_one₀ hw]; ring
    have hrec : ((n:ℂ)+1) * ∑ k ∈ Finset.Icc (-((n+1:ℕ):ℤ)) (n+1:ℕ), coeff x s (n+1) k * w^k =
        A * ∑ k ∈ Finset.Icc (-(n:ℤ)) n, coeff x s n k * w^k := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, coeff_recurrence x s hs n]
      have : ∀ k : ℤ, (x * coeff x s n k + s/2 * (coeff x s n (k+1) - coeff x s n (k-1))) * w^k =
          x * (coeff x s n k * w^k) + s/2 * (coeff x s n (k+1) * w^k) - s/2 *
              (coeff x s n (k-1) * w^k) :=
        fun k => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, h1, h2, h3]
      ring
    have hn1 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    apply mul_left_cancel₀ hn1
    rw [hrec, ih, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

end HerglotzGenerating

open HerglotzGenerating in
/-- Unnumbered Herglotz generating function in DLMF 14.30(ii). -/
theorem herglotz_generating {lam : ℂ} (hlam : lam ≠ 0) (t : ℂ) (r θ phi : ℝ) (hθ : θ ∈ Icc 0 π) :
    HasSum (fun n : ℕ => Real.sqrt (4*π)*∑ m ∈ Finset.Icc (-(n:ℤ)) n,
        t^n*(r:ℂ)^n*lam^m*sphericalHarmonic n m θ phi/Real.sqrt
        ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial))
        (let a:=herglotzNullVector lam;
        exp (t*(a.1*(r*Real.sin θ*Real.cos phi)+a.2.1*(r*Real.sin θ*Real.sin
        phi)+a.2.2*(r*Real.cos θ)))) := by
  set x : ℂ := (Real.cos θ : ℂ) with hx
  set s : ℂ := (Real.sin θ : ℂ) with hsdef
  have hs : s^2 = 1 - x^2 := by
    rw [hsdef, hx, ← ofReal_pow, ← ofReal_pow, Real.sin_sq]; push_cast; ring
  set w : ℂ := lam * exp (I*phi) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hlam (exp_ne_zero _)
  set A := x + s/2*(w⁻¹ - w) with hA
  have hsqrt : Real.sqrt (1 - Real.cos θ^2) = Real.sin θ :=
    (Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2).symm
  have hterm : ∀ n : ℕ, Real.sqrt (4*π)*∑ m ∈ Finset.Icc (-(n:ℤ)) n,
      t^n*(r:ℂ)^n*lam^m*sphericalHarmonic n m θ phi/Real.sqrt
      ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) =
      (t*r*A)^n / n.factorial := by
    intro n
    rw [mul_pow, mul_pow, mul_div_assoc, hA, ← sum x s hs hw0 n, Finset.mul_sum,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m.natAbs ≤ n := by simp only [Finset.mem_Icc] at hm; omega
    set k := m.natAbs with hk
    have hprod : (((n:ℤ)+m).toNat.factorial : ℝ) * ((n:ℤ)-m).toNat.factorial =
        (n+k).factorial * (n-k).factorial := by
      rcases le_or_gt 0 m with h | h
      · rw [show ((n:ℤ)+m).toNat = n+k by omega, show ((n:ℤ)-m).toNat = n-k by omega]
      · rw [show ((n:ℤ)+m).toNat = n-k by omega, show ((n:ℤ)-m).toNat = n+k by omega, mul_comm]
    have hnorm : Real.sqrt (4*π) * Real.sqrt (((n-k).factorial:ℝ)*(2*n+1)/(4*π*(n+k).factorial)) /
        Real.sqrt ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) =
            1/(n+k).factorial := by
      rw [mul_assoc (2*(n:ℝ)+1), hprod, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_div' _ (by positivity)]
      have hf1 : (0:ℝ) < (n+k).factorial := by positivity
      have hf2 : (0:ℝ) < (n-k).factorial := by positivity
      rw [show 4*π*(((n-k).factorial:ℝ)*(2*n+1)/(4*π*(n+k).factorial)) /
          ((2*n+1)*((n+k).factorial*(n-k).factorial))
          = (1/(n+k).factorial)^2 by field_simp, Real.sqrt_sq (by positivity)]
    have hY := sphericalHarmonic_eq_sign_mul n m hmn θ phi
    rw [← hk] at hY
    rw [hY]
    have hF : ferrersPNat n k (Real.cos θ) = (-1)^k * s^k * LegendreAddition.jet n k x := by
      rw [ferrersPNat, hsqrt]; rfl
    have hW : w^m = lam^m * exp (I*m*phi) := by
      rw [hw, mul_zpow, ← exp_int_mul]; ring_nf
    have hC : coeff x s n m = harmonicSign m * (-1)^k * s^k * LegendreAddition.jet n k x /
        ((n+k).factorial:ℂ) := by
      rw [coeff, harmonicSign, ← hk]
      split_ifs
      · rw [← mul_pow]; norm_num
      · rw [neg_pow]; ring
    rw [hF, hW, hC]
    have hnC : ((Real.sqrt (4*π) : ℝ) : ℂ) *
        ((Real.sqrt (((n-k).factorial:ℝ)*(2*n+1)/(4*π*(n+k).factorial)) : ℝ) : ℂ) /
        ((Real.sqrt ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) : ℝ) : ℂ) =
            1/((n+k).factorial:ℂ) := by
      rw [← ofReal_mul, ← ofReal_div, hnorm]; push_cast; ring
    have hb : ((Real.sqrt ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) :
        ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt
          ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) := by positivity
      exact_mod_cast this.ne'
    have hf0 : ((n+k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    calc _ = (((Real.sqrt (4*π) : ℝ) : ℂ) *
           ((Real.sqrt (((n-k).factorial:ℝ)*(2*n+1)/(4*π*(n+k).factorial)) : ℝ) : ℂ) /
        ((Real.sqrt ((2*n+1:ℝ)*((n:ℤ)+m).toNat.factorial*((n:ℤ)-m).toNat.factorial) : ℝ) : ℂ)) *
          (t^n * (r:ℂ)^n * lam^m * harmonicSign m * exp (I*m*phi) *
              ((-1)^k * s^k * LegendreAddition.jet n k x)) := by ring
      _ = _ := by rw [hnC]; ring
  have hexp : t*((herglotzNullVector lam).1*((r*Real.sin θ*Real.cos phi : ℝ) : ℂ) +
      (herglotzNullVector lam).2.1*((r*Real.sin θ*Real.sin phi : ℝ) : ℂ) +
      (herglotzNullVector lam).2.2*((r*Real.cos θ : ℝ) : ℂ)) = t*r*A := by
    simp only [herglotzNullVector, hA, hw, hx, hsdef]
    have hc : Complex.cos (phi : ℂ) = (exp (I*phi) + (exp (I*phi))⁻¹)/2 := by
      rw [← exp_neg, Complex.cos]; ring_nf
    have hsn : Complex.sin (phi : ℂ) = (exp (I*phi) - (exp (I*phi))⁻¹)/(2*I) := by
      rw [← exp_neg, Complex.sin]
      field_simp
      ring_nf
      rw [I_sq]; ring
    have hE : exp (I*phi) ≠ 0 := exp_ne_zero _
    push_cast
    rw [hc, hsn, mul_inv]
    field_simp
    ring_nf
  have hexp' : t*((herglotzNullVector lam).1*((r:ℂ)*(Real.sin θ:ℂ)*(Real.cos phi:ℂ)) +
      (herglotzNullVector lam).2.1*((r:ℂ)*(Real.sin θ:ℂ)*(Real.sin phi:ℂ)) +
      (herglotzNullVector lam).2.2*((r:ℂ)*(Real.cos θ:ℂ))) = t*r*A := by
    rw [← hexp]; push_cast; ring
  simp only []
  rw [hexp', Complex.exp_eq_exp_ℂ]
  simp_rw [hterm]
  exact NormedSpace.expSeries_div_hasSum_exp (t*r*A)

/-- Scaled oblate harmonic of the first kind in DLMF 14.30(i). -/
@[expose]
def scaledOblateR (n m : ℕ) (x : ℝ) : ℂ :=
  exp (-I*π*n/2)*associatedP n m (I*x)

/-- The defining equation of `scaledOblateR`. -/
theorem scaledOblateR_def (n m : ℕ) (x : ℝ) :
    scaledOblateR n m x = exp (-I*π*n/2)*associatedP n m (I*x) := rfl

/-- Scaled oblate harmonic of the second kind in DLMF 14.30(i). -/
@[expose]
def scaledOblateT (n m : ℕ) (x : ℝ) : ℂ :=
  I*exp (I*π*n/2)*associatedQ n m (I*x)

/-- The defining equation of `scaledOblateT`. -/
theorem scaledOblateT_def (n m : ℕ) (x : ℝ) :
    scaledOblateT n m x = I*exp (I*π*n/2)*associatedQ n m (I*x) := rfl

open scoped ComplexConjugate in
/-- Reality of the scaled oblate harmonics. -/
theorem scaledOblate_real (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (scaledOblateR n m x).im=0 ∧ (scaledOblateT n m x).im=0 := by
  have hz : I*(x:ℂ) - 1 ∈ slitPlane := Or.inr (by simp [hx.ne'])
  have hB := legendreBranchPower_I_mul m x hx
  set rr : ℝ := Real.exp (m/2 * Real.log (1+x^2))
  have hc : conj (I*(x:ℂ)) = -(I*x) := by simp
  have hs : ∀ k : ℕ, ((-1:ℂ))^k * (-1)^k = 1 := fun k => by rw [← mul_pow]; norm_num
  constructor
  · rw [← conj_eq_iff_im, scaledOblateR, associatedP_nat_order_rodrigues n m hz, hB]
    have hE : exp (-I*π*n/2) = (-I)^n := by
      rw [show -I*π*n/2 = n * (-π/2*I) by ring, exp_nat_mul, exp_neg_pi_div_two_mul_I]
    set P : Polynomial ℝ := (Polynomial.X^2 - 1)^n
    have hf : (fun z : ℂ => (z^2-1)^n) = fun z => (P.map ofRealHom).eval z := by
      funext w; simp [P]
    have hw : conj (iteratedDeriv (m+n) (fun z : ℂ => (z^2-1)^n) (I*x)) =
        (-1)^(m+n) * iteratedDeriv (m+n) (fun z : ℂ => (z^2-1)^n) (I*x) := by
      rw [← iteratedDeriv_even_neg (fun z => by ring) _ _, ← hc, hf,
        Polynomial.iteratedDeriv, Polynomial.iterate_derivative_map,
        conj_eval_map_ofReal]
    set w := iteratedDeriv (m+n) (fun z : ℂ => (z^2-1)^n) (I*x)
    rw [hE]
    simp only [map_mul, map_div₀, map_pow, map_neg, conj_I, conj_ofReal, hw, map_natCast, map_ofNat]
    rw [neg_neg, pow_add]
    linear_combination (I^n*I^m*(rr:ℂ)/(n.factorial:ℂ)/(2:ℂ)^n*w*(-1)^n) * hs m
  · rw [scaledOblateT, associatedQ, olverQ, hB]
    have hE2 : exp (I*π*n/2) = I^n := by
      rw [show I*π*n/2 = n * (π/2*I) by ring, exp_nat_mul, exp_pi_div_two_mul_I]
    have hE3 : exp ((m:ℂ)*π*I) = (-1)^m := by
      rw [show (m:ℂ)*π*I = m * (π*I) by ring, exp_nat_mul, exp_pi_mul_I]
    have hG : Gamma ((n:ℂ)+(m:ℂ)+1) = ((n+m).factorial : ℂ) := by
      rw [show (n:ℂ)+(m:ℂ)+1 = ((n+m:ℕ):ℂ)+1 by push_cast; ring, Gamma_nat_eq_factorial]
    have h2 : (2:ℂ)^((n:ℂ)+1) = 2^(n+1) := by
      rw [show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; ring, cpow_natCast]
    have hN : (I*(x:ℂ))^((n:ℂ)+(m:ℂ)+1) = I^n*I^m*I*(x:ℂ)^(n+m+1) := by
      rw [show (n:ℂ)+(m:ℂ)+1 = ((n+m+1:ℕ):ℂ) by push_cast; ring, cpow_natCast, mul_pow,
        pow_succ, pow_add]
    have harg : (1:ℂ)/(I*x)^2 = ((-1/x^2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, I_sq]; ring
    set F := regularizedGaussHypergeometric (((n:ℂ)+(m:ℂ)+2)/2) (((n:ℂ)+(m:ℂ)+1)/2) ((n:ℂ)+3/2)
        (1/(I*(x:ℂ))^2)
      with hFdef
    have hF : F.im = 0 := by
      rw [← conj_eq_iff_im, hFdef, harg]
      have hcut : ((-1/x^2 : ℝ) : ℂ) ∈ cutPlane := by
        show 1 - _ ∈ slitPlane
        refine Or.inl ?_
        simp only [sub_re, one_re, ofReal_re]
        have : 0 < 1/x^2 := by positivity
        rw [show -1/x^2 = -(1/x^2) by ring]; linarith
      rw [conj_regularizedGaussHypergeometric _ _ _ hcut]
      simp [map_div₀, conj_ofReal, map_ofNat]
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hT : I * exp (I*π*n/2) * (exp ((m:ℂ)*π*I) * Gamma ((n:ℂ)+(m:ℂ)+1) *
        (Real.sqrt π * ((rr:ℂ) * I^m) / (2^((n:ℂ)+1) * (I*(x:ℂ))^((n:ℂ)+(m:ℂ)+1)) * F)) =
        (((-1)^m * ((n+m).factorial:ℝ) * Real.sqrt π * rr /
            (2^(n+1) * x^(n+m+1)) : ℝ) : ℂ) * F := by
      rw [hE2, hE3, hG, h2, hN]
      push_cast
      field_simp
    rw [hT, mul_im, ofReal_im, ofReal_re, hF]; ring

/- DLMF 14.30(iv), including 14.30.10–13 and the angular-momentum
application discussion, is excluded under the project application-notes policy. -/

end DLMF.Legendre
