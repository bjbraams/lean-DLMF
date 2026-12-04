/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.Legendre.Basic.Harmonics
import DLMF.WignerSymbols.LegendreProducts
import DLMF.Legendre.Harmonics
import DLMF.Legendre.HarmonicsRodrigues
import Mathlib.Topology.Algebra.Polynomial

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

/-- DLMF 34.3.20: `Y_{l₁,m₁} Y_{l₂,m₂}`
`= ∑_{l,m} ((2l₁+1)(2l₂+1)(2l+1)/(4π))^{1/2} (l₁ l₂ l; m₁ m₂ m) conj(Y_{l,m}) (l₁ l₂ l; 0 0 0)`. -/
@[dlmf 34.3.E20]
theorem sphericalHarmonic_mul_sphericalHarmonic (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) (θ φ : ℝ) :
    sphericalHarmonic l₁ m₁ θ φ * sphericalHarmonic l₂ m₂ θ φ =
      ∑ l ∈ range (l₁ + l₂ + 1), ∑ m ∈ Icc (-(l : ℤ)) l,
        ((Real.sqrt ((2 * (l₁ : ℝ) + 1) * (2 * l₂ + 1) * (2 * l + 1) / (4 * π)) *
            wigner3j l₁ l₂ l m₁ m₂ m * wigner3j l₁ l₂ l 0 0 0 : ℝ) : ℂ) *
          starRingEnd ℂ (sphericalHarmonic l m θ φ) := by
  sorry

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
    have := Polynomial.continuous (Polynomial.derivative^[k] (legendrePolyR l))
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
