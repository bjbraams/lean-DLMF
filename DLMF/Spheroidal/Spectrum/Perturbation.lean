/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import DLMF.Spheroidal.Spectrum.GreenDerivative
public import DLMF.Spheroidal.EigenvalueExpansionCoefficients
import DLMF.Spheroidal.Angular.FirstKind
import DLMF.Spheroidal.Existence
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMFMathlib.Analysis.Calculus.DSlope
import TauCeti.Analysis.Calculus.DSlope.Basic

/-!
# Spheroidal eigenvalue perturbation coefficients

The Taylor series of the real spheroidal eigenvalue is given in DLMF 30.3.8–30.3.12.
The normalized ultraspherical modes project Green's identity to a three-term recurrence.
The neighboring-mode coefficients give four nonconstant Taylor coefficients.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real

namespace DLMF.Spheroidal

open DLMF.OrthogonalPolynomials

/-! ### §30.3(iv) Power-series expansion -/

/-- **The power series in `γ²`** (DLMF 30.3.8): `λ^m_n(γ²) = ∑ ℓ_{2k} γ^{2k}` for
`|γ²| < r^m_n`, with some radius `r^m_n > 0`. Proved from the analyticity
(`analyticAt_spheroidalEigenvalue`). -/
@[dlmf 30.3.E8]
theorem hasSum_spheroidalEigenvalueCoeff {n m : ℕ} (hmn : m ≤ n) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => spheroidalEigenvalueCoeff n m k * t ^ k) (spheroidalEigenvalue n m t) := by
  obtain ⟨r, hr⟩ := (analyticAt_spheroidalEigenvalue hmn 0).hasFPowerSeriesAt
  obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r := by
    obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
    exact ⟨ρ, by exact_mod_cast hρ, by simpa using hρr⟩
  refine ⟨ρ, hρ0, fun t ht => ?_⟩
  have hmem : t ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hρr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht.le
  have h := hr.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  convert h using 2 with k
  simp only [spheroidalEigenvalueCoeff]

/-- **`ℓ_0 = n(n+1)`** (DLMF 30.3.9, first equation). Proved from 30.3.3. -/
@[dlmf 30.3.E9]
theorem spheroidalEigenvalueCoeff_zero {n m : ℕ} (hmn : m ≤ n) : spheroidalEigenvalueCoeff n m 0 =
    (n : ℝ) * (n + 1) := by
  simp [spheroidalEigenvalueCoeff, spheroidalEigenvalue_gamma_zero hmn]

/-- The normalized ultraspherical polynomial of parameter `m + 1/2`. -/
private def normalizedUltraspherical (m k : ℕ) (z : ℂ) : ℂ :=
  ultrasphericalPolynomial ((m : ℂ) + 1 / 2) k z /
    ultrasphericalPolynomial ((m : ℂ) + 1 / 2) k 1

/-- Continuity of the normalized ultraspherical polynomial. -/
private theorem continuous_normalizedUltraspherical (m k : ℕ) :
    Continuous (normalizedUltraspherical m k) :=
  (continuousOn_univ.1 (analyticOnNhd_ultrasphericalPolynomial _ k).continuousOn).div_const _

/-- Coefficient raising the degree under multiplication by the variable. -/
private def normalizedUltrasphericalUpper (m k : ℕ) : ℂ :=
  ((k : ℂ) + 2 * m + 1) / (2 * k + 2 * m + 1)

/-- Coefficient lowering the degree under multiplication by the variable. -/
private def normalizedUltrasphericalLower (m k : ℕ) : ℂ :=
  (k : ℂ) / (2 * k + 2 * m + 1)

/-- Multiplication by `z` in the normalized ultraspherical basis. -/
private theorem mul_normalizedUltraspherical (m k : ℕ) (z : ℂ) :
    z * normalizedUltraspherical m k z =
      normalizedUltrasphericalUpper m k * normalizedUltraspherical m (k + 1) z +
        normalizedUltrasphericalLower m k * normalizedUltraspherical m (k - 1) z := by
  dsimp only [normalizedUltrasphericalUpper, normalizedUltrasphericalLower]
  have hlam : 0 < ((m : ℂ) + 1 / 2).re := by simp; positivity
  rcases k with _ | k
  · have hden : 2 * (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
    have he : normalizedUltraspherical m 1 z = z := ultrasphericalPolynomial_normalized_one hlam z
    have he₀ : normalizedUltraspherical m 0 z = 1 := by
      simp [normalizedUltraspherical, ultrasphericalPolynomial_zero]
    simp [hden, he, he₀]
  · have hden : 2 * ((k + 1 : ℕ) : ℂ) + 2 * (m : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show 2 * (k + 1) + 2 * m + 1 ≠ 0 by omega)
    have he := ultrasphericalPolynomial_normalized_recurrence hlam k z
    simp only [Nat.add_sub_cancel]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff hden).2
    simp only [normalizedUltraspherical]
    push_cast
    linear_combination -he

/-- Orthogonality of normalized ultraspherical polynomials with the spheroidal weight. -/
private theorem integral_normalizedUltraspherical_mul_eq_zero (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    ∫ x : ℝ in (-1 : ℝ)..1, normalizedUltraspherical m j x * normalizedUltraspherical m k x *
      (1 - (x : ℂ) ^ 2) ^ m = 0 := by
  let s : ℝ := (m : ℝ) + 1 / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have h₀ : (s : ℂ) - 1 / 2 = m := by simp [s]
  have he := ultrasphericalPolynomial_orthogonality hs j k
  simp only [ite_eq_right hjk, h₀, cpow_natCast] at he
  let c := (ultrasphericalPolynomial (s : ℂ) j 1 * ultrasphericalPolynomial (s : ℂ) k 1)⁻¹
  have hc : c * (∫ x : ℝ in (-1 : ℝ)..1,
      ultrasphericalPolynomial (s : ℂ) j x * ultrasphericalPolynomial (s : ℂ) k x *
        (1 - (x : ℂ) ^ 2) ^ m) = 0 := by rw [he, mul_zero]
  rw [← hc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hsc : (s : ℂ) = (m : ℂ) + 1 / 2 := by dsimp [s]; push_cast; ring
  simp only [c, hsc, normalizedUltraspherical, mul_inv, div_eq_mul_inv]
  ring

/-- The diagonal coefficient in the square of the normalized ultraspherical multiplication
recurrence gives the second moment. -/
private theorem integral_normalizedUltraspherical_second_moment (m k : ℕ) :
    (∫ x : ℝ in (-1 : ℝ)..1, (x : ℂ) ^ 2 * normalizedUltraspherical m k x *
      normalizedUltraspherical m k x * (1 - (x : ℂ) ^ 2) ^ m) =
      (normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) +
        normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1)) *
      (∫ x : ℝ in (-1 : ℝ)..1, normalizedUltraspherical m k x * normalizedUltraspherical m k x *
        (1 - (x : ℂ) ^ 2) ^ m) := by
  let U := normalizedUltraspherical m
  let A := normalizedUltrasphericalUpper m
  let B := normalizedUltrasphericalLower m
  let p : ℝ → ℂ := fun x => (1 - (x : ℂ) ^ 2) ^ m
  let I (f : ℂ → ℂ) := ∫ x : ℝ in (-1 : ℝ)..1, f x * U k x * p x
  have hU (j : ℕ) : Continuous (U j) := continuous_normalizedUltraspherical m j
  have hp : Continuous p := by fun_prop
  have hInt {f : ℂ → ℂ} (hf : Continuous f) :
      IntervalIntegrable (fun x : ℝ => f x * U k x * p x) volume (-1) 1 := by
    have hc := (hf.comp continuous_ofReal).mul ((hU k).comp continuous_ofReal)
    exact (hc.mul hp).intervalIntegrable _ _
  have hIadd {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
      I (fun z => f z + g z) = I f + I g := by
    dsimp only [I]
    rw [← intervalIntegral.integral_add (hInt hf) (hInt hg)]
    simp only [add_mul]
  have hImul (c : ℂ) (f : ℂ → ℂ) : I (fun z => c * f z) = c * I f := by
    dsimp only [I]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  have hrec (j : ℕ) (z : ℂ) : z * U j z = A j * U (j + 1) z + B j * U (j - 1) z :=
    mul_normalizedUltraspherical m j z
  have hB₀ : B 0 = 0 := by simp [B, normalizedUltrasphericalLower]
  have hmiddle (z : ℂ) : B k * A (k - 1) * U (k - 1 + 1) z = B k * A (k - 1) * U k z := by
    by_cases hk : k = 0
    · simp [hk, hB₀]
    · rw [show k - 1 + 1 = k by omega]
  let C := A k * B (k + 1) + B k * A (k - 1)
  let f : ℂ → ℂ := fun z => (A k * A (k + 1)) * U (k + 2) z
  let g : ℂ → ℂ := fun z => C * U k z
  let h : ℂ → ℂ := fun z => (B k * B (k - 1)) * U (k - 1 - 1) z
  have hpoint (z : ℂ) : z ^ 2 * U k z = f z + g z + h z := by
    calc
      z ^ 2 * U k z = z * (z * U k z) := by ring
      _ = A k * (z * U (k + 1) z) + B k * (z * U (k - 1) z) := by rw [hrec k]; ring
      _ = f z + g z + h z := by
        rw [hrec (k + 1), hrec (k - 1), Nat.add_sub_cancel]
        dsimp only [C, f, g, h]
        linear_combination hmiddle z
  have hf : Continuous f := (hU _).const_mul _
  have hg : Continuous g := (hU _).const_mul _
  have hh : Continuous h := (hU _).const_mul _
  have hIupper : I (U (k + 2)) = 0 := integral_normalizedUltraspherical_mul_eq_zero m (by omega)
  have hIlower : I h = 0 := by
    dsimp only [h]
    rw [hImul]
    by_cases hk : k = 0
    · simp [hk, hB₀]
    · have hne : k - 1 - 1 ≠ k := by omega
      rw [show I (U (k - 1 - 1)) = 0 from integral_normalizedUltraspherical_mul_eq_zero m hne,
        mul_zero]
  change I (fun z => z ^ 2 * U k z) = C * I (U k)
  have hfg : Continuous (fun z => f z + g z) := hf.add hg
  rw [funext hpoint, hIadd hfg hh, hIadd hf hg, hIlower]
  dsimp only [f, g]
  rw [hImul, hImul, hIupper, mul_zero, zero_add, add_zero]

/-- The diagonal Green integral at zero parameter is half the corresponding integral on
`[-1, 1]` of the normalized ultraspherical polynomial. -/
private theorem integral_normalizedUltraspherical_eq_green (m k j : ℕ) :
    let l : ℝ := ((k : ℝ) + m) * ((k : ℝ) + m + 1)
    (∫ x : ℝ in (-1 : ℝ)..1, normalizedUltraspherical m k x * normalizedUltraspherical m k x *
      (1 - (x : ℂ) ^ 2) ^ j) = ((2 * frobeniusRealGreenIntegral m j 0 l 0 l : ℝ) : ℂ) := by
  let l : ℝ := ((k : ℝ) + m) * ((k : ℝ) + m + 1)
  let U := normalizedUltraspherical m k
  let f : ℝ → ℂ := fun x => U x * U x * (1 - (x : ℂ) ^ 2) ^ j
  change (∫ x in (-1 : ℝ)..1, f x) = ((2 * frobeniusRealGreenIntegral m j 0 l 0 l : ℝ) : ℂ)
  have hl : shiftedEigenvalue m l = k * ((k : ℂ) + 2 * m + 1) := by
    simp only [shiftedEigenvalue, l]
    push_cast
    ring
  have hU (x : ℝ) : U x = (frobeniusSolutionReal m 0 l x : ℂ) := by
    change normalizedUltraspherical m k x = _
    rw [normalizedUltraspherical, ← frobeniusSolution_zero_eq_normalized_ultraspherical, ← hl,
      ← ofReal_zero, frobeniusSolution_ofReal]
  have hc : Continuous f := by
    have hU' := (continuous_normalizedUltraspherical m k).comp continuous_ofReal
    dsimp only [f, U]
    fun_prop
  have hEven (x : ℝ) : f (-x) = f x := by
    have hlam : -1 / 2 < ((m : ℂ) + 1 / 2).re := by
      have hp : 0 < ((m : ℂ) + 1 / 2).re := by simp; positivity
      linarith
    have hU' : U (-(x : ℂ)) = (-1 : ℂ) ^ k * U x := by
      dsimp only [U, normalizedUltraspherical]
      rw [ultrasphericalPolynomial_reflection hlam, mul_div_assoc]
    simp only [f, ofReal_neg, hU', neg_sq]
    rw [show ((-1 : ℂ) ^ k * U x) * ((-1 : ℂ) ^ k * U x) =
        (((-1 : ℂ) ^ 2) ^ k) * (U x * U x) by
          rw [← pow_mul, Nat.mul_comm 2, pow_mul, pow_two]
          ring]
    simp
  have hhalf : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    have he := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := 1)
    simpa only [hEven, neg_zero] using he.symm
  have heq : (∫ x in (0 : ℝ)..1, f x) = (frobeniusRealGreenIntegral m j 0 l 0 l : ℂ) := by
    rw [frobeniusRealGreenIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, hU]
    push_cast
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hhalf, heq, ofReal_mul, ofReal_ofNat, two_mul]

/-- The weighted integrals in the first perturbation coefficient at zero parameter. -/
private theorem frobeniusRealGreenIntegral_zero_ratio (m k : ℕ) :
    let l : ℝ := ((k : ℝ) + m) * ((k : ℝ) + m + 1)
    (frobeniusRealGreenIntegral m (m + 1) 0 l 0 l : ℂ) =
      (1 - (normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) +
        normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1))) *
        (frobeniusRealGreenIntegral m m 0 l 0 l : ℂ) := by
  let l : ℝ := ((k : ℝ) + m) * ((k : ℝ) + m + 1)
  let U := normalizedUltraspherical m k
  let f (j : ℕ) (x : ℝ) := U x * U x * (1 - (x : ℂ) ^ 2) ^ j
  let g (x : ℝ) := (x : ℂ) ^ 2 * U x * U x * (1 - (x : ℂ) ^ 2) ^ m
  let C := normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) +
    normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1)
  have hf (j : ℕ) : Continuous (f j) := by
    dsimp only [f]
    have hU : Continuous fun x : ℝ => U x :=
      (continuous_normalizedUltraspherical m k).comp continuous_ofReal
    exact (hU.mul hU).mul ((continuous_const.sub (continuous_ofReal.pow 2)).pow j)
  have hg : Continuous g := by
    have he : g = fun x : ℝ => (x : ℂ) ^ 2 * f m x := by funext x; dsimp [g, f]; ring
    rw [he]
    exact (continuous_ofReal.pow 2).mul (hf m)
  have hpoint : f (m + 1) = fun x => f m x - g x := by
    funext x
    dsimp only [f, g]
    rw [pow_succ]
    ring
  have hm : (∫ x in (-1 : ℝ)..1, g x) = C * ∫ x in (-1 : ℝ)..1, f m x :=
    integral_normalizedUltraspherical_second_moment m k
  have he : (∫ x in (-1 : ℝ)..1, f (m + 1) x) = (1 - C) * ∫ x in (-1 : ℝ)..1, f m x := by
    rw [hpoint, intervalIntegral.integral_sub ((hf m).intervalIntegrable (-1) 1)
      (hg.intervalIntegrable (-1) 1), hm]
    ring
  have hfull (j : ℕ) : (∫ x in (-1 : ℝ)..1, f j x) =
      ((2 * frobeniusRealGreenIntegral m j 0 l 0 l : ℝ) : ℂ) :=
    integral_normalizedUltraspherical_eq_green m k j
  rw [hfull (m + 1), hfull m] at he
  push_cast at he
  dsimp only
  linear_combination he / 2

/-- The diagonal coefficient of multiplication by `2z²` in terms of `n = k + m`. -/
private theorem normalizedUltraspherical_diagonal (m k : ℕ) :
    let n : ℂ := (k : ℂ) + m
    2 * (normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) +
      normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1)) =
      1 - (2 * (m : ℂ) - 1) * (2 * m + 1) / ((2 * n - 1) * (2 * n + 3)) := by
  let n : ℂ := (k : ℂ) + m
  have hupper : normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) =
      (n + m + 1) * (n - m + 1) / ((2 * n + 1) * (2 * n + 3)) := by
    simp only [normalizedUltrasphericalUpper, normalizedUltrasphericalLower, Nat.cast_add,
      Nat.cast_one, div_mul_div_comm]
    congr 1 <;> dsimp only [n] <;> ring
  have hlower : normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1) =
      (n - m) * (n + m) / ((2 * n + 1) * (2 * n - 1)) := by
    by_cases hk : k = 0
    · simp [hk, normalizedUltrasphericalLower, n]
    · have h₁ : 1 ≤ k := by omega
      simp only [normalizedUltrasphericalUpper, normalizedUltrasphericalLower, Nat.cast_sub h₁,
        Nat.cast_one, div_mul_div_comm]
      congr 1 <;> dsimp only [n] <;> ring
  have hn : n = ((k + m : ℕ) : ℂ) := by simp [n]
  have hdMinus : 2 * n - 1 ≠ 0 := by
    rw [hn]
    exact_mod_cast (show 2 * ((k + m : ℕ) : ℤ) - 1 ≠ 0 by omega)
  have hd₁ : 2 * n + 1 ≠ 0 := by
    rw [hn]
    exact_mod_cast (show 2 * (k + m) + 1 ≠ 0 by omega)
  have hd₃ : 2 * n + 3 ≠ 0 := by
    rw [hn]
    exact_mod_cast (show 2 * (k + m) + 3 ≠ 0 by omega)
  change 2 * (_ + _) = 1 - (2 * (m : ℂ) - 1) * (2 * m + 1) / ((2 * n - 1) * (2 * n + 3))
  rw [hupper, hlower]
  field_simp [hdMinus, hd₁, hd₃]
  ring

/-- **`2ℓ_2 = -1 - (2m-1)(2m+1)/((2n-1)(2n+3))`** (DLMF 30.3.9, second equation). -/
@[dlmf 30.3.E9]
theorem spheroidalEigenvalueCoeff_one {n m : ℕ} (hmn : m ≤ n) :
    2 * spheroidalEigenvalueCoeff n m 1 =
      -1 - (2 * (m : ℝ) - 1) * (2 * m + 1) / ((2 * (n : ℝ) - 1) * (2 * n + 3)) := by
  let k := n - m
  have hkm : k + m = n := Nat.sub_add_cancel hmn
  have hl₀ : spheroidalEigenvalue n m 0 = ((k : ℝ) + m) * ((k : ℝ) + m + 1) := by
    rw [spheroidalEigenvalue_gamma_zero hmn, ← Nat.cast_add, hkm]
  let l := spheroidalEigenvalue n m 0
  let G (j : ℕ) := frobeniusRealGreenIntegral m j 0 l 0 l
  let C := normalizedUltrasphericalUpper m k * normalizedUltrasphericalLower m (k + 1) +
    normalizedUltrasphericalLower m k * normalizedUltrasphericalUpper m (k - 1)
  have hgreen : (G (m + 1) : ℂ) = (1 - C) * (G m : ℂ) := by
    dsimp only [G, l, C]
    rw [hl₀]
    exact frobeniusRealGreenIntegral_zero_ratio m k
  have hcoef : 2 * C =
      1 - (2 * (m : ℂ) - 1) * (2 * m + 1) / ((2 * (n : ℂ) - 1) * (2 * n + 3)) := by
    have h := normalizedUltraspherical_diagonal m k
    dsimp only at h
    have hkn : (k : ℂ) + m = n := by exact_mod_cast hkm
    rwa [hkn] at h
  have hder : deriv (fun t => spheroidalEigenvalue n m t) 0 = -G (m + 1) / G m :=
    (hasDerivAt_spheroidalEigenvalue_greenIntegral hmn 0).deriv
  have hGnz : G m ≠ 0 := (frobeniusRealGreenIntegral_pos m m 0 l).ne'
  rw [spheroidalEigenvalueCoeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, hder]
  apply Complex.ofReal_injective
  push_cast
  rw [hgreen, ← neg_mul, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hGnz)]
  linear_combination hcoef

/-- The eigenvalue of the degree `j` ultraspherical factor at zero deformation. -/
private def unperturbedEigenvalue (m j : ℕ) : ℝ := ((j : ℝ) + m) * ((j : ℝ) + m + 1)

/-- Zero perturbation gives the unperturbed eigenvalue. -/
private theorem spheroidalEigenvalue_add_zero (m j : ℕ) :
    spheroidalEigenvalue (m + j) m 0 = unperturbedEigenvalue m j := by
  rw [spheroidalEigenvalue_gamma_zero (Nat.le_add_right m j), unperturbedEigenvalue]
  push_cast
  ring

/-- Identify the normalized ultraspherical polynomial with the real Frobenius solution. -/
private theorem normalizedUltraspherical_eq_frobeniusReal (m j : ℕ) (x : ℝ) :
    normalizedUltraspherical m j x =
      (frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x : ℂ) := by
  have hl : shiftedEigenvalue m (unperturbedEigenvalue m j) = j * ((j : ℂ) + 2 * m + 1) := by
    simp only [shiftedEigenvalue, unperturbedEigenvalue]
    push_cast
    ring
  rw [normalizedUltraspherical, ← frobeniusSolution_zero_eq_normalized_ultraspherical, ← hl,
    ← ofReal_zero, frobeniusSolution_ofReal]

/-- Real coefficient raising the degree by one. -/
private abbrev ultraUpper (m j : ℕ) : ℝ := ((j : ℝ) + 2 * m + 1) / (2 * j + 2 * m + 1)
/-- Real coefficient lowering the degree by one. -/
private abbrev ultraLower (m j : ℕ) : ℝ := (j : ℝ) / (2 * j + 2 * m + 1)
/-- Coefficient raising the degree by two under multiplication by the square. -/
private abbrev ultraSecondUpper (m j : ℕ) : ℝ := ultraUpper m j * ultraUpper m (j + 1)
/-- Coefficient lowering the degree by two under multiplication by the square. -/
private abbrev ultraSecondLower (m j : ℕ) : ℝ := ultraLower m j * ultraLower m (j - 1)
/-- Diagonal coefficient under multiplication by the square. -/
private abbrev ultraSecondDiagonal (m j : ℕ) : ℝ :=
  ultraUpper m j * ultraLower m (j + 1) + ultraLower m j * ultraUpper m (j - 1)

/-- Multiplication by `x²` in the real ultraspherical basis. -/
private theorem sq_mul_frobeniusReal_zero (m j : ℕ) (x : ℝ) :
    let Y (j : ℕ) := frobeniusSolutionReal m 0 (unperturbedEigenvalue m j) x
    x ^ 2 * Y j = ultraSecondUpper m j * Y (j + 2) + ultraSecondDiagonal m j * Y j +
      ultraSecondLower m j * Y (j - 1 - 1) := by
  intro Y
  have h (i : ℕ) : x * Y i = ultraUpper m i * Y (i + 1) + ultraLower m i * Y (i - 1) := by
    apply Complex.ofReal_injective
    have he := mul_normalizedUltraspherical m i (x : ℂ)
    simp only [normalizedUltraspherical_eq_frobeniusReal, normalizedUltrasphericalUpper,
      normalizedUltrasphericalLower] at he
    push_cast
    exact he
  have hmid : ultraLower m j * ultraUpper m (j - 1) * Y (j - 1 + 1) =
      ultraLower m j * ultraUpper m (j - 1) * Y j := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [ultraLower]
    · rw [show j - 1 + 1 = j by omega]
  calc
    x ^ 2 * Y j = x * (x * Y j) := by ring
    _ = ultraUpper m j * (x * Y (j + 1)) + ultraLower m j * (x * Y (j - 1)) := by
      rw [h j]; ring
    _ = _ := by
      rw [h (j + 1), h (j - 1), Nat.add_sub_cancel]
      dsimp only [ultraSecondUpper, ultraSecondDiagonal, ultraSecondLower]
      linear_combination hmid

/-- Midpoint Wronskians vanish for spectral branches with the same parity. -/
private theorem spheroidal_midpoint_wronskian_zero (m j k : ℕ) (hj : j % 2 = k % 2) (t : ℝ) :
    let Y := frobeniusSolutionReal m
    let D := frobeniusSolutionRealDeriv m
    let l := spheroidalEigenvalue (m + k) m t
    let E := unperturbedEigenvalue m j
    Y 0 E 0 * D t l 0 - Y t l 0 * D 0 E 0 = 0 := by
  intro Y D l E
  have hq (i : ℕ) (s : ℝ) : let L := spheroidalEigenvalue (m + i) m s
      Y s L 0 * D s L 0 = 0 ∧ (D s L 0 = 0 ↔ Even i) := by
    intro L
    have h := spheroidalEigenvalue_spec (Nat.le_add_right m i) s
    rw [spheroidalSpectrum_eq_factorSpectrum] at h
    have hi : (factorSpectrum m s ∩ Iio L).encard = i := by
      simpa only [show m + i - m = i by omega] using h.2
    exact ⟨(mem_factorSpectrum_iff m s L).1 h.1,
      frobeniusRealDeriv_zero_eq_zero_iff_even m s i L h.1 hi⟩
  obtain ⟨hleft, hDleft⟩ := hq j 0
  obtain ⟨hright, hDright⟩ := hq k t
  rw [spheroidalEigenvalue_add_zero] at hleft hDleft
  change (D 0 E 0 = 0 ↔ Even j) at hDleft
  change (D t l 0 = 0 ↔ Even k) at hDright
  have hpar : Even j ↔ Even k := by rw [Nat.even_iff, Nat.even_iff, hj]
  by_cases hEven : Even j
  · rw [hDleft.2 hEven, hDright.2 (hpar.1 hEven), mul_zero, mul_zero, sub_zero]
  · have hY₁ : Y 0 E 0 = 0 := (mul_eq_zero.mp hleft).resolve_right (fun h => hEven (hDleft.1 h))
    have hY₂ : Y t l 0 = 0 := (mul_eq_zero.mp hright).resolve_right
      (fun h => hEven (hpar.2 (hDright.1 h)))
    rw [hY₁, hY₂, zero_mul, zero_mul, sub_zero]

/-- The weighted cross integral against the unperturbed degree `j` factor. -/
private def spheroidalCross (m k j : ℕ) (t : ℝ) : ℝ :=
  frobeniusRealGreenIntegral m m 0 (unperturbedEigenvalue m j) t
    (spheroidalEigenvalue (m + k) m t)

/-- Continuity of the spheroidal overlap in the perturbation parameter. -/
private theorem continuous_spheroidalCross (m k j : ℕ) : Continuous (spheroidalCross m k j) := by
  have hL : Continuous (spheroidalEigenvalue (m + k) m) := continuous_iff_continuousAt.2
    fun t => (analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) t).continuousAt
  exact (continuous_frobeniusRealGreenIntegral m m 0 (unperturbedEigenvalue m j)).comp
    (continuous_id.prodMk hL)

/-- Positivity of the diagonal overlap at zero. -/
private theorem spheroidalCross_diag_pos (m k : ℕ) : 0 < spheroidalCross m k k 0 := by
  rw [spheroidalCross, spheroidalEigenvalue_add_zero]
  exact frobeniusRealGreenIntegral_pos m m 0 _

/-- Different degrees have distinct unperturbed eigenvalues. -/
private theorem unperturbedEigenvalue_ne (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    unperturbedEigenvalue m j ≠ unperturbedEigenvalue m k := by
  have hs : StrictMono (unperturbedEigenvalue m) := by
    intro a b hab
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have ha' : 0 ≤ (a : ℝ) + m := by positivity
    unfold unperturbedEigenvalue
    nlinarith
  exact hs.injective.ne hjk

/-- Off-diagonal overlaps of equal parity vanish at zero. -/
private theorem spheroidalCross_offdiag_zero (m : ℕ) {j k : ℕ} (hjk : j ≠ k)
    (hp : j % 2 = k % 2) : spheroidalCross m k j 0 = 0 := by
  have h := frobeniusReal_green_identity_params m 0 (unperturbedEigenvalue m j) 0
    (spheroidalEigenvalue (m + k) m 0)
  rw [spheroidal_midpoint_wronskian_zero m j k hp 0, sub_self, zero_mul, add_zero,
    spheroidalEigenvalue_add_zero] at h
  rw [spheroidalCross, spheroidalEigenvalue_add_zero]
  exact (mul_eq_zero.mp h.symm).resolve_left
    (sub_ne_zero.mpr (unperturbedEigenvalue_ne m hjk.symm))

/-- Projected spheroidal equation in the ultraspherical basis of the same parity. -/
private theorem spheroidalCross_recurrence (m k j : ℕ) (hp : j % 2 = k % 2) (t : ℝ) :
    (spheroidalEigenvalue (m + k) m t - unperturbedEigenvalue m j +
      t * (1 - ultraSecondDiagonal m j)) * spheroidalCross m k j t =
    t * (ultraSecondUpper m j * spheroidalCross m k (j + 2) t +
      ultraSecondLower m j * spheroidalCross m k (j - 1 - 1) t) := by
  let E := unperturbedEigenvalue m
  let l := spheroidalEigenvalue (m + k) m t
  let w (x : ℝ) := (1 - x ^ 2) ^ m
  let Y (i : ℕ) := frobeniusSolutionReal m 0 (E i)
  let F := frobeniusSolutionReal m t l
  let G := spheroidalCross m k
  let K := frobeniusRealGreenIntegral m (m + 1) 0 (E j) t l
  have hI (i : ℕ) : IntervalIntegrable (fun x => w x * Y i x * F x) volume 0 1 := by
    have h1 : Continuous w := by dsimp only [w]; fun_prop
    have h2 {g L : ℝ} : ContinuousOn (frobeniusSolutionReal m g L) (uIcc (0 : ℝ) 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hb : |x - 1| < 5 / 3 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (hasDerivAt_frobeniusReal m g L hb).continuousAt.continuousWithinAt
    exact ((h1.continuousOn.mul h2).mul h2).intervalIntegrable
  have hpoint (x : ℝ) : (1 - x ^ 2) ^ (m + 1) * Y j x * F x =
      (1 - ultraSecondDiagonal m j) * (w x * Y j x * F x) -
        ultraSecondUpper m j * (w x * Y (j + 2) x * F x) -
        ultraSecondLower m j * (w x * Y (j - 1 - 1) x * F x) := by
    have h := sq_mul_frobeniusReal_zero m j x
    change x ^ 2 * Y j x = _ at h
    rw [pow_succ]
    dsimp only [w]
    linear_combination -(1 - x ^ 2) ^ m * F x * h
  have hK : K = (1 - ultraSecondDiagonal m j) * G j t -
      ultraSecondUpper m j * G (j + 2) t - ultraSecondLower m j * G (j - 1 - 1) t := by
    change (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (m + 1) * Y j x * F x) = _
    simp_rw [hpoint]
    have a := (hI j).const_mul (1 - ultraSecondDiagonal m j)
    have b := (hI (j + 2)).const_mul (ultraSecondUpper m j)
    have c := (hI (j - 1 - 1)).const_mul (ultraSecondLower m j)
    rw [intervalIntegral.integral_sub (a.sub b) c, intervalIntegral.integral_sub a b]
    simp only [intervalIntegral.integral_const_mul]
    rfl
  have hgreen := frobeniusReal_green_identity_params m 0 (E j) t l
  rw [spheroidal_midpoint_wronskian_zero m j k hp t, sub_zero] at hgreen
  change 0 = (l - E j) * G j t + t * K at hgreen
  rw [hK] at hgreen
  change (l - E j + t * (1 - ultraSecondDiagonal m j)) * G j t = _
  linear_combination -hgreen

/-- Overlap divided by the corresponding diagonal overlap. -/
private def spheroidalCrossRatio (m k j : ℕ) (t : ℝ) : ℝ :=
  spheroidalCross m k j t / spheroidalCross m k k t

/-- Continuity of the normalized overlap at zero. -/
private theorem continuousAt_spheroidalCrossRatio (m k j : ℕ) :
    ContinuousAt (spheroidalCrossRatio m k j) 0 :=
  (continuous_spheroidalCross m k j).continuousAt.div
    (continuous_spheroidalCross m k k).continuousAt (spheroidalCross_diag_pos m k).ne'

/-- The normalized diagonal overlap equals one near zero. -/
private theorem spheroidalCrossRatio_diag (m k : ℕ) :
    spheroidalCrossRatio m k k =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [(continuous_spheroidalCross m k k).continuousAt.eventually_ne
    (spheroidalCross_diag_pos m k).ne'] with t ht
  exact div_self ht

/-- Vanishing of the normalized off-diagonal overlap at zero for equal parity. -/
private theorem spheroidalCrossRatio_offdiag_zero (m : ℕ) {j k : ℕ} (hjk : j ≠ k)
    (hp : j % 2 = k % 2) : spheroidalCrossRatio m k j 0 = 0 := by
  rw [spheroidalCrossRatio, spheroidalCross_offdiag_zero m hjk hp, zero_div]

/-- Eigenvalue difference with the diagonal perturbation included. -/
private def spheroidalCrossGap (m k j : ℕ) (t : ℝ) : ℝ :=
  spheroidalEigenvalue (m + k) m t - unperturbedEigenvalue m j +
    t * (1 - ultraSecondDiagonal m j)

/-- Weighted contribution of the two neighboring normalized overlaps. -/
private def spheroidalCrossForcing (m k j : ℕ) (t : ℝ) : ℝ :=
  ultraSecondUpper m j * spheroidalCrossRatio m k (j + 2) t +
    ultraSecondLower m j * spheroidalCrossRatio m k (j - 1 - 1) t

/-- Recurrence for normalized overlaps in terms of the gap and neighboring modes. -/
private theorem spheroidalCrossRatio_recurrence (m k j : ℕ) (hp : j % 2 = k % 2) (t : ℝ) :
    spheroidalCrossGap m k j t * spheroidalCrossRatio m k j t =
      t * spheroidalCrossForcing m k j t := by
  calc
    _ = (spheroidalCrossGap m k j t * spheroidalCross m k j t) / spheroidalCross m k k t := by
      rw [spheroidalCrossRatio, mul_div_assoc]
    _ = _ := by
      rw [spheroidalCrossGap, spheroidalCross_recurrence m k j hp t]
      simp only [spheroidalCrossForcing, spheroidalCrossRatio, div_eq_mul_inv]
      ring

/-- Continuity of the neighboring contribution at zero. -/
private theorem continuousAt_spheroidalCrossForcing (m k j : ℕ) :
    ContinuousAt (spheroidalCrossForcing m k j) 0 :=
  ((continuousAt_spheroidalCrossRatio m k _).const_mul _).add
    ((continuousAt_spheroidalCrossRatio m k _).const_mul _)

/-- The initial gap is the difference of the unperturbed eigenvalues. -/
private theorem spheroidalCrossGap_zero (m k j : ℕ) :
    spheroidalCrossGap m k j 0 = unperturbedEigenvalue m k - unperturbedEigenvalue m j := by
  rw [spheroidalCrossGap, spheroidalEigenvalue_add_zero, zero_mul, add_zero]

/-- Derivative of the gap from the eigenvalue derivative. -/
private theorem hasDerivAt_spheroidalCrossGap (m k j : ℕ) :
    HasDerivAt (spheroidalCrossGap m k j)
      (deriv (spheroidalEigenvalue (m + k) m) 0 + (1 - ultraSecondDiagonal m j)) 0 := by
  have h := hasDerivAt_spheroidalEigenvalue_greenIntegral (Nat.le_add_right m k) 0
  have hL : HasDerivAt (spheroidalEigenvalue (m + k) m)
      (deriv (spheroidalEigenvalue (m + k) m) 0) 0 := h.congr_deriv h.deriv.symm
  have hlin : HasDerivAt (fun t : ℝ => t * (1 - ultraSecondDiagonal m j))
      (1 - ultraSecondDiagonal m j) 0 := by
    simpa only [one_mul, id] using ((hasDerivAt_id (0 : ℝ)).mul_const (1 - ultraSecondDiagonal m j))
  exact (hL.sub_const _).fun_add hlin

/-- An off-diagonal gap is nonzero at zero. -/
private theorem spheroidalCrossGap_zero_ne (m k j : ℕ) (hjk : j ≠ k) :
    spheroidalCrossGap m k j 0 ≠ 0 := by
  rw [spheroidalCrossGap_zero]
  exact sub_ne_zero.mpr (unperturbedEigenvalue_ne m hjk.symm)

/-- Solve the off-diagonal recurrence for the normalized overlap near zero. -/
private theorem spheroidalCrossRatio_eq_mul_near (m k j : ℕ) (hjk : j ≠ k)
    (hp : j % 2 = k % 2) : spheroidalCrossRatio m k j =ᶠ[𝓝 0]
      fun t => t * (spheroidalCrossForcing m k j t / spheroidalCrossGap m k j t) := by
  filter_upwards [(hasDerivAt_spheroidalCrossGap m k j).continuousAt.eventually_ne
    (spheroidalCrossGap_zero_ne m k j hjk)] with t ht
  have h := spheroidalCrossRatio_recurrence m k j hp t
  rw [← mul_div_assoc]
  apply (eq_div_iff ht).2
  rwa [mul_comm]

/-- Derivative of the normalized off-diagonal overlap at zero. -/
private theorem hasDerivAt_spheroidalCrossRatio_offdiag (m k j : ℕ) (hjk : j ≠ k)
    (hp : j % 2 = k % 2) : HasDerivAt (spheroidalCrossRatio m k j)
      (spheroidalCrossForcing m k j 0 / spheroidalCrossGap m k j 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hC := (continuousAt_spheroidalCrossForcing m k j).div
    (hasDerivAt_spheroidalCrossGap m k j).continuousAt (spheroidalCrossGap_zero_ne m k j hjk)
  apply (hC.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(spheroidalCrossRatio_eq_mul_near m k j hjk hp).filter_mono nhdsWithin_le_nhds,
     self_mem_nhdsWithin] with t ht hne
  have hne' : t ≠ 0 := hne
  rw [slope_def_field, sub_zero, spheroidalCrossRatio_offdiag_zero m hjk hp, sub_zero, ht]
  change spheroidalCrossForcing m k j t / spheroidalCrossGap m k j t =
    t * (spheroidalCrossForcing m k j t / spheroidalCrossGap m k j t) / t
  field_simp

/-- The downward two-step coefficient vanishes at degrees zero and one. -/
private theorem ultraSecondLower_eq_zero_of_lt_two (m j : ℕ) (hj : j < 2) :
    ultraSecondLower m j = 0 := by
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp [ultraLower]

/-- The diagonal forcing vanishes at zero. -/
private theorem spheroidalCrossForcing_diag_zero (m k : ℕ) :
    spheroidalCrossForcing m k k 0 = 0 := by
  rw [spheroidalCrossForcing, spheroidalCrossRatio_offdiag_zero m (by omega : k + 2 ≠ k)
    (by omega : (k + 2) % 2 = k % 2), mul_zero, zero_add]
  by_cases hk : 2 ≤ k
  · rw [spheroidalCrossRatio_offdiag_zero m (by omega : k - 1 - 1 ≠ k)
      (by omega : (k - 1 - 1) % 2 = k % 2), mul_zero]
  · rw [ultraSecondLower_eq_zero_of_lt_two m k (by omega), zero_mul]

/-- Initial forcing for the mode two degrees above the central mode. -/
private theorem spheroidalCrossForcing_upper_zero (m k : ℕ) :
    spheroidalCrossForcing m k (k + 2) 0 = ultraSecondLower m (k + 2) := by
  have h₀ := (spheroidalCrossRatio_diag m k).eq_of_nhds
  rw [spheroidalCrossForcing, spheroidalCrossRatio_offdiag_zero m (by omega : k + 2 + 2 ≠ k)
    (by omega : (k + 2 + 2) % 2 = k % 2),
    show k + 2 - 1 - 1 = k by omega, h₀, mul_zero, zero_add, mul_one]

/-- Initial forcing for the mode two degrees below the central mode. -/
private theorem spheroidalCrossForcing_lower_zero (m k : ℕ) (hk : 2 ≤ k) :
    spheroidalCrossForcing m k (k - 1 - 1) 0 = ultraSecondUpper m (k - 1 - 1) := by
  have h₀ := (spheroidalCrossRatio_diag m k).eq_of_nhds
  rw [spheroidalCrossForcing, show k - 1 - 1 + 2 = k by omega, h₀, mul_one]
  by_cases hk' : 4 ≤ k
  · rw [spheroidalCrossRatio_offdiag_zero m (by omega : k - 1 - 1 - 1 - 1 ≠ k)
      (by omega : (k - 1 - 1 - 1 - 1) % 2 = k % 2), mul_zero, add_zero]
  · rw [ultraSecondLower_eq_zero_of_lt_two m (k - 1 - 1) (by omega), zero_mul, add_zero]

/-- The eigenvalue's divided difference is the central row of the projected equation. -/
private theorem dslope_spheroidalEigenvalue_eq_near (m k : ℕ) :
    dslope (spheroidalEigenvalue (m + k) m) 0 =ᶠ[𝓝 0]
      fun t => -(1 - ultraSecondDiagonal m k) + spheroidalCrossForcing m k k t := by
  let l := spheroidalEigenvalue (m + k) m
  let F (t : ℝ) := -(1 - ultraSecondDiagonal m k) + spheroidalCrossForcing m k k t
  have hnear : dslope l 0 =ᶠ[𝓝[≠] 0] F := by
    filter_upwards [(spheroidalCrossRatio_diag m k).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hne
    have hne' : t ≠ 0 := hne
    have h := spheroidalCrossRatio_recurrence m k k rfl t
    rw [ht, mul_one, spheroidalCrossGap] at h
    rw [dslope_of_ne _ hne', slope_def_field, sub_zero]
    change (l t - l 0) / t = F t
    rw [show l 0 = unperturbedEigenvalue m k from spheroidalEigenvalue_add_zero m k]
    apply (div_eq_iff hne').2
    dsimp only [F]
    linear_combination h
  have hA := (analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0).dslope 0
  have hF : ContinuousAt F 0 := continuousAt_const.add (continuousAt_spheroidalCrossForcing m k k)
  have hF₀ : dslope l 0 0 = F 0 := tendsto_nhds_unique
    (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hnear.symm)
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hnear hF₀

/-- The first eigenvalue derivative at zero from the diagonal coefficient. -/
private theorem deriv_spheroidalEigenvalue_add_zero (m k : ℕ) :
    deriv (spheroidalEigenvalue (m + k) m) 0 = -(1 - ultraSecondDiagonal m k) := by
  have h := (dslope_spheroidalEigenvalue_eq_near m k).eq_of_nhds
  rwa [dslope_same, spheroidalCrossForcing_diag_zero, add_zero] at h

/-- The second coefficient is the sum of the two neighboring-mode contributions. -/
private theorem spheroidalEigenvalueCoeff_two_cross (m k : ℕ) :
    spheroidalEigenvalueCoeff (m + k) m 2 =
      ultraSecondUpper m k * ultraSecondLower m (k + 2) /
        (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2)) +
      (if 2 ≤ k then ultraSecondLower m k * ultraSecondUpper m (k - 1 - 1) /
        (unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 1 - 1)) else 0) := by
  let l := spheroidalEigenvalue (m + k) m
  have hA : AnalyticAt ℝ l 0 := analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0
  have h2 : spheroidalEigenvalueCoeff (m + k) m 2 = deriv (dslope l 0) 0 := by
    change iteratedDeriv 2 l 0 / (Nat.factorial 2 : ℝ) = _
    rw [← hA.two_smul_deriv_dslope_same, smul_eq_mul]
    norm_num
  rw [h2, (dslope_spheroidalEigenvalue_eq_near m k).deriv_eq]
  have hup := (hasDerivAt_spheroidalCrossRatio_offdiag m k (k + 2) (by omega) (by omega)).const_mul
    (ultraSecondUpper m k)
  rw [spheroidalCrossForcing_upper_zero, spheroidalCrossGap_zero] at hup
  by_cases hk : 2 ≤ k
  · have hlo := (hasDerivAt_spheroidalCrossRatio_offdiag m k (k - 1 - 1) (by omega)
      (by omega)).const_mul (ultraSecondLower m k)
    rw [spheroidalCrossForcing_lower_zero m k hk, spheroidalCrossGap_zero] at hlo
    have h := (hup.fun_add hlo).const_add (-(1 - ultraSecondDiagonal m k))
    simpa only [spheroidalCrossForcing, hk, ite_true, mul_div_assoc] using h.deriv
  · have hL : ultraSecondLower m k = 0 := ultraSecondLower_eq_zero_of_lt_two m k (by omega)
    have h := hup.const_add (-(1 - ultraSecondDiagonal m k))
    simpa only [spheroidalCrossForcing, hk, ite_false, add_zero, hL, zero_mul, mul_div_assoc]
      using h.deriv

/-- Explicit eigenvalue gap to the upper neighbor. -/
private theorem ultraspherical_mode_gap_upper (m k : ℕ) :
    unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2) = -2 * (2 * ((k : ℝ) + m) + 3) := by
  simp only [unperturbedEigenvalue, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Explicit eigenvalue gap to the lower neighbor. -/
private theorem ultraspherical_mode_gap_lower (m k : ℕ) (hk : 2 ≤ k) :
    unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 1 - 1) =
      2 * (2 * ((k : ℝ) + m) - 1) := by
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 1 ≤ k - 1 := by omega
  simp only [unperturbedEigenvalue, Nat.cast_sub hk₂, Nat.cast_sub hk₁, Nat.cast_one]
  ring

/-- Product of the two recurrence coefficients connecting the upper neighbor. -/
private theorem ultraspherical_mode_product_upper (m k : ℕ) :
    let n : ℝ := (k : ℝ) + m
    ultraSecondUpper m k * ultraSecondLower m (k + 2) =
      (n - m + 1) * (n - m + 2) * (n + m + 1) * (n + m + 2) /
        ((2 * n + 1) * (2 * n + 3) ^ 2 * (2 * n + 5)) := by
  dsimp only [ultraSecondUpper, ultraSecondLower, ultraUpper, ultraLower]
  simp only [show k + 2 - 1 = k + 1 by omega, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp (disch := positivity)
  ring

/-- Product of the two recurrence coefficients connecting the lower neighbor. -/
private theorem ultraspherical_mode_product_lower (m k : ℕ) (hk : 2 ≤ k) :
    let n : ℝ := (k : ℝ) + m
    ultraSecondLower m k * ultraSecondUpper m (k - 1 - 1) =
      (n - m - 1) * (n - m) * (n + m - 1) * (n + m) /
        ((2 * n - 3) * (2 * n - 1) ^ 2 * (2 * n + 1)) := by
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 1 ≤ k - 1 := by omega
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp only [ultraSecondUpper, ultraSecondLower, ultraUpper, ultraLower]
  simp only [show k - 1 - 1 + 1 = k - 1 by omega, Nat.cast_sub hk₂, Nat.cast_sub hk₁,
    Nat.cast_one]
  field_simp (disch := first | positivity | linarith)
  ring

/-- **`ℓ_4`** (DLMF 30.3.9, third equation):
`2ℓ_4 = (n-m-1)(n-m)(n+m-1)(n+m)/((2n-3)(2n-1)³(2n+1))
  - (n-m+1)(n-m+2)(n+m+1)(n+m+2)/((2n+1)(2n+3)³(2n+5))`. -/
@[dlmf 30.3.E9]
theorem spheroidalEigenvalueCoeff_two {n m : ℕ} (hmn : m ≤ n) :
    let a : ℝ := n
    let b : ℝ := m
    2 * spheroidalEigenvalueCoeff n m 2 =
      (a - b - 1) * (a - b) * (a + b - 1) * (a + b) /
          ((2 * a - 3) * (2 * a - 1) ^ 3 * (2 * a + 1)) -
        (a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2) /
          ((2 * a + 1) * (2 * a + 3) ^ 3 * (2 * a + 5)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨n - m, by omega⟩
  dsimp only
  rw [spheroidalEigenvalueCoeff_two_cross, ultraspherical_mode_gap_upper,
    ultraspherical_mode_product_upper]
  push_cast
  have hkm : (k : ℝ) + m = (m : ℝ) + k := add_comm _ _
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk, ultraspherical_mode_gap_lower m k hk,
      ultraspherical_mode_product_lower m k hk]
    rw [hkm]
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    field_simp (disch := first | positivity | linarith)
    ring
  · rw [ite_eq_right hk, add_zero, hkm]
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> push_cast <;>
      ring_nf <;> field_simp (disch := first | positivity | linarith) <;> ring

/-- The diagonal normalized overlap has zero derivative at zero. -/
private theorem hasDerivAt_spheroidalCrossRatio_diag (m k : ℕ) :
    HasDerivAt (spheroidalCrossRatio m k k) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (spheroidalCrossRatio_diag m k)

/-- Coefficients farther than two degrees from the central mode have no first-order contribution. -/
private theorem hasDerivAt_spheroidalCrossRatio_far (m k j : ℕ) (hp : j % 2 = k % 2)
    (hfar : k + 2 < j ∨ j + 2 < k) : HasDerivAt (spheroidalCrossRatio m k j) 0 0 := by
  have h := hasDerivAt_spheroidalCrossRatio_offdiag m k j (by omega) hp
  have hF : spheroidalCrossForcing m k j 0 = 0 := by
    rw [spheroidalCrossForcing, spheroidalCrossRatio_offdiag_zero m (by omega : j + 2 ≠ k)
      (by omega : (j + 2) % 2 = k % 2), mul_zero, zero_add]
    by_cases hj : 2 ≤ j
    · rw [spheroidalCrossRatio_offdiag_zero m (by omega : j - 1 - 1 ≠ k)
        (by omega : (j - 1 - 1) % 2 = k % 2), mul_zero]
    · rw [ultraSecondLower_eq_zero_of_lt_two m j (by omega), zero_mul]
  rwa [hF, zero_div] at h

/-- Derivative of the upper neighboring contribution at zero. -/
private theorem hasDerivAt_spheroidalCrossForcing_upper (m k : ℕ) :
    HasDerivAt (spheroidalCrossForcing m k (k + 2)) 0 0 := by
  have hu := (hasDerivAt_spheroidalCrossRatio_far m k (k + 2 + 2) (by omega) (by omega)).const_mul
    (ultraSecondUpper m (k + 2))
  have hl := (hasDerivAt_spheroidalCrossRatio_diag m k).const_mul (ultraSecondLower m (k + 2))
  have he : spheroidalCrossForcing m k (k + 2) = fun t =>
      ultraSecondUpper m (k + 2) * spheroidalCrossRatio m k (k + 2 + 2) t +
        ultraSecondLower m (k + 2) * spheroidalCrossRatio m k k t := by
    funext t
    simp only [spheroidalCrossForcing, show k + 2 - 1 - 1 = k by omega]
  rw [he]
  simpa only [mul_zero, add_zero] using hu.fun_add hl

/-- Derivative of the lower neighboring contribution at zero. -/
private theorem hasDerivAt_spheroidalCrossForcing_lower (m k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (spheroidalCrossForcing m k (k - 1 - 1)) 0 0 := by
  have hu := (hasDerivAt_spheroidalCrossRatio_diag m k).const_mul (ultraSecondUpper m (k - 1 - 1))
  by_cases hk' : 4 ≤ k
  · have hl := (hasDerivAt_spheroidalCrossRatio_far m k (k - 1 - 1 - 1 - 1) (by omega)
      (by omega)).const_mul (ultraSecondLower m (k - 1 - 1))
    have he : spheroidalCrossForcing m k (k - 1 - 1) = fun t =>
        ultraSecondUpper m (k - 1 - 1) * spheroidalCrossRatio m k k t +
          ultraSecondLower m (k - 1 - 1) * spheroidalCrossRatio m k (k - 1 - 1 - 1 - 1) t := by
      funext t
      simp only [spheroidalCrossForcing, show k - 1 - 1 + 2 = k by omega]
    rw [he]
    simpa only [mul_zero, add_zero] using hu.fun_add hl
  · have hL : ultraSecondLower m (k - 1 - 1) = 0 :=
      ultraSecondLower_eq_zero_of_lt_two m (k - 1 - 1) (by omega)
    have he : spheroidalCrossForcing m k (k - 1 - 1) = fun t =>
        ultraSecondUpper m (k - 1 - 1) * spheroidalCrossRatio m k k t := by
      funext t
      simp only [spheroidalCrossForcing, show k - 1 - 1 + 2 = k by omega, hL, zero_mul, add_zero]
    rw [he]
    simpa only [mul_zero] using hu

/-- Neighboring contribution divided by the corrected eigenvalue gap. -/
private def spheroidalCrossQuotient (m k j : ℕ) (t : ℝ) : ℝ :=
  spheroidalCrossForcing m k j t / spheroidalCrossGap m k j t

/-- Differentiate the quotient when the numerator has zero derivative. -/
private theorem hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero (m k j : ℕ) (hj : j ≠ k)
    (hF : HasDerivAt (spheroidalCrossForcing m k j) 0 0) :
    HasDerivAt (spheroidalCrossQuotient m k j)
      (spheroidalCrossForcing m k j 0 * (ultraSecondDiagonal m j - ultraSecondDiagonal m k) /
        (unperturbedEigenvalue m k - unperturbedEigenvalue m j) ^ 2) 0 := by
  refine (hF.fun_div (hasDerivAt_spheroidalCrossGap m k j)
    (spheroidalCrossGap_zero_ne m k j hj)).congr_deriv ?_
  rw [spheroidalCrossGap_zero, deriv_spheroidalEigenvalue_add_zero]
  congr 1
  ring

/-- Weighted neighboring quotients giving the second divided slope of the eigenvalue. -/
private def spheroidalSecondSlope (m k : ℕ) (t : ℝ) : ℝ :=
  ultraSecondUpper m k * spheroidalCrossQuotient m k (k + 2) t +
    if 2 ≤ k then ultraSecondLower m k * spheroidalCrossQuotient m k (k - 1 - 1) t else 0

/-- Both neighboring quotients contribute from degree two onwards. -/
private theorem spheroidalSecondSlope_eq_pos (m k : ℕ) (hk : 2 ≤ k) :
    spheroidalSecondSlope m k = fun t =>
      ultraSecondUpper m k * spheroidalCrossQuotient m k (k + 2) t +
        ultraSecondLower m k * spheroidalCrossQuotient m k (k - 1 - 1) t := by
  funext t
  simp only [spheroidalSecondSlope, ite_eq_left hk]

/-- Only the upper quotient contributes below degree two. -/
private theorem spheroidalSecondSlope_eq_neg (m k : ℕ) (hk : ¬2 ≤ k) :
    spheroidalSecondSlope m k = fun t =>
      ultraSecondUpper m k * spheroidalCrossQuotient m k (k + 2) t := by
  funext t
  simp only [spheroidalSecondSlope, ite_eq_right hk, add_zero]

/-- Identify the second divided slope of the eigenvalue near zero. -/
private theorem dslope_dslope_spheroidalEigenvalue_eq_near (m k : ℕ) :
    dslope (dslope (spheroidalEigenvalue (m + k) m) 0) 0 =ᶠ[𝓝 0] spheroidalSecondSlope m k := by
  let l := spheroidalEigenvalue (m + k) m
  let F := dslope l 0
  let S := spheroidalSecondSlope m k
  have hF := dslope_spheroidalEigenvalue_eq_near m k
  have hconst := hF.eq_of_nhds
  rw [spheroidalCrossForcing_diag_zero, add_zero] at hconst
  have hU := spheroidalCrossRatio_eq_mul_near m k (k + 2) (by omega) (by omega)
  have hL : (fun t => ultraSecondLower m k * spheroidalCrossRatio m k (k - 1 - 1) t) =ᶠ[𝓝 0]
      fun t => t * (if 2 ≤ k then ultraSecondLower m k *
        spheroidalCrossQuotient m k (k - 1 - 1) t else 0) := by
    by_cases hk : 2 ≤ k
    · filter_upwards [spheroidalCrossRatio_eq_mul_near m k (k - 1 - 1) (by omega) (by omega)]
        with t ht
      rw [ite_eq_left hk, ht, spheroidalCrossQuotient]
      ring
    · simp [hk, ultraSecondLower_eq_zero_of_lt_two m k (by omega : k < 2)]
  have hnear : dslope F 0 =ᶠ[𝓝[≠] 0] S := by
    filter_upwards [hF.filter_mono nhdsWithin_le_nhds, hU.filter_mono nhdsWithin_le_nhds,
      hL.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hUt hLt hne
    have hne' : t ≠ 0 := hne
    rw [dslope_of_ne _ hne', slope_def_field, sub_zero]
    change (F t - F 0) / t = S t
    apply (div_eq_iff hne').2
    change F t = _ at ht
    rw [ht, show F 0 = _ from hconst]
    simp only [spheroidalCrossForcing]
    rw [hUt]
    change ultraSecondLower m k * spheroidalCrossRatio m k (k - 1 - 1) t = _ at hLt
    rw [hLt]
    dsimp only [S, spheroidalSecondSlope, spheroidalCrossQuotient]
    ring
  have hA : AnalyticAt ℝ l 0 := analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0
  have hAF : AnalyticAt ℝ (dslope F 0) 0 := (hA.dslope 0).dslope 0
  have hDS : ContinuousAt S 0 := by
    have hu := ((hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k + 2) (by omega)
      (hasDerivAt_spheroidalCrossForcing_upper m k)).const_mul (ultraSecondUpper m k)).continuousAt
    by_cases hk : 2 ≤ k
    · have hl := ((hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k - 1 - 1)
        (by omega) (hasDerivAt_spheroidalCrossForcing_lower m k hk)).const_mul
        (ultraSecondLower m k)).continuousAt
      change ContinuousAt (spheroidalSecondSlope m k) 0
      rw [spheroidalSecondSlope_eq_pos m k hk]
      exact hu.add hl
    · change ContinuousAt (spheroidalSecondSlope m k) 0
      rw [spheroidalSecondSlope_eq_neg m k hk]
      exact hu
  have hzero : dslope F 0 0 = S 0 := tendsto_nhds_unique
    (hAF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hDS.tendsto.mono_left nhdsWithin_le_nhds).congr' hnear.symm)
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hnear hzero

/-- The third coefficient is the change of the two neighboring-mode gap denominators. -/
private theorem spheroidalEigenvalueCoeff_three_cross (m k : ℕ) :
    spheroidalEigenvalueCoeff (m + k) m 3 =
      ultraSecondUpper m k * ultraSecondLower m (k + 2) *
          (ultraSecondDiagonal m (k + 2) - ultraSecondDiagonal m k) /
        (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2)) ^ 2 +
      (if 2 ≤ k then ultraSecondLower m k * ultraSecondUpper m (k - 1 - 1) *
        (ultraSecondDiagonal m (k - 1 - 1) - ultraSecondDiagonal m k) /
          (unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 1 - 1)) ^ 2 else 0) := by
  let l := spheroidalEigenvalue (m + k) m
  have hA : AnalyticAt ℝ l 0 := analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0
  have h3 : spheroidalEigenvalueCoeff (m + k) m 3 = deriv (dslope (dslope l 0) 0) 0 := by
    change iteratedDeriv 3 l 0 / (Nat.factorial 3 : ℝ) = _
    have h := hA.succ_smul_iteratedDeriv_dslope_same 2
    simp only [show 2 + 1 = 3 by decide, nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [← h, ← (hA.dslope 0).two_smul_deriv_dslope_same, smul_eq_mul]
    norm_num
    ring
  rw [h3, (dslope_dslope_spheroidalEigenvalue_eq_near m k).deriv_eq]
  have hu := (hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k + 2) (by omega)
      (hasDerivAt_spheroidalCrossForcing_upper m k)).const_mul (ultraSecondUpper m k)
  rw [spheroidalCrossForcing_upper_zero] at hu
  by_cases hk : 2 ≤ k
  · have hl := (hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k - 1 - 1) (by omega)
        (hasDerivAt_spheroidalCrossForcing_lower m k hk)).const_mul (ultraSecondLower m k)
    rw [spheroidalCrossForcing_lower_zero m k hk] at hl
    rw [spheroidalSecondSlope_eq_pos m k hk, ite_eq_left hk]
    simpa only [mul_div_assoc, mul_assoc] using (hu.fun_add hl).deriv
  · rw [spheroidalSecondSlope_eq_neg m k hk, ite_eq_right hk, add_zero]
    simpa only [mul_div_assoc, mul_assoc] using hu.deriv

/-- Real formula for the diagonal coefficient of multiplication by the square. -/
private theorem ultraSecondDiagonal_real (m k : ℕ) :
    2 * ultraSecondDiagonal m k =
      1 - (2 * (m : ℝ) - 1) * (2 * m + 1) / ((2 * ((k : ℝ) + m) - 1) * (2 * (k + m) + 3)) := by
  apply Complex.ofReal_injective
  push_cast
  have h := normalizedUltraspherical_diagonal m k
  dsimp only [normalizedUltrasphericalUpper, normalizedUltrasphericalLower] at h
  norm_num only [Nat.cast_add, Nat.cast_one] at h ⊢
  exact h

/-- Difference of diagonal coefficients for the upper neighbor. -/
private theorem ultraSecondDiagonal_sub_upper (m k : ℕ) :
    let n : ℝ := (k : ℝ) + m
    ultraSecondDiagonal m (k + 2) - ultraSecondDiagonal m k =
      4 * (4 * (m : ℝ) ^ 2 - 1) / ((2 * n - 1) * (2 * n + 3) * (2 * n + 7)) := by
  have he (j : ℕ) : ultraSecondDiagonal m j =
      (1 - (2 * (m : ℝ) - 1) * (2 * m + 1) /
        ((2 * ((j : ℝ) + m) - 1) * (2 * ((j : ℝ) + m) + 3))) / 2 := by
    linarith [ultraSecondDiagonal_real m j]
  rw [he, he]
  push_cast
  have hn : 2 * ((k : ℝ) + m) - 1 ≠ 0 := by
    exact_mod_cast (show 2 * ((k : ℤ) + m) - 1 ≠ 0 by omega)
  field_simp (disch := first | positivity | linarith)
  ring

/-- Difference of diagonal coefficients for the lower neighbor. -/
private theorem ultraSecondDiagonal_sub_lower (m k : ℕ) (hk : 2 ≤ k) :
    let n : ℝ := (k : ℝ) + m
    ultraSecondDiagonal m (k - 1 - 1) - ultraSecondDiagonal m k =
      -4 * (4 * (m : ℝ) ^ 2 - 1) / ((2 * n - 5) * (2 * n - 1) * (2 * n + 3)) := by
  have h := ultraSecondDiagonal_sub_upper m (k - 1 - 1)
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 1 ≤ k - 1 := by omega
  simp only [show k - 1 - 1 + 2 = k by omega, Nat.cast_sub hk₂, Nat.cast_sub hk₁, Nat.cast_one] at h
  rw [← neg_sub, h]
  ring

/-- **`ℓ_6`** (DLMF 30.3.10). -/
@[dlmf 30.3.E10]
theorem spheroidalEigenvalueCoeff_three {n m : ℕ} (hmn : m ≤ n) :
    let a : ℝ := n
    let b : ℝ := m
    spheroidalEigenvalueCoeff n m 3 = (4 * b ^ 2 - 1) *
      ((a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2) /
          ((2 * a - 1) * (2 * a + 1) * (2 * a + 3) ^ 5 * (2 * a + 5) * (2 * a + 7)) -
        (a - b - 1) * (a - b) * (a + b - 1) * (a + b) /
          ((2 * a - 5) * (2 * a - 3) * (2 * a - 1) ^ 5 * (2 * a + 1) * (2 * a + 3))) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨n - m, by omega⟩
  dsimp only
  rw [spheroidalEigenvalueCoeff_three_cross, ultraspherical_mode_gap_upper,
    ultraspherical_mode_product_upper, ultraSecondDiagonal_sub_upper]
  push_cast
  have hkm : (k : ℝ) + m = (m : ℝ) + k := add_comm _ _
  have h₁ : 2 * ((k : ℝ) + m) - 1 ≠ 0 := by
    exact_mod_cast (show 2 * ((k : ℤ) + m) - 1 ≠ 0 by omega)
  have h₃ : 2 * ((k : ℝ) + m) - 3 ≠ 0 := by
    exact_mod_cast (show 2 * ((k : ℤ) + m) - 3 ≠ 0 by omega)
  have h₅ : 2 * ((k : ℝ) + m) - 5 ≠ 0 := by
    exact_mod_cast (show 2 * ((k : ℤ) + m) - 5 ≠ 0 by omega)
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk, ultraspherical_mode_gap_lower m k hk,
      ultraspherical_mode_product_lower m k hk, ultraSecondDiagonal_sub_lower m k hk, hkm]
    rw [hkm] at h₁ h₃ h₅
    field_simp (disch := first | positivity | assumption)
    ring
  · rw [ite_eq_right hk, add_zero, hkm]
    have hk' : (k : ℝ) = 0 ∨ (k : ℝ) = 1 := by
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp
    rw [hkm] at h₁ h₃ h₅
    have hzero : ((m : ℝ) + k - m - 1) * ((m : ℝ) + k - m) = 0 := by
      rw [show (m : ℝ) + k - m = k by ring]
      rcases hk' with hk' | hk' <;> rw [hk'] <;> norm_num
    rw [hzero, zero_mul, zero_mul, zero_div, sub_zero]
    field_simp (disch := first | positivity | assumption)
    ring

/-- Centered divided differences preserve affine combinations of differentiable functions. -/
private theorem dslope_affineCombination {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (a b c : ℝ) :
    dslope (fun t => c + (a * f t + b * g t)) 0 =
      fun t => a * dslope f 0 t + b * dslope g 0 t := by
  funext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [dslope_same]
    exact ((hf.hasDerivAt.const_mul a).fun_add (hg.hasDerivAt.const_mul b)).const_add c |>.deriv
  · simp only [dslope_of_ne _ ht, slope_def_field, sub_zero, div_eq_mul_inv]
    ring

/-- Derivative of the divided slope of the corrected gap. -/
private theorem hasDerivAt_dslope_spheroidalCrossGap (m k j : ℕ) :
    HasDerivAt (dslope (spheroidalCrossGap m k j) 0)
      (spheroidalEigenvalueCoeff (m + k) m 2) 0 := by
  let l := spheroidalEigenvalue (m + k) m
  have hA : AnalyticAt ℝ l 0 := analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0
  have hD : HasDerivAt (dslope l 0) (spheroidalEigenvalueCoeff (m + k) m 2) 0 := by
    have hd : DifferentiableAt ℝ (dslope l 0) 0 := (hA.dslope 0).differentiableAt
    refine hd.hasDerivAt.congr_deriv ?_
    change deriv (dslope l 0) 0 = iteratedDeriv 2 l 0 / (Nat.factorial 2 : ℝ)
    rw [← hA.two_smul_deriv_dslope_same, smul_eq_mul]
    norm_num
  have he : dslope (spheroidalCrossGap m k j) 0 =
      fun t => dslope l 0 t + (1 - ultraSecondDiagonal m j) := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [dslope_same, dslope_same, (hasDerivAt_spheroidalCrossGap m k j).deriv]
    · simp only [dslope_of_ne _ ht, slope_def_field, sub_zero, spheroidalCrossGap, zero_mul,
        add_zero]
      change _ / t = _ / t + _
      field_simp
      ring
  rw [he]
  exact hD.add_const _

/-- Local expression for the divided slope of a normalized overlap. -/
private theorem dslope_spheroidalCrossRatio_eq_near (m k j : ℕ) (hjk : j ≠ k)
    (hp : j % 2 = k % 2) : dslope (spheroidalCrossRatio m k j) 0 =ᶠ[𝓝 0]
      spheroidalCrossQuotient m k j := by
  filter_upwards [spheroidalCrossRatio_eq_mul_near m k j hjk hp] with t ht
  rcases eq_or_ne t 0 with rfl | ht₀
  · rw [dslope_same, (hasDerivAt_spheroidalCrossRatio_offdiag m k j hjk hp).deriv]
    rfl
  · rw [dslope_of_ne _ ht₀, slope_def_field, sub_zero, spheroidalCrossRatio_offdiag_zero m hjk hp,
      sub_zero, ht, spheroidalCrossQuotient, mul_div_cancel_left₀ _ ht₀]

/-- Differentiate the quotient when its numerator vanishes at zero. -/
private theorem hasDerivAt_spheroidalCrossQuotient_of_forcing_zero (m k j : ℕ) (hj : j ≠ k)
    {d : ℝ} (hF : HasDerivAt (spheroidalCrossForcing m k j) d 0)
    (hF₀ : spheroidalCrossForcing m k j 0 = 0) :
    HasDerivAt (spheroidalCrossQuotient m k j)
      (d / (unperturbedEigenvalue m k - unperturbedEigenvalue m j)) 0 := by
  have hn := spheroidalCrossGap_zero_ne m k j hj
  refine (hF.fun_div (hasDerivAt_spheroidalCrossGap m k j) hn).congr_deriv ?_
  rw [← spheroidalCrossGap_zero, hF₀, zero_mul, sub_zero, pow_two]
  field_simp

/-- Derivative of a divided forcing slope from a normalized overlap identity. -/
private theorem hasDerivAt_dslope_crossForcing_of_eq_add_crossRatio (m k j i : ℕ)
    {a b d : ℝ} (hi : i ≠ k) (hp : i % 2 = k % 2)
    (hnear : spheroidalCrossForcing m k j =ᶠ[𝓝 0]
      fun t => a + b * spheroidalCrossRatio m k i t)
    (hD : HasDerivAt (spheroidalCrossQuotient m k i) d 0) :
    HasDerivAt (dslope (spheroidalCrossForcing m k j) 0) (b * d) 0 := by
  have h := dslope_affineCombination
    (hasDerivAt_spheroidalCrossRatio_offdiag m k i hi hp).differentiableAt
    (differentiableAt_const (0 : ℝ)) b 0 a
  simp only [mul_zero, add_zero, zero_mul] at h
  have he := hnear.dslope.trans (EventuallyEq.of_eq h)
  have hh := (dslope_spheroidalCrossRatio_eq_near m k i hi hp).mono fun t ht =>
    congrArg (b * ·) ht
  exact (hD.const_mul b).congr_of_eventuallyEq (he.trans hh)

/-- Derivative of the divided slope of the upper forcing. -/
private theorem hasDerivAt_dslope_crossForcing_upper (m k : ℕ) :
    HasDerivAt (dslope (spheroidalCrossForcing m k (k + 2)) 0)
      (ultraSecondUpper m (k + 2) * (ultraSecondLower m (k + 4) *
        (ultraSecondLower m (k + 2) /
          (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2))) /
            (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 4)))) 0 := by
  have h₂ := hasDerivAt_spheroidalCrossRatio_offdiag m k (k + 2) (by omega) (by omega)
  rw [spheroidalCrossForcing_upper_zero, spheroidalCrossGap_zero] at h₂
  have h₆ := hasDerivAt_spheroidalCrossRatio_far m k (k + 4 + 2) (by omega) (by omega)
  have hj : k + 4 - 1 - 1 = k + 2 := by omega
  have hF : HasDerivAt (spheroidalCrossForcing m k (k + 4))
      (ultraSecondLower m (k + 4) * (ultraSecondLower m (k + 2) /
        (unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 2)))) 0 := by
    change HasDerivAt (fun t => ultraSecondUpper m (k + 4) *
      spheroidalCrossRatio m k (k + 4 + 2) t +
        ultraSecondLower m (k + 4) * spheroidalCrossRatio m k (k + 4 - 1 - 1) t) _ 0
    simp only [hj]
    simpa only [mul_zero, zero_add] using
      ((h₆.const_mul (ultraSecondUpper m (k + 4))).fun_add
        (h₂.const_mul (ultraSecondLower m (k + 4))))
  have hF₀ : spheroidalCrossForcing m k (k + 4) 0 = 0 := by
    rw [spheroidalCrossForcing, hj,
      spheroidalCrossRatio_offdiag_zero m (by omega : k + 4 + 2 ≠ k) (by omega),
      spheroidalCrossRatio_offdiag_zero m (by omega : k + 2 ≠ k) (by omega), mul_zero, mul_zero,
      add_zero]
  refine hasDerivAt_dslope_crossForcing_of_eq_add_crossRatio m k (k + 2) (k + 4)
    (a := ultraSecondLower m (k + 2))
    (by omega) (by omega) ?_
    (hasDerivAt_spheroidalCrossQuotient_of_forcing_zero m k (k + 4) (by omega) hF hF₀)
  filter_upwards [spheroidalCrossRatio_diag m k] with t ht
  rw [spheroidalCrossForcing, show k + 2 - 1 - 1 = k by omega, ht, mul_one,
    show k + 2 + 2 = k + 4 by omega, add_comm]

/-- Derivative of the divided slope of the lower forcing. -/
private theorem hasDerivAt_dslope_crossForcing_lower (m k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (dslope (spheroidalCrossForcing m k (k - 1 - 1)) 0)
      (if 4 ≤ k then ultraSecondLower m (k - 1 - 1) * (ultraSecondUpper m (k - 2 - 2) *
        (ultraSecondUpper m (k - 1 - 1) /
          (unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 1 - 1))) /
            (unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 2 - 2))) else 0) 0 := by
  let j := k - 1 - 1
  let i := k - 2 - 2
  by_cases hk' : 4 ≤ k
  · have h₂ := hasDerivAt_spheroidalCrossRatio_offdiag m k j (by dsimp only [j]; omega)
      (by dsimp only [j]; omega)
    change HasDerivAt (spheroidalCrossRatio m k (k - 1 - 1)) _ 0 at h₂
    rw [spheroidalCrossForcing_lower_zero m k hk, spheroidalCrossGap_zero] at h₂
    have hij : i + 2 = j := by dsimp only [i, j]; omega
    have hii : j - 1 - 1 = i := by dsimp only [i, j]; omega
    have hF : HasDerivAt (spheroidalCrossForcing m k i)
        (ultraSecondUpper m i * (ultraSecondUpper m j /
          (unperturbedEigenvalue m k - unperturbedEigenvalue m j))) 0 := by
      change HasDerivAt (fun t => ultraSecondUpper m i * spheroidalCrossRatio m k (i + 2) t +
        ultraSecondLower m i * spheroidalCrossRatio m k (i - 1 - 1) t) _ 0
      rw [hij]
      by_cases hk'' : 6 ≤ k
      · have h₆ := hasDerivAt_spheroidalCrossRatio_far m k (i - 1 - 1)
          (by dsimp only [i]; omega) (by dsimp only [i]; omega)
        simpa only [mul_zero, add_zero] using
          ((h₂.const_mul (ultraSecondUpper m i)).fun_add (h₆.const_mul (ultraSecondLower m i)))
      · rw [ultraSecondLower_eq_zero_of_lt_two m i (by dsimp only [i]; omega)]
        simpa only [zero_mul, add_zero] using h₂.const_mul (ultraSecondUpper m i)
    have hF₀ : spheroidalCrossForcing m k i 0 = 0 := by
      rw [spheroidalCrossForcing, hij, spheroidalCrossRatio_offdiag_zero m
        (by dsimp only [j]; omega : j ≠ k) (by dsimp only [j]; omega), mul_zero, zero_add]
      by_cases hk'' : 6 ≤ k
      · rw [spheroidalCrossRatio_offdiag_zero m (by dsimp only [i]; omega : i - 1 - 1 ≠ k)
          (by dsimp only [i]; omega), mul_zero]
      · rw [ultraSecondLower_eq_zero_of_lt_two m i (by dsimp only [i]; omega), zero_mul]
    rw [ite_eq_left hk']
    refine hasDerivAt_dslope_crossForcing_of_eq_add_crossRatio m k j i
      (a := ultraSecondUpper m j)
      (by dsimp only [i]; omega) (by dsimp only [i]; omega) ?_
      (hasDerivAt_spheroidalCrossQuotient_of_forcing_zero m k i (by dsimp only [i]; omega) hF hF₀)
    filter_upwards [spheroidalCrossRatio_diag m k] with t ht
    rw [spheroidalCrossForcing, show j + 2 = k by dsimp only [j]; omega, hii, ht, mul_one]
  · rw [ite_eq_right hk']
    have he : spheroidalCrossForcing m k j =ᶠ[𝓝 0] fun _ => ultraSecondUpper m j := by
      filter_upwards [spheroidalCrossRatio_diag m k] with t ht
      rw [spheroidalCrossForcing, show j + 2 = k by dsimp only [j]; omega, ht, mul_one,
        ultraSecondLower_eq_zero_of_lt_two m j (by dsimp only [j]; omega), zero_mul, add_zero]
    have he' : dslope (spheroidalCrossForcing m k j) 0 =ᶠ[𝓝 0] fun _ => 0 := by
      have hh := he.dslope
      have h₀ : dslope (fun _ : ℝ => ultraSecondUpper m j) 0 = fun _ => 0 := by
        funext t
        rcases eq_or_ne t 0 with rfl | ht
        · simp only [dslope_same, deriv_const]
        · simp only [dslope_of_ne _ ht, slope_def_field, sub_self, zero_div]
      rwa [h₀] at hh
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he'

/-- The central derivative of the neighboring-mode divided difference. -/
private theorem hasDerivAt_dslope_spheroidalCrossQuotient (m k j : ℕ) (hj : j ≠ k) {d : ℝ}
    (hF : HasDerivAt (spheroidalCrossForcing m k j) 0 0)
    (hDF : HasDerivAt (dslope (spheroidalCrossForcing m k j) 0) d 0) :
    let Δ := unperturbedEigenvalue m k - unperturbedEigenvalue m j
    let f₀ := spheroidalCrossForcing m k j 0
    HasDerivAt (dslope (spheroidalCrossQuotient m k j) 0)
      (d / Δ - f₀ * spheroidalEigenvalueCoeff (m + k) m 2 / Δ ^ 2 +
        f₀ * (ultraSecondDiagonal m j - ultraSecondDiagonal m k) ^ 2 / Δ ^ 3) 0 := by
  intro Δ f₀
  have hratio {f g : ℝ → ℝ} {e v : ℝ} (hf : HasDerivAt f 0 0) (hg : HasDerivAt g v 0)
      (hdf : HasDerivAt (dslope f 0) d 0) (hdg : HasDerivAt (dslope g 0) e 0)
      (hn : g 0 ≠ 0) :
      HasDerivAt (dslope (fun t => f t / g t) 0)
        (d / g 0 - f 0 * e / g 0 ^ 2 + f 0 * v ^ 2 / g 0 ^ 3) 0 := by
    let q (t : ℝ) := f t / g t
    let H (t : ℝ) := (dslope f 0 t - q 0 * dslope g 0 t) / g t
    have hq : DifferentiableAt ℝ q 0 := (hf.fun_div hg hn).differentiableAt
    have hgN := hg.continuousAt.eventually_ne hn
    have hfq : q * g =ᶠ[𝓝 0] f := by
      filter_upwards [hgN] with t ht
      exact div_mul_cancel₀ _ ht
    have he : dslope q 0 =ᶠ[𝓝 0] H := by
      filter_upwards [hfq.dslope, hgN] with t ht ht₀
      rw [TauCeti.dslope_mul hq hg.differentiableAt] at ht
      apply (eq_div_iff ht₀).2
      linear_combination ht
    have hd := (hdf.fun_sub (hdg.const_mul (q 0))).fun_div hg hn
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq he
    rw [dslope_same, dslope_same, hf.deriv, hg.deriv]
    dsimp only [q]
    field_simp
    ring
  have hG := hasDerivAt_spheroidalCrossGap m k j
  have hG' := hG.congr_deriv (show deriv (spheroidalEigenvalue (m + k) m) 0 +
      (1 - ultraSecondDiagonal m j) = ultraSecondDiagonal m k - ultraSecondDiagonal m j by
    rw [deriv_spheroidalEigenvalue_add_zero]; ring)
  have h := hratio hF hG' hDF (hasDerivAt_dslope_spheroidalCrossGap m k j)
    (spheroidalCrossGap_zero_ne m k j hj)
  rw [spheroidalCrossGap_zero] at h
  refine h.congr_deriv ?_
  rw [show (ultraSecondDiagonal m k - ultraSecondDiagonal m j) ^ 2 =
    (ultraSecondDiagonal m j - ultraSecondDiagonal m k) ^ 2 by ring]

/-- Factor the fourth-order contribution from a neighboring mode. -/
private theorem fourthNeighborTerm_factor (c b u l d e Δ Γ : ℝ) :
    c * (u * (l * (b / Δ) / Γ) / Δ - b * e / Δ ^ 2 + b * d ^ 2 / Δ ^ 3) =
      c * b * (u * l / (Δ ^ 2 * Γ) - e / Δ ^ 2 + d ^ 2 / Δ ^ 3) := by
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-- Factor the fourth-order contribution when the first summand vanishes. -/
private theorem fourthNeighborTerm_factor_zero (c b d e Δ : ℝ) :
    c * (0 - b * e / Δ ^ 2 + b * d ^ 2 / Δ ^ 3) =
      c * b * (0 - e / Δ ^ 2 + d ^ 2 / Δ ^ 3) := by
  simpa only [zero_mul, zero_div] using fourthNeighborTerm_factor c b 0 0 d e Δ 1

/-- Express the fourth eigenvalue coefficient in terms of the overlap recurrence. -/
private theorem spheroidalEigenvalueCoeff_four_cross (m k : ℕ) :
    let E := unperturbedEigenvalue m
    let U := ultraSecondUpper m
    let L := ultraSecondLower m
    let D := ultraSecondDiagonal m
    let e₂ := spheroidalEigenvalueCoeff (m + k) m 2
    let Δu := E k - E (k + 2)
    let Δl := E k - E (k - 1 - 1)
    spheroidalEigenvalueCoeff (m + k) m 4 =
      U k * L (k + 2) * (U (k + 2) * L (k + 4) / (Δu ^ 2 * (E k - E (k + 4))) -
        e₂ / Δu ^ 2 + (D (k + 2) - D k) ^ 2 / Δu ^ 3) +
      (if 2 ≤ k then L k * U (k - 1 - 1) *
        ((if 4 ≤ k then L (k - 1 - 1) * U (k - 2 - 2) / (Δl ^ 2 * (E k - E (k - 2 - 2)))
          else 0) - e₂ / Δl ^ 2 + (D (k - 1 - 1) - D k) ^ 2 / Δl ^ 3) else 0) := by
  intro E U L D e₂ Δu Δl
  let l := spheroidalEigenvalue (m + k) m
  let l₁ := dslope l 0
  let l₂ := dslope l₁ 0
  have hA : AnalyticAt ℝ l 0 := analyticAt_spheroidalEigenvalue (Nat.le_add_right m k) 0
  have hA₁ : AnalyticAt ℝ l₁ 0 := hA.dslope 0
  have hA₂ : AnalyticAt ℝ l₂ 0 := hA₁.dslope 0
  have hCoeff : spheroidalEigenvalueCoeff (m + k) m 4 = deriv (dslope l₂ 0) 0 := by
    change iteratedDeriv 4 l 0 / (Nat.factorial 4 : ℝ) = _
    have h₄ := hA.succ_smul_iteratedDeriv_dslope_same 3
    have h₃ := hA₁.succ_smul_iteratedDeriv_dslope_same 2
    norm_num only [nsmul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat] at h₄ h₃
    rw [← h₄, ← h₃, ← hA₂.two_smul_deriv_dslope_same, smul_eq_mul]
    norm_num
    ring
  have hS : l₂ =ᶠ[𝓝 0] spheroidalSecondSlope m k := dslope_dslope_spheroidalEigenvalue_eq_near m k
  rw [hCoeff, hS.dslope.deriv_eq]
  let Q := spheroidalCrossQuotient m k
  have hu := hasDerivAt_dslope_spheroidalCrossQuotient m k (k + 2) (by omega)
    (hasDerivAt_spheroidalCrossForcing_upper m k) (hasDerivAt_dslope_crossForcing_upper m k)
  dsimp only at hu
  rw [spheroidalCrossForcing_upper_zero] at hu
  have hu' := hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k + 2) (by omega)
    (hasDerivAt_spheroidalCrossForcing_upper m k)
  by_cases hk : 2 ≤ k
  · have hl := hasDerivAt_dslope_spheroidalCrossQuotient m k (k - 1 - 1) (by omega)
      (hasDerivAt_spheroidalCrossForcing_lower m k hk) (hasDerivAt_dslope_crossForcing_lower m k hk)
    dsimp only at hl
    rw [spheroidalCrossForcing_lower_zero m k hk] at hl
    have hl' := hasDerivAt_spheroidalCrossQuotient_of_forcing_deriv_zero m k (k - 1 - 1)
      (by omega) (hasDerivAt_spheroidalCrossForcing_lower m k hk)
    rw [spheroidalSecondSlope_eq_pos m k hk]
    have hs : (fun t => U k * Q (k + 2) t + L k * Q (k - 1 - 1) t) =
        (fun t => 0 + (U k * Q (k + 2) t + L k * Q (k - 1 - 1) t)) := by
      funext t; simp only [zero_add]
    rw [hs, dslope_affineCombination hu'.differentiableAt hl'.differentiableAt (U k) (L k) 0,
      ite_eq_left hk]
    rw [((hu.const_mul (U k)).fun_add (hl.const_mul (L k))).deriv]
    by_cases h4 : 4 ≤ k <;> simp only [h4, ite_true, ite_false, zero_div]
    all_goals
      dsimp only [U, L, D, E, Δu, Δl, e₂]
      simp only [fourthNeighborTerm_factor, fourthNeighborTerm_factor_zero]
  · rw [spheroidalSecondSlope_eq_neg m k hk, ite_eq_right hk, add_zero]
    have hs : (fun t => U k * Q (k + 2) t) =
        (fun t => 0 + (U k * Q (k + 2) t + 0 * (0 : ℝ))) := by
      funext t; simp only [zero_mul, add_zero, zero_add]
    rw [hs, dslope_affineCombination hu'.differentiableAt
      (differentiableAt_const (0 : ℝ)) (U k) 0 0]
    simp only [zero_mul, add_zero]
    rw [(hu.const_mul (U k)).deriv]
    dsimp only [U, L, D, E, Δu, e₂]
    exact fourthNeighborTerm_factor _ _ _ _ _ _ _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- **`ℓ_8 = 2(4m²-1)²A + B/16 + C/8 + D/2`** (DLMF 30.3.11, with `A, B, C, D` from 30.3.12). -/
@[dlmf 30.3.E11, dlmf 30.3.E12]
theorem spheroidalEigenvalueCoeff_four {n m : ℕ} (hmn : m ≤ n) :
    spheroidalEigenvalueCoeff n m 4 =
      2 * (4 * (m : ℝ) ^ 2 - 1) ^ 2 * spheroidalEigenvalueCoeffFourA n m +
        spheroidalEigenvalueCoeffFourB n m / 16 + spheroidalEigenvalueCoeffFourC n m / 8 +
          spheroidalEigenvalueCoeffFourD n m / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨n - m, by omega⟩
  let a : ℝ := (k : ℝ) + m
  let b : ℝ := m
  let U := ultraSecondUpper m
  let L := ultraSecondLower m
  let E := unperturbedEigenvalue m
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ha₁ : 2 * a - 1 ≠ 0 := by
    dsimp only [a]; exact_mod_cast (show 2 * ((k : ℤ) + m) - 1 ≠ 0 by omega)
  have ha₃ : 2 * a - 3 ≠ 0 := by
    dsimp only [a]; exact_mod_cast (show 2 * ((k : ℤ) + m) - 3 ≠ 0 by omega)
  have ha₅ : 2 * a - 5 ≠ 0 := by
    dsimp only [a]; exact_mod_cast (show 2 * ((k : ℤ) + m) - 5 ≠ 0 by omega)
  have ha₇ : 2 * a - 7 ≠ 0 := by
    dsimp only [a]; exact_mod_cast (show 2 * ((k : ℤ) + m) - 7 ≠ 0 by omega)
  have hkm : ((m + k : ℕ) : ℝ) = a := by dsimp only [a]; push_cast; ring
  have hnextU : U (k + 2) * L (k + 4) =
      (a - b + 3) * (a - b + 4) * (a + b + 3) * (a + b + 4) /
        ((2 * a + 5) * (2 * a + 7) ^ 2 * (2 * a + 9)) := by
    have h := ultraspherical_mode_product_upper m (k + 2)
    dsimp only at h
    push_cast at h
    rw [show k + 2 + 2 = k + 4 by omega] at h
    convert h using 1
    dsimp only [a, b]
    congr 1 <;> ring
  have hnextGapU : E k - E (k + 4) = -4 * (2 * a + 5) := by
    dsimp only [E, unperturbedEigenvalue, a]
    push_cast
    ring
  have hnextL (h4 : 4 ≤ k) : L (k - 1 - 1) * U (k - 2 - 2) =
      (a - b - 3) * (a - b - 2) * (a + b - 3) * (a + b - 2) /
        ((2 * a - 7) * (2 * a - 5) ^ 2 * (2 * a - 3)) := by
    have h := ultraspherical_mode_product_lower m (k - 1 - 1) (by omega)
    dsimp only at h
    rw [show k - 1 - 1 - 1 - 1 = k - 2 - 2 by omega] at h
    simp only [Nat.cast_sub (show 1 ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_one] at h
    convert h using 1
    dsimp only [a, b]
    congr 1 <;> ring
  have hnextGapL (h4 : 4 ≤ k) : E k - E (k - 2 - 2) = 4 * (2 * a - 3) := by
    dsimp only [E, unperturbedEigenvalue, a]
    simp only [Nat.cast_sub (show 2 ≤ k - 2 by omega), Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_ofNat]
    ring
  have hab : a - b = (k : ℝ) := by dsimp only [a, b]; ring
  rw [spheroidalEigenvalueCoeff_four_cross]
  rw [spheroidalEigenvalueCoeff_two_cross]
  rw [spheroidalEigenvalueCoeffFourA, spheroidalEigenvalueCoeffFourB,
    spheroidalEigenvalueCoeffFourC, spheroidalEigenvalueCoeffFourD]
  rw [show ultraSecondUpper m (k + 2) * ultraSecondLower m (k + 4) = _ from hnextU,
    show unperturbedEigenvalue m k - unperturbedEigenvalue m (k + 4) = _ from hnextGapU]
  simp only [hkm, ultraspherical_mode_gap_upper, ultraspherical_mode_product_upper,
    ultraSecondDiagonal_sub_upper, show (m : ℝ) = b from rfl]
  rw [show (k : ℝ) + b = a from rfl]
  -- Factor the numerators into the products for the nearest and next neighbors.
  have hBu :
      (a - b + 1) * (a - b + 2) * (a - b + 3) * (a - b + 4) * (a + b + 1) * (a + b + 2) *
        (a + b + 3) * (a + b + 4) =
        ((a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2)) *
          ((a - b + 3) * (a - b + 4) * (a + b + 3) * (a + b + 4)) := by ring
  have hBl :
      (a - b - 3) * (a - b - 2) * (a - b - 1) * (a - b) * (a + b - 3) * (a + b - 2) * (a + b - 1) *
      (a + b) =
        ((a - b - 1) * (a - b) * (a + b - 1) * (a + b)) *
          ((a - b - 3) * (a - b - 2) * (a + b - 3) * (a + b - 2)) := by ring
  have hCu :
      (a - b + 1) ^ 2 * (a - b + 2) ^ 2 * (a + b + 1) ^ 2 * (a + b + 2) ^ 2 =
        ((a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2)) ^ 2 := by ring
  have hCl :
      (a - b - 1) ^ 2 * (a - b) ^ 2 * (a + b - 1) ^ 2 * (a + b) ^ 2 =
        ((a - b - 1) * (a - b) * (a + b - 1) * (a + b)) ^ 2 := by ring
  have hD :
      (a - b - 1) * (a - b) * (a - b + 1) * (a - b + 2) * (a + b - 1) * (a + b) *
        (a + b + 1) * (a + b + 2) =
        ((a - b - 1) * (a - b) * (a + b - 1) * (a + b)) *
          ((a - b + 1) * (a - b + 2) * (a + b + 1) * (a + b + 2)) := by ring
  simp only [hBu, hBl, hCu, hCl, hD]
  by_cases hk : 2 ≤ k
  · simp only [ite_eq_left hk, ultraspherical_mode_gap_lower m k hk,
      ultraspherical_mode_product_lower m k hk, ultraSecondDiagonal_sub_lower m k hk,
      show (m : ℝ) = b from rfl]
    rw [show (k : ℝ) + b = a from rfl]
    by_cases h4 : 4 ≤ k
    · rw [ite_eq_left h4, show ultraSecondLower m (k - 1 - 1) * ultraSecondUpper m (k - 2 - 2) = _
        from hnextL h4, show unperturbedEigenvalue m k - unperturbedEigenvalue m (k - 2 - 2) = _
        from hnextGapL h4]
      generalize hAxis : a = x at ha ha₁ ha₃ ha₅ ha₇ ⊢
      generalize hr : 4 * b ^ 2 - 1 = r
      generalize hUpper : (x - b + 1) * (x - b + 2) * (x + b + 1) * (x + b + 2) = u
      generalize hLower : (x - b - 1) * (x - b) * (x + b - 1) * (x + b) = l
      generalize hUpperFar : (x - b + 3) * (x - b + 4) * (x + b + 3) * (x + b + 4) = v
      generalize hLowerFar : (x - b - 3) * (x - b - 2) * (x + b - 3) * (x + b - 2) = w
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, mul_pow, inv_neg]
      field_simp (disch := first | positivity | assumption)
      ring
    · rw [ite_eq_right h4]
      have hz : (a - b - 3) * (a - b - 2) = 0 := by
        rw [hab]
        rcases show k = 2 ∨ k = 3 by omega with h | h <;> rw [h] <;> norm_num
      simp only [hz, zero_mul]
      generalize hAxis : a = x at ha ha₁ ha₃ ha₅ ha₇ ⊢
      generalize hr : 4 * b ^ 2 - 1 = r
      generalize hUpper : (x - b + 1) * (x - b + 2) * (x + b + 1) * (x + b + 2) = u
      generalize hLower : (x - b - 1) * (x - b) * (x + b - 1) * (x + b) = l
      generalize hUpperFar : (x - b + 3) * (x - b + 4) * (x + b + 3) * (x + b + 4) = v
      generalize hLowerFar : (x - b - 3) * (x - b - 2) * (x + b - 3) * (x + b - 2) = w
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, mul_pow, inv_neg]
      field_simp (disch := first | positivity | assumption)
      ring
  · simp only [ite_eq_right hk, add_zero]
    have hz : (a - b - 1) * (a - b) = 0 := by
      rw [hab]
      rcases show k = 0 ∨ k = 1 by omega with h | h <;> rw [h] <;> norm_num
    simp only [hz, zero_mul, zero_div, zero_sub, sub_zero, add_zero, zero_pow two_ne_zero]
    generalize hAxis : a = x at ha ha₁ ha₃ ha₅ ha₇ ⊢
    generalize hr : 4 * b ^ 2 - 1 = r
    generalize hUpper : (x - b + 1) * (x - b + 2) * (x + b + 1) * (x + b + 2) = u
    generalize hLower : (x - b - 1) * (x - b) * (x + b - 1) * (x + b) = l
    generalize hUpperFar : (x - b + 3) * (x - b + 4) * (x + b + 3) * (x + b + 4) = v
    generalize hLowerFar : (x - b - 3) * (x - b - 2) * (x + b - 3) * (x + b - 2) = w
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, mul_pow, inv_neg]
    field_simp (disch := first | positivity | assumption)
    ring

end DLMF.Spheroidal
