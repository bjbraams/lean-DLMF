/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.Legendre.Basic.Functions

/-!
# Spheroidal wave functions: definitions built on Ferrers functions (DLMF §§30.1, 30.5, 30.6,
30.8, 30.11)

This file contains the objects of DLMF Chapter 30 whose definition involves the Ferrers
functions `𝖯^m_ν(x)` (the project's `DLMF.Legendre.ferrersP`, from `DLMF.Legendre.Basic`).

## Main definitions

* `spheroidalCoeff`: the coefficients `a^m_{n,k}(γ²)` of the Ferrers expansion 30.8.1, given by
  the integral 30.8.2 (`spheroidalCoeffMain`) for `k ≥ -R` and extended to `-N ≤ k < -R` by the
  forward recursion of §30.8(ii).
* `spheroidalCoeffNeg`: the coefficients `a^{-m}_{n,k}(γ²)` of 30.8.6.
* `IsSpheroidalCoeffPrime`, `spheroidalCoeffPrime`: the recessive coefficients
  `a'^m_{n,k}(γ²)` of 30.8.9–30.8.10.
* `spheroidalA`, `spheroidalANeg`: the sums `A^{±m}_n(γ²)` of 30.11.4.
* `IsSpheroidalQs`, `spheroidalQs`: the function of the second kind `𝖰s^m_n(x, γ²)` (30.5.1).
* `spheroidalCutPlane`, `IsSpheroidalQsC`, `spheroidalQsC`: the function of the second kind of
  complex argument `𝑄s^m_n(z, γ²)` on `ℂ ∖ (-∞, 1]` (30.6.1).
* `spheroidalRadial`: the radial spheroidal functions `S^{m(j)}_n(z, γ)` (30.11.3).
* `spheroidalK`: the factors `K^m_n(γ)` of 30.11.10–30.11.11.
* `flammerD`, `flammerS1`, `flammerS2`: Flammer's normalization `d_{mn}(γ)` and functions
  `S^{(1)}_{mn}`, `S^{(2)}_{mn}` (30.1.1–30.1.2).

## Implementation notes

* `a^m_{n,k}(γ²)` for `-N ≤ k < -R` (`N = ⌊(n+m)/2⌋`, `R = ⌊(n-m)/2⌋`) is
  `a^m_{n,-R} f_k / f_{-R}`, with `f` the forward solution `spheroidalFwd` (`f_{-N-1} = 0`,
  `f_{-N} = 1`); DLMF says that `𝖰s` does not exist when `f_{-R} = 0`, and then these values are
  junk `0`. These extended coefficients enter `A^m_n(γ²)` (the sum in 30.11.4 runs over
  `2k ≥ -m - n`), as is confirmed numerically through the Wronskian 30.5.4.
* `𝖰s^m_n(x, γ²)` is defined by choice as the solution of 30.2.1 on `(-1, 1)` with the parity
  30.5.2 and the Wronskian 30.5.4 (it vanishes off `(-1, 1)`). These two properties determine it:
  a second such function differs by a multiple of `𝖯s`, which has the opposite parity. The
  Meixner–Schäfke series 30.8.9 is a theorem. Existence is stated in
  `DLMF.Spheroidal.FerrersProperties`.
* `𝑄s^m_n(z, γ²)` is defined by choice as the solution of 30.2.1 on `ℂ ∖ (-∞, 1]` whose boundary
  values from the upper half plane are those of 30.6.5 (upper signs); the lower signs are a
  theorem. Existence and uniqueness are stated in `DLMF.Spheroidal.FerrersProperties`.
* The radial functions take complex `z` and `γ`, with `γ²` real in DLMF; the coefficients are
  evaluated at `(γ^2).re`, and the theorems assume `(γ^2).im = 0`.
-/

public noncomputable section

open Complex Set Filter DLMF.Legendre
open scoped Topology Real Classical

namespace DLMF.Spheroidal

/-! ### Ferrers coefficients (§30.8) -/

/-- The integral formula 30.8.2,
`(-1)^k (n + 2k + 1/2) (n-m+2k)!/(n+m+2k)! ∫_{-1}^1 𝖯s^m_n(x, γ²) 𝖯^m_{n+2k}(x) dx`,
meaningful for `k ≥ -R = -⌊(n-m)/2⌋`. -/
@[expose,
  dlmf 30.8.E2]
def spheroidalCoeffMain (n m : ℕ) (γ2 : ℝ) (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ k * ((n : ℝ) + 2 * k + 1 / 2) *
    ((((n : ℤ) - m + 2 * k).toNat.factorial : ℝ) / (((n : ℤ) + m + 2 * k).toNat.factorial)) *
    ∫ x in (-1 : ℝ)..1, spheroidalPs n m x γ2 * (ferrersP ((n : ℂ) + 2 * k) m x).re

/-- The defining equation of `spheroidalCoeffMain`. -/
theorem spheroidalCoeffMain_def (n m : ℕ) (γ2 : ℝ) (k : ℤ) :
    spheroidalCoeffMain n m γ2 k =
      (-1 : ℝ) ^ k * ((n : ℝ) + 2 * k + 1 / 2) *
        ((((n : ℤ) - m + 2 * k).toNat.factorial : ℝ) / (((n : ℤ) + m + 2 * k).toNat.factorial)) *
        ∫ x in (-1 : ℝ)..1, spheroidalPs n m x γ2 * (ferrersP ((n : ℂ) + 2 * k) m x).re := rfl

/-- **The coefficients** `a^m_{n,k}(γ²)` (DLMF 30.8.2 and §30.8(ii)), `k ∈ ℤ`: the integral
30.8.2 for `k ≥ -R`, the forward recursion of 30.8.4 from `a^m_{n,-N-1} = 0` matched at `k = -R`
for `-N ≤ k < -R`, and `0` for `k < -N` (`R = ⌊(n-m)/2⌋`, `N = ⌊(n+m)/2⌋`). -/
@[expose,
  dlmf 30.8.E2]
def spheroidalCoeff (n m : ℕ) (γ2 : ℝ) (k : ℤ) : ℝ :=
  if -(((n - m) / 2 : ℕ) : ℤ) ≤ k then spheroidalCoeffMain n m γ2 k
  else if -(((n + m) / 2 : ℕ) : ℤ) ≤ k then
    spheroidalCoeffMain n m γ2 (-(((n - m) / 2 : ℕ) : ℤ)) *
      spheroidalFwd n m γ2 (k + ((n + m) / 2 : ℕ) + 1).toNat /
        spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1)
  else 0

/-- The defining equation of `spheroidalCoeff`. -/
theorem spheroidalCoeff_def (n m : ℕ) (γ2 : ℝ) (k : ℤ) :
    spheroidalCoeff n m γ2 k =
      if -(((n - m) / 2 : ℕ) : ℤ) ≤ k then spheroidalCoeffMain n m γ2 k
      else if -(((n + m) / 2 : ℕ) : ℤ) ≤ k then
        spheroidalCoeffMain n m γ2 (-(((n - m) / 2 : ℕ) : ℤ)) *
          spheroidalFwd n m γ2 (k + ((n + m) / 2 : ℕ) + 1).toNat /
            spheroidalFwd n m γ2 ((n + m) / 2 - (n - m) / 2 + 1)
      else 0 := rfl

/-- **The coefficients** `a^{-m}_{n,k}(γ²) = (n-m)!(n+m+2k)!/((n+m)!(n-m+2k)!) a^m_{n,k}(γ²)`
(DLMF 30.8.6), for `k ≥ -R` (`0` for `k < -R`). -/
@[expose,
  dlmf 30.8.E6]
def spheroidalCoeffNeg (n m : ℕ) (γ2 : ℝ) (k : ℤ) : ℝ :=
  if -(((n - m) / 2 : ℕ) : ℤ) ≤ k then
    (((n - m).factorial : ℝ) * (((n : ℤ) + m + 2 * k).toNat.factorial : ℝ)) /
      (((n + m).factorial : ℝ) * (((n : ℤ) - m + 2 * k).toNat.factorial : ℝ)) *
        spheroidalCoeff n m γ2 k
  else 0

/-- The defining equation of `spheroidalCoeffNeg`. -/
theorem spheroidalCoeffNeg_def (n m : ℕ) (γ2 : ℝ) (k : ℤ) :
    spheroidalCoeffNeg n m γ2 k =
      if -(((n - m) / 2 : ℕ) : ℤ) ≤ k then
        (((n - m).factorial : ℝ) * (((n : ℤ) + m + 2 * k).toNat.factorial : ℝ)) /
          (((n + m).factorial : ℝ) * (((n : ℤ) - m + 2 * k).toNat.factorial : ℝ)) *
            spheroidalCoeff n m γ2 k
      else 0 := rfl

/-- `A^m_n(γ²) = ∑_{2k ≥ -m-n} (-1)^k a^m_{n,k}(γ²)` (DLMF 30.11.4, upper sign). -/
@[expose,
  dlmf 30.11.E4]
def spheroidalA (n m : ℕ) (γ2 : ℝ) : ℝ := ∑' k : ℤ, (-1 : ℝ) ^ k * spheroidalCoeff n m γ2 k

/-- The defining equation of `spheroidalA`. -/
theorem spheroidalA_def (n m : ℕ) (γ2 : ℝ) :
    spheroidalA n m γ2 = ∑' k : ℤ, (-1 : ℝ) ^ k * spheroidalCoeff n m γ2 k := rfl

/-- `A^{-m}_n(γ²) = ∑_{2k ≥ m-n} (-1)^k a^{-m}_{n,k}(γ²)` (DLMF 30.11.4, lower sign). -/
@[expose,
  dlmf 30.11.E4]
def spheroidalANeg (n m : ℕ) (γ2 : ℝ) : ℝ := ∑' k : ℤ, (-1 : ℝ) ^ k * spheroidalCoeffNeg n m γ2 k

/-- The defining equation of `spheroidalANeg`. -/
theorem spheroidalANeg_def (n m : ℕ) (γ2 : ℝ) :
    spheroidalANeg n m γ2 = ∑' k : ℤ, (-1 : ℝ) ^ k * spheroidalCoeffNeg n m γ2 k := rfl

/-- **The recessive coefficients** `a'^m_{n,k}(γ²)`, `k ≤ -N - 1` (DLMF §30.8(ii)): a solution
of 30.8.4 for `k ≤ -N - 2` that is recessive as `k → -∞` (negligible against every solution not
proportional to it), normalized by 30.8.10 with `C'` from 30.8.11; extended by `0` for
`k ≥ -N`. -/
@[dlmf 30.8.E10]
structure IsSpheroidalCoeffPrime (n m : ℕ) (γ2 : ℝ) (f : ℤ → ℝ) : Prop where
  /-- `f` vanishes for `k ≥ -N`. -/
  support : ∀ k : ℤ, -(((n + m) / 2 : ℕ) : ℤ) ≤ k → f k = 0
  /-- The recurrence 30.8.4 for `k ≤ -N - 2`. -/
  recurrence : ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
    spheroidalRecurrenceA n m γ2 k * f (k - 1) +
      (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * f k +
        spheroidalRecurrenceC n m γ2 k * f (k + 1) = 0
  /-- The normalization 30.8.10 at `k = -N - 1`. -/
  normalization :
    spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) * f (-(((n + m) / 2 : ℕ) : ℤ) - 2) +
      (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) - spheroidalEigenvalue n m γ2) *
        f (-(((n + m) / 2 : ℕ) : ℤ) - 1) +
      spheroidalCPrime n m γ2 * spheroidalCoeff n m γ2 (-(((n + m) / 2 : ℕ) : ℤ)) = 0
  /-- Recessiveness as `k → -∞`. -/
  recessive : ∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
      spheroidalRecurrenceA n m γ2 k * h (k - 1) +
        (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
          spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) →
    (¬ ∃ c : ℝ, ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 1 → h k = c * f k) →
    Tendsto (fun j : ℕ => f (-(j : ℤ)) / h (-(j : ℤ))) atTop (𝓝 0)

/-- `a'^m_{n,k}(γ²)` (DLMF §30.8(ii)), defined by choice (junk `0` if it did not exist). -/
@[expose,
  dlmf 30.8.E9]
def spheroidalCoeffPrime (n m : ℕ) (γ2 : ℝ) : ℤ → ℝ :=
  if h : ∃ f, IsSpheroidalCoeffPrime n m γ2 f then h.choose else 0

/-- The defining equation of `spheroidalCoeffPrime`. -/
theorem spheroidalCoeffPrime_def (n m : ℕ) (γ2 : ℝ) :
    spheroidalCoeffPrime n m γ2 = if h : ∃ f, IsSpheroidalCoeffPrime n m γ2 f then h.choose else 0
      :=
  rfl

/-! ### Functions of the second kind (§§30.5, 30.6) -/

/-- **Characterization of `𝖰s^m_n(x, γ²)`** (DLMF 30.5.1, 30.5.2, 30.5.4): a solution of 30.2.1
on `(-1, 1)` with `μ = m`, `λ = λ^m_n(γ²)`, of parity `(-1)^{n-m+1}`, whose Wronskian with
`𝖯s^m_n` is `(n+m)!/((1-x²)(n-m)!) A^m_n(γ²) A^{-m}_n(γ²)`; it vanishes off `(-1, 1)`. -/
@[dlmf 30.5.E1]
structure IsSpheroidalQs (n m : ℕ) (γ2 : ℝ) (f : ℝ → ℝ) : Prop where
  /-- `f` solves 30.2.1 on `(-1, 1)`. -/
  ode : DLMF.Spheroidal.Real.IsSpheroidalSolution (spheroidalEigenvalue n m γ2) γ2 m f
  /-- The parity 30.5.2. -/
  parity : ∀ x ∈ Ioo (-1 : ℝ) 1, f (-x) = (-1) ^ (n - m + 1) * f x
  /-- The Wronskian 30.5.4. -/
  wronskian : ∀ x ∈ Ioo (-1 : ℝ) 1,
    spheroidalPs n m x γ2 * deriv f x - deriv (fun t => spheroidalPs n m t γ2) x * f x =
      ((n + m).factorial : ℝ) / ((1 - x ^ 2) * (n - m).factorial) *
        spheroidalA n m γ2 * spheroidalANeg n m γ2
  /-- `f` vanishes off `(-1, 1)`. -/
  outside : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → f x = 0

/-- **The spheroidal wave function of the second kind** `𝖰s^m_n(x, γ²)` (DLMF 30.5.1), for
`-1 < x < 1`, defined by choice from its characterization `IsSpheroidalQs` (junk `0` if it did
not exist). -/
@[expose,
  dlmf 30.5.E1]
def spheroidalQs (n m : ℕ) (x γ2 : ℝ) : ℝ :=
  if h : ∃ f, IsSpheroidalQs n m γ2 f then h.choose x else 0

/-- The defining equation of `spheroidalQs`. -/
theorem spheroidalQs_def (n m : ℕ) (x γ2 : ℝ) :
    spheroidalQs n m x γ2 = if h : ∃ f, IsSpheroidalQs n m γ2 f then h.choose x else 0 := rfl

/-- The cut plane `ℂ ∖ (-∞, 1]` of DLMF §30.6. -/
@[expose]
def spheroidalCutPlane : Set ℂ := {z : ℂ | z - 1 ∈ slitPlane}

/-- **Characterization of `𝑄s^m_n(z, γ²)`** (DLMF 30.6.1, 30.6.5): a solution of 30.2.1 on
`ℂ ∖ (-∞, 1]` with `μ = m`, `λ = λ^m_n(γ²)`, whose boundary values from the upper half plane on
`(-1, 1)` are `(-i)^m (𝖰s^m_n(x, γ²) - (iπ/2) 𝖯s^m_n(x, γ²))`; it vanishes on `(-∞, 1]`. -/
@[dlmf 30.6.E1]
structure IsSpheroidalQsC (n m : ℕ) (γ2 : ℝ) (F : ℂ → ℂ) : Prop where
  /-- `F` solves 30.2.1 on the cut plane. -/
  ode : IsSpheroidalSolutionOn (spheroidalEigenvalue n m γ2) γ2 m spheroidalCutPlane F
  /-- The boundary values 30.6.5 (upper signs). -/
  boundary : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto (fun ε : ℝ => F (x + ε * I)) (𝓝[>] 0)
    (𝓝 ((-I) ^ m * (spheroidalQs n m x γ2 - I * π / 2 * spheroidalPs n m x γ2)))
  /-- `F` vanishes off the cut plane. -/
  outside : ∀ z : ℂ, z ∉ spheroidalCutPlane → F z = 0

/-- **The spheroidal wave function of the second kind of complex argument** `𝑄s^m_n(z, γ²)`
(DLMF 30.6.1), for `z ∈ ℂ ∖ (-∞, 1]`, defined by choice from `IsSpheroidalQsC` (junk `0` if it
did not exist). -/
@[expose,
  dlmf 30.6.E1]
def spheroidalQsC (n m : ℕ) (z : ℂ) (γ2 : ℝ) : ℂ :=
  if h : ∃ F, IsSpheroidalQsC n m γ2 F then h.choose z else 0

/-- The defining equation of `spheroidalQsC`. -/
theorem spheroidalQsC_def (n m : ℕ) (z : ℂ) (γ2 : ℝ) :
    spheroidalQsC n m z γ2 = if h : ∃ F, IsSpheroidalQsC n m γ2 F then h.choose z else 0 := rfl

/-! ### Radial spheroidal wave functions (§30.11) -/

/-- **The radial spheroidal wave functions** `S^{m(j)}_n(z, γ)`, `j = 1, 2, 3, 4`
(DLMF 30.11.3): `(1-z⁻²)^{m/2}/A^{-m}_n(γ²) ∑_{2k ≥ m-n} a^{-m}_{n,k}(γ²) ψ^{(j)}_{n+2k}(γz)`,
for `z ≠ 0` (`j = 1`) or `|z| > 1` (`j = 2, 3, 4`); `γ²` real, the coefficients are evaluated at
`(γ^2).re`. -/
@[expose,
  dlmf 30.11.E3]
def spheroidalRadial (j n m : ℕ) (z γ : ℂ) : ℂ :=
  (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) / spheroidalANeg n m (γ ^ 2).re *
    ∑' k : ℤ, (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
      spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z)

/-- The defining equation of `spheroidalRadial`. -/
theorem spheroidalRadial_def (j n m : ℕ) (z γ : ℂ) :
    spheroidalRadial j n m z γ =
      (1 - z ^ (-2 : ℤ)) ^ ((m : ℂ) / 2) / spheroidalANeg n m (γ ^ 2).re *
        ∑' k : ℤ, (spheroidalCoeffNeg n m (γ ^ 2).re k : ℂ) *
          spheroidalPsi j ((n : ℤ) + 2 * k).toNat (γ * z) := rfl

/-- Every contributing degree in the radial series has the parity of the spheroidal degree. -/
private theorem neg_one_pow_radial_degree {n m : ℕ} (hmn : m ≤ n) {k : ℤ}
    (hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k) :
    (-1 : ℂ) ^ ((n : ℤ) + 2 * k).toNat = (-1) ^ n := by
  have hnonneg : 0 ≤ (n : ℤ) + 2 * k := by omega
  rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast,
    (show Even (2 * k) from ⟨k, by ring⟩).neg_one_zpow, mul_one]

/-- The first radial function has parity `(-1)^n` in the argument
(Falloon–Abbott–Wang, equation (C.29), p. 5492).
The identity holds for the totalized series, including where its prefactor vanishes. -/
theorem spheroidalRadial_one_neg {n m : ℕ} (hmn : m ≤ n) (z γ : ℂ) :
    spheroidalRadial 1 n m (-z) γ = (-1) ^ n * spheroidalRadial 1 n m z γ := by
  have he : Even (-2 : ℤ) := ⟨-1, by decide⟩
  simp only [spheroidalRadial_def, spheroidalPsi_def, ite_true, mul_neg, he.neg_zpow]
  rw [mul_left_comm ((-1 : ℂ) ^ n), ← tsum_mul_left (a := (-1 : ℂ) ^ n)]
  congr 1
  apply tsum_congr
  intro k
  by_cases hk : -(((n - m) / 2 : ℕ) : ℤ) ≤ k
  · rw [DLMF.Bessel.SphericalSeries.sphericalJ_neg, neg_one_pow_radial_degree hmn hk]
    ring
  · rw [spheroidalCoeffNeg_def, ite_eq_right hk]
    simp only [ofReal_zero, zero_mul, mul_zero]

/-- Replacing `γ` by `-γ` in the first radial function multiplies it by `(-1)^n`.
The coefficients depend on `γ²`, while the Bessel argument is `γz`. -/
theorem spheroidalRadial_one_neg_parameter {n m : ℕ} (hmn : m ≤ n) (z γ : ℂ) :
    spheroidalRadial 1 n m z (-γ) = (-1) ^ n * spheroidalRadial 1 n m z γ := by
  rw [← spheroidalRadial_one_neg hmn]
  have he : Even (-2 : ℤ) := ⟨-1, by decide⟩
  simp only [spheroidalRadial_def, neg_mul, mul_neg, he.neg_zpow, neg_sq]

/-- **The factor** `K^m_n(γ)` of 30.11.8 (DLMF 30.11.10 for `n - m` even, 30.11.11 for `n - m`
odd), `γ²` real (evaluated at `(γ^2).re`). -/
@[expose,
  dlmf 30.11.E10, dlmf 30.11.E11]
def spheroidalK (n m : ℕ) (γ : ℂ) : ℂ :=
  if Even (n - m) then
    Real.sqrt π / 2 * (γ / 2) ^ m *
      ((-1) ^ m * spheroidalCoeffNeg n m (γ ^ 2).re (-(((n - m) / 2 : ℕ) : ℤ))) /
        (Complex.Gamma (3 / 2 + m) * spheroidalANeg n m (γ ^ 2).re *
          spheroidalPs n m 0 (γ ^ 2).re)
  else
    Real.sqrt π / 2 * (γ / 2) ^ (m + 1) *
      ((-1) ^ m * spheroidalCoeffNeg n m (γ ^ 2).re (-(((n - m) / 2 : ℕ) : ℤ))) /
        (Complex.Gamma (5 / 2 + m) * spheroidalANeg n m (γ ^ 2).re *
          deriv (fun x => spheroidalPs n m x (γ ^ 2).re) 0)

/-- The defining equation of `spheroidalK`. -/
theorem spheroidalK_def (n m : ℕ) (γ : ℂ) :
    spheroidalK n m γ =
      if Even (n - m) then
        Real.sqrt π / 2 * (γ / 2) ^ m *
          ((-1) ^ m * spheroidalCoeffNeg n m (γ ^ 2).re (-(((n - m) / 2 : ℕ) : ℤ))) /
            (Complex.Gamma (3 / 2 + m) * spheroidalANeg n m (γ ^ 2).re *
              spheroidalPs n m 0 (γ ^ 2).re)
      else
        Real.sqrt π / 2 * (γ / 2) ^ (m + 1) *
          ((-1) ^ m * spheroidalCoeffNeg n m (γ ^ 2).re (-(((n - m) / 2 : ℕ) : ℤ))) /
            (Complex.Gamma (5 / 2 + m) * spheroidalANeg n m (γ ^ 2).re *
              deriv (fun x => spheroidalPs n m x (γ ^ 2).re) 0) := rfl

/-! ### Flammer's notation (§30.1) -/

/-- **Flammer's normalization constant** `d_{mn}(γ)` (DLMF 30.1.2), a function of `γ²`: chosen so
that `S^{(1)}_{mn}(γ, 0) = (-1)^m 𝖯^m_n(0)` for `n - m` even and
`dS^{(1)}_{mn}(γ, x)/dx|_{x=0} = (-1)^m d𝖯^m_n(x)/dx|_{x=0}` for `n - m` odd. -/
@[expose,
  dlmf 30.1.E2]
def flammerD (n m : ℕ) (γ2 : ℝ) : ℝ :=
  if Even (n - m) then (-1) ^ m * (ferrersP n m 0).re / spheroidalPs n m 0 γ2
  else (-1) ^ m * deriv (fun x : ℝ => (ferrersP n m x).re) 0 /
    deriv (fun x => spheroidalPs n m x γ2) 0

/-- The defining equation of `flammerD`. -/
theorem flammerD_def (n m : ℕ) (γ2 : ℝ) :
    flammerD n m γ2 =
      if Even (n - m) then (-1) ^ m * (ferrersP n m 0).re / spheroidalPs n m 0 γ2
      else (-1) ^ m * deriv (fun x : ℝ => (ferrersP n m x).re) 0 /
        deriv (fun x => spheroidalPs n m x γ2) 0 := rfl

/-- **Flammer's angular function of the first kind** `S^{(1)}_{mn}(γ, x) = d_{mn}(γ) 𝖯s^m_n(x, γ²)`
(DLMF 30.1.1), as a function of `γ²`. -/
@[expose,
  dlmf 30.1.E1]
def flammerS1 (n m : ℕ) (γ2 x : ℝ) : ℝ := flammerD n m γ2 * spheroidalPs n m x γ2

/-- The defining equation of `flammerS1`. -/
theorem flammerS1_def (n m : ℕ) (γ2 x : ℝ) :
    flammerS1 n m γ2 x = flammerD n m γ2 * spheroidalPs n m x γ2 := rfl

/-- **Flammer's angular function of the second kind** `S^{(2)}_{mn}(γ, x) = d_{mn}(γ) 𝖰s^m_n(x, γ²)`
(DLMF 30.1.1), as a function of `γ²`. -/
@[expose,
  dlmf 30.1.E1]
def flammerS2 (n m : ℕ) (γ2 x : ℝ) : ℝ := flammerD n m γ2 * spheroidalQs n m x γ2

/-- The defining equation of `flammerS2`. -/
theorem flammerS2_def (n m : ℕ) (γ2 x : ℝ) :
    flammerS2 n m γ2 x = flammerD n m γ2 * spheroidalQs n m x γ2 := rfl

end DLMF.Spheroidal
