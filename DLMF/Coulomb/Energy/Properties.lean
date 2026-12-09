/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Energy.Basic
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Coulomb.Basic.Functions
public import DLMF.Confluent.Basic.Whittaker
import DLMF.Coulomb.Energy.RegularSolution
import DLMF.Coulomb.Irregular
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.Coulomb.KummerRepresentation
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Coulomb.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.Confluent.BasicProperties.Conjugation
import DLMF.Coulomb.Energy.KummerForm
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Coulomb functions `f`, `h`, `s`, `c`: basic properties (DLMF §33.14)

The alternative product formula 33.14.12 for `A(ε,ℓ)`, the hydrogenic functions `φ_{n,ℓ}` and
their orthonormality (33.14.13–33.14.15), and the Wronskians 33.14.16. The Coulomb wave equation
in `r`, `ε`, the turning point and the Whittaker and Kummer forms of `f` (33.14.1–33.14.7) live
in `DLMF.Coulomb.Energy.KummerForm`.

## Main results

* `coulombAProd_eq_Gamma`: 33.14.12.
* `hydrogenRadial_eq_coulombEnergyS`: the first equality of 33.14.14.
* `hydrogenRadial_orthonormal`: 33.14.15, from the radial equation (off-diagonal) and the
  Laguerre recurrence moment (diagonal).
* `coulombEnergyS_re_eq_zero_of_neg`: `s`, `c` are imaginary when `B < 0`.

-/

public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Nat Topology ComplexConjugate

noncomputable section

namespace DLMF.Coulomb

open DLMF.Confluent DLMF.OrthogonalPolynomials

/-! ### `A(ε,ℓ)`, `s` and `c` -/

/-- For `z` not a nonpositive integer, `Γ(z+n) = Γ(z) ∏_{j<n} (z+j)`. -/
private lemma Gamma_add_nat_eq_mul_prod {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    Gamma (z + n) = Gamma z * ∏ j ∈ Finset.range n, (z + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : z + n ≠ 0 := by
      intro h
      exact hz n (by linear_combination h)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hzn, ih, Finset.prod_range_succ]
    ring

/-- `∏_{j=0}^{2ℓ} (κ - ℓ + j) = κ ∏_{k<ℓ} (κ² - (k+1)²)`. -/
private lemma prod_range_sub_add_eq_mul_prod_sq_sub (κ : ℂ) (ℓ : ℕ) :
    ∏ j ∈ Finset.range (2 * ℓ + 1), (κ - ℓ + j) =
      κ * ∏ k ∈ Finset.range ℓ, (κ ^ 2 - ((k : ℂ) + 1) ^ 2) := by
  induction ℓ generalizing κ with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
    rw [h1, Finset.prod_range_succ', Finset.prod_range_succ]
    have := ih κ
    have hsh : ∏ j ∈ Finset.range (2 * n + 1), (κ - ((n + 1 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ)) =
        ∏ j ∈ Finset.range (2 * n + 1), (κ - n + j) := by
      apply Finset.prod_congr rfl; intro j _; push_cast; ring
    rw [hsh, this, Finset.prod_range_succ]
    push_cast
    ring

/-- **DLMF 33.14.12**: `A(ε,ℓ) = Γ(1+ℓ+κ)/Γ(κ-ℓ) κ^{-2ℓ-1}` for `ε ≠ 0`, with either sign of
`κ` (`κ` from 33.14.6 at any `r`), away from the poles of `Γ(κ-ℓ)`. -/
@[dlmf 33.14.E12]
theorem coulombAProd_eq_Gamma {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) (r : ℝ)
    (hpole : ∀ m : ℕ, coulombKappa ε r - ℓ ≠ -(m : ℂ)) :
    (coulombAProd ε ℓ : ℂ) = Gamma (1 + ℓ + coulombKappa ε r) / Gamma (coulombKappa ε r - ℓ) *
      coulombKappa ε r ^ (-(2 * ℓ + 1 : ℤ)) := by
  have hk := coulombKappa_ne_zero hε r
  have hsq := coulombKappa_sq hε r
  set κ := coulombKappa ε r
  have hG := Gamma_add_nat_eq_mul_prod hpole (2 * ℓ + 1)
  rw [show κ - ℓ + ((2 * ℓ + 1 : ℕ) : ℂ) = 1 + ℓ + κ by push_cast; ring] at hG
  have hG0 : Gamma (κ - ℓ) ≠ 0 := Complex.Gamma_ne_zero hpole
  rw [hG, mul_div_cancel_left₀ _ hG0, prod_range_sub_add_eq_mul_prod_sq_sub, coulombAProd,
      Finset.prod_range_succ']
  push_cast
  have hε' : (ε : ℂ) = -1 / κ ^ 2 := by
    rw [hsq]; field_simp
  rw [hε', show (-(2 * ℓ + 1 : ℤ)) = -((2 * ℓ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    mul_one]
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hk)]
  have hp : κ ^ (2 * ℓ + 1) = κ * ∏ _k ∈ Finset.range ℓ, κ ^ 2 := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, pow_succ, mul_comm, mul_comm 2 ℓ]
  rw [hp, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  field_simp
  ring

/-- **DLMF §33.14(iv)**: when `B(ε,ℓ) < 0` (possible for `ε < 0`, `ℓ > (-ε)^{-1/2}`), the
functions `s(ε,ℓ;r)` and `c(ε,ℓ;r)` are purely imaginary. -/
@[dlmf 33.14.iv]
theorem coulombEnergyS_re_eq_zero_of_neg {ε : ℝ} {ℓ : ℕ} (hB : coulombBFactor ε ℓ < 0) (r : ℝ) :
    (coulombEnergyS ε ℓ r).re = 0 ∧ (coulombEnergyC ε ℓ r).re = 0 := by
  constructor
  · rw [coulombEnergyS, ofReal_cpow_of_nonpos (by linarith : coulombBFactor ε ℓ / 2 ≤ 0),
      ← Complex.ofReal_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ -(coulombBFactor ε ℓ / 2)),
      show (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  · rw [coulombEnergyC, ofReal_cpow_of_nonpos (by linarith : 2 * coulombBFactor ε ℓ ≤ 0),
      ← Complex.ofReal_neg, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ -(2 * coulombBFactor ε ℓ)),
      show (π : ℂ) * I * ((-(1 / 2) : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

/-- **DLMF 33.14.13**: `∫₀^∞ s(ε₁,ℓ;r) s(ε₂,ℓ;r) dr = δ(ε₁-ε₂)` for `ε₁, ε₂ > 0`, in the
distributional sense of DLMF §1.17: for every smooth test function `g` with compact support in
`(0,∞)`, `∫ g(ε₁) ∫₀^R s(ε₁,ℓ;r) s(ε₂,ℓ;r) dr dε₁ → g(ε₂)` as `R → ∞`. -/
@[dlmf 33.14.E13]
theorem coulombEnergyS_orthogonality_dirac (ℓ : ℕ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) :
    Tendsto (fun R : ℝ => ∫ ε₁ in Ioi (0 : ℝ),
        g ε₁ * ∫ r in (0 : ℝ)..R, coulombEnergyS ε₁ ℓ r * coulombEnergyS ε₂ ℓ r)
      atTop (𝓝 (g ε₂)) := by
  sorry

/-! ### Hydrogenic functions -/

/-- For `ℓ + 1 ≤ n`, `A(-1/n², ℓ) ≥ 0`. -/
private lemma coulombAProd_neg_one_div_sq_nonneg {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    0 ≤ coulombAProd (-1 / (n : ℝ) ^ 2) ℓ := by
  unfold coulombAProd
  apply Finset.prod_nonneg
  intro k hk
  have hk' : (k : ℝ) < n := by
    have := Finset.mem_range.mp hk
    exact_mod_cast (by omega : k < n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) hk'.le 2
  rw [show 1 + -1 / (n : ℝ) ^ 2 * (k : ℝ) ^ 2 = ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2 by
    field_simp; ring]
  exact div_nonneg (by linarith) (by positivity)

/-- **DLMF 33.14.14 (first equality)**: for `n ≥ ℓ+1`,
`φ_{n,ℓ}(r) = (-1)^{ℓ+1+n} (2/n³)^{1/2} s(-1/n², ℓ; r)`. -/
@[dlmf 33.14.E14]
theorem hydrogenRadial_eq_coulombEnergyS {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) (r : ℝ) :
    (hydrogenRadial n ℓ r : ℂ) =
      (((-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) : ℝ) : ℂ) *
        coulombEnergyS (-1 / (n : ℝ) ^ 2) ℓ r := by
  have hB : coulombBFactor (-1 / (n : ℝ) ^ 2) ℓ = coulombAProd (-1 / (n : ℝ) ^ 2) ℓ := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have h : ¬ (0 < -1 / (n : ℝ) ^ 2) := by rw [neg_div]; linarith
    simp only [coulombBFactor, h, ↓reduceIte]
  have hA := coulombAProd_neg_one_div_sq_nonneg hn
  rw [hydrogenRadial, coulombEnergyS, hB, Real.sqrt_eq_rpow (coulombAProd _ ℓ / 2),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]
  push_cast
  ring

/-- `∏_{k=0}^{ℓ} (n² - k²) · N! = n (2ℓ+1+N)!` for `n = ℓ+1+N`. -/
private lemma prod_range_sq_sub_sq_mul_factorial (ℓ N : ℕ) :
    (∏ k ∈ Finset.range (ℓ + 1), (((ℓ + 1 + N : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2)) * N ! =
      ((ℓ + 1 + N : ℕ) : ℝ) * (2 * ℓ + 1 + N)! := by
  induction ℓ generalizing N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero]
    rw [show 1 + N = N + 1 by ring, Nat.factorial_succ]; push_cast; ring
  | succ ℓ ih =>
    have h := ih (N + 1)
    rw [show ℓ + 1 + (N + 1) = ℓ + 1 + 1 + N by ring,
      show 2 * ℓ + 1 + (N + 1) = 2 * ℓ + 2 + N by ring] at h
    rw [Finset.prod_range_succ, show 2 * (ℓ + 1) + 1 + N = (2 * ℓ + 2 + N) + 1 by ring,
      Nat.factorial_succ (2 * ℓ + 2 + N)]
    rw [Nat.factorial_succ N] at h
    push_cast at h ⊢
    linear_combination ((ℓ : ℝ) + 1 + 1 + N + (ℓ + 1)) * h

/-- `A(-1/n², ℓ) N! n^{2ℓ+1} = (n+ℓ)!` for `n = ℓ+1+N`. -/
private lemma coulombAProd_hydrogen (ℓ N : ℕ) :
    coulombAProd (-1 / ((ℓ + 1 + N : ℕ) : ℝ) ^ 2) ℓ * N ! * ((ℓ + 1 + N : ℕ) : ℝ) ^ (2 * ℓ + 1) =
      (2 * ℓ + 1 + N)! := by
  have hn : ((ℓ + 1 + N : ℕ) : ℝ) ≠ 0 := by positivity
  have h := prod_range_sq_sub_sq_mul_factorial ℓ N
  have hA : coulombAProd (-1 / ((ℓ + 1 + N : ℕ) : ℝ) ^ 2) ℓ =
      (∏ k ∈ Finset.range (ℓ + 1), (((ℓ + 1 + N : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2)) /
        ((ℓ + 1 + N : ℕ) : ℝ) ^ (2 * (ℓ + 1)) := by
    rw [coulombAProd, pow_mul, show (((ℓ + 1 + N : ℕ) : ℝ) ^ 2) ^ (ℓ + 1) =
      ∏ _k ∈ Finset.range (ℓ + 1), ((ℓ + 1 + N : ℕ) : ℝ) ^ 2 by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
    ring
  rw [hA]
  rw [show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 by ring, pow_succ]
  field_simp
  linear_combination ((ℓ + 1 + N : ℕ) : ℝ) ^ (2 * ℓ + 1) * h

/-- `κ(-1/n², 1) = n`. -/
private lemma coulombKappa_hydrogen {n : ℕ} (hn : 0 < n) :
    coulombKappa (-1 / (n : ℝ) ^ 2) 1 = n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : -1 / (n : ℝ) ^ 2 < 0 := by
    rw [neg_div]; exact neg_neg_of_pos (by positivity)
  simp only [coulombKappa, hε, ↓reduceIte, zero_lt_one]
  congr 1
  rw [neg_div, neg_neg, Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity),
    inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hpos.le]

/-- **DLMF 33.14.14 (second equality)** and §33.14(iv): for `n ≥ ℓ+1`, `s(-1/n²,ℓ;r)` is
`e^{-r/n}` times a polynomial in `r/n`:
`φ_{n,ℓ}(r) = (-1)^{ℓ+1+n} n^{-ℓ-2} ((n-ℓ-1)!/(n+ℓ)!)^{1/2} (2r)^{ℓ+1} e^{-r/n}
L^{(2ℓ+1)}_{n-ℓ-1}(2r/n)`. -/
@[dlmf 33.14.E14, dlmf 33.14.iv]
theorem hydrogenRadial_eq_laguerre {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) (r : ℝ) :
    (hydrogenRadial n ℓ r : ℂ) =
      (((-1) ^ (ℓ + 1 + n) / (n : ℝ) ^ (ℓ + 2) *
        Real.sqrt ((n - ℓ - 1)! / (n + ℓ)!) * (2 * r) ^ (ℓ + 1) * Real.exp (-r / n) : ℝ) : ℂ) *
        laguerrePolynomialL (2 * ℓ + 1) (n - ℓ - 1) (2 * r / n) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show ℓ + 1 + N - ℓ - 1 = N by omega, show ℓ + 1 + N + ℓ = 2 * ℓ + 1 + N by ring]
  set n : ℕ := ℓ + 1 + N with hn_def
  have hn0 : (0 : ℝ) < n := by positivity
  set ε := -1 / (n : ℝ) ^ 2 with hε_def
  have hε0 : ε ≠ 0 := by rw [hε_def]; exact div_ne_zero (by norm_num) (by positivity)
  have hB : coulombBFactor ε ℓ = coulombAProd ε ℓ := by
    have : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have h : ¬ (0 < ε) := by rw [hε_def, neg_div]; linarith
    simp only [coulombBFactor, h, ↓reduceIte]
  have hA := coulombAProd_neg_one_div_sq_nonneg (n := n) (ℓ := ℓ) (by omega)
  have hAe := coulombAProd_hydrogen ℓ N
  rw [← hn_def, ← hε_def] at hAe
  have hf : (coulombEnergyF ε ℓ r : ℂ) = coulombEnergyFKummer (n : ℂ) ℓ r := by
    rw [ofReal_coulombEnergyF hε0]
    rcases coulombKappa_eq_or_eq_neg ε r with h | h
    · rw [h, hε_def, coulombKappa_hydrogen (by omega)]
    · rw [h, coulombEnergyFKummer_neg, hε_def, coulombKappa_hydrogen (by omega)]
  have hK : coulombEnergyFKummer (n : ℂ) ℓ r = (((2 * r) ^ (ℓ + 1) * Real.exp (-r / n) *
      (N ! / (2 * ℓ + 1 + N)!) : ℝ) : ℂ) * laguerrePolynomialL (2 * ℓ + 1) N (2 * r / n) := by
    unfold coulombEnergyFKummer laguerrePolynomialL
    have hM : (ℓ : ℂ) + 1 - n = -(N : ℂ) := by rw [hn_def]; push_cast; ring
    rw [hM, show (2 * ℓ + 1 : ℂ) + 1 = 2 * ℓ + 2 by ring]
    have hP : ((2 * ℓ + 1)! : ℂ) * DLMF.Hypergeometric.pochhammer (2 * ℓ + 2) N =
        (2 * ℓ + 1 + N)! := by
      have := factorial_mul_ascPochhammer ℂ (2 * ℓ + 1) N
      push_cast at this
      rw [show (2 * ℓ + 2 : ℂ) = 2 * ℓ + 1 + 1 by ring]
      exact this
    have h1 : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : ((2 * ℓ + 1 + N)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : (N ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hp0 : DLMF.Hypergeometric.pochhammer (2 * ℓ + 2) N ≠ 0 := by
      intro h; rw [h, mul_zero] at hP; exact h2 hP.symm
    have hp0' : DLMF.Hypergeometric.pochhammer (2 * ((ℓ : ℂ) + 1)) N ≠ 0 := by
      rw [show 2 * ((ℓ : ℂ) + 1) = 2 * ℓ + 2 by ring]; exact hp0
    push_cast
    rw [← hP]
    field_simp
  have hkey : Real.sqrt (2 / (n : ℝ) ^ 3) * Real.sqrt (coulombAProd ε ℓ / 2) *
      (N ! / (2 * ℓ + 1 + N)!) = Real.sqrt (N ! / (2 * ℓ + 1 + N)!) / (n : ℝ) ^ (ℓ + 2) := by
    have hP : (0 : ℝ) < (2 * ℓ + 1 + N)! := by exact_mod_cast Nat.factorial_pos _
    have hN : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos _
    have hq : (0 : ℝ) ≤ N ! / (2 * ℓ + 1 + N)! := by positivity
    calc Real.sqrt (2 / (n : ℝ) ^ 3) * Real.sqrt (coulombAProd ε ℓ / 2) *
          (N ! / (2 * ℓ + 1 + N)!)
        = Real.sqrt (2 / (n : ℝ) ^ 3 * (coulombAProd ε ℓ / 2) *
            (N ! / (2 * ℓ + 1 + N)!) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hq]
      _ = Real.sqrt ((N ! / (2 * ℓ + 1 + N)!) / ((n : ℝ) ^ (ℓ + 2)) ^ 2) := by
          congr 1
          rw [← hAe]
          field_simp
          ring
      _ = _ := by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  rw [hydrogenRadial, hB]
  push_cast
  rw [hf, hK]
  have hk := congrArg (fun x : ℝ => (x : ℂ)) hkey
  push_cast at hk ⊢
  linear_combination ((-1) ^ (ℓ + 1 + n) * (2 * (r : ℂ)) ^ (ℓ + 1) * Complex.exp (-(r : ℂ) / n) *
    laguerrePolynomialL (2 * ℓ + 1) N (2 * r / n)) * hk

/-! ### Orthonormality of the hydrogen radial functions -/

section HydrogenOrthonormality

open Polynomial DLMF.Hypergeometric

/-- `x^k e^{-cx}` is integrable on `(0,∞)` and tends to `0` at `∞`, for `c > 0`. -/
private lemma pow_mul_exp_neg_mul_props (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-c * x)) (Ioi 0) ∧
      Tendsto (fun x : ℝ => x ^ k * Real.exp (-c * x)) atTop (𝓝 0) := by
  constructor
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := c)
      (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) one_pos hc
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one]
  · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 := h.const_mul ((c ^ k)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply, id]
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul, neg_mul]

/-- A polynomial times `e^{-cx}` is integrable on `(0,∞)` and tends to `0` at `∞`, for
`c > 0`. -/
private lemma eval_mul_exp_neg_mul_props (Q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Q.eval x * Real.exp (-c * x)) (Ioi 0) ∧
      Tendsto (fun x : ℝ => Q.eval x * Real.exp (-c * x)) atTop (𝓝 0) := by
  have he : (fun x : ℝ => Q.eval x * Real.exp (-c * x)) = fun x =>
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (x ^ i * Real.exp (-c * x)) := by
    funext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  constructor
  · exact integrable_finsetSum _ fun i _ => ((pow_mul_exp_neg_mul_props i hc).1).const_mul _
  · have := tendsto_finsetSum (Finset.range (Q.natDegree + 1)) fun i _ =>
      ((pow_mul_exp_neg_mul_props i hc).2).const_mul (Q.coeff i)
    simpa using this

/-- The polynomial factor of `φ_{n,ℓ}(r) = Q(r) e^{-r/n}` (from 33.14.14). -/
private def hydrogenPoly (n ℓ : ℕ) : ℝ[X] :=
  C ((-1) ^ (ℓ + 1 + n) / (n : ℝ) ^ (ℓ + 2) * Real.sqrt ((n - ℓ - 1)! / (n + ℓ)!)) *
    (C 2 * X) ^ (ℓ + 1) *
      (laguerreRealPolynomial (2 * ℓ + 1) (n - ℓ - 1)).comp (C (2 / (n : ℝ)) * X)

/-- The hydrogenic radial function agrees with its polynomial evaluation formula. -/
private lemma hydrogenRadial_eq_eval (ℓ : ℕ) {n : ℕ} (hn : ℓ + 1 ≤ n) (r : ℝ) :
    hydrogenRadial n ℓ r = (hydrogenPoly n ℓ).eval r * Real.exp (-r / n) := by
  apply Complex.ofReal_injective
  rw [hydrogenRadial_eq_laguerre hn]
  have hL : laguerrePolynomialL (2 * ℓ + 1) (n - ℓ - 1) (2 * r / n) =
      (((laguerreRealPolynomial (2 * ℓ + 1) (n - ℓ - 1)).eval (2 * r / n) : ℝ) : ℂ) := by
    have h1 := eval_map_laguerreRealPolynomial (2 * ℓ + 1) (n - ℓ - 1) ((2 * r / n : ℝ) : ℂ)
    rw [Polynomial.eval_map, show ((2 * r / n : ℝ) : ℂ) = algebraMap ℝ ℂ (2 * r / n) from rfl,
      Polynomial.eval₂_at_apply] at h1
    rw [show (((laguerreRealPolynomial (2 * ℓ + 1) (n - ℓ - 1)).eval (2 * r / n) : ℝ) : ℂ) =
      algebraMap ℝ ℂ ((laguerreRealPolynomial (2 * ℓ + 1) (n - ℓ - 1)).eval (2 * r / n)) from rfl,
      h1]
    push_cast
    rfl
  rw [hL, hydrogenPoly]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp]
  push_cast
  ring_nf

/-- `φ_{n,ℓ}` has the derivative `(Q' - Q/n) e^{-r/n}`. -/
private lemma hasDerivAt_hydrogenRadial (ℓ : ℕ) {n : ℕ} (hn : ℓ + 1 ≤ n) (r : ℝ) :
    HasDerivAt (hydrogenRadial n ℓ)
      (((hydrogenPoly n ℓ).derivative.eval r - (hydrogenPoly n ℓ).eval r / n) *
        Real.exp (-r / n)) r := by
  have he : hydrogenRadial n ℓ = fun r => (hydrogenPoly n ℓ).eval r * Real.exp (-r / n) :=
    funext (hydrogenRadial_eq_eval ℓ hn)
  rw [he]
  have h1 := (hydrogenPoly n ℓ).hasDerivAt r
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-r / n)) (Real.exp (-r / n) * (-1 / n)) r := by
    have := ((hasDerivAt_id r).neg.div_const (n : ℝ)).exp
    simpa [neg_div] using this
  convert h1.mul h2 using 1
  ring

/-- The radial equation for `φ_{n,ℓ}`: `φ'' = -(ε + 2/r - ℓ(ℓ+1)/r²) φ` with `ε = -1/n²`. -/
private lemma hasDerivAt_deriv_hydrogenRadial (ℓ n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (hydrogenRadial n ℓ))
      (-(-1 / (n : ℝ) ^ 2 + 2 / r - ℓ * (ℓ + 1) / r ^ 2) * hydrogenRadial n ℓ r) r := by
  set K := (-1) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
    Real.sqrt (coulombBFactor (-1 / (n : ℝ) ^ 2) ℓ / 2)
  have he : hydrogenRadial n ℓ = fun r => K * coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ r := rfl
  have hd : deriv (hydrogenRadial n ℓ) = fun r => K *
      deriv (coulombEnergyF (-1 / (n : ℝ) ^ 2) ℓ) r := by
    funext x
    rw [he]
    exact deriv_const_mul K (hasDerivAt_coulombEnergyF _ ℓ x).differentiableAt
  rw [hd]
  have h := ((coulombEnergyF_ode (-1 / (n : ℝ) ^ 2) ℓ hr).2).const_mul K
  convert h using 1
  rw [he]
  ring

/-- `Q(0) = 0`: the polynomial factor of `φ_{n,ℓ}` has the factor `r^{ℓ+1}`. -/
private lemma hydrogenPoly_eval_zero (n ℓ : ℕ) : (hydrogenPoly n ℓ).eval 0 = 0 := by
  simp [hydrogenPoly]

/-- Orthogonality of `φ_{m,ℓ}` and `φ_{n,ℓ}` for `m ≠ n`, from the radial equation. -/
private lemma integral_hydrogenRadial_mul_of_ne {m n ℓ : ℕ} (hm : ℓ + 1 ≤ m) (hn : ℓ + 1 ≤ n)
    (hmn : m ≠ n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial m ℓ r * hydrogenRadial n ℓ r = 0 := by
  set Qm := hydrogenPoly m ℓ
  set Qn := hydrogenPoly n ℓ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set c : ℝ := 1 / m + 1 / n
  have hc : 0 < c := by positivity
  have hexp : ∀ r : ℝ, Real.exp (-r / m) * Real.exp (-r / n) = Real.exp (-c * r) := by
    intro r; rw [← Real.exp_add]; congr 1; simp only [c]; ring
  set R : ℝ[X] := (Qm.derivative - C (1 / (m : ℝ)) * Qm) * Qn -
    Qm * (Qn.derivative - C (1 / (n : ℝ)) * Qn)
  set W : ℝ → ℝ := fun r => deriv (hydrogenRadial m ℓ) r * hydrogenRadial n ℓ r -
    hydrogenRadial m ℓ r * deriv (hydrogenRadial n ℓ) r
  have hW : W = fun r => R.eval r * Real.exp (-c * r) := by
    funext r
    simp only [W, (hasDerivAt_hydrogenRadial ℓ hm r).deriv,
      (hasDerivAt_hydrogenRadial ℓ hn r).deriv, hydrogenRadial_eq_eval ℓ hm,
          hydrogenRadial_eq_eval ℓ hn, R, eval_sub, eval_mul, eval_C,
      ← hexp]
    ring
  set e : ℝ := -1 / (n : ℝ) ^ 2 - -1 / (m : ℝ) ^ 2
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W
      (e * (hydrogenRadial m ℓ x * hydrogenRadial n ℓ x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have h1 := hasDerivAt_deriv_hydrogenRadial ℓ m hx0
    have h2 := (hasDerivAt_hydrogenRadial ℓ hn x)
    rw [← (hasDerivAt_hydrogenRadial ℓ hn x).deriv] at h2
    have h3 := (hasDerivAt_hydrogenRadial ℓ hm x)
    rw [← (hasDerivAt_hydrogenRadial ℓ hm x).deriv] at h3
    have h4 := hasDerivAt_deriv_hydrogenRadial ℓ n hx0
    convert (h1.mul h2).sub (h3.mul h4) using 1
    simp only [e]
    ring
  have hint : IntegrableOn (fun x => e * (hydrogenRadial m ℓ x * hydrogenRadial n ℓ x))
      (Ioi 0) := by
    have : IntegrableOn (fun x => e * ((Qm * Qn).eval x * Real.exp (-c * x))) (Ioi 0) :=
      ((eval_mul_exp_neg_mul_props (Qm * Qn) hc).1).const_mul e
    refine IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi
    simp only [hydrogenRadial_eq_eval ℓ hm, hydrogenRadial_eq_eval ℓ hn, eval_mul, ← hexp]
    ring
  have hlim : Tendsto W atTop (𝓝 0) := by
    rw [hW]; exact (eval_mul_exp_neg_mul_props R hc).2
  have hcont : ContinuousWithinAt W (Ici 0) 0 := by
    rw [hW]
    exact (R.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      |>.continuousWithinAt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hW0 : W 0 = 0 := by
    rw [hW]; simp [R, hydrogenPoly_eval_zero, Qm, Qn]
  rw [hW0, sub_zero, integral_const_mul] at hFTC
  have he : e ≠ 0 := by
    simp only [e]
    intro h
    have : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by field_simp at h; linarith
    have : (m : ℝ) = n := by
      have := (sq_eq_sq₀ hm0.le hn0.le).mp this; exact this
    exact hmn (by exact_mod_cast this)
  exact (mul_eq_zero.mp hFTC).resolve_left he

/-- `∫₀^∞ (L_N^{(α)})² x^{α+1} e^{-x} dx = (2N+α+1) Γ(N+α+1)/N!`. -/
private lemma integral_laguerrePolynomialL_sq_mul_id {α : ℝ} (hα : -1 < α) (N : ℕ) :
    ∫ x : ℝ in Ioi 0, laguerrePolynomialL α N x * laguerrePolynomialL α N x * (x : ℂ) *
      (x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ)) =
      (2 * N + α + 1) * Gamma (N + α + 1) / N ! := by
  set a : ℕ → ℂ := fun j => pochhammer ((α : ℂ) + 1) N / N ! * kummerMCoeff (-(N : ℂ)) (α + 1) j
  have hexp : (fun x : ℝ => laguerrePolynomialL α N x * laguerrePolynomialL α N x * (x : ℂ) *
      (x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ))) = fun x : ℝ => ∑ j ∈ Finset.range (N + 1),
        a j * (laguerrePolynomialL α N x * (x : ℂ) ^ (j + 1) * (x : ℂ) ^ (α : ℂ) *
            exp (-(x : ℂ))) := by
    funext x
    have h := laguerrePolynomialL_eq_sum_coeff (α : ℂ) N x
    calc _ = (laguerrePolynomialL α N x * (x : ℂ) * (x : ℂ) ^ (α : ℂ) * exp (-(x : ℂ))) *
          ∑ j ∈ Finset.range (N + 1), a j * (x : ℂ) ^ j := by
          rw [← h]; ring
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum _ (fun j _ =>
    (integrable_laguerrePolynomialL_mul_monomial hα N (j + 1)).const_mul _)]
  simp_rw [integral_const_mul, integral_laguerrePolynomialL_mul_monomial hα]
  have hc : ∀ j : ℕ, (α : ℂ) + 1 ≠ -j := Complex.ne_neg_natCast_of_re_pos (by
    simp only [add_re, ofReal_re, one_re]; linarith)
  have hG : ∀ k : ℕ, (α : ℂ) + k + 1 ≠ 0 := fun k h => by
    have := congrArg Complex.re h
    simp at this
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  rcases N with _ | M
  · simp [a, kummerMCoeff, pochhammer_zero]
    exact Gamma_add_one _ (by simpa using hG 0)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
      have hj := Finset.mem_range.mp hj
      rw [show ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) from rfl]
      simp only [pochhammer_neg_coe_nat,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j + 1 < M + 1)]
      simp)]
    have hp := pochhammer_ne_zero_of_not_neg_nat hc M
    have g1 : Gamma ((α : ℂ) + ((M + 1 : ℕ) : ℂ) + 1) = (α + M + 1) * Gamma (α + M + 1) := by
      rw [show (α : ℂ) + ((M + 1 : ℕ) : ℂ) + 1 = (α + M + 1) + 1 by push_cast; ring]
      exact Gamma_add_one _ (hG M)
    have g2 : Gamma ((α : ℂ) + ((M + 1 + 1 : ℕ) : ℂ) + 1) =
        (α + M + 2) * ((α + M + 1) * Gamma (α + M + 1)) := by
      rw [show (α : ℂ) + ((M + 1 + 1 : ℕ) : ℂ) + 1 = (α + ((M + 1 : ℕ) : ℂ) + 1) + 1 by
        push_cast; ring, Gamma_add_one _ (hG (M + 1)), g1]
      push_cast; ring
    have g0 : Gamma (((M + 1 : ℕ) : ℂ) + α + 1) = (α + M + 1) * Gamma (α + M + 1) := by
      rw [← g1]; congr 1; ring
    have d1 : (M + 1).descFactorial M = (M + 1)! := by
      have := Nat.factorial_mul_descFactorial (show M ≤ M + 1 by omega)
      rw [show M + 1 - M = 1 by omega] at this
      simpa using this
    have d2 : (M + 1 + 1).descFactorial (M + 1) = (M + 2)! := by
      have := Nat.factorial_mul_descFactorial (show M + 1 ≤ M + 1 + 1 by omega)
      rw [show M + 1 + 1 - (M + 1) = 1 by omega] at this
      simpa using this
    have p1 : pochhammer (-((M + 1 : ℕ) : ℂ)) M = (-1) ^ M * ((M + 1)! : ℂ) := by
      rw [pochhammer_neg_coe_nat, d1]
    have p2 : pochhammer (-((M + 1 : ℕ) : ℂ)) (M + 1) = (-1) ^ (M + 1) * ((M + 1)! : ℂ) := by
      rw [pochhammer_neg_coe_nat, Nat.descFactorial_self]
    have p3 : pochhammer (-((M + 1 + 1 : ℕ) : ℂ)) (M + 1) = (-1) ^ (M + 1) * ((M + 2)! : ℂ) := by
      rw [pochhammer_neg_coe_nat, d2]
    simp only [a, kummerMCoeff, p1, p2, p3, g1, g2, g0, pochhammer_succ _ M]
    have hpa : (α : ℂ) + 1 + M ≠ 0 := by
      have := hG M; rwa [add_right_comm] at this
    push_cast [Nat.factorial_succ]
    field_simp
    ring_nf
    rw [Even.neg_one_pow ⟨M, by ring⟩]
    ring

/-- `∫₀^∞ φ_{n,ℓ}² = 1`, by the substitution `x = 2r/n` and the Laguerre moment above. -/
private lemma integral_hydrogenRadial_sq {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial n ℓ r * hydrogenRadial n ℓ r = 1 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hn0 : (0 : ℝ) < ((ℓ + 1 + N : ℕ) : ℝ) := by positivity
  set m : ℝ := ((ℓ + 1 + N : ℕ) : ℝ) with hm
  set K : ℝ := (-1) ^ (ℓ + 1 + (ℓ + 1 + N)) / m ^ (ℓ + 2) *
    Real.sqrt ((ℓ + 1 + N - ℓ - 1)! / (ℓ + 1 + N + ℓ)!) with hK
  clear_value m
  set g : ℝ → ℂ := fun x => laguerrePolynomialL ((2 * ℓ + 1 : ℝ) : ℂ) N x *
    laguerrePolynomialL ((2 * ℓ + 1 : ℝ) : ℂ) N x * (x : ℂ) * (x : ℂ) ^ (((2 * ℓ + 1 : ℝ)) : ℂ) *
      exp (-(x : ℂ)) with hg
  have hpt : ∀ r : ℝ, ((hydrogenRadial (ℓ + 1 + N) ℓ r * hydrogenRadial (ℓ + 1 + N) ℓ r : ℝ) : ℂ) =
      ((K ^ 2 * m ^ (2 * ℓ + 2) : ℝ) : ℂ) * g ((2 / m) * r) := by
    intro r
    have h := hydrogenRadial_eq_laguerre hn r
    rw [← hm, ← hK] at h
    rw [show ℓ + 1 + N - ℓ - 1 = N by omega] at h
    set x := 2 / m * r with hx
    have hL : (2 * (r : ℂ) / ((ℓ + 1 + N : ℕ) : ℂ)) = (x : ℂ) := by
      rw [hx, hm]; push_cast; ring
    have h2r : 2 * r = m * x := by rw [hx]; field_simp
    have hE : Real.exp (-r / m) * Real.exp (-r / m) = Real.exp (-x) := by
      rw [← Real.exp_add, hx]; congr 1; ring
    rw [hL, h2r] at h
    rw [Complex.ofReal_mul, h, hg]
    simp only
    rw [show (((2 * ℓ + 1 : ℝ)) : ℂ) = ((2 * ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← hE]
    push_cast
    ring
  have hK2 : K ^ 2 = (N ! : ℝ) / ((2 * ℓ + 1 + N)! : ℝ) / m ^ (2 * ℓ + 4) := by
    rw [hK, show ℓ + 1 + N - ℓ - 1 = N by omega, show ℓ + 1 + N + ℓ = 2 * ℓ + 1 + N by ring,
      mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      Even.neg_one_pow ⟨ℓ + 1 + (ℓ + 1 + N), by ring⟩, ← pow_mul]
    ring_nf
  have hJ := integral_laguerrePolynomialL_sq_mul_id (α := 2 * ℓ + 1)
    (by have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith) N
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 (by positivity : 0 < 2 / m), mul_zero,
    hg, hJ, show (N : ℂ) + (((2 * ℓ + 1 : ℝ)) : ℂ) + 1 = ((2 * ℓ + 1 + N : ℕ) : ℂ) + 1 by
      push_cast; ring, Complex.Gamma_nat_eq_factorial, hK2]
  have hm' : (m : ℂ) = ((ℓ + 1 + N : ℕ) : ℂ) := by rw [hm]; norm_cast
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hf1 : (N ! : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hf2 : ((2 * ℓ + 1 + N)! : ℂ) ≠ 0 := by exact_mod_cast (2 * ℓ + 1 + N).factorial_ne_zero
  simp only [Complex.real_smul]
  push_cast
  field_simp
  rw [hm']
  push_cast
  ring

end HydrogenOrthonormality

/-- **DLMF 33.14.15**: `∫₀^∞ φ_{m,ℓ}(r) φ_{n,ℓ}(r) dr = δ_{m,n}` for `m, n ≥ ℓ+1`. -/
@[dlmf 33.14.E15]
theorem hydrogenRadial_orthonormal {m n ℓ : ℕ} (hm : ℓ + 1 ≤ m) (hn : ℓ + 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), hydrogenRadial m ℓ r * hydrogenRadial n ℓ r = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    exact integral_hydrogenRadial_sq hm
  · exact integral_hydrogenRadial_mul_of_ne hm hn h

/-- The bound-state radial functions belong to the real Hilbert space on the positive half-line. -/
private lemma memLp_hydrogenRadial {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    MemLp (hydrogenRadial n ℓ) 2 (volume.restrict (Ioi 0)) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := funext (hydrogenRadial_eq_eval ℓ hn)
  rw [he]
  have hc : Continuous (fun r : ℝ => (hydrogenPoly n ℓ).eval r * Real.exp (-r / n)) :=
    (hydrogenPoly n ℓ).continuous.mul
      (Real.continuous_exp.comp ((continuous_id (X := ℝ)).neg.div_const (n : ℝ)))
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have hi := (eval_mul_exp_neg_mul_props (hydrogenPoly n ℓ ^ 2)
    (div_pos zero_lt_two hn₀)).1
  refine hi.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [Polynomial.eval_pow, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- The regular solution bound and the bound-state normalization give a summable
majorant proportional to `r` near the origin. -/
private lemma exists_abs_hydrogenRadial_le_mul (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ℓ + 1 ≤ n → ∀ r ∈ Icc (0 : ℝ) 1,
      |hydrogenRadial n ℓ r| ≤ C * (n : ℝ) ^ (-3 / 2 : ℝ) * r := by
  obtain ⟨C, hC, hF⟩ := exists_abs_coulombEnergyF_le_mul ℓ
  refine ⟨C, hC, ?_⟩
  intro n hn r hr
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0 : ℝ) < n := by linarith
  let ε : ℝ := -1 / (n : ℝ) ^ 2
  have hε₀ : ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have he : |ε| ≤ 1 := by
    rw [abs_of_nonpos hε₀]
    dsimp [ε]
    rw [neg_div, neg_neg]
    exact div_le_one_of_le₀ (one_le_pow₀ hn₁) (by positivity)
  have hB : coulombBFactor ε ℓ ≤ 1 := by
    rw [coulombBFactor, ite_eq_right (not_lt.mpr hε₀), coulombAProd]
    apply Finset.prod_le_one₀
    · intro k hk
      have hk₁ : (k : ℝ) ≤ n := by
        exact_mod_cast (lt_of_lt_of_le (Finset.mem_range.mp hk) hn).le
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hk₁ 2
      dsimp [ε]
      rw [neg_div, neg_mul, div_mul_eq_mul_div, one_mul, ← sub_eq_add_neg, sub_nonneg]
      exact div_le_one_of_le₀ hsq (by positivity)
    · intro k _
      have : ε * (k : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε₀ (by positivity)
      linarith
  have hsqrt : Real.sqrt (2 / (n : ℝ) ^ 3) * Real.sqrt (coulombBFactor ε ℓ / 2) ≤
      (n : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have harg : 2 / (n : ℝ) ^ 3 * (coulombBFactor ε ℓ / 2) ≤ 1 / (n : ℝ) ^ 3 := by
      calc 2 / (n : ℝ) ^ 3 * (coulombBFactor ε ℓ / 2) ≤
              2 / (n : ℝ) ^ 3 * (1 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB (by norm_num)) (by positivity)
        _ = 1 / (n : ℝ) ^ 3 := by ring
    refine (Real.sqrt_le_sqrt harg).trans_eq ?_
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn₀.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hn₀.le]
    norm_num
  change |(-1 : ℝ) ^ (ℓ + 1 + n) * Real.sqrt (2 / (n : ℝ) ^ 3) *
    Real.sqrt (coulombBFactor ε ℓ / 2) * coulombEnergyF ε ℓ r| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ (n : ℝ) ^ (-3 / 2 : ℝ) * (C * r) :=
    mul_le_mul hsqrt (hF ε he r hr) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **DLMF §33.14(iv)**: the functions `φ_{n,ℓ}`, `n ≥ ℓ+1`, do not form a complete orthonormal
system of `L²(0,∞)`: some nonzero square-integrable function is orthogonal to all of them. -/
@[dlmf 33.14.iv]
theorem hydrogenRadial_not_complete (ℓ : ℕ) :
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioi 0)) ∧ ¬ (g =ᵐ[volume.restrict (Ioi 0)] 0) ∧
      ∀ n, ℓ + 1 ≤ n → ∫ r in Ioi (0 : ℝ), hydrogenRadial n ℓ r * g r = 0 := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let radial : ℕ → ℝ → ℝ := fun k => hydrogenRadial (ℓ + 1 + k) ℓ
  have hRadial (k : ℕ) : MemLp (radial k) 2 μ := memLp_hydrogenRadial (by omega)
  let v : ℕ → Lp ℝ 2 μ := fun k => (hRadial k).toLp (radial k)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have he : (∫ r, inner ℝ (v i r) (v j r) ∂μ) = ∫ r, radial i r * radial j r ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hRadial i).coeFn_toLp, (hRadial j).coeFn_toLp] with r hi hj
      change v i r = radial i r at hi
      change v j r = radial j r at hj
      rw [hi, hj, RCLike.inner_apply]
      simp [mul_comm]
    rw [he]
    simpa only [μ, radial, Nat.add_left_cancel_iff] using
      (hydrogenRadial_orthonormal (m := ℓ + 1 + i) (n := ℓ + 1 + j) (by omega) (by omega))
  let W := Submodule.span ℝ (Set.range v)
  have hproper : Wᗮ ≠ ⊥ := by
    intro hbot
    let basis := HilbertBasis.mkOfOrthogonalEqBot hv hbot
    have hb : (basis : ℕ → Lp ℝ 2 μ) = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hbot
    -- Completeness would give a bound-state expansion of the interval indicator in `L²`.
    let f : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun _ => 1
    have hf : MemLp f 2 μ := by
      refine memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (Or.inr ?_)
      exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (Measure.restrict_apply_le _ _)
    let x := hf.toLp f
    let c : ℕ → ℝ := fun k => basis.repr x k
    let w : ℕ → ℝ := fun k => ((ℓ + 1 + k : ℕ) : ℝ) ^ (-3 / 2 : ℝ)
    have hsum : Summable w := by
      simpa only [w, Nat.add_comm (ℓ + 1)] using
        (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-3 / 2 : ℝ)) (ℓ + 1)).2
          (Real.summable_nat_rpow.2 (by norm_num))
    have hw (k : ℕ) : 0 ≤ w k := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc (k : ℕ) : |c k| ≤ ‖x‖ := by
      have h := abs_real_inner_le_norm (basis k) x
      simpa only [c, basis.repr_apply_apply, basis.orthonormal.norm_eq_one, one_mul] using h
    let S : ℕ → Lp ℝ 2 μ := fun N => ∑ k ∈ Finset.range N, c k • v k
    have hlim : Tendsto S atTop (𝓝 x) := by
      have h := (basis.hasSum_repr x).tendsto_sum_nat
      simpa only [S, c, hb] using h
    obtain ⟨sequence, -, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hS : ∀ᵐ r ∂μ, ∀ N, S N r = ∑ k ∈ Finset.range N, c k * radial k r := by
      refine ae_all_iff.2 fun N => ?_
      have hAEv := ae_all_iff.2 fun k => (hRadial k).coeFn_toLp
      have hAEc := ae_all_iff.2 fun k => Lp.coeFn_smul (c k) (v k)
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun k => c k • v k), hAEv, hAEc]
        with r hS hr hsmul
      change S N r = _ at hS
      rw [hS]
      apply Finset.sum_congr rfl
      intro k _
      have hvr : v k r = radial k r := hr k
      have hcr : (c k • v k) r = c k * v k r := hsmul k
      rw [hcr, hvr]
    obtain ⟨C, hC, hbound⟩ := exists_abs_hydrogenRadial_le_mul ℓ
    let bound := ‖x‖ * C * (∑' k, w k)
    have hbound₀ : 0 ≤ bound := by
      exact mul_nonneg (mul_nonneg (norm_nonneg _) hC) (tsum_nonneg hw)
    -- The partial sums vanish at least linearly at the origin, with a bound uniform in `N`.
    have hnear : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) 1 → 1 ≤ bound * r := by
      filter_upwards [hAE, hS, hf.coeFn_toLp] with r hlimr hr hx hrI
      have hx1 : x r = 1 := hx.trans (indicator_of_mem hrI _)
      have hlimNorm := (continuous_norm.tendsto (x r)).comp hlimr
      have hlimOne : Tendsto (fun n => ‖S (sequence n) r‖) atTop (𝓝 (1 : ℝ)) := by
        simpa [hx1, Function.comp_def] using hlimNorm
      have hr₀ := (mem_Ioc.mp hrI).1.le
      apply le_of_tendsto hlimOne
      apply Eventually.of_forall
      intro N
      rw [hr]
      calc ‖∑ k ∈ Finset.range (sequence N), c k * radial k r‖ ≤
            ∑ k ∈ Finset.range (sequence N), ‖c k * radial k r‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (sequence N), (‖x‖ * C * r) * w k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |c k| * |radial k r| ≤ ‖x‖ * (C * w k * r) :=
            mul_le_mul (hc k) (hbound _ (by omega) r ⟨hr₀, hrI.2⟩) (abs_nonneg _) (norm_nonneg _)
            _ = _ := by ring
        _ ≤ bound * r := by
          rw [← Finset.mul_sum]
          calc _ ≤ (‖x‖ * C * r) * (∑' k, w k) :=
            mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun k _ => hw k)) (by positivity)
            _ = _ := by dsimp [bound]; ring
    let δ : ℝ := (bound + 1)⁻¹
    have hδ₀ : 0 < δ := by dsimp [δ]; positivity
    have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hout : ∀ᵐ r ∂μ, r ∉ Ioo 0 δ := by
      filter_upwards [hnear] with r hnear_r hr
      have hle := hnear_r ⟨hr.1, hr.2.le.trans hδ₁⟩
      have hlt : bound * r < 1 := by
        have hδ : δ * (bound + 1) = 1 := inv_mul_cancel₀ (by positivity)
        nlinarith [mul_lt_mul_of_pos_right hr.2 (show 0 < bound + 1 by linarith)]
      exact (not_lt_of_ge hle) hlt
    have hnull : μ (Ioo 0 δ) = 0 := by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hout
    have hpos : μ (Ioo 0 δ) ≠ 0 := by
      dsimp [μ]
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hδ₀).ne'
    exact hpos hnull
  obtain ⟨g, hg, hg₀⟩ := (Submodule.ne_bot_iff Wᗮ).mp hproper
  refine ⟨g, Lp.memLp g, fun he => hg₀ (Lp.ext (he.trans (Lp.coeFn_zero ℝ 2 μ).symm)), ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := (W.mem_orthogonal g).mp hg (v k) (Submodule.subset_span ⟨k, rfl⟩)
  rw [L2.inner_def] at h
  have he : (∫ r, inner ℝ (v k r) (g r) ∂μ) = ∫ r, radial k r * g r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(hRadial k).coeFn_toLp] with r hr
    change v k r = radial k r at hr
    rw [hr, RCLike.inner_apply]
    simp [mul_comm]
  rwa [he] at h

/-! ### Wronskians -/

/-- **DLMF 33.14.16**: `𝒲{h, f} = h f' - h' f = 2/π` for `r ≠ 0`. -/
@[dlmf 33.14.E16]
theorem coulomb_wronskian_hf (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    coulombEnergyH ε ℓ r * deriv (coulombEnergyF ε ℓ) r - deriv (coulombEnergyH ε ℓ) r *
        coulombEnergyF ε ℓ r =
      2 / π := by
  sorry

/-- The derivative of a real function viewed as a complex-valued function. -/
theorem deriv_ofReal_comp_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ => (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt, ofReal_zero]
    intro h
    have := reCLM.differentiableAt.comp x h
    exact hf (this.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp))

/-- For real `B ≠ 0`, the principal powers `(2B)^{-1/2} (B/2)^{1/2}` multiply to `1/2`. -/
theorem cpow_neg_half_mul_cpow_half {B : ℝ} (hB : B ≠ 0) :
    ((2 * B : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * ((B / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
  have h2B : ((2 * B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hB
  have hB2 : ((B / 2 : ℝ) : ℂ) = ((2 * B : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have h4 : ((2 * B : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) ≠ 0 := mul_ne_zero h2B (by norm_num)
  rw [cpow_def_of_ne_zero h2B, cpow_def_of_ne_zero (hB2 ▸ h4), hB2,
    log_mul_ofReal _ (by norm_num) _ h2B, ← exp_add]
  rw [show log ((2 * B : ℝ) : ℂ) * -(1 / 2) + (((Real.log (1 / 4) : ℝ) : ℂ) +
      log ((2 * B : ℝ) : ℂ)) * (1 / 2) = ((Real.log (1 / 4) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp, show Real.log (1 / 4) / 2 = -Real.log 2 by
      rw [show (1 / 4 : ℝ) = 2⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]; push_cast; ring,
    Real.exp_neg, Real.exp_log two_pos]
  push_cast; ring

/-- **DLMF 33.14.16**: `𝒲{c, s} = 1/π` for `r ≠ 0`, whenever `B(ε,ℓ) ≠ 0` (for `B < 0` both
`s` and `c` are imaginary and the principal powers multiply to `1/2`). -/
@[dlmf 33.14.E16]
theorem coulomb_wronskian_cs {ε : ℝ} {ℓ : ℕ} (hB : coulombBFactor ε ℓ ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    coulombEnergyC ε ℓ r * deriv (coulombEnergyS ε ℓ) r - deriv (coulombEnergyC ε ℓ) r *
        coulombEnergyS ε ℓ r =
      1 / π := by
  have hS : coulombEnergyS ε ℓ = fun x => ((coulombBFactor ε ℓ / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((coulombEnergyF ε ℓ x : ℝ) : ℂ) := rfl
  have hC : coulombEnergyC ε ℓ = fun x => ((2 * coulombBFactor ε ℓ : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) *
      ((coulombEnergyH ε ℓ x : ℝ) : ℂ) := rfl
  rw [hS, hC, deriv_const_mul_field', deriv_const_mul_field']
  beta_reduce
  rw [deriv_ofReal_comp_eq, deriv_ofReal_comp_eq]
  have hK := cpow_neg_half_mul_cpow_half hB
  have hW := congrArg (fun x : ℝ => (x : ℂ)) (coulomb_wronskian_hf ε ℓ hr)
  push_cast at hW
  linear_combination (((2 * coulombBFactor ε ℓ : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) *
    ((coulombBFactor ε ℓ / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * hW + (2 / π : ℂ) * hK

end DLMF.Coulomb
