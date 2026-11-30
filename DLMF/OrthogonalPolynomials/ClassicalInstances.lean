/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.General
public import DLMF.OrthogonalPolynomials.JacobiDiscriminant
public import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
public import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
public import DLMF.OrthogonalPolynomials.Basic.General
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.RealPochhammer
public import DLMF.OrthogonalPolynomials.ClassicalWeights

/-!
# The classical families as instances of the general theory

`IsOrthogonalPolynomials μ p` (`General.lean`) is instantiated for the Jacobi, Laguerre and
Hermite polynomials, and also for the Gegenbauer, Legendre and Chebyshev `T` polynomials, with
`μ` the weight measure `(volume.restrict I).withDensity w`. The weight measures, the general
facts on zeros and the Laguerre and Hermite instances live in
`DLMF.OrthogonalPolynomials.ClassicalWeights`.

## Main definitions

* `jacobiWeight`: the Jacobi weight.
* `jacobiRealPolynomial`, `ultrasphericalRealPolynomial`: the Jacobi and Gegenbauer polynomials
  as real polynomials.

## Main results

* `jacobi_isOrthogonalPolynomials`, `ultrasph_isOrthogonalPolynomials`,
  `legendre_isOrthogonalPolynomials`, `chebyshevT_isOrthogonalPolynomials`: the instances.
* `jacobiPolynomialP_zeros_Ioo`, `ultrasphericalPolynomial_zeros_Ioo`,
  `legendrePolynomialP_zeros_Ioo`, `chebyshevT_zeros_Ioo`: the zeros are real, simple and in the
  interval of orthogonality (DLMF §18.16).
* `jacobi_gauss_quadrature`, `laguerre_gauss_quadrature`, `hermite_gauss_quadrature`: Gauss
  quadrature for each family.
* `jacobi_christoffel_darboux`, `laguerre_christoffel_darboux`, `hermite_christoffel_darboux`:
  the Christoffel–Darboux formula for each family.
* `IsOrthogonalPolynomials.ae_eq_zero_of_forall_integral_mul_eq_zero`: completeness under a
  finite exponential moment, from Tau Ceti's moment determinacy.
* `jacobiPolynomialP_complete`, `laguerrePolynomialL_complete`, `hermitePolynomialH_complete`,
  `ultrasphericalPolynomial_complete`: completeness of the classical families in `L²` (DLMF
  §18.18(i)).

## Implementation notes

The Gegenbauer instance requires `λ > -1/2`, `λ ≠ 0`.
-/

public section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Nat

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-! ### Jacobi polynomials -/

/-- The real coefficients of `P_n^{(α,β)}` in powers of `(x - 1)/2`. -/
@[expose]
def jacobiCoeffR (α β : ℝ) (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (n + α + β + 1) * (ascPochhammer ℝ (n - k)).eval (α + k + 1) /
    ((k ! : ℝ) * (n - k)!)

/-- `jacobiCoeffR` unfolds to its defining formula. -/
theorem jacobiCoeffR_def (α β : ℝ) (n k : ℕ) :
    jacobiCoeffR α β n k =
      (ascPochhammer ℝ k).eval (n + α + β + 1) * (ascPochhammer ℝ (n - k)).eval (α + k + 1) /
          ((k ! : ℝ) * (n - k)!) := rfl

/-- `P_n^{(α,β)}` as a real polynomial. -/
@[expose]
def jacobiRealPolynomial (α β : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (jacobiCoeffR α β n k) * (C (1 / 2 : ℝ) * (X - C 1)) ^ k

/-- `jacobiRealPolynomial` unfolds to its defining formula. -/
theorem jacobiRealPolynomial_def (α β : ℝ) (n : ℕ) :
    jacobiRealPolynomial α β n =
      ∑ k ∈ Finset.range (n + 1), C (jacobiCoeffR α β n k) * (C (1 / 2 : ℝ) * (X - C 1)) ^ k := rfl

/-- The real Jacobi coefficients, cast to `ℂ`, are the coefficients
`JacobiDiscriminant.jacobiCoefficient`. -/
theorem jacobiCoeffR_ofReal (α β : ℝ) (n k : ℕ) :
    ((jacobiCoeffR α β n k : ℝ) : ℂ) = JacobiDiscriminant.jacobiCoefficient α β n k := by
  rw [JacobiDiscriminant.jacobiCoefficient,
    show (n : ℂ) + α + β + 1 = ((n + α + β + 1 : ℝ) : ℂ) by push_cast; ring,
    show (α : ℂ) + k + 1 = ((α + k + 1 : ℝ) : ℂ) by push_cast; ring,
    pochhammer_ofReal_eq_eval, pochhammer_ofReal_eq_eval,
    jacobiCoeffR]
  push_cast
  ring

/-- The complexification of the real Jacobi polynomial is `JacobiDiscriminant.jacobiPolynomial`. -/
theorem map_jacobiRealPolynomial (α β : ℝ) (n : ℕ) :
    (jacobiRealPolynomial α β n).map (algebraMap ℝ ℂ) =
        JacobiDiscriminant.jacobiPolynomial α β n := by
  rw [jacobiRealPolynomial, JacobiDiscriminant.jacobiPolynomial, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X]
  rw [show algebraMap ℝ ℂ (jacobiCoeffR α β n k) = ((jacobiCoeffR α β n k : ℝ) : ℂ) from rfl,
    jacobiCoeffR_ofReal]
  norm_num

/-- For `α > -1` the complexified real Jacobi polynomial evaluates to `P_n^{(α,β)}(z)`. -/
theorem eval_map_jacobiRealPolynomial {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (z : ℂ) :
    ((jacobiRealPolynomial α β n).map (algebraMap ℝ ℂ)).eval z = jacobiPolynomialP α β n z := by
  rw [map_jacobiRealPolynomial, JacobiDiscriminant.eval_jacobiPolynomial (by simpa using hα)]

/-- At a real point the real Jacobi polynomial agrees with `P_n^{(α,β)}`. -/
theorem eval_jacobiRealPolynomial {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) (x : ℝ) :
    (((jacobiRealPolynomial α β n).eval x : ℝ) : ℂ) = jacobiPolynomialP α β n x := by
  rw [← eval_map_ofReal, eval_map_jacobiRealPolynomial hα]

/-- For `α, β > -1` the leading Jacobi coefficient is nonzero. -/
theorem jacobiCoeffR_self_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiCoeffR α β n n ≠ 0 := by
  have hp : 0 < (ascPochhammer ℝ n).eval (n + α + β + 1) := by
    rcases n with _ | n
    · simp
    · exact ascPochhammer_pos _ _ (by push_cast; linarith)
  unfold jacobiCoeffR
  simp only [Nat.sub_self, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero,
    Nat.cast_one]
  exact div_ne_zero hp.ne' (by exact_mod_cast n.factorial_ne_zero)

/-- For real `α, β > -1`, `jacobiPolynomial α β n` has degree `n` and the expected leading
coefficient. -/
theorem jacobiPolynomial_ofReal_natDegree_lc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (JacobiDiscriminant.jacobiPolynomial α β n).natDegree = n ∧
      (JacobiDiscriminant.jacobiPolynomial α β n).leadingCoeff =
          JacobiDiscriminant.jacobiCoefficient α β n n * (1 / 2) ^ n :=
  JacobiDiscriminant.jacobiPolynomial_natDegree_lc _ _ n (by
    rw [← jacobiCoeffR_ofReal]
    exact_mod_cast jacobiCoeffR_self_ne_zero hα hβ n)

/-- For `α, β > -1` the real Jacobi polynomial has degree `n`. -/
theorem jacobiRealPolynomial_natDegree {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiRealPolynomial α β n).natDegree = n := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, map_jacobiRealPolynomial]
  exact (jacobiPolynomial_ofReal_natDegree_lc hα hβ n).1

/-- For `α, β > -1` the real Jacobi polynomial is nonzero. -/
theorem jacobiRealPolynomial_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiRealPolynomial α β n ≠ 0 := fun h0 => by
  have hlc := (jacobiPolynomial_ofReal_natDegree_lc hα hβ n).2
  rw [← map_jacobiRealPolynomial, h0, Polynomial.map_zero, leadingCoeff_zero, ← jacobiCoeffR_ofReal]
    at hlc
  have := jacobiCoeffR_self_ne_zero hα hβ n
  have h2 : ((jacobiCoeffR α β n n : ℝ) : ℂ) * (1 / 2) ^ n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast this) (by norm_num)
  exact h2 hlc.symm

/-- The Jacobi weight `(1-x)^α (1+x)^β`. -/
@[expose]
def jacobiWeight (α β : ℝ) (x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β

/-- `jacobiWeight` unfolds to its defining formula. -/
theorem jacobiWeight_def (α β : ℝ) (x : ℝ) :
    jacobiWeight α β x = (1 - x) ^ α * (1 + x) ^ β := rfl

/-- `jacobiMeasure` (`Classical.lean`) is the weight measure of `jacobiWeight`. -/
theorem jacobiMeasure_eq_weightMeasure (α β : ℝ) :
    jacobiMeasure α β = weightMeasure (Ioo (-1) 1) (jacobiWeight α β) := rfl

/-- For `α, β > -1` the Jacobi weight is integrable on `[-1, 1]`. -/
theorem intervalIntegrable_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ => (1 + x) ^ β) volume (-1) 0 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := 1)).comp_add_right 1
    simpa [add_comm] using this
  have h2 : ContinuousOn (fun x : ℝ => (1 - x) ^ α) (uIcc (-1) 0) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_
    rw [uIcc_of_le (by norm_num)] at hx
    linarith [hx.2]
  have h3 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ α) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hα (a := 1) (b := 0)).comp_sub_left 1
    simpa using this
  have h4 : ContinuousOn (fun x : ℝ => (1 + x) ^ β) (uIcc 0 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_
    rw [uIcc_of_le (by norm_num)] at hx
    linarith [hx.1]
  exact (h1.continuousOn_mul h2).trans (h3.mul_continuousOn h4)

/-- For `α, β > -1`, every polynomial times the Jacobi weight is integrable on `(-1, 1)`. -/
theorem integrableOn_eval_mul_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (q : ℝ[X]) :
    IntegrableOn (fun x => q.eval x * jacobiWeight α β x) (Ioo (-1) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    ((intervalIntegrable_jacobiWeight hα hβ).continuousOn_mul q.continuous.continuousOn)

/-- The Jacobi polynomials are orthogonal for `(1-x)^α (1+x)^β dx`. -/
theorem jacobi_isOrthogonalPolynomials {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalPolynomials (jacobiMeasure α β) (jacobiRealPolynomial α β) := by
  rw [jacobiMeasure_eq_weightMeasure]
  refine isOrthogonalPolynomials_weightMeasure measurableSet_Ioo (by simp) (by fun_prop)
    (fun x hx => mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
      (Real.rpow_pos_of_pos (by linarith [hx.1]) _))
    (integrableOn_eval_mul_jacobiWeight hα hβ) (jacobiRealPolynomial_natDegree hα hβ)
    (jacobiRealPolynomial_ne_zero hα hβ) fun m n hmn => ?_
  have horth := jacobiPolynomialP_orthogonal (α := α) (β := β) hα hβ hmn
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at horth
  have hc : (∫ x in Ioo (-1 : ℝ) 1, (((jacobiRealPolynomial α β m).eval x *
      (jacobiRealPolynomial α β n).eval x * jacobiWeight α β x : ℝ) : ℂ)) = 0 := by
    rw [← horth]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [jacobiWeight]
    push_cast
    rw [eval_jacobiRealPolynomial hα, eval_jacobiRealPolynomial hα,
      Complex.ofReal_cpow (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x),
      Complex.ofReal_cpow (by linarith [hx.1] : (0 : ℝ) ≤ 1 + x)]
    push_cast
    ring
  rw [integral_complex_ofReal] at hc
  exact_mod_cast hc

/-- The zeros of `P_n^{(α,β)}` are real, simple and lie in `(-1,1)` (DLMF §18.16(i)). -/
theorem jacobiPolynomialP_zeros_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1) 1) ∧
      ∀ z : ℂ, jacobiPolynomialP α β n z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  have h := jacobi_isOrthogonalPolynomials hα hβ
  obtain ⟨x, hx, hmem, hz⟩ := h.exists_strictMono_roots n
  have hae : ∀ᵐ x ∂jacobiMeasure α β, x ∈ Ioo (-1 : ℝ) 1 :=
    ae_weightMeasure_mem measurableSet_Ioo (jacobiWeight α β)
  refine ⟨x, hx, fun i => ⟨h.lt_of_mem_roots (hae.mono fun x hx => hx.1) (hmem i),
    h.mem_roots_lt (hae.mono fun x hx => hx.2) (hmem i)⟩, fun z => ?_⟩
  rw [← hz z, eval_map_jacobiRealPolynomial hα]

/-! ### Christoffel–Darboux and Gauss quadrature for the classical families -/

/-- Gauss quadrature for the Jacobi weight: `n` positive weights at the zeros of the degree-`n`
polynomial integrate every polynomial of degree below `2n` exactly. -/
theorem jacobi_gauss_quadrature {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : n ≠ 0)
    (x : Fin n → ℝ) (hroot : ∀ i, (jacobiRealPolynomial α β n).eval (x i) = 0)
    (hinj : Function.Injective x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ q : ℝ[X], q.natDegree < 2 * n →
      ∫ t in Ioo (-1) 1, (jacobiWeight α β) t * q.eval t = ∑ i, w i * q.eval (x i) := by
  obtain ⟨w, hw, hq⟩ := gauss_quadrature (jacobi_isOrthogonalPolynomials hα hβ) hn x hroot hinj
  refine ⟨w, hw, fun q hd => ?_⟩
  rw [← hq q hd, jacobiMeasure_eq_weightMeasure,
    integral_weightMeasure (w := jacobiWeight α β) measurableSet_Ioo
      (by unfold jacobiWeight; fun_prop)
      (fun x hx => mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
        (Real.rpow_nonneg (by linarith [hx.1]) _))]

/-- The Christoffel–Darboux formula for the Jacobi polynomials. -/
theorem jacobi_christoffel_darboux {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : n ≠ 0)
    {x y : ℝ}
    (hxy : x ≠ y) :
    ∑ k ∈ Finset.range n, (jacobiRealPolynomial α β k).eval x *
        (jacobiRealPolynomial α β k).eval y /
        (∫ t, (jacobiRealPolynomial α β k).eval t ^ 2 ∂jacobiMeasure α β) =
      ((jacobiRealPolynomial α β (n - 1)).leadingCoeff /
        ((jacobiRealPolynomial α β n).leadingCoeff *
          ∫ t, (jacobiRealPolynomial α β (n - 1)).eval t ^ 2 ∂jacobiMeasure α β)) *
        ((jacobiRealPolynomial α β n).eval x * (jacobiRealPolynomial α β (n - 1)).eval y -
          (jacobiRealPolynomial α β (n - 1)).eval x * (jacobiRealPolynomial α β n).eval y) /
              (x - y) :=
  christoffel_darboux (jacobi_isOrthogonalPolynomials hα hβ) hn hxy

/-- Gauss quadrature for the Laguerre weight: `n` positive weights at the zeros of the degree-`n`
polynomial integrate every polynomial of degree below `2n` exactly. -/
theorem laguerre_gauss_quadrature {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : n ≠ 0)
    (x : Fin n → ℝ) (hroot : ∀ i, (laguerreRealPolynomial α n).eval (x i) = 0)
    (hinj : Function.Injective x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ q : ℝ[X], q.natDegree < 2 * n →
      ∫ t in Ioi 0, (laguerreWeight α) t * q.eval t = ∑ i, w i * q.eval (x i) := by
  obtain ⟨w, hw, hq⟩ := gauss_quadrature (laguerre_isOrthogonalPolynomials hα) hn x hroot hinj
  refine ⟨w, hw, fun q hd => ?_⟩
  rw [← hq q hd, laguerreMeasure,
    integral_weightMeasure (w := laguerreWeight α) measurableSet_Ioi
      (by unfold laguerreWeight; fun_prop)
      (fun x hx => mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le)]

/-- The Christoffel–Darboux formula for the Laguerre polynomials. -/
theorem laguerre_christoffel_darboux {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : n ≠ 0) {x y : ℝ}
    (hxy : x ≠ y) :
    ∑ k ∈ Finset.range n, (laguerreRealPolynomial α k).eval x *
        (laguerreRealPolynomial α k).eval y /
        (∫ t, (laguerreRealPolynomial α k).eval t ^ 2 ∂laguerreMeasure α) =
      ((laguerreRealPolynomial α (n - 1)).leadingCoeff /
        ((laguerreRealPolynomial α n).leadingCoeff *
          ∫ t, (laguerreRealPolynomial α (n - 1)).eval t ^ 2 ∂laguerreMeasure α)) *
        ((laguerreRealPolynomial α n).eval x * (laguerreRealPolynomial α (n - 1)).eval y -
          (laguerreRealPolynomial α (n - 1)).eval x * (laguerreRealPolynomial α n).eval y) /
              (x - y) :=
  christoffel_darboux (laguerre_isOrthogonalPolynomials hα) hn hxy

/-- Gauss quadrature for the Hermite weight: `n` positive weights at the zeros of the degree-`n`
polynomial integrate every polynomial of degree below `2n` exactly. -/
theorem hermite_gauss_quadrature {n : ℕ} (hn : n ≠ 0)
    (x : Fin n → ℝ) (hroot : ∀ i, (hermiteRealPolynomial n).eval (x i) =
        0) (hinj : Function.Injective x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∀ q : ℝ[X], q.natDegree < 2 * n →
      ∫ t in univ, (fun x => Real.exp (-(x ^ 2))) t * q.eval t = ∑ i, w i * q.eval (x i) := by
  obtain ⟨w, hw, hq⟩ := gauss_quadrature (hermite_isOrthogonalPolynomials) hn x hroot hinj
  refine ⟨w, hw, fun q hd => ?_⟩
  rw [← hq q hd, hermiteMeasure, integral_weightMeasure MeasurableSet.univ (by fun_prop)
      (fun x _ => (Real.exp_pos _).le)]

/-- The Christoffel–Darboux formula for the Hermite polynomials. -/
theorem hermite_christoffel_darboux {n : ℕ} (hn : n ≠ 0) {x y : ℝ}
    (hxy : x ≠ y) :
    ∑ k ∈ Finset.range n, (hermiteRealPolynomial k).eval x * (hermiteRealPolynomial k).eval y /
        (∫ t, (hermiteRealPolynomial k).eval t ^ 2 ∂hermiteMeasure) =
      ((hermiteRealPolynomial (n - 1)).leadingCoeff /
        ((hermiteRealPolynomial n).leadingCoeff *
          ∫ t, (hermiteRealPolynomial (n - 1)).eval t ^ 2 ∂hermiteMeasure)) *
        ((hermiteRealPolynomial n).eval x * (hermiteRealPolynomial (n - 1)).eval y -
          (hermiteRealPolynomial (n - 1)).eval x * (hermiteRealPolynomial n).eval y) / (x - y) :=
  christoffel_darboux (hermite_isOrthogonalPolynomials) hn hxy

/-! ### Completeness -/

namespace IsOrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)

include h

/-- An orthogonal family spans all real polynomials. -/
theorem span_range_eq_top : Submodule.span ℝ (Set.range p) = ⊤ :=
  Polynomial.Sequence.span (⟨p, fun n => by
      rw [degree_eq_natDegree (h.ne_zero n), h.1 n]⟩ : Polynomial.Sequence ℝ) fun i =>
    isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <| h.ne_zero i

/-- **Completeness.** If `μ` has a finite exponential moment, a function in `L²(μ)` orthogonal
to every `p n` vanishes `μ`-almost everywhere (Beals–Wong Thm 4.1.5). -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) μ)
    {f : ℝ → ℂ} (hf : MemLp f 2 μ)
    (hcoeff : ∀ n, ∫ x, f x * (((p n).eval x : ℝ) : ℂ) ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hint (q : ℝ[X]) : Integrable (fun x => f x * ((q.eval x : ℝ) : ℂ)) μ := by
    simpa [Pi.mul_def] using
      hf.integrable_mul (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℂ) hexp q)
  have hall (q : ℝ[X]) : ∫ x, f x * ((q.eval x : ℝ) : ℂ) ∂μ = 0 := by
    have hq : q ∈ Submodule.span ℝ (Set.range p) := by rw [h.span_range_eq_top]; trivial
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      exact hcoeff n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, Complex.ofReal_add, mul_add]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul]
      have : (fun a => f a * ((c : ℂ) * ((x.eval a : ℝ) : ℂ))) =
          fun a => (c : ℂ) * (f a * ((x.eval a : ℝ) : ℂ)) := funext fun a => by ring
      rw [this, integral_const_mul, hx, mul_zero]
  refine TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hf
    fun n => ?_
  have := hall (X ^ n)
  simpa [mul_comm] using this

end IsOrthogonalPolynomials

/-- An almost-everywhere statement for a weight measure, transferred to Lebesgue measure on the
set where the weight is positive. -/
theorem ae_of_ae_weightMeasure {I : Set ℝ} (hI : MeasurableSet I) {w : ℝ → ℝ} (hw : Measurable w)
    (hwpos : ∀ x ∈ I, 0 < w x) {P : ℝ → Prop} (h : ∀ᵐ x ∂weightMeasure I w, P x) :
    ∀ᵐ x : ℝ, x ∈ I → P x := by
  rw [weightMeasure, ae_withDensity_iff (by fun_prop), ae_restrict_iff' hI] at h
  refine h.mono fun x hx hxI => hx hxI ?_
  simpa using hwpos x hxI

/-- The Jacobi weight is measurable. -/
theorem measurable_jacobiWeight (α β : ℝ) : Measurable (jacobiWeight α β) := by
  unfold jacobiWeight
  fun_prop

/-- The Laguerre weight is measurable. -/
theorem measurable_laguerreWeight (α : ℝ) : Measurable (laguerreWeight α) := by
  unfold laguerreWeight
  fun_prop

/-- Completeness of the Jacobi polynomials in `L²((-1,1),(1-x)^α(1+x)^β dx)`. -/
@[dlmf 18.18.i]
theorem jacobiPolynomialP_complete {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {f : ℝ → ℂ}
    (hf : MemLp f 2 (jacobiMeasure α β))
    (hcoeff : ∀ n : ℕ, ∫ x, f x * jacobiPolynomialP α β n x ∂jacobiMeasure α β = 0) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → f x = 0 := by
  have hwpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < jacobiWeight α β x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
      (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) (jacobiMeasure α β) := by
    refine ⟨1, one_pos, ?_⟩
    rw [jacobiMeasure_eq_weightMeasure, integrable_weightMeasure_iff measurableSet_Ioo
      (measurable_jacobiWeight α β) fun x hx => (hwpos x hx).le]
    have := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
      ((intervalIntegrable_jacobiWeight hα hβ).continuousOn_mul
        (g := fun x : ℝ => Real.exp (1 * |x|)) (by fun_prop))
    exact this.congr_fun (fun x _ => mul_comm _ _) measurableSet_Ioo
  have h0 := (jacobi_isOrthogonalPolynomials hα hβ).ae_eq_zero_of_forall_integral_mul_eq_zero
    hexp hf fun n => by simpa only [eval_jacobiRealPolynomial hα] using hcoeff n
  rw [jacobiMeasure_eq_weightMeasure] at h0
  exact ae_of_ae_weightMeasure measurableSet_Ioo (measurable_jacobiWeight α β) hwpos h0

/-- Completeness of the Laguerre polynomials in `L²((0,∞), x^α e^{-x} dx)`. -/
theorem laguerrePolynomialL_complete {α : ℝ} (hα : -1 < α) {f : ℝ → ℂ}
    (hf : MemLp f 2 (laguerreMeasure α))
    (hcoeff : ∀ n : ℕ, ∫ x, f x * laguerrePolynomialL α n x ∂laguerreMeasure α = 0) :
    ∀ᵐ x : ℝ, x ∈ Ioi (0 : ℝ) → f x = 0 := by
  have hwpos : ∀ x ∈ Ioi (0 : ℝ), 0 < laguerreWeight α x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) (laguerreMeasure α) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [laguerreMeasure, integrable_weightMeasure_iff measurableSet_Ioi
      (measurable_laguerreWeight α) fun x hx => (hwpos x hx).le]
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos (b := 1 / 2)
      (by norm_num)).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx : (0 : ℝ) < x := hx
    simp only [laguerreWeight, Real.rpow_one, abs_of_pos hx, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h0 := (laguerre_isOrthogonalPolynomials hα).ae_eq_zero_of_forall_integral_mul_eq_zero
    hexp hf fun n => by simpa only [eval_laguerreRealPolynomial] using hcoeff n
  exact ae_of_ae_weightMeasure measurableSet_Ioi (measurable_laguerreWeight α) hwpos h0

/-- Completeness of the Hermite polynomials in `L²(ℝ, e^{-x²} dx)`. -/
theorem hermitePolynomialH_complete {f : ℝ → ℂ} (hf : MemLp f 2 hermiteMeasure)
    (hcoeff : ∀ n : ℕ, ∫ x, f x * (((hermiteRealPolynomial n).eval x : ℝ) : ℂ) ∂hermiteMeasure =
        0) :
    f =ᵐ[volume] 0 := by
  have hwpos : ∀ x ∈ (univ : Set ℝ), 0 < Real.exp (-(x ^ 2)) := fun x _ => Real.exp_pos _
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => Real.exp (a * |x|)) hermiteMeasure := by
    refine ⟨1, one_pos, ?_⟩
    rw [hermiteMeasure, integrable_weightMeasure_iff MeasurableSet.univ (by fun_prop)
      fun x hx => (hwpos x hx).le, integrableOn_univ]
    refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (Real.exp (1 / 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h0 := hermite_isOrthogonalPolynomials.ae_eq_zero_of_forall_integral_mul_eq_zero
    hexp hf hcoeff
  exact (ae_of_ae_weightMeasure MeasurableSet.univ (by fun_prop) hwpos h0).mono
    fun x hx => hx (mem_univ x)

/-! ### Rescaled families, Gegenbauer, Legendre and Chebyshev -/

/-- Multiplying each member by a nonzero constant preserves orthogonality. -/
theorem IsOrthogonalPolynomials.const_mul {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) {c : ℕ → ℝ} (hc : ∀ n, c n ≠ 0) :
    IsOrthogonalPolynomials μ fun n => C (c n) * p n := by
  refine ⟨fun n => by rw [natDegree_C_mul (hc n), h.1 n], fun n => ?_, fun n => ?_,
    fun m n hmn => ?_⟩
  · simp only [eval_mul, eval_C, mul_pow]
    exact (h.2.1 n).const_mul _
  · simp only [eval_mul, eval_C, mul_pow]
    rw [integral_const_mul]
    exact mul_pos (pow_pos (abs_pos.2 (hc n)) 2 |>.trans_eq (sq_abs _)) (h.2.2.1 n)
  · simp only [eval_mul, eval_C]
    have : (fun x => c m * (p m).eval x * (c n * (p n).eval x)) =
        fun x => (c m * c n) * ((p m).eval x * (p n).eval x) := funext fun x => by ring
    rw [this, integral_const_mul, h.2.2.2 m n hmn, mul_zero]

/-- The constant `(2λ)_n/(λ+1/2)_n` relating Gegenbauer and Jacobi polynomials. -/
@[expose]
def ultrasphericalCoeffR (lam : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (2 * lam) / (ascPochhammer ℝ n).eval (lam + 1 / 2)

/-- `ultrasphericalCoeffR` unfolds to its defining formula. -/
theorem ultrasphericalCoeffR_def (lam : ℝ) (n : ℕ) :
    ultrasphericalCoeffR lam n =
      (ascPochhammer ℝ n).eval (2 * lam) / (ascPochhammer ℝ n).eval (lam + 1 / 2) := rfl

/-- The Gegenbauer polynomial `C_n^{(λ)}` as a real polynomial (DLMF 18.7.1). -/
@[expose]
def ultrasphericalRealPolynomial (lam : ℝ) (n : ℕ) : ℝ[X] :=
  C (ultrasphericalCoeffR lam n) * jacobiRealPolynomial (lam - 1 / 2) (lam - 1 / 2) n

/-- `ultrasphericalRealPolynomial` unfolds to its defining formula. -/
theorem ultrasphericalRealPolynomial_def (lam : ℝ) (n : ℕ) :
    ultrasphericalRealPolynomial lam n =
      C (ultrasphericalCoeffR lam n) * jacobiRealPolynomial (lam - 1 / 2) (lam - 1 / 2) n := rfl

open DLMF.Hypergeometric in
/-- For `λ > -1/2` the complexified real ultraspherical polynomial evaluates to `C_n^{(λ)}(z)`. -/
theorem eval_map_ultrasphericalRealPolynomial {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (z : ℂ) :
    ((ultrasphericalRealPolynomial lam n).map (algebraMap ℝ ℂ)).eval z =
        ultrasphericalPolynomial lam n z := by
  have hden : 0 < (ascPochhammer ℝ n).eval (lam + 1 / 2) := ascPochhammer_pos _ _ (by linarith)
  have hp : pochhammer ((lam : ℂ) + 1 / 2) n ≠ 0 := by
    rw [show (lam : ℂ) + 1 / 2 = ((lam + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      pochhammer_ofReal_eq_eval]
    exact_mod_cast hden.ne'
  rw [ultrasphericalPolynomial_eq_jacobiPolynomialP n z hp, ultrasphericalRealPolynomial,
      Polynomial.map_mul,
      map_C, eval_mul,
    eval_C, eval_map_jacobiRealPolynomial (by linarith), ultrasphericalCoeffR,
    show (2 : ℂ) * lam = ((2 * lam : ℝ) : ℂ) by push_cast; ring,
    show (lam : ℂ) + 1 / 2 = ((lam + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    pochhammer_ofReal_eq_eval, pochhammer_ofReal_eq_eval]
  rw [Complex.coe_algebraMap]
  push_cast
  ring

/-- At a real point the real ultraspherical polynomial agrees with `C_n^{(λ)}`. -/
theorem eval_ultrasphericalRealPolynomial {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (x : ℝ) :
    (((ultrasphericalRealPolynomial lam n).eval x : ℝ) : ℂ) = ultrasphericalPolynomial lam n x := by
  rw [← eval_map_ofReal, eval_map_ultrasphericalRealPolynomial hlam]

/-- For `λ > -1/2`, `λ ≠ 0`, the leading ultraspherical coefficient is nonzero. -/
theorem ultrasphericalCoeffR_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) (n : ℕ) :
    ultrasphericalCoeffR lam n ≠ 0 := by
  refine div_ne_zero (fun h0 => ?_) (ascPochhammer_pos _ _ (by linarith)).ne'
  obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n (2 * lam)).1 h0
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact hlam0 (by simpa using hk)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    linarith

/-- The Gegenbauer polynomials are orthogonal for `(1-x²)^{λ-1/2} dx` when `λ > -1/2`,
`λ ≠ 0`. -/
theorem ultrasph_isOrthogonalPolynomials {lam : ℝ} (hlam : -1 / 2 < lam) (hlam0 : lam ≠ 0) :
    IsOrthogonalPolynomials (jacobiMeasure (lam - 1 / 2) (lam - 1 /
        2)) (ultrasphericalRealPolynomial lam) :=
  (jacobi_isOrthogonalPolynomials (by linarith) (by linarith)).const_mul
    (ultrasphericalCoeffR_ne_zero hlam hlam0)

/-- The zeros of `C_n^{(λ)}`, `λ > -1/2`, `λ ≠ 0`, are real, simple and lie in `(-1,1)`
(DLMF §18.16(i)). -/
theorem ultrasphericalPolynomial_zeros_Ioo {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1) 1) ∧
      ∀ z : ℂ, ultrasphericalPolynomial lam n z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  have h := ultrasph_isOrthogonalPolynomials hlam hlam0
  obtain ⟨x, hx, hmem, hz⟩ := h.exists_strictMono_roots n
  have hae : ∀ᵐ x ∂jacobiMeasure (lam - 1 / 2) (lam - 1 / 2), x ∈ Ioo (-1 : ℝ) 1 :=
    ae_weightMeasure_mem measurableSet_Ioo _
  refine ⟨x, hx, fun i => ⟨h.lt_of_mem_roots (hae.mono fun x hx => hx.1) (hmem i),
    h.mem_roots_lt (hae.mono fun x hx => hx.2) (hmem i)⟩, fun z => ?_⟩
  rw [← hz z, eval_map_ultrasphericalRealPolynomial hlam]

/-- Completeness of the Gegenbauer polynomials in `L²((-1,1),(1-x²)^{λ-1/2} dx)`. -/
theorem ultrasphericalPolynomial_complete {lam : ℝ} (hlam : -1 / 2 < lam)
    (hlam0 : lam ≠ 0) {f : ℝ → ℂ}
    (hf : MemLp f 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)))
    (hcoeff : ∀ n : ℕ,
      ∫ x, f x * ultrasphericalPolynomial lam n x ∂jacobiMeasure (lam - 1 / 2) (lam - 1 / 2) = 0) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo (-1 : ℝ) 1 → f x = 0 := by
  refine jacobiPolynomialP_complete (by linarith) (by linarith) hf fun n => ?_
  have hc := ultrasphericalCoeffR_ne_zero hlam hlam0 n
  have h1 := hcoeff n
  have h2 : ∀ x : ℝ, f x * ultrasphericalPolynomial lam n x =
      (ultrasphericalCoeffR lam n : ℂ) * (f x * jacobiPolynomialP ((lam - 1 / 2 : ℝ) : ℂ)
        ((lam - 1 / 2 : ℝ) : ℂ) n x) := fun x => by
    rw [← eval_ultrasphericalRealPolynomial hlam, ultrasphericalRealPolynomial, eval_mul, eval_C,
      ← eval_jacobiRealPolynomial (by linarith)]
    push_cast
    ring
  simp_rw [h2, integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hc)

/-- The Legendre polynomials are orthogonal on `(-1,1)` for Lebesgue measure. -/
theorem legendre_isOrthogonalPolynomials :
    IsOrthogonalPolynomials (jacobiMeasure 0 0) (jacobiRealPolynomial 0 0) :=
  jacobi_isOrthogonalPolynomials (by norm_num) (by norm_num)

/-- The zeros of `P_n` are real, simple and lie in `(-1,1)`. -/
theorem legendrePolynomialP_zeros_Ioo (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1) 1) ∧
      ∀ z : ℂ, legendrePolynomialP n z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  simpa [legendrePolynomialP] using
    jacobiPolynomialP_zeros_Ioo (α := 0) (β := 0) (by norm_num) (by norm_num) n

/-- The Chebyshev polynomials `T_n` are orthogonal for `(1-x²)^{-1/2} dx`
(Mathlib's `Polynomial.Chebyshev.measureT`). -/
theorem chebyshevT_isOrthogonalPolynomials :
    IsOrthogonalPolynomials Polynomial.Chebyshev.measureT
      fun n : ℕ => Polynomial.Chebyshev.T ℝ n := by
  refine ⟨fun n => by simp [Polynomial.Chebyshev.natDegree_T], fun n => ?_, fun n => ?_,
    fun m n hmn => Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmn⟩
  · exact Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  · simp_rw [sq]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      exact Real.pi_pos
    · rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hn]
      positivity

/-- The zeros of `T_n` are real, simple and lie in `(-1,1)`. -/
theorem chebyshevT_zeros_Ioo (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Ioo (-1) 1) ∧
      ∀ z : ℂ, (Polynomial.Chebyshev.T ℂ n).eval z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  have h := chebyshevT_isOrthogonalPolynomials
  obtain ⟨x, hx, hmem, hz⟩ := h.exists_strictMono_roots n
  refine ⟨x, hx, fun i => ?_, fun z => ?_⟩
  · have h0 : (Polynomial.Chebyshev.T ℝ n).eval (x i) = 0 :=
      (mem_roots (h.ne_zero n)).1 (hmem i)
    have hlt : |x i| < 1 := by
      by_contra hge
      push Not at hge
      have := Polynomial.Chebyshev.one_le_abs_eval_T_real (n : ℤ) hge
      rw [h0, abs_zero] at this
      linarith
    exact ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2⟩
  rw [← hz z, Polynomial.Chebyshev.map_T]

end DLMF.OrthogonalPolynomials
