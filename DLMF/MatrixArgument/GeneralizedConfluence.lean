/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.MatrixArgument.Basic
public import Mathlib.Analysis.Matrix.Order
import DLMF.MatrixArgument.Generalized
import DLMF.MatrixArgument.Zonal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Group.Tannery
import DLMF.MatrixArgument.GammaBeta.GammaIntegrals

/-!
# Confluence, Laplace transform and Euler integral of `pFq` of matrix argument (DLMF §35.8(iv))

Confluence limits and integral representations of the generalized hypergeometric series
`pFq(a; b; T)` of a real symmetric matrix argument (`matrixHypergeometricPFQ a b T`, DLMF 35.8.1,
defined in `DLMF.MatrixArgument.Basic`; its convergence is in `DLMF.MatrixArgument.Generalized`).

## Main results

* `tendsto_matrixHypergeometricPFQ_snoc`, `tendsto_matrixHypergeometricPFQ_snoc_denom`: the
  confluence limits DLMF 35.8.9 and 35.8.10.
* `hasIntegralOn_matrixHypergeometricPFQ_laplace`, `hasIntegralOn_matrixHypergeometricPFQ_euler`:
  the Laplace transform DLMF 35.8.12 and the Euler integral DLMF 35.8.13 (corrected).

## Implementation notes

**Source correction** (checked numerically for `m = 2` with zonal polynomials computed from
35.4.2–35.4.3, and for `m = 1` against mpmath):

* 35.8.13 (Euler integral): the factor is `B_m(b₁ - a₁, a₁)`, not its reciprocal
  (compare 35.6.4; for `m = 1`, `p = q = 0` the printed formula fails).
-/

public noncomputable section

open MeasureTheory Matrix Finset Filter
open scoped Nat MatrixOrder Topology

namespace DLMF.MatrixArgument

/-! ## §35.8(iv) Confluence, Laplace transform and Euler integral -/

namespace MatrixHypergeometricSeries

/-- Ratio of partitional shifted factorials multiplying the zonal polynomial, before
the division by the factorial of the weight. -/
private def coefficient {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (κ : Fin m → ℕ) : ℂ :=
  (∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ)

/-- Homogeneity distributes scalar multiplication across the partition weights. -/
private lemma smul_eq_tsum {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) :
    matrixHypergeometricPFQ a b (r • T) =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
        coefficient a b κ * (r : ℂ) ^ k * (zonalPolynomial κ T : ℂ) := by
  unfold matrixHypergeometricPFQ
  refine tsum_congr fun k => congrArg (fun s => (1 / (k ! : ℂ)) * s)
    (Finset.sum_congr rfl fun κ hκ => ?_)
  obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
  rw [zonalPolynomial_smul κ hanti, hw, coefficient]
  push_cast
  ring

/-- Isolate the last upper parameter of the rescaled series for DLMF 35.8.9. -/
private lemma snoc_numerator_eq_tsum {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    matrixHypergeometricPFQ (Fin.snoc a (γ : ℂ)) b (γ⁻¹ • T) =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, coefficient a b κ *
        (partitionalShiftedFactorial (γ : ℂ) κ * ((γ : ℂ)⁻¹) ^ k) * (zonalPolynomial κ T : ℂ) := by
  rw [smul_eq_tsum]
  refine tsum_congr fun k => congrArg (fun s => (1 / (k ! : ℂ)) * s)
    (Finset.sum_congr rfl fun κ _ => ?_)
  simp only [coefficient, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Complex.ofReal_inv]
  ring

/-- Isolate the last lower parameter of the rescaled series for DLMF 35.8.10. -/
private lemma snoc_denominator_eq_tsum {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    matrixHypergeometricPFQ a (Fin.snoc b (γ : ℂ)) (γ • T) =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, coefficient a b κ *
        ((γ : ℂ) ^ k / partitionalShiftedFactorial (γ : ℂ) κ) * (zonalPolynomial κ T : ℂ) := by
  rw [smul_eq_tsum]
  refine tsum_congr fun k => congrArg (fun s => (1 / (k ! : ℂ)) * s)
    (Finset.sum_congr rfl fun κ _ => ?_)
  simp only [coefficient, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

end MatrixHypergeometricSeries

open MatrixHypergeometricSeries

/-- DLMF 35.8.9: `lim_{γ→∞} p+1Fq(a, γ; b; γ⁻¹T) = pFq(a; b; T)` (real `γ → +∞`), for `p ≤ q`
(where the left side converges for large `γ`), real `T` and regular `b`. Stronger than DLMF,
which assumes `T ∈ 𝓢`. -/
@[dlmf 35.8.E9 "stronger than DLMF: T need not be symmetric"]
theorem tendsto_matrixHypergeometricPFQ_snoc' {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p ≤ q)
    (T : Matrix (Fin m) (Fin m) ℝ) :
    Tendsto (fun γ : ℝ => matrixHypergeometricPFQ (Fin.snoc a (γ : ℂ)) b (γ⁻¹ • T)) atTop
      (𝓝 (matrixHypergeometricPFQ a b T)) := by
  obtain ⟨D, hD, hcoef⟩ := exists_norm_coeff_le a b hb hpq
  set R : ℝ := 2 ^ (p + q)
  obtain ⟨E, hE0, hE⟩ := exists_sum_norm_mul_zonalPolynomial_le m
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = E * ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set γ₀ : ℝ := (m : ℝ) / 2 + 4 * R * K + 1 with hγ₀def
  have hγ₀ : 0 < γ₀ := by positivity
  obtain ⟨C, hC, hpoch⟩ :=
    exists_norm_partitionalShiftedFactorial_mul_inv_pow_le m hγ₀ (by linarith [mul_nonneg hR0 hK0])
  set x : ℝ := R * (2 / γ₀) * K with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [hx, show R * (2 / γ₀) * K = (2 * R * K) / γ₀ by ring, div_lt_one hγ₀, hγ₀def]
    nlinarith [mul_nonneg hR0 hK0, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  -- the coefficient of the shifted series
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  simp_rw [snoc_numerator_eq_tsum]
  unfold matrixHypergeometricPFQ
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => D * C * x ^ k)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left (D * C)) (fun k => ?_) ?_
  · refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun κ hκ => ?_)
    have h := tendsto_partitionalShiftedFactorial_mul_inv_pow κ
    rw [(mem_partitions.mp hκ).2] at h
    have := (tendsto_const_nhds (x := c κ)).mul h |>.mul
      (tendsto_const_nhds (x := (zonalPolynomial κ T : ℂ)))
    rw [mul_one] at this
    exact this
  · filter_upwards [eventually_ge_atTop γ₀] with γ hγ k
    refine (norm_one_div_factorial_mul_sum_le k _).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
    have h := hE k (B := D * R ^ k * (C * (2 / γ₀) ^ k * (k ! : ℝ)))
      (fun κ => c κ * (partitionalShiftedFactorial (γ : ℂ) κ * ((γ : ℂ)⁻¹) ^ k)) (by positivity)
      (fun κ hκ => by
        have hw := (mem_partitions.mp hκ).2
        rw [norm_mul]
        have h1 := hcoef κ
        have h2 := hpoch γ hγ κ
        rw [hw] at h1 h2
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) T
    rw [← hK] at h
    refine h.trans_eq ?_
    rw [hx, mul_pow, mul_pow, div_pow]
    ring

/-- DLMF 35.8.9: `lim_{γ→∞} p+1Fq(a, γ; b; γ⁻¹T) = pFq(a; b; T)` (real `γ → +∞`), for `p ≤ q`
(where the left side converges for large `γ`), `T ∈ 𝓢` and regular `b`. -/
@[dlmf 35.8.E9]
theorem tendsto_matrixHypergeometricPFQ_snoc {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p ≤ q)
    (T : Matrix (Fin m) (Fin m) ℝ) (_hT : T.IsHermitian) :
    Tendsto (fun γ : ℝ => matrixHypergeometricPFQ (Fin.snoc a (γ : ℂ)) b (γ⁻¹ • T)) atTop
      (𝓝 (matrixHypergeometricPFQ a b T)) :=
  tendsto_matrixHypergeometricPFQ_snoc' a b hb hpq T

/-- DLMF 35.8.10: `lim_{γ→∞} pFq+1(a; b, γ; γT) = pFq(a; b; T)` (real `γ → +∞`), where the
right side converges: `p ≤ q`, or `p = q + 1` and `‖T‖ < 1`. -/
@[dlmf 35.8.E10]
theorem tendsto_matrixHypergeometricPFQ_snoc_denom {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian)
    (hpq : p ≤ q ∨ (p = q + 1 ∧ matrixSpectralNorm T < 1)) :
    Tendsto (fun γ : ℝ => matrixHypergeometricPFQ a (Fin.snoc b (γ : ℂ)) (γ • T)) atTop
      (𝓝 (matrixHypergeometricPFQ a b T)) := by
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  obtain ⟨ρ, hρ, hsum⟩ : ∃ ρ : ℝ, 1 < ρ ∧ Summable (fun k : ℕ => ∑ κ ∈ partitions m k,
      ‖c κ * (zonalPolynomial κ (ρ • T) : ℂ)‖ / (k ! : ℝ)) := by
    have hTs : ∀ ρ : ℝ, (ρ • T).IsHermitian := fun ρ => hT.smul (IsSelfAdjoint.all ρ)
    rcases hpq with hpq | ⟨hpq, hT1⟩
    · exact ⟨2, one_lt_two, (matrixHypergeometricPFQ_summable_of_le' a b hb hpq _).1⟩
    · have hn0 : 0 ≤ matrixSpectralNorm T := norm_nonneg _
      refine ⟨2 / (1 + matrixSpectralNorm T), ?_,
        (matrixHypergeometricPFQ_summable_of_eq_succ a b hb hpq _ (hTs _) ?_).1⟩
      · rw [one_lt_div (by positivity)]; linarith
      · rw [matrixSpectralNorm_smul, abs_of_pos (by positivity), div_mul_eq_mul_div,
          div_lt_one (by positivity)]
        linarith
  have hρ0 : 0 < ρ := by linarith
  simp_rw [snoc_denominator_eq_tsum]
  unfold matrixHypergeometricPFQ
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
  · refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun κ hκ => ?_)
    have h := tendsto_pow_div_partitionalShiftedFactorial κ
    rw [(mem_partitions.mp hκ).2] at h
    have := (tendsto_const_nhds (x := c κ)).mul h |>.mul
      (tendsto_const_nhds (x := (zonalPolynomial κ T : ℂ)))
    rw [mul_one] at this
    exact this
  · filter_upwards [eventually_ge_atTop (ρ * m / (2 * (ρ - 1)) + 1)] with γ hγ k
    refine (norm_one_div_factorial_mul_sum_le k _).trans
      (Finset.sum_le_sum fun κ hκ => ?_)
    obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h := norm_pow_div_partitionalShiftedFactorial_le hρ hγ κ
    rw [hw] at h
    rw [zonalPolynomial_smul κ hanti, hw, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hρ0]
    calc ‖c κ‖ * ‖(γ : ℂ) ^ k / partitionalShiftedFactorial (γ : ℂ) κ‖ * |zonalPolynomial κ T|
        ≤ ‖c κ‖ * ρ ^ k * |zonalPolynomial κ T| := by gcongr
      _ = _ := by ring

namespace MatrixHypergeometricSeries

variable {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
  {T : Matrix (Fin m) (Fin m) ℝ} {γ : ℂ}

/-- The integrand of the Laplace transform for a single zonal polynomial. -/
private def kernel (T : Matrix (Fin m) (Fin m) ℝ) (s : ℂ) (κ : Fin m → ℕ)
    (X : Matrix (Fin m) (Fin m) ℝ) : ℂ :=
  (expTrace (-(T * X)) : ℂ) * ((X.det : ℂ) ^ (s - ((m : ℂ) + 1) / 2)) *
    (zonalPolynomial κ X : ℂ)

/-- The Laplace transform of a single zonal polynomial with its shifted factorial. -/
private def value (T : Matrix (Fin m) (Fin m) ℝ) (s : ℂ) (κ : Fin m → ℕ) : ℂ :=
  multivariateGamma m s * partitionalShiftedFactorial s κ * (T.det : ℂ) ^ (-s) *
    (zonalPolynomial κ T⁻¹ : ℂ)

/-- All zonal contributions of weight `k` to the transform integrand of DLMF 35.8.12. -/
private def term (T : Matrix (Fin m) (Fin m) ℝ) (γ : ℂ) (k : ℕ) (X : SymMatrix m) : ℂ :=
  (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, coefficient a b κ * ((-1) ^ k * kernel T γ κ X)

/-- The zonal Laplace integral expressed using the partitional shifted factorial. -/
private lemma hasIntegralOn_kernel (hT : T.PosDef) (s : ℂ) (hs : ((m : ℝ) - 1) / 2 < s.re)
    (κ : Fin m → ℕ) (hκ : Antitone κ) :
    HasIntegralOn (posDefCone m) (kernel T s κ) (value T s κ) := by
  have h := hasIntegralOn_zonalPolynomial_laplace κ hκ hT hs
  have hG := multivariateGammaVec_add_div s κ (multivariateGamma_ne_zero_of_re_gt hs)
  rw [div_eq_iff (multivariateGamma_ne_zero_of_re_gt hs)] at hG
  rw [hG] at h
  unfold kernel
  simpa only [value, mul_comm (partitionalShiftedFactorial s κ)] using h

/-- Homogeneity transfers the sign of the matrix argument to the weight. -/
private lemma term_eq (T : Matrix (Fin m) (Fin m) ℝ) (γ : ℂ) (X : SymMatrix m) (k : ℕ) :
    (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
      (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)) *
      ((1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, coefficient a b κ *
        (zonalPolynomial κ (-(X : Matrix (Fin m) (Fin m) ℝ)) : ℂ)) = term a b T γ k X := by
  unfold term
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (fun s => (1 / (k ! : ℂ)) * s) (Finset.sum_congr rfl fun κ hκ => ?_)
  obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
  rw [zonalPolynomial_neg κ hanti, hw]
  simp only [kernel]
  push_cast
  ring

/-- Each finite sum at fixed weight is integrable over the positive definite cone. -/
private lemma integrable_term (hT : T.PosDef) (hγ : ((m : ℝ) - 1) / 2 < γ.re) (k : ℕ) :
    Integrable (term a b T γ k) ((TauCeti.symmetricLebesgue m).restrict (posDefCone m)) := by
  have hLV := hasIntegralOn_kernel hT
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  exact (integrable_finsetSum _ fun κ hκ =>
    (((hLV γ hγ κ (mem_partitions.mp hκ).1).1.const_mul ((-1) ^ k)).const_mul (c κ))).const_mul
      (1 / (k ! : ℂ))

/-- Integral of the weight-`k` term as a sum of the zonal transforms. -/
private lemma integral_term (hT : T.PosDef) (hγ : ((m : ℝ) - 1) / 2 < γ.re) (k : ℕ) :
    ∫ X in posDefCone m, term a b T γ k X ∂TauCeti.symmetricLebesgue m =
    (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, coefficient a b κ * ((-1) ^ k * value T γ κ) := by
  have hLV := hasIntegralOn_kernel hT
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  simp only [term]
  rw [integral_const_mul, integral_finsetSum _ fun κ hκ =>
    ((hLV γ hγ κ (mem_partitions.mp hκ).1).1.const_mul ((-1) ^ k)).const_mul (c κ)]
  refine congrArg (fun s => (1 / (k ! : ℂ)) * s) (Finset.sum_congr rfl fun κ hκ => ?_)
  rw [integral_const_mul, integral_const_mul, (hLV γ hγ κ (mem_partitions.mp hκ).1).2]

/-- On the cone the absolute value of the kernel equals the kernel for the real part
of the exponent, by nonnegativity of the zonal polynomial. -/
private lemma norm_kernel (T : Matrix (Fin m) (Fin m) ℝ) (γ : ℂ)
    (κ : Fin m → ℕ) (hκ : Antitone κ) (X : SymMatrix m) (hX : X ∈ posDefCone m) :
    ‖kernel T γ κ (X : Matrix (Fin m) (Fin m) ℝ)‖ = (kernel T (γ.re : ℂ) κ X).re := by
  set a' : ℂ := (γ.re : ℂ)
  have hX' : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
  have hd := hX'.det_pos
  have hZ := zonalPolynomial_nonneg hκ hX'
  have e : a' - ((m : ℂ) + 1) / 2 = ((γ.re - ((m : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [kernel, expTrace]
  rw [e, ← Complex.ofReal_cpow hd.le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg hZ,
    Complex.norm_cpow_eq_rpow_re_of_pos hd, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  simp

/-- Bound the integral of each absolute term by replacing the exponent by its real part
and taking absolute values of the coefficients. -/
private lemma integral_norm_term_le (hT : T.PosDef) (hγ : ((m : ℝ) - 1) / 2 < γ.re) (k : ℕ) :
    ∫ X in posDefCone m, ‖term a b T γ k X‖ ∂TauCeti.symmetricLebesgue m ≤
      ∑ κ ∈ partitions m k, ‖coefficient a b κ‖ / (k ! : ℝ) * ‖value T (γ.re : ℂ) κ‖ := by
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  have hLV := hasIntegralOn_kernel hT
  have hFint := integrable_term a b hT hγ
  have hnormL := norm_kernel T γ
  have hmc : MeasurableSet (posDefCone m) := TauCeti.measurableSet_posDefMatrix m
  set a' : ℂ := (γ.re : ℂ)
  have hγ' : ((m : ℝ) - 1) / 2 < a'.re := by simpa [a'] using hγ
  set G : ℕ → SymMatrix m → ℝ := fun k X =>
    ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * (kernel T a' κ X).re with hG
  have hFG : ∀ k, ∀ X ∈ posDefCone m, ‖term a b T γ k X‖ ≤ G k X := by
    intro k X hX
    unfold term
    refine (norm_one_div_factorial_mul_sum_le k _).trans
      (le_of_eq (Finset.sum_congr rfl fun κ hκ => ?_))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnormL κ (mem_partitions.mp hκ).1 X hX]
    ring
  have hGint : ∀ k, Integrable (G k) ((TauCeti.symmetricLebesgue m).restrict (posDefCone m)) :=
    fun k => integrable_finsetSum _ fun κ hκ =>
      ((hLV a' hγ' κ (mem_partitions.mp hκ).1).1.re).const_mul _
  calc ∫ X in posDefCone m, ‖term a b T γ k X‖ ∂TauCeti.symmetricLebesgue m
      ≤ ∫ X in posDefCone m, G k X ∂TauCeti.symmetricLebesgue m :=
        setIntegral_mono_on (hFint k).norm (hGint k) hmc (hFG k)
    _ = ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * (value T a' κ).re := by
        simp only [hG]
        rw [integral_finsetSum (f := fun κ (X : SymMatrix m) => ‖c κ‖ / (k ! : ℝ) *
          (kernel T a' κ X).re) _ fun κ hκ =>
          ((hLV a' hγ' κ (mem_partitions.mp hκ).1).1.re).const_mul _]
        refine Finset.sum_congr rfl fun κ hκ => ?_
        rw [integral_const_mul, ← (hLV a' hγ' κ (mem_partitions.mp hκ).1).2]
        exact congrArg _ (integral_re (hLV a' hγ' κ (mem_partitions.mp hκ).1).1)
    _ ≤ _ := Finset.sum_le_sum fun κ _ =>
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)

/-- The absolute integral bounds sum by convergence of the augmented series at `T⁻¹`. -/
private lemma summable_integral_norm_term (hb : ∀ j, multivariateGamma m (b j) ≠ 0)
    (hT : T.PosDef) (hγ : ((m : ℝ) - 1) / 2 < γ.re) (hpq : p < q ∨ (p = q ∧ (T - 1).PosDef)) :
    Summable fun k => ∫ X in posDefCone m, ‖term a b T γ k X‖ ∂TauCeti.symmetricLebesgue m := by
  let c : (Fin m → ℕ) → ℂ := coefficient a b
  have hintF := integral_norm_term_le a b hT hγ
  set a' : ℂ := (γ.re : ℂ)
  set K0 : ℝ := ‖multivariateGamma m a'‖ * ‖(T.det : ℂ) ^ (-a')‖ with hK0
  have hrel : ∀ k, ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * ‖value T a' κ‖ =
      K0 * ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (Fin.snoc a a' i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T⁻¹ : ℂ)‖ / (k ! : ℝ) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, value, c, coefficient, hK0,
      mul_div_right_comm _ (partitionalShiftedFactorial a' κ), norm_mul, norm_div]
    ring
  have hsumT : Summable (fun k : ℕ => ∑ κ ∈ partitions m k,
      ‖(∏ i, partitionalShiftedFactorial (Fin.snoc a a' i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T⁻¹ : ℂ)‖ / (k ! : ℝ)) := by
    have hTi : T⁻¹.IsHermitian := hT.inv.isHermitian
    rcases hpq with h | ⟨h, hT1⟩
    · exact (matrixHypergeometricPFQ_summable_of_le' (Fin.snoc a a') b hb (by omega) T⁻¹).1
    · exact (matrixHypergeometricPFQ_summable_of_eq_succ (Fin.snoc a a') b hb (by omega) T⁻¹
        hTi (matrixSpectralNorm_inv_lt_one hT hT1)).1
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    (fun k => (hintF k).trans_eq (hrel k)) (hsumT.mul_left K0)

end MatrixHypergeometricSeries

/-- DLMF 35.8.12 (Laplace transform): for `T ∈ Ω` and `ℜγ > (m-1)/2`,
`∫_Ω expTrace(-TX) |X|^{γ-(m+1)/2} pFq(a; b; -X) dX = Γ_m(γ) |T|^{-γ} p+1Fq(a, γ; b; -T⁻¹)`.
The regularity hypothesis on `b` is added. Weaker than DLMF, which states the identity for
every `T ∈ Ω` (with `p+1Fq` continued analytically): here `p < q`, or `p = q` and `T > I`, the
parameters where both series converge. -/
@[dlmf 35.8.E12 "weaker than DLMF: p < q, or p = q and T > I"]
theorem hasIntegralOn_matrixHypergeometricPFQ_laplace {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) {γ : ℂ} (hγ : ((m : ℝ) - 1) / 2 < γ.re)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef)
    (hpq : p < q ∨ (p = q ∧ (T - 1).PosDef)) :
    HasIntegralOn (posDefCone m)
      (fun X => (expTrace (-(T * X)) : ℂ) * ((X.det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)) *
        matrixHypergeometricPFQ a b (-X))
      (multivariateGamma m γ * (T.det : ℂ) ^ (-γ) *
        matrixHypergeometricPFQ (Fin.snoc a γ) b (-T⁻¹)) := by
  have hpq' : p ≤ q := by rcases hpq with h | ⟨h, -⟩ <;> omega
  have hterm := term_eq a b T γ
  have hFint := integrable_term a b hT hγ
  have hFval := integral_term a b hT hγ
  have hsumF := summable_integral_norm_term a b hb hT hγ hpq
  have hfF : ∀ X : SymMatrix m, (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
      (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)) *
      matrixHypergeometricPFQ a b (-(X : Matrix (Fin m) (Fin m) ℝ)) = ∑' k, term a b T γ k X := by
    intro X
    unfold matrixHypergeometricPFQ
    rw [← tsum_mul_left]
    exact tsum_congr fun k => hterm X k
  have hae : ∀ᵐ X ∂(TauCeti.symmetricLebesgue m).restrict (posDefCone m),
      Summable fun k => term a b T γ k X := by
    filter_upwards with X
    exact (((matrixHypergeometricPFQ_summable_of_le' a b hb hpq' _).2.summable).mul_left
      ((expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
        (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)))).congr
      (hterm X)
  refine ⟨(integrable_tsum_of_summable_integral_norm hFint hsumF hae).congr
    (Filter.Eventually.of_forall fun X => (hfF X).symm), ?_⟩
  refine (integral_congr_ae (Filter.Eventually.of_forall hfF)).trans ?_
  rw [← integral_tsum_of_summable_integral_norm hFint hsumF]
  simp_rw [hFval]
  unfold matrixHypergeometricPFQ
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_left_comm]
  refine congrArg (fun s => (1 / (k ! : ℂ)) * s) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
  rw [Fin.prod_univ_castSucc, zonalPolynomial_neg κ hanti, hw]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, value, coefficient]
  push_cast
  ring

/-- DLMF 35.8.13 (Euler integral, **corrected**): for `ℜ(b₁ - a₁), ℜa₁ > (m-1)/2`,
`∫_{0<X<I} |X|^{a₁-(m+1)/2} |I - X|^{b₁-a₁-(m+1)/2} pFq(a₂, …; b₂, …; TX) dX
  = B_m(b₁ - a₁, a₁) p+1Fq+1(a₁, a₂, …; b₁, b₂, …; T)`;
DLMF prints `1/B_m(b₁ - a₁, a₁)`. `pFq(TX)` is the function of the eigenvalues of `TX`, written
`pFq(X^{1/2} T X^{1/2})`. The regularity hypotheses on the denominator parameters are added.
Weaker than DLMF, which allows every `T ∈ 𝓢`: here `p ≤ q`, or `p = q + 1` and `‖T‖ < 1`, where
the series converge. -/
@[dlmf 35.8.E13 "corrected: factor B_m(b₁ - a₁, a₁); weaker than DLMF: convergent series only"]
theorem hasIntegralOn_matrixHypergeometricPFQ_euler {m p q : ℕ} (a₁ b₁ : ℂ) (a : Fin p → ℂ)
    (b : Fin q → ℂ) (hb₁ : multivariateGamma m b₁ ≠ 0) (hb : ∀ j, multivariateGamma m (b j) ≠ 0)
    (h₁ : ((m : ℝ) - 1) / 2 < (b₁ - a₁).re) (h₂ : ((m : ℝ) - 1) / 2 < a₁.re)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian)
    (hpq : p ≤ q ∨ (p = q + 1 ∧ matrixSpectralNorm T < 1)) :
    HasIntegralOn (m := m) (matrixInterval 0 1)
      (fun X => ((X.det : ℂ) ^ (a₁ - ((m : ℂ) + 1) / 2)) *
        (((1 - X).det : ℂ) ^ (b₁ - a₁ - ((m : ℂ) + 1) / 2)) *
        matrixHypergeometricPFQ a b (CFC.sqrt X * T * CFC.sqrt X))
      (multivariateBeta m (b₁ - a₁) a₁ *
          matrixHypergeometricPFQ (Fin.cons a₁ a) (Fin.cons b₁ b) T) := by
  sorry

/-- The Euler integral of DLMF 35.8.13 with factor `B_m(b₁ - a₁, a₁)` on the domain of
convergent series. The real-part bounds on `a₁` and `b₁ - a₁` imply regularity of `b₁`,
including dimension zero where the multivariate Gamma function is identically one. -/
@[dlmf 35.8.E13 "corrected: factor B_m(b₁ - a₁, a₁); weaker than DLMF: convergent series only"]
theorem hasIntegralOn_matrixHypergeometricPFQ_euler' {m p q : ℕ} (a₁ b₁ : ℂ) (a : Fin p → ℂ)
    (b : Fin q → ℂ) (hb : ∀ j, multivariateGamma m (b j) ≠ 0)
    (h₁ : ((m : ℝ) - 1) / 2 < (b₁ - a₁).re) (h₂ : ((m : ℝ) - 1) / 2 < a₁.re)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian)
    (hpq : p ≤ q ∨ (p = q + 1 ∧ matrixSpectralNorm T < 1)) :
    HasIntegralOn (m := m) (matrixInterval 0 1)
      (fun X => ((X.det : ℂ) ^ (a₁ - ((m : ℂ) + 1) / 2)) *
        (((1 - X).det : ℂ) ^ (b₁ - a₁ - ((m : ℂ) + 1) / 2)) *
        matrixHypergeometricPFQ a b (CFC.sqrt X * T * CFC.sqrt X))
      (multivariateBeta m (b₁ - a₁) a₁ *
          matrixHypergeometricPFQ (Fin.cons a₁ a) (Fin.cons b₁ b) T) := by
  have hb₁ : multivariateGamma m b₁ ≠ 0 := by
    by_cases hm : m = 0
    · subst m
      simp [multivariateGamma]
    apply multivariateGamma_ne_zero_of_re_gt
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [Complex.sub_re] at h₁
    linarith
  exact hasIntegralOn_matrixHypergeometricPFQ_euler a₁ b₁ a b hb₁ hb h₁ h₂ T hT hpq

end DLMF.MatrixArgument
