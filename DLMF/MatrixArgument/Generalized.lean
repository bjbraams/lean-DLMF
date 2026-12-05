/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.MatrixArgument.Basic
public import Mathlib.Analysis.Matrix.Order
import DLMF.MatrixArgument.Zonal
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Group.Tannery
import DLMF.MatrixArgument.GammaBeta.GammaIntegrals

/-!
# Generalized hypergeometric functions of matrix argument (DLMF §35.8)

Properties of the generalized hypergeometric series `pFq(a; b; T)` of a real symmetric matrix
argument. The series `matrixHypergeometricPFQ a b T` (DLMF 35.8.1) is defined in
`DLMF.MatrixArgument.Basic`.

## Main results

* `mem_partitions`, `partitions_zero`: the partitions of weight `k`.
* `partitionalShiftedFactorial_ne_zero`: no `[b]_κ` vanishes when `Γ_m(b) ≠ 0` (which is DLMF's
  condition `-b + (j+1)/2 ∉ ℕ`, `1 ≤ j ≤ m`).
* `matrixHypergeometricPFQ_eq_sum_of_neg_nat`: termination when some `a_j` is a nonpositive integer
  (DLMF §35.8(i), corrected, see below).
* `matrixHypergeometricPFQ_summable_of_le`, `matrixHypergeometricPFQ_summable_of_eq_succ`,
  `not_summable_matrixHypergeometricPFQ_of_eq_succ`, `not_summable_matrixHypergeometricPFQ_of_lt`:
  the convergence and divergence statements of DLMF §35.8(i).
* `matrixHypergeometric0F0_eq_expTrace`, `matrixHypergeometric2F1_self_right`,
  `matrixHypergeometric1F0_eq_det_cpow`, `matrixBesselA_eq_matrixHypergeometric0F1`: the special
  cases DLMF 35.8.2–35.8.4.
* `matrixHypergeometric3F2_one_kummer`, `matrixHypergeometric3F2_one_saalschutz`,
  `matrixHypergeometric3F2_one_thomae`: the `₃F₂` formulas DLMF 35.8.5–35.8.7 (the last two
  corrected).
* `matrixHypergeometricPFQ_zero`, `matrixHypergeometricPFQ_conj`: `pFq(a; b; 0) = 1` and orthogonal
  invariance (DLMF 35.8.8 and 35.8.11).
* `tendsto_matrixHypergeometricPFQ_snoc`, `tendsto_matrixHypergeometricPFQ_snoc_denom`: the
  confluence limits DLMF 35.8.9 and 35.8.10.
* `hasIntegralOn_matrixHypergeometricPFQ_laplace`, `hasIntegralOn_matrixHypergeometricPFQ_euler`:
  the Laplace transform DLMF 35.8.12 and the Euler integral DLMF 35.8.13 (corrected).
* `matrixHypergeometricPFQ_fin_one`: for `m = 1` the series reduces to the classical one; `₂F₁` is
  then Mathlib's `ordinaryHypergeometric`.

## Implementation notes

**Source corrections** (all checked numerically for `m = 2` with zonal polynomials computed
from 35.4.2–35.4.3, and for `m = 1` against mpmath):

* §35.8(i), first paragraph: DLMF says the series terminates if `-a_j + (k+1)/2 ∈ ℕ` for some
  `1 ≤ k ≤ m`. Only `k = 1` (`a_j ∈ {0, -1, -2, …}`) gives termination: for `k ≥ 2` the factor
  `(a_j - (k-1)/2)_{κ_k}` vanishes only on partitions with `κ_k` large, and the partitions
  `(n, 0, …, 0)` still contribute (for `m = 2`, `a = 1/2`: `[1/2]_{(n,0)} = (1/2)_n ≠ 0`).
* 35.8.6 (Pfaff–Saalschütz): the printed right-hand side is the reciprocal of the correct one;
  already for `m = 1` it contradicts the classical formula 16.4.3.
* 35.8.7 (Thomae): the numerator parameter `b₂ - a₂` must be `b₂ - a₁`, and `Γ(c)`, `Γ(c + a₃)`
  must be `Γ_m(c)`, `Γ_m(c + a₃)`; for `m = 1` it is then the classical Thomae relation.
* 35.8.13 (Euler integral): the factor is `B_m(b₁ - a₁, a₁)`, not its reciprocal
  (compare 35.6.4; for `m = 1`, `p = q = 0` the printed formula fails).
-/

public noncomputable section

open MeasureTheory Matrix Finset Filter
open scoped Nat MatrixOrder Topology

namespace DLMF.MatrixArgument

/-! ## Partitions -/

/-- `κ` is a partition of weight `k` exactly when it is nonincreasing with parts summing to `k`. -/
theorem mem_partitions {m k : ℕ} {κ : Fin m → ℕ} :
    κ ∈ partitions m k ↔ Antitone κ ∧ ∑ j, κ j = k := by
  unfold partitions
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨fun i j hij => h1 i j hij, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun i j hij => h1 hij, h2⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (κ i)) (Finset.mem_univ j)
    omega

/-- The only partition of weight `0` is the zero partition. -/
theorem partitions_zero (m : ℕ) : partitions m 0 = {0} := by
  ext κ
  rw [mem_partitions, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    funext j
    exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ _)
  · rintro rfl
    exact ⟨fun _ _ _ => le_rfl, by simp⟩

/-- For `m = 1` the only partition of weight `k` is `(k)`. -/
theorem partitions_fin_one (k : ℕ) : partitions 1 k = {fun _ => k} := by
  ext κ
  rw [mem_partitions, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    funext j
    rw [Subsingleton.elim j 0]
    simpa using h
  · rintro rfl
    exact ⟨fun _ _ _ => le_rfl, by simp⟩

/-- `[a]_0 = 1` for the zero partition. -/
theorem partitionalShiftedFactorial_zero {𝕜 : Type*} [Field 𝕜] {m : ℕ} (a : 𝕜) :
    partitionalShiftedFactorial a (0 : Fin m → ℕ) = 1 := by
  simp [partitionalShiftedFactorial]

/-- If `Γ_m(b) ≠ 0` (equivalently `-b + (j+1)/2 ∉ ℕ` for `1 ≤ j ≤ m`), no `[b]_κ` vanishes. -/
theorem partitionalShiftedFactorial_ne_zero {m : ℕ} {b : ℂ} (hb : multivariateGamma m b ≠ 0)
    (κ : Fin m → ℕ) : partitionalShiftedFactorial b κ ≠ 0 := by
  unfold multivariateGamma at hb
  have hΓ : ∀ j : Fin m, Complex.Gamma (b - (j : ℂ) / 2) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb) j (Finset.mem_univ _)
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  intro h
  obtain ⟨i, -, hi⟩ := (ascPochhammer_eval_eq_zero_iff _ _).mp h
  apply hΓ j
  rw [Complex.Gamma_eq_zero_iff]
  exact ⟨i, by rw [hi]; ring⟩

/-! ## Growth bounds for the series 35.8.1 -/

/-- The entries of `H T Hᵀ`, for `H` orthogonal, are bounded by `∑ |T_{cd}|`. -/
theorem abs_orthogonal_conj_apply_le {m : ℕ} (H : Matrix.orthogonalGroup (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) :
    |((H : Matrix (Fin m) (Fin m) ℝ) * T * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ) a b| ≤
      ∑ c, ∑ d, |T c d| := by
  have hH : ∀ i j, |(H : Matrix (Fin m) (Fin m) ℝ) i j| ≤ 1 := fun i j => by
    have := entry_norm_bound_of_unitary H.2 i j
    rwa [Real.norm_eq_abs] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul]
  calc |(H : Matrix (Fin m) (Fin m) ℝ) a c| * |T c d| * |(H : Matrix (Fin m) (Fin m) ℝ) b d|
      ≤ 1 * |T c d| * 1 := by gcongr <;> exact hH _ _
    _ = |T c d| := by ring

/-- Crude bound `|Z_κ(T)| ≤ Z_κ(I) (m! (∑ |T_{cd}| + 1))^{|κ|}` for a partition `κ`. -/
theorem abs_zonalPolynomial_le {m : ℕ} {κ : Fin m → ℕ} (hκ : Antitone κ)
    (T : Matrix (Fin m) (Fin m) ℝ) :
    |zonalPolynomial κ T| ≤
      zonalPolynomialAtOne κ * ((m ! : ℝ) * (∑ c, ∑ d, |T c d| + 1)) ^ (∑ j, κ j) := by
  set M : ℝ := ∑ c, ∑ d, |T c d|
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  set c : ℝ := (m ! : ℝ) * (M + 1)
  have hc : 0 < c := by positivity
  have hT : T = c • (c⁻¹ • T) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hT, zonalPolynomial_smul κ hκ, abs_mul, abs_pow, abs_of_pos hc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold zonalPolynomial
  rw [abs_mul, abs_of_nonneg (zonalPolynomialAtOne_nonneg hκ)]
  refine mul_le_of_le_one_right (zonalPolynomialAtOne_nonneg hκ) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (Filter.Eventually.of_forall fun H => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [abs_pow]
  refine pow_le_one₀ (abs_nonneg _) ?_
  have hj : j.1 + 1 ≤ m := j.2
  simp only [leadingMinor, hj, dite_true]
  have hent : ∀ a b, |((H : Matrix (Fin m) (Fin m) ℝ) * (c⁻¹ • T) *
      (H : Matrix (Fin m) (Fin m) ℝ)ᵀ).submatrix (Fin.castLE hj) (Fin.castLE hj) a b| ≤
      (m ! : ℝ)⁻¹ := by
    intro a b
    refine (abs_orthogonal_conj_apply_le H _ _ _).trans ?_
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
    simp_rw [← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hc]
    calc M = (m ! : ℝ) * (m ! : ℝ)⁻¹ * M := by rw [mul_inv_cancel₀ hf.ne', one_mul]
      _ ≤ (m ! : ℝ) * (M + 1) * (m ! : ℝ)⁻¹ := by
        rw [mul_right_comm]; gcongr; linarith
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hent
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  refine h.trans ?_
  have hle : ((j.1 + 1) ! : ℝ) ≤ m ! := by exact_mod_cast Nat.factorial_le hj
  have hi : (m ! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))
  calc ((j.1 + 1) ! : ℝ) * (m ! : ℝ)⁻¹ ^ (j.1 + 1) ≤ (m ! : ℝ) * (m ! : ℝ)⁻¹ ^ 1 := by
        exact mul_le_mul hle (pow_le_pow_of_le_one (by positivity) hi (by omega))
          (by positivity) (by positivity)
    _ = 1 := by rw [pow_one, mul_inv_cancel₀ hf.ne']

/-- `‖[a]_κ‖ ≤ C 2^{|κ|} ∏_j k_j!` for a constant `C` depending on `a` and `m`. -/
theorem exists_norm_partitionalShiftedFactorial_le (m : ℕ) (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : Fin m → ℕ, ‖partitionalShiftedFactorial a κ‖ ≤
      C * 2 ^ (∑ j, κ j) * ∏ j, ((κ j)! : ℝ) :=
  exists_norm_partitionalShiftedFactorial_le_pow_mul m a one_lt_two

/-- If `Γ_m(b) ≠ 0`, then `∏_j k_j! ≤ C 2^{|κ|} ‖[b]_κ‖` for a constant `C`. -/
theorem exists_prod_factorial_le_norm_partitionalShiftedFactorial {m : ℕ} {b : ℂ}
    (hb : multivariateGamma m b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : Fin m → ℕ, ∏ j, ((κ j)! : ℝ) ≤
      C * 2 ^ (∑ j, κ j) * ‖partitionalShiftedFactorial b κ‖ := by
  unfold multivariateGamma at hb
  have hΓ : ∀ j : Fin m, Complex.Gamma (b - (j : ℂ) / 2) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hb) j (Finset.mem_univ _)
  have h : ∀ j : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (n ! : ℝ) ≤ C * 2 ^ n * ‖(ascPochhammer ℂ n).eval (b - (j : ℂ) / 2)‖ := by
    intro j
    obtain ⟨C, hC, hle⟩ := exists_norm_ascPochhammer_eval_le_pow 1 (b - (j : ℂ) / 2) (θ := 2)
      (hθ := one_lt_two) (fun i hi => by
      apply hΓ j
      rw [show b - (j : ℂ) / 2 = -i by linear_combination hi]
      exact Complex.Gamma_neg_nat_eq_zero i)
    refine ⟨C, hC, fun n => ?_⟩
    have := hle n
    rwa [ascPochhammer_eval_one, Complex.norm_natCast] at this
  choose C hC hle using h
  refine ⟨∏ j, C j, Finset.prod_nonneg fun j _ => hC j, fun κ => ?_⟩
  rw [partitionalShiftedFactorial, norm_prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hle j (κ j)

/-- For `p ≤ q` numerator and regular denominator parameters, the coefficient
`[a₁]_κ ⋯ [a_p]_κ / ([b₁]_κ ⋯ [b_q]_κ)` of the series 35.8.1 is at most `D 2^{(p+q)|κ|}`. -/
theorem exists_norm_coeff_le {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p ≤ q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ κ : Fin m → ℕ,
      ‖(∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ)‖ ≤
        D * (2 ^ (p + q)) ^ (∑ j, κ j) := by
  choose C hC hCle using fun i => exists_norm_partitionalShiftedFactorial_le m (a i)
  choose C' hC' hC'le using fun j =>
    exists_prod_factorial_le_norm_partitionalShiftedFactorial (hb j)
  refine ⟨(∏ i, C i) * ∏ j, C' j, mul_nonneg (Finset.prod_nonneg fun i _ => hC i)
    (Finset.prod_nonneg fun j _ => hC' j), fun κ => ?_⟩
  set F : ℝ := ∏ j, ((κ j)! : ℝ)
  set k := ∑ j, κ j
  have hF : 1 ≤ F := Finset.one_le_prod₀ fun j _ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : (∏ j, partitionalShiftedFactorial (b j) κ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => partitionalShiftedFactorial_ne_zero (hb j) κ
  have hnum : ‖∏ i, partitionalShiftedFactorial (a i) κ‖ ≤ ((∏ i, C i) * 2 ^ (p * k)) * F ^ p := by
    rw [norm_prod]
    calc ∏ i, ‖partitionalShiftedFactorial (a i) κ‖ ≤ ∏ i : Fin p, (C i * 2 ^ k * F) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hCle i κ
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
        ring
  have hdenle : F ^ q ≤ ((∏ j, C' j) * 2 ^ (q * k)) *
      ‖∏ j, partitionalShiftedFactorial (b j) κ‖ := by
    rw [norm_prod]
    calc F ^ q = ∏ _j : Fin q, F := by simp
      _ ≤ ∏ j, (C' j * 2 ^ k * ‖partitionalShiftedFactorial (b j) κ‖) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hC'le j κ
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
        ring
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hden)]
  calc _ ≤ ((∏ i, C i) * 2 ^ (p * k)) * F ^ p := hnum
    _ ≤ ((∏ i, C i) * 2 ^ (p * k)) * F ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF hpq)
          (mul_nonneg (Finset.prod_nonneg fun i _ => hC i) (by positivity))
    _ ≤ ((∏ i, C i) * 2 ^ (p * k)) * (((∏ j, C' j) * 2 ^ (q * k)) *
          ‖∏ j, partitionalShiftedFactorial (b j) κ‖) := by
        gcongr
        exact mul_nonneg (Finset.prod_nonneg fun i _ => hC i) (by positivity)
    _ = _ := by rw [← pow_mul, add_mul, pow_add, mul_comm p k, mul_comm q k]; ring

/-- `∑_{|κ|=k} Z_κ(I) = m^k`, the case `T = I` of DLMF 35.4.6. -/
theorem sum_zonalPolynomialAtOne (m k : ℕ) :
    ∑ κ ∈ partitions m k, zonalPolynomialAtOne κ = (m : ℝ) ^ k := by
  have h := sum_zonalPolynomial k (1 : Matrix (Fin m) (Fin m) ℝ) Matrix.isHermitian_one
  simp only [zonalPolynomial_one, Matrix.trace_one, Fintype.card_fin] at h
  exact h

/-- If every coefficient `c κ` with `|κ| = k` is bounded by `B`, then
`∑_{|κ|=k} ‖c κ Z_κ(T)‖ ≤ B (m · m! (∑ |T_{cd}| + 1))^k`. -/
theorem sum_norm_mul_zonalPolynomial_le {m : ℕ} (k : ℕ) (c : (Fin m → ℕ) → ℂ) {B : ℝ}
    (hc : ∀ κ ∈ partitions m k, ‖c κ‖ ≤ B) (T : Matrix (Fin m) (Fin m) ℝ) :
    ∑ κ ∈ partitions m k, ‖c κ * (zonalPolynomial κ T : ℂ)‖ ≤
      B * ((m : ℝ) * ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1))) ^ k := by
  calc ∑ κ ∈ partitions m k, ‖c κ * (zonalPolynomial κ T : ℂ)‖
      ≤ ∑ κ ∈ partitions m k, B * (zonalPolynomialAtOne κ *
          ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1)) ^ k) := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := abs_zonalPolynomial_le hanti T
        rw [hw] at this
        exact mul_le_mul (hc κ hκ) this (abs_nonneg _) ((norm_nonneg _).trans (hc κ hκ))
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_zonalPolynomialAtOne, ← mul_pow]

/-- There is `E ≥ 0`, depending only on `m`, such that if every coefficient `c κ` with `|κ| = k`
is bounded by `B ≥ 0`, then `∑_{|κ|=k} ‖c κ Z_κ(T)‖ ≤ B (E · m! (∑ |T_{cd}| + 1))^k`. -/
theorem exists_sum_norm_mul_zonalPolynomial_le (m : ℕ) : ∃ E : ℝ, 0 ≤ E ∧
    ∀ (k : ℕ) (c : (Fin m → ℕ) → ℂ) {B : ℝ}, 0 ≤ B → (∀ κ ∈ partitions m k, ‖c κ‖ ≤ B) →
      ∀ T : Matrix (Fin m) (Fin m) ℝ, ∑ κ ∈ partitions m k, ‖c κ * (zonalPolynomial κ T : ℂ)‖ ≤
        B * (E * ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1))) ^ k := by
  obtain ⟨E, hE, hsum⟩ := exists_sum_zonalPolynomialAtOne_le_pow m
  refine ⟨E, hE, fun k c B hB hc T => ?_⟩
  calc ∑ κ ∈ partitions m k, ‖c κ * (zonalPolynomial κ T : ℂ)‖
      ≤ ∑ κ ∈ partitions m k, B * (zonalPolynomialAtOne κ *
          ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1)) ^ k) := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := abs_zonalPolynomial_le hanti T
        rw [hw] at this
        exact mul_le_mul (hc κ hκ) this (abs_nonneg _) hB
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, mul_pow E]
        gcongr
        exact hsum k

/-- `‖(1/k!) ∑_{|κ|=k} f κ‖ ≤ ∑_{|κ|=k} ‖f κ‖ / k!`. -/
theorem norm_one_div_factorial_mul_sum_le {m : ℕ} (k : ℕ) (f : (Fin m → ℕ) → ℂ) :
    ‖(1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, f κ‖ ≤
      ∑ κ ∈ partitions m k, ‖f κ‖ / (k ! : ℝ) := by
  rw [← Finset.sum_div, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
  gcongr
  exact norm_sum_le _ _

/-- `(γ + s)_n γ^{-n} → 1` as the real variable `γ → +∞`. -/
theorem tendsto_ascPochhammer_eval_add_mul_inv_pow (s : ℂ) (n : ℕ) :
    Tendsto (fun γ : ℝ => (ascPochhammer ℂ n).eval ((γ : ℂ) + s) * ((γ : ℂ)⁻¹) ^ n) atTop
      (𝓝 1) := by
  have hinv : Tendsto (fun γ : ℝ => (γ : ℂ)⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : Tendsto (fun γ : ℝ => ((γ : ℂ) + s + n) * (γ : ℂ)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun γ : ℝ => 1 + (s + n) * (γ : ℂ)⁻¹) atTop (𝓝 (1 + (s + n) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with γ hγ
      have : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
      field_simp
      ring
    have := ih.mul hstep
    rw [one_mul] at this
    refine this.congr fun γ => ?_
    rw [ascPochhammer_succ_eval, pow_succ]
    ring

/-- `[γ]_κ γ^{-|κ|} → 1` as the real variable `γ → +∞`. -/
theorem tendsto_partitionalShiftedFactorial_mul_inv_pow {m : ℕ} (κ : Fin m → ℕ) :
    Tendsto (fun γ : ℝ => partitionalShiftedFactorial (γ : ℂ) κ * ((γ : ℂ)⁻¹) ^ (∑ j, κ j))
      atTop (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin m)) fun j _ =>
    tendsto_ascPochhammer_eval_add_mul_inv_pow (-(j : ℂ) / 2) (κ j)
  rw [Finset.prod_const_one] at h
  refine h.congr fun γ => ?_
  rw [partitionalShiftedFactorial, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [neg_div, ← sub_eq_add_neg]

/-- For `0 < γ₀ ≤ γ` and `-γ₀ ≤ s ≤ 0`, `‖(γ + s)_n‖ γ^{-n} ≤ ‖(γ₀)_n‖ γ₀^{-n}`. -/
theorem norm_ascPochhammer_eval_mul_inv_pow_le {γ₀ γ s : ℝ} (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ)
    (hs : -γ₀ ≤ s) (hs' : s ≤ 0) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval ((γ : ℂ) + s)‖ * γ⁻¹ ^ n ≤
      ‖(ascPochhammer ℂ n).eval (γ₀ : ℂ)‖ * γ₀⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hγp : 0 < γ := hγ₀.trans_le hγ
    have hstep : ‖(γ : ℂ) + s + n‖ * γ⁻¹ ≤ ‖(γ₀ : ℂ) + n‖ * γ₀⁻¹ := by
      have e1 : (γ : ℂ) + s + n = ((γ + s + n : ℝ) : ℂ) := by push_cast; ring
      have e2 : (γ₀ : ℂ) + n = ((γ₀ + n : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]),
        abs_of_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hγp hγ₀]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [hn, hγ₀, hγ, hs']
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul, norm_mul, pow_succ, pow_succ]
    calc ‖(ascPochhammer ℂ n).eval ((γ : ℂ) + s)‖ * ‖(γ : ℂ) + s + n‖ * (γ⁻¹ ^ n * γ⁻¹)
        = (‖(ascPochhammer ℂ n).eval ((γ : ℂ) + s)‖ * γ⁻¹ ^ n) * (‖(γ : ℂ) + s + n‖ * γ⁻¹) := by
          ring
      _ ≤ (‖(ascPochhammer ℂ n).eval (γ₀ : ℂ)‖ * γ₀⁻¹ ^ n) * (‖(γ₀ : ℂ) + n‖ * γ₀⁻¹) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by ring

/-- For `γ₀ ≥ m/2`, `γ₀ > 0`, there is `C` with `‖[γ]_κ γ^{-|κ|}‖ ≤ C (2/γ₀)^{|κ|} |κ|!` for all
real `γ ≥ γ₀` and all `κ`. -/
theorem exists_norm_partitionalShiftedFactorial_mul_inv_pow_le (m : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hm : (m : ℝ) / 2 ≤ γ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, γ₀ ≤ γ → ∀ κ : Fin m → ℕ,
      ‖partitionalShiftedFactorial (γ : ℂ) κ * ((γ : ℂ)⁻¹) ^ (∑ j, κ j)‖ ≤
        C * (2 / γ₀) ^ (∑ j, κ j) * ((∑ j, κ j)! : ℝ) := by
  obtain ⟨C, hC, hle⟩ := exists_norm_ascPochhammer_eval_le_pow (γ₀ : ℂ) 1
    (fun i => by norm_cast; omega) one_lt_two
  refine ⟨C ^ m, by positivity, fun γ hγ κ => ?_⟩
  have hγp : 0 < γ := hγ₀.trans_le hγ
  have hfac : (∏ j, ((κ j)! : ℝ)) ≤ ((∑ j, κ j)! : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum _ _)
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγp,
    partitionalShiftedFactorial, norm_prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  calc ∏ j, ‖(ascPochhammer ℂ (κ j)).eval ((γ : ℂ) - (j : ℂ) / 2)‖ * γ⁻¹ ^ κ j
      ≤ ∏ j : Fin m, (C * (2 / γ₀) ^ κ j * ((κ j)! : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        have hj : (j : ℝ) < m := by exact_mod_cast j.2
        have h1 := norm_ascPochhammer_eval_mul_inv_pow_le hγ₀ hγ (s := -(j : ℝ) / 2)
          (by linarith) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith) (κ j)
        have e : (γ : ℂ) - (j : ℂ) / 2 = (γ : ℂ) + ((-(j : ℝ) / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [e]
        refine h1.trans ?_
        have h2 := hle (κ j)
        rw [ascPochhammer_eval_one, Complex.norm_natCast] at h2
        calc ‖(ascPochhammer ℂ (κ j)).eval (γ₀ : ℂ)‖ * γ₀⁻¹ ^ κ j
            ≤ C * 2 ^ κ j * ((κ j)! : ℝ) * γ₀⁻¹ ^ κ j :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
    _ = C ^ m * (2 / γ₀) ^ (∑ j, κ j) * ∏ j, ((κ j)! : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)

/-- `γ^{|κ|} / [γ]_κ → 1` as the real variable `γ → +∞`. -/
theorem tendsto_pow_div_partitionalShiftedFactorial {m : ℕ} (κ : Fin m → ℕ) :
    Tendsto (fun γ : ℝ => (γ : ℂ) ^ (∑ j, κ j) / partitionalShiftedFactorial (γ : ℂ) κ)
      atTop (𝓝 1) := by
  have h := (tendsto_partitionalShiftedFactorial_mul_inv_pow κ).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun γ => ?_
  rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]

/-- For `ρ > 1` and `γ ≥ ρ m / (2(ρ - 1)) + 1`, `‖γ^n / (γ - l/2)_n‖ ≤ ρ^n` whenever `l ≤ m`. -/
theorem norm_pow_div_ascPochhammer_eval_le {m : ℕ} {ρ γ : ℝ} (hρ : 1 < ρ)
    (hγ : ρ * m / (2 * (ρ - 1)) + 1 ≤ γ) {l : ℝ} (hl : l ≤ m) (n : ℕ) :
    ‖(γ : ℂ) ^ n / (ascPochhammer ℂ n).eval ((γ : ℂ) - l / 2)‖ ≤ ρ ^ n := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq : 0 ≤ ρ * m / (2 * (ρ - 1)) :=
    div_nonneg (mul_nonneg (by linarith) hm0) (by linarith)
  have hγ0 : 0 < γ := by linarith
  have hkey : γ ≤ ρ * (γ - m / 2) := by
    have : ρ * m / (2 * (ρ - 1)) * (2 * (ρ - 1)) = ρ * m := by field_simp
    nlinarith [hρ1, hm0]
  have hγm : 0 < γ - m / 2 := by nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ, pow_succ, mul_div_mul_comm, norm_mul]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    have e : (γ : ℂ) - l / 2 + n = ((γ - l / 2 + n : ℝ) : ℂ) := by push_cast; ring
    have hpos : 0 < γ - l / 2 + n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [e, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hγ0, abs_of_pos hpos, div_le_iff₀ hpos]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- For `ρ > 1` and `γ ≥ ρ m / (2(ρ - 1)) + 1`, `‖γ^{|κ|} / [γ]_κ‖ ≤ ρ^{|κ|}`. -/
theorem norm_pow_div_partitionalShiftedFactorial_le {m : ℕ} {ρ γ : ℝ} (hρ : 1 < ρ)
    (hγ : ρ * m / (2 * (ρ - 1)) + 1 ≤ γ) (κ : Fin m → ℕ) :
    ‖(γ : ℂ) ^ (∑ j, κ j) / partitionalShiftedFactorial (γ : ℂ) κ‖ ≤ ρ ^ (∑ j, κ j) := by
  rw [partitionalShiftedFactorial, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib,
    norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have hj : (j : ℝ) ≤ m := by exact_mod_cast j.2.le
  have := norm_pow_div_ascPochhammer_eval_le hρ hγ hj (κ j)
  push_cast at this
  exact this

/-- The spectral norm is absolutely homogeneous. -/
theorem matrixSpectralNorm_smul {m : ℕ} (c : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixSpectralNorm (c • T) = |c| * matrixSpectralNorm T := by
  unfold matrixSpectralNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

/-- A series of integrable functions whose norms have summable integrals, and which converges
almost everywhere, has an integrable sum. -/
theorem integrable_tsum_of_summable_integral_norm {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {F : ℕ → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ)
    (hF : ∀ᵐ a ∂μ, Summable fun i => F i a) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a => ∑ i ∈ Finset.range n, F i a)
    (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF_int i).1)
    (hF.mono fun a ha => ha.hasSum.tendsto_sum_nat), ?_⟩
  refine (lt_of_le_of_lt (lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm) ?_)
  rw [lintegral_tsum fun i => (hF_int i).1.eNorm]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hF_sum]
  exact ENNReal.ofReal_lt_top

/-- `Z_κ(X) ≥ 0` for a partition `κ` and positive definite `X`. -/
theorem zonalPolynomial_nonneg {m : ℕ} {κ : Fin m → ℕ} (hκ : Antitone κ)
    {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef) : 0 ≤ zonalPolynomial κ X := by
  unfold zonalPolynomial
  refine mul_nonneg (zonalPolynomialAtOne_nonneg hκ) (integral_nonneg fun H => ?_)
  refine Finset.prod_nonneg fun j _ => pow_nonneg ?_ _
  have hj : j.1 + 1 ≤ m := j.2
  have hY : ((H : Matrix (Fin m) (Fin m) ℝ) * X * (H : Matrix (Fin m) (Fin m) ℝ)ᵀ).PosDef := by
    have hHu : IsUnit (H : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
      have hH : (H : Matrix (Fin m) (Fin m) ℝ)ᵀ * (H : Matrix (Fin m) (Fin m) ℝ) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp H.2
      rw [Matrix.isUnit_iff_isUnit_det]
      have hd := congrArg Matrix.det hH
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd
    have := hX.conjTranspose_mul_mul_same (B := (H : Matrix (Fin m) (Fin m) ℝ)ᵀ)
      ((Matrix.mulVec_injective_iff_isUnit).mpr hHu)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  simp only [leadingMinor, hj, dite_true]
  exact (hY.submatrix (Fin.castLE_injective hj)).det_pos.le

open scoped Matrix.Norms.L2Operator in
/-- If `T > I` (that is `T` and `T - I` positive definite), then `‖T⁻¹‖ < 1`. -/
theorem matrixSpectralNorm_inv_lt_one {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef)
    (hT1 : (T - 1).PosDef) : matrixSpectralNorm T⁻¹ < 1 := by
  have hB := hT.inv
  have hnorm : matrixSpectralNorm T⁻¹ = ‖T⁻¹‖ := rfl
  rw [hnorm, hB.1.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    pi_norm_lt_iff one_pos]
  intro i
  have hμ := hB.eigenvalues_pos i
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs,
    abs_of_pos hμ]
  set v : Fin m → ℝ := ⇑(hB.1.eigenvectorBasis i)
  have hv : T⁻¹ *ᵥ v = hB.1.eigenvalues i • v := hB.1.mulVec_eigenvectorBasis i
  have hTB : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hT.det_pos.ne'.isUnit
  have hTv : hB.1.eigenvalues i • (T *ᵥ v) = v := by
    rw [← mulVec_smul, ← hv, mulVec_mulVec, hTB, one_mulVec]
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 := (hB.1.eigenvectorBasis.orthonormal.1 i)
    have h2 := EuclideanSpace.inner_eq_star_dotProduct (hB.1.eigenvectorBasis i)
      (hB.1.eigenvectorBasis i)
    rw [real_inner_self_eq_norm_sq, h1, one_pow] at h2
    rw [dotProduct_comm]
    exact h2.symm
  have hvne : v ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hvv
    exact zero_ne_one hvv
  have hpos := hT1.dotProduct_mulVec_pos hvne
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hvv] at hpos
  have hrel : hB.1.eigenvalues i * (star v ⬝ᵥ (T *ᵥ v)) = 1 := by
    rw [← smul_eq_mul, ← dotProduct_smul, hTv, hvv]
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- If `0 ≤ r` is below the spectral norm of a real symmetric `T`, then `|(HTHᵀ)₁₁| > r` for some
orthogonal `H` (rotate an eigenvector of an eigenvalue of modulus above `r` to the first axis). -/
theorem exists_lt_abs_orthogonal_conj_apply_zero {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hT : T.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hrT : r < matrixSpectralNorm T) : ∃ H : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      r < |((H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
        (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0| := by
  obtain ⟨i, hi⟩ : ∃ i, r < |hT.eigenvalues i| := by
    rw [show matrixSpectralNorm T = ‖T‖ from rfl, hT.spectral_theorem,
      Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal] at hrT
    by_contra h
    simp only [not_exists, not_lt] at h
    refine absurd ((pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_) (not_le.mpr hrT)
    simpa [Real.norm_eq_abs] using h i
  set U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hT.eigenvectorUnitary.1 with hU
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hT.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set D := Matrix.diagonal hT.eigenvalues with hDdef
  have hD : Uᵀ * T * U = D := by
    have h := hT.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] at h
    rw [← hU, ← hDdef] at h
    rw [congrArg (fun M => Uᵀ * M * U) h]
    simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  set σ := Equiv.swap (0 : Fin (m + 1)) i
  set H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Uᵀ.submatrix σ id with hH
  have hHmem : H ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, hH, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    have := Matrix.submatrix_mul_equiv Uᵀ U σ (Equiv.refl _) σ
    simp only [Equiv.coe_refl] at this
    rw [this, hUU, Matrix.submatrix_one_equiv]
  refine ⟨⟨H, hHmem⟩, ?_⟩
  have hentry : (H * T * Hᵀ) 0 0 = (Uᵀ * T * U) (σ 0) (σ 0) := by
    simp only [hH, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id]
  simp only
  rw [hentry, hD, hDdef]
  simpa [σ] using hi

/-- If `0 < r < |(H₀TH₀ᵀ)₁₁|`, the even moments of `H ↦ (HTHᵀ)₁₁` are at least `c r^{2k}`. -/
theorem exists_mul_pow_le_integral_conj_apply_zero_pow {m : ℕ}
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {r : ℝ} (hrpos : 0 < r)
    (H₀ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hH₀ : r < |((H₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
        (H₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0|) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * r ^ (2 * k) ≤
      ∫ H, ((H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
        (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0 ^ (2 * k) ∂orthogonalHaar (m + 1) := by
  set f : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ := fun H =>
    ((H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
      (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0
  have hfc : Continuous f := ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_transpose).matrix_elem 0 0
  set U := {H | r < |f H|}
  have hU : IsOpen U := isOpen_lt continuous_const hfc.abs
  have hμ : 0 < orthogonalHaar (m + 1) U := hU.measure_pos _ ⟨H₀, hH₀⟩
  refine ⟨(orthogonalHaar (m + 1) U).toReal,
    ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _), fun k => ?_⟩
  have hint : Integrable (fun H => f H ^ (2 * k)) (orthogonalHaar (m + 1)) :=
    (hfc.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (orthogonalHaar (m + 1) U).toReal * r ^ (2 * k)
      = ∫ _ in U, r ^ (2 * k) ∂orthogonalHaar (m + 1) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ∫ H in U, f H ^ (2 * k) ∂orthogonalHaar (m + 1) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hint.integrableOn hU.measurableSet fun H hH => ?_
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg r)
          (by rw [← sq_abs (f H)]; exact pow_le_pow_left₀ hrpos.le (le_of_lt hH) 2) k
    _ ≤ ∫ H, f H ^ (2 * k) ∂orthogonalHaar (m + 1) :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun H => by
          show (0 : ℝ) ≤ f H ^ (2 * k)
          rw [pow_mul]; positivity)

/-- For the one-part partition `(k, 0, …, 0)`, `Z_{(k)}(T) = Z_{(k)}(I) ∫ ((HTHᵀ)₁₁)^k dH`. -/
theorem zonalPolynomial_single (m k : ℕ) (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    zonalPolynomial (fun j : Fin (m + 1) => if j = 0 then k else 0) T =
      zonalPolynomialAtOne (fun j : Fin (m + 1) => if j = 0 then k else 0) *
        ∫ H, ((H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
          (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0 ^ k ∂orthogonalHaar (m + 1) := by
  rw [zonalPolynomial]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
  simp only
  rw [Fin.prod_univ_succ, Finset.prod_eq_one]
  · have hn : nextPart (fun j : Fin (m + 1) => if j = 0 then k else 0) 0 = 0 := by
      unfold nextPart; split_ifs <;> simp [Fin.ext_iff]
    rw [hn, Nat.sub_zero, mul_one, leadingMinor]
    simp only [Fin.val_zero, zero_add, show 1 ≤ m + 1 by omega, ↓reduceDIte, ↓reduceIte]
    congr 1
    exact Matrix.det_fin_one _
  · exact fun j _ => by simp [Fin.succ_ne_zero]

/-- `Z_{(k)}(I) = k! 4^k ((m+1)/2)_k / (2k)!` for the one-part partition `(k, 0, …, 0)` with
`m + 1` parts. -/
theorem zonalPolynomialAtOne_single (m k : ℕ) :
    zonalPolynomialAtOne (fun j : Fin (m + 1) => if j = 0 then k else 0) =
      (k ! : ℝ) * 4 ^ k * (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) / ((2 * k)! : ℕ) := by
  set κ : Fin (m + 1) → ℕ := fun j => if j = 0 then k else 0 with hκ
  have hsum : ∑ j, κ j = k := by simp [hκ]
  have hshift : partitionalShiftedFactorial (((m + 1 : ℕ) : ℝ) / 2) κ =
      (ascPochhammer ℝ k).eval (((m : ℝ) + 1) / 2) := by
    simp [partitionalShiftedFactorial, hκ, Fin.prod_univ_succ, Fin.succ_ne_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlen : partitionLength κ = 0 := by simp [partitionLength, hκ]
    rw [zonalPolynomialAtOne, hlen, hsum, hshift]
    simp
  · have hlen : partitionLength κ = 1 := by
      rw [partitionLength, Finset.card_eq_one]
      refine ⟨0, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hκ]
      split_ifs with h <;> simp [h, hk.ne']
    rw [zonalPolynomialAtOne, hlen, hsum, hshift]
    have hP : (∏ j : Fin (m + 1), ∏ l : Fin (m + 1),
        if j < l ∧ l.1 < 1 then (2 * (κ j : ℝ) - 2 * (κ l : ℝ) - (j : ℝ) + (l : ℝ))
          else 1) = 1 := by
      exact Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun l _ =>
        ite_eq_right_iff.mpr fun h => absurd (show j.1 < l.1 from h.1) (by omega)
    have hQ : (∏ j : Fin (m + 1), if j.1 < 1 then
        (((2 * κ j + 1 - 1 - j.1)! : ℕ) : ℝ) else 1) = ((2 * k)! : ℕ) := by
      simp [hκ]
    rw [hP, hQ, pow_mul]
    norm_num

/-- `(x)_n ≤ (y)_n` for `0 < x ≤ y`. -/
theorem ascPochhammer_eval_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) ((ascPochhammer_pos n x hx).le.trans ih)

/-- `(2k)! = k! 4^k (1/2)_k`. -/
theorem factorial_two_mul_eq_ascPochhammer_half (k : ℕ) :
    (((2 * k)! : ℕ) : ℝ) = (k ! : ℝ) * 4 ^ k * (ascPochhammer ℝ k).eval (1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    push_cast [ih]
    ring

/-- `Z_{(k)}(I) ≥ 1` for the one-part partition `(k, 0, …, 0)`. -/
theorem one_le_zonalPolynomialAtOne_single (m k : ℕ) :
    1 ≤ zonalPolynomialAtOne (fun j : Fin (m + 1) => if j = 0 then k else 0) := by
  rw [zonalPolynomialAtOne_single, le_div_iff₀ (by positivity), one_mul,
    factorial_two_mul_eq_ascPochhammer_half]
  gcongr
  exact ascPochhammer_eval_le_of_le (by norm_num)
    (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) k

/-- Lower bound for the series 35.8.1 along the one-part partitions `(2k, 0, …, 0)`: if
`0 < r < |(H₀TH₀ᵀ)₁₁|` and `θ > 1`, then the `2k`-th term times `θ^{2k(p+q)} (2k)!^{q+1}` is at
least `c (2k)!^p r^{2k}`. -/
theorem exists_mul_le_sum_norm_mul_zonalPolynomial {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i (n : ℕ), a i ≠ -n) (hb : ∀ j, multivariateGamma (m + 1) (b j) ≠ 0)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {r : ℝ} (hr : 0 < r)
    (H₀ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (hH₀ : r < |((H₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * T *
        (H₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) 0 0|) {θ : ℝ} (hθ : 1 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((2 * k)! : ℝ) ^ p * r ^ (2 * k) ≤
      (∑ κ ∈ partitions (m + 1) (2 * k), ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ /
          ((2 * k)! : ℝ)) * ((θ ^ (2 * k)) ^ (p + q) * ((2 * k)! : ℝ) ^ q * (2 * k)!) := by
  obtain ⟨c0, hc0, hint⟩ := exists_mul_pow_le_integral_conj_apply_zero_pow T hr H₀ hH₀
  have ha' : ∀ i (n : ℕ), a i + n ≠ 0 := fun i n h => ha i n (by linear_combination h)
  have h1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n => by
    rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
  choose A _ hA using fun i => exists_norm_ascPochhammer_eval_le_pow 1 (a i) (ha' i) hθ
  choose B _ hB using fun j => exists_norm_ascPochhammer_eval_le_pow (b j) 1 h1 hθ
  choose E _ hE using fun j => exists_prod_factorial_le_norm_partitionalShiftedFactorial (hb j)
  set κ : ℕ → Fin (m + 1) → ℕ := fun n j => if j = 0 then n else 0 with hκ
  have hsumκ : ∀ n, ∑ j, κ n j = n := fun n => by simp [hκ]
  have hκmem : ∀ n, κ n ∈ partitions (m + 1) n := by
    refine fun n => mem_partitions.mpr ⟨fun i j hij => ?_, hsumκ n⟩
    rcases eq_or_ne j 0 with rfl | hj
    · simp [le_antisymm hij (Fin.zero_le _)]
    · simp [hκ, hj]
  have hshift : ∀ (x : ℂ) n, partitionalShiftedFactorial x (κ n) = (ascPochhammer ℂ n).eval x :=
    fun x n => by simp [partitionalShiftedFactorial, hκ, Fin.prod_univ_succ, Fin.succ_ne_zero]
  have hfact : ∀ n, ∏ j, ((κ n j)! : ℝ) = n ! := fun n => by
    simp [hκ, Fin.prod_univ_succ, Fin.succ_ne_zero]
  have hbpos : ∀ j n, 0 < ‖(ascPochhammer ℂ n).eval (b j)‖ := fun j n => by
    have h := hE j (κ n)
    rw [hfact, hsumκ, hshift] at h
    exact (norm_nonneg _).lt_of_ne fun h0 =>
      absurd (h.trans_eq (by rw [← h0, mul_zero])) (not_le.mpr (by positivity))
  have hnum : ∀ n, (n ! : ℝ) ^ p ≤ (∏ i, A i) * (θ ^ n) ^ p *
      ∏ i, ‖(ascPochhammer ℂ n).eval (a i)‖ := fun n => by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin p => (n ! : ℝ))
      (fun _ _ => by positivity) fun i _ => (by simpa [ascPochhammer_eval_one] using hA i n :
        (n ! : ℝ) ≤ A i * θ ^ n * ‖(ascPochhammer ℂ n).eval (a i)‖)
    rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
  have hden : ∀ n, ∏ j, ‖(ascPochhammer ℂ n).eval (b j)‖ ≤
      (∏ j, B j) * (θ ^ n) ^ q * (n ! : ℝ) ^ q := fun n => by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) fun j _ =>
      (by simpa [ascPochhammer_eval_one] using hB j n :
        ‖(ascPochhammer ℂ n).eval (b j)‖ ≤ B j * θ ^ n * (n ! : ℝ))
    rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
  set PA := ∏ i, A i
  set PB := ∏ j, B j
  have hPApos : 0 < PA := Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (by simpa using hA i 0)
  have hPBpos : 0 < PB := Finset.prod_pos fun j _ => lt_of_lt_of_le one_pos (by simpa using hB j 0)
  refine ⟨c0 / (PA * PB), by positivity, fun k => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun κ' => ‖(∏ i,
    partitionalShiftedFactorial (a i) κ') / (∏ j, partitionalShiftedFactorial (b j) κ') *
      (zonalPolynomial κ' T : ℂ)‖ / ((2 * k) ! : ℝ)) (fun _ _ => by positivity)
        (hκmem (2 * k))) (by positivity))
  set n := 2 * k
  have hZ : c0 * r ^ n ≤ zonalPolynomial (κ n) T := by
    rw [hκ, zonalPolynomial_single]
    exact (one_mul _).symm.le.trans (mul_le_mul (one_le_zonalPolynomialAtOne_single m n)
      (hint k) (by positivity) (by linarith [one_le_zonalPolynomialAtOne_single m n]))
  have hZpos : 0 < zonalPolynomial (κ n) T := lt_of_lt_of_le (by positivity) hZ
  rw [norm_mul, norm_div, norm_prod, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hZpos]
  simp only [hshift]
  set X : ℝ := (n ! : ℝ)
  set Y : ℝ := θ ^ n
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hcoef : X ^ p / (PA * Y ^ p) / (PB * Y ^ q * X ^ q) ≤
      (∏ i, ‖(ascPochhammer ℂ n).eval (a i)‖) / ∏ j, ‖(ascPochhammer ℂ n).eval (b j)‖ := by
    refine div_le_div₀ (by positivity) ?_ (Finset.prod_pos fun j _ => hbpos j n) (hden n)
    rw [div_le_iff₀ (by positivity)]
    linarith [hnum n]
  calc c0 / (PA * PB) * X ^ p * r ^ n
      = X ^ p / (PA * Y ^ p) / (PB * Y ^ q * X ^ q) * (c0 * r ^ n) / X *
          (Y ^ (p + q) * X ^ q * X) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-! ## §35.8(i) Termination and convergence -/

/-- DLMF §35.8(i) (**corrected**): if some numerator parameter is a nonpositive integer,
`a_i = -n`, then `[a_i]_κ = 0` whenever `|κ| > mn`, so the series 35.8.1 terminates. DLMF
states termination under `-a_j + (k+1)/2 ∈ ℕ` for some `1 ≤ k ≤ m`; only `k = 1` is correct
(see the module docstring). -/
@[dlmf 35.8.i "corrected: termination only for a_j a nonpositive integer (k = 1)"]
theorem matrixHypergeometricPFQ_eq_sum_of_neg_nat {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin m) (Fin m) ℝ) {i : Fin p} {n : ℕ} (hn : a i = -n) :
    matrixHypergeometricPFQ a b T = ∑ k ∈ Finset.range (m * n + 1), (1 / (k ! : ℂ)) *
      ∑ κ ∈ partitions m k, (∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ) := by
  unfold matrixHypergeometricPFQ
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Finset.sum_eq_zero, mul_zero]
  intro κ hκ
  obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp at hw
    omega
  have h0 : n < κ ⟨0, hm⟩ := by
    by_contra hc
    rw [not_lt] at hc
    have hle : ∑ j, κ j ≤ ∑ _j : Fin m, n :=
      Finset.sum_le_sum fun j _ => (hanti (Fin.le_def.mpr (Nat.zero_le j.1))).trans hc
    simp at hle
    omega
  have hz : partitionalShiftedFactorial (a i) κ = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
    simp only [Nat.cast_zero, zero_div, sub_zero, hn]
    exact ascPochhammer_eval_neg_natCast_of_lt h0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_div, zero_mul]

/-- DLMF §35.8(i): for `p ≤ q` the series 35.8.1 converges absolutely for every `T ∈ 𝓢`
(the double series over `k` and `|κ| = k` of absolute values converges), and its sum is
`matrixHypergeometricPFQ a b T`. -/
@[dlmf 35.8.i]
theorem matrixHypergeometricPFQ_summable_of_le {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p ≤ q)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) :
    Summable (fun k : ℕ => ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ)) ∧
      HasSum (fun k : ℕ => (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
        (∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ) *
          (zonalPolynomial κ T : ℂ)) (matrixHypergeometricPFQ a b T) := by
  obtain ⟨D, hD, hcoef⟩ := exists_norm_coeff_le a b hb hpq
  obtain ⟨E, -, hE⟩ := exists_sum_norm_mul_zonalPolynomial_le m
  set x : ℝ := 2 ^ (p + q) * (E * ((m ! : ℝ) * (∑ i, ∑ j, |T i j| + 1)))
  have hbound : ∀ k : ℕ, ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
      (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ) ≤
      D * (x ^ k / k !) := by
    intro k
    have h := hE k (B := D * (2 ^ (p + q)) ^ k)
      (fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ)) (by positivity)
      (fun κ hκ => by simpa only [(mem_partitions.mp hκ).2] using hcoef κ) T
    rw [← Finset.sum_div, mul_div_assoc', mul_pow, ← mul_assoc]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg (k !))
  have hsum := Summable.of_nonneg_of_le (fun k => by positivity) hbound
    ((Real.summable_pow_div_factorial x).mul_left D)
  refine ⟨hsum, ?_⟩
  have hc := Summable.of_norm_bounded hsum fun k => norm_one_div_factorial_mul_sum_le k
    (fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
      (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ))
  unfold matrixHypergeometricPFQ
  exact hc.hasSum

/-- DLMF §35.8(i): for `p = q + 1` the series 35.8.1 converges absolutely for `‖T‖ < 1`. -/
@[dlmf 35.8.i]
theorem matrixHypergeometricPFQ_summable_of_eq_succ {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p = q + 1)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) (hT1 : matrixSpectralNorm T < 1) :
    Summable (fun k : ℕ => ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ)) ∧
      HasSum (fun k : ℕ => (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
        (∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ) *
          (zonalPolynomial κ T : ℂ)) (matrixHypergeometricPFQ a b T) := by
  subst hpq
  set r := matrixSpectralNorm T
  have hr0 : 0 ≤ r := norm_nonneg _
  set θ : ℝ := (2 / (1 + r)) ^ ((1 : ℝ) / (q + 3))
  have hθ1 : 1 < θ := Real.one_lt_rpow (by rw [lt_div_iff₀ (by linarith)]; linarith) (by positivity)
  have hθq : θ ^ (q + 3) = 2 / (1 + r) := by
    have h1 : (1 : ℝ) / (q + 3) * ((q + 3 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h1, Real.rpow_one]
  have hs1 : θ ^ (q + 3) * r < 1 := by
    rw [hθq, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  obtain ⟨C, hC, hcoef⟩ := exists_norm_coeff_mul_zonalPolynomialAtOne_le a b hb hθ1
  have hsum : Summable (fun k : ℕ => ∑ κ ∈ partitions m k,
      ‖(∏ i, partitionalShiftedFactorial (a i) κ) / (∏ j, partitionalShiftedFactorial (b j) κ) *
        (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_succ_pow_mul_geometric (m * m + m) (by positivity) hs1).mul_left
        (C * (m + 2 : ℝ) ^ (m * m)))
    rw [← Finset.sum_div]
    calc (∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
          (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖) / (k ! : ℝ)
        = ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
          (∏ j, partitionalShiftedFactorial (b j) κ)‖ * |zonalPolynomial κ T| / (k ! : ℝ) := by
          rw [Finset.sum_div]
          simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _κ ∈ partitions m k, C * (θ ^ (q + 3) * r) ^ k * (2 * k + m + 1 : ℝ) ^ (m * m) := by
          refine Finset.sum_le_sum fun κ hκ => ?_
          rw [partitions, Finset.mem_filter] at hκ
          have hanti : Antitone κ := fun i j hij => hκ.2.1 i j hij
          have hw := hκ.2.2
          have h1 := hcoef κ hanti
          have h2 := abs_zonalPolynomial_le_pow hanti hT
          rw [hw] at h1 h2
          calc _ ≤ ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
                (∏ j, partitionalShiftedFactorial (b j) κ)‖ * (zonalPolynomialAtOne κ * r ^ k) /
                  (k ! : ℝ) := by gcongr
            _ = ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
                (∏ j, partitionalShiftedFactorial (b j) κ)‖ * zonalPolynomialAtOne κ /
                  (k ! : ℝ) * r ^ k := by ring
            _ ≤ C * θ ^ ((q + 3) * k) * (2 * (k : ℕ) + m + 1 : ℝ) ^ (m * m) * r ^ k := by gcongr
            _ = _ := by rw [pow_mul, mul_pow]; ring
      _ ≤ ((k : ℝ) + 1) ^ m * (C * (θ ^ (q + 3) * r) ^ k * (2 * k + m + 1 : ℝ) ^ (m * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_partitions_le m k
      _ ≤ ((k : ℝ) + 1) ^ m *
          (C * (θ ^ (q + 3) * r) ^ k * ((m + 2) * ((k : ℝ) + 1)) ^ (m * m)) := by
          gcongr
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = _ := by simp only [mul_pow, pow_add]; ring
  refine ⟨hsum, ?_⟩
  have hc := Summable.of_norm_bounded hsum fun k => norm_one_div_factorial_mul_sum_le k
    (fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
      (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ))
  unfold matrixHypergeometricPFQ
  exact hc.hasSum

/-- DLMF §35.8(i): for `p = q + 1` and `‖T‖ > 1` the series 35.8.1 diverges (its absolute
series diverges), unless it terminates; non-termination is the hypothesis that no `a_i` is a
nonpositive integer (see `matrixHypergeometricPFQ_eq_sum_of_neg_nat`). -/
@[dlmf 35.8.i]
theorem not_summable_matrixHypergeometricPFQ_of_eq_succ {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i (n : ℕ), a i ≠ -n) (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p = q + 1)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) (hT1 : 1 < matrixSpectralNorm T) :
    ¬ Summable (fun k : ℕ => ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ)) := by
  cases m with
  | zero => exact absurd hT1 (not_lt.mpr (by rw [Subsingleton.elim T 0, matrixSpectralNorm]; simp))
  | succ m =>
  subst hpq
  set r := (1 + matrixSpectralNorm T) / 2 with hr
  have hr1 : 1 < r := by linarith
  obtain ⟨H₀, hH₀⟩ := exists_lt_abs_orthogonal_conj_apply_zero hT (by linarith)
    (show r < _ by linarith)
  set θ : ℝ := r ^ ((1 : ℝ) / (2 * (2 * q + 1))) with hθ
  have hθpow : θ ^ (q + 1 + q) = Real.sqrt r := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨c, hc, hlow⟩ := exists_mul_le_sum_norm_mul_zonalPolynomial a b ha hb T
    (by linarith : (0 : ℝ) < r) H₀ hH₀
    (Real.one_lt_rpow hr1 (by positivity) : 1 < θ)
  have hsr : 1 < Real.sqrt r := Real.lt_sqrt_of_sq_lt (by linarith)
  intro hsum
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hsum.tendsto_atTop_zero.eventually
    (gt_mem_nhds one_pos)).and
      (((tendsto_pow_atTop_atTop_of_one_lt hsr).const_mul_atTop hc).eventually_ge_atTop 1))
  obtain ⟨hu, hx⟩ := hN (2 * N) (by omega)
  have hl := hlow N
  rw [← pow_mul, mul_comm (2 * N), pow_mul θ (q + 1 + q) (2 * N), hθpow] at hl
  have hsq : r ^ (2 * N) = Real.sqrt r ^ (2 * N) * Real.sqrt r ^ (2 * N) := by
    rw [← mul_pow, Real.mul_self_sqrt (by linarith)]
  rw [hsq] at hl
  set X : ℝ := ((2 * N)! : ℝ)
  have hXq : 0 < Real.sqrt r ^ (2 * N) * X ^ q * X := by positivity
  have h2 := le_of_mul_le_mul_right ((le_of_eq (by ring)).trans hl :
    c * Real.sqrt r ^ (2 * N) * (Real.sqrt r ^ (2 * N) * X ^ q * X) ≤ _) hXq
  linarith

/-- DLMF §35.8(i): for `p > q + 1` the series 35.8.1 diverges for every `T ≠ 0` in `𝓢`, unless
it terminates (no `a_i` is a nonpositive integer). -/
@[dlmf 35.8.i]
theorem not_summable_matrixHypergeometricPFQ_of_lt {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i (n : ℕ), a i ≠ -n) (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : q + 1 < p)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) (hT0 : T ≠ 0) :
    ¬ Summable (fun k : ℕ => ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (a i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T : ℂ)‖ / (k ! : ℝ)) := by
  cases m with
  | zero => exact absurd (Subsingleton.elim T 0) hT0
  | succ m =>
  obtain ⟨s, rfl⟩ : ∃ s, p = q + 2 + s := ⟨p - q - 2, by omega⟩
  have hT0' : 0 < matrixSpectralNorm T := by
    open scoped Matrix.Norms.L2Operator in exact (norm_pos_iff.mpr hT0 : 0 < ‖T‖)
  set r := matrixSpectralNorm T / 2
  obtain ⟨H₀, hH₀⟩ := exists_lt_abs_orthogonal_conj_apply_zero hT (by positivity)
    (half_lt_self hT0')
  obtain ⟨c, hc, hlow⟩ := exists_mul_le_sum_norm_mul_zonalPolynomial a b ha hb T
    (half_pos hT0') H₀ hH₀ one_lt_two
  intro hsum
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hsum.tendsto_atTop_zero.eventually
    (gt_mem_nhds one_pos)).and ((Real.summable_pow_div_factorial
      (2 ^ (q + 2 + s + q) / r)).tendsto_atTop_zero.eventually (ge_mem_nhds hc)))
  obtain ⟨hu, hx⟩ := hN (2 * N) (by omega)
  have hl := hlow N
  set X : ℝ := ((2 * N)! : ℝ)
  have hX1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity),
    ← pow_mul, mul_comm (q + 2 + s + q), pow_mul (2 : ℝ) (2 * N)] at hx
  set W := (2 ^ (2 * N)) ^ (q + 2 + s + q) * X ^ q * X
  have hW : W ≤ c * X ^ (q + 2 + s) * r ^ (2 * N) := by
    calc W = X ^ q * X * (2 ^ (2 * N)) ^ (q + 2 + s + q) := by ring
      _ ≤ X ^ q * X * (c * X * r ^ (2 * N)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ X ^ q * X * (c * X * r ^ (2 * N)) * X ^ s :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1)
      _ = _ := by ring
  nlinarith [show 0 < W by positivity]

/-! ## §35.8(iv) General properties -/

/-- DLMF 35.8.8: `pFq(a; b; 0) = 1`. -/
@[dlmf 35.8.E8]
theorem matrixHypergeometricPFQ_zero {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    matrixHypergeometricPFQ (m := m) a b 0 = 1 := by
  unfold matrixHypergeometricPFQ
  rw [tsum_eq_single 0]
  · simp [partitions_zero, zonalPolynomial_zero, partitionalShiftedFactorial_zero]
  · intro k hk
    rw [Finset.sum_eq_zero, mul_zero]
    intro κ hκ
    have hne : κ ≠ 0 := by
      rintro rfl
      exact hk (by simpa using (mem_partitions.mp hκ).2.symm)
    simp [zonalPolynomial_zero, hne]

/-- DLMF 35.8.11: `pFq(a; b; H T H⁻¹) = pFq(a; b; T)` for `H ∈ O(m)`. -/
@[dlmf 35.8.E11]
theorem matrixHypergeometricPFQ_conj {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (H : Matrix.orthogonalGroup (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometricPFQ a b
        ((H : Matrix (Fin m) (Fin m) ℝ) * T * (H : Matrix (Fin m) (Fin m) ℝ)⁻¹)
      = matrixHypergeometricPFQ a b T := by
  unfold matrixHypergeometricPFQ
  simp_rw [zonalPolynomial_conj]

/-! ## §35.8(ii) Relations to other functions -/

/-- DLMF 35.8.2: `₀F₀(−; −; T) = expTrace(T)` for `T ∈ 𝓢`. -/
@[dlmf 35.8.E2]
theorem matrixHypergeometric0F0_eq_expTrace {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (hT : T.IsHermitian) :
    matrixHypergeometric0F0 T = (expTrace T : ℂ) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (T.trace : ℂ)
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [matrixHypergeometric0F0, matrixHypergeometricPFQ, expTrace, Complex.ofReal_exp]
  refine HasSum.tsum_eq ?_
  convert h using 2 with k
  simp only [Fin.prod_univ_zero, div_one, one_mul]
  rw [← Complex.ofReal_sum, sum_zonalPolynomial k T hT]
  push_cast
  ring

/-- DLMF 35.8.3 (first equality): `₂F₁(a, b; b; T) = ₁F₀(a; −; T)` when `Γ_m(b) ≠ 0`. -/
@[dlmf 35.8.E3]
theorem matrixHypergeometric2F1_self_right {m : ℕ} (a b : ℂ) (hb : multivariateGamma m b ≠ 0)
    (T : Matrix (Fin m) (Fin m) ℝ) : matrixHypergeometric2F1 a b b T =
        matrixHypergeometric1F0 a T := by
  unfold matrixHypergeometric2F1 matrixHypergeometric1F0 matrixHypergeometricPFQ
  congr 1
  funext k
  congr 1
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h := partitionalShiftedFactorial_ne_zero hb κ
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one]
  rw [mul_div_assoc, div_self h, mul_one]

/-- DLMF 35.8.3 (second equality): `₁F₀(a; −; T) = |I - T|^{-a}` for `0 < T < I`. -/
@[dlmf 35.8.E3]
theorem matrixHypergeometric1F0_eq_det_cpow {m : ℕ} (a : ℂ) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.PosDef)
    (hT1 : (1 - T).PosDef) : matrixHypergeometric1F0 a T = (((1 - T).det : ℝ) : ℂ) ^ (-a) := by
  sorry

/-- DLMF 35.8.4: `A_ν(T) = ₀F₁(−; ν + (m+1)/2; -T) / Γ_m(ν + (m+1)/2)` for `T ∈ 𝓢`. -/
@[dlmf 35.8.E4]
theorem matrixBesselA_eq_matrixHypergeometric0F1 {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixBesselA ν T = 1 / multivariateGamma m (ν + ((m : ℂ) + 1) / 2) *
      matrixHypergeometric0F1 (ν + ((m : ℂ) + 1) / 2) (-T) := by
  unfold matrixBesselA matrixHypergeometric0F1 matrixHypergeometricPFQ
  congr 1
  refine tsum_congr fun k => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
  rw [zonalPolynomial_neg κ hanti, hw]
  simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero]
  push_cast
  ring

/-! ## §35.8(iii) The `₃F₂` case -/

/-- DLMF 35.8.5 (Kummer transformation): with `c = b₁ + b₂ - a₁ - a₂ - a₃`,
`₃F₂(a₁, a₂, a₃; b₁, b₂; I) = Γ_m(b₂) Γ_m(c) / (Γ_m(b₂ - a₃) Γ_m(c + a₃))
  ₃F₂(b₁ - a₁, b₁ - a₂, a₃; b₁, c + a₃; I)` for `ℜb₂, ℜc > (m-1)/2`. The hypothesis
`ℜ(b₂ - a₃) > (m-1)/2`, which makes the right-hand series converge, and the regularity of the
denominator parameters are added. -/
@[dlmf 35.8.E5]
theorem matrixHypergeometric3F2_one_kummer {m : ℕ} (a₁ a₂ a₃ b₁ b₂ : ℂ)
    (hb₂ : ((m : ℝ) - 1) / 2 < b₂.re) (hc : ((m : ℝ) - 1) / 2 < (b₁ + b₂ - a₁ - a₂ - a₃).re)
    (hb₂a₃ : ((m : ℝ) - 1) / 2 < (b₂ - a₃).re) (hb₁ : multivariateGamma m b₁ ≠ 0)
    (hca : multivariateGamma m (b₁ + b₂ - a₁ - a₂) ≠ 0) :
    matrixHypergeometric3F2 a₁ a₂ a₃ b₁ b₂ (1 : Matrix (Fin m) (Fin m) ℝ) =
      multivariateGamma m b₂ * multivariateGamma m (b₁ + b₂ - a₁ - a₂ - a₃) /
        (multivariateGamma m (b₂ - a₃) * multivariateGamma m (b₁ + b₂ - a₁ - a₂)) *
        matrixHypergeometric3F2 (b₁ - a₁) (b₁ - a₂) a₃ b₁ (b₁ + b₂ - a₁ - a₂)
            (1 : Matrix (Fin m) (Fin m) ℝ) := by
  sorry

/-- DLMF 35.8.6 (Pfaff–Saalschütz, **corrected**): if `a₁ + a₂ + a₃ + (m+1)/2 = b₁ + b₂`, one of
the `a_j` is a negative integer and `ℜ(b₁ - a₁), ℜ(b₁ - a₂), ℜ(b₁ - a₃),
ℜ(b₁ - a₁ - a₂ - a₃) > (m-1)/2`, then
`₃F₂(a₁, a₂, a₃; b₁, b₂; I) = Γ_m(b₁) Γ_m(b₁ - a₁ - a₂) Γ_m(b₁ - a₁ - a₃) Γ_m(b₁ - a₂ - a₃) /
  (Γ_m(b₁ - a₁) Γ_m(b₁ - a₂) Γ_m(b₁ - a₃) Γ_m(b₁ - a₁ - a₂ - a₃))`.
DLMF prints the reciprocal of this quotient. Regularity of `b₁, b₂` is added. -/
@[dlmf 35.8.E6 "corrected: DLMF prints the reciprocal"]
theorem matrixHypergeometric3F2_one_saalschutz {m : ℕ} (a₁ a₂ a₃ b₁ b₂ : ℂ)
    (hsum : a₁ + a₂ + a₃ + ((m : ℂ) + 1) / 2 = b₁ + b₂)
    (hneg : ∃ n : ℕ, 0 < n ∧ (a₁ = -n ∨ a₂ = -n ∨ a₃ = -n))
    (h₁ : ((m : ℝ) - 1) / 2 < (b₁ - a₁).re) (h₂ : ((m : ℝ) - 1) / 2 < (b₁ - a₂).re)
    (h₃ : ((m : ℝ) - 1) / 2 < (b₁ - a₃).re) (h₄ : ((m : ℝ) - 1) / 2 < (b₁ - a₁ - a₂ - a₃).re)
    (hb₁ : multivariateGamma m b₁ ≠ 0) (hb₂ : multivariateGamma m b₂ ≠ 0) :
    matrixHypergeometric3F2 a₁ a₂ a₃ b₁ b₂ (1 : Matrix (Fin m) (Fin m) ℝ) =
      multivariateGamma m b₁ * multivariateGamma m (b₁ - a₁ - a₂) *
          multivariateGamma m (b₁ - a₁ - a₃) * multivariateGamma m (b₁ - a₂ - a₃) /
        (multivariateGamma m (b₁ - a₁) * multivariateGamma m (b₁ - a₂) *
          multivariateGamma m (b₁ - a₃) * multivariateGamma m (b₁ - a₁ - a₂ - a₃)) := by
  sorry

/-- DLMF 35.8.7 (Thomae transformation, **corrected**): with `c = b₁ + b₂ - a₁ - a₂ - a₃`,
`₃F₂(a₁, a₂, a₃; b₁, b₂; I) = Γ_m(b₁) Γ_m(b₂) Γ_m(c) / (Γ_m(a₁) Γ_m(c + a₂) Γ_m(c + a₃))
  ₃F₂(b₁ - a₁, b₂ - a₁, c; c + a₂, c + a₃; I)` for `ℜb₁, ℜb₂, ℜc > (m-1)/2`. DLMF prints
`b₂ - a₂` for `b₂ - a₁` and `Γ(c)`, `Γ(c + a₃)` for `Γ_m(c)`, `Γ_m(c + a₃)`. The hypothesis
`ℜa₁ > (m-1)/2` (convergence of the right-hand series) and regularity of the denominator
parameters are added. -/
@[dlmf 35.8.E7 "corrected: b₂ - a₁ for b₂ - a₂, and Γ_m for Γ"]
theorem matrixHypergeometric3F2_one_thomae {m : ℕ} (a₁ a₂ a₃ b₁ b₂ : ℂ)
    (hb₁ : ((m : ℝ) - 1) / 2 < b₁.re) (hb₂ : ((m : ℝ) - 1) / 2 < b₂.re)
    (hc : ((m : ℝ) - 1) / 2 < (b₁ + b₂ - a₁ - a₂ - a₃).re) (ha₁ : ((m : ℝ) - 1) / 2 < a₁.re)
    (hc₂ : multivariateGamma m (b₁ + b₂ - a₁ - a₃) ≠ 0)
    (hc₃ : multivariateGamma m (b₁ + b₂ - a₁ - a₂) ≠ 0) :
    matrixHypergeometric3F2 a₁ a₂ a₃ b₁ b₂ (1 : Matrix (Fin m) (Fin m) ℝ) =
      multivariateGamma m b₁ * multivariateGamma m b₂ *
          multivariateGamma m (b₁ + b₂ - a₁ - a₂ - a₃) /
        (multivariateGamma m a₁ * multivariateGamma m (b₁ + b₂ - a₁ - a₃) *
          multivariateGamma m (b₁ + b₂ - a₁ - a₂)) *
        matrixHypergeometric3F2 (b₁ - a₁) (b₂ - a₁) (b₁ + b₂ - a₁ - a₂ - a₃) (b₁ + b₂ - a₁ - a₃)
          (b₁ + b₂ - a₁ - a₂) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  sorry

/-! ## §35.8(iv) Confluence, Laplace transform and Euler integral -/

/-- DLMF 35.8.9: `lim_{γ→∞} p+1Fq(a, γ; b; γ⁻¹T) = pFq(a; b; T)` (real `γ → +∞`), for `p ≤ q`
(where the left side converges for large `γ`), `T ∈ 𝓢` and regular `b`. -/
@[dlmf 35.8.E9]
theorem tendsto_matrixHypergeometricPFQ_snoc {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0) (hpq : p ≤ q)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian) :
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
  set c : (Fin m → ℕ) → ℂ := fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
    (∏ j, partitionalShiftedFactorial (b j) κ) with hc
  have hrw : ∀ γ : ℝ, matrixHypergeometricPFQ (Fin.snoc a (γ : ℂ)) b (γ⁻¹ • T) =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, c κ *
        (partitionalShiftedFactorial (γ : ℂ) κ * ((γ : ℂ)⁻¹) ^ k) * (zonalPolynomial κ T : ℂ) := by
    intro γ
    unfold matrixHypergeometricPFQ
    refine tsum_congr fun k => congrArg (fun s => (1 / (k ! : ℂ)) * s)
      (Finset.sum_congr rfl fun κ hκ => ?_)
    obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hc, zonalPolynomial_smul κ hanti, hw]
    push_cast
    ring
  rw [show (fun γ : ℝ => matrixHypergeometricPFQ (Fin.snoc a (γ : ℂ)) b (γ⁻¹ • T)) = _ from
    funext hrw]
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

/-- DLMF 35.8.10: `lim_{γ→∞} pFq+1(a; b, γ; γT) = pFq(a; b; T)` (real `γ → +∞`), where the
right side converges: `p ≤ q`, or `p = q + 1` and `‖T‖ < 1`. -/
@[dlmf 35.8.E10]
theorem tendsto_matrixHypergeometricPFQ_snoc_denom {m p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, multivariateGamma m (b j) ≠ 0)
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.IsHermitian)
    (hpq : p ≤ q ∨ (p = q + 1 ∧ matrixSpectralNorm T < 1)) :
    Tendsto (fun γ : ℝ => matrixHypergeometricPFQ a (Fin.snoc b (γ : ℂ)) (γ • T)) atTop
      (𝓝 (matrixHypergeometricPFQ a b T)) := by
  set c : (Fin m → ℕ) → ℂ := fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
    (∏ j, partitionalShiftedFactorial (b j) κ) with hc
  obtain ⟨ρ, hρ, hsum⟩ : ∃ ρ : ℝ, 1 < ρ ∧ Summable (fun k : ℕ => ∑ κ ∈ partitions m k,
      ‖c κ * (zonalPolynomial κ (ρ • T) : ℂ)‖ / (k ! : ℝ)) := by
    have hTs : ∀ ρ : ℝ, (ρ • T).IsHermitian := fun ρ => hT.smul (IsSelfAdjoint.all ρ)
    rcases hpq with hpq | ⟨hpq, hT1⟩
    · exact ⟨2, one_lt_two, (matrixHypergeometricPFQ_summable_of_le a b hb hpq _ (hTs 2)).1⟩
    · have hn0 : 0 ≤ matrixSpectralNorm T := norm_nonneg _
      refine ⟨2 / (1 + matrixSpectralNorm T), ?_,
        (matrixHypergeometricPFQ_summable_of_eq_succ a b hb hpq _ (hTs _) ?_).1⟩
      · rw [one_lt_div (by positivity)]; linarith
      · rw [matrixSpectralNorm_smul, abs_of_pos (by positivity), div_mul_eq_mul_div,
          div_lt_one (by positivity)]
        linarith
  have hρ0 : 0 < ρ := by linarith
  have hrw : ∀ γ : ℝ, matrixHypergeometricPFQ a (Fin.snoc b (γ : ℂ)) (γ • T) =
      ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, c κ *
        ((γ : ℂ) ^ k / partitionalShiftedFactorial (γ : ℂ) κ) * (zonalPolynomial κ T : ℂ) := by
    intro γ
    unfold matrixHypergeometricPFQ
    refine tsum_congr fun k => congrArg (fun s => (1 / (k ! : ℂ)) * s)
      (Finset.sum_congr rfl fun κ hκ => ?_)
    obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hc, zonalPolynomial_smul κ hanti, hw]
    push_cast
    ring
  rw [show (fun γ : ℝ => matrixHypergeometricPFQ a (Fin.snoc b (γ : ℂ)) (γ • T)) = _ from
    funext hrw]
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
  have hmc : MeasurableSet (posDefCone m) := TauCeti.measurableSet_posDefMatrix m
  have hpq' : p ≤ q := by rcases hpq with h | ⟨h, -⟩ <;> omega
  set c : (Fin m → ℕ) → ℂ := fun κ => (∏ i, partitionalShiftedFactorial (a i) κ) /
    (∏ j, partitionalShiftedFactorial (b j) κ) with hc
  set a' : ℂ := (γ.re : ℂ)
  have hγ' : ((m : ℝ) - 1) / 2 < a'.re := by simpa [a'] using hγ
  set L : ℂ → (Fin m → ℕ) → Matrix (Fin m) (Fin m) ℝ → ℂ := fun s κ X =>
    (expTrace (-(T * X)) : ℂ) * ((X.det : ℂ) ^ (s - ((m : ℂ) + 1) / 2)) *
      (zonalPolynomial κ X : ℂ) with hL
  set V : ℂ → (Fin m → ℕ) → ℂ := fun s κ => multivariateGamma m s *
    partitionalShiftedFactorial s κ * (T.det : ℂ) ^ (-s) * (zonalPolynomial κ T⁻¹ : ℂ) with hV
  have hLV : ∀ s : ℂ, ((m : ℝ) - 1) / 2 < s.re → ∀ κ : Fin m → ℕ, Antitone κ →
      HasIntegralOn (posDefCone m) (L s κ) (V s κ) := by
    intro s hs κ hκ
    have h := hasIntegralOn_zonalPolynomial_laplace κ hκ hT hs
    have hG := multivariateGammaVec_add_div s κ (multivariateGamma_ne_zero_of_re_gt hs)
    rw [div_eq_iff (multivariateGamma_ne_zero_of_re_gt hs)] at hG
    rw [hG] at h
    simpa only [hL, hV, mul_comm (partitionalShiftedFactorial s κ)] using h
  set F : ℕ → SymMatrix m → ℂ := fun k X => (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
    c κ * ((-1) ^ k * L γ κ X) with hF
  have hterm : ∀ (X : SymMatrix m) (k : ℕ),
      (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
        (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)) *
        ((1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, c κ *
          (zonalPolynomial κ (-(X : Matrix (Fin m) (Fin m) ℝ)) : ℂ)) = F k X := by
    intro X k
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg (fun s => (1 / (k ! : ℂ)) * s) (Finset.sum_congr rfl fun κ hκ => ?_)
    obtain ⟨hanti, hw⟩ := mem_partitions.mp hκ
    rw [zonalPolynomial_neg κ hanti, hw]
    simp only [hL]
    push_cast
    ring
  have hfF : ∀ X : SymMatrix m, (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
      (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (γ - ((m : ℂ) + 1) / 2)) *
      matrixHypergeometricPFQ a b (-(X : Matrix (Fin m) (Fin m) ℝ)) = ∑' k, F k X := by
    intro X
    unfold matrixHypergeometricPFQ
    rw [← tsum_mul_left]
    exact tsum_congr fun k => hterm X k
  have hFint : ∀ k, Integrable (F k) ((TauCeti.symmetricLebesgue m).restrict (posDefCone m)) :=
    fun k => (integrable_finsetSum _ fun κ hκ =>
      (((hLV γ hγ κ (mem_partitions.mp hκ).1).1.const_mul ((-1) ^ k)).const_mul (c κ))).const_mul
        (1 / (k ! : ℂ))
  have hFval : ∀ k, ∫ X in posDefCone m, F k X ∂TauCeti.symmetricLebesgue m =
      (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k, c κ * ((-1) ^ k * V γ κ) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, integral_finsetSum _ fun κ hκ =>
      ((hLV γ hγ κ (mem_partitions.mp hκ).1).1.const_mul ((-1) ^ k)).const_mul (c κ)]
    refine congrArg (fun s => (1 / (k ! : ℂ)) * s) (Finset.sum_congr rfl fun κ hκ => ?_)
    rw [integral_const_mul, integral_const_mul, (hLV γ hγ κ (mem_partitions.mp hκ).1).2]
  have hnormL : ∀ κ : Fin m → ℕ, Antitone κ → ∀ X ∈ posDefCone m,
      ‖L γ κ (X : Matrix (Fin m) (Fin m) ℝ)‖ = (L a' κ X).re := by
    intro κ hκ X hX
    have hX' : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
    have hd := hX'.det_pos
    have hZ := zonalPolynomial_nonneg hκ hX'
    have e : a' - ((m : ℂ) + 1) / 2 = ((γ.re - ((m : ℝ) + 1) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [hL, expTrace]
    rw [e, ← Complex.ofReal_cpow hd.le, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg hZ,
      Complex.norm_cpow_eq_rpow_re_of_pos hd, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    simp
  set G : ℕ → SymMatrix m → ℝ := fun k X =>
    ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * (L a' κ X).re with hG
  have hFG : ∀ k, ∀ X ∈ posDefCone m, ‖F k X‖ ≤ G k X := by
    intro k X hX
    refine (norm_one_div_factorial_mul_sum_le k _).trans
      (le_of_eq (Finset.sum_congr rfl fun κ hκ => ?_))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnormL κ (mem_partitions.mp hκ).1 X hX]
    ring
  have hGint : ∀ k, Integrable (G k) ((TauCeti.symmetricLebesgue m).restrict (posDefCone m)) :=
    fun k => integrable_finsetSum _ fun κ hκ =>
      ((hLV a' hγ' κ (mem_partitions.mp hκ).1).1.re).const_mul _
  have hintF : ∀ k, ∫ X in posDefCone m, ‖F k X‖ ∂TauCeti.symmetricLebesgue m ≤
      ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * ‖V a' κ‖ := by
    intro k
    calc ∫ X in posDefCone m, ‖F k X‖ ∂TauCeti.symmetricLebesgue m
        ≤ ∫ X in posDefCone m, G k X ∂TauCeti.symmetricLebesgue m :=
          setIntegral_mono_on (hFint k).norm (hGint k) hmc (hFG k)
      _ = ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * (V a' κ).re := by
          simp only [hG]
          rw [integral_finsetSum (f := fun κ (X : SymMatrix m) => ‖c κ‖ / (k ! : ℝ) *
            (L a' κ X).re) _ fun κ hκ =>
            ((hLV a' hγ' κ (mem_partitions.mp hκ).1).1.re).const_mul _]
          refine Finset.sum_congr rfl fun κ hκ => ?_
          rw [integral_const_mul, ← (hLV a' hγ' κ (mem_partitions.mp hκ).1).2]
          exact congrArg _ (integral_re (hLV a' hγ' κ (mem_partitions.mp hκ).1).1)
      _ ≤ _ := Finset.sum_le_sum fun κ _ =>
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
  set K0 : ℝ := ‖multivariateGamma m a'‖ * ‖(T.det : ℂ) ^ (-a')‖ with hK0
  have hrel : ∀ k, ∑ κ ∈ partitions m k, ‖c κ‖ / (k ! : ℝ) * ‖V a' κ‖ =
      K0 * ∑ κ ∈ partitions m k, ‖(∏ i, partitionalShiftedFactorial (Fin.snoc a a' i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T⁻¹ : ℂ)‖ / (k ! : ℝ) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hV, hc, hK0, mul_div_right_comm _
      (partitionalShiftedFactorial a' κ), norm_mul, norm_div]
    ring
  have hsumT : Summable (fun k : ℕ => ∑ κ ∈ partitions m k,
      ‖(∏ i, partitionalShiftedFactorial (Fin.snoc a a' i) κ) /
        (∏ j, partitionalShiftedFactorial (b j) κ) * (zonalPolynomial κ T⁻¹ : ℂ)‖ / (k ! : ℝ)) := by
    have hTi : T⁻¹.IsHermitian := hT.inv.isHermitian
    rcases hpq with h | ⟨h, hT1⟩
    · exact (matrixHypergeometricPFQ_summable_of_le (Fin.snoc a a') b hb (by omega) T⁻¹ hTi).1
    · exact (matrixHypergeometricPFQ_summable_of_eq_succ (Fin.snoc a a') b hb (by omega) T⁻¹
        hTi (matrixSpectralNorm_inv_lt_one hT hT1)).1
  have hsumF : Summable fun k => ∫ X in posDefCone m, ‖F k X‖ ∂TauCeti.symmetricLebesgue m :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => (hintF k).trans_eq (hrel k)) (hsumT.mul_left K0)
  have hae : ∀ᵐ X ∂(TauCeti.symmetricLebesgue m).restrict (posDefCone m),
      Summable fun k => F k X := by
    filter_upwards [ae_restrict_mem hmc] with X hX
    have hXh : (-(X : Matrix (Fin m) (Fin m) ℝ)).IsHermitian :=
      (show (X : Matrix (Fin m) (Fin m) ℝ).PosDef from hX).isHermitian.neg
    exact (((matrixHypergeometricPFQ_summable_of_le a b hb hpq' _ hXh).2.summable).mul_left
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
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hV, hc]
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

/-! ## The case `m = 1` -/

/-- For `m = 1` the partitional shifted factorial of `(k)` is the Pochhammer symbol `(a)_k`. -/
theorem partitionalShiftedFactorial_fin_one {𝕜 : Type*} [Field 𝕜] (a : 𝕜) (k : ℕ) :
    partitionalShiftedFactorial a (fun _ : Fin 1 => k) = (ascPochhammer 𝕜 k).eval a := by
  simp [partitionalShiftedFactorial]

/-- For `m = 1` the series 35.8.1 is the classical generalized hypergeometric series in
`t = T₁₁`: `pFq(a; b; t) = ∑_k (a₁)_k ⋯ (a_p)_k / ((b₁)_k ⋯ (b_q)_k) t^k / k!`. -/
theorem matrixHypergeometricPFQ_fin_one {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (T : Matrix (Fin 1) (Fin 1) ℝ) :
    matrixHypergeometricPFQ a b T = ∑' k : ℕ, (1 / (k ! : ℂ)) *
      ((∏ i, (ascPochhammer ℂ k).eval (a i)) / (∏ j, (ascPochhammer ℂ k).eval (b j)) *
        ((T 0 0 : ℂ) ^ k)) := by
  unfold matrixHypergeometricPFQ
  refine tsum_congr fun k => ?_
  rw [partitions_fin_one, Finset.sum_singleton, zonalPolynomial_fin_one]
  simp only [partitionalShiftedFactorial_fin_one]
  push_cast
  rfl

/-- For `m = 1`, `₂F₁(a, b; c; T)` is Mathlib's `ordinaryHypergeometric` at `t = T₁₁`. -/
private lemma matrixHypergeometric2F1_fin_one (a b c : ℂ) (T : Matrix (Fin 1) (Fin 1) ℝ) :
    matrixHypergeometric2F1 a b c T = ordinaryHypergeometric a b c (T 0 0 : ℂ) := by
  rw [matrixHypergeometric2F1, matrixHypergeometricPFQ_fin_one, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

end DLMF.MatrixArgument
