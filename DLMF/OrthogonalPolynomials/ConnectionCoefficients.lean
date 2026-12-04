/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.PolynomialContinuation

/-!
# Jacobi connection coefficients with removable factors canceled

Andrews, Askey and Roy, *Special Functions*, §7.1. The all-parameter Jacobi
polynomial continuation is used for the polynomial being expanded. In the
closed coefficients, `(α+β+1)_k/(α+β+1)` is canceled before specialization.
-/

public section

open MeasureTheory DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Fourier coefficient of one Jacobi polynomial in a positive Jacobi-weight basis.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.1.1. -/
@[expose]
def jacobiConnectionCoefficient (α β : ℝ) (γ δ : ℂ) (n k : ℕ) : ℂ :=
  (∫ x : ℝ in Set.Ioo (-1) 1,
    jacobiExtended γ δ n x * jacobiExtended α β k x *
      ((1 - x) ^ α * (1 + x) ^ β : ℝ)) /
  (∫ x : ℝ in Set.Ioo (-1) 1,
    jacobiExtended α β k x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β : ℝ))

/-- The explicit Jacobi-weight integral quotient. -/
theorem jacobiConnectionCoefficient_def (α β : ℝ) (γ δ : ℂ) (n k : ℕ) :
    jacobiConnectionCoefficient α β γ δ n k =
      (∫ x : ℝ in Set.Ioo (-1) 1,
        jacobiExtended γ δ n x * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ)) /
      (∫ x : ℝ in Set.Ioo (-1) 1,
        jacobiExtended α β k x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β : ℝ)) := rfl

open Polynomial in
/-- A continued Jacobi polynomial with complex parameters splits as `F + i G` with real
polynomials `F, G` of degree at most `n`. -/
theorem exists_real_polynomials_jacobiExtended (γ δ : ℂ) (n : ℕ) :
    ∃ Fr Fi : ℝ[X], Fr.degree < (n + 1 : ℕ) ∧ Fi.degree < (n + 1 : ℕ) ∧ ∀ z : ℂ,
      jacobiExtended γ δ n z =
        Fr.eval₂ (algebraMap ℝ ℂ) z + Complex.I * Fi.eval₂ (algebraMap ℝ ℂ) z := by
  let c : ℕ → ℂ := fun s => ((2 : ℂ) ^ n)⁻¹ * ((pochhammer (γ + n - s + 1) s / s.factorial) *
      (pochhammer (δ + s + 1) (n - s) / (n - s).factorial))
  let B : ℕ → ℝ[X] := fun s => (X - C 1) ^ (n - s) * (X + C 1) ^ s
  let Fr : ℝ[X] := ∑ s ∈ Finset.range (n + 1), C (c s).re * B s
  let Fi : ℝ[X] := ∑ s ∈ Finset.range (n + 1), C (c s).im * B s
  have hF (z : ℂ) : jacobiExtended γ δ n z =
      Fr.eval₂ (algebraMap ℝ ℂ) z + Complex.I * Fi.eval₂ (algebraMap ℝ ℂ) z := by
    simp only [Fr, Fi, B, eval₂_finsetSum, jacobiExtended_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X]
    have hc := Complex.re_add_im (c s)
    calc _ = c s * ((z - 1) ^ (n - s) * (z + 1) ^ s) := by simp only [c]; ring
      _ = _ := by
        conv_lhs => rw [← hc]
        simp only [map_one, Complex.coe_algebraMap]
        ring
  have hdeg (a : ℕ → ℝ) : (∑ s ∈ Finset.range (n + 1), C (a s) * B s).degree < (n + 1 : ℕ) := by
    refine (degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n)
    have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := natDegree_pow_le_of_le (n - s) (natDegree_X_sub_C_le (1 : ℝ))
    have h2 := natDegree_pow_le_of_le s (natDegree_X_add_C (1 : ℝ)).le
    omega
  exact ⟨Fr, Fi, hdeg _, hdeg _, hF⟩

open Polynomial in
/-- The integral connection formula for every continued numerator parameter.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.1.1. -/
theorem jacobiExtended_connection {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (γ δ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended γ δ n z = ∑ k ∈ Finset.range (n + 1),
      jacobiConnectionCoefficient α β γ δ n k * jacobiExtended α β k z := by
  have h := jacobi_isOrthogonalPolynomials hα hβ
  set P := jacobiRealPolynomial α β
  have hP (k : ℕ) (x : ℝ) : jacobiExtended α β k x = (((P k).eval x : ℝ) : ℂ) := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα), eval_jacobiRealPolynomial hα]
  have hPz (k : ℕ) (z : ℂ) : jacobiExtended α β k z = (P k).eval₂ (algebraMap ℝ ℂ) z := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα),
      ← eval_map_jacobiRealPolynomial hα, eval_map]
  have hI (Q : ℝ[X]) (k : ℕ) :
      (∫ x : ℝ in Set.Ioo (-1) 1, ((Q.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        ((h.basis.repr Q k * ∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) := by
    rw [← h.integral_mul, jacobiMeasure_eq_weightMeasure,
      integral_weightMeasure measurableSet_Ioo (by unfold jacobiWeight; fun_prop)
        (fun x hx => by
          unfold jacobiWeight
          exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
            (Real.rpow_nonneg (by linarith [hx.1]) _)), ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [hP, jacobiWeight]
    push_cast
    ring
  obtain ⟨Fr, Fi, hdr, hdi, hF⟩ := exists_real_polynomials_jacobiExtended γ δ n
  have hint (Q : ℝ[X]) (k : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ =>
      ((Q.eval x : ℝ) : ℂ) * jacobiExtended α β k x * ((1 - x) ^ α * (1 + x) ^ β : ℝ))
      (Set.Ioo (-1) 1) := by
    refine ((integrableOn_eval_mul_jacobiWeight hα hβ (Q * P k)).ofReal (𝕜 := ℂ)).congr_fun
      (fun x _ => ?_) measurableSet_Ioo
    simp only [hP, jacobiWeight_def, eval_mul, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  have hreal (Q : ℝ[X]) (x : ℝ) : Q.eval₂ (algebraMap ℝ ℂ) (x : ℂ) = ((Q.eval x : ℝ) : ℂ) :=
    eval₂_at_apply (algebraMap ℝ ℂ) x
  have hN (k : ℕ) : ((∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (h.2.2.1 k).ne'
  have hcoef (k : ℕ) : jacobiConnectionCoefficient α β γ δ n k =
      (h.basis.repr Fr k : ℂ) + Complex.I * (h.basis.repr Fi k : ℂ) := by
    have hnum : (∫ x : ℝ in Set.Ioo (-1) 1, jacobiExtended γ δ n x * jacobiExtended α β k x *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        (∫ x : ℝ in Set.Ioo (-1) 1, ((Fr.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ)) + Complex.I *
        ∫ x : ℝ in Set.Ioo (-1) 1, ((Fi.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ) := by
      rw [← integral_const_mul, ← integral_add (hint Fr k) ((hint Fi k).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hF, hreal]
      ring
    have hden : (∫ x : ℝ in Set.Ioo (-1) 1, jacobiExtended α β k x ^ 2 *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        ((∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) := by
      have := hI (P k) k
      rw [← h.basis_apply, h.basis.repr_self, Finsupp.single_eq_same, one_mul,
        h.basis_apply] at this
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hP]
      ring
    rw [jacobiConnectionCoefficient_def, hnum, hden, hI, hI]
    field_simp [hN k]
    push_cast
    ring
  have hexp (Q : ℝ[X]) (hQ : Q.degree < (n + 1 : ℕ)) : Q.eval₂ (algebraMap ℝ ℂ) z =
      ∑ k ∈ Finset.range (n + 1), (h.basis.repr Q k : ℂ) * jacobiExtended α β k z := by
    conv_lhs => rw [h.expansion hQ]
    simp only [eval₂_finsetSum, hPz, eval₂_smul, Complex.coe_algebraMap]
  rw [hF, hexp Fr hdr, hexp Fi hdi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoef]
  ring

/-- Closed connection coefficients when the first parameter is fixed, including
`α+β+1=0` by cancellation. Andrews–Askey–Roy, *Special Functions*, Theorem 7.1.2. -/
theorem jacobiExtended_equal_first_connection {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (δ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended α δ n z =
      pochhammer ((α : ℂ) + 1) n / pochhammer ((α : ℂ) + β + 2) n *
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * pochhammer (δ - β) (n - k) *
          (if k = 0 then 1 else
            pochhammer ((α : ℂ) + β + 2) (k - 1) * ((α : ℂ) + β + 2 * k + 1)) *
          pochhammer ((α : ℂ) + δ + n + 1) k /
          ((n - k).factorial * pochhammer ((α : ℂ) + 1) k *
            pochhammer ((α : ℂ) + β + n + 2) k)) * jacobiExtended α β k z := by
  sorry

/-- The reflected closed connection formula with the second parameter fixed.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.1.3. -/
theorem jacobiExtended_equal_second_connection {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (γ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended γ β n z =
      pochhammer ((β : ℂ) + 1) n / pochhammer ((α : ℂ) + β + 2) n *
      ∑ k ∈ Finset.range (n + 1),
        (pochhammer (γ - α) (n - k) *
          (if k = 0 then 1 else
            pochhammer ((α : ℂ) + β + 2) (k - 1) * ((α : ℂ) + β + 2 * k + 1)) *
          pochhammer ((β : ℂ) + γ + n + 1) k /
          ((n - k).factorial * pochhammer ((β : ℂ) + 1) k *
            pochhammer ((α : ℂ) + β + n + 2) k)) * jacobiExtended α β k z := by
  sorry

end DLMF.OrthogonalPolynomials
