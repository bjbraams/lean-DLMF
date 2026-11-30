/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# A combined-index double series reduces to a Gauss function

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
(7.8)–(7.15), pp. 7-4–7-5. Absolute convergence permits
regrouping by total degree, where the binomial theorem gives `(x+y)^n`.

## Main results

* `hasSum_double_pochhammer_eq_ordinaryHypergeometric_add`: The combined-index double hypergeometric
  series has the Gauss sum argument, Rao–Lakshminarayanan (7.8)–(7.15)
-/

public noncomputable section

open Complex Filter Set Finset
open scoped Topology

namespace DLMF.Hypergeometric

/-- The combined-index double hypergeometric series has the Gauss sum argument,
Rao–Lakshminarayanan (7.8)–(7.15). The domain is the open
absolute-convergence diamond, so `HasSum` has its usual unconditional meaning. -/
theorem hasSum_double_pochhammer_eq_ordinaryHypergeometric_add {a b c x y : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hxy : ‖x‖ + ‖y‖ < 1) :
    HasSum (fun mn : ℕ × ℕ =>
      pochhammer a (mn.1 + mn.2) * pochhammer b (mn.1 + mn.2) /
        (pochhammer c (mn.1 + mn.2) * mn.1.factorial * mn.2.factorial) *
          x ^ mn.1 * y ^ mn.2)
      (ordinaryHypergeometric a b c (x + y)) := by
  let f : ℕ × ℕ → ℂ := fun mn =>
    pochhammer a (mn.1 + mn.2) * pochhammer b (mn.1 + mn.2) /
      (pochhammer c (mn.1 + mn.2) * mn.1.factorial * mn.2.factorial) *
        x ^ mn.1 * y ^ mn.2
  have hterm (m n : ℕ) : f (m, n) = gaussHypergeometricCoeff a b c (m + n) *
      ((m + n).choose m : ℂ) * x ^ m * y ^ n := by
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hfac : ((m + n).factorial : ℂ) =
        ((m + n).choose m : ℂ) * m.factorial * n.factorial := by
      have h := Nat.add_choose_mul_factorial_mul_factorial m n
      rw [← Nat.choose_symm_add] at h
      exact_mod_cast h.symm
    have hchoose : ((m + n).choose m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : m ≤ m + n)).ne'
    simp only [f, gaussHypergeometricCoeff, hfac]
    field_simp [hm, hn, hchoose, pochhammer_ne_zero_of_not_neg_nat hc (m + n)]
  have hnormfiber (N : ℕ) : (∑' v : antidiagonal N, ‖f v.val‖) =
      ‖gaussHypergeometricCoeff a b c N‖ * (‖x‖ + ‖y‖) ^ N := by
    rw [tsum_fintype]
    symm
    rw [(Commute.all ‖x‖ ‖y‖).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
    apply sum_congr rfl
    intro v _
    obtain ⟨⟨m, n⟩, hv⟩ := v
    have hmn : m + n = N := Finset.mem_antidiagonal.mp hv
    subst N
    simp only [hterm, norm_mul, norm_pow, Complex.norm_natCast, nsmul_eq_mul]
    ring
  have hnorm : Summable (fun v : ℕ × ℕ => ‖f v‖) := by
    apply (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).mp
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply, hnormfiber]
    have hs := summable_norm_gaussHypergeometricCoeff_mul_pow a b c
      (z := ((‖x‖ + ‖y‖ : ℝ) : ℂ)) (by
        simpa only [Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))] using hxy)
    simpa only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))] using hs
  have hT := (Summable.of_norm hnorm).hasSum
  have hT' : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) (∑' v, f v) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hT
  have hfiber (N : ℕ) : HasSum (fun v : antidiagonal N =>
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, v⟩)
      (gaussHypergeometricCoeff a b c N * (x + y) ^ N) := by
    convert hasSum_fintype (fun v : antidiagonal N =>
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, v⟩) using 1
    rw [(Commute.all x y).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
    apply sum_congr rfl
    intro v _
    obtain ⟨⟨m, n⟩, hv⟩ := v
    have hmn : m + n = N := Finset.mem_antidiagonal.mp hv
    subst N
    simp only [Function.comp_def, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,
      hterm, nsmul_eq_mul]
    ring
  have hG := hT'.sigma hfiber
  have hgauss := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum_mul_pow
    (z := x + y) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact (norm_add_le x y).trans_lt hxy)
  rw [hG.unique hgauss] at hT
  exact hT

end DLMF.Hypergeometric
