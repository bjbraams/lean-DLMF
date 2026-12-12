/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions

import DLMF.Confluent.Basic.KummerProperties
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.Integrals.LaguerreFractional
import DLMF.OrthogonalPolynomials.PositivityCriteria
import DLMF.OrthogonalPolynomials.Series.ClassicalGenerating
import DLMF.OrthogonalPolynomials.Series.Connection
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Mixed and dual Laguerre expansions

Andrews, Askey and Roy, *Special Functions*, Theorems 6.2.1–6.2.2, pp. 292–293. The mixed expansion
uses the corrected inner-series
coefficient. The dual-series theorem states explicit convergence and domination
assumptions rather than assigning a value to a conditional termwise operation. The proof
uses TauCeti’s interval integrability of products of two endpoint powers.
-/

public noncomputable section
open MeasureTheory Set Filter Complex
open DLMF.Confluent DLMF.Hypergeometric
open scoped ComplexConjugate InnerProductSpace Topology
namespace DLMF.OrthogonalPolynomials

namespace LaguerreDualSeries

/-- Real polynomial evaluation gives the extended Laguerre polynomial at real arguments. -/
private theorem laguerreExtended_eq_eval {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    laguerreExtended α n x = (((laguerreRealPolynomial α n).eval x : ℝ) : ℂ) := by
  rw [eval_laguerreRealPolynomial]
  refine laguerreExtended_eq (Complex.ne_neg_natCast_of_re_pos ?_) n x
  simp only [add_re, ofReal_re, one_re]
  linarith

/-- The Laguerre weight is nonnegative. -/
private theorem weight_nonneg (α : ℝ) {x : ℝ} (hx : x ∈ Ioi 0) :
    0 ≤ laguerreWeight α x :=
  (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)).le

/-- The Laguerre weight is measurable. -/
private theorem measurable_weight (α : ℝ) : Measurable (laguerreWeight α) := by
  unfold laguerreWeight
  fun_prop

/-- Squared norm of a Laguerre polynomial for its orthogonality measure. -/
private abbrev normSquare (α : ℝ) (n : ℕ) : ℝ :=
  squaredNorm (laguerreMeasure α) (laguerreRealPolynomial α) n

/-- The squared Laguerre norm is positive for admissible parameters. -/
private theorem normSquare_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < normSquare α n :=
  (laguerre_isOrthogonalPolynomials hα).2.2.1 n

/-- Complex form of the squared norm in terms of the gamma function. -/
private theorem ofReal_normSquare {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (normSquare α n : ℂ) = Gamma (n + (α : ℂ) + 1) / n.factorial := by
  rw [normSquare, squaredNorm_def, laguerreMeasure,
    integral_weightMeasure measurableSet_Ioi (measurable_weight α) (fun _ hx => weight_nonneg α hx)]
  rw [← integral_complex_ofReal, ← laguerrePolynomialL_norm hα]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [ofReal_mul, ofReal_pow, eval_laguerreRealPolynomial]
  simp only [laguerreWeight, ofReal_mul, ofReal_exp, ofReal_neg,
    Complex.ofReal_cpow hx.le]
  ring

/-- Conversion between Laguerre measure and the weighted complex integral. -/
private theorem integral_complex_laguerreMeasure (α : ℝ) (g : ℝ → ℂ) :
    (∫ x, g x ∂laguerreMeasure α) = ∫ x in Ioi 0, g x * (laguerreWeight α x : ℂ) := by
  rw [laguerreMeasure, weightMeasure,
    integral_withDensity_eq_integral_smul (measurable_weight α).real_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (weight_nonneg α hx), Algebra.smul_def, mul_comm]
  rfl

/-- Orthogonality integral of two Laguerre polynomials. -/
private theorem integral_laguerre_pair {α : ℝ} (hα : -1 < α) (k n : ℕ) :
    (∫ x, laguerreExtended α k x * laguerreExtended α n x ∂laguerreMeasure α) =
      if k = n then (normSquare α n : ℂ) else 0 := by
  simp only [laguerreExtended_eq_eval hα, ← Complex.ofReal_mul, integral_complex_ofReal]
  have h := (laguerre_isOrthogonalPolynomials hα).2.2.2
  split_ifs with hk
  · subst k
    simp only [squaredNorm_def, pow_two]
  · rw [h k n hk, ofReal_zero]

open Polynomial in
/-- Normalized Laguerre polynomials form a Hilbert basis for the weighted space. -/
private theorem exists_laguerreHilbertBasis {α : ℝ} (hα : -1 < α) :
    ∃ basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (laguerreMeasure α)), ∀ n : ℕ,
      ⇑(basis n) =ᵐ[laguerreMeasure α] fun x =>
        laguerreExtended α n x / (Real.sqrt (normSquare α n) : ℂ) := by
  let P := laguerreRealPolynomial α
  let w := laguerreWeight α
  have hwnn : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun _ hx => weight_nonneg α hx)
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (w x)) :=
    ⟨1 / 2, by norm_num, PositivityCriteria.integrable_exp_abs_laguerreMeasure hα⟩
  have hmem := fun k => TauCeti.memLp_two_bareNormalized (𝕜 := ℂ) hexp P (normSquare α) k
  have hdeg : ∀ k, (P k).degree = (k : WithBot ℕ) := fun k => by
    rw [degree_eq_natDegree (laguerreRealPolynomial_ne_zero hα k),
      laguerreRealPolynomial_natDegree hα k]
  have hcomplete := TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℂ)
    P w (normSquare α) hdeg (normSquare_pos hα) hexp hmem
  have horth : ∀ m n, (∫ x, (P m).eval x * (P n).eval x * w x
      ∂(volume.restrict (Ioi 0))) = if m = n then normSquare α n else 0 :=
    PositivityCriteria.integral_laguerreRealPolynomial_mul_weight hα
  let basis :=
    TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℂ) (fun k x => (P k).eval x) w (normSquare α)
      hwnn (measurable_weight α).aemeasurable (normSquare_pos hα)
      horth hmem hcomplete
  refine ⟨basis, fun n => ?_⟩
  have hbasis := congrFun (TauCeti.coe_hilbertBasisOfWeightedMeasure
    (fun k x => (P k).eval x) w (normSquare α) hwnn (measurable_weight α).aemeasurable
    (normSquare_pos hα) horth hmem hcomplete) n
  change ⇑(basis n) =ᵐ[_] _
  rw [hbasis]
  exact (TauCeti.coeFn_bareNormalizedLp _ w (normSquare α) hmem n).trans
    (Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [laguerreExtended_eq_eval hα]
      exact ofReal_div _ _)

/-- The test function for a Laguerre coefficient is square integrable under the shifted weight. -/
private theorem memLp_weight_shift {β lam : ℝ} (hα : -1 < β) (h : -1 < 2 * β - lam) (n : ℕ) :
    MemLp (fun x : ℝ => (x ^ (β - lam) : ℝ) * laguerreExtended β n x) 2
      (laguerreMeasure lam) := by
  let P := laguerreRealPolynomial β n
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x ^ (β - lam) : ℝ) *
      laguerreExtended β n x) (laguerreMeasure lam) := by
    simp only [laguerreExtended_eq_eval hα]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas, laguerreMeasure,
    integrable_weightMeasure_iff measurableSet_Ioi (measurable_weight lam)
      (fun _ hx => weight_nonneg lam hx)]
  have hP := (laguerre_isOrthogonalPolynomials h).memLp_eval P
  have hP' := (memLp_two_iff_integrable_sq hP.aestronglyMeasurable).mp hP
  rw [laguerreMeasure, integrable_weightMeasure_iff measurableSet_Ioi
    (measurable_weight (2 * β - lam)) (fun _ hx => weight_nonneg (2 * β - lam) hx)] at hP'
  refine hP'.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : 0 < x := hx
  simp only [laguerreExtended_eq_eval hα, ← ofReal_mul, norm_real, Real.norm_eq_abs, sq_abs,
    laguerreWeight, mul_pow, P]
  rw [← Real.rpow_mul_natCast hx.le (β - lam) 2, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  rw [show 2 * β - lam = lam + (β - lam) * 2 by ring, Real.rpow_add hx]
  ring

/-- Laguerre polynomials are square-integrable for the Laguerre measure. -/
private theorem memLp_laguerreExtended {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    MemLp (fun x : ℝ => laguerreExtended α n x) 2 (laguerreMeasure β) := by
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      (laguerreMeasure β) :=
    ⟨1 / 2, by norm_num, PositivityCriteria.integrable_exp_abs_laguerreMeasure hβ⟩
  simp only [laguerreExtended_eq_eval hα]
  exact TauCeti.memLp_two_algebraMap_eval (𝕜 := ℂ) hexp (laguerreRealPolynomial α n)

/-- Inner product as a weighted integral of representatives with the conjugation accounted for. -/
private theorem inner_eq_laguerre_integral {α : ℝ} {u v : Lp ℂ 2 (laguerreMeasure α)} {g f : ℝ → ℂ}
    (hu : ⇑u =ᵐ[laguerreMeasure α] g) (hv : ⇑v =ᵐ[laguerreMeasure α] f)
    (hg : ∀ x, conj (g x) = g x) :
    inner ℂ u v = ∫ x, f x * g x ∂laguerreMeasure α := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hx hy
  simp only [RCLike.inner_apply, hx, hy, hg]

/-- Laguerre values at real parameters and arguments are fixed by complex conjugation. -/
private theorem laguerreExtended_conj {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    conj (laguerreExtended α n x) = laguerreExtended α n x := by
  rw [laguerreExtended_eq_eval hα, Complex.conj_ofReal]

/-- Inner products of the Laguerre basis vectors. -/
private theorem inner_basis_eq {α : ℝ} (hα : -1 < α)
    {basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (laguerreMeasure α))}
    (hb : ∀ n : ℕ, ⇑(basis n) =ᵐ[laguerreMeasure α] fun x =>
      laguerreExtended α n x / (Real.sqrt (normSquare α n) : ℂ))
    {f : ℝ → ℂ} (hf : MemLp f 2 (laguerreMeasure α)) (n : ℕ) :
    inner ℂ (basis n) (hf.toLp f) =
      (∫ x, f x * laguerreExtended α n x ∂laguerreMeasure α) /
        (Real.sqrt (normSquare α n) : ℂ) := by
  rw [inner_eq_laguerre_integral (hb n) hf.coeFn_toLp, ← integral_div]
  · congr 1
    funext x
    exact (mul_div_assoc _ _ _).symm
  · intro x
    simp only [map_div₀, laguerreExtended_conj hα, Complex.conj_ofReal]

/-- The Laguerre projection partial sums converge in the weighted `L²` seminorm. -/
private theorem tendsto_laguerreExpansion {β : ℝ} (hβ : -1 < β) {f : ℝ → ℂ}
    (hf : MemLp f 2 (laguerreMeasure β)) :
    Tendsto (fun M => eLpNorm (fun x => f x - ∑ n ∈ Finset.range M,
      ((∫ t, f t * laguerreExtended β n t ∂laguerreMeasure β) / (normSquare β n : ℂ)) *
        laguerreExtended β n x) 2 (laguerreMeasure β)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_laguerreHilbertBasis hβ
  let F := hf.toLp f
  let S (M : ℕ) := ∑ n ∈ Finset.range M, B.repr F n • B n
  have hS (M : ℕ) : ⇑(S M) =ᵐ[laguerreMeasure β] fun x => ∑ n ∈ Finset.range M,
      ((∫ t, f t * laguerreExtended β n t ∂laguerreMeasure β) / (normSquare β n : ℂ)) *
        laguerreExtended β n x := by
    have hsmul (n : ℕ) : ⇑(B.repr F n • B n) =ᵐ[laguerreMeasure β] fun x =>
        ((∫ t, f t * laguerreExtended β n t ∂laguerreMeasure β) / (normSquare β n : ℂ)) *
          laguerreExtended β n x := by
      filter_upwards [Lp.coeFn_smul (B.repr F n) (B n), hB n] with x hx hb
      rw [hx, Pi.smul_apply, smul_eq_mul, hb, B.repr_apply_apply, inner_basis_eq hβ hB hf]
      have hs : ((Real.sqrt (normSquare β n) : ℝ) : ℂ) ^ 2 = (normSquare β n : ℂ) := by
        rw [← ofReal_pow, Real.sq_sqrt (normSquare_pos hβ n).le]
      rw [← hs]
      ring
    filter_upwards [Lp.coeFn_finsetSum (Finset.range M) (fun n => B.repr F n • B n),
      ae_all_iff.mpr hsmul] with x hx hn
    rw [hx]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun n _ => hn n)
  have hconv : Tendsto S atTop (𝓝 F) := (B.hasSum_repr F).tendsto_sum_nat
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm S f hf).mp hconv).congr fun M => ?_
  rw [eLpNorm_sub_comm]
  exact eLpNorm_congr_ae ((Filter.EventuallyEq.rfl).sub (hS M))

/-- Integrating the Laguerre connection formula against a test function. -/
private theorem integral_laguerre_connection {β γ α : ℝ} (hβ : -1 < β)
    (hα : -1 < α) {f : ℝ → ℂ} (hf : MemLp f 2 (laguerreMeasure β)) (n : ℕ) :
    (∫ x, f x * laguerreExtended γ n x ∂laguerreMeasure β) =
      ∑ k ∈ Finset.range (n + 1), pochhammer ((γ : ℂ) - α) (n - k) / (n - k).factorial *
        ∫ x, f x * laguerreExtended α k x ∂laguerreMeasure β := by
  calc
    _ = ∫ x, ∑ k ∈ Finset.range (n + 1), pochhammer ((γ : ℂ) - α) (n - k) /
        (n - k).factorial * (f x * laguerreExtended α k x) ∂laguerreMeasure β := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [laguerrePolynomialL_connection (α : ℂ) (γ : ℂ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      have hint : ∀ k ∈ Finset.range (n + 1), Integrable
          (fun x => pochhammer ((γ : ℂ) - α) (n - k) / (n - k).factorial *
            (f x * laguerreExtended α k x)) (laguerreMeasure β) :=
        fun k _ => (hf.integrable_mul (memLp_laguerreExtended hα hβ k)).const_mul _
      rw [integral_finsetSum _ hint]
      simp only [integral_const_mul]

/-- Weight shift for a product of Laguerre polynomials. -/
private theorem integral_weight_shift_pair {β lam : ℝ} {f : ℝ → ℂ} (n : ℕ) :
    (∫ x, f x * ((x ^ (β - lam) : ℝ) * laguerreExtended β n x) ∂laguerreMeasure lam) =
      ∫ x, f x * laguerreExtended β n x ∂laguerreMeasure β := by
  rw [integral_complex_laguerreMeasure, integral_complex_laguerreMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp only [laguerreWeight, ofReal_mul]
  have hpow : x ^ β = x ^ (β - lam) * x ^ lam := by
    rw [← Real.rpow_add hx, sub_add_cancel]
  rw [hpow, ofReal_mul]
  ring

/-- Evaluation of the shifted Laguerre pairing by orthogonality. -/
private theorem integral_shifted_pair {β lam : ℝ} (hβ : -1 < β) (k n : ℕ) :
    (∫ x, laguerreExtended lam k x *
      ((x ^ (β - lam) : ℝ) * laguerreExtended β n x) ∂laguerreMeasure lam) =
      if n ≤ k then pochhammer ((lam : ℂ) - β) (k - n) / (k - n).factorial *
        (normSquare β n : ℂ) else 0 := by
  rw [integral_weight_shift_pair]
  simp_rw [mul_comm (laguerreExtended lam k _)]
  rw [integral_laguerre_connection hβ hβ (memLp_laguerreExtended hβ hβ n)]
  simp_rw [integral_laguerre_pair hβ]
  by_cases hn : n ≤ k
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hn]
    exact Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega : n ≠ j), mul_zero]

/-- Parseval evaluates a Laguerre coefficient in a different weight via the connection formula. -/
private theorem hasSum_mixed_coefficients {β lam : ℝ} (hβ : -1 < β) (hlam : -1 < lam)
    (hpow : -1 < 2 * β - lam) {f : ℝ → ℂ} (hf : MemLp f 2 (laguerreMeasure lam))
    (n : ℕ) :
    HasSum (fun r : ℕ => pochhammer ((lam : ℂ) - β) r / r.factorial *
      ((∫ x, f x * laguerreExtended lam (n + r) x ∂laguerreMeasure lam) /
        (normSquare lam (n + r) : ℂ)))
      ((∫ x, f x * laguerreExtended β n x ∂laguerreMeasure β) / (normSquare β n : ℂ)) := by
  obtain ⟨B, hB⟩ := exists_laguerreHilbertBasis hlam
  let g : ℝ → ℂ := fun x => (x ^ (β - lam) : ℝ) * laguerreExtended β n x
  have hg : MemLp g 2 (laguerreMeasure lam) := memLp_weight_shift hβ hpow n
  have hgconj : ∀ x, conj (g x) = g x := by
    intro x
    simp only [g, map_mul, Complex.conj_ofReal, laguerreExtended_conj hβ]
  let F := hf.toLp f
  let G := hg.toLp g
  have hGF : inner ℂ G F = ∫ x, f x * laguerreExtended β n x ∂laguerreMeasure β :=
    (inner_eq_laguerre_integral hg.coeFn_toLp hf.coeFn_toLp hgconj).trans
      (integral_weight_shift_pair n)
  have hGB (k : ℕ) : inner ℂ G (B k) =
      (if n ≤ k then pochhammer ((lam : ℂ) - β) (k - n) / (k - n).factorial *
        (normSquare β n : ℂ) else 0) / (Real.sqrt (normSquare lam k) : ℂ) := by
    rw [inner_eq_laguerre_integral hg.coeFn_toLp (hB k) hgconj, ← integral_shifted_pair hβ k n,
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [g]
    ring
  have hterm (k : ℕ) :
      inner ℂ G (B k) * inner ℂ (B k) F / (normSquare β n : ℂ) =
        if n ≤ k then pochhammer ((lam : ℂ) - β) (k - n) / (k - n).factorial *
          ((∫ x, f x * laguerreExtended lam k x ∂laguerreMeasure lam) /
            (normSquare lam k : ℂ)) else 0 := by
    rw [hGB, inner_basis_eq hlam hB hf]
    split_ifs
    · have hβn : (normSquare β n : ℂ) ≠ 0 := by exact_mod_cast (normSquare_pos hβ n).ne'
      have hs : ((Real.sqrt (normSquare lam k) : ℝ) : ℂ) ^ 2 = (normSquare lam k : ℂ) := by
        rw [← ofReal_pow, Real.sq_sqrt (normSquare_pos hlam k).le]
      rw [← hs]
      field_simp [hβn]
    · simp
  have hsum := ((B.hasSum_inner_mul_inner G F).div_const (normSquare β n : ℂ)).congr_fun
    (fun k => (hterm k).symm)
  rw [hGF] at hsum
  have htail := (hasSum_nat_add_iff' n).mpr hsum
  rw [Finset.sum_eq_zero (fun k hk => by
    have hk' := Finset.mem_range.mp hk
    simp only [ite_eq_right (by omega : ¬ n ≤ k)]), sub_zero] at htail
  refine htail.congr_fun fun r => ?_
  rw [Nat.add_comm r n, ite_eq_left (Nat.le_add_right n r), Nat.add_sub_cancel_left]

end LaguerreDualSeries

open LaguerreDualSeries in
/-- Mixed Laguerre expansion with low coefficients in one parameter and high coefficients
in another. Andrews–Askey–Roy, Theorem 6.2.1, with its corrected inner coefficient.
The conclusion is convergence in the weighted L² seminorm. -/
theorem tendsto_mixed_laguerre_expansion {alpha lam c : ℝ}
    (halpha : -1 < alpha) (hlam : -1 < lam)
    (hc : (lam - 2 * alpha - 1) / 2 < c) (N : ℕ) {f : ℝ → ℂ}
    (hfLam : MemLp f 2
      ((volume.restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (x ^ lam * _root_.Real.exp (-x)))))
    (hfBeta : MemLp f 2
      ((volume.restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (x ^ (alpha + c) * _root_.Real.exp (-x))))) :
    let beta := alpha + c
    let a := fun k => ∫ x : ℝ in Ioi 0,
      f x * laguerreExtended alpha k x * (x ^ beta * _root_.Real.exp (-x) : ℝ)
    let b := fun k => ∫ x : ℝ in Ioi 0,
      f x * laguerreExtended lam k x * (x ^ lam * _root_.Real.exp (-x) : ℝ)
    let d := fun n => if n ≤ N then
      (n.factorial : ℂ) / Gamma (n + beta + 1) *
        ∑ k ∈ Finset.range (n + 1),
          DLMF.Hypergeometric.pochhammer c (n - k) / (n - k).factorial * a k
      else ∑' r : ℕ, DLMF.Hypergeometric.pochhammer (lam - beta) r *
        (n + r).factorial / ((r.factorial : ℂ) * Gamma (n + r + lam + 1)) * b (n + r)
    (∀ n, N < n → Summable (fun r : ℕ =>
      DLMF.Hypergeometric.pochhammer (lam - beta) r * (n + r).factorial /
        ((r.factorial : ℂ) * Gamma (n + r + lam + 1)) * b (n + r))) ∧
    Tendsto (fun M => eLpNorm
      (fun x => f x - ∑ n ∈ Finset.range M, d n * laguerreExtended beta n x) 2
      ((volume.restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (x ^ beta * _root_.Real.exp (-x))))) atTop (𝓝 0) := by
  intro beta a b d
  change MemLp f 2 (laguerreMeasure lam) at hfLam
  change MemLp f 2 (laguerreMeasure beta) at hfBeta
  have hpow : -1 < 2 * beta - lam := by dsimp only [beta]; linarith
  have hbeta : -1 < beta := by linarith
  have hsum (n : ℕ) : HasSum (fun r : ℕ =>
      DLMF.Hypergeometric.pochhammer (lam - beta) r * (n + r).factorial /
        ((r.factorial : ℂ) * Gamma (n + r + lam + 1)) * b (n + r))
      ((∫ x, f x * laguerreExtended beta n x ∂laguerreMeasure beta) /
        (normSquare beta n : ℂ)) := by
    refine (hasSum_mixed_coefficients hbeta hlam hpow hfLam n).congr_fun fun r => ?_
    dsimp only [b]
    rw [ofReal_normSquare hlam, integral_complex_laguerreMeasure]
    simp only [Nat.cast_add, laguerreWeight, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  refine ⟨fun n _ => (hsum n).summable, ?_⟩
  have hd (n : ℕ) : d n = (∫ x, f x * laguerreExtended beta n x ∂laguerreMeasure beta) /
      (normSquare beta n : ℂ) := by
    dsimp only [d]
    split_ifs
    · rw [integral_laguerre_connection hbeta halpha hfBeta, ofReal_normSquare hbeta]
      have hpar : (beta : ℂ) - alpha = (c : ℂ) := by dsimp only [beta]; push_cast; ring
      simp only [hpar, integral_complex_laguerreMeasure, laguerreWeight, a,
        div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    · exact (hsum n).tsum_eq
  simp only [hd]
  exact tendsto_laguerreExpansion hbeta hfBeta

/-- The left fractional derivative applied to a finite weighted Laguerre series.
Andrews–Askey–Roy, Theorem 6.2.2. -/
@[expose]
def laguerreFractionalLeftPartial (alpha delta : ℝ) (a : ℕ → ℂ) (M : ℕ) (x : ℝ) : ℂ :=
  deriv (fun u : ℝ => ∫ t in (0 : ℝ)..u,
    (∑ n ∈ Finset.range M, a n * Gamma (n + delta + 1) / Gamma (n + alpha + 1) *
      laguerreExtended alpha n t) * ((t ^ alpha * (u - t) ^ (delta - alpha) : ℝ) : ℂ)) x /
    Gamma (delta - alpha + 1)

/-- The defining left fractional derivative of finite partial sums. -/
theorem laguerreFractionalLeftPartial_def (alpha delta : ℝ) (a : ℕ → ℂ) (M : ℕ) (x : ℝ) :
    laguerreFractionalLeftPartial alpha delta a M x =
      deriv (fun u : ℝ => ∫ t in (0 : ℝ)..u,
        (∑ n ∈ Finset.range M, a n * Gamma (n + delta + 1) / Gamma (n + alpha + 1) *
          laguerreExtended alpha n t) *
          ((t ^ alpha * (u - t) ^ (delta - alpha) : ℝ) : ℂ)) x /
        Gamma (delta - alpha + 1) := rfl

/-- The right fractional integral applied to a finite Laguerre series.
Andrews–Askey–Roy, Theorem 6.2.2. -/
@[expose]
def laguerreFractionalRightPartial (alpha delta : ℝ) (a : ℕ → ℂ) (M : ℕ) (x : ℝ) : ℂ :=
  (∫ t : ℝ in Ioi x, (∑ n ∈ Finset.range M, a n * laguerreExtended alpha n t) *
    ((_root_.Real.exp (-t) * (t - x) ^ (alpha - delta - 1) : ℝ) : ℂ)) /
      Gamma (alpha - delta)

/-- The defining right fractional integral of finite partial sums. -/
theorem laguerreFractionalRightPartial_def (alpha delta : ℝ) (a : ℕ → ℂ) (M : ℕ) (x : ℝ) :
    laguerreFractionalRightPartial alpha delta a M x =
      (∫ t : ℝ in Ioi x, (∑ n ∈ Finset.range M, a n * laguerreExtended alpha n t) *
        ((_root_.Real.exp (-t) * (t - x) ^ (alpha - delta - 1) : ℝ) : ℂ)) /
          Gamma (alpha - delta) := rfl

namespace LaguerreDualSeries

/-- The power weight and Gamma normalization that are shifted by fractional integration. -/
private def normalizedWeightedLaguerre (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  z ^ (α : ℂ) * laguerreExtended α n z / Gamma (n + (α : ℂ) + 1)

/-- A positive Laguerre parameter shift avoids the nonpositive integer poles. -/
private theorem parameter_ne_neg_natCast {α : ℝ} (hα : -1 < α) :
    ∀ k : ℕ, (α : ℂ) + 1 ≠ -(k : ℂ) :=
  Complex.ne_neg_natCast_of_re_pos (by simp only [add_re, ofReal_re, one_re]; linarith)

/-- Gamma normalization cancels the Laguerre rising factorial. -/
private theorem normalizedWeightedLaguerre_eq_kummerM {α : ℝ} (hα : -1 < α) (n : ℕ) (z : ℂ) :
    normalizedWeightedLaguerre α n z =
      (z ^ (α : ℂ) * kummerM (-(n : ℂ)) ((α : ℂ) + 1) z) /
        (n.factorial * Gamma ((α : ℂ) + 1)) := by
  have hre : 0 < ((α : ℂ) + 1).re := by simp; linarith
  have hg := Gamma_add_nat_eq_pochhammer_mul_Gamma hre n
  rw [show (α : ℂ) + 1 + n = n + (α : ℂ) + 1 by ring] at hg
  have hp := pochhammer_ne_zero_of_not_neg_nat (parameter_ne_neg_natCast hα) n
  unfold normalizedWeightedLaguerre
  rw [laguerreExtended_eq (parameter_ne_neg_natCast hα), laguerrePolynomialL, hg]
  field_simp [Gamma_ne_zero_of_re_pos hre]

/-- The derivative of the Gamma-normalized weighted Laguerre polynomial lowers its
parameter by one. -/
private theorem hasDerivAt_normalizedWeightedLaguerre_add_one {δ : ℝ} (hδ : -1 < δ) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => normalizedWeightedLaguerre (δ + 1) n t)
      (normalizedWeightedLaguerre δ n x) x := by
  let β : ℂ := ((δ + 1 : ℝ) : ℂ) + 1
  have hβ : β - 1 = ((δ + 1 : ℝ) : ℂ) := by dsimp only [β]; ring
  have hshift : ((δ + 1 : ℝ) : ℂ) - 1 = (δ : ℂ) := by push_cast; ring
  have hnβ : ∀ k : ℕ, β - (1 : ℕ) ≠ -(k : ℂ) := by
    simpa only [Nat.cast_one, hβ, ofReal_add, ofReal_one] using parameter_ne_neg_natCast hδ
  have hβp : ∀ k : ℕ, β ≠ -(k : ℂ) := parameter_ne_neg_natCast (by linarith : -1 < δ + 1)
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx
  have hK : DifferentiableAt ℂ (kummerM (-(n : ℂ)) β) (x : ℂ) :=
    (analyticOnNhd_kummerM hβp _ (mem_univ _)).differentiableAt
  have hPow : DifferentiableAt ℂ (fun z : ℂ => z ^ (β - 1)) (x : ℂ) :=
    ((hasDerivAt_id' (x : ℂ)).cpow_const (c := β - 1) hs).differentiableAt
  have hder : deriv (fun z : ℂ => z ^ (β - 1) * kummerM (-(n : ℂ)) β z) x =
      ((δ : ℂ) + 1) * (x : ℂ) ^ (δ : ℂ) * kummerM (-(n : ℂ)) ((δ : ℂ) + 1) x := by
    calc
      _ = (β - 1) * (x : ℂ) ^ (β - 1 - 1) * kummerM (-(n : ℂ)) (β - 1) x := by
        have h := iteratedDeriv_mul_cpow_kummerM (a := -(n : ℂ)) (b := β) 1 hnβ hs
        rw [iteratedDeriv_one, Nat.cast_one, pochhammer_one] at h
        exact h
      _ = _ := by rw [hβ, hshift, ofReal_add, ofReal_one]
  have hδp : ((δ : ℂ) + 1) ≠ 0 := by
    intro h
    exact parameter_ne_neg_natCast hδ 0 (by simpa using h)
  have hg : Gamma β = ((δ : ℂ) + 1) * Gamma ((δ : ℂ) + 1) := by
    simp only [β, ofReal_add, ofReal_one, Gamma_add_one _ hδp]
  have hd0 : HasDerivAt (fun z : ℂ => z ^ (β - 1) * kummerM (-(n : ℂ)) β z)
      (((δ : ℂ) + 1) * (x : ℂ) ^ (δ : ℂ) * kummerM (-(n : ℂ)) ((δ : ℂ) + 1) x) x :=
    (hPow.mul hK).hasDerivAt.congr_deriv hder
  have hd := (hd0.div_const (n.factorial * Gamma β)).comp_ofReal
  have hF (t : ℝ) : normalizedWeightedLaguerre (δ + 1) n t =
      ((t : ℂ) ^ (β - 1) * kummerM (-(n : ℂ)) β t) / (n.factorial * Gamma β) := by
    rw [normalizedWeightedLaguerre_eq_kummerM (by linarith : -1 < δ + 1), hβ]
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall hF)).congr_deriv ?_
  rw [normalizedWeightedLaguerre_eq_kummerM hδ, hg]
  field_simp

/-- The left fractional Laguerre kernel is interval integrable, including both endpoints. -/
private theorem intervalIntegrable_laguerre_dual_left_kernel {α μ u : ℝ} (hα : -1 < α)
    (hμ : 0 < μ) (hu : 0 < u) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => laguerreExtended α n t *
      ((t ^ α * (u - t) ^ (μ - 1) : ℝ) : ℂ)) volume 0 u := by
  have hw := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := u)
    hα (show -1 < μ - 1 by linarith)
  have hLag : Continuous (fun t : ℝ => laguerreExtended α n t) := by
    unfold laguerreExtended
    fun_prop
  refine ((IntervalIntegrable.ofReal (𝕜 := ℂ) hw).continuousOn_mul hLag.continuousOn).congr ?_
  intro t ht
  rw [uIoc_of_le hu.le] at ht
  simp only [sub_zero, abs_of_nonneg ht.1.le, abs_sub_comm t u,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  rfl

/-- The left fractional integral in Gamma-normalized form. -/
private theorem integral_laguerre_dual_left_kernel {α μ u : ℝ} (hα : -1 < α)
    (hμ : 0 < μ) (hu : 0 < u) (n : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..u, laguerreExtended α n t *
      ((t ^ α * (u - t) ^ (μ - 1) : ℝ) : ℂ)) = Gamma (μ : ℂ) *
      Gamma (n + (α : ℂ) + 1) * normalizedWeightedLaguerre (α + μ) n u := by
  have hΓ := Gamma_ne_zero_of_re_pos (show 0 < (μ : ℂ).re by simpa using hμ)
  have hΓα := Gamma_ne_zero_of_re_pos (show 0 < ((n : ℂ) + α + 1).re by
    simp only [add_re, natCast_re, ofReal_re, one_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold normalizedWeightedLaguerre
  rw [laguerreExtended_eq (parameter_ne_neg_natCast (by linarith : -1 < α + μ)), ofReal_add]
  have hnorm : (n : ℂ) + ((α : ℂ) + μ) + 1 = (α : ℂ) + μ + n + 1 := by ring
  rw [hnorm, laguerrePolynomialL_fractional_integral hα hμ hu,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hu.le ?_
  intro t ht
  simp only [laguerreExtended_eq (parameter_ne_neg_natCast hα), ofReal_mul,
    ofReal_cpow ht.1.le, ofReal_cpow (sub_nonneg.mpr ht.2.le), ofReal_sub, ofReal_one]
  rw [show (α : ℂ) + n + 1 = n + (α : ℂ) + 1 by ring]
  field_simp

/-- A finite input series is mapped to the same coefficients with the lower parameter and
its power weight on the left of the splitting point. -/
private theorem laguerreFractionalLeftPartial_eq {α δ u : ℝ} (hδ : -1 < δ) (hδα : δ < α)
    (hαδ : α < δ + 1) (hu : 0 < u) (a : ℕ → ℂ) (M : ℕ) :
    laguerreFractionalLeftPartial α δ a M u =
      (∑ n ∈ Finset.range M, a n * laguerreExtended δ n u) * (u : ℂ) ^ (δ : ℂ) := by
  let μ : ℝ := δ - α + 1
  have hμ : 0 < μ := by dsimp only [μ]; linarith
  have hα : -1 < α := hδ.trans hδα
  have hΓ := Gamma_ne_zero_of_re_pos (show 0 < (μ : ℂ).re by simpa using hμ)
  let b (n : ℕ) : ℂ := a n * Gamma (n + (δ : ℂ) + 1)
  let J (v : ℝ) := Gamma (μ : ℂ) * ∑ n ∈ Finset.range M,
      b n * normalizedWeightedLaguerre (δ + 1) n v
  have hJ (v : ℝ) (hv : 0 < v) :
      (∫ t in (0 : ℝ)..v, (∑ n ∈ Finset.range M,
        b n / Gamma (n + (α : ℂ) + 1) * laguerreExtended α n t) *
          ((t ^ α * (v - t) ^ (δ - α) : ℝ) : ℂ)) = J v := by
    simp only [Finset.sum_mul, mul_assoc]
    have hp : δ - α = μ - 1 := by dsimp only [μ]; ring
    simp only [hp]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, integral_laguerre_dual_left_kernel hα hμ hv,
        J, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hΓα := Gamma_ne_zero_of_re_pos (show 0 < ((n : ℂ) + α + 1).re by
        simp only [add_re, natCast_re, ofReal_re, one_re]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have hparam : α + μ = δ + 1 := by dsimp only [μ]; ring
      rw [hparam]
      field_simp
    · intro n _
      exact (intervalIntegrable_laguerre_dual_left_kernel hα hμ hv n).const_mul _
  have hd : HasDerivAt J (Gamma (μ : ℂ) * ∑ n ∈ Finset.range M,
      b n * normalizedWeightedLaguerre δ n u) u :=
    (HasDerivAt.fun_sum fun n _ =>
      (hasDerivAt_normalizedWeightedLaguerre_add_one hδ n hu).const_mul (b n)).const_mul _
  have hJeq := hd.congr_of_eventuallyEq
    ((isOpen_Ioi.eventually_mem (show u ∈ Ioi 0 from hu)).mono hJ)
  rw [laguerreFractionalLeftPartial_def, hJeq.deriv]
  have hμ' : ((δ : ℂ) - α + 1) = (μ : ℂ) := by simp only [μ, ofReal_add, ofReal_sub, ofReal_one]
  rw [hμ', mul_div_cancel_left₀ _ hΓ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  have hΓδ := Gamma_ne_zero_of_re_pos (show 0 < ((n : ℂ) + δ + 1).re by
    simp only [add_re, natCast_re, ofReal_re, one_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  dsimp only [b, normalizedWeightedLaguerre]
  field_simp

/-- The left and right summands have the same polynomial after lowering the parameter. -/
private theorem integrableOn_laguerre_dual_right_kernel {α μ : ℝ} (hμ : 0 < μ)
    (u : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => laguerreExtended (α + μ) n t *
      ((_root_.Real.exp (-t) * (t - u) ^ (μ - 1) : ℝ) : ℂ)) (Ioi u) := by
  let kernel (t : ℝ) := laguerreExtended (α + μ) n t *
    ((_root_.Real.exp (-t) * (t - u) ^ (μ - 1) : ℝ) : ℂ)
  have hpre : (fun t : ℝ => u + t) ⁻¹' Ioi u = Ioi 0 := by
    ext t
    simp
  have hshift := (measurePreserving_add_left (volume : Measure ℝ) u).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft u).measurableEmbedding (f := kernel) (s := Ioi u)
  rw [hpre] at hshift
  apply hshift.mp
  have hβ : -1 < μ - 1 := by linarith
  let summand (k : ℕ) (t : ℝ) := exp (-(u : ℂ)) * laguerreExtended α k u *
    (laguerrePolynomialL (μ - 1) (n - k) t * (t : ℂ) ^ ((μ : ℂ) - 1) * exp (-(t : ℂ)))
  refine IntegrableOn.congr_fun (f := fun t => ∑ k ∈ Finset.range (n + 1), summand k t)
    (integrable_finsetSum _ (fun k _ => ?_)) ?_ measurableSet_Ioi
  · have hi := integrable_laguerrePolynomialL_mul_monomial hβ (n - k) 0
    simpa only [summand, pow_zero, mul_one, ofReal_sub, ofReal_one] using
      hi.const_mul (exp (-(u : ℂ)) * laguerreExtended α k u)
  · intro t ht
    have ht0 : 0 < t := ht
    have hadd := laguerrePolynomialL_addition (α : ℂ) ((μ - 1 : ℝ) : ℂ) u t n
    have hp : (α : ℂ) + ((μ - 1 : ℝ) : ℂ) + 1 = ((α + μ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hp, ofReal_add] at hadd
    simp only [Function.comp_apply, kernel, add_sub_cancel_left,
      ofReal_mul, ofReal_exp, ofReal_neg, ofReal_cpow ht0.le, ofReal_sub, ofReal_one, ofReal_add,
      neg_add, exp_add, summand]
    rw [hadd, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [laguerreExtended_eq (parameter_ne_neg_natCast hβ), ofReal_sub, ofReal_one]
    ring

/-- The right fractional integral maps the finite Laguerre sum to a lower parameter with
exponential weight. -/
private theorem laguerreFractionalRightPartial_eq {α δ : ℝ} (hδ : -1 < δ) (hδα : δ < α)
    (u : ℝ) (a : ℕ → ℂ) (M : ℕ) :
    laguerreFractionalRightPartial α δ a M u =
      (∑ n ∈ Finset.range M, a n * laguerreExtended δ n u) * exp (-(u : ℂ)) := by
  let μ : ℝ := α - δ
  have hμ : 0 < μ := sub_pos.mpr hδα
  have hα : -1 < α := hδ.trans hδα
  have hparam : (δ : ℂ) + (μ : ℂ) = (α : ℂ) := by dsimp only [μ]; push_cast; ring
  have hμ' : ((α : ℂ) - δ) = (μ : ℂ) := by simp only [μ, ofReal_sub]
  rw [laguerreFractionalRightPartial_def, hμ']
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_div_assoc]
    have he := laguerrePolynomialL_fractional_tail_integral hδ hμ (x := u) n
    rw [hparam, integral_div] at he
    have hkernel : (∫ t in Ioi u, laguerreExtended α n t *
        ((_root_.Real.exp (-t) * (t - u) ^ (α - δ - 1) : ℝ) : ℂ)) =
        ∫ t : ℝ in Ioi u, exp (-(t : ℂ)) * laguerreExtended α n t *
          ((t : ℂ) - u) ^ ((μ : ℂ) - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0 ≤ t - u := sub_nonneg.mpr (le_of_lt ht)
      simp only [ofReal_mul, ofReal_exp, ofReal_neg, ofReal_cpow ht', ofReal_sub, ofReal_one, hμ']
      ring
    rw [hkernel]
    simp only [laguerreExtended_eq (parameter_ne_neg_natCast hα),
      laguerreExtended_eq (parameter_ne_neg_natCast hδ)]
    rw [← he]
    ring
  · intro n _
    have hi := integrableOn_laguerre_dual_right_kernel (α := δ) hμ u n
    rw [hparam] at hi
    exact hi.const_mul (a n)

/-- The same polynomial sum occurs in each finite fractional operation. -/
private def polynomialSum (δ : ℝ) (a : ℕ → ℂ) (M : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range M, a j * laguerreExtended δ j u

/-- The common density of the two finite coefficient integrands. -/
private def coefficientDensity (δ : ℝ) (a : ℕ → ℂ) (M n : ℕ) (u : ℝ) : ℂ :=
  polynomialSum δ a M u * laguerreExtended δ n u * (u : ℂ) ^ (δ : ℂ) * exp (-(u : ℂ))

/-- Products of two Laguerre polynomials are integrable against the orthogonality weight. -/
private theorem integrableOn_laguerre_dual_product {δ : ℝ} (hδ : -1 < δ) (k n : ℕ) :
    IntegrableOn (fun t : ℝ => laguerreExtended δ k t * laguerreExtended δ n t *
      (t : ℂ) ^ (δ : ℂ) * exp (-(t : ℂ))) (Ioi 0) := by
  have heq : (fun t : ℝ => laguerreExtended δ k t * laguerreExtended δ n t *
      (t : ℂ) ^ (δ : ℂ) * exp (-(t : ℂ))) = fun t : ℝ => ∑ j ∈ Finset.range (k + 1),
        (pochhammer ((δ : ℂ) + 1) k / k.factorial * kummerMCoeff (-(k : ℂ)) (δ + 1) j) *
          (laguerrePolynomialL δ n t * (t : ℂ) ^ j * (t : ℂ) ^ (δ : ℂ) * exp (-(t : ℂ))) := by
    funext t
    simp only [laguerreExtended_eq (parameter_ne_neg_natCast hδ)]
    rw [laguerrePolynomialL_eq_sum_coeff (δ : ℂ) k]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact integrable_finsetSum _
    (fun j _ => (integrable_laguerrePolynomialL_mul_monomial hδ n j).const_mul _)

/-- Each complete finite coefficient integrand is integrable on the positive ray. -/
private theorem integrableOn_coefficientDensity {δ : ℝ} (hδ : -1 < δ) (a : ℕ → ℂ)
    (M n : ℕ) : IntegrableOn (coefficientDensity δ a M n) (Ioi 0) := by
  have h (u : ℝ) : coefficientDensity δ a M n u = ∑ j ∈ Finset.range M, a j *
      (laguerreExtended δ j u * laguerreExtended δ n u * (u : ℂ) ^ (δ : ℂ) * exp (-(u : ℂ))) := by
    simp only [coefficientDensity, polynomialSum, Finset.sum_mul, mul_assoc]
  change IntegrableOn (fun u => coefficientDensity δ a M n u) (Ioi 0)
  simp_rw [h]
  exact integrable_finsetSum _ (fun j _ => (integrableOn_laguerre_dual_product hδ j n).const_mul _)

/-- Orthogonality recovers the `n`th coefficient of each finite sum containing it. -/
private theorem integral_coefficientDensity {δ : ℝ} (hδ : -1 < δ) (a : ℕ → ℂ)
    {M n : ℕ} (hMn : n < M) :
    (∫ u in Ioi 0, coefficientDensity δ a M n u) =
      a n * (Gamma (n + (δ : ℂ) + 1) / n.factorial) := by
  have hi (j : ℕ) := (integrableOn_laguerre_dual_product hδ j n).const_mul (a j)
  simp only [coefficientDensity, polynomialSum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hMn)]
    · rw [integral_const_mul]
      congr 1
      have hn := laguerrePolynomialL_norm hδ n
      rw [← hn]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [laguerreExtended_eq (parameter_ne_neg_natCast hδ), pow_two]
      ring
    · intro j _ hjn
      rw [integral_const_mul]
      have he : (∫ t : ℝ in Ioi 0, laguerreExtended δ j t * (laguerreExtended δ n t *
          ((t : ℂ) ^ (δ : ℂ) * exp (-(t : ℂ))))) = 0 := by
        calc
          _ = ∫ t : ℝ in Ioi 0, laguerrePolynomialL δ j t * laguerrePolynomialL δ n t *
              (t : ℂ) ^ (δ : ℂ) * exp (-(t : ℂ)) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            simp only [laguerreExtended_eq (parameter_ne_neg_natCast hδ)]
            ring
          _ = 0 := laguerrePolynomialL_orthogonal hδ hjn
      rw [he, mul_zero]
  · intro j _
    simpa only [mul_assoc] using hi j

/-- The omitted splitting point has zero Lebesgue measure. -/
private theorem integral_coefficientDensity_split {δ y : ℝ} (hδ : -1 < δ) (hy : 0 < y)
    (a : ℕ → ℂ) (M n : ℕ) :
    (∫ u in Ioo 0 y, coefficientDensity δ a M n u) + (∫ u in Ioi y, coefficientDensity δ a M n u) =
      ∫ u in Ioi 0, coefficientDensity δ a M n u := by
  have hi := integrableOn_coefficientDensity hδ a M n
  have hleft := hi.mono_set (show Ioo (0 : ℝ) y ⊆ Ioi 0 from fun _ ht => ht.1)
  have hright := hi.mono_set (Ioi_subset_Ioi hy.le)
  have hd : Disjoint (Ioo (0 : ℝ) y) (Ioi y) := Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.le
  rw [← setIntegral_union hd measurableSet_Ioi hleft hright]
  have hset : Ioo (0 : ℝ) y ∪ Ioi y = Ioi 0 \ {y} := by
    ext z
    simp only [mem_union, mem_Ioo, mem_Ioi, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨h0, hyz⟩ | hyz)
      · exact ⟨h0, hyz.ne⟩
      · exact ⟨hy.trans hyz, hyz.ne'⟩
    · rintro ⟨h0, hzy⟩
      exact (lt_or_gt_of_ne hzy).elim (fun h => Or.inl ⟨h0, h⟩) Or.inr
  have hae : (Ioi (0 : ℝ) \ {y}) =ᵐ[volume] Ioi 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne y] with t ht
    simp [ht]
  rw [hset, Measure.restrict_congr_set hae]

/-- A finite left fractional operation gives the common coefficient density. -/
private theorem coefficientDensity_eq_left {α δ u : ℝ} (hδ : -1 < δ) (hδα : δ < α)
    (hαδ : α < δ + 1) (hu : 0 < u) (a : ℕ → ℂ) (M n : ℕ) :
    coefficientDensity δ a M n u = laguerreFractionalLeftPartial α δ a M u *
      laguerreExtended δ n u * _root_.Real.exp (-u) := by
  rw [laguerreFractionalLeftPartial_eq hδ hδα hαδ hu]
  simp only [coefficientDensity, polynomialSum, ofReal_exp, ofReal_neg]
  ring

/-- A finite right fractional operation gives the common coefficient density. -/
private theorem coefficientDensity_eq_right {α δ u : ℝ} (hδ : -1 < δ) (hδα : δ < α)
    (hu : 0 ≤ u) (a : ℕ → ℂ) (M n : ℕ) :
    coefficientDensity δ a M n u = laguerreFractionalRightPartial α δ a M u *
      laguerreExtended δ n u * (u ^ δ : ℝ) := by
  rw [laguerreFractionalRightPartial_eq hδ hδα]
  simp only [coefficientDensity, polynomialSum, ofReal_cpow hu]
  ring

end LaguerreDualSeries

open LaguerreDualSeries in
/-- The coefficients of the dual Laguerre series under explicit dominated convergence.
Andrews–Askey–Roy, Theorem 6.2.2. The functions `F,G` are the limits of the printed
fractional operations, on the two sides of the prescribed splitting point. -/
theorem laguerre_dual_series_coefficients {alpha delta y : ℝ}
    (hdelta : -1 < delta) (hda : delta < alpha)
    (had : alpha < min (delta + 1) (2 * delta + 1)) (hy : 0 < y)
    (a : ℕ → ℂ) {F G : ℝ → ℂ}
    (hF : ∀ x ∈ Ioo 0 y,
      Tendsto (fun M => laguerreFractionalLeftPartial alpha delta a M x) atTop (𝓝 (F x)))
    (hG : ∀ x ∈ Ioi y,
      Tendsto (fun M => laguerreFractionalRightPartial alpha delta a M x) atTop (𝓝 (G x)))
    (hdomF : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Ioo 0 y) ∧
      ∀ M x, x ∈ Ioo 0 y →
        ‖laguerreFractionalLeftPartial alpha delta a M x * laguerreExtended delta n x *
          _root_.Real.exp (-x)‖ ≤ B x)
    (hdomG : ∀ n, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi y) ∧
      ∀ M x, x ∈ Ioi y →
        ‖laguerreFractionalRightPartial alpha delta a M x * laguerreExtended delta n x *
          (x ^ delta : ℝ)‖ ≤ B x) :
    ∀ n, a n = (n.factorial : ℂ) / Gamma (n + delta + 1) *
      ((∫ x : ℝ in Ioo 0 y, F x * laguerreExtended delta n x * _root_.Real.exp (-x)) +
        ∫ x : ℝ in Ioi y, G x * laguerreExtended delta n x * (x ^ delta : ℝ)) := by
  intro n
  obtain ⟨B, hBi, hB⟩ := hdomF n
  obtain ⟨C, hCi, hC⟩ := hdomG n
  let density (M : ℕ) := coefficientDensity delta a M n
  have hleft : Tendsto (fun M => ∫ t in Ioo 0 y, density M t) atTop
      (𝓝 (∫ t in Ioo 0 y, F t * laguerreExtended delta n t * _root_.Real.exp (-t))) := by
    apply tendsto_integral_of_dominated_convergence B ?_ hBi ?_ ?_
    · intro M
      exact ((integrableOn_coefficientDensity hdelta a M n).mono_set
        Ioo_subset_Ioi_self).aestronglyMeasurable
    · intro M
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      dsimp only [density]
      rw [coefficientDensity_eq_left hdelta hda (lt_min_iff.mp had).1 ht.1]
      exact hB M t ht
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have H := ((hF t ht).mul_const (laguerreExtended delta n t)).mul_const
        ((_root_.Real.exp (-t) : ℝ) : ℂ)
      simpa only [density, coefficientDensity_eq_left hdelta hda (lt_min_iff.mp had).1 ht.1] using H
  have hright : Tendsto (fun M => ∫ t in Ioi y, density M t) atTop
      (𝓝 (∫ t in Ioi y, G t * laguerreExtended delta n t * (t ^ delta : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence C ?_ hCi ?_ ?_
    · intro M
      exact ((integrableOn_coefficientDensity hdelta a M n).mono_set
        (Ioi_subset_Ioi hy.le)).aestronglyMeasurable
    · intro M
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      dsimp only [density]
      rw [coefficientDensity_eq_right hdelta hda (hy.trans ht).le]
      exact hC M t ht
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have H := ((hG t ht).mul_const (laguerreExtended delta n t)).mul_const
        ((t ^ delta : ℝ) : ℂ)
      simpa only [density, coefficientDensity_eq_right hdelta hda (hy.trans ht).le] using H
  have htotal := hleft.add hright
  have hconst : Tendsto (fun M => (∫ t in Ioo 0 y, density M t) + ∫ t in Ioi y, density M t) atTop
      (𝓝 (a n * (Gamma (n + (delta : ℂ) + 1) / n.factorial))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with M hM
    simp only [density, integral_coefficientDensity_split hdelta hy a M n,
      integral_coefficientDensity hdelta a hM]
  have he := tendsto_nhds_unique htotal hconst
  rw [he]
  have hΓ := Gamma_ne_zero_of_re_pos (show 0 < ((n : ℂ) + delta + 1).re by
    simp only [add_re, natCast_re, ofReal_re, one_re]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

end DLMF.OrthogonalPolynomials
