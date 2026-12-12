/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.Gamma.Pochhammer
import DLMF.Gamma.Polygamma
import DLMF.Gamma.RecipGammaDeriv
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.RamanujanDigammaEvaluation
import DLMF.GeneralizedHypergeometric.RamanujanHalfSeries
import DLMF.GeneralizedHypergeometric.TerminatingUnitArgument
import DLMF.GeneralizedHypergeometric.UnitArgumentDougallLimit
import DLMF.GeneralizedHypergeometric.UnitParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.EulerIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Ramanujan series and unit-argument digamma evaluations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 9,
(9.2)–(9.5), (9.29)–(9.40). A conditionally convergent alternating series
is stated as convergence of natural-order partial sums.

## Main results

* `hasSum_zeroF2_mul_neg`: Product identity in Ramanujan's letter, Rao–Lakshminarayanan (9.2)
* `tendsto_sum_ramanujan_half_cubed`: The ordinary alternating inverse-π series,
  Rao–Lakshminarayanan (9.3)
* `hasSum_ramanujan_quarter_fourth`: Absolute convergence of the quarter-parameter letter identity,
  Rao–Lakshminarayanan (9.4)
* `hasSum_ramanujan_half_fifth`: The fifth-power letter identity, Rao–Lakshminarayanan (9.5)
* `generalizedHypergeometric_half_repeated_digamma`: The digamma evaluation of Entry 43, Example 7,
  Rao–Lakshminarayanan (9.29)–(9.31)
* `generalizedHypergeometric_repeated_parameter_digamma`: The labelled Rao–Vanden
  Berghe–Krattenthaler theorem, Rao–Lakshminarayanan (9.32)
* `tendsto_generalizedHypergeometric_coalescing_upper`: The coalescing-parameter limit used in the
  digamma evaluation, Rao–Lakshminarayanan (9.34)–(9.39)
* `tendsto_generalizedHypergeometric_repeated_upper_zero`: The removable `a=0` member of the
  Rao–Vanden Berghe–Krattenthaler family, Rao–Lakshminarayanan (9.32)
* `tendstoLocallyUniformlyOn_generalizedHypergeometric_coalescing_upper`
* `generalizedHypergeometric_half_repeated_one`: Removable value at `x=1`, Rao–Lakshminarayanan
  (9.39)
* `generalizedHypergeometric_half_repeated_three_halves`: Removable value at `x=3/2`,
  Rao–Lakshminarayanan (9.40)
* `generalizedHypergeometric_half_repeated_neg_nat`: Terminating odd harmonic evaluation,
  Rao–Lakshminarayanan (9.39)–(9.40)
-/

public noncomputable section
open Complex Filter Finset Set
open scoped Nat Topology Real
namespace DLMF.Hypergeometric

/-- The unit lower parameters in the Ramanujan product and its Dixon sum are regular. -/
private theorem one_pair_lower_regular : LowerParametersRegular ({1, 1} : Multiset ℂ) := by
  intro b hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hb
  rw [hb]
  exact Complex.ne_neg_natCast_of_re_pos (by norm_num)

/-- The Dixon sum with three equal nonpositive integer upper parameters, in even degree. -/
private theorem ramanujan_dixon_even (k : ℕ) :
    generalizedHypergeometricTruncated (2 * k)
      {-(2 * (k : ℂ)), -(2 * (k : ℂ)), -(2 * (k : ℂ))} {1, 1} 1 =
        (-1 : ℂ)^k * ((3 * k).factorial : ℂ) / (k.factorial : ℂ)^3 := by
  have hB : 1 - (-(2 * (k : ℂ))) - 2 * k = 1 := by ring
  have h := generalizedHypergeometric_dixon_terminating_even k (-(2 * (k : ℂ))) (-(2 * (k : ℂ)))
    (by simpa only [hB] using one_pair_lower_regular)
  rw [hB, show -(2 * (k : ℂ)) + -(2 * (k : ℂ)) + k = -((3 * k : ℕ) : ℂ) by push_cast; ring,
    show -(2 * (k : ℂ)) + k = -(k : ℂ) by ring] at h
  simp only [DLMF.Gamma.pochhammer_neg_nat_eq, show k ≤ 3 * k by omega, le_rfl, ite_eq_left,
    show 3 * k - k = 2 * k by omega, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [h]
  have hs : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero]
  linear_combination -(((3 * k).factorial : ℂ)) * hs

/-- The Dixon sum with three equal nonpositive integer upper parameters, in odd degree. -/
private theorem ramanujan_dixon_odd (k : ℕ) :
    generalizedHypergeometricTruncated (2 * k + 1)
      {-(2 * (k : ℂ) + 1), -(2 * (k : ℂ) + 1), -(2 * (k : ℂ) + 1)} {1, 1} 1 = 0 := by
  have hB : 1 - (-(2 * (k : ℂ) + 1)) - (2 * k + 1) = 1 := by ring
  simpa only [hB] using
    generalizedHypergeometric_dixon_terminating_odd k (-(2 * (k : ℂ) + 1)) (-(2 * (k : ℂ) + 1))
      (by simpa only [hB] using one_pair_lower_regular)

/-- Product identity in Ramanujan's letter, Rao–Lakshminarayanan (9.2). -/
theorem hasSum_zeroF2_mul_neg (z : ℂ) :
    HasSum (fun n : ℕ => ((3 * n).factorial : ℂ) /
      ((n.factorial : ℂ) ^ 3 * ((2 * n).factorial : ℂ) ^ 3) * (-z ^ 2) ^ n)
      (generalizedHypergeometric ∅ {1, 1} z * generalizedHypergeometric ∅ {1, 1} (-z)) := by
  let coeff (u : ℂ) (n : ℕ) := u^n / (n.factorial : ℂ)^3
  have hcoeff (u : ℂ) : HasSum (coeff u) (generalizedHypergeometric ∅ {1, 1} u) := by
    refine (generalizedHypergeometric_hasSum_entire (by simp) one_pair_lower_regular u).congr_fun
      fun n => ?_
    simp only [coeff, generalizedHypergeometricCoeff, pochhammerProduct, Multiset.empty_eq_zero,
      Multiset.map_zero, Multiset.prod_zero, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, pochhammer_nat_one]
    rw [pow_succ, pow_two]
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    ring
  let conv (n : ℕ) := ∑ j ∈ range (n + 1), coeff (-z) j * coeff z (n - j)
  have hs : HasSum conv (generalizedHypergeometric ∅ {1, 1} z *
      generalizedHypergeometric ∅ {1, 1} (-z)) := by
    simpa only [conv, (hcoeff _).tsum_eq, mul_comm] using
      hasSum_sum_range_mul_of_summable_norm (hcoeff (-z)).summable.norm (hcoeff z).summable.norm
  have hd (n : ℕ) : conv n =
      generalizedHypergeometricTruncated n {-(n : ℂ), -(n : ℂ), -(n : ℂ)} {1, 1} 1 *
        z^n / (n.factorial : ℂ)^3 := by
    simp only [conv, generalizedHypergeometricTruncated, generalizedHypergeometricCoeff,
      pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, pochhammer_nat_one, one_pow, mul_one,
      sum_mul, sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : (-z)^j * z^(n - j) = (-1 : ℂ)^j * z^n := by
      rw [← neg_one_mul z, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjn]
    simp only [coeff, DLMF.Gamma.pochhammer_neg_nat_eq, hjn, ite_true]
    rw [div_mul_div_comm, hpow]
    have hsign : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero]
    linear_combination -z^n * hsign
  have hodd (k : ℕ) : conv (2 * k + 1) = 0 := by
    rw [hd]
    push_cast
    rw [ramanujan_dixon_odd, zero_mul, zero_div]
  have heven (k : ℕ) : conv (2 * k) = (((3 * k).factorial : ℂ) /
      ((k.factorial : ℂ)^3 * ((2 * k).factorial : ℂ)^3)) * (-z^2)^k := by
    rw [hd, show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring, ramanujan_dixon_even]
    rw [← neg_one_mul (z^2), mul_pow, ← pow_mul]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero]
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := by
    intro n j h
    change 2 * n = 2 * j at h
    omega
  have hzconv (n : ℕ) (hn : n ∉ Set.range (fun n : ℕ => 2 * n)) : conv n = 0 := by
    have h : 2 * (n / 2) ≠ n := fun h => hn ⟨n / 2, h⟩
    rw [show n = 2 * (n / 2) + 1 by omega, hodd]
  exact ((hinj.hasSum_iff (f := conv) hzconv).mpr hs).congr_fun fun n => (heven n).symm

/-- The ordinary alternating inverse-π series, Rao–Lakshminarayanan (9.3). Its summands are not
absolutely summable. -/
theorem tendsto_sum_ramanujan_half_cubed :
    Tendsto (fun N : ℕ => ∑ n ∈ range N,
      (-1 : ℂ) ^ n * (4 * n + 1) * pochhammer (1 / 2) n ^ 3 /
        (n.factorial : ℂ) ^ 3) atTop (𝓝 (2 / (Real.pi : ℂ))) := by
  exact RamanujanHalf.evaluation_cubed

/-- Evaluate the gamma expression at quarter parameters. -/
private theorem ramanujan_quarter_gamma_value :
    Gamma (1 / 2 : ℂ) / (Gamma (5 / 4 : ℂ) * Gamma (3 / 4 : ℂ) ^ 3) =
      (2 : ℂ) ^ (3 / 2 : ℂ) / ((Real.sqrt Real.pi : ℂ) * Gamma (3 / 4 : ℂ) ^ 2) := by
  have hD := Gamma_mul_Gamma_add_half (1 / 4 : ℂ)
  rw [show (1 / 4 + 1 / 2 : ℂ) = 3 / 4 by norm_num,
    show (2 * (1 / 4) : ℂ) = 1 / 2 by norm_num,
    show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num] at hD
  have hH : Gamma (1 / 2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hT : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hS : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hP : (2 : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) = 4 := by
    rw [← cpow_add _ _ (by norm_num), show (3 / 2 + 1 / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      cpow_natCast]
    norm_num
  rw [show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
  calc
    _ = 4 * Gamma (1 / 2 : ℂ) / ((Gamma (1 / 4 : ℂ) * Gamma (3 / 4 : ℂ)) *
          Gamma (3 / 4 : ℂ) ^ 2) := by ring
    _ = 4 / ((2 : ℂ) ^ (1 / 2 : ℂ) * ↑(√π) * Gamma (3 / 4 : ℂ) ^ 2) := by
      rw [hD]
      field_simp [hH, h2, hS, hT]
    _ = _ := by
      rw [← hP]
      field_simp [h2, hS, hT]

/-- Absolute convergence of the quarter-parameter letter identity,
Rao–Lakshminarayanan (9.4). -/
theorem hasSum_ramanujan_quarter_fourth :
    HasSum (fun n : ℕ => (8 * n + 1 : ℂ) * pochhammer (1 / 4) n ^ 4 /
      (n.factorial : ℂ) ^ 4)
      ((2 : ℂ) ^ (3 / 2 : ℂ) / (Real.sqrt Real.pi * Gamma (3 / 4) ^ 2)) := by
  have hr : LowerParametersRegular ({1, 1, 1} : Multiset ℂ) := by
    intro b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hb
    rw [hb]
    exact Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have h := hasSum_veryWellPoised_dougall (1 / 4) (1 / 4) (1 / 4) (1 / 4)
    (by convert hr using 3 <;> norm_num) (by norm_num)
  have h₁ : (1 + 1 / 4 - 1 / 4 : ℂ) = 1 := by norm_num
  have h₂ : (1 + 1 / 4 - 1 / 4 - 1 / 4 : ℂ) = 3 / 4 := by norm_num
  have h₃ : (1 + 1 / 4 - 1 / 4 - 1 / 4 - 1 / 4 : ℂ) = 1 / 2 := by norm_num
  have h₄ : (1 + 1 / 4 : ℂ) = 5 / 4 := by norm_num
  rw [h₃, h₂, h₁, h₄] at h
  simp only [Gamma_one, one_mul] at h
  have hG : Gamma (5 / 4 : ℂ) * Gamma (3 / 4 : ℂ) * Gamma (3 / 4 : ℂ) * Gamma (3 / 4 : ℂ) =
      Gamma (5 / 4 : ℂ) * Gamma (3 / 4 : ℂ) ^ 3 := by ring
  rw [hG, ramanujan_quarter_gamma_value] at h
  apply h.congr_fun
  intro k
  change _ = VeryWellPoised.coefficient (1 / 4) (Multiset.replicate 3 (1 / 4)) k
  rw [VeryWellPoised.coefficient_replicate _ (by norm_num)]
  ring

/-- The fifth-power letter identity, Rao–Lakshminarayanan (9.5). -/
theorem hasSum_ramanujan_half_fifth :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (4 * n + 1) * pochhammer (1 / 2) n ^ 5 /
      (n.factorial : ℂ) ^ 5) (2 / Gamma (3 / 4) ^ 4) :=
  RamanujanHalf.evaluation_fifth

/-- Digamma identity for the repeated half parameter. -/
private theorem half_repeated_digamma_core {x : ℂ} (hx : x.re < 1) :
    generalizedHypergeometric {x, 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1 =
      Gamma (1 / 2) * Gamma (1 - x) *
        (-DLMF.Gamma.recipGammaDeriv 1 (3 / 2 - x) -
          (Gamma (3 / 2 - x))⁻¹ * digamma (1 / 2)) / 4 := by
  rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
    RamanujanDigammaEvaluation.repeated_digamma_core hx
      (Complex.ne_neg_natCast_of_re_pos (by norm_num))]
  ring

/-- The repeated lower half-parameters lie off the nonpositive integers. -/
private theorem three_halves_lower_regular :
    LowerParametersRegular ({3 / 2, 3 / 2} : Multiset ℂ) := by
  intro b hb
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hb
  rw [hb]
  exact Complex.ne_neg_natCast_of_re_pos (by norm_num)

/-- The digamma evaluation of Entry 43, Example 7, Rao–Lakshminarayanan
(9.29)–(9.31). The literal Gamma quotient is restricted
to its regular locus; exceptional values are stated separately. -/
theorem generalizedHypergeometric_half_repeated_digamma {x : ℂ} (hx : x.re < 2)
    (h₁ : ∀ n : ℕ, 1 - x ≠ -n) (h₂ : ∀ n : ℕ, 3 / 2 - x ≠ -n) :
    generalizedHypergeometric {x, 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1 =
      Real.sqrt Real.pi * Gamma (1 - x) / (4 * Gamma (3 / 2 - x)) *
        (digamma (3 / 2 - x) - digamma (1 / 2)) := by
  let S : Set ℂ := {u | u.re < 2}
  let F (u : ℂ) := (1 - u) * generalizedHypergeometric {u, 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1
  let G (u : ℂ) := Gamma (1 / 2) * Gamma (2 - u) *
    (-DLMF.Gamma.recipGammaDeriv 1 (3 / 2 - u) - (Gamma (3 / 2 - u))⁻¹ * digamma (1 / 2)) / 4
  have hF : AnalyticOnNhd ℂ F S := by
    intro u hu
    let P (v : ℂ) : Fin 5 → ℂ := ![v, 1 / 2, 1 / 2, 3 / 2, 3 / 2]
    have hP : AnalyticAt ℂ P u := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i <;> dsimp [P] <;> first | exact analyticAt_id | exact analyticAt_const
    have hr : P u ∈ UnitParameterSeries.convergenceRegion := by
      rw [UnitParameterSeries.convergenceRegion_def]
      change LowerParametersRegular {3 / 2, 3 / 2} ∧
        0 < (3 / 2 + 3 / 2 - u - 1 / 2 - 1 / 2 : ℂ).re
      refine ⟨three_halves_lower_regular, ?_⟩
      have : u.re < 2 := hu
      norm_num [sub_re, add_re, div_ofNat_re]
      linarith
    exact (analyticAt_const.sub analyticAt_id).mul
      ((UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hr).comp hP)
  have hG : AnalyticOnNhd ℂ G S := by
    intro u hu
    have hu₂ : 0 < ((2 : ℂ) - u).re := by
      have : u.re < 2 := hu
      simpa [sub_re, sub_pos] using this
    have hΓ := Complex.analyticAt_Gamma (Complex.ne_neg_natCast_of_re_pos hu₂)
    have hLin (v : ℂ) : AnalyticAt ℂ (fun w : ℂ => v - w) u := analyticAt_const.sub analyticAt_id
    have hΓ' := hΓ.comp (hLin 2)
    have hInv := differentiable_one_div_Gamma.analyticAt (3 / 2 - u)
    have hInv' : AnalyticAt ℂ (fun w : ℂ => (Gamma (3 / 2 - w))⁻¹) u := by
      simpa only [one_div, Function.comp_def] using hInv.comp (hLin (3 / 2))
    have hRec := ((DLMF.Gamma.differentiable_recipGammaDeriv 1).analyticAt (3 / 2 - u)).comp
      (hLin (3 / 2))
    have hConst : AnalyticAt ℂ (fun _ : ℂ => Gamma (1 / 2)) u := analyticAt_const
    have hDigamma : AnalyticAt ℂ (fun _ : ℂ => digamma (1 / 2)) u := analyticAt_const
    simpa only [G, Function.comp_def, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply] using
      ((hConst.mul hΓ').mul (hRec.neg.sub (hInv'.mul hDigamma))).div_const (c := (4 : ℂ))
  have hnear : F =ᶠ[𝓝 (0 : ℂ)] G := by
    have hOpen : IsOpen {v : ℂ | v.re < 1} := isOpen_lt continuous_re continuous_const
    filter_upwards [hOpen.mem_nhds (by norm_num : (0 : ℂ) ∈ {v : ℂ | v.re < 1})] with u hu
    have hu' : u.re < 1 := hu
    have hu₀ : 1 - u ≠ 0 := sub_ne_zero.mpr (fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith)
    dsimp only [F, G]
    rw [half_repeated_digamma_core hu', show (2 - u : ℂ) = (1 - u) + 1 by ring,
      Gamma_add_one _ hu₀]
    ring
  have hpre : IsPreconnected S :=
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 2).isPreconnected
  have hEq := hF.eqOn_of_preconnected_of_eventuallyEq hG hpre (by norm_num [S]) hnear hx
  have hx₀ : 1 - x ≠ 0 := by simpa using h₁ 0
  apply mul_left_cancel₀ hx₀
  dsimp only [F, G] at hEq
  rw [show (2 - x : ℂ) = (1 - x) + 1 by ring, Gamma_add_one _ hx₀,
    DLMF.Gamma.recipGammaDeriv_one_eq h₂, Gamma_one_half_eq] at hEq
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  refine hEq.trans ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The labelled Rao–Vanden Berghe–Krattenthaler theorem,
Rao–Lakshminarayanan (9.32), p. 9-10. -/
theorem generalizedHypergeometric_repeated_parameter_digamma (N : ℕ) (a x : ℂ)
    (ha : ∀ k : ℕ, a ≠ -k) (hx : x.re < N + 2)
    (hxΓ : ∀ k : ℕ, 1 - x ≠ -k)
    (hax : ∀ k : ℕ, a - x + 1 ≠ -k) :
    generalizedHypergeometric {a, a, x} {a + 1, a + N + 1} 1 =
      a * Gamma (a + N + 1) * Gamma (1 - x) /
        (N.factorial * Gamma (a - x + 1)) *
        (digamma (a - x + 1) - digamma a - digamma (N + 1) -
          Real.eulerMascheroniConstant -
          ∑ k ∈ Icc 1 N, pochhammer a k * pochhammer (-(N : ℂ)) k /
            (k * k.factorial * pochhammer (a - x + 1) k)) :=
  RamanujanDigammaEvaluation.evaluation N a x ha hx hxΓ hax

/-- The perturbed unit series is jointly continuous at the unperturbed parameters. -/
private theorem continuousAt_coalescing_threeF2 (N : ℕ) {a x : ℂ}
    (ha : ∀ k : ℕ, a ≠ -((k : ℂ) + 1)) (hx : x.re < N + 2) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ => generalizedHypergeometric
      {p.2.1, p.2.1 - p.1, p.2.2} {1 + p.2.1 - p.1, 1 + p.2.1 - p.1 + N} 1)
      (0, a, x) := by
  let P (p : ℂ × ℂ × ℂ) : Fin 5 → ℂ :=
    ![p.2.1, p.2.1 - p.1, p.2.2, 1 + p.2.1 - p.1, 1 + p.2.1 - p.1 + N]
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [P] <;> fun_prop
  have hreg : LowerParametersRegular {1 + a, 1 + a + N} := by
    intro b hb k hk
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ha k (by linear_combination hk)
    · apply ha (k + N)
      push_cast
      linear_combination hk
  have hregion : P (0, a, x) ∈ UnitParameterSeries.convergenceRegion := by
    rw [UnitParameterSeries.convergenceRegion_def]
    change LowerParametersRegular {1 + a - 0, 1 + a - 0 + N} ∧
      0 < (1 + a - 0 + (1 + a - 0 + N) - a - (a - 0) - x).re
    refine ⟨by simpa only [sub_zero] using hreg, ?_⟩
    simp only [sub_zero, add_re, sub_re, one_re, natCast_re]
    linarith
  have h := UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hregion
  exact h.continuousAt.comp hP.continuousAt

/-- The coalescing-parameter limit used in the digamma evaluation,
Rao–Lakshminarayanan (9.34)–(9.39). -/
theorem tendsto_generalizedHypergeometric_coalescing_upper (N : ℕ) (a x : ℂ)
    (ha : ∀ k : ℕ, a ≠ -k) (hx : x.re < N + 2) :
    Tendsto (fun ε : ℂ => generalizedHypergeometric {a, a - ε, x}
      {1 + a - ε, 1 + a - ε + N} 1) (𝓝 0)
      (𝓝 (generalizedHypergeometric {a, a, x} {1 + a, 1 + a + N} 1)) := by
  have ha' (k : ℕ) : a ≠ -((k : ℂ) + 1) := by simpa only [Nat.cast_add_one] using ha (k + 1)
  have h := (continuousAt_coalescing_threeF2 N ha' hx).comp (f := fun ε : ℂ => (ε, a, x))
    (x := 0) (by fun_prop)
  simpa only [ContinuousAt, Function.comp_def, sub_zero] using h

/-- The removable `a=0` member of the Rao–Vanden Berghe–Krattenthaler
family, Rao–Lakshminarayanan (9.32). The limit is taken of
the whole hypergeometric expression, without evaluating a singular digamma factor. -/
theorem tendsto_generalizedHypergeometric_repeated_upper_zero (N : ℕ) {x : ℂ}
    (hx : x.re < N + 2) :
    Tendsto (fun a : ℂ => generalizedHypergeometric {a, a, x}
      {1 + a, 1 + a + N} 1) (𝓝 0) (𝓝 1) := by
  have hzero (k : ℕ) : (0 : ℂ) ≠ -((k : ℂ) + 1) := by
    exact (neg_ne_zero.mpr k.cast_add_one_ne_zero).symm
  have h := (continuousAt_coalescing_threeF2 N hzero hx).comp
    (f := fun a : ℂ => (0, a, x)) (x := 0) (by fun_prop)
  simp only [ContinuousAt, Function.comp_def, sub_zero, add_zero] at h
  have hreg : LowerParametersRegular {1, 1 + (N : ℂ)} := by
    intro b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> apply Complex.ne_neg_natCast_of_re_pos <;> simp
    positivity
  rw [generalizedHypergeometric_eq_finite hreg (m := 0) (by simp)] at h
  simpa [generalizedHypergeometricTruncated, generalizedHypergeometricCoeff, pochhammerProduct,
    pochhammer_zero] using h

/-- The coalescing-parameter limit is locally uniform in the remaining parameters,
Rao–Lakshminarayanan (9.34)–(9.39). -/
theorem tendstoLocallyUniformlyOn_generalizedHypergeometric_coalescing_upper (N : ℕ) :
    TendstoLocallyUniformlyOn
      (fun ε (p : ℂ × ℂ) => generalizedHypergeometric {p.1, p.1 - ε, p.2}
        {1 + p.1 - ε, 1 + p.1 - ε + N} 1)
      (fun p : ℂ × ℂ => generalizedHypergeometric {p.1, p.1, p.2}
        {1 + p.1, 1 + p.1 + N} 1) (𝓝 0)
      {p | p.2.re < N + 2 ∧ ∀ k : ℕ, p.1 ≠ -(k : ℂ)} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro p hp
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  let F (u : ℂ × ℂ × ℂ) := generalizedHypergeometric
    {u.2.1, u.2.1 - u.1, u.2.2} {1 + u.2.1 - u.1, 1 + u.2.1 - u.1 + N} 1
  have ha (k : ℕ) : p.1 ≠ -((k : ℂ) + 1) := by
    simpa only [Nat.cast_add_one] using hp.2 (k + 1)
  have hF : ContinuousAt F (0, p) := continuousAt_coalescing_threeF2 N ha hp.1
  let l := 𝓝[{p : ℂ × ℂ | p.2.re < N + 2 ∧ ∀ k : ℕ, p.1 ≠ -(k : ℂ)}] p
  have hl : l ≤ 𝓝 p := nhdsWithin_le_nhds
  have ht : Tendsto F (𝓝 (0 : ℂ) ×ˢ l) (𝓝 (F (0, p))) := by
    apply hF.tendsto.mono_left
    rw [nhds_prod_eq]
    exact Filter.prod_mono_right _ hl
  have hF0 : ContinuousAt (fun q : ℂ × ℂ => F (0, q)) p :=
    hF.comp (f := fun q : ℂ × ℂ => (0, q)) (by fun_prop)
  have hsnd : Tendsto Prod.snd (𝓝 (0 : ℂ) ×ˢ l) (𝓝 p) := tendsto_snd.mono_right hl
  have ht₀ := hF0.tendsto.comp hsnd
  simpa only [dist_self, F, Function.comp_def, sub_zero] using ht₀.dist ht

/-- For both repeated half-parameters, the quotient of Pochhammer factors is `(2n+1)⁻²`. -/
private theorem half_repeated_coeff (x : ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff {x, 1 / 2, 1 / 2} {3 / 2, 3 / 2} n =
      pochhammer x n / (n.factorial : ℂ) * (1 / (2 * (n : ℂ) + 1) ^ 2) := by
  have hn : (2 * (n : ℂ) + 1) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [add_re, mul_re, natCast_re, natCast_im] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := pochhammer_ne_zero_of_not_neg_nat
    (a := (1 / 2 : ℂ)) (Complex.ne_neg_natCast_of_re_pos (by norm_num)) n
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    pochhammer_three_halves_eq]
  field_simp [hn, hp, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Removable value at `x=1`, Rao–Lakshminarayanan (9.39). -/
theorem generalizedHypergeometric_half_repeated_one :
    generalizedHypergeometric {1, 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1 = Real.pi ^ 2 / 8 := by
  have h := generalizedHypergeometric_one_hasSum (a := {1, 1 / 2, 1 / 2})
    (by simp) three_halves_lower_regular
    (by norm_num [parameterExcess, Multiset.insert_eq_cons])
  have hhalf : (1 / 2 : ℂ) ∈ DLMF.Gamma.notNegNat :=
    Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have hψ := DLMF.Gamma.polygamma_eq_tsum (n := 1) Nat.one_pos hhalf
  rw [DLMF.Gamma.polygamma_one_div_two 1 Nat.one_pos] at hψ
  norm_num [riemannZeta_two] at hψ
  rw [← h.tsum_eq]
  have hterm (n : ℕ) : generalizedHypergeometricCoeff {1, 1 / 2, 1 / 2} {3 / 2, 3 / 2} n =
      (1 / 4 : ℂ) * ((1 / 2 : ℂ) + n) ^ (-2 : ℤ) := by
    rw [half_repeated_coeff, pochhammer_nat_one,
      div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul, zpow_neg, zpow_ofNat,
      show (2 * (n : ℂ) + 1) = 2 * (1 / 2 + n) by ring, mul_pow, one_div, mul_inv]
    norm_num
  simp_rw [hterm, tsum_mul_left, zpow_neg, zpow_ofNat]
  linear_combination -hψ / 4

/-- Removable value at `x=3/2`, Rao–Lakshminarayanan (9.40). -/
theorem generalizedHypergeometric_half_repeated_three_halves :
    generalizedHypergeometric {3 / 2, 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1 = Real.pi / 2 := by
  have h := generalizedHypergeometric_one_hasSum (a := {3 / 2, 1 / 2, 1 / 2})
    (by simp) three_halves_lower_regular
    (by norm_num [parameterExcess, Multiset.insert_eq_cons])
  have hvalue := gauss_summation (a := 1 / 2) (b := 1 / 2) (c := 3 / 2)
    (Complex.ne_neg_natCast_of_re_pos (by norm_num)) (by norm_num)
  rw [ordinaryHypergeometric_one_eq_tsum] at hvalue
  rw [← h.tsum_eq]
  have hc (n : ℕ) : generalizedHypergeometricCoeff {3 / 2, 1 / 2, 1 / 2} {3 / 2, 3 / 2} n =
      gaussHypergeometricCoeff (1 / 2) (1 / 2) (3 / 2) n := by
    have hne := pochhammer_ne_zero_of_not_neg_nat (a := (3 / 2 : ℂ))
      (Complex.ne_neg_natCast_of_re_pos (by norm_num)) n
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      gaussHypergeometricCoeff]
    field_simp [hne]
  simp_rw [hc]
  rw [hvalue, show (3 / 2 : ℂ) - 1 / 2 - 1 / 2 = 1 / 2 by norm_num,
    show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num, Gamma_one,
    show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), Gamma_one_half_eq]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_assoc, ← Complex.cpow_add _ _ hπ]
  norm_num
  ring

/-- Terminating odd harmonic evaluation, Rao–Lakshminarayanan (9.39)–(9.40). -/
theorem generalizedHypergeometric_half_repeated_neg_nat (k : ℕ) :
    generalizedHypergeometricTruncated k {-(k : ℂ), 1 / 2, 1 / 2} {3 / 2, 3 / 2} 1 =
      Real.sqrt Real.pi * Gamma (k + 1) / (2 * Gamma (k + 3 / 2)) *
        ∑ j ∈ Icc 1 (k + 1), (2 * (j : ℂ) - 1)⁻¹ := by
  have hreg : ∀ j : ℕ, (3 / 2 + (k : ℂ)) ≠ -(j : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by norm_num [add_re]; positivity)
  have hreg' : ∀ j : ℕ, (1 + (k : ℂ)) ≠ -(j : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by simp [add_re]; positivity)
  rw [← generalizedHypergeometric_eq_finite three_halves_lower_regular (by simp),
    generalizedHypergeometric_half_repeated_digamma (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by simpa only [sub_neg_eq_add] using hreg') (by simpa only [sub_neg_eq_add] using hreg)]
  rw [sub_neg_eq_add, sub_neg_eq_add, show (1 + k : ℂ) = k + 1 by ring]
  have hD := digamma_apply_add_nat (s := (1 / 2 : ℂ))
    (Complex.ne_neg_natCast_of_re_pos (by norm_num)) (k + 1)
  rw [show (1 / 2 + ((k + 1 : ℕ) : ℂ)) = 3 / 2 + k by push_cast; ring] at hD
  rw [hD, add_sub_cancel_left, add_comm (3 / 2 : ℂ)]
  have hsum : (∑ j ∈ range (k + 1), ((1 / 2 : ℂ) + j)⁻¹) =
      2 * ∑ j ∈ Icc 1 (k + 1), (2 * (j : ℂ) - 1)⁻¹ := by
    rw [mul_sum]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      push_cast
      rw [show (2 * ((j : ℂ) + 1) - 1) = 2 * (1 / 2 + j) by ring, mul_inv]
      ring
  rw [hsum]
  ring

end DLMF.Hypergeometric
