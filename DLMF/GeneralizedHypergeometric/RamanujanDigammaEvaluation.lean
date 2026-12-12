/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.Polygamma
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.UnitParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.TerminatingSummations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Repeated-parameter unit series and the digamma function

Finite rising-factorial partial fractions reduce the shifted lower parameter
to Gauss sums and one differentiated Gauss sum. The Γ recurrence and
analytic continuation in the remaining upper parameter extend the formula to
the full convergence half-plane. Rao–Lakshminarayanan (9.29)–(9.32).
-/

public noncomputable section
open Complex Filter Finset Set
open scoped Nat Topology Real

namespace DLMF.Hypergeometric.RamanujanDigammaEvaluation

/-- The factor left by adjacent upper and lower parameters. -/
private theorem pochhammer_div_one_add {a : ℂ} (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) (n : ℕ) :
    pochhammer a n / pochhammer (a + 1) n = a / (a + n) := by
  have hp := pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat ha 1) n
  have hn : a + n ≠ 0 := by
    simpa only [Nat.cast_zero, neg_zero] using not_neg_nat_add_nat ha n 0
  apply (div_eq_div_iff (by simpa only [Nat.cast_one] using hp) hn).2
  rw [← pochhammer_succ, pochhammer_succ_left]

/-- Gauss summation gives the beta quotient as a sum of reciprocals. -/
private theorem hasSum_beta_reciprocal {x a : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) :
    HasSum (fun n : ℕ => pochhammer x n / (n.factorial : ℂ) / (a + n))
      (Gamma a * Gamma (1 - x) * (Gamma (a + 1 - x))⁻¹) := by
  have h₁ : 0 < (a + 1 - x - a).re := by simp only [sub_re, add_re, one_re]; linarith
  have hreg : ∀ k : ℕ, a + 1 ≠ -k := by
    simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
  have ha₀ : a ≠ 0 := by simpa only [Nat.cast_zero, neg_zero] using ha 0
  have hs : Summable (gaussHypergeometricCoeff x a (a + 1)) := by
    simpa using (summable_gaussHypergeometricCoeff_mul_pow_of_norm_eq_one (a := x) (b := a)
      (c := a + 1) (z := 1) (by simp) h₁)
  have h := hs.hasSum.div_const a
  rw [← ordinaryHypergeometric_one_eq_tsum, gauss_summation hreg h₁,
    show a + 1 - x - a = 1 - x by ring, add_sub_cancel_left, Gamma_one, mul_one,
    Gamma_add_one _ ha₀] at h
  have heq : a * Gamma a * Gamma (1 - x) / Gamma (a + 1 - x) / a =
      Gamma a * Gamma (1 - x) * (Gamma (a + 1 - x))⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = a * a⁻¹ * (Gamma a * Gamma (1 - x) * (Gamma (a + 1 - x))⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ ha₀, one_mul]
  rw [heq] at h
  apply h.congr_fun
  intro n
  have hc : gaussHypergeometricCoeff x a (a + 1) n =
      pochhammer x n / (n.factorial : ℂ) * (pochhammer a n / pochhammer (a + 1) n) := by
    rw [gaussHypergeometricCoeff]
    ring
  rw [hc, pochhammer_div_one_add ha, div_eq_mul_inv, div_eq_mul_inv]
  field_simp [ha₀]

/-- The first difference of two beta quotients evaluates the paired `₃F₂` series. -/
private theorem paired_threeF2_eq_beta_slope {x a b : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) (hb : ∀ j : ℕ, b ≠ -(j : ℂ)) (hab : b ≠ a) :
    generalizedHypergeometric {x, a, b} {a + 1, b + 1} 1 =
      -(a * b) * slope (fun u => Gamma u * Gamma (1 - x) * (Gamma (u + 1 - x))⁻¹) a b := by
  have hreg : LowerParametersRegular {a + 1, b + 1} := by
    intro d hd
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
    · simpa only [Nat.cast_one] using not_neg_nat_add_nat hb 1
  have h₃ := generalizedHypergeometric_one_hasSum (a := {x, a, b}) (by simp) hreg
    (by simp [parameterExcess, Multiset.insert_eq_cons, add_re, sub_re]; linarith)
  have hΔ := ((hasSum_beta_reciprocal hx ha).sub (hasSum_beta_reciprocal hx hb)).mul_left (a * b)
  have hterms (n : ℕ) : (b - a) * generalizedHypergeometricCoeff {x, a, b} {a + 1, b + 1} n =
      (a * b) * (pochhammer x n / (n.factorial : ℂ) / (a + n) -
        pochhammer x n / (n.factorial : ℂ) / (b + n)) := by
    have hc : generalizedHypergeometricCoeff {x, a, b} {a + 1, b + 1} n =
        pochhammer x n / (n.factorial : ℂ) * (pochhammer a n / pochhammer (a + 1) n) *
          (pochhammer b n / pochhammer (b + 1) n) := by
      simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      ring
    have hne {u : ℂ} (hu : ∀ j : ℕ, u ≠ -(j : ℂ)) : (u + n) ≠ 0 := by
      simpa only [Nat.cast_zero, neg_zero] using not_neg_nat_add_nat hu n 0
    rw [hc, pochhammer_div_one_add ha, pochhammer_div_one_add hb]
    field_simp [hne ha, hne hb]
    ring
  have hval := ((h₃.mul_left (b - a)).congr_fun fun n => (hterms n).symm).unique hΔ
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr hab]
  linear_combination hval

/-- The coalescing beta divided difference evaluates the repeated unit series. -/
theorem repeated_digamma_core {x a : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) :
    generalizedHypergeometric {x, a, a} {a + 1, a + 1} 1 =
      a ^ 2 * (Gamma a * Gamma (1 - x) *
        (-DLMF.Gamma.recipGammaDeriv 1 (a + 1 - x) -
          (Gamma (a + 1 - x))⁻¹ * digamma a)) := by
  let F (u : ℂ) := generalizedHypergeometric {x, a, u} {a + 1, u + 1} 1
  let B (u : ℂ) := Gamma u * Gamma (1 - x) * (Gamma (u + 1 - x))⁻¹
  have hP : ![x, a, a, a + 1, a + 1] ∈ UnitParameterSeries.convergenceRegion := by
    rw [UnitParameterSeries.convergenceRegion_def]
    change LowerParametersRegular {a + 1, a + 1} ∧ 0 < (a + 1 + (a + 1) - x - a - a).re
    refine ⟨?_, by simp only [add_re, sub_re, one_re]; linarith⟩
    intro u hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hu
    rw [hu]
    simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
  have hF : ContinuousAt F a := by
    have hP' : Continuous (fun u : ℂ => ![x, a, u, a + 1, u + 1]) := by
      apply continuous_pi
      intro i
      fin_cases i <;> dsimp <;> fun_prop
    exact (UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hP).continuousAt.comp
      (f := fun u : ℂ => ![x, a, u, a + 1, u + 1]) (hP'.continuousAt (x := a))
  have haΓ := Gamma_ne_zero ha
  have hda : deriv Gamma a = Gamma a * digamma a := by
    rw [digamma_def, logDeriv_apply]
    field_simp [haΓ]
  have hB : HasDerivAt B (Gamma a * digamma a * Gamma (1 - x) * (Gamma (a + 1 - x))⁻¹ +
      Gamma a * Gamma (1 - x) * DLMF.Gamma.recipGammaDeriv 1 (a + 1 - x)) a := by
    have h1 := (differentiableAt_Gamma a ha).hasDerivAt
    have h2 := (DLMF.Gamma.hasDerivAt_recip_Gamma' (a + 1 - x)).comp a
      (((hasDerivAt_id a).add_const 1).sub_const x)
    have h := (h1.mul_const (Gamma (1 - x))).fun_mul h2
    simpa only [B, Function.comp_def, id_eq, mul_one, hda, add_comm] using h
  have hlim := ((continuousAt_id.const_mul (-a)).tendsto.mono_left nhdsWithin_le_nhds).mul
    hB.tendsto_slope
  have he : (fun b => -a * b * slope B a b) =ᶠ[𝓝[≠] a] F := by
    have hreg : ∀ᶠ b : ℂ in 𝓝[≠] a, b ∈ DLMF.Gamma.notNegNat :=
      nhdsWithin_le_nhds (DLMF.Gamma.isOpen_not_neg_nat.mem_nhds ha)
    filter_upwards [hreg, self_mem_nhdsWithin] with b hb hne
    simpa only [F, B, neg_mul] using (paired_threeF2_eq_beta_slope hx ha hb hne).symm
  have hid := tendsto_nhds_unique (hlim.congr' he) (hF.tendsto.mono_left nhdsWithin_le_nhds)
  dsimp only [F, id_eq] at hid
  linear_combination -hid

/-- Signed binomial coefficient expressed by a negative rising factorial. -/
private def negBinomial (N k : ℕ) : ℂ := pochhammer (-(N : ℂ)) k / (k.factorial : ℂ)

/-- Separate the zeroth term from the positive indices. -/
private theorem sum_range_eq_add_Icc (N : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range (N + 1), f k) = f 0 + ∑ k ∈ Icc 1 N, f k := by
  have he : range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, sum_insert (by simp)]

/-- Evaluate the signed binomial sum with a linear denominator. -/
private theorem sum_negBinomial_div (N : ℕ) {s : ℂ} (hs : ∀ j : ℕ, s ≠ -(j : ℂ)) :
    (∑ k ∈ range (N + 1), negBinomial N k / (s + k)) =
      (N.factorial : ℂ) / pochhammer s (N + 1) := by
  have hsp : ∀ j : ℕ, s + 1 ≠ -(j : ℂ) := by
    simpa only [Nat.cast_one] using not_neg_nat_add_nat hs 1
  have hp (k : ℕ) : pochhammer (s + 1) k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hsp k
  have h0 : s ≠ 0 := by simpa only [Nat.cast_zero, neg_zero] using hs 0
  have h := sum_pochhammer_mul_neg_nat_div N s (s + 1) (fun k _ => hp k)
  rw [add_sub_cancel_left, pochhammer_nat_one] at h
  have hterms (k : ℕ) :
      pochhammer s k * pochhammer (-(N : ℂ)) k /
        (pochhammer (s + 1) k * (k.factorial : ℂ)) =
        s * (negBinomial N k / (s + k)) := by
    rw [show pochhammer s k * pochhammer (-(N : ℂ)) k /
        (pochhammer (s + 1) k * (k.factorial : ℂ)) =
        (pochhammer s k / pochhammer (s + 1) k) * negBinomial N k by unfold negBinomial; ring]
    rw [pochhammer_div_one_add hs]
    ring
  simp only [hterms, ← mul_sum] at h
  apply mul_left_cancel₀ h0
  rw [h, pochhammer_succ_left]
  field_simp [h0, hp N]

/-- Express the derivative of gamma using digamma. -/
private theorem hasDerivAt_Gamma_digamma {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    HasDerivAt Gamma (Gamma s * digamma s) s := by
  refine (differentiableAt_Gamma s hs).hasDerivAt.congr_deriv ?_
  rw [digamma_def, logDeriv_apply]
  field_simp [Gamma_ne_zero hs]

/-- Signed binomial quotient sum at natural arguments. -/
private theorem sum_negBinomial_div_nat (N : ℕ) :
    (∑ k ∈ Icc 1 N, negBinomial N k / (k : ℂ)) =
      -digamma (N + 1) - Real.eulerMascheroniConstant := by
  let L (s : ℂ) := (N.factorial : ℂ) * (Gamma (s + 1) / Gamma (s + 1 + N))
  let F (s : ℂ) := ∑ k ∈ Icc 1 N, negBinomial N k / (s + k)
  have h₁ : ∀ k : ℕ, (1 : ℂ) ≠ -(k : ℂ) :=
    Complex.ne_neg_natCast_of_re_pos (by norm_num)
  have hN := not_neg_nat_add_nat h₁ N
  have hΓN : Gamma (1 + (N : ℂ)) = (N.factorial : ℂ) := by
    rw [add_comm, Gamma_nat_eq_factorial]
  have hL : HasDerivAt L (digamma 1 - digamma (1 + N)) 0 := by
    have hG₁ : HasDerivAt Gamma (Gamma 1 * digamma 1) ((fun s : ℂ => s + 1) 0) := by
      simpa only [zero_add] using hasDerivAt_Gamma_digamma h₁
    have hGN : HasDerivAt Gamma (Gamma (1 + N) * digamma (1 + N))
        ((fun s : ℂ => s + 1 + N) 0) := by
      simpa only [zero_add] using hasDerivAt_Gamma_digamma hN
    have h₁' : HasDerivAt (fun s : ℂ => Gamma (s + 1)) (digamma 1) 0 := by
      simpa only [Function.comp_def, Gamma_one, one_mul, mul_one] using
        hG₁.comp (h := fun s : ℂ => s + 1) 0 ((hasDerivAt_id (0 : ℂ)).add_const 1)
    have hN' : HasDerivAt (fun s : ℂ => Gamma (s + 1 + N))
        (Gamma (1 + N) * digamma (1 + N)) 0 := by
      simpa only [Function.comp_def, mul_one] using hGN.comp (h := fun s : ℂ => s + 1 + N) 0
        (((hasDerivAt_id (0 : ℂ)).add_const 1).add_const (N : ℂ))
    have hg₀ : Gamma ((fun s : ℂ => s + 1 + N) 0) ≠ 0 := by
      simpa only [zero_add] using Gamma_ne_zero hN
    have h := (h₁'.div hN' hg₀).const_mul (N.factorial : ℂ)
    simp only [zero_add, Gamma_one, hΓN, one_mul] at h
    convert h using 1
    have hn : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    field_simp [hn]
  have hF : DifferentiableAt ℂ F 0 := by
    unfold F
    apply DifferentiableAt.fun_sum
    intro k hk
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact (differentiableAt_const (c := negBinomial N k)).div
      (differentiableAt_id.add_const (k : ℂ)) (by simpa using hk')
  have hR : HasDerivAt (fun s : ℂ => 1 + s * F s) (F 0) 0 := by
    simpa only [id_eq, zero_mul, one_mul, add_zero, zero_add] using
      ((hasDerivAt_id (0 : ℂ)).fun_mul hF.hasDerivAt).const_add 1
  have hEq : L =ᶠ[𝓝 (0 : ℂ)] (fun s => 1 + s * F s) := by
    have hE : ∀ᶠ s : ℂ in 𝓝 0, ∀ k : ℕ, s + 1 ≠ -(k : ℂ) := by
      have hC : ContinuousAt (fun s : ℂ => s + 1) 0 := by fun_prop
      have hnear : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), z ∈ {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} :=
        DLMF.Gamma.isOpen_not_neg_nat.mem_nhds h₁
      exact hC.eventually (by simpa only [zero_add] using hnear)
    filter_upwards [hE] with s hsp
    by_cases hz : s = 0
    · simp [hz, L, hΓN, Nat.cast_ne_zero.mpr N.factorial_ne_zero]
    have hs (k : ℕ) : s ≠ -(k : ℂ) := by
      cases k with
      | zero => simpa only [Nat.cast_zero, neg_zero] using hz
      | succ k =>
        intro h
        apply hsp k
        push_cast at h ⊢
        linear_combination h
    have h := sum_negBinomial_div N hs
    rw [sum_range_eq_add_Icc, show negBinomial N 0 = 1 by simp [negBinomial, pochhammer_zero],
      Nat.cast_zero, add_zero, pochhammer_succ_left] at h
    have hG := Gamma_add_nat_div_Gamma_eq (n := N) (s + 1) hsp
    change Gamma (s + 1 + N) / Gamma (s + 1) = pochhammer (s + 1) N at hG
    have hP := pochhammer_ne_zero_of_not_neg_nat hsp N
    unfold L
    rw [show Gamma (s + 1) / Gamma (s + 1 + N) = (pochhammer (s + 1) N)⁻¹ by
      rw [← hG, inv_div]]
    change 1 / s + F s = _ at h
    field_simp [hz, hP] at h ⊢
    linear_combination -h
  have h := (hL.congr_of_eventuallyEq hEq.symm).unique hR
  simp only [Complex.digamma_one, F, zero_add, add_comm (1 : ℂ) (N : ℂ)] at h
  linear_combination -h

/-- Gamma quotient for the beta factor with parameters a and 1 − x. -/
private def betaQuot (x a : ℂ) : ℂ := Gamma a * Gamma (1 - x) * (Gamma (a + 1 - x))⁻¹

/-- Reciprocal gamma expression from differentiating the beta factor. -/
private def betaDerivFactor (x a : ℂ) : ℂ :=
  -DLMF.Gamma.recipGammaDeriv 1 (a + 1 - x) - (Gamma (a + 1 - x))⁻¹ * digamma a

/-- Beta series with squared reciprocal denominators. -/
private theorem hasSum_beta_reciprocal_sq {x a : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) :
    HasSum (fun n : ℕ => pochhammer x n / (n.factorial : ℂ) / (a + n) ^ 2)
      (Gamma a * Gamma (1 - x) * betaDerivFactor x a) := by
  have ha₁ : ∀ j : ℕ, a + 1 ≠ -(j : ℂ) := by
    simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
  have hreg : LowerParametersRegular {a + 1, a + 1} := by
    intro b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hb
    simpa only [hb] using ha₁
  have h := generalizedHypergeometric_one_hasSum (a := {x, a, a}) (by simp) hreg <| by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, add_re, sub_re, one_re]
    linarith only [hx]
  rw [repeated_digamma_core hx ha] at h
  have ha₀ : a ≠ 0 := by simpa only [Nat.cast_zero, neg_zero] using ha 0
  have h' := h.div_const (a ^ 2)
  rw [mul_comm (a ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ ha₀)] at h'
  refine h'.congr_fun fun n => ?_
  have hcoeff : generalizedHypergeometricCoeff {x, a, a} {a + 1, a + 1} n =
      pochhammer x n / (n.factorial : ℂ) * (pochhammer a n / pochhammer (a + 1) n) ^ 2 := by
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [hcoeff, pochhammer_div_one_add ha, div_pow]
  field_simp [ha₀]

/-- Beta series with paired reciprocal denominators. -/
private theorem hasSum_beta_reciprocal_pair {x a : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ => pochhammer x n / (n.factorial : ℂ) / ((a + n) * (a + n + k)))
      ((betaQuot x a - betaQuot x (a + k)) / (k : ℂ)) := by
  have h := ((hasSum_beta_reciprocal hx ha).sub
    (hasSum_beta_reciprocal hx (not_neg_nat_add_nat ha k))).div_const (k : ℂ)
  refine h.congr_fun fun n => ?_
  have hn : a + n ≠ 0 := by
    simpa only [Nat.cast_zero, neg_zero] using not_neg_nat_add_nat ha n 0
  have hnk : a + n + k ≠ 0 := by
    simpa only [Nat.cast_zero, neg_zero] using
      not_neg_nat_add_nat (not_neg_nat_add_nat ha n) k 0
  rw [show (a + (k : ℂ) + n) = a + n + k by ring]
  field_simp [hn, hnk, Nat.cast_ne_zero.mpr hk]
  ring

/-- Digamma correction for the repeated parameter identity. -/
private def repeatedDigammaFactor (N : ℕ) (a x : ℂ) : ℂ :=
  betaDerivFactor x a - (Gamma (a + 1 - x))⁻¹ *
    (digamma (N + 1) + Real.eulerMascheroniConstant) -
      ∑ k ∈ Icc 1 N, negBinomial N k / (k : ℂ) * pochhammer a k * (Gamma (a + 1 - x + k))⁻¹

/-- Expand the repeated parameter coefficient as a finite sum. -/
private theorem repeatedCoeff_eq_sum (N n : ℕ) {a x : ℂ}
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) :
    generalizedHypergeometricCoeff {a, a, x} {a + 1, a + N + 1} n =
      (a * pochhammer a (N + 1) / (N.factorial : ℂ)) *
        ∑ k ∈ range (N + 1), negBinomial N k *
          (pochhammer x n / (n.factorial : ℂ) / ((a + n) * (a + n + k))) := by
  have h := sum_negBinomial_div N (not_neg_nat_add_nat ha n)
  have he (k : ℕ) : negBinomial N k *
        (pochhammer x n / (n.factorial : ℂ) / ((a + n) * (a + n + k))) =
        (pochhammer x n / (n.factorial : ℂ) / (a + n)) * (negBinomial N k / (a + n + k)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp only [he, ← mul_sum, h]
  have hP : pochhammer a (N + 1) * pochhammer (a + (N + 1 : ℕ)) n =
      pochhammer a n * pochhammer (a + n) (N + 1) := by
    rw [← pochhammer_add, ← pochhammer_add, Nat.add_comm]
  have hPn : pochhammer (a + N + 1) n ≠ 0 := by
    simpa only [Nat.cast_succ, add_assoc] using
      pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat ha (N + 1)) n
  have hratio : pochhammer a n / pochhammer (a + N + 1) n =
      pochhammer a (N + 1) / pochhammer (a + n) (N + 1) := by
    rw [div_eq_div_iff hPn (pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat ha n) _)]
    simpa only [Nat.cast_succ, add_assoc, mul_comm] using hP.symm
  have hc : generalizedHypergeometricCoeff {a, a, x} {a + 1, a + N + 1} n =
      (pochhammer a n / pochhammer (a + 1) n) *
        (pochhammer a n / pochhammer (a + N + 1) n) * (pochhammer x n / (n.factorial : ℂ)) := by
    simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  rw [hc, pochhammer_div_one_add ha, hratio]
  field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero]

/-- Differentiate the gamma shift using digamma. -/
private theorem gamma_shift_digamma {a : ℂ} (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) (n : ℕ) :
    Gamma (a + n) = pochhammer a n * Gamma a :=
  (div_eq_iff (Gamma_ne_zero ha)).mp (Gamma_add_nat_div_Gamma_eq a ha)

/-- Repeated parameter identity on the initial domain. -/
private theorem repeated_digamma_small (N : ℕ) {a x : ℂ} (hx : x.re < 1)
    (ha : ∀ j : ℕ, a ≠ -(j : ℂ)) :
    generalizedHypergeometric {a, a, x} {a + 1, a + N + 1} 1 =
      (a * Gamma (a + N + 1) / (N.factorial : ℂ)) * Gamma (1 - x) *
        repeatedDigammaFactor N a x := by
  let Q : ℂ := Gamma a * Gamma (1 - x) * betaDerivFactor x a
  let R (k : ℕ) : ℂ :=
    if k = 0 then Q else negBinomial N k * ((betaQuot x a - betaQuot x (a + k)) / (k : ℂ))
  have hs (k : ℕ) : HasSum (fun n : ℕ => negBinomial N k *
      (pochhammer x n / (n.factorial : ℂ) / ((a + n) * (a + n + k)))) (R k) := by
    by_cases hk : k = 0
    · subst k
      simpa only [Q, R, ite_eq_left rfl, negBinomial, pochhammer_zero, Nat.factorial_zero,
        Nat.cast_zero, Nat.cast_one, div_one, one_mul, add_zero, pow_two] using
        hasSum_beta_reciprocal_sq hx ha
    · simpa only [R, ite_eq_right hk] using (hasSum_beta_reciprocal_pair hx ha hk).mul_left
        (negBinomial N k)
  have hreg : LowerParametersRegular {a + 1, a + N + 1} := by
    intro b hb
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
    · simpa only [Nat.cast_succ, add_assoc] using not_neg_nat_add_nat ha (N + 1)
  have hf := generalizedHypergeometric_one_hasSum (a := {a, a, x}) (by simp) hreg <| by
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, add_re, sub_re, one_re, natCast_re]
    linarith only [hx, Nat.cast_nonneg (α := ℝ) N]
  have hS := (hasSum_sum (s := range (N + 1)) fun k _ => hs k).mul_left
    (a * pochhammer a (N + 1) / (N.factorial : ℂ))
  have hval := hf.unique (hS.congr_fun fun n => repeatedCoeff_eq_sum N n ha)
  rw [hval, sum_range_eq_add_Icc]
  have h₀ : R 0 = Q := by simp [R]
  have hR (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      R k = Gamma a * Gamma (1 - x) *
        ((Gamma (a + 1 - x))⁻¹ * (negBinomial N k / (k : ℂ)) -
          negBinomial N k / (k : ℂ) * pochhammer a k * (Gamma (a + 1 - x + k))⁻¹) := by
    have hk' : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    dsimp only [R]
    rw [ite_eq_right hk', betaQuot, betaQuot, gamma_shift_digamma ha,
      show a + (k : ℂ) + 1 - x = a + 1 - x + k by ring]
    ring
  rw [h₀, sum_congr rfl hR, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_negBinomial_div_nat]
  rw [show a + (N : ℂ) + 1 = a + ((N + 1 : ℕ) : ℂ) by push_cast; ring, gamma_shift_digamma ha]
  unfold Q repeatedDigammaFactor
  ring

/-- Analyticity of the repeated parameter correction. -/
private theorem analyticAt_repeatedDigammaFactor (N : ℕ) (a x : ℂ) :
    AnalyticAt ℂ (fun u => repeatedDigammaFactor N a u) x := by
  have hlin (c : ℂ) : AnalyticAt ℂ (fun u : ℂ => c - u) x :=
    analyticAt_const.sub analyticAt_id
  have hInv (c : ℂ) : Differentiable ℂ (fun u : ℂ => (Gamma (c - u))⁻¹) := by
    have h : Differentiable ℂ (fun u : ℂ => c - u) := by fun_prop
    exact differentiable_one_div_Gamma.comp h
  have hfin : Differentiable ℂ (fun u : ℂ => ∑ k ∈ Finset.Icc 1 N,
      negBinomial N k / (k : ℂ) * pochhammer a k * (Gamma (a + 1 - u + k))⁻¹) := by
    apply Differentiable.fun_sum
    intro k _
    simp only [show ∀ u : ℂ, a + 1 - u + k = a + 1 + k - u from fun u => by ring]
    exact (hInv (a + 1 + k)).const_mul _
  have hderiv := ((DLMF.Gamma.differentiable_recipGammaDeriv 1).analyticAt (a + 1 - x)).comp
    (hlin (a + 1))
  have h0 := (hInv (a + 1)).analyticAt x
  unfold repeatedDigammaFactor betaDerivFactor
  have hψ : AnalyticAt ℂ (fun _ : ℂ => digamma a) x := analyticAt_const
  have hH : AnalyticAt ℂ (fun _ : ℂ => digamma (N + 1) + Real.eulerMascheroniConstant) x :=
    analyticAt_const
  exact ((hderiv.neg.sub (h0.mul hψ)).sub (h0.mul hH)).sub (hfin.analyticAt x)

/-- Simplify the reciprocal gamma correction in terms of digamma. -/
private theorem repeated_digamma_factor_eq (N : ℕ) {a x : ℂ}
    (hy : ∀ j : ℕ, a + 1 - x ≠ -(j : ℂ)) :
    repeatedDigammaFactor N a x = (Gamma (a + 1 - x))⁻¹ *
      (digamma (a + 1 - x) - digamma a - digamma (N + 1) - Real.eulerMascheroniConstant -
        ∑ k ∈ Icc 1 N, pochhammer a k * pochhammer (-(N : ℂ)) k /
          (k * k.factorial * pochhammer (a + 1 - x) k)) := by
  have hQ (k : ℕ) : (Gamma (a + 1 - x + k))⁻¹ =
      (Gamma (a + 1 - x))⁻¹ / pochhammer (a + 1 - x) k := by
    apply (eq_div_iff (pochhammer_ne_zero_of_not_neg_nat hy k)).2
    rw [mul_comm, DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat]
  have hsum : (∑ k ∈ Icc 1 N, negBinomial N k / (k : ℂ) * pochhammer a k *
      (Gamma (a + 1 - x + k))⁻¹) =
      (Gamma (a + 1 - x))⁻¹ * ∑ k ∈ Icc 1 N, pochhammer a k * pochhammer (-(N : ℂ)) k /
        (k * k.factorial * pochhammer (a + 1 - x) k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hQ, negBinomial, div_eq_mul_inv, mul_inv]
    ring
  unfold repeatedDigammaFactor betaDerivFactor
  rw [hsum, DLMF.Gamma.recipGammaDeriv_one_eq hy]
  ring

/-- Continue the repeated parameter identity beyond the initial domain. -/
private theorem repeated_digamma_extended (N : ℕ) {a x : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hx : x.re < N + 2)
    (hxΓ : ∀ k : ℕ, 1 - x ≠ -k) :
    generalizedHypergeometric {a, a, x} {a + 1, a + N + 1} 1 =
      (a * Gamma (a + N + 1) / (N.factorial : ℂ)) * Gamma (1 - x) *
        repeatedDigammaFactor N a x := by
  let S : Set ℂ := {u | u.re < (N : ℝ) + 2}
  let C : ℂ := a * Gamma (a + N + 1) / (N.factorial : ℂ)
  let F (u : ℂ) := pochhammer (1 - u) (N + 1) *
    generalizedHypergeometric {a, a, u} {a + 1, a + N + 1} 1
  let G (u : ℂ) := C * Gamma (1 - u + ((N + 1 : ℕ) : ℂ)) * repeatedDigammaFactor N a u
  have hF : AnalyticOnNhd ℂ F S := by
    intro u hu
    let P (v : ℂ) : Fin 5 → ℂ := ![a, a, v, a + 1, a + N + 1]
    have hP : AnalyticAt ℂ P u := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i <;> dsimp only [P] <;> first | exact analyticAt_id | exact analyticAt_const
    have hr : P u ∈ UnitParameterSeries.convergenceRegion := by
      rw [UnitParameterSeries.convergenceRegion_def]
      change LowerParametersRegular {a + 1, a + N + 1} ∧
        0 < (a + 1 + (a + N + 1) - a - a - u).re
      constructor
      · intro b hb
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · simpa only [Nat.cast_one] using not_neg_nat_add_nat ha 1
        · simpa only [Nat.cast_succ, add_assoc] using not_neg_nat_add_nat ha (N + 1)
      · have hu' : u.re < (N : ℝ) + 2 := hu
        simp only [sub_re, add_re, one_re, natCast_re]
        linarith only [hu']
    have hpoly : AnalyticAt ℂ (fun z : ℂ => pochhammer z (N + 1)) (1 - u) :=
      (Polynomial.differentiable (ascPochhammer ℂ (N + 1))).analyticAt _
    have hlin : AnalyticAt ℂ (fun z : ℂ => 1 - z) u :=
      analyticAt_const.sub analyticAt_id
    exact (hpoly.comp hlin).mul
      ((UnitParameterSeries.analyticOnNhd_generalizedHypergeometric_one _ hr).comp hP)
  have hG : AnalyticOnNhd ℂ G S := by
    intro u hu
    have hu' : u.re < (N : ℝ) + 2 := hu
    have hreg : 0 < (1 - u + ((N + 1 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_succ, add_re, sub_re, one_re, natCast_re]
      linarith only [hu']
    have hΓ := Complex.analyticAt_Gamma (Complex.ne_neg_natCast_of_re_pos hreg)
    have hlin : AnalyticAt ℂ (fun z : ℂ => 1 - z + ((N + 1 : ℕ) : ℂ)) u :=
      (analyticAt_const.sub analyticAt_id).add analyticAt_const
    have hΓ' := hΓ.comp (f := fun z : ℂ => 1 - z + ((N + 1 : ℕ) : ℂ)) (x := u) hlin
    have hC : AnalyticAt ℂ (fun _ : ℂ => C) u := analyticAt_const
    exact (hC.mul hΓ').mul (analyticAt_repeatedDigammaFactor N a u)
  have hnear : F =ᶠ[𝓝 (0 : ℂ)] G := by
    have ho : IsOpen {v : ℂ | v.re < 1} := isOpen_lt continuous_re continuous_const
    filter_upwards [ho.mem_nhds (by norm_num : (0 : ℂ) ∈ {v : ℂ | v.re < 1})] with u hu
    have hu' : u.re < 1 := hu
    have huΓ : ∀ j : ℕ, 1 - u ≠ -(j : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by simp only [sub_re, one_re]; linarith only [hu'])
    dsimp only [F, G, C]
    rw [repeated_digamma_small N hu' ha, gamma_shift_digamma huΓ]
    ring
  have hpre : IsPreconnected S :=
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  have h0 : (0 : ℂ) ∈ S := by
    change (0 : ℂ).re < (N : ℝ) + 2
    rw [zero_re]
    positivity
  have he := hF.eqOn_of_preconnected_of_eventuallyEq hG hpre h0 hnear hx
  dsimp only [F, G] at he
  rw [gamma_shift_digamma hxΓ] at he
  apply mul_left_cancel₀ (pochhammer_ne_zero_of_not_neg_nat hxΓ (N + 1))
  linear_combination he

/-- The repeated-parameter unit evaluation with an integral lower-parameter shift. -/
theorem evaluation (N : ℕ) (a x : ℂ)
    (ha : ∀ k : ℕ, a ≠ -k) (hx : x.re < N + 2)
    (hxΓ : ∀ k : ℕ, 1 - x ≠ -k)
    (hax : ∀ k : ℕ, a - x + 1 ≠ -k) :
    generalizedHypergeometric {a, a, x} {a + 1, a + N + 1} 1 =
      a * Gamma (a + N + 1) * Gamma (1 - x) /
        (N.factorial * Gamma (a - x + 1)) *
        (digamma (a - x + 1) - digamma a - digamma (N + 1) -
          Real.eulerMascheroniConstant -
          ∑ k ∈ Icc 1 N, pochhammer a k * pochhammer (-(N : ℂ)) k /
            (k * k.factorial * pochhammer (a - x + 1) k)) := by
  have hy : ∀ k : ℕ, a + 1 - x ≠ -(k : ℂ) := by
    simpa only [show a + 1 - x = a - x + 1 by ring] using hax
  rw [repeated_digamma_extended N ha hx hxΓ, repeated_digamma_factor_eq N hy,
    show a + 1 - x = a - x + 1 by ring]
  ring

end DLMF.Hypergeometric.RamanujanDigammaEvaluation
