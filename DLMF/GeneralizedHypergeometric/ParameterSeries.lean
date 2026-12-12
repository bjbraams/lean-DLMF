/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.Basic.GeneralizedEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Joint analyticity of the regularized series

The coefficient recurrence gives a geometric estimate for the terms, uniformly near
each parameter vector and argument in the absolute-convergence domain.
-/

public noncomputable section

open Complex Filter Finset Metric Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- Ordered upper and lower parameter vectors together with a complex argument. -/
private abbrev ParameterPoint (p q : ℕ) := ((Fin p → ℂ) × (Fin q → ℂ)) × ℂ

/-- A regularized power series term evaluated in all coordinates. -/
private def regularizedHGTerm {p q : ℕ} (n : ℕ) (X : ParameterPoint p q) : ℂ :=
  regularizedHGFunCoeff (parametersOfFin X.1.1) (parametersOfFin X.1.2) n * X.2 ^ n

/-- The product over a parameter multiset equals the product over its vector entries. -/
private theorem map_prod_parametersOfFin {G : Type*} [CommMonoid G] {p : ℕ}
    (a : Fin p → ℂ) (f : ℂ → G) :
    ((parametersOfFin a).map f).prod = ∏ i, f (a i) := by
  simp [parametersOfFin, List.map_ofFn, List.prod_ofFn]

/-- A finite product of differentiable factors is differentiable. -/
private theorem differentiable_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] (A : ι → E → ℂ) (hA : ∀ i, Differentiable ℂ (A i)) :
    Differentiable ℂ (fun x => ∏ i, A i x) := by
  classical
  have h (s : Finset ι) : Differentiable ℂ (fun x => ∏ i ∈ s, A i x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hA i).fun_mul ih
  exact h Finset.univ

/-- Regularized terms are differentiable jointly in the parameters and argument. -/
private theorem differentiable_regularizedHGTerm {p q : ℕ} (n : ℕ) :
    Differentiable ℂ (regularizedHGTerm (p := p) (q := q) n) := by
  have he (X : ParameterPoint p q) : regularizedHGTerm n X =
      (((∏ i, (ascPochhammer ℂ n).eval (X.1.1 i)) / (n.factorial : ℂ)) *
        (∏ j, (Gamma (X.1.2 j + n))⁻¹)) * X.2 ^ n := by
    simp only [regularizedHGTerm, regularizedHGFunCoeff, map_prod_parametersOfFin,
      div_eq_mul_inv, mul_inv_rev, Finset.prod_inv_distrib]
    ring
  change Differentiable ℂ (fun X : ParameterPoint p q => regularizedHGTerm n X)
  simp_rw [he]
  have ha (i : Fin p) : Differentiable ℂ
      (fun X : ParameterPoint p q => (ascPochhammer ℂ n).eval (X.1.1 i)) := by
    have hc : Differentiable ℂ (fun X : ParameterPoint p q => X.1.1 i) := by fun_prop
    exact (Polynomial.differentiable (ascPochhammer ℂ n)).comp hc
  have hb (j : Fin q) : Differentiable ℂ
      (fun X : ParameterPoint p q => (Gamma (X.1.2 j + n))⁻¹) := by
    have hc : Differentiable ℂ (fun X : ParameterPoint p q => X.1.2 j + (n : ℂ)) :=
      (show Differentiable ℂ (fun X : ParameterPoint p q => X.1.2 j) by fun_prop).add_const _
    exact differentiable_one_div_Gamma.comp hc
  have haProd : Differentiable ℂ (fun X : ParameterPoint p q =>
      ∏ i, (ascPochhammer ℂ n).eval (X.1.1 i)) :=
    differentiable_prod _ ha
  have hbProd : Differentiable ℂ (fun X : ParameterPoint p q =>
      ∏ j, (Gamma (X.1.2 j + n))⁻¹) :=
    differentiable_prod _ hb
  simp only [div_eq_mul_inv]
  exact ((haProd.mul_const _).fun_mul hbProd).fun_mul (differentiable_snd.pow n)

/-- A bound for the coefficient recurrence, uniform over bounded parameter vectors. -/
private theorem regularizedHGTerm_succ_le {p q : ℕ} (X : ParameterPoint p q)
    {K R : ℝ} (ha : ∀ i, ‖X.1.1 i‖ ≤ K) (hb : ∀ j, ‖X.1.2 j‖ ≤ K) (hz : ‖X.2‖ ≤ R)
    (n : ℕ) (hn : K < n) (hn₀ : 0 < (n : ℝ)) :
    ‖regularizedHGTerm (n + 1) X‖ ≤
      (R * ((n : ℝ) + K) ^ p / ((n : ℝ) * ((n : ℝ) - K) ^ q)) *
        ‖regularizedHGTerm n X‖ := by
  let z := X.2
  have h := regularizedHGFunCoeff_succ_mul (parametersOfFin X.1.1) (parametersOfFin X.1.2) n
  simp only [map_prod_parametersOfFin] at h
  have he : ((n : ℂ) + 1) * (∏ j : Fin q, (X.1.2 j + (n : ℂ))) * regularizedHGTerm (n + 1) X =
      z * (∏ i : Fin p, ((n : ℂ) + X.1.1 i)) * regularizedHGTerm n X := by
    simp only [regularizedHGTerm, z, pow_succ]
    linear_combination X.2 ^ (n + 1) * h
  have hnorm := congrArg norm he
  have hc : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  simp only [norm_mul, norm_prod, hc] at hnorm
  have hupper : (∏ i, ‖(n : ℂ) + X.1.1 i‖) ≤ ((n : ℝ) + K) ^ p := calc
    _ ≤ ∏ _i : Fin p, ((n : ℝ) + K) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      exact (norm_add_le _ _).trans
        (by rw [Complex.norm_natCast]; linarith [ha i])
    _ = _ := by simp
  have hlower : ((n : ℝ) - K) ^ q ≤ ∏ j, ‖X.1.2 j + (n : ℂ)‖ := calc
    _ = ∏ _j : Fin q, ((n : ℝ) - K) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hn.le)
      intro j _
      have hj := norm_sub_norm_le (n : ℂ) (-X.1.2 j)
      simp only [Complex.norm_natCast, norm_neg, sub_neg_eq_add] at hj
      exact (sub_le_sub_left (hb j) (n : ℝ)).trans (by simpa only [add_comm] using hj)
  have hden : 0 < (n : ℝ) * ((n : ℝ) - K) ^ q :=
    mul_pos hn₀ (pow_pos (sub_pos.mpr hn) _)
  have hleft : ((n : ℝ) * ((n : ℝ) - K) ^ q) * ‖regularizedHGTerm (n + 1) X‖ ≤
      ((n : ℝ) + 1) * (∏ j, ‖X.1.2 j + (n : ℂ)‖) * ‖regularizedHGTerm (n + 1) X‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (by linarith) hlower (by positivity) (by positivity)
  have hright : ‖z‖ * (∏ i, ‖(n : ℂ) + X.1.1 i‖) * ‖regularizedHGTerm n X‖ ≤
      (R * ((n : ℝ) + K) ^ p) * ‖regularizedHGTerm n X‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul hz hupper (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      ((norm_nonneg z).trans hz)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm _ ((n : ℝ) * ((n : ℝ) - K) ^ q)]
  exact hleft.trans (hnorm.trans_le hright)

/-- The majorizing coefficient ratio tends to the argument bound in the balanced case
and to zero in the entire case. -/
private theorem tendsto_regularizedHGTerm_ratio {p q : ℕ} (h : p ≤ q + 1) (R K : ℝ) :
    Tendsto (fun n : ℕ => R * ((n : ℝ) + K) ^ p / ((n : ℝ) * ((n : ℝ) - K) ^ q))
      atTop (𝓝 (if p = q + 1 then R else 0)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hq : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  have hplus : Tendsto (fun n : ℕ => 1 + K / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hminus : Tendsto (fun n : ℕ => 1 - K / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  let d := q + 1 - p
  have hd : p + d = q + 1 := Nat.add_sub_of_le h
  have hne : (1 : ℝ) ^ q ≠ 0 := by simp
  have ht := ((tendsto_const_nhds (x := R)).mul ((hplus.pow p).div (hminus.pow q) hne)).mul
    (hinv.pow d)
  have heq : R * ((1 : ℝ) ^ p / (1 : ℝ) ^ q) * (0 : ℝ) ^ d =
      if p = q + 1 then R else 0 := by
    by_cases hp : p = q + 1
    · simp [d, hp]
    · have hdp : d ≠ 0 := by omega
      simp [hp, zero_pow hdp]
  rw [heq] at ht
  apply ht.congr'
  have hev : ∀ᶠ n : ℕ in atTop, max 0 K < (n : ℝ) :=
    hnat.eventually (eventually_gt_atTop _)
  filter_upwards [hev] with n hn
  have hn₀ : (n : ℝ) ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hn).ne'
  have hK : 0 < (n : ℝ) - K := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hn)
  have h₁ : 1 + K / (n : ℝ) = ((n : ℝ) + K) / n := by field_simp [hn₀]
  have h₂ : 1 - K / (n : ℝ) = ((n : ℝ) - K) / n := by field_simp [hn₀]
  change R * ((1 + K / (n : ℝ)) ^ p / (1 - K / (n : ℝ)) ^ q) *
    ((n : ℝ)⁻¹) ^ d = _
  rw [h₁, h₂, div_pow, div_pow, inv_pow]
  have hp : (n : ℝ) ^ p * (n : ℝ) ^ d = (n : ℝ) ^ q * n := by
    rw [← pow_add, hd, pow_succ]
  calc
    _ = R * ((n : ℝ) + K) ^ p * (n : ℝ) ^ q /
        (((n : ℝ) - K) ^ q * ((n : ℝ) ^ p * (n : ℝ) ^ d)) := by
      field_simp [hn₀, hK.ne']
    _ = _ := by
      rw [hp]
      field_simp [hn₀, hK.ne']

/-- On its absolute-convergence domain, the regularized series is jointly analytic
in its upper and lower parameters and its argument. -/
theorem analyticAt_regularizedHGFun_joint {p q : ℕ} (h : p ≤ q + 1)
    (X : ((Fin p → ℂ) × (Fin q → ℂ)) × ℂ) (hz : p = q + 1 → ‖X.2‖ < 1) :
    AnalyticAt ℂ (fun Y : ((Fin p → ℂ) × (Fin q → ℂ)) × ℂ =>
      regularizedHGFun (parametersOfFin Y.1.1) (parametersOfFin Y.1.2) Y.2) X := by
  let R := if p = q + 1 then (‖X.2‖ + 1) / 2 else ‖X.2‖ + 1
  have hR : ‖X.2‖ < R := by
    dsimp only [R]
    split_ifs with hp
    · linarith [hz hp]
    · linarith
  have hR₁ : p = q + 1 → R < 1 := fun hp => by
    simp only [R, hp, ite_true]
    linarith [hz hp]
  let r := min 1 (R - ‖X.2‖)
  have hr : 0 < r := lt_min one_pos (sub_pos.mpr hR)
  let K := ‖X‖ + 1
  let L : ℝ := if p = q + 1 then R else 0
  have hL₀ : 0 ≤ L := by
    dsimp only [L]
    split_ifs
    · exact (norm_nonneg _).trans hR.le
    · exact le_rfl
  have hL₁ : L < 1 := by
    dsimp only [L]
    split_ifs with hp
    · exact hR₁ hp
    · exact zero_lt_one
  let rate : ℝ := (L + 1) / 2
  have hrate₀ : 0 ≤ rate := by dsimp only [rate]; linarith
  have hrate₁ : rate < 1 := by dsimp only [rate]; linarith
  have hLrate : L < rate := by dsimp only [rate]; linarith
  let b (n : ℕ) := R * ((n : ℝ) + K) ^ p / ((n : ℝ) * ((n : ℝ) - K) ^ q)
  have htrend : Tendsto b atTop (𝓝 L) := tendsto_regularizedHGTerm_ratio h R K
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((htrend.eventually (Iio_mem_nhds hLrate)).and
      (hnat.eventually (eventually_gt_atTop (max 0 K))))
  have hratio (Y : ParameterPoint p q) (hY : Y ∈ ball X r) (n : ℕ) (hn : N ≤ n) :
      ‖regularizedHGTerm (n + 1) Y‖ ≤ rate * ‖regularizedHGTerm n Y‖ := by
    have hYX := mem_ball_iff_norm.mp hY
    have hY₀ : ‖Y‖ ≤ K := by
      have h := norm_le_norm_sub_add Y X
      dsimp only [K]
      linarith [hYX, min_le_left 1 (R - ‖X.2‖)]
    have hbnd : ‖Y.2‖ ≤ R := by
      have h := norm_le_norm_sub_add Y.2 X.2
      have ht := norm_snd_le (Y - X)
      dsimp at ht
      linarith [hYX, min_le_right 1 (R - ‖X.2‖)]
    have hBn := hN n hn
    refine (regularizedHGTerm_succ_le Y (K := K) (R := R)
      (fun i => (norm_le_pi_norm Y.1.1 i).trans ((norm_fst_le Y.1).trans
        ((norm_fst_le Y).trans hY₀)))
      (fun j => (norm_le_pi_norm Y.1.2 j).trans ((norm_snd_le Y.1).trans
        ((norm_fst_le Y).trans hY₀))) hbnd n ?_ ?_).trans ?_
    · exact lt_of_le_of_lt (le_max_right _ _) hBn.2
    · exact lt_of_le_of_lt (le_max_left _ _) hBn.2
    · exact mul_le_mul_of_nonneg_right hBn.1.le (norm_nonneg _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall X r).exists_bound_of_continuousOn
    (differentiable_regularizedHGTerm (p := p) (q := q) N).continuous.continuousOn
  have hbound (k : ℕ) (Y : ParameterPoint p q) (hY : Y ∈ ball X r) :
      ‖regularizedHGTerm (N + k) Y‖ ≤ C * rate ^ k := by
    induction k with
    | zero => simpa using hC Y (ball_subset_closedBall hY)
    | succ k ih =>
      rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
      exact (hratio Y hY (N + k) (Nat.le_add_right _ _)).trans (by
        simpa only [mul_comm rate, mul_assoc] using mul_le_mul_of_nonneg_left ih hrate₀)
  have hsum : Summable (fun k : ℕ => C * rate ^ k) :=
    (summable_geometric_of_lt_one hrate₀ hrate₁).mul_left _
  have htail : DifferentiableOn ℂ (fun Y : ParameterPoint p q =>
      ∑' k : ℕ, regularizedHGTerm (N + k) Y) (ball X r) := by
    refine (tendstoUniformlyOn_tsum hsum hbound).differentiableOn ?_ isOpen_ball
    exact Eventually.of_forall fun s => DifferentiableOn.fun_sum fun j _ =>
      (differentiable_regularizedHGTerm (N + j)).differentiableOn
  have hfront : DifferentiableOn ℂ (fun Y : ParameterPoint p q =>
      ∑ k ∈ range N, regularizedHGTerm k Y) (ball X r) :=
    DifferentiableOn.fun_sum fun k _ => (differentiable_regularizedHGTerm k).differentiableOn
  apply ((hfront.add htail).analyticAt_of_finiteDimensional (ball_mem_nhds X hr)).congr
  filter_upwards [ball_mem_nhds X hr] with Y hY
  have hS : Summable (fun k : ℕ => regularizedHGTerm k Y) := by
    apply (summable_nat_add_iff N).mp
    exact Summable.of_norm_bounded hsum (fun k => by simpa only [add_comm] using hbound k Y hY)
  change (∑ k ∈ range N, regularizedHGTerm k Y) +
    (∑' k : ℕ, regularizedHGTerm (N + k) Y) = _
  rw [regularizedHGFun_eq_tsum']
  change _ = ∑' k : ℕ, regularizedHGTerm k Y
  simpa only [add_comm N] using hS.sum_add_tsum_nat_add N

end DLMF.Hypergeometric
