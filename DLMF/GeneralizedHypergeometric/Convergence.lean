/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import Mathlib.Analysis.Complex.AbelLimit
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.PSeries

/-!
# Convergence and analyticity of `ₚF_q`

Entire and unit-disk cases of `ₚF_q` and analyticity of the principal branch.

## Main results

* `analyticOnNhd_generalizedHypergeometric`, `hasSum_generalizedHypergeometric`: for `p ≤ q` the
  series converges everywhere and defines an entire function.
* `exists_polynomial_generalizedHypergeometric_eq_eval`: terminating series are polynomials.
* `generalizedHypergeometric_radius_one`: the radius is `1` for `p = q + 1`.
* `generalizedHypergeometric_unit_absolute_iff`, `generalizedHypergeometric_unit_diverges`:
  absolute convergence and divergence on the unit circle.
* `generalizedHypergeometric_one_hasSum`: convergence at `z = 1`.
* `generalizedHypergeometric_principal_analytic`: analyticity on the cut plane.

-/

public section
open Complex Filter Set Finset
open scoped Topology Real ENNReal
noncomputable section
namespace DLMF.Hypergeometric

/-- For `p ≤ q` the full ordinary principal function is entire, for all lower parameters (at
non-regular ones Lean's division by zero applies). -/
theorem analyticOnNhd_generalizedHypergeometric {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    AnalyticOnNhd ℂ (generalizedHypergeometric a b) univ := by
  have hne : a.card ≠ b.card + 1 := by omega
  unfold generalizedHypergeometric regularizedGeneralizedHypergeometric
  simp only [ite_eq_right hne]
  exact analyticOnNhd_const.mul (Complex.analyticOnNhd_regularizedHGFun_of_card_le h)

/-- The entire case has an absolutely convergent series for every finite z. -/
theorem hasSum_generalizedHypergeometric {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (hb : LowerParametersRegular b) (z : ℂ) :
    HasSum (fun n : ℕ => generalizedHypergeometricCoeff a b n * z ^ n)
        (generalizedHypergeometric a b z) := by
  have hne : a.card ≠ b.card + 1 := by omega
  have hs : HasSum (fun n => Complex.regularizedHGFunCoeff a b n * z ^ n)
      (Complex.regularizedHGFun a b z) := by
    simpa [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      (Complex.regularizedHGFunSeries a b).hasSum (x := z)
        (by simp [Complex.radius_regularizedHGFunSeries_eq_top h])
  unfold generalizedHypergeometric regularizedGeneralizedHypergeometric
  simp only [ite_eq_right hne]
  refine (hs.mul_left (gammaProduct b)).congr_fun fun n => ?_
  rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hb]
  ring

/-- Any nonpositive integer upper parameter gives a polynomial for every p,q. -/
theorem exists_polynomial_generalizedHypergeometric_eq_eval {a b : Multiset ℂ}
    (hb : LowerParametersRegular b) (ha : IsTerminating a) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, generalizedHypergeometric a b z = P.eval z := by
  obtain ⟨x, hx, m, rfl⟩ := ha
  refine ⟨∑ n ∈ range (m + 1), Polynomial.monomial n (generalizedHypergeometricCoeff a b n), ?_⟩
  intro z
  rw [generalizedHypergeometric_eq_finite hb hx]
  simp [generalizedHypergeometricTruncated, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- The nonterminating p=q+1 series has exactly radius one. -/
theorem generalizedHypergeometric_radius_one {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (ha : ¬IsTerminating a) :
    (FormalMultilinearSeries.ofScalars ℂ (generalizedHypergeometricCoeff a b)).radius = 1 := by
  rw [generalizedScalarSeries_eq_gamma_smul hb,
    FormalMultilinearSeries.radius_smul_eq _ (gammaProduct_ne_zero hb)]
  apply Complex.radius_regularizedHGFunSeries_eq_one h
  intro x hx n hxn
  exact ha ⟨x, hx, n, hxn⟩

/-- Gauss asymptotics of one rising factorial: `(s)ₙ n^(1-s)/n! → 1/Γ(s)`. -/
lemma tendsto_pochhammer_mul_cpow_div_factorial {s : ℂ} (hs : ∀ k : ℕ, s ≠ -k) :
    Tendsto (fun n : ℕ => pochhammer s n * (n : ℂ) ^ (1 - s) / (n.factorial : ℂ)) atTop
      (𝓝 (Gamma s)⁻¹) := by
  have hlim : Tendsto (fun n : ℕ => 1 + s / (n : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat s).const_add 1
  have ht := (hlim.mul (GammaSeq_tendsto_Gamma s)).inv₀ (by simpa using Gamma_ne_zero hs)
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsn : s + (n : ℂ) ≠ 0 := by simpa only [ne_eq, eq_neg_iff_add_eq_zero] using hs n
  have hp : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  rw [GammaSeq_eq_pochhammer, cpow_sub _ _ hn0, cpow_one]
  have := pochhammer_ne_zero_of_not_neg_nat hs n
  have := (Nat.cast_ne_zero (R := ℂ)).mpr n.factorial_ne_zero
  field_simp
  rw [add_comm (n : ℂ) s, div_self hsn]

/-- Gauss asymptotics of a multiset rising-factorial product. -/
private lemma tendsto_pochhammerProduct_mul_cpow_div_factorial_pow (a : Multiset ℂ)
    (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) :
    Tendsto (fun n : ℕ => pochhammerProduct a n * (n : ℂ) ^ (a.map (fun x => 1 - x)).sum /
      (n.factorial : ℂ) ^ a.card) atTop (𝓝 (a.map fun x => (Gamma x)⁻¹).prod) := by
  induction a using Multiset.induction_on with
  | empty => simp [pochhammerProduct]
  | @cons x a ih =>
    have hx := tendsto_pochhammer_mul_cpow_div_factorial (ha x (Multiset.mem_cons_self x a))
    have ih' := ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply (hx.mul ih').congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [pochhammerProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, cpow_add _ _ hn0, pow_succ]
    ring

/-- Sum of `1 - x` over a multiset. -/
private lemma multiset_sum_map_one_sub (a : Multiset ℂ) :
    (a.map (fun x => 1 - x)).sum = a.card - a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons x a ih => simp [Multiset.sum_cons, ih]; ring

/-- A product of reciprocal Gamma values at regular points is nonzero. -/
lemma prod_map_inv_Gamma_ne_zero {a : Multiset ℂ} (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) :
    (a.map fun x => (Gamma x)⁻¹).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h0
  obtain ⟨x, hx, heq⟩ := Multiset.mem_map.mp h0
  exact inv_ne_zero (Gamma_ne_zero (ha x hx)) heq

/-- Balanced coefficients satisfy
`generalizedHypergeometricCoeff a b n · n^(γ+1) → Π Γ(a)⁻¹ / Π Γ(b)⁻¹`. -/
lemma tendsto_generalizedHypergeometricCoeff_mul_cpow {a b : Multiset ℂ}
    (h : a.card = b.card + 1)
    (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) (hb : LowerParametersRegular b) :
    Tendsto (fun n : ℕ => generalizedHypergeometricCoeff a b n *
        (n : ℂ) ^ (parameterExcess a b + 1)) atTop
      (𝓝 ((a.map fun x => (Gamma x)⁻¹).prod / (b.map fun x => (Gamma x)⁻¹).prod)) := by
  apply ((tendsto_pochhammerProduct_mul_cpow_div_factorial_pow a ha).div
      (tendsto_pochhammerProduct_mul_cpow_div_factorial_pow b hb)
    (prod_map_inv_Gamma_ne_zero hb)).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : parameterExcess a b + 1 = (a.map (fun x => 1 - x)).sum -
      (b.map (fun x => 1 - x)).sum := by
    rw [multiset_sum_map_one_sub, multiset_sum_map_one_sub, h, parameterExcess]; push_cast; ring
  rw [hexp, cpow_sub _ _ hn0, h, generalizedHypergeometricCoeff, Pi.div_apply]
  have := pochhammerProduct_ne_zero hb n
  have := (Nat.cast_ne_zero (R := ℂ)).mpr n.factorial_ne_zero
  have : (n : ℂ) ^ (b.map (fun x => 1 - x)).sum ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  field_simp
  ring

/-- Norm form: `‖generalizedHypergeometricCoeff a b n‖ · n^(Re γ + 1)` tends to a positive limit. -/
lemma exists_tendsto_norm_generalizedHypergeometricCoeff_mul_rpow {a b : Multiset ℂ}
    (h : a.card = b.card + 1)
    (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) (hb : LowerParametersRegular b) :
    ∃ L : ℝ, 0 < L ∧ Tendsto
        (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n‖ *
        (n : ℝ) ^ ((parameterExcess a b).re + 1))
      atTop (𝓝 L) := by
  refine ⟨_, norm_pos_iff.mpr (div_ne_zero (prod_map_inv_Gamma_ne_zero ha)
    (prod_map_inv_Gamma_ne_zero hb)),
        (tendsto_generalizedHypergeometricCoeff_mul_cpow h ha hb).norm.congr' ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- A nonterminating upper multiset has no nonpositive integer entry. -/
lemma ne_neg_nat_of_not_isTerminating {a : Multiset ℂ} (ha : ¬IsTerminating a) :
    ∀ x ∈ a, ∀ k : ℕ, x ≠ -k := fun x hx k hxk => ha ⟨x, hx, k, hxk⟩

/-- Balanced hypergeometric coefficients still tend to zero after multiplication by a
power `n^k` when the real excess exceeds `k - 1`. Terminating series need no excess bound. -/
theorem generalizedHypergeometricCoeff_mul_pow_tendsto_zero {a b : Multiset ℂ}
    (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (k : ℕ)
    (hγ : (k : ℝ) - 1 < (parameterExcess a b).re ∨ IsTerminating a) :
    Tendsto (fun n => generalizedHypergeometricCoeff a b n * (n : ℂ) ^ k) atTop (𝓝 0) := by
  by_cases ha : IsTerminating a
  · obtain ⟨x, hx, m, rfl⟩ := ha
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    unfold generalizedHypergeometricCoeff pochhammerProduct
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, hx, pochhammer_neg_nat_eq_zero hn⟩),
      zero_div, zero_mul]
  · obtain ⟨L, _, ht⟩ := exists_tendsto_norm_generalizedHypergeometricCoeff_mul_rpow h
      (ne_neg_nat_of_not_isTerminating ha) hb
    have he : 0 < (parameterExcess a b).re + 1 - (k : ℝ) := by
      have hγ := hγ.resolve_right ha
      linarith
    have hp := (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
    have hm := ht.mul hp
    rw [mul_zero] at hm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_natCast]
    rw [mul_assoc, ← Real.rpow_add hn']
    rw [show (parameterExcess a b).re + 1 + -((parameterExcess a b).re + 1 - (k : ℝ)) =
        (k : ℝ) by ring,
      Real.rpow_natCast]

/-- Coefficients of a balanced hypergeometric series tend to zero when the real excess
exceeds `-1`. Terminating upper parameters need no excess condition. -/
theorem generalizedHypergeometricCoeff_tendsto_zero {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b)
    (hγ : -1 < (parameterExcess a b).re ∨ IsTerminating a) :
    Tendsto (generalizedHypergeometricCoeff a b) atTop (𝓝 0) := by
  simpa only [pow_zero, mul_one] using
    generalizedHypergeometricCoeff_mul_pow_tendsto_zero h hb 0
        (by simpa only [Nat.cast_zero, zero_sub] using hγ)

/-- The balanced nonterminating coefficients are absolutely summable iff `Re γ > 0`. -/
private lemma summable_norm_generalizedHypergeometricCoeff_iff {a b : Multiset ℂ}
    (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (ha : ¬IsTerminating a) :
    Summable (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n‖) ↔ 0 <
        (parameterExcess a b).re := by
  obtain ⟨L, hL, hlim⟩ :=
      exists_tendsto_norm_generalizedHypergeometricCoeff_mul_rpow h
          (ne_neg_nat_of_not_isTerminating ha) hb
  set e := (parameterExcess a b).re + 1
  have heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n‖)
      (fun n : ℕ => L * (n : ℝ) ^ (-e)) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have := hlim.div_const L
    rw [div_self hL.ne'] at this
    apply this.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [Pi.div_apply, Real.rpow_neg hn'.le]
    have : (n : ℝ) ^ e ≠ 0 := (Real.rpow_pos_of_pos hn' e).ne'
    field_simp
  rw [heq.summable_iff_nat, summable_mul_left_iff hL.ne', Real.summable_nat_rpow]
  constructor <;> intro hh <;> linarith

/-- Convergence of natural partial sums forces the terms to tend to zero. -/
private lemma tendsto_generalizedHypergeometricCoeff_mul_pow_zero_of_converges
    {a b : Multiset ℂ} {z v : ℂ}
    (hv : HypergeometricSeriesConvergesTo a b z v) :
    Tendsto (fun n : ℕ => generalizedHypergeometricCoeff a b n * z ^ n) atTop (𝓝 0) := by
  have hS : Tendsto (fun N : ℕ => ∑ n ∈ range N, generalizedHypergeometricCoeff a b n * z ^ n)
      atTop (𝓝 v) := hv
  have hS' : Tendsto (fun N : ℕ => ∑ n ∈ range (N + 1),
      generalizedHypergeometricCoeff a b n * z ^ n)
      atTop (𝓝 v) := (tendsto_add_atTop_iff_nat 1).2 hS
  simpa only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hS'.sub hS

/-- At one the guarded principal value is always the totalized series value. -/
private lemma regularizedGeneralizedHypergeometric_one_eq_regularizedHGFun (a b : Multiset ℂ) :
    regularizedGeneralizedHypergeometric a b 1 = Complex.regularizedHGFun a b 1 := by
  classical
  unfold regularizedGeneralizedHypergeometric
  split_ifs with hc hF
  · exact (Classical.choice hF).one
  · rfl
  · rfl

/-- The principal branch is analytic on the plane cut from one to positive infinity. -/
theorem generalizedHypergeometric_principal_analytic {a b : Multiset ℂ} (h : a.card = b.card + 1) :
    AnalyticOnNhd ℂ (generalizedHypergeometric a b) cutPlane :=
  analyticOnNhd_const.mul (analyticOnNhd_regularizedGeneralizedHypergeometric h)

/-- Full criterion for absolute convergence on the unit circle in the nonterminating case. -/
theorem generalizedHypergeometric_unit_absolute_iff {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (ha : ¬IsTerminating a) {z : ℂ} (hz : ‖z‖ = 1) :
    HypergeometricSeriesAbsolutelyConverges a b z ↔ 0 < (parameterExcess a b).re := by
  unfold HypergeometricSeriesAbsolutelyConverges
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one]
  exact summable_norm_generalizedHypergeometricCoeff_iff h hb ha

/-- Terminating upper parameters give a finitely supported sequence of coefficients,
independently of lower-parameter regularity. -/
lemma generalizedHypergeometricCoeff_summable_of_terminates {a b : Multiset ℂ}
    (ha : IsTerminating a) :
    Summable (generalizedHypergeometricCoeff a b) := by
  obtain ⟨x, hx, m, rfl⟩ := ha
  apply summable_of_ne_finset_zero (s := range (m + 1))
  intro n hn
  have hmn : m < n := by simp only [Finset.mem_range, not_lt] at hn; omega
  unfold generalizedHypergeometricCoeff pochhammerProduct
  rw [Multiset.prod_eq_zero
      (Multiset.mem_map.mpr ⟨_, hx, pochhammer_neg_nat_eq_zero hmn⟩), zero_div]

/-- At unity, any summable ordinary coefficient sequence has the declared principal value
as its sum. This uses only the endpoint normalization, not existence of continuation. -/
lemma generalizedHypergeometric_one_hasSum_of_summable {a b : Multiset ℂ}
    (hb : LowerParametersRegular b)
    (hs : Summable (generalizedHypergeometricCoeff a b)) : HasSum
        (generalizedHypergeometricCoeff a b) (generalizedHypergeometric a b 1) := by
  convert hs.hasSum using 1
  rw [generalizedHypergeometric, regularizedGeneralizedHypergeometric_one_eq_regularizedHGFun,
      regularizedHGFun_eq_tsum', ← tsum_mul_left]
  congr 1
  funext n
  rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hb, one_pow, mul_one]

/-- Positive excess gives absolute convergence to the declared endpoint value. -/
theorem generalizedHypergeometric_one_hasSum {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (hγ : 0 < (parameterExcess a b).re) :
    HasSum (fun n : ℕ => generalizedHypergeometricCoeff a b n)
        (generalizedHypergeometric a b 1) := by
  have hs : Summable (fun n : ℕ => generalizedHypergeometricCoeff a b n) := by
    by_cases ha : IsTerminating a
    · exact generalizedHypergeometricCoeff_summable_of_terminates ha
    · exact Summable.of_norm ((summable_norm_generalizedHypergeometricCoeff_iff h hb ha).mpr hγ)
  exact generalizedHypergeometric_one_hasSum_of_summable hb hs

/-- At real excess at most minus one, no point of the unit circle converges in the nonterminating
case. -/
theorem generalizedHypergeometric_unit_diverges {a b : Multiset ℂ} (h : a.card = b.card + 1)
    (hb : LowerParametersRegular b) (ha : ¬IsTerminating a) {z : ℂ} (hz : ‖z‖ = 1)
    (hγ : (parameterExcess a b).re ≤ -1) : ¬∃ v : ℂ, HypergeometricSeriesConvergesTo a b z v := by
  rintro ⟨v, hv⟩
  obtain ⟨L, hL, hlim⟩ :=
      exists_tendsto_norm_generalizedHypergeometricCoeff_mul_rpow h
          (ne_neg_nat_of_not_isTerminating ha) hb
  have ht : Tendsto (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n‖) atTop (𝓝 0) := by
    simpa only [norm_mul, norm_pow, hz, one_pow, mul_one, norm_zero] using
      (tendsto_generalizedHypergeometricCoeff_mul_pow_zero_of_converges hv).norm
  have h0 : Tendsto (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n‖ *
      (n : ℝ) ^ ((parameterExcess a b).re + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    calc ‖generalizedHypergeometricCoeff a b n‖ * (n : ℝ) ^ ((parameterExcess a b).re + 1)
        ≤ ‖generalizedHypergeometricCoeff a b n‖ * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
      _ = _ := mul_one _
  exact hL.ne' (tendsto_nhds_unique hlim h0)

/- The next finite-product normalization follows the private ratio-test lemmas
in Mathlib's `RegularizedHypergeometric`, due to Moritz Doll.  Here it is
extended to the positive-degree case, where the coefficient ratio tends to infinity. -/

/-- `∏ (aᵢ + n) = n ^ card a * ∏ (aᵢ / n + 1)` for `n ≠ 0`. -/
private lemma gen_prod_shift (a : Multiset ℂ) {n : ℕ} (hn : n ≠ 0) :
    (a.map (· + (n : ℂ))).prod = n ^ a.card * (a.map (· / (n : ℂ) + 1)).prod := calc
  _ = (a.map (fun j ↦ n * (j / (n : ℂ) + 1))).prod := by
    congr; ext; field_simp
  _ = _ := by simp [Multiset.prod_map_mul]

/-- The shifted-product ratio `∏(aᵢ+n)/(∏(bⱼ+n)(n+1))` factored as a power of `n`
times normalized products. -/
lemma gen_prod_ratio (a b : Multiset ℂ) {n : ℕ} (hn : n ≠ 0) :
    (a.map (· + (n : ℂ))).prod / ((b.map (· + (n : ℂ))).prod * (n + 1)) =
      n ^ (a.card - (b.card : ℤ) - 1) * (a.map (· / (n : ℂ) + 1)).prod /
      ((b.map (· / (n : ℂ) + 1)).prod * (1 + (n : ℂ)⁻¹)) := by
  rw [gen_prod_shift a hn, gen_prod_shift b hn]
  field_simp
  congr 1
  calc
    _ = n * n ^ b.card * n ^ (a.card - b.card - (1 : ℤ)) *
        (a.map (fun x : ℂ ↦ (x + n) / n)).prod := by
      congr 1
      rw [← pow_succ', ← zpow_natCast, ← zpow_natCast, ← zpow_add' (by left; norm_cast)]
      grind
    _ = _ := by ring

/-- The normalized product `∏ (aᵢ / n + 1)` tends to `1` as `n → ∞`. -/
private lemma gen_prod_normalized_tendsto (a : Multiset ℂ) :
    Tendsto (fun n : ℕ ↦ (a.map (· / (n : ℂ) + 1)).prod) atTop (𝓝 1) := by
  suffices ∀ i ∈ a, Tendsto (fun n : ℕ ↦ (i / n + 1)) atTop (𝓝 ((fun _ : ℂ ↦ 1) i)) by
    simpa using tendsto_multiset_prod _ this
  intro i hi
  simpa using (tendsto_const_div_atTop_nhds_zero_nat i).add_const 1

/-- The ratio of normalized products appearing in `gen_prod_ratio` tends to `1`. -/
lemma gen_prod_normalized_ratio_tendsto (a b : Multiset ℂ) :
    Tendsto (fun n : ℕ ↦ (a.map (· / (n : ℂ) + 1)).prod /
      ((b.map (· / (n : ℂ) + 1)).prod * (1 + (n : ℂ)⁻¹))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have := (gen_prod_normalized_tendsto a).div
    ((gen_prod_normalized_tendsto b).mul (h.const_add 1)) (by simp)
  simp only [add_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true, div_self] at this
  apply this.congr
  simp

/-- Telescoping (hockey-stick) identity for partial sums of Pochhammer ratios. -/
private lemma sum_range_pochhammer_div_factorial (x : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), pochhammer x n / (n.factorial : ℂ) = pochhammer (x + 1) N /
        (N.factorial : ℂ) := by
  induction N with
  | zero => simp [pochhammer_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, pochhammer_succ_left, pochhammer_succ, Nat.factorial_succ]
    have := (Nat.cast_ne_zero (R := ℂ)).mpr N.factorial_ne_zero
    have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast N.succ_ne_zero
    push_cast
    field_simp
    ring

/-- The powers `N^(-γ)` with `γ ≠ 0` cannot converge to a nonzero limit. -/
private lemma not_tendsto_natCast_cpow_neg {γ : ℂ} (hγ : γ ≠ 0) {L : ℂ} (hL : L ≠ 0) :
    ¬Tendsto (fun N : ℕ => (N : ℂ) ^ (-γ)) atTop (𝓝 L) := by
  intro ht
  have hm : ∀ m : ℕ, 1 ≤ m → (m : ℂ) ^ (-γ) = 1 := by
    intro m hm1
    have hsub : Tendsto (fun N : ℕ => ((m * N : ℕ) : ℂ) ^ (-γ)) atTop (𝓝 L) :=
      ht.comp (tendsto_id.const_mul_atTop' (by omega : 0 < m))
    have h2 : Tendsto (fun N : ℕ => ((m * N : ℕ) : ℂ) ^ (-γ)) atTop
        (𝓝 ((m : ℂ) ^ (-γ) * L)) := by
      refine (ht.const_mul ((m : ℂ) ^ (-γ))).congr fun N => ?_
      push_cast; rw [natCast_mul_natCast_cpow]
    exact (mul_eq_right₀ hL).mp (tendsto_nhds_unique h2 hsub)
  have hlog := (Complex.continuous_ofReal.tendsto 0 |>.comp
      Real.tendsto_log_nat_add_one_sub_log).const_mul γ
  rw [Complex.ofReal_zero, mul_zero] at hlog
  have hev := (hlog.eventually (Metric.ball_mem_nhds 0 (by positivity : (0:ℝ) < 2 * π)))
  obtain ⟨M, hM⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have h1 := hm M hM.2
  have h2 := hm (M + 1) (by omega)
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hM1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : M + 1 ≠ 0)
  rw [cpow_def_of_ne_zero hM0] at h1
  rw [cpow_def_of_ne_zero hM1] at h2
  have h3 : Complex.exp (-(γ * ((Real.log (M + 1) - Real.log M : ℝ) : ℂ))) = 1 := by
    have : -(γ * ((Real.log (M + 1) - Real.log M : ℝ) : ℂ)) =
        Complex.log ((M + 1 : ℕ) : ℂ) * -γ - Complex.log (M : ℂ) * -γ := by
      rw [← natCast_log, ← natCast_log]; push_cast; ring
    rw [this, Complex.exp_sub, h1, h2, div_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h3
  have hball := hM.1
  simp only [Function.comp_apply] at hball
  rw [dist_zero_right, ← norm_neg, hk] at hball
  have hk0 : k = 0 := by
    by_contra hk0
    have : (2 * π : ℝ) ≤ ‖(k : ℂ) * (2 * π * I)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_pos]
    linarith
  rw [hk0, Int.cast_zero, zero_mul, neg_eq_zero, mul_eq_zero] at hk
  rcases hk with hk | hk
  · exact hγ hk
  · have hpos : Real.log M < Real.log (M + 1) :=
      Real.log_lt_log (by exact_mod_cast (by omega : 0 < M)) (by linarith)
    have : Real.log (M + 1) - Real.log M = 0 := by exact_mod_cast hk
    linarith

/-- The model series `∑ (-γ)_n/n!` diverges when `Re γ ≤ 0` and `γ ≠ 0`. -/
lemma not_tendsto_sum_pochhammer_neg_div_factorial {γ : ℂ} (hσ : γ.re ≤ 0) (hγ0 : γ ≠ 0) :
    ¬∃ L, Tendsto (fun N : ℕ => ∑ n ∈ range N, pochhammer (-γ) n / (n.factorial : ℂ))
        atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hL' := (tendsto_add_atTop_iff_nat 1).2 hL
  simp only [sum_range_pochhammer_div_factorial] at hL'
  set s := -γ + 1 with hs
  have hsp : ∀ k : ℕ, s ≠ -k := by
    intro k hk
    have := congrArg Complex.re hk
    simp [hs] at this
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hG := tendsto_pochhammer_mul_cpow_div_factorial hsp
  have hGne : (Gamma s)⁻¹ ≠ 0 := inv_ne_zero (Gamma_ne_zero hsp)
  have hq := hL'.div hG hGne
  have hpow : Tendsto (fun N : ℕ => (N : ℂ) ^ (-γ)) atTop (𝓝 (L / (Gamma s)⁻¹)) := by
    refine hq.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have h1s : 1 - s = γ := by rw [hs]; ring
    rw [h1s]
    have := pochhammer_ne_zero_of_not_neg_nat hsp N
    have := (Nat.cast_ne_zero (R := ℂ)).mpr N.factorial_ne_zero
    have hg : (N : ℂ) ^ γ ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN0)
    rw [cpow_neg, Pi.div_apply]
    field_simp
  have hnorm : 1 ≤ ‖L / (Gamma s)⁻¹‖ := by
    refine ge_of_tendsto hpow.norm ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [norm_natCast_cpow_of_pos (by omega)]
    exact Real.one_le_rpow (by exact_mod_cast hN) (by simp; linarith)
  exact not_tendsto_natCast_cpow_neg hγ0 (norm_pos_iff.mp (by linarith)) hpow

end DLMF.Hypergeometric
