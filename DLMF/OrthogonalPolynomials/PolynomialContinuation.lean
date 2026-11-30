/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.OrthogonalPolynomials.Explicit
import DLMF.OrthogonalPolynomials.LaguerreSeries
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ChebyshevIdentities
import DLMF.OrthogonalPolynomials.Limits
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Hahn.CharlierAndConnections
import DLMF.Gamma.Asymptotics.Stirling
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# The Jacobi continuation bridge

The finite binomial formula of Andrews, Askey and Roy, *Special Functions*, §6.3
agrees with the hypergeometric definition on its regular parameter domain.

The endpoint values and reflection identity follow directly from the finite binomial sum,
including every exceptional complex parameter pair. Parameter analyticity of all variable
derivatives extends the classical derivative and recurrence formulas to those parameters;
the canceled finite Gauss sum supplies the continuation bridge.
-/

public section

namespace DLMF.OrthogonalPolynomials

open Filter Complex
open DLMF.Hypergeometric DLMF.Confluent DLMF.Bessel
open scoped Real Nat Topology

/-- The polynomially continued Jacobi polynomial agrees with its hypergeometric quotient
when the first parameter has real part greater than `-1`.
Andrews–Askey–Roy, *Special Functions*, §6.3. -/
theorem jacobiExtended_eq_jacobiPolynomialP {α β : ℂ} (hα : -1 < α.re)
    (n : ℕ) (x : ℂ) : jacobiExtended α β n x = jacobiPolynomialP α β n x :=
  (jacobi_binomial_sum hα n x).symm

/-- The endpoint value of the continued Jacobi polynomial, including negative integer
parameters. Andrews–Askey–Roy, *Special Functions*, §6.3; Kristensson, *Second Order Differential
Equations*, §5.8. -/
theorem jacobiExtended_one (α β : ℂ) (n : ℕ) :
    jacobiExtended α β n 1 = DLMF.Hypergeometric.pochhammer (α + 1) n / n.factorial := by
  rw [jacobiExtended, Finset.sum_eq_single n]
  · simp only [Nat.sub_self, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, sub_self, pow_zero, one_add_one_eq_two, mul_one]
    have hα : α + (n : ℂ) - n + 1 = α + 1 := by ring
    rw [hα]
    field_simp
  · intro k hk hkn
    have hkn' : n - k ≠ 0 := by simp only [Finset.mem_range] at hk; omega
    simp only [sub_self, zero_pow hkn', mul_zero, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- The negative endpoint value of the polynomial continuation. Andrews–Askey–Roy,
*Special Functions*, §6.3; Kristensson, §5.8. -/
theorem jacobiExtended_neg_one (α β : ℂ) (n : ℕ) :
    jacobiExtended α β n (-1) =
      (-1) ^ n * DLMF.Hypergeometric.pochhammer (β + 1) n / n.factorial := by
  rw [jacobiExtended, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      one_div, Nat.cast_zero, add_zero, pow_zero, mul_one]
    rw [show (-1 : ℂ) - 1 = -2 by ring, neg_pow]
    field_simp
  · intro k _ hk
    simp only [neg_add_cancel, zero_pow hk, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- Reflection interchanges the Jacobi parameters throughout their polynomial continuation.
Andrews–Askey–Roy, *Special Functions*, §6.3;
Kristensson, §5.8. -/
theorem jacobiExtended_neg (α β : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended α β n (-z) = (-1) ^ n * jacobiExtended β α n z := by
  rw [jacobiExtended, jacobiExtended, ← Finset.sum_range_reflect]
  rw [mul_left_comm ((-1 : ℂ) ^ n)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
  have hα : α + (n : ℂ) - (n - k : ℕ) + 1 = α + k + 1 := by
    rw [Nat.cast_sub hkn]
    ring
  have hβ : β + (n - k : ℕ) + 1 = β + n - k + 1 := by
    rw [Nat.cast_sub hkn]
    ring
  rw [hα, hβ]
  rw [show -z - 1 = -(z + 1) by ring, show -z + 1 = -(z - 1) by ring]
  rw [neg_pow (z + 1) k, neg_pow (z - 1) (n - k)]
  have hpow : (-1 : ℂ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow]
  ring

/-- Every variable derivative of a continued Jacobi polynomial is entire in its first parameter. -/
theorem differentiable_iteratedDeriv_jacobiExtended_left
    (β : ℂ) (n r : ℕ) (z : ℂ) :
    Differentiable ℂ fun α : ℂ => iteratedDeriv r (jacobiExtended α β n) z := by
  have he (α : ℂ) : iteratedDeriv r (jacobiExtended α β n) z =
      ((2 : ℂ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (pochhammer (α + n - k + 1) k / k.factorial) *
          (pochhammer (β + k + 1) (n - k) / (n - k).factorial) *
            iteratedDeriv r (fun t : ℂ => (t - 1) ^ (n - k) * (t + 1) ^ k) z := by
    have hfun : jacobiExtended α β n = fun t : ℂ =>
        ((2 : ℂ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          ((pochhammer (α + n - k + 1) k / k.factorial) *
            (pochhammer (β + k + 1) (n - k) / (n - k).factorial)) *
              ((t - 1) ^ (n - k) * (t + 1) ^ k) := by
      funext t
      simp only [jacobiExtended]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfun, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_sum (fun k _ => (contDiff_const.mul
      (((contDiff_id.sub contDiff_const).pow (n - k)).mul
        ((contDiff_id.add contDiff_const).pow k))).contDiffAt)]
    simp only [iteratedDeriv_const_mul_field]
  simp_rw [he]
  refine Differentiable.const_mul (Differentiable.fun_sum fun k _ => ?_) _
  refine ((Differentiable.div_const ?_ _).mul_const _).mul_const _
  exact (ascPochhammer ℂ k).differentiable.comp
    ((((differentiable_id.add_const _).sub_const _).add_const _))

/-- The Jacobi derivative identity holds at every complex parameter pair. -/
theorem deriv_jacobiExtended (α β : ℂ) (n : ℕ) (z : ℂ) :
    deriv (jacobiExtended α β (n + 1)) z =
      (n + α + β + 2) / 2 * jacobiExtended (α + 1) (β + 1) n z := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => deriv (jacobiExtended a β (n + 1)) z)
    (g := fun a : ℂ => (n + a + β + 2) / 2 * jacobiExtended (a + 1) (β + 1) n z)
    ?_ ?_ ?_ α
  · simpa only [iteratedDeriv_one] using
      differentiable_iteratedDeriv_jacobiExtended_left β (n + 1) 1 z
  · have h : Differentiable ℂ fun a : ℂ => jacobiExtended a (β + 1) n z := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left (β + 1) n 0 z
    fun_prop
  · intro a ha
    have he : jacobiExtended a β (n + 1) = jacobiPolynomialP a β (n + 1) :=
      funext (jacobiExtended_eq_jacobiPolynomialP ha (n + 1))
    have ha' : -1 < (a + 1).re := by simp only [add_re, one_re]; linarith
    rw [he, jacobiExtended_eq_jacobiPolynomialP ha']
    exact jacobi_derivative ha n z

/-- The canceled finite Gauss sum represents every continued Jacobi polynomial. -/
theorem jacobiExtended_eq_finite_sum (α β : ℂ) (n : ℕ) (x : ℂ) :
    jacobiExtended α β n x = ∑ k ∈ Finset.range (n + 1),
      pochhammer (n + α + β + 1) k * pochhammer (α + k + 1) (n - k) /
        ((k.factorial : ℂ) * (n - k).factorial) * ((x - 1) / 2) ^ k := by
  refine eq_of_differentiable_of_re_gt (f := fun a => jacobiExtended a β n x)
    (g := fun a => ∑ k ∈ Finset.range (n + 1),
      pochhammer (n + a + β + 1) k * pochhammer (a + k + 1) (n - k) /
        ((k.factorial : ℂ) * (n - k).factorial) * ((x - 1) / 2) ^ k) ?_ ?_ ?_ α
  · simpa only [iteratedDeriv_zero] using
      differentiable_iteratedDeriv_jacobiExtended_left β n 0 x
  · refine Differentiable.fun_sum fun k _ => ?_
    have h₁ : Differentiable ℂ fun a : ℂ => pochhammer (n + a + β + 1) k :=
      (ascPochhammer ℂ k).differentiable.comp
        (((differentiable_const _).add differentiable_id).add_const _ |>.add_const _)
    have h₂ : Differentiable ℂ fun a : ℂ => pochhammer (a + k + 1) (n - k) :=
      (ascPochhammer ℂ (n - k)).differentiable.comp
        ((differentiable_id.add_const _).add_const _)
    exact ((h₁.mul h₂).div_const _).mul_const _
  · intro a ha
    rw [jacobiExtended_eq_jacobiPolynomialP ha, jacobi_finite_sum ha]

/-- The highest derivative records `n!` times the leading coefficient of the polynomial
continuation, including its degree-degenerate parameters. Andrews–Askey–Roy,
*Special Functions*, §6.3; Kristensson, §5.8. -/
theorem iteratedDeriv_jacobiExtended_self (α β : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (jacobiExtended α β n) z =
      DLMF.Hypergeometric.pochhammer ((n : ℂ) + α + β + 1) n / (2 : ℂ) ^ n := by
  induction n generalizing α β with
  | zero => simp only [iteratedDeriv_zero, jacobiExtended_zero, pochhammer_zero,
      pow_zero, div_one]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (jacobiExtended α β (n + 1)) = fun t =>
        (n + α + β + 2) / 2 * jacobiExtended (α + 1) (β + 1) n t :=
      funext (deriv_jacobiExtended α β n)
    rw [he, iteratedDeriv_const_mul_field, ih, pochhammer_succ_left]
    have hα : (n : ℂ) + (α + 1) + (β + 1) + 1 = (n + 1 : ℕ) + α + β + 1 + 1 := by
      push_cast
      ring
    rw [hα]
    push_cast
    rw [pow_succ]
    ring

/-- The denominator-cleared Jacobi recurrence holds at every complex parameter pair.
Andrews–Askey–Roy, *Special Functions*, §6.3;
Kristensson, §5.8. Consecutive indices start at one in the central term. -/
theorem jacobiExtended_recurrence (α β : ℂ) (n : ℕ) (z : ℂ) :
    2 * (n + 2 : ℂ) * (n + α + β + 2) * (2 * n + α + β + 2) *
        jacobiExtended α β (n + 2) z =
      (2 * n + α + β + 3) *
        ((2 * n + α + β + 2) * (2 * n + α + β + 4) * z + α ^ 2 - β ^ 2) *
          jacobiExtended α β (n + 1) z -
        2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4) *
          jacobiExtended α β n z := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => 2 * (n + 2 : ℂ) * (n + a + β + 2) *
      (2 * n + a + β + 2) * jacobiExtended a β (n + 2) z)
    (g := fun a : ℂ => (2 * n + a + β + 3) *
      ((2 * n + a + β + 2) * (2 * n + a + β + 4) * z + a ^ 2 - β ^ 2) *
        jacobiExtended a β (n + 1) z -
      2 * (n + a + 1) * (n + β + 1) * (2 * n + a + β + 4) *
        jacobiExtended a β n z) ?_ ?_ ?_ α
  · have h : Differentiable ℂ fun a : ℂ => jacobiExtended a β (n + 2) z := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left β (n + 2) 0 z
    have hc : Differentiable ℂ fun a : ℂ =>
        2 * (n + 2 : ℂ) * (n + a + β + 2) * (2 * n + a + β + 2) := by fun_prop
    exact hc.mul h
  · have h₀ : Differentiable ℂ fun a : ℂ => jacobiExtended a β n z := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left β n 0 z
    have h₁ : Differentiable ℂ fun a : ℂ => jacobiExtended a β (n + 1) z := by
      simpa only [iteratedDeriv_zero] using
        differentiable_iteratedDeriv_jacobiExtended_left β (n + 1) 0 z
    have hc₁ : Differentiable ℂ fun a : ℂ => (2 * n + a + β + 3) *
        ((2 * n + a + β + 2) * (2 * n + a + β + 4) * z + a ^ 2 - β ^ 2) := by
      fun_prop
    have hc₀ : Differentiable ℂ fun a : ℂ =>
        2 * (n + a + 1) * (n + β + 1) * (2 * n + a + β + 4) := by fun_prop
    exact (hc₁.mul h₁).sub (hc₀.mul h₀)
  · intro a ha
    simp only [jacobiExtended_eq_jacobiPolynomialP ha]
    exact jacobi_recurrence ha n z

namespace JacobiBesselLimit

/-- The finite Jacobi polynomial formula in reciprocal-Gamma normalization, including
exceptional first parameters when the prefactor Gamma value is nonzero. -/
theorem jacobiExtended_eq_Gamma_mul_scaled_series (α β : ℂ) {n : ℕ} (hn : 0 < n)
    (hG : Gamma ((n : ℂ) + α + 1) ≠ 0) (w : ℂ) :
    jacobiExtended α β n (1 - 2 * w / (n : ℂ) ^ 2) =
      Gamma ((n : ℂ) + α + 1) / n.factorial *
        ∑' k : ℕ, (pochhammer (-(n : ℂ)) k / (n : ℂ) ^ k) *
          (pochhammer ((n : ℂ) + (α + β + 1)) k / (n : ℂ) ^ k) *
          w ^ k * regularizedHGFunCoeff ∅ {α + 1} k := by
  have hinv (z : ℂ) (m : ℕ) : (Gamma z)⁻¹ = pochhammer z m * (Gamma (z + m))⁻¹ := by
    induction m with
    | zero => simp only [pochhammer_zero, one_mul, Nat.cast_zero, add_zero]
    | succ m ih =>
      calc
        (Gamma z)⁻¹ = pochhammer z m * (Gamma (z + m))⁻¹ := ih
        _ = pochhammer z m * ((z + m) * (Gamma (z + m + 1))⁻¹) := by
          rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + m)]
        _ = pochhammer z (m + 1) * (Gamma (z + (m + 1 : ℕ)))⁻¹ := by
          rw [pochhammer_succ]
          push_cast
          ring_nf
  have hpoch (k : ℕ) (hk : k ≤ n) :
      pochhammer (α + k + 1) (n - k) =
        Gamma ((n : ℂ) + α + 1) * (Gamma (α + k + 1))⁻¹ := by
    have hs := hinv (α + k + 1) (n - k)
    rw [show α + k + 1 + (n - k : ℕ) = (n : ℂ) + α + 1 by
      rw [Nat.cast_sub hk]; ring] at hs
    calc
      _ = Gamma ((n : ℂ) + α + 1) *
          (pochhammer (α + k + 1) (n - k) * (Gamma ((n : ℂ) + α + 1))⁻¹) := by
        field_simp [hG]
      _ = _ := by rw [← hs]
  have hdesc (k : ℕ) (hk : k ≤ n) :
      (n.descFactorial k : ℂ) = n.factorial / (n - k).factorial := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))).mpr
    have he : n.descFactorial k * (n - k).factorial = n.factorial := by
      rw [Nat.mul_comm]
      exact Nat.factorial_mul_descFactorial hk
    exact_mod_cast he
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => by
    rw [pochhammer_neg_nat_eq_zero (by simp only [Finset.mem_range, not_lt] at hk; omega)]
    simp), jacobiExtended_eq_finite_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  rw [regularizedHGFunCoeff_empty,
    show (α + 1) + k = α + k + 1 by ring,
    show ((n : ℂ) + α + β + 1) = n + (α + β + 1) by ring,
    show ((1 - 2 * w / (n : ℂ) ^ 2) - 1) / 2 = -w / (n : ℂ) ^ 2 by ring,
    hpoch k hkn, pochhammer_neg_coe_nat, hdesc k hkn, div_pow, neg_pow,
    show ((n : ℂ) ^ 2) ^ k = ((n : ℂ) ^ k) ^ 2 by ring]
  simp only [one_div, mul_inv_rev]
  generalize (Gamma (α + k + 1))⁻¹ = g
  generalize Gamma ((n : ℂ) + α + 1) = G at hG ⊢
  generalize pochhammer ((n : ℂ) + (α + β + 1)) k = A
  field_simp [hnC, hG, Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]

/-- Joint endpoint scaling for the continued Jacobi polynomials at arbitrary real first
parameter; the regularized Bessel function includes all pole parameters. -/
theorem tendsto_scaled_jacobiExtended (α : ℝ) (β w : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (Real.rpow (p.1 : ℝ) (-α) : ℂ) *
      jacobiExtended α β p.1 (1 - 2 * p.2 / (p.1 : ℂ) ^ 2))
      ((atTop : Filter ℕ) ×ˢ 𝓝 w)
      (𝓝 (regularizedHGFun ∅ {(α : ℂ) + 1} (-w))) := by
  have hn : Tendsto (fun p : ℕ × ℂ => p.1) ((atTop : Filter ℕ) ×ˢ 𝓝 w) atTop := tendsto_fst
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hR := ((DLMF.Gamma.Gamma_ratio_power (a := (α : ℂ) + 1) (b := 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).comp hn
  have hS := tendsto_scaled_series ((α : ℂ) + β + 1) ((α : ℂ) + 1) w
  have h := hR.mul hS
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ)),
    hnat.eventually (eventually_gt_atTop (-α - 1))] with p hn hnα
  dsimp only [Function.comp_def] at hnα
  have hnR : (0 : ℝ) < p.1 := by exact_mod_cast hn
  have hp : (Real.rpow (p.1 : ℝ) (-α) : ℂ) = (p.1 : ℂ) ^ (-(α : ℂ)) := by
    rw [Real.rpow_eq_pow, ofReal_cpow hnR.le, ofReal_neg, ofReal_natCast]
  have hG : Gamma ((p.1 : ℂ) + α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re, ofReal_re, one_re]
    linarith)
  rw [jacobiExtended_eq_Gamma_mul_scaled_series _ _ hn hG p.2]
  simp only [Function.comp_def, ofReal_natCast]
  rw [show (α : ℂ) + 1 - 1 = α by ring, Gamma_nat_eq_factorial, hp, cpow_neg,
    show (p.1 : ℂ) + ((α : ℂ) + 1) = p.1 + α + 1 by ring]
  ring

end JacobiBesselLimit

set_option maxHeartbeats 800000 in
/-- Mehler–Heine uniformly on every compact complex set, including exceptional Jacobi
parameters and the zero Bessel argument. Andrews–Askey–Roy, *Special Functions*,
Theorem 4.11.6, p. 220. The regularized `₀F₁` is the
entire normalized Bessel function, so no quotient at zero or pole parameter is totalized. -/
theorem jacobiExtended_mehler_heine_uniform_cos (α β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) => (Real.rpow (n : ℝ) (-α) : ℂ) *
        jacobiExtended α β n (Complex.cos (z / n)))
      (fun z => Complex.regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let L : Filter (ℕ × ℂ) := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hn : Tendsto (fun p : ℕ × ℂ => p.1) L atTop := tendsto_fst
  have hz : Tendsto (fun p : ℕ × ℂ => p.2) L (𝓝 z) := tendsto_snd
  have hinv : Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ)⁻¹) L (𝓝 0) := by
    have h := ((tendsto_const_div_ofReal_atTop (1 : ℂ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp hn
    simpa only [Function.comp_def, ofReal_natCast, one_div] using h
  have hsmall : Tendsto (fun p : ℕ × ℂ => p.2 / (2 * (p.1 : ℂ))) L (𝓝 0) := by
    have h := (hz.div_const (2 : ℂ)).mul hinv
    simp only [mul_zero] at h
    apply h.congr'
    apply Filter.Eventually.of_forall
    intro p
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hds : ContinuousAt (dslope Complex.sin 0) 0 :=
    continuousAt_dslope_same.mpr (Complex.hasDerivAt_sin 0).differentiableAt
  have hs : Tendsto (fun p : ℕ × ℂ => dslope Complex.sin 0 (p.2 / (2 * (p.1 : ℂ))))
      L (𝓝 1) := by
    simpa only [Function.comp_def, dslope_same, Complex.deriv_sin, cos_zero] using
      hds.tendsto.comp hsmall
  have hlim : Tendsto (fun p : ℕ × ℂ =>
      (p.2 / 2 * dslope Complex.sin 0 (p.2 / (2 * (p.1 : ℂ)))) ^ 2)
      L (𝓝 (z ^ 2 / 4)) := by
    simpa only [mul_one, div_pow, show (2 : ℂ) ^ 2 = 4 by norm_num] using
      ((hz.div_const (2 : ℂ)).mul hs).pow 2
  have harg (n : ℕ) (hn : 0 < n) (w : ℂ) :
      (n : ℂ) ^ 2 * ((1 - cos (w / n)) / 2) =
        (w / 2 * dslope Complex.sin 0 (w / (2 * (n : ℂ)))) ^ 2 := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have he : w / (n : ℂ) = 2 * (w / (2 * n)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hc : (1 - cos (w / n)) / 2 = sin (w / (2 * n)) ^ 2 := by
      rw [he, cos_two_mul_eq_one_sub]
      ring
    have hd : w / (2 * (n : ℂ)) * dslope Complex.sin 0 (w / (2 * n)) =
        sin (w / (2 * n)) := by
      simpa only [sub_zero, smul_eq_mul, sin_zero] using
        sub_smul_dslope Complex.sin 0 (w / (2 * (n : ℂ)))
    have hw : w / 2 = (n : ℂ) * (w / (2 * n)) := by field_simp [hnC]
    rw [hc, hw, mul_assoc, hd, mul_pow]
  have hw : Tendsto (fun p : ℕ × ℂ =>
      (p.1 : ℂ) ^ 2 * ((1 - cos (p.2 / p.1)) / 2)) L (𝓝 (z ^ 2 / 4)) := by
    apply hlim.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with p hp
    exact (harg p.1 hp p.2).symm
  have hmap : Tendsto (fun p : ℕ × ℂ =>
      (p.1, (p.1 : ℂ) ^ 2 * ((1 - cos (p.2 / p.1)) / 2))) L
      ((atTop : Filter ℕ) ×ˢ 𝓝 (z ^ 2 / 4)) := hn.prodMk hw
  have hj := (JacobiBesselLimit.tendsto_scaled_jacobiExtended α β (z ^ 2 / 4)).comp hmap
  have hJ : Tendsto (fun p : ℕ × ℂ => (Real.rpow (p.1 : ℝ) (-α) : ℂ) *
      jacobiExtended α β p.1 (cos (p.2 / p.1))) L
      (𝓝 (regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))) := by
    have hj' : Tendsto (fun p : ℕ × ℂ => (Real.rpow (p.1 : ℝ) (-α) : ℂ) *
        jacobiExtended α β p.1
          (1 - 2 * ((p.1 : ℂ) ^ 2 * ((1 - cos (p.2 / p.1)) / 2)) / (p.1 : ℂ) ^ 2))
        L (𝓝 (regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))) := by
      simpa only [Function.comp_def, neg_div] using hj
    apply hj'.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℕ))] with p hp
    have hnC : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have he : 1 - 2 * ((p.1 : ℂ) ^ 2 * ((1 - cos (p.2 / p.1)) / 2)) /
        (p.1 : ℂ) ^ 2 = cos (p.2 / p.1) := by
      field_simp [hnC]
      ring
    rw [he]
  have hcont : Continuous (fun z : ℂ =>
      regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4)) := by
    have hc : Continuous (regularizedHGFun ∅ {(α : ℂ) + 1}) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticAt_regularized0F1 ((α : ℂ) + 1) y).continuousAt
    exact hc.comp ((continuous_id.pow 2).neg.div_const 4)
  have hf := (hcont.tendsto z).comp hz
  exact (hf.prodMk_nhds hJ).mono_right (nhds_le_uniformity _)

set_option maxHeartbeats 800000 in
/-- The polynomial endpoint scaling has the same locally uniform Mehler–Heine limit.
Andrews–Askey–Roy, *Special Functions*, Theorem 4.11.6, p. 220. -/
theorem jacobiExtended_mehler_heine_uniform_quadratic (α β : ℝ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) => (Real.rpow (n : ℝ) (-α) : ℂ) *
        jacobiExtended α β n (1 - z ^ 2 / (2 * (n : ℂ) ^ 2)))
      (fun z => Complex.regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  have hmap : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 ^ 2 / 4))
      ((atTop : Filter ℕ) ×ˢ 𝓝 z) ((atTop : Filter ℕ) ×ˢ 𝓝 (z ^ 2 / 4)) :=
    tendsto_fst.prodMk ((tendsto_snd.pow 2).div_const 4)
  have hj := (JacobiBesselLimit.tendsto_scaled_jacobiExtended α β (z ^ 2 / 4)).comp hmap
  have hJ : Tendsto (fun p : ℕ × ℂ => (Real.rpow (p.1 : ℝ) (-α) : ℂ) *
      jacobiExtended α β p.1 (1 - p.2 ^ 2 / (2 * (p.1 : ℂ) ^ 2)))
      ((atTop : Filter ℕ) ×ˢ 𝓝 z)
      (𝓝 (regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))) := by
    have hj' : Tendsto (fun p : ℕ × ℂ => (Real.rpow (p.1 : ℝ) (-α) : ℂ) *
        jacobiExtended α β p.1 (1 - 2 * (p.2 ^ 2 / 4) / (p.1 : ℂ) ^ 2))
        ((atTop : Filter ℕ) ×ˢ 𝓝 z)
        (𝓝 (regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4))) := by
      simpa only [Function.comp_def, neg_div] using hj
    apply hj'.congr'
    apply Filter.Eventually.of_forall
    intro p
    have harg : 1 - 2 * (p.2 ^ 2 / 4) / (p.1 : ℂ) ^ 2 =
        1 - p.2 ^ 2 / (2 * (p.1 : ℂ) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    dsimp only
    rw [harg]
  have hcont : Continuous (fun z : ℂ =>
      regularizedHGFun ∅ {(α : ℂ) + 1} (-(z ^ 2) / 4)) := by
    have hc : Continuous (regularizedHGFun ∅ {(α : ℂ) + 1}) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticAt_regularized0F1 ((α : ℂ) + 1) y).continuousAt
    exact hc.comp ((continuous_id.pow 2).neg.div_const 4)
  have hf := (hcont.tendsto z).comp
    (tendsto_snd : Tendsto (fun p : ℕ × ℂ => p.2) ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z))
  exact (hf.prodMk_nhds hJ).mono_right (nhds_le_uniformity _)

end DLMF.OrthogonalPolynomials
