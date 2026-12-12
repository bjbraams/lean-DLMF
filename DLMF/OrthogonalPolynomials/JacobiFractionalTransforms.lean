/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.Integrals.GegenbauerAndLegendre
import DLMF.Gamma.BetaFunction.ComplexTrigonometric
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fractional Jacobi transforms with a rational weight

Andrews, Askey and Roy, *Special Functions*, Theorem 6.7.2(c)–(d), pp. 314–315. The polynomial
continuation is used throughout;
normalization is at the endpoint from which the fractional integral is taken.
Positive real-part conditions are the precise local endpoint conditions.
-/

public section

noncomputable section

open Complex MeasureTheory Set Finset Filter DLMF.Hypergeometric
open scoped Classical Real Topology

namespace DLMF.OrthogonalPolynomials

/-- A nonzero complex base has nonzero complex powers. -/
private theorem cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (p : ℂ) : z ^ p ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl hz)

/-- Integrability of the scaled beta kernel for parameters with positive real parts. -/
private theorem intervalIntegrable_beta_scaled {s μ : ℂ} (hs : 0 < s.re) (hμ : 0 < μ.re)
    {X : ℝ} (hX : 0 < X) :
    IntervalIntegrable (fun w : ℝ => (w : ℂ) ^ (s - 1) * ((X : ℂ) - w) ^ (μ - 1))
      volume 0 X := by
  let c : ℂ := (X : ℂ) ^ (s - 1) * (X : ℂ) ^ (μ - 1)
  have h := (betaIntegral_convergent hs hμ).comp_mul_left (c := X⁻¹)
  simp only [zero_div, one_div, inv_inv] at h
  refine (h.const_mul c).congr_uIoo ?_
  intro w hw
  rw [Set.uIoo_of_le hX.le] at hw
  have hw' : 0 ≤ X - w := by linarith [hw.2]
  change c * ((↑(X⁻¹ * w) : ℂ) ^ (s - 1) *
      (1 - (↑(X⁻¹ * w) : ℂ)) ^ (μ - 1)) = _
  rw [show X⁻¹ * w = w / X by ring,
    ← ofReal_one, ← ofReal_sub, show 1 - w / X = (X - w) / X by
      field_simp [hX.ne']]
  simp only [ofReal_div]
  rw [div_cpow_ofReal_nonneg hw.1.le hX.le, div_cpow_ofReal_nonneg hw' hX.le]
  push_cast
  dsimp only [c]
  have h₀ : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  field_simp [cpow_ne_zero_of_ne_zero h₀]

/-- Möbius substitution sending w to (1 − w)/(1 + w). -/
private def jacobiMobius (w : ℝ) : ℝ := (1 - w) / (1 + w)

/-- The Jacobi substitution is involutive away from −1. -/
private theorem jacobiMobius_involutive_of_ne {x : ℝ} (hx : x ≠ -1) :
    jacobiMobius (jacobiMobius x) = x := by
  have h₁ : 1 + x ≠ 0 := by intro h; apply hx; linarith
  have h₂ : 1 + jacobiMobius x = 2 / (1 + x) := by
    unfold jacobiMobius
    field_simp
    ring
  unfold jacobiMobius at h₂ ⊢
  rw [h₂]
  field_simp
  ring

/-- Derivative of the Jacobi substitution. -/
private theorem hasDerivAt_jacobiMobius {w : ℝ} (hw : -1 < w) :
    HasDerivAt jacobiMobius (-2 / (1 + w) ^ 2) w := by
  have h := ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)).div
    ((hasDerivAt_id' w).const_add 1) (by linarith)
  convert h using 1
  · ext v
    rfl
  · change -2 / (1 + w) ^ 2 = ((0 - 1) * (1 + w) - (1 - w) * 1) / (1 + w) ^ 2
    congr 1
    ring

/-- The Jacobi substitution is positive inside the orthogonality interval. -/
private theorem jacobiMobius_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < jacobiMobius x :=
  div_pos (by linarith [hx.2]) (by linarith [hx.1])

/-- Integrability and beta evaluation of the fractional Jacobi kernel. -/
private theorem jacobiFractionalBeta {s μ : ℂ} (hs : 0 < s.re) (hμ : 0 < μ.re)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    let F (t : ℝ) := (1 - (t : ℂ)) ^ (s - 1) / (1 + (t : ℂ)) ^ (s + μ) *
      ((t : ℂ) - x) ^ (μ - 1)
    IntervalIntegrable F volume x 1 ∧
      (∫ t in x..1, F t) =
        (2 : ℂ) ^ (-μ) * ((1 : ℂ) + x) ^ (μ - 1) * (jacobiMobius x : ℂ) ^ (s + μ - 1) *
          betaIntegral s μ := by
  let X := jacobiMobius x
  let F (t : ℝ) := (1 - (t : ℂ)) ^ (s - 1) / (1 + (t : ℂ)) ^ (s + μ) *
    ((t : ℂ) - x) ^ (μ - 1)
  let G (w : ℝ) := (w : ℂ) ^ (s - 1) * ((X : ℂ) - w) ^ (μ - 1)
  let C := (2 : ℂ) ^ (-μ) * ((1 : ℂ) + x) ^ (μ - 1)
  let d (w : ℝ) := -2 / (1 + w) ^ 2
  have hX : 0 < X := jacobiMobius_pos hx
  have hq : jacobiMobius X = x := jacobiMobius_involutive_of_ne hx.1.ne'
  have h0 : jacobiMobius 0 = 1 := by norm_num [jacobiMobius]
  have hc : ContinuousOn jacobiMobius (Set.uIcc (0 : ℝ) X) := by
    unfold jacobiMobius
    apply (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
    intro w hw
    rw [Set.uIcc_of_le hX.le] at hw
    change 1 + w ≠ 0
    linarith [hw.1]
  have hd (w : ℝ) (hw : w ∈ Ioo (min (0 : ℝ) X) (max 0 X)) :
      HasDerivAt jacobiMobius (d w) w := by
    have hw' : 0 < w := by simpa only [min_eq_left hX.le] using hw.1
    exact hasDerivAt_jacobiMobius (by linarith)
  have hd0 (w : ℝ) (_hw : w ∈ Ioo (min (0 : ℝ) X) (max 0 X)) : d w ≤ 0 := by
    unfold d
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hpoint : EqOn (fun w => d w • F (jacobiMobius w)) (fun w => -C * G w)
      (uIoo (0 : ℝ) X) := by
    intro w hw
    rw [Set.uIoo_of_le hX.le] at hw
    have hb : 0 < 1 + x := by linarith [hx.1]
    have hwx : 0 < X - w := sub_pos.mpr hw.2
    have ha : 0 < 1 + w := by linarith [hw.1]
    have h₁ : 1 - jacobiMobius w = (2 * w) / (1 + w) := by
      unfold jacobiMobius
      field_simp
      ring
    have h₂ : 1 + jacobiMobius w = 2 / (1 + w) := by
      unfold jacobiMobius
      field_simp
      ring
    have h₃ : jacobiMobius w - x = (1 + x) * (X - w) / (1 + w) := by
      dsimp only [X, jacobiMobius]
      field_simp [hb.ne']
      ring
    dsimp only [F, G, C, d]
    rw [real_smul, ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_sub,
      h₁, h₂, h₃]
    simp only [ofReal_div]
    rw [div_cpow_ofReal_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hw.1.le) ha.le,
      div_cpow_ofReal_nonneg (by norm_num : 0 ≤ (2 : ℝ)) ha.le,
      div_cpow_ofReal_nonneg (mul_nonneg hb.le hwx.le) ha.le]
    simp only [ofReal_mul]
    rw [mul_cpow_ofReal_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hw.1.le,
      mul_cpow_ofReal_nonneg hb.le hwx.le]
    push_cast
    have ha' : ((1 : ℂ) + w) ≠ 0 := by exact_mod_cast ha.ne'
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    have hS (z : ℂ) (hz : z ≠ 0) : z ^ (s + μ) = z ^ (s - 1) * z ^ μ * z := by
      calc
        _ = z ^ ((s - 1) + μ + 1) := by congr 1; ring
        _ = _ := by rw [cpow_add _ _ hz, cpow_add (s - 1) μ hz, cpow_one]
    have hA : ((1 : ℂ) + w) ^ μ = (1 + (w : ℂ)) ^ (μ - 1) * (1 + (w : ℂ)) := by
      calc
        _ = (1 + (w : ℂ)) ^ ((μ - 1) + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [cpow_add _ _ ha', cpow_one]
    rw [hS (2 : ℂ) htwo, hS (1 + (w : ℂ)) ha', hA, cpow_neg]
    field_simp [cpow_ne_zero_of_ne_zero htwo, cpow_ne_zero_of_ne_zero ha']
  have hI := (intervalIntegrable_beta_scaled hs hμ hX).const_mul (-C)
  have hEq := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
    (g := F) hc hd hd0
  have hEx := hEq.mp (hI.congr_uIoo hpoint.symm)
  rw [h0, hq] at hEx
  refine ⟨hEx.symm, ?_⟩
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := F) hc hd hd0
  simp only [Function.comp_apply] at h
  rw [h0, hq, intervalIntegral.integral_symm (a := x) (b := 1)] at h
  change (∫ t in x..1, F t) = _
  rw [← neg_neg (∫ t in x..1, F t), ← h,
    intervalIntegral.integral_congr_uIoo hpoint, intervalIntegral.integral_const_mul,
    show (∫ w in (0 : ℝ)..X, G w) = (X : ℂ) ^ (s + μ - 1) * betaIntegral s μ from
      betaIntegral_scaled s μ hX]
  dsimp only [C, X]
  ring

/-- Coefficient in the rational expansion of the normalized Jacobi polynomial. -/
private def jacobiRationalCoeff (β : ℂ) (n k : ℕ) : ℂ :=
  (n.factorial : ℂ) * pochhammer (β + k + 1) (n - k) * (-1) ^ (n - k) /
    ((k.factorial : ℂ) * (n - k).factorial)

/-- Finite rational expansion of the Jacobi polynomial normalized at one. -/
private theorem jacobiExtended_div_at_one_eq_rational_sum {α : ℂ} (hα : -1 < α.re)
    (β : ℂ) (n : ℕ) {z : ℂ} (hz : 1 + z ≠ 0) :
    jacobiExtended α β n z / jacobiExtended α β n 1 =
      ((1 + z) ^ n / (2 : ℂ) ^ n) *
        ∑ k ∈ range (n + 1), jacobiRationalCoeff β n k / pochhammer (α + 1) (n - k) *
          ((1 - z) / (1 + z)) ^ (n - k) := by
  have ha : 0 < (α + 1).re := by simp only [add_re, one_re]; linarith
  rw [jacobiExtended_def, jacobiExtended_one]
  simp only [div_eq_mul_inv, Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : α + (n : ℂ) - (k : ℂ) + 1 = α + 1 + ((n - k : ℕ) : ℂ) := by
    rw [Nat.cast_sub hkn]
    ring
  have hp : pochhammer (α + 1) n =
      pochhammer (α + 1) (n - k) * pochhammer (α + (n : ℂ) - k + 1) k := by
    conv_lhs => rw [← Nat.sub_add_cancel hkn, pochhammer_add, ← he]
  have hnp : pochhammer (α + 1) n ≠ 0 := pochhammer_ne_zero_of_re_pos ha _
  have hkp : pochhammer (α + 1) (n - k) ≠ 0 := pochhammer_ne_zero_of_re_pos ha _
  have hp' : pochhammer (α + (n : ℂ) - (k : ℂ) + 1) k ≠ 0 :=
    (mul_ne_zero_iff.mp (hp ▸ hnp)).2
  have hpow : (1 + z) ^ n = (1 + z) ^ (n - k) * (1 + z) ^ k := by
    conv_lhs => rw [← Nat.sub_add_cancel hkn, pow_add]
  have hsgn : (-1 : ℂ) ^ (n - k) * (1 - z) ^ (n - k) = (z - 1) ^ (n - k) := by
    rw [← mul_pow, show (-1 : ℂ) * (1 - z) = z - 1 by ring]
  have hTwo : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [jacobiRationalCoeff, mul_pow, hpow, hp]
  field_simp [hTwo, hz, hkp, hp', hfac]
  have hZ := pow_ne_zero (n - k) hz
  rw [← hsgn, add_comm z 1, one_div, inv_pow]
  field_simp

/-- Shifting a beta argument by a natural number gives a Pochhammer quotient. -/
private theorem betaIntegral_pochhammer_shift {s μ : ℂ} (hs : 0 < s.re) (hμ : 0 < μ.re)
    (j : ℕ) :
    Gamma (s + μ) / (Gamma s * Gamma μ) *
      betaIntegral (s + (j : ℂ)) μ / pochhammer s j = 1 / pochhammer (s + μ) j := by
  have hsm : 0 < (s + μ).re := by simp only [add_re]; linarith
  have hsj : 0 < (s + (j : ℂ)).re := by simp only [add_re, natCast_re]; positivity
  rw [betaIntegral_eq_Gamma_mul_div _ _ hsj hμ,
    show s + (j : ℂ) + μ = (s + μ) + (j : ℂ) by ring,
    Gamma_add_nat_eq_pochhammer_mul_Gamma hs,
    Gamma_add_nat_eq_pochhammer_mul_Gamma hsm]
  field_simp [Gamma_ne_zero_of_re_pos hs, Gamma_ne_zero_of_re_pos hμ,
    Gamma_ne_zero_of_re_pos hsm, pochhammer_ne_zero_of_re_pos hs,
    pochhammer_ne_zero_of_re_pos hsm]

/-- Expansion of the rational Jacobi integrand into a finite sum. -/
private theorem jacobiRational_integrand_eq_sum {α β μ : ℂ} (hα : -1 < α.re)
    (n : ℕ) {x t : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo x 1) :
    (1 - (t : ℂ)) ^ α * (jacobiExtended α β n t / jacobiExtended α β n 1) /
      (1 + (t : ℂ)) ^ (n + α + μ + 1) * ((t : ℂ) - x) ^ (μ - 1) =
      ∑ k ∈ range (n + 1), (jacobiRationalCoeff β n k /
          ((2 : ℂ) ^ n * pochhammer (α + 1) (n - k))) *
        ((1 - (t : ℂ)) ^ ((α + 1 + (n - k : ℕ)) - 1) /
          (1 + (t : ℂ)) ^ ((α + 1 + (n - k : ℕ)) + μ) *
            ((t : ℂ) - x) ^ (μ - 1)) := by
  have ht1 : 0 < 1 + t := by linarith [hx.1, ht.1]
  have ht2 : 0 < 1 - t := by linarith [ht.2]
  have htp : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast ht1.ne'
  have htm : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast ht2.ne'
  rw [jacobiExtended_div_at_one_eq_rational_sum hα β n htp]
  simp only [mul_sum, sum_div, sum_mul]
  apply sum_congr rfl
  intro k _
  let a := (1 : ℂ) - (t : ℂ)
  let b := (1 : ℂ) + (t : ℂ)
  let j := n - k
  change a ^ α * (b ^ n / (2 : ℂ) ^ n *
      (jacobiRationalCoeff β n k / pochhammer (α + 1) j * (a / b) ^ j)) /
      b ^ (n + α + μ + 1) * ((t : ℂ) - x) ^ (μ - 1) =
      jacobiRationalCoeff β n k / ((2 : ℂ) ^ n * pochhammer (α + 1) j) *
        (a ^ (α + 1 + (j : ℂ) - 1) / b ^ (α + 1 + (j : ℂ) + μ) *
          ((t : ℂ) - x) ^ (μ - 1))
  have hA : a ^ (α + 1 + (j : ℂ) - 1) = a ^ α * a ^ j := by
    rw [show α + 1 + (j : ℂ) - 1 = α + (j : ℂ) by ring, cpow_add _ _ htm,
      cpow_natCast]
  have hB : b ^ (α + 1 + (j : ℂ) + μ) = b ^ (α + μ + 1) * b ^ j := by
    rw [show α + 1 + (j : ℂ) + μ = (α + μ + 1) + (j : ℂ) by ring,
      cpow_add _ _ htp, cpow_natCast]
  have hB' : b ^ ((n : ℂ) + α + μ + 1) = b ^ n * b ^ (α + μ + 1) := by
    rw [show (n : ℂ) + α + μ + 1 = (n : ℂ) + (α + μ + 1) by ring,
      cpow_add _ _ htp, cpow_natCast]
  rw [hA, hB, hB', div_pow]
  have hfac : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hbn := pow_ne_zero n (show b ≠ 0 from htp)
  have hbj := pow_ne_zero j (show b ≠ 0 from htp)
  have hpc : pochhammer (α + 1) j ≠ 0 := pochhammer_ne_zero_of_re_pos
    (by simp only [add_re, one_re]; linarith) _
  field_simp [cpow_ne_zero_of_ne_zero (show b ≠ 0 from htp)]

/-- The right-endpoint fractional integral of a Jacobi polynomial against the rational
weight `(1 - t)^α (1 + t)^{-(n + α + μ + 1)}`: for `Re α > -1`, `Re μ > 0` and `-1 < x < 1`,
`(1 - x)^{α + μ} (1 + x)^{-(n + α + 1)} P_n^{(α + μ, β)}(x) / P_n^{(α + μ, β)}(1)` equals
`2^μ Γ(α + μ + 1) / (Γ(α + 1) Γ(μ))` times the integral over `(x, 1)` of
`(1 - t)^α P_n^{(α, β)}(t) / P_n^{(α, β)}(1) (1 + t)^{-(n + α + μ + 1)} (t - x)^{μ - 1}`,
and the integrand is integrable. Andrews–Askey–Roy, *Special Functions*, Theorem 6.7.2(c),
p. 314. The book states it for real parameters; here `α`, `β`, `μ` are complex and all powers
are principal powers of positive real bases. The exponents of `1 + x` and `1 + t` do not
contain `β`. -/
theorem jacobiExtended_fractional_integral_weighted {α β μ : ℂ}
    (hα : -1 < α.re) (hμ : 0 < μ.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    let R := fun a b z : ℂ => jacobiExtended a b n z /
      jacobiExtended a b n 1
    IntervalIntegrable (fun t : ℝ =>
      (1 - t : ℂ) ^ α * R α β t /
        (1 + t : ℂ) ^ (n + α + μ + 1) * (t - x : ℂ) ^ (μ - 1)) volume x 1 ∧
    (1 - x : ℂ) ^ (α + μ) / (1 + x : ℂ) ^ (n + α + 1) * R (α + μ) β x =
      (2 : ℂ) ^ μ * Gamma (α + μ + 1) / (Gamma (α + 1) * Gamma μ) *
        ∫ t : ℝ in x..1, (1 - t : ℂ) ^ α * R α β t /
          (1 + t : ℂ) ^ (n + α + μ + 1) * (t - x : ℂ) ^ (μ - 1) := by
  dsimp only
  let X := jacobiMobius x
  let B : ℂ := 1 + x
  let s := α + 1
  let d (k : ℕ) := jacobiRationalCoeff β n k / ((2 : ℂ) ^ n * pochhammer s (n - k))
  let F (k : ℕ) (t : ℝ) :=
    (1 - (t : ℂ)) ^ (s + (n - k : ℕ) - 1) / (1 + (t : ℂ)) ^ (s + (n - k : ℕ) + μ) *
      ((t : ℂ) - x) ^ (μ - 1)
  let G (t : ℝ) := (1 - (t : ℂ)) ^ α * (jacobiExtended α β n t / jacobiExtended α β n 1) /
      (1 + (t : ℂ)) ^ (n + α + μ + 1) * ((t : ℂ) - x) ^ (μ - 1)
  have he : EqOn G (fun t => ∑ k ∈ range (n + 1), d k * F k t) (uIoo x 1) := by
    intro t ht
    rw [Set.uIoo_of_le hx.2.le] at ht
    exact jacobiRational_integrand_eq_sum hα n hx ht
  have hs : 0 < s.re := by simp only [s, add_re, one_re]; linarith
  have hSj (j : ℕ) : 0 < (s + (j : ℂ)).re := by
    simp only [add_re, natCast_re]
    positivity
  have hI (k : ℕ) : IntervalIntegrable (F k) volume x 1 :=
    (jacobiFractionalBeta (hSj (n - k)) hμ hx).1
  have hC (k : ℕ) (_hk : k ∈ range (n + 1)) :
      IntervalIntegrable (fun t => d k * F k t) volume x 1 := (hI k).const_mul _
  have hISum := IntervalIntegrable.sum (range (n + 1)) hC
  refine ⟨hISum.congr_uIoo ?_, ?_⟩
  · intro t ht
    simpa only [Finset.sum_apply] using he.symm ht
  have hF (k : ℕ) :
      ∫ t in x..1, F k t =
        (2 : ℂ) ^ (-μ) * B ^ (μ - 1) * (X : ℂ) ^ (s + (n - k : ℕ) + μ - 1) *
          betaIntegral (s + (n - k : ℕ)) μ :=
    (jacobiFractionalBeta (hSj (n - k)) hμ hx).2
  have hG : ∫ t in x..1, G t =
      ∑ k ∈ range (n + 1), d k * ((2 : ℂ) ^ (-μ) * B ^ (μ - 1) *
        (X : ℂ) ^ (s + (n - k : ℕ) + μ - 1) * betaIntegral (s + (n - k : ℕ)) μ) := by
    rw [intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_finsetSum hC]
    simp_rw [intervalIntegral.integral_const_mul, hF]
  let A := Gamma (s + μ) / (Gamma s * Gamma μ)
  let K := B ^ (μ - 1) * (X : ℂ) ^ (α + μ) / (2 : ℂ) ^ n
  have hB : 0 < 1 + x := by linarith [hx.1]
  have hBn : B ≠ 0 := by
    change 1 + (x : ℂ) ≠ 0
    exact_mod_cast hB.ne'
  have hX : 0 < X := jacobiMobius_pos hx
  have hXn : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have ht2 : (2 : ℂ) ≠ 0 := by norm_num
  have hxmap : (1 - (x : ℂ)) / B = (X : ℂ) := by
    unfold X jacobiMobius B
    push_cast
    rfl
  have hL : (1 - (x : ℂ)) ^ (α + μ) / B ^ (n + α + 1) * (B ^ n / (2 : ℂ) ^ n) = K := by
    have hXcast := (div_eq_iff hBn).mp hxmap
    have heq : (1 - (x : ℂ)) ^ (α + μ) = B ^ (α + μ) * (X : ℂ) ^ (α + μ) := by
      rw [hXcast, mul_comm (X : ℂ) B]
      simpa only [ofReal_add, ofReal_one, B] using
        mul_cpow_ofReal_nonneg hB.le hX.le (α + μ)
    have hPow := cpow_sub (α + μ) (α + 1) hBn
    have hdiff : α + μ - (α + 1) = μ - 1 := by ring
    rw [hdiff] at hPow
    rw [heq, show (n : ℂ) + α + 1 = (n : ℂ) + (α + 1) by ring,
      cpow_add (n : ℂ) (α + 1) hBn, cpow_natCast]
    dsimp only [K]
    rw [hPow]
    field_simp [pow_ne_zero n hBn, cpow_ne_zero_of_ne_zero hBn]
  have hαμ : -1 < (α + μ).re := by simp only [add_re]; linarith
  have hPref : (2 : ℂ) ^ μ * Gamma (α + μ + 1) / (Gamma (α + 1) * Gamma μ) =
      (2 : ℂ) ^ μ * A := by
    dsimp only [A, s]
    rw [show α + μ + 1 = α + 1 + μ by ring]
    ring
  change (1 - (x : ℂ)) ^ (α + μ) / B ^ (n + α + 1) *
    (jacobiExtended (α + μ) β n x / jacobiExtended (α + μ) β n 1) =
    ((2 : ℂ) ^ μ * Gamma (α + μ + 1) / (Gamma (α + 1) * Gamma μ)) * ∫ t in x..1, G t
  rw [hG, hPref, jacobiExtended_div_at_one_eq_rational_sum hαμ β n hBn, ← mul_assoc, hL,
    hxmap, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  let j := n - k
  have hJ : (X : ℂ) ^ (s + (j : ℂ) + μ - 1) = (X : ℂ) ^ (α + μ) * (X : ℂ) ^ j := by
    rw [show s + (j : ℂ) + μ - 1 = (α + μ) + (j : ℂ) by dsimp only [s]; ring,
      cpow_add _ _ hXn, cpow_natCast]
  have hβ := betaIntegral_pochhammer_shift hs hμ j
  have hcomb : s + μ = α + μ + 1 := by dsimp [s]; ring
  change K * (jacobiRationalCoeff β n k / pochhammer (α + μ + 1) j * (X : ℂ) ^ j) =
    (2 : ℂ) ^ μ * A * (d k * ((2 : ℂ) ^ (-μ) * B ^ (μ - 1) *
      (X : ℂ) ^ (s + (j : ℂ) + μ - 1) * betaIntegral (s + (j : ℂ)) μ))
  rw [← hcomb, hJ]
  symm
  calc
    _ = K * (jacobiRationalCoeff β n k *
        (A * betaIntegral (s + (j : ℂ)) μ / pochhammer s j) * (X : ℂ) ^ j) := by
      dsimp only [K, d]
      rw [cpow_neg]
      field_simp [cpow_ne_zero_of_ne_zero ht2]
      ring
    _ = _ := by
      rw [show A * betaIntegral (s + (j : ℂ)) μ / pochhammer s j =
        1 / pochhammer (s + μ) j from hβ]
      ring

/-- Reflection exchanges the endpoint normalizations and the Jacobi parameters. -/
private theorem jacobiExtended_div_at_neg_one_reflect (a b : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended a b n (-z) / jacobiExtended a b n 1 =
      jacobiExtended b a n z / jacobiExtended b a n (-1) := by
  have hn := jacobiExtended_neg b a n (-z)
  rw [neg_neg] at hn
  rw [hn, jacobiExtended_neg b a n 1, mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]

/-- The left-endpoint fractional integral of a Jacobi polynomial against the rational
weight `(1 + t)^β (1 - t)^{-(n + β + μ + 1)}`: for `Re β > -1`, `Re μ > 0` and `-1 < x < 1`,
`(1 + x)^{β + μ} (1 - x)^{-(n + β + 1)} P_n^{(α, β + μ)}(x) / P_n^{(α, β + μ)}(-1)` equals
`2^μ Γ(β + μ + 1) / (Γ(β + 1) Γ(μ))` times the integral over `(-1, x)` of
`(1 + t)^β P_n^{(α, β)}(t) / P_n^{(α, β)}(-1) (1 - t)^{-(n + β + μ + 1)} (x - t)^{μ - 1}`,
and the integrand is integrable. Andrews–Askey–Roy, *Special Functions*, Theorem 6.7.2(d),
p. 314, which normalizes by `P_n^{(β + μ, α)}(1)`; normalizing at `-1` gives the same quotient,
because `P_n^{(a, b)}(-1) = (-1)^n P_n^{(b, a)}(1)`. Complex parameters, principal powers. -/
theorem jacobiExtended_fractional_integral_weighted_left {α β μ : ℂ}
    (hβ : -1 < β.re) (hμ : 0 < μ.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    let R := fun a b z : ℂ => jacobiExtended a b n z /
      jacobiExtended a b n (-1)
    IntervalIntegrable (fun t : ℝ =>
      (1 + t : ℂ) ^ β * R α β t /
        (1 - t : ℂ) ^ (n + β + μ + 1) * (x - t : ℂ) ^ (μ - 1)) volume (-1) x ∧
    (1 + x : ℂ) ^ (β + μ) / (1 - x : ℂ) ^ (n + β + 1) * R α (β + μ) x =
      (2 : ℂ) ^ μ * Gamma (β + μ + 1) / (Gamma (β + 1) * Gamma μ) *
        ∫ t : ℝ in (-1 : ℝ)..x, (1 + t : ℂ) ^ β * R α β t /
          (1 - t : ℂ) ^ (n + β + μ + 1) * (x - t : ℂ) ^ (μ - 1) := by
  let F (t : ℝ) :=
    (1 - (t : ℂ)) ^ β * (jacobiExtended β α n t / jacobiExtended β α n 1) /
      (1 + (t : ℂ)) ^ (n + β + μ + 1) * ((t : ℂ) - (↑(-x) : ℂ)) ^ (μ - 1)
  let G (t : ℝ) :=
    (1 + (t : ℂ)) ^ β * (jacobiExtended α β n t / jacobiExtended α β n (-1)) /
      (1 - (t : ℂ)) ^ (n + β + μ + 1) * ((x : ℂ) - t) ^ (μ - 1)
  have he (t : ℝ) : F (-t) = G t := by
    simp only [F, G, ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg,
      jacobiExtended_div_at_neg_one_reflect]
    rw [add_comm (-(t : ℂ)) (x : ℂ), ← sub_eq_add_neg]
  have h := jacobiExtended_fractional_integral_weighted (β := α) hβ hμ n
    (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi : IntervalIntegrable F volume (-x) 1 := h.1
  have hIn := (IntervalIntegrable.iff_comp_neg (f := F)).mp hi
  simp only [neg_neg, he] at hIn
  refine ⟨hIn.symm, ?_⟩
  have hInt := intervalIntegral.integral_comp_neg (a := -1) (b := x) (f := F)
  simp only [he, neg_neg] at hInt
  have hEq := h.2
  change _ = _ * (∫ t in (-x)..1, F t) at hEq
  simp only [ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg, jacobiExtended_div_at_neg_one_reflect]
    at hEq
  rw [← hInt] at hEq
  exact hEq

/-- Even terms of the angular binomial expansion for Gegenbauer polynomials. -/
private def gegenbauerEvenBinomial (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), if k % 2 = 0 then
    (n.choose k : ℂ) * z ^ (n - k) * (z ^ 2 - 1) ^ (k / 2) *
      (pochhammer (1 / 2) (k / 2) / pochhammer (a + 1 / 2) (k / 2))
    else 0

/-- Powers of −1 according to the parity of the exponent. -/
private theorem neg_one_pow_of_mod_two (k : ℕ) :
    (-1 : ℂ) ^ k = if k % 2 = 0 then 1 else -1 := by
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    have he : k = 2 * (k / 2) := by omega
    nth_rw 1 [he]
    rw [pow_mul]
    norm_num
  · simp only [hk, ↓reduceIte]
    have he : k = 2 * (k / 2) + 1 := by omega
    nth_rw 1 [he]
    rw [pow_succ, pow_mul]
    norm_num

/-- Integrability of a cosine power against a real power of sine on the half-period. -/
private theorem intervalIntegrable_cos_pow_mul_sin_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ =>
      ((Real.sin t ^ (2 * a - 1) : ℝ) : ℂ) * (Real.cos t : ℂ) ^ k) volume 0 π := by
  have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ) ^ k) := by fun_prop
  exact ((integral_sin_rpow_two_mul_sub_one ha).1.ofReal).mul_continuousOn hc.continuousOn

/-- Beta evaluation of the even cosine moments and vanishing of the odd ones. -/
private theorem integral_cos_pow_mul_sin_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (2 * a - 1) : ℝ) : ℂ) * (Real.cos t : ℂ) ^ k) =
      if k % 2 = 0 then betaIntegral (a : ℂ) ((k / 2 : ℕ) + 1 / 2) else 0 := by
  let f (t : ℝ) := ((Real.sin t ^ (2 * a - 1) : ℝ) : ℂ) * (Real.cos t : ℂ) ^ k
  have hi : IntervalIntegrable f volume 0 π := intervalIntegrable_cos_pow_mul_sin_rpow ha k
  have h₁ : IntervalIntegrable f volume 0 (π / 2) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le (by positivity : 0 ≤ π / 2), Set.uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc_right (by linarith [Real.pi_pos])
  have h₂ : IntervalIntegrable f volume (π / 2) π := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : π / 2 ≤ π), Set.uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc_left (by positivity)
  have he (t : ℝ) : f (π - t) = (-1 : ℂ) ^ k * f t := by
    simp only [f, Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg]
    rw [neg_pow]
    ring
  have hR := intervalIntegral.integral_comp_sub_left (f := f) (a := 0) (b := π / 2) π
  rw [show (π : ℝ) - π / 2 = π / 2 by ring, sub_zero,
    intervalIntegral.integral_congr (fun t _ => he t), intervalIntegral.integral_const_mul] at hR
  change (∫ t in (0 : ℝ)..π, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← hR, neg_one_pow_of_mod_two]
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, one_mul]
    have hb : 0 < (((k / 2 : ℕ) : ℂ) + 1 / 2).re := by
      simp only [add_re, natCast_re, div_ofNat_re, one_re]
      positivity
    have ha' : 0 < (a : ℂ).re := by simpa using ha
    have hB := (DLMF.Gamma.intervalIntegrable_and_betaIntegral_eq_sin_cos ha' hb).2
    have hExp : 2 * (((k / 2 : ℕ) : ℂ) + 1 / 2) - 1 = (k : ℂ) := by
      have h := congrArg (fun m : ℕ => (m : ℂ)) (show 2 * (k / 2) = k by omega)
      push_cast at h
      linear_combination h
    have hExpA : 2 * (a : ℂ) - 1 = ((2 * a - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hExp, hExpA] at hB
    simp only [cpow_natCast] at hB
    have hEq :
        (∫ t in (0 : ℝ)..(π / 2), (Real.sin t : ℂ) ^ (↑(2 * a - 1 : ℝ) : ℂ) *
          (Real.cos t : ℂ) ^ k) = ∫ t in (0 : ℝ)..(π / 2), f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by positivity : 0 ≤ π / 2)] at ht
      change (Real.sin t : ℂ) ^ ((2 * a - 1 : ℝ) : ℂ) * (Real.cos t : ℂ) ^ k = f t
      rw [← ofReal_cpow (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
        (ht.2.trans (by linarith [Real.pi_pos])))]
    rw [hEq] at hB
    rw [hB]
    ring
  · simp [hk]

/-- Weighted beta factor in the Gegenbauer expansion. -/
private theorem weighted_beta_gegenbauer {a : ℝ} (ha : 0 < a) (j : ℕ) :
    Gamma ((a : ℂ) + 1 / 2) / ((Real.sqrt π : ℂ) * Gamma (a : ℂ)) *
      betaIntegral (a : ℂ) ((j : ℂ) + 1 / 2) =
      pochhammer (1 / 2) j / pochhammer ((a : ℂ) + 1 / 2) j := by
  have hs : 0 < (1 / 2 : ℂ).re := by norm_num
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hN := pochhammer_ne_zero_of_re_pos hs j
  have h := (div_eq_iff hN).mp (betaIntegral_pochhammer_shift hs ha' j)
  have hHalf : Gamma (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [Gamma_one_half_eq, ← ofReal_one, ← ofReal_ofNat, ← ofReal_div,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [hHalf, add_comm (1 / 2 : ℂ) (a : ℂ),
    add_comm (1 / 2 : ℂ) (j : ℂ), betaIntegral_symm (a : ℂ)] at h
  convert h using 1
  ring

/-- For positive parameter the normalized Gegenbauer polynomial equals the even binomial sum. -/
private theorem normalized_gegenbauer_pos_eq_even_binomial {a : ℝ} (ha : 0 < a)
    (n : ℕ) (θ : ℝ) :
    ultrasphericalPolynomial a n (Real.cos θ) / ultrasphericalPolynomial a n 1 =
      gegenbauerEvenBinomial a n (Real.cos θ) := by
  let c : ℂ := Real.cos θ
  let s : ℂ := I * (Real.sin θ : ℂ)
  let W (t : ℝ) : ℂ := ((Real.sin t ^ (2 * a - 1) : ℝ) : ℂ)
  let D (k : ℕ) : ℂ := (n.choose k : ℂ) * c ^ (n - k) * s ^ k
  have hS : s ^ 2 = c ^ 2 - 1 := by
    have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    unfold c s
    rw [mul_pow, I_sq]
    linear_combination -h
  have hE (t : ℝ) :
      (c + s * (Real.cos t : ℂ)) ^ n * W t =
        ∑ k ∈ range (n + 1), D k * (W t * (Real.cos t : ℂ) ^ k) := by
    rw [add_comm, add_pow, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    unfold D
    ring
  have hi (k : ℕ) (_hk : k ∈ range (n + 1)) :
      IntervalIntegrable (fun t : ℝ => D k * (W t * (Real.cos t : ℂ) ^ k)) volume 0 π :=
    (intervalIntegrable_cos_pow_mul_sin_rpow ha k).const_mul _
  rw [ultrasphericalPolynomial_laplace_integral ha n θ]
  change _ * (∫ t in (0 : ℝ)..π, (c + s * (Real.cos t : ℂ)) ^ n * W t) = _
  rw [intervalIntegral.integral_congr (fun t _ => hE t), intervalIntegral.integral_finsetSum hi,
    mul_sum, gegenbauerEvenBinomial]
  apply sum_congr rfl
  intro k _
  have hInt : (∫ t in (0 : ℝ)..π, W t * (Real.cos t : ℂ) ^ k) =
      if k % 2 = 0 then betaIntegral (a : ℂ) ((k / 2 : ℕ) + 1 / 2) else 0 :=
    integral_cos_pow_mul_sin_rpow ha k
  rw [intervalIntegral.integral_const_mul, hInt]
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    have hP : s ^ k = (c ^ 2 - 1) ^ (k / 2) := by
      conv_lhs => rw [show k = 2 * (k / 2) by omega, pow_mul, hS]
    dsimp only [D]
    rw [hP]
    have h := weighted_beta_gegenbauer ha (k / 2)
    linear_combination ((n.choose k : ℂ) * c ^ (n - k) * (c ^ 2 - 1) ^ (k / 2)) * h
  · simp [hk]

/-- Finite series for the endpoint-normalized Gegenbauer polynomial. -/
private def gegenbauerNormalizedSeries (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), gaussHypergeometricCoeff (-(n : ℂ)) (n + 2 * a) (a + 1 / 2) k *
    ((1 - z) / 2) ^ k

/-- The normalized ultraspherical polynomial agrees with its finite series. -/
private theorem ultrasphericalPolynomial_normalization_eq_series {a : ℂ} (ha : -1 / 2 < a.re)
    (ha0 : a ≠ 0) (n : ℕ) (z : ℂ) :
    ultrasphericalPolynomial a n z / ultrasphericalPolynomial a n 1 =
      gegenbauerNormalizedSeries a n z := by
  have hp : pochhammer (2 * a) n ≠ 0 := by
    apply pochhammer_ne_zero_of_not_neg_nat
    intro k hk
    by_cases h : k = 0
    · simp [h, ha0] at hk
    · have hK : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero h
      have hh := congrArg Complex.re hk
      norm_num [mul_re] at hh
      linarith
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [ultrasphericalPolynomial, sub_self, zero_div, ordinaryHypergeometric_zero, mul_one]
  rw [ordinaryHypergeometric_eq_sum_neg_nat, ← gegenbauerNormalizedSeries]
  field_simp

/-- The normalized series at a cosine equals the even binomial expansion. -/
private theorem gegenbauerNormalizedSeries_eq_evenBinomial {a : ℂ} (ha : -1 / 2 < a.re)
    (n : ℕ) (θ : ℝ) :
    gegenbauerNormalizedSeries a n (Real.cos θ) = gegenbauerEvenBinomial a n (Real.cos θ) := by
  let U : Set ℂ := {b | -1 / 2 < b.re}
  let H (b : ℂ) := gegenbauerNormalizedSeries b n (Real.cos θ)
  let J (b : ℂ) := gegenbauerEvenBinomial b n (Real.cos θ)
  have hp (k : ℕ) (z : ℂ) : AnalyticAt ℂ (fun a : ℂ => pochhammer a k) z :=
    ((Polynomial.differentiable (ascPochhammer ℂ k))).analyticAt z
  have hp' (b : ℂ) (hb : b ∈ U) (k : ℕ) : pochhammer (b + 1 / 2) k ≠ 0 := by
    apply pochhammer_ne_zero_of_re_pos
    change -1 / 2 < b.re at hb
    norm_num [add_re]
    linarith
  have hden (b : ℂ) (k : ℕ) :
      AnalyticAt ℂ (fun a : ℂ => pochhammer (a + 1 / 2) k) b := by
    have hAff : AnalyticAt ℂ (fun a : ℂ => a + 1 / 2) b := by fun_prop
    exact AnalyticAt.comp (f := fun a : ℂ => a + 1 / 2) (x := b) (hp k (b + 1 / 2)) hAff
  have hH : AnalyticOnNhd ℂ H U := by
    intro b hb
    unfold H gegenbauerNormalizedSeries
    apply Finset.analyticAt_fun_sum
    intro k _
    simp only [gaussHypergeometricCoeff]
    have hAff : AnalyticAt ℂ (fun a : ℂ => (n : ℂ) + 2 * a) b := by fun_prop
    have hNumP : AnalyticAt ℂ (fun a : ℂ => pochhammer ((n : ℂ) + 2 * a) k) b :=
      AnalyticAt.comp (f := fun a : ℂ => (n : ℂ) + 2 * a) (x := b)
        (hp k ((n : ℂ) + 2 * b)) hAff
    have hNum : AnalyticAt ℂ (fun a : ℂ => pochhammer (-(n : ℂ)) k *
        pochhammer (n + 2 * a) k) b := analyticAt_const.mul hNumP
    have hDen : AnalyticAt ℂ (fun a : ℂ => pochhammer (a + 1 / 2) k * k.factorial) b :=
      (hden b k).mul analyticAt_const
    have hNz : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    exact (hNum.div hDen (mul_ne_zero (hp' b hb k) hNz)).mul analyticAt_const
  have hJ : AnalyticOnNhd ℂ J U := by
    intro b hb
    unfold J gegenbauerEvenBinomial
    apply Finset.analyticAt_fun_sum
    intro k _
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      exact analyticAt_const.mul (analyticAt_const.div (hden b (k / 2)) (hp' b hb _))
    · simpa only [hk, ↓reduceIte] using (analyticAt_const (v := (0 : ℂ)) (x := b))
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact show (x : ℂ) ≠ 1 from fun he =>
        (show 1 < x from hx).ne' (by exact_mod_cast he)
  have hev : ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ), H u = J u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one (show 1 < u from hu)
    have hP := ultrasphericalPolynomial_normalization_eq_series
      (a := (u : ℂ)) (by simp; linarith) (ofReal_ne_zero.mpr hu0.ne') n (Real.cos θ)
    exact hP.symm.trans (normalized_gegenbauer_pos_eq_even_binomial hu0 n θ)
  exact (hH.eqOn_of_preconnected_of_frequently_eq hJ (convex_halfSpace_re_gt _).isPreconnected
    (by norm_num [U] : (1 : ℂ) ∈ U) (hT.frequently hev.frequently)) ha

/-- At parameter zero the even binomial sum recovers the Chebyshev polynomial of the first kind. -/
private theorem chebyshevT_eq_evenBinomial_zero (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℂ n).eval (Real.cos θ : ℂ) =
      gegenbauerEvenBinomial 0 n (Real.cos θ) := by
  let c : ℂ := Real.cos θ
  let s : ℂ := I * (Real.sin θ : ℂ)
  have hS : s ^ 2 = c ^ 2 - 1 := by
    have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    unfold c s
    rw [mul_pow, I_sq]
    linear_combination -h
  have hPlus : cexp (((n : ℂ) * (θ : ℂ)) * I) = (s + c) ^ n := by
    rw [mul_assoc, exp_nat_mul]
    congr 1
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    unfold c s
    ring
  have hMinus : cexp (-((n : ℂ) * (θ : ℂ)) * I) = (-s + c) ^ n := by
    rw [show -((n : ℂ) * (θ : ℂ)) * I = (n : ℂ) * ((-(θ : ℂ)) * I) by ring,
      exp_nat_mul]
    congr 1
    rw [exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
    unfold c s
    ring
  rw [ofReal_cos, Polynomial.Chebyshev.T_complex_cos, Complex.cos]
  push_cast
  rw [hPlus, hMinus, add_pow s c, add_pow (-s) c, ← sum_add_distrib, sum_div,
    gegenbauerEvenBinomial]
  apply sum_congr rfl
  intro k _
  rw [← ofReal_cos θ]
  change (s ^ k * c ^ (n - k) * n.choose k + (-s) ^ k * c ^ (n - k) * n.choose k) / 2 =
    if k % 2 = 0 then (n.choose k : ℂ) * c ^ (n - k) * (c ^ 2 - 1) ^ (k / 2) *
      (pochhammer (1 / 2) (k / 2) / pochhammer (0 + 1 / 2) (k / 2)) else 0
  rw [neg_pow, neg_one_pow_of_mod_two]
  by_cases hk : k % 2 = 0
  · have hP : s ^ k = (c ^ 2 - 1) ^ (k / 2) := by
      conv_lhs => rw [show k = 2 * (k / 2) by omega, pow_mul, hS]
    rw [hP]
    simp only [hk, ↓reduceIte, one_mul, zero_add,
      div_self (pochhammer_ne_zero_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re) _), mul_one]
    ring
  · simp only [hk, ↓reduceIte, neg_one_mul]
    ring

/-- Even binomial representation including the Chebyshev limit. -/
private theorem normalized_gegenbauer_eq_evenBinomial {a x : ℝ} (ha : -1 / 2 < a)
    (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    (if a = 0 then (Polynomial.Chebyshev.T ℂ n).eval (x : ℂ)
      else ultrasphericalPolynomial a n x / ultrasphericalPolynomial a n 1) =
      gegenbauerEvenBinomial a n x := by
  rw [← Real.cos_arccos hx.1 hx.2]
  by_cases h : a = 0
  · subst a
    simpa using chebyshevT_eq_evenBinomial_zero n (Real.arccos x)
  · simp only [h, ↓reduceIte]
    have ha' : -1 / 2 < (a : ℂ).re := by simpa using ha
    rw [ultrasphericalPolynomial_normalization_eq_series ha' (ofReal_ne_zero.mpr h)]
    exact gegenbauerNormalizedSeries_eq_evenBinomial ha' n (Real.arccos x)

/-- Algebraic reduction of the even powers in the angular expansion. -/
private theorem gegenbauer_angular_even_power {c d e : ℂ} (hd : d ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) (hk : k % 2 = 0)
    (he : c ^ 2 - d ^ 2 = (c ^ 2 - 1) * e ^ 2) :
    d ^ n * (c / d) ^ (n - k) * ((c / d) ^ 2 - 1) ^ (k / 2) =
      c ^ (n - k) * (c ^ 2 - 1) ^ (k / 2) * e ^ (2 * (k / 2)) := by
  have hD₁ : d ^ n = d ^ (n - k) * d ^ k := by
    conv_lhs => rw [← Nat.sub_add_cancel hkn, pow_add]
  have hD₂ : d ^ k = (d ^ 2) ^ (k / 2) := by
    conv_lhs => rw [show k = 2 * (k / 2) by omega, pow_mul]
  have hCross : (c / d) ^ 2 - 1 = ((c ^ 2 - 1) * e ^ 2) / d ^ 2 := by
    rw [← he, div_pow]
    field_simp
  rw [hD₁, hD₂, div_pow, hCross, div_pow, mul_pow, pow_mul e]
  have hm := pow_ne_zero (n - k) hd
  have hm' := pow_ne_zero (k / 2) (pow_ne_zero 2 hd)
  field_simp

/-- The Gegenbauer angular fractional transform, including the Chebyshev removable case.
Andrews–Askey–Roy, *Special Functions*, Corollary 6.7.3, pp. 315–316. Both parameters may pass
through zero: the normalized
zero-parameter family is the Chebyshev polynomial. The weight has its full
integrability range `ν > λ > -1/2`. -/
theorem ultrasphericalPolynomial_normalized_fractional_angular {lam ν : ℝ}
    (hlam : -1 / 2 < lam) (hν : lam < ν) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    let R := fun (a : ℝ) (z : ℂ) =>
      if a = 0 then (Polynomial.Chebyshev.T ℂ n).eval z
      else ultrasphericalPolynomial a n z / ultrasphericalPolynomial a n 1
    let F := fun φ : ℝ =>
      let D : ℝ := 1 - Real.sin θ ^ 2 * Real.cos φ ^ 2
      (Real.sin φ : ℂ) ^ (2 * lam : ℂ) *
        (Real.cos φ : ℂ) ^ (2 * ν - 2 * lam - 1 : ℂ) *
        (D : ℂ) ^ ((n : ℂ) / 2) * R lam (Real.cos θ / Real.sqrt D)
    IntervalIntegrable F volume 0 (Real.pi / 2) ∧
      R ν (Real.cos θ) =
        2 * Gamma (ν + 1 / 2 : ℂ) / (Gamma (lam + 1 / 2 : ℂ) * Gamma (ν - lam : ℂ)) *
          ∫ φ : ℝ in (0 : ℝ)..Real.pi / 2, F φ := by
  let R (a : ℝ) (z : ℂ) := if a = 0 then (Polynomial.Chebyshev.T ℂ n).eval z
    else ultrasphericalPolynomial a n z / ultrasphericalPolynomial a n 1
  let D (φ : ℝ) : ℝ := 1 - Real.sin θ ^ 2 * Real.cos φ ^ 2
  let a : ℂ := (lam : ℂ) + 1 / 2
  let b : ℂ := (ν : ℂ) - lam
  let c : ℂ := Real.cos θ
  let F (φ : ℝ) := (Real.sin φ : ℂ) ^ (2 * lam : ℂ) *
    (Real.cos φ : ℂ) ^ (2 * ν - 2 * lam - 1 : ℂ) *
    (D φ : ℂ) ^ ((n : ℂ) / 2) * R lam (c / Real.sqrt (D φ))
  let p (k : ℕ) := if k % 2 = 0 then
    (n.choose k : ℂ) * c ^ (n - k) * (c ^ 2 - 1) ^ (k / 2) *
      (pochhammer (1 / 2) (k / 2) / pochhammer a (k / 2)) else 0
  let g (k : ℕ) (φ : ℝ) := (Real.sin φ : ℂ) ^ (2 * (a + (k / 2 : ℕ)) - 1) *
    (Real.cos φ : ℂ) ^ (2 * b - 1)
  have ha : 0 < a.re := by
    dsimp only [a]
    norm_num [add_re]
    linarith
  have hb : 0 < b.re := by simpa only [b, sub_re, ofReal_re] using sub_pos.mpr hν
  have ha' (k : ℕ) : 0 < (a + (k / 2 : ℕ)).re := by
    simp only [add_re, natCast_re]
    positivity
  have hi (k : ℕ) (_hk : k ∈ range (n + 1)) :
      IntervalIntegrable (fun φ => p k * g k φ) volume 0 (π / 2) :=
    ((DLMF.Gamma.intervalIntegrable_and_betaIntegral_eq_sin_cos (ha' k) hb).1).const_mul _
  have hP : EqOn F (fun φ => ∑ k ∈ range (n + 1), p k * g k φ)
      (uIoo (0 : ℝ) (π / 2)) := by
    intro φ hφ
    rw [Set.uIoo_of_le (by positivity : 0 ≤ π / 2)] at hφ
    let A : ℝ := D φ
    let d : ℂ := Real.sqrt A
    have hcθ := Real.sin_sq_add_cos_sq θ
    have hcφ := Real.sin_sq_add_cos_sq φ
    have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1
      (hφ.2.trans (by linarith [Real.pi_pos]))
    have hsinθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hA : 0 < A := by
      have hcosφ : Real.cos φ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hsinφ]
      have hprod := mul_le_mul_of_nonneg_right
        (show Real.sin θ ^ 2 ≤ 1 by linarith [sq_nonneg (Real.cos θ)])
        (sq_nonneg (Real.cos φ))
      dsimp only [A, D]
      linarith
    have hD : Real.cos θ ^ 2 ≤ A := by
      have hs := mul_nonneg (show 0 ≤ Real.sin θ ^ 2 by
        rw [pow_two]; exact mul_nonneg hsinθ hsinθ) (sq_nonneg (Real.sin φ))
      have he : A = Real.cos θ ^ 2 + Real.sin θ ^ 2 * Real.sin φ ^ 2 := by
        dsimp only [A, D]
        linear_combination -hcθ - (Real.sin θ ^ 2) * hcφ
      linarith
    have hdpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hdn : d ≠ 0 := ofReal_ne_zero.mpr hdpos.ne'
    have hArg : Real.cos θ / Real.sqrt A ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hdpos, div_le_one hdpos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hD
    have hR : R lam (c / d) = gegenbauerEvenBinomial lam n (c / d) := by
      simpa only [ofReal_div, c, d, R] using normalized_gegenbauer_eq_evenBinomial hlam hArg n
    have hPow : (A : ℂ) ^ ((n : ℂ) / 2) = d ^ n := by
      rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow hA.le]
      dsimp only [d]
      rw [← ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n,
        ← Real.rpow_mul hA.le]
      congr 2
      ring
    have hD' : c ^ 2 - d ^ 2 = (c ^ 2 - 1) * (Real.sin φ : ℂ) ^ 2 := by
      have ht : Real.cos θ ^ 2 - A = (Real.cos θ ^ 2 - 1) * Real.sin φ ^ 2 := by
        dsimp only [A, D]
        linear_combination hcθ * (1 - Real.sin φ ^ 2) + (Real.sin θ ^ 2) * hcφ
      have hdSq : d ^ 2 = (A : ℂ) := by
        dsimp only [d]
        rw [← ofReal_pow, Real.sq_sqrt hA.le]
      rw [hdSq]
      unfold c
      exact_mod_cast ht
    change (Real.sin φ : ℂ) ^ (2 * lam : ℂ) *
      (Real.cos φ : ℂ) ^ (2 * ν - 2 * lam - 1 : ℂ) *
      (A : ℂ) ^ ((n : ℂ) / 2) * R lam (c / d) = _
    rw [hPow, hR, gegenbauerEvenBinomial, mul_sum]
    apply sum_congr rfl
    intro k hk'
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk')
    by_cases hk : k % 2 = 0
    · simp only [p, g, hk, ↓reduceIte]
      have hA' : 2 * (a + ((k / 2 : ℕ) : ℂ)) - 1 = 2 * (lam : ℂ) + (2 * (k / 2) : ℕ) := by
        dsimp only [a]
        push_cast
        ring
      have hB' : 2 * b - 1 = 2 * (ν : ℂ) - 2 * (lam : ℂ) - 1 := by unfold b; ring
      have hsin0 : (Real.sin φ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsinφ.ne'
      rw [hA', hB', cpow_add _ _ hsin0, cpow_natCast]
      have hEven := gegenbauer_angular_even_power hdn hkn hk hD'
      linear_combination ((Real.sin φ : ℂ) ^ (2 * (lam : ℂ)) *
        (Real.cos φ : ℂ) ^ (2 * (ν : ℂ) - 2 * (lam : ℂ) - 1) * (n.choose k : ℂ) *
        (pochhammer (1 / 2) (k / 2) / pochhammer ((lam : ℂ) + 1 / 2) (k / 2))) * hEven
    · simp [p, hk]
  have hsumF := IntervalIntegrable.sum (range (n + 1)) hi
  refine ⟨hsumF.congr_uIoo ?_, ?_⟩
  · intro φ hφ
    simpa only [Finset.sum_apply] using hP.symm hφ
  change R ν c = _ * (∫ φ in (0 : ℝ)..(π / 2), F φ)
  have hN : R ν c = gegenbauerEvenBinomial ν n c :=
    normalized_gegenbauer_eq_evenBinomial (hlam.trans hν) (Real.cos_mem_Icc _) n
  let K := Gamma (a + b) / (Gamma a * Gamma b)
  have hk : 2 * Gamma ((ν : ℂ) + 1 / 2) / (Gamma ((lam : ℂ) + 1 / 2) * Gamma ((ν : ℂ) - lam)) =
      2 * K := by
    dsimp only [K, a, b]
    rw [show (lam : ℂ) + 1 / 2 + ((ν : ℂ) - lam) = ν + 1 / 2 by ring]
    ring
  rw [hN, hk, intervalIntegral.integral_congr_uIoo hP, intervalIntegral.integral_finsetSum hi,
    mul_sum, gegenbauerEvenBinomial]
  apply sum_congr rfl
  intro k _
  have hG : (∫ φ in (0 : ℝ)..(π / 2), g k φ) = betaIntegral (a + (k / 2 : ℕ)) b / 2 := by
    have h := (DLMF.Gamma.intervalIntegrable_and_betaIntegral_eq_sin_cos (ha' k) hb).2
    change _ = 2 * (∫ φ in (0 : ℝ)..(π / 2), g k φ) at h
    rw [h]
    ring
  rw [intervalIntegral.integral_const_mul, hG]
  by_cases hv : k % 2 = 0
  · simp only [p, hv, ↓reduceIte]
    have hQ := betaIntegral_pochhammer_shift ha hb (k / 2)
    have hAB : a + b = (ν : ℂ) + 1 / 2 := by dsimp only [a, b]; ring
    change K * betaIntegral (a + (k / 2 : ℕ)) b / pochhammer a (k / 2) =
      1 / pochhammer (a + b) (k / 2) at hQ
    rw [hAB] at hQ
    linear_combination (-(n.choose k : ℂ) * c ^ (n - k) *
      (c ^ 2 - 1) ^ (k / 2) * pochhammer (1 / 2) (k / 2)) * hQ
  · simp [p, hv]

end DLMF.OrthogonalPolynomials
