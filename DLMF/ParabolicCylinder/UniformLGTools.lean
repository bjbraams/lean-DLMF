/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.AsymptoticsZeros
public import DLMFMathlib.Analysis.ODE.LiouvilleGreenExpansion
public import DLMF.ParabolicCylinder.Uniform.ExpansionData
import DLMF.ParabolicCylinder.Basic.WeberEquation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Liouville–Green tools for the uniform expansion

Tools for Olver's uniform expansion of `U(-½μ², μt√2)` for `t > 1` in
`DLMF.ParabolicCylinder.UniformLG`: the Liouville–Green amplitude `A = (t²-1)^{-1/4}` and the
coefficients `A_s = u_s(t)/(t²-1)^{3s/2}` (DLMF 12.10.8) with their derivatives, the recursion
linking DLMF 12.10.11–12.10.12 to the Liouville–Green recursion, polynomial–power bounds, the
uniqueness of the recessive solution, a Borel-type lemma at infinity, and the large-`t` limit of
`U/(A e^{-μ²ξ})`.

## Main definitions

* `CylinderLiouvilleGreen.amplitude`: the Liouville–Green amplitude `A = (t²-1)^{-1/4}`.
* `CylinderLiouvilleGreen.coeff`: Olver's coefficient `A_s(t) = u_s(t)/(t²-1)^{3s/2}`
  (DLMF 12.10.8), real form.
* `CylinderLiouvilleGreen.limitCoeff`: `c_s = lim_{t→∞} A_s(t)`, the leading coefficient of `u_s`.
* `CylinderLiouvilleGreen.normalizer`: the real normalizing constant `h(μ)` (DLMF 12.10.15).

## Main results

* `CylinderLiouvilleGreen.recursion`: the polynomial recursions DLMF 12.10.11–12.10.12 in the
  Liouville–Green form `A² A_s'' + 2AA'A_s' + AA''A_s = 2A_{s+1}'`.
* `CylinderLiouvilleGreen.eq_mul_of_tendsto`: uniqueness of the recessive solution of
  `w'' = q w` on `(b, ∞)`, by a Wronskian argument.
* `CylinderLiouvilleGreen.exists_asymptotic`: Borel's lemma at infinity, a real function with a
  prescribed asymptotic series `∑ c_s u^{-s}`.
* `CylinderLiouvilleGreen.tendsto_coeff`: `A_s(t) → c_s` as `t → ∞`.
* `CylinderLiouvilleGreen.tendsto_U_div`: `U/(A e^{-μ²ξ}) → h(μ)` as `t → ∞` (from DLMF 12.9.1).

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent
open Polynomial

/-- A function with vanishing derivative on `(b, ∞)` is constant there. -/
theorem CylinderLiouvilleGreen.const_of_hasDerivAt_zero {b : ℝ} {f : ℝ → ℂ}
    (h : ∀ t, b < t → HasDerivAt f 0 t) :
    ∃ a, ∀ t, b < t → f t = a := by
  obtain ⟨a, ha⟩ := (isOpen_Ioi (a := b)).exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv)
  exact ⟨a, fun t ht => ha t ht⟩

/-- **Uniqueness of the recessive solution.** Let `U` (complex) and `W` (real, nonvanishing,
tending to `0`) solve `w'' = q w` on `(b, ∞)`. If `U / W` has a limit at `+∞`, then `U` is a
constant multiple of `W` on `(b, ∞)`. -/
theorem CylinderLiouvilleGreen.eq_mul_of_tendsto {b : ℝ} {q : ℝ → ℝ} {U U' : ℝ → ℂ} {W W' : ℝ → ℝ}
    (hU : ∀ t, b < t → HasDerivAt U (U' t) t) (hU' : ∀ t, b < t → HasDerivAt U' (q t * U t) t)
    (hW : ∀ t, b < t → HasDerivAt W (W' t) t) (hW' : ∀ t, b < t → HasDerivAt W' (q t * W t) t)
    (hW0 : ∀ t, b < t → W t ≠ 0) (hWl : Tendsto W atTop (𝓝 0)) {L : ℂ}
    (hl : Tendsto (fun t => U t / W t) atTop (𝓝 L)) :
    ∃ κ : ℂ, ∀ t, b < t → U t = κ * W t := by
  have hWc : ∀ t, b < t → HasDerivAt (fun s => (W s : ℂ)) (W' t) t := fun t ht =>
    (hW t ht).ofReal_comp
  have hWc' : ∀ t, b < t → HasDerivAt (fun s => (W' s : ℂ)) ((q t : ℂ) * W t) t := fun t ht => by
    simpa using (hW' t ht).ofReal_comp
  -- the Wronskian is constant
  obtain ⟨C, hC⟩ := CylinderLiouvilleGreen.const_of_hasDerivAt_zero (b := b)
    (f := fun t => U t * W' t - U' t * W t) (fun t ht => by
      have := ((hU t ht).mul (hWc' t ht)).sub ((hU' t ht).mul (hWc t ht))
      convert this using 1; ring)
  -- derivative of the quotient
  have hg : ∀ t, b < t → HasDerivAt (fun s => U s / W s) (-C * (((W t)^2)⁻¹ : ℝ)) t := by
    intro t ht
    have hw : (W t : ℂ) ≠ 0 := by exact_mod_cast hW0 t ht
    have := (hU t ht).div (hWc t ht) hw
    convert this using 1
    rw [← hC t ht]; push_cast; field_simp; ring
  by_cases hC0 : C = 0
  · obtain ⟨κ, hκ⟩ := CylinderLiouvilleGreen.const_of_hasDerivAt_zero (b := b)
        (f := fun s => U s / W s)
      (fun t ht => by simpa [hC0] using hg t ht)
    refine ⟨κ, fun t ht => ?_⟩
    have := hκ t ht
    have hw : (W t : ℂ) ≠ 0 := by exact_mod_cast hW0 t ht
    rw [← this]; field_simp
  · exfalso
    set η : ℝ := Real.sqrt ‖C‖ / 2 with hη
    have hCpos : 0 < ‖C‖ := norm_pos_iff.2 hC0
    have hηpos : 0 < η := by positivity
    have hd : Tendsto (fun t => U (t+1) / W (t+1) - U t / W t) atTop (𝓝 0) := by
      have h1 := hl.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
      simpa using h1.sub hl
    have hev1 : ∀ᶠ t in atTop, ‖U (t+1) / W (t+1) - U t / W t‖ < 1 :=
      (tendsto_order.1 (tendsto_norm.comp hd)).2 1 (by simp)
    have hev2 : ∀ᶠ s in atTop, |W s| < η :=
      (tendsto_order.1 (by simpa using hWl.abs)).2 η hηpos
    obtain ⟨T, hT⟩ := (hev1.and ((eventually_ge_atTop (b+1)).and
      (eventually_forall_ge_atTop.2 hev2))).exists_forall_of_atTop
    obtain ⟨h1, hTb, h3⟩ := hT T le_rfl
    -- FTC on `[T, T+1]`
    have hcont : ContinuousOn (fun s => ((W s)^2)⁻¹) (Icc T (T+1)) := by
      intro s hs
      have hs' : b < s := by linarith [hs.1]
      exact ((hW s hs').continuousAt.pow 2).inv₀ (pow_ne_zero 2 (hW0 s hs'))
        |>.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T) (b := T+1)
      (f := fun s => U s / W s) (f' := fun s => -C * ((((W s)^2)⁻¹ : ℝ) : ℂ))
      (fun s hs => hg s (by rw [uIcc_of_le (by linarith)] at hs; linarith [hs.1]))
      ((continuousOn_const.mul
          (continuous_ofReal.comp_continuousOn hcont)).intervalIntegrable_of_Icc
        (by linarith))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hFTC
    have hlow : (η^2)⁻¹ ≤ ∫ s in T..T+1, ((W s)^2)⁻¹ := by
      have := intervalIntegral.integral_mono_on (a := T) (b := T+1) (f := fun _ => (η^2)⁻¹)
        (g := fun s => ((W s)^2)⁻¹) (μ := volume) (by linarith) intervalIntegrable_const
        (hcont.intervalIntegrable_of_Icc (by linarith)) (fun s hs => by
          have hs' : b < s := by linarith [hs.1]
          have hw := hW0 s hs'
          have hlt := h3 s hs.1
          have : (W s)^2 < η^2 := by
            have := sq_abs (W s); nlinarith [abs_nonneg (W s)]
          exact inv_anti₀ (by positivity) this.le)
      simpa using this
    have hnorm : ‖U (T+1) / W (T+1) - U T / W T‖ = ‖C‖ * ∫ s in T..T+1, ((W s)^2)⁻¹ := by
      rw [← hFTC, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact intervalIntegral.integral_nonneg (by linarith) fun s _ => by positivity
    have hη2 : η^2 = ‖C‖ / 4 := by
      rw [hη, div_pow, Real.sq_sqrt hCpos.le]; norm_num
    have : 4 ≤ ‖C‖ * ∫ s in T..T+1, ((W s)^2)⁻¹ := by
      calc (4:ℝ) = ‖C‖ * (η^2)⁻¹ := by rw [hη2]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hCpos.le
    linarith [hnorm ▸ h1]

/-- **Borel's lemma at infinity** (real coefficients): every formal series `∑ c_s u^{-s}` is
the asymptotic expansion of some function, here a truncation `∑_{s<n(u)} c_s u^{-s}` with
`n(u)` the largest `n ≤ ⌊u⌋` for which `∑_{s<n} |c_s| ≤ u`. -/
theorem CylinderLiouvilleGreen.exists_asymptotic (c : ℕ → ℝ) : ∃ F : ℝ → ℝ, ∀ N : ℕ,
    (fun u : ℝ => F u - ∑ s ∈ Finset.range N, c s / u^s) =O[atTop] (fun u : ℝ => (u^N)⁻¹) := by
  classical
  let n : ℝ → ℕ := fun u => Nat.findGreatest (fun m => ∑ s ∈ Finset.range m, |c s| ≤ u) ⌊u⌋₊
  refine ⟨fun u => ∑ s ∈ Finset.range (n u), c s / u^s, fun N => ?_⟩
  refine IsBigO.of_bound (|c N| + 1) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (N:ℝ),
    eventually_ge_atTop (∑ s ∈ Finset.range N, |c s|)] with u hu1 huN huS
  have hu0 : 0 < u := by linarith
  have hP0 : ∑ s ∈ Finset.range 0, |c s| ≤ u := by simp; linarith
  have hspec : ∑ s ∈ Finset.range (n u), |c s| ≤ u :=
    Nat.findGreatest_spec (P := fun m => ∑ s ∈ Finset.range m, |c s| ≤ u) (Nat.zero_le _) hP0
  have hNn : N ≤ n u := Nat.le_findGreatest (Nat.le_floor huN) huS
  have hsplit : (∑ s ∈ Finset.range (n u), c s / u^s) - ∑ s ∈ Finset.range N, c s / u^s =
      ∑ s ∈ Finset.Ico N (n u), c s / u^s := by
    rw [← Finset.sum_range_add_sum_Ico _ hNn]; ring
  rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hu0]
  rcases Nat.lt_or_ge N (n u) with hlt | hge
  · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have h1 : |c N / u^N| = |c N| * (u^N)⁻¹ := by
      rw [abs_div, abs_pow, abs_of_pos hu0, div_eq_mul_inv]
    have h2 : |∑ s ∈ Finset.Ico (N+1) (n u), c s / u^s| ≤ (u^N)⁻¹ := by
      calc |∑ s ∈ Finset.Ico (N+1) (n u), c s / u^s|
          ≤ ∑ s ∈ Finset.Ico (N+1) (n u), |c s| * (u^(N+1))⁻¹ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
            rw [abs_div, abs_pow, abs_of_pos hu0, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hu1 (Finset.mem_Ico.1 hs).1)
        _ = (∑ s ∈ Finset.Ico (N+1) (n u), |c s|) * (u^(N+1))⁻¹ := by rw [Finset.sum_mul]
        _ ≤ u * (u^(N+1))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => Finset.mem_range.2 (Finset.mem_Ico.1 hs).2)
              (fun s _ _ => abs_nonneg _)).trans hspec) (by positivity)
        _ = (u^N)⁻¹ := by rw [pow_succ]; field_simp
    calc |c N / u^N + ∑ s ∈ Finset.Ico (N+1) (n u), c s / u^s|
        ≤ |c N| * (u^N)⁻¹ + (u^N)⁻¹ := (abs_add_le _ _).trans (by rw [h1]; linarith)
      _ = (|c N| + 1) * (u^N)⁻¹ := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity

/-- Combining real powers of a positive base. -/
theorem CylinderLiouvilleGreen.rpow_mul {y : ℝ} (hy : 0 < y) {a b c : ℝ} (h : a + b = c) :
    y ^ a * y ^ b = y ^ c := by
  rw [← Real.rpow_add hy, h]

/-- Derivative of `P(t) (t²-1)^c` on `t > 1`. -/
theorem CylinderLiouvilleGreen.hasDerivAt_poly_rpow (P : Polynomial ℝ) (c : ℝ)
    {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => P.eval t * (t^2-1) ^ c)
      (((derivative P).eval t * (t^2-1) + 2*c*t*P.eval t) * (t^2-1) ^ (c-1)) t := by
  have hy : 0 < t^2-1 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => t^2-1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have h2 := h1.rpow_const (p := c) (Or.inl hy.ne')
  have := (P.hasDerivAt t).mul h2
  convert this using 1
  have e : (t^2-1) ^ c = (t^2-1) * (t^2-1) ^ (c-1) := by
    conv_lhs => rw [show c = 1 + (c-1) by ring]
    rw [Real.rpow_add hy, Real.rpow_one]
  rw [e]; ring

/-- The Liouville–Green amplitude `A = (t²-1)^{-1/4}`. -/
@[expose]
def CylinderLiouvilleGreen.amplitude (t : ℝ) : ℝ := (t^2-1) ^ (-1/4:ℝ)
/-- `A'`. -/
@[expose]
def CylinderLiouvilleGreen.amplitudeDeriv (t : ℝ) : ℝ := -(t/2) * (t^2-1) ^ (-5/4:ℝ)
/-- `A''`. -/
@[expose]
def CylinderLiouvilleGreen.amplitudeDeriv2 (t : ℝ) : ℝ := (3*t^2+2)/4 * (t^2-1) ^ (-9/4:ℝ)

/-- Olver's coefficient `A_s(t) = u_s(t)/(t²-1)^{3s/2}` (DLMF 12.10.8), real form. -/
@[expose]
def CylinderLiouvilleGreen.coeff (s : ℕ) (t : ℝ) : ℝ := (parabolicCylinderOlverU s).eval t *
    (t^2-1) ^ (-(3*s/2:ℝ))
/-- `A_s'(t) = r_{s-1}(t)/(t²-1)^{(3s+2)/2}`. -/
@[expose]
def CylinderLiouvilleGreen.coeffDeriv (s : ℕ) (t : ℝ) : ℝ :=
  (parabolicCylinderOlverPair s).2.eval t * (t^2-1) ^ (-((3*s+2)/2:ℝ))
/-- `A_s''`. -/
@[expose]
def CylinderLiouvilleGreen.coeffDeriv2 (s : ℕ) (t : ℝ) : ℝ :=
  ((derivative (parabolicCylinderOlverPair s).2).eval t * (t^2-1) -
      (3*s+2)*t*(parabolicCylinderOlverPair s).2.eval t) *
    (t^2-1) ^ (-((3*s+4)/2):ℝ)

/-- `A' = -(t/2)(t²-1)^{-5/4}`. -/
theorem CylinderLiouvilleGreen.hasDerivAt_amplitude {t : ℝ} (ht : 1 < t) : HasDerivAt
    CylinderLiouvilleGreen.amplitude (CylinderLiouvilleGreen.amplitudeDeriv t) t := by
  have := CylinderLiouvilleGreen.hasDerivAt_poly_rpow 1 (-1/4) ht
  simp only [eval_one, one_mul, derivative_one, eval_zero, zero_mul, zero_add, mul_one] at this
  unfold CylinderLiouvilleGreen.amplitude CylinderLiouvilleGreen.amplitudeDeriv
  convert this using 1
  rw [show (-1/4:ℝ) - 1 = -5/4 by norm_num]; ring

/-- `A'' = (3t²+2)/4 · (t²-1)^{-9/4}`. -/
theorem CylinderLiouvilleGreen.hasDerivAt_amplitudeDeriv {t : ℝ} (ht : 1 < t) : HasDerivAt
    CylinderLiouvilleGreen.amplitudeDeriv (CylinderLiouvilleGreen.amplitudeDeriv2 t) t := by
  have hy : 0 < t^2-1 := by nlinarith
  have := CylinderLiouvilleGreen.hasDerivAt_poly_rpow (C (-1/2:ℝ) * X) (-5/4) ht
  unfold CylinderLiouvilleGreen.amplitudeDeriv CylinderLiouvilleGreen.amplitudeDeriv2
  convert this using 1
  · funext t; simp; ring
  · rw [show (-5/4:ℝ) - 1 = -9/4 by norm_num]
    simp only [eval_mul, eval_C, eval_X, derivative_mul, derivative_C, derivative_X, zero_mul,
      zero_add, mul_one]
    ring

/-- `A_s' ` from the Olver recursion (DLMF 12.10.11). -/
theorem CylinderLiouvilleGreen.olverU_eq (s : ℕ) :
    (X^2-1)*derivative (parabolicCylinderOlverU s)-C (3*(s:ℝ))*X*parabolicCylinderOlverU s =
        (parabolicCylinderOlverPair s).2 := by
  rcases s with _ | s
  · simp [parabolicCylinderOlverU, parabolicCylinderOlverPair]
  · have := (parabolicCylinderOlverU_spec s).1
    rw [parabolicCylinderOlverR] at this
    push_cast; exact this

/-- `A_s' = r_{s-1}(t)/(t²-1)^{(3s+2)/2}`, from DLMF 12.10.11. -/
theorem CylinderLiouvilleGreen.hasDerivAt_coeff (s : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (CylinderLiouvilleGreen.coeff s) (CylinderLiouvilleGreen.coeffDeriv s t) t := by
  have := CylinderLiouvilleGreen.hasDerivAt_poly_rpow (parabolicCylinderOlverU s) (-(3*s/2)) ht
  have he := congrArg (Polynomial.eval t) (CylinderLiouvilleGreen.olverU_eq s)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C] at he
  unfold CylinderLiouvilleGreen.coeff CylinderLiouvilleGreen.coeffDeriv
  convert this using 1
  rw [← he, show -(3*(s:ℝ)/2) - 1 = -((3*s+2)/2) by ring]; ring

/-- The derivative of `A_s'`. -/
theorem CylinderLiouvilleGreen.hasDerivAt_coeffDeriv (s : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (CylinderLiouvilleGreen.coeffDeriv s)
        (CylinderLiouvilleGreen.coeffDeriv2 s t) t := by
  have := CylinderLiouvilleGreen.hasDerivAt_poly_rpow (parabolicCylinderOlverPair s).2
      (-((3*s+2)/2)) ht
  unfold CylinderLiouvilleGreen.coeffDeriv CylinderLiouvilleGreen.coeffDeriv2
  convert this using 1
  rw [show -((3*(s:ℝ)+2)/2) - 1 = -((3*s+4)/2) by ring]; ring

/-- The second Olver polynomial of the pair is `r_s` (DLMF 12.10.12). -/
theorem CylinderLiouvilleGreen.olverPair_snd_succ (s : ℕ) : (parabolicCylinderOlverPair (s+1)).2 =
    C (1/8:ℝ)*(C 3*X^2+C 2)*(parabolicCylinderOlverPair s).1 - C
        (3/2*(s+1:ℝ))*X*(parabolicCylinderOlverPair s).2 +
      C (1/2:ℝ)*(X^2-1)*derivative (parabolicCylinderOlverPair s).2 := by
  rw [parabolicCylinderOlverPair]

/-- **The Liouville–Green recursion for Olver's coefficients**: with `A = (t²-1)^{-1/4}`,
`A² A_s'' + 2 A A' A_s' + A A'' A_s = 2 A_{s+1}'`. -/
theorem CylinderLiouvilleGreen.recursion (s : ℕ) {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t ^ 2 * CylinderLiouvilleGreen.coeffDeriv2 s t + 2 *
        CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t *
        CylinderLiouvilleGreen.coeffDeriv s t +
      CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv2 t *
          CylinderLiouvilleGreen.coeff s t = 2 * CylinderLiouvilleGreen.coeffDeriv (s+1) t := by
  have hy : 0 < t^2-1 := by nlinarith
  set y := t^2-1
  set Z := y ^ (-((3*(s:ℝ)+5)/2))
  have e1 : CylinderLiouvilleGreen.amplitude t ^ 2 * y ^ (-((3*(s:ℝ)+4)/2)) = Z := by
    rw [CylinderLiouvilleGreen.amplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    exact CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
  have e2 : CylinderLiouvilleGreen.amplitude t * y ^ (-5/4:ℝ) * y ^ (-((3*(s:ℝ)+2)/2)) = Z := by
    rw [CylinderLiouvilleGreen.amplitude,
        CylinderLiouvilleGreen.rpow_mul hy (c := -3/2) (by norm_num)]
    exact CylinderLiouvilleGreen.rpow_mul hy (by ring)
  have e3 : CylinderLiouvilleGreen.amplitude t * y ^ (-9/4:ℝ) * y ^ (-(3*(s:ℝ)/2)) = Z := by
    rw [CylinderLiouvilleGreen.amplitude,
        CylinderLiouvilleGreen.rpow_mul hy (c := -5/2) (by norm_num)]
    exact CylinderLiouvilleGreen.rpow_mul hy (by ring)
  have e4 : y ^ (-((3*((s+1:ℕ):ℝ)+2)/2)) = Z := by simp only [Z]; congr 1; push_cast; ring
  have hp := congrArg (Polynomial.eval t) (CylinderLiouvilleGreen.olverPair_snd_succ s)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C] at hp
  simp only [CylinderLiouvilleGreen.coeffDeriv2, CylinderLiouvilleGreen.coeffDeriv,
      CylinderLiouvilleGreen.coeff, CylinderLiouvilleGreen.amplitudeDeriv,
      CylinderLiouvilleGreen.amplitudeDeriv2]
  rw [e4, hp]
  have : parabolicCylinderOlverU s = (parabolicCylinderOlverPair s).1 := rfl
  rw [this]
  linear_combination
    ((derivative (parabolicCylinderOlverPair s).2).eval t * y -
        (3*s+2)*t*(parabolicCylinderOlverPair s).2.eval t) * e1 +
    (-t * (parabolicCylinderOlverPair s).2.eval t) * e2 + ((3*t^2+2)/4 * (parabolicCylinderOlverPair
        s).1.eval t) * e3

/-- `ξ' = √(t²-1)` (DLMF 12.10.7). -/
theorem CylinderLiouvilleGreen.hasDerivAt_xi {t : ℝ} (ht : 1 < t) :
    HasDerivAt parabolicCylinderXi (Real.sqrt (t^2-1)) t := by
  have hy : 0 < t^2-1 := by nlinarith
  set r := Real.sqrt (t^2-1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hy
  have hr2 : r^2 = t^2-1 := Real.sq_sqrt hy.le
  have h1 : HasDerivAt (fun t : ℝ => t^2-1) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (t^2-1)) (2*t / (2 * r)) t := h1.sqrt hy.ne'
  have htr : 0 < t + r := by linarith
  have hl : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t^2-1)))
      ((1 + 2*t/(2*r)) / (t + r)) t :=
    ((hasDerivAt_id t).add hs).log htr.ne'
  have := (((hasDerivAt_id t).mul hs).sub hl).div_const 2
  have e : parabolicCylinderXi = fun x => ((((id : ℝ → ℝ) * fun t : ℝ => Real.sqrt (t^2-1)) -
      fun t : ℝ => Real.log (t + Real.sqrt (t^2-1))) : ℝ → ℝ) x / 2 := by
    funext x; simp [parabolicCylinderXi]
  rw [e]
  convert this using 1
  simp only [id]
  field_simp
  rw [← hr]
  nlinarith [hr2]

/-- `A⁻² = √(t²-1)`. -/
theorem CylinderLiouvilleGreen.amplitude_sq_recip {t : ℝ} (ht : 1 < t) :
    (CylinderLiouvilleGreen.amplitude t ^ 2)⁻¹ = Real.sqrt (t^2-1) := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderLiouvilleGreen.amplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_neg hy.le,
    Real.sqrt_eq_rpow]
  norm_num

/-- `A⁻⁴ = t²-1`. -/
theorem CylinderLiouvilleGreen.amplitude_pow_four_recip {t : ℝ} (ht : 1 < t) :
    (CylinderLiouvilleGreen.amplitude t ^ 4)⁻¹ = t^2-1 := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderLiouvilleGreen.amplitude, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_neg hy.le]
  norm_num

/-- `A(t) > 0` for `t > 1`. -/
theorem CylinderLiouvilleGreen.amplitude_pos {t : ℝ} (ht : 1 < t) : 0 <
    CylinderLiouvilleGreen.amplitude t := by
  have hy : 0 < t^2-1 := by nlinarith
  exact Real.rpow_pos_of_pos hy _

/-- A polynomial bound for `t ≥ 1`. -/
theorem CylinderLiouvilleGreen.abs_eval_le (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree ≤ d)
    {t : ℝ} (ht : 1 ≤ t) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (d+1), |P.coeff i|) * t^d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0:ℝ) < t)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.lt_succ_iff.1
    (Finset.mem_range.1 hi))) (abs_nonneg _)

/-- `|P(t)| (t²-1)^{-e} ≤ K t^{d-2e}` for `t ≥ c > 1`. -/
theorem CylinderLiouvilleGreen.poly_rpow_bound (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) {e c : ℝ}
    (he : 0 ≤ e) (hc : 1 < c) : ∃ K, 0 ≤ K ∧ ∀ t, c ≤ t →
      |P.eval t * (t^2-1) ^ (-e)| ≤ K * t ^ ((d:ℝ) - 2*e) := by
  set S := ∑ i ∈ Finset.range (d+1), |P.coeff i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc2 : 0 < 1 - 1/c^2 := by
    have : 1/c^2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  refine ⟨S * (1 - 1/c^2) ^ (-e), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hy : (1 - 1/c^2) * t^2 ≤ t^2-1 := by
    have : 1 ≤ t^2/c^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have : t^2/c^2 = t^2 * (1/c^2) := by ring
    nlinarith
  have hy0 : 0 < (1 - 1/c^2) * t^2 := by positivity
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hy0 hy) _)]
  have h1 := CylinderLiouvilleGreen.abs_eval_le P hd (by linarith : 1 ≤ t)
  have h2 : (t^2-1) ^ (-e) ≤ ((1 - 1/c^2) * t^2) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos hy0 hy (by linarith)
  have h3 : ((1 - 1/c^2) * t^2) ^ (-e) = (1 - 1/c^2) ^ (-e) * t ^ (-2*e) := by
    rw [Real.mul_rpow hc2.le (by positivity)]
    congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
    push_cast; ring_nf
  have h4 : (t:ℝ) ^ d * t ^ (-2*e) = t ^ ((d:ℝ) - 2*e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; ring_nf
  calc |P.eval t| * (t^2-1) ^ (-e) ≤ (S * t^d) * (((1 - 1/c^2) * t^2) ^ (-e)) :=
        mul_le_mul h1 h2 (Real.rpow_pos_of_pos (lt_of_lt_of_le hy0 hy) _).le (by positivity)
    _ = S * (1 - 1/c^2) ^ (-e) * t ^ ((d:ℝ) - 2*e) := by rw [h3, ← h4]; ring

/-- Integrability of `|P(t)|(t²-1)^{-e}` on `(c,∞)`, `c > 1`, when `d - 2e < -1`. -/
theorem CylinderLiouvilleGreen.integrableOn_poly_rpow (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) {e c : ℝ}
    (he : 0 ≤ e) (hde : (d:ℝ) - 2*e < -1) (hc : 1 < c) :
    IntegrableOn (fun t => |P.eval t * (t^2-1) ^ (-e)|) (Ioi c) := by
  obtain ⟨K, hK, hb⟩ := CylinderLiouvilleGreen.poly_rpow_bound P hd he hc
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hde (by linarith)).const_mul K) ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have hy : 0 < t^2-1 := by have : c < t := ht; nlinarith
    exact ((P.continuous.continuousAt.mul
        ((continuousAt_id.pow 2).sub continuousAt_const |>.rpow_const
      (Or.inl hy.ne'))).abs).continuousWithinAt
  · rw [Real.norm_eq_abs, abs_abs]; exact hb t (le_of_lt ht)

/-- Tail bound for `|P(t)|(t²-1)^{-e}`: `∫_x^∞ ≤ K x^{d-2e+1}/(-(d-2e+1))` for `x ≥ c > 1`. -/
theorem CylinderLiouvilleGreen.tail_poly_rpow (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) {e c : ℝ}
    (he : 0 ≤ e) (hde : (d:ℝ) - 2*e < -1) (hc : 1 < c) : ∃ K, 0 ≤ K ∧ ∀ x, c ≤ x →
      ∫ t in Ioi x, |P.eval t * (t^2-1) ^ (-e)| ≤ K * x ^ ((d:ℝ) - 2*e + 1) := by
  obtain ⟨K, hK, hb⟩ := CylinderLiouvilleGreen.poly_rpow_bound P hd he hc
  refine ⟨K / (-((d:ℝ) - 2*e + 1)), div_nonneg hK (by linarith), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  calc ∫ t in Ioi x, |P.eval t * (t^2-1) ^ (-e)| ≤ ∫ t in Ioi x, K * t ^ ((d:ℝ) - 2*e) := by
        refine setIntegral_mono_on
            ((CylinderLiouvilleGreen.integrableOn_poly_rpow P hd he hde hc).mono_set
          (Ioi_subset_Ioi hx)) ((integrableOn_Ioi_rpow_of_lt hde hx0).const_mul K)
          measurableSet_Ioi fun t ht => hb t (hx.trans (le_of_lt ht))
    _ = K / (-((d:ℝ) - 2*e + 1)) * x ^ ((d:ℝ) - 2*e + 1) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hde hx0]; field_simp

/-- The parity–degree class bounds the degree. -/
theorem HasParityDegreeSupport.natDegree_le {e D : ℕ} {f : Polynomial ℝ}
    (hf : HasParityDegreeSupport e D f) :
    f.natDegree ≤ D :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    by_contra h; have := (hf n h).2; exact absurd hn (not_lt.2 (by exact_mod_cast this))

/-- `deg u_s ≤ 3s`. -/
theorem CylinderLiouvilleGreen.natDegree_olverU (s : ℕ) : (parabolicCylinderOlverU s).natDegree ≤
    3*s :=
  HasParityDegreeSupport.natDegree_le (CylinderLiouvilleGreen.olverPair_inv s).1

/-- `deg r_{s} ≤ 3s+2`, i.e. `deg (parabolicCylinderOlverPair (s+1)).2 ≤ 3s+2`. -/
theorem CylinderLiouvilleGreen.natDegree_olverPair_snd (s : ℕ) :
    (parabolicCylinderOlverPair (s+1)).2.natDegree ≤ 3*s+2 := by
  rw [CylinderLiouvilleGreen.olverPair_snd_succ]
  exact HasParityDegreeSupport.natDegree_le
      (CylinderLiouvilleGreen.r_hasParityDegreeSupport (CylinderLiouvilleGreen.olverPair_inv s).1
      (CylinderLiouvilleGreen.olverPair_inv s).2)

/-- `P(t)/t^d → coeff_d P` when `deg P ≤ d`. -/
theorem CylinderLiouvilleGreen.tendsto_eval_div_pow (P : Polynomial ℝ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    Tendsto (fun t => P.eval t / t^d) atTop (𝓝 (P.coeff d)) := by
  have e : ∀ᶠ t in atTop, P.eval t / t^d =
      ∑ i ∈ Finset.range (d+1), P.coeff i * (if i = d then 1 else (t^(d-i))⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    split_ifs with h
    · subst h; field_simp
    · have : t^d = t^i * t^(d-i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [this]; field_simp
  refine Tendsto.congr' (EventuallyEq.symm e) ?_
  have : P.coeff d = ∑ i ∈ Finset.range (d+1), P.coeff i * (if i = d then 1 else 0) := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  rw [this]
  refine tendsto_finsetSum _ fun i hi => (tendsto_const_nhds.mul ?_)
  split_ifs with h
  · exact tendsto_const_nhds
  · have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact (tendsto_pow_atTop (by omega : d - i ≠ 0)).inv_tendsto_atTop

/-- The limit `c_s = lim_{t→∞} A_s(t)`, the coefficient of `t^{3s}` in `u_s`. -/
@[expose]
def CylinderLiouvilleGreen.limitCoeff (s : ℕ) : ℝ := (parabolicCylinderOlverU s).coeff (3*s)

/-- `t²/(t²-1) → 1`. -/
theorem CylinderLiouvilleGreen.tendsto_sq_div : Tendsto (fun t : ℝ => t^2/(t^2-1)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1/(1 - (t^2)⁻¹)) atTop (𝓝 (1/(1-0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)) (by norm_num)
  rw [show (1:ℝ)/(1-0) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have : t^2 ≠ 0 := by positivity
  have : t^2 - 1 ≠ 0 := by nlinarith
  field_simp

/-- `A_s(t) → c_s` as `t → ∞`. -/
theorem CylinderLiouvilleGreen.tendsto_coeff (s : ℕ) : Tendsto (CylinderLiouvilleGreen.coeff s)
    atTop (𝓝 (CylinderLiouvilleGreen.limitCoeff s)) := by
  have h1 := CylinderLiouvilleGreen.tendsto_eval_div_pow (parabolicCylinderOlverU s)
      (CylinderLiouvilleGreen.natDegree_olverU s)
  have h2 : Tendsto (fun t : ℝ => (t^2/(t^2-1)) ^ (3*s/2:ℝ)) atTop (𝓝 1) := by
    have := CylinderLiouvilleGreen.tendsto_sq_div.rpow_const (p := 3*s/2) (Or.inl one_ne_zero)
    simpa using this
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hy : 0 < t^2-1 := by nlinarith
  have ht0 : 0 < t := by linarith
  rw [CylinderLiouvilleGreen.coeff, Real.div_rpow (by positivity) hy.le, Real.rpow_neg hy.le,
    show (t^2) ^ (3*(s:ℝ)/2) = t ^ (3*s) by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast]; push_cast; ring_nf]
  have : t ^ (3*s) ≠ 0 := by positivity
  field_simp

/-- `A(t) → 0` as `t → ∞`. -/
theorem CylinderLiouvilleGreen.tendsto_amplitude : Tendsto CylinderLiouvilleGreen.amplitude
    atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^2-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have := (tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).comp h
  refine this.congr fun t => ?_
  simp [CylinderLiouvilleGreen.amplitude, Function.comp]; ring_nf

/-- `√(t²-1)/t → 1`. -/
theorem CylinderLiouvilleGreen.tendsto_sqrt_div : Tendsto (fun t : ℝ => Real.sqrt (t^2-1) / t)
    atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => Real.sqrt (1 - (t^2)⁻¹)) atTop (𝓝 (Real.sqrt (1 - 0))) :=
    (tendsto_const_nhds.sub ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop)).sqrt
  rw [sub_zero, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  rw [show 1 - (t^2)⁻¹ = (t^2-1)/t^2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq ht0.le]

/-- The real normalizing constant `h(μ)` of DLMF 12.10.15. -/
@[expose]
def CylinderLiouvilleGreen.normalizer (μ : ℝ) : ℝ := 2 ^ (-μ^2/4-1/4) * Real.exp (-μ^2/4) *
    μ ^ (μ^2/2-1/2)

/-- `h(μ) > 0`. -/
theorem CylinderLiouvilleGreen.normalizer_pos {μ : ℝ} (hμ : 0 < μ) : 0 <
    CylinderLiouvilleGreen.normalizer μ := by unfold CylinderLiouvilleGreen.normalizer; positivity

/-- `parabolicCylinderH μ` is the real number `h(μ)` for `μ > 0`. -/
theorem CylinderLiouvilleGreen.parabolicCylinderH_eq {μ : ℝ} (hμ : 0 < μ) : parabolicCylinderH μ =
    (CylinderLiouvilleGreen.normalizer μ : ℂ) := by
  unfold parabolicCylinderH CylinderLiouvilleGreen.normalizer
  push_cast
  rw [Complex.ofReal_cpow (by norm_num), Complex.ofReal_cpow hμ.le]
  push_cast; ring_nf

/-- `log(μ t √2) = log μ + log t + ½ log 2` and `(μ t √2)² = 2 μ² t²` for `μ, t > 0`. -/
theorem CylinderLiouvilleGreen.log_mul_mul_sqrt_two {μ t : ℝ} (hμ : 0 < μ) (ht0 : 0 < t) :
    Real.log (μ*t*Real.sqrt 2) = Real.log μ + Real.log t + 1/2 * Real.log 2 ∧
      (μ*t*Real.sqrt 2)^2 = 2*μ^2*t^2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by rw [mul_pow, mul_pow, hs2]; ring⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hμ.ne' ht0.ne',
    Real.log_sqrt (by norm_num)]; ring

/-- **The normalization at infinity**: `e^{z²/4} z^{a+1/2} A(t) e^{-μ²ξ(t)} → 1/h(μ)` as
`t → ∞`, where `z = μ t √2`, `a = -μ²/2`. -/
theorem CylinderLiouvilleGreen.tendsto_normalization {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => Real.exp ((μ*t*Real.sqrt 2)^2/4) * (μ*t*Real.sqrt 2) ^ (1/2-μ^2/2) *
      CylinderLiouvilleGreen.amplitude t *
          Real.exp (-(μ^2 * parabolicCylinderXi t))) atTop (𝓝 (CylinderLiouvilleGreen.normalizer
              μ)⁻¹) := by
  set p : ℝ := 1/2-μ^2/2
  set C₀ : ℝ := p * Real.log μ + p/2 * Real.log 2 + μ^2/2 * Real.log 2
  set r : ℝ → ℝ := fun t => Real.sqrt (t^2-1)
  set E : ℝ → ℝ := fun t => μ^2/2 * (1 / (1 + r t / t)) + C₀ + 1/4 * Real.log (t^2/(t^2-1)) +
    μ^2/2 * Real.log ((1 + r t / t)/2)
  have hlim : Tendsto E atTop (𝓝 (μ^2/2 * (1/(1+1)) + C₀ + 1/4 * Real.log 1 +
      μ^2/2 * Real.log ((1+1)/2))) := by
    have hq := CylinderLiouvilleGreen.tendsto_sqrt_div
    refine ((((tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_const_nhds.add hq)
      (by norm_num))).add tendsto_const_nhds).add (tendsto_const_nhds.mul
      (CylinderLiouvilleGreen.tendsto_sq_div.log one_ne_zero))).add (tendsto_const_nhds.mul
      (((tendsto_const_nhds.add hq).div_const 2).log (by norm_num))))
  have hval : μ^2/2 * (1/(1+1)) + C₀ + 1/4 * Real.log 1 + μ^2/2 * Real.log ((1+1)/2) =
      Real.log (CylinderLiouvilleGreen.normalizer μ)⁻¹ := by
    rw [Real.log_inv, CylinderLiouvilleGreen.normalizer,
        Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow hμ, Real.log_exp]
    simp only [C₀, p]; norm_num; ring
  rw [hval] at hlim
  have := (Real.continuous_exp.tendsto _).comp hlim
  rw [Real.exp_log (inv_pos.2 (CylinderLiouvilleGreen.normalizer_pos hμ))] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hy : 0 < t^2-1 := by nlinarith
  have hr0 : 0 < r t := Real.sqrt_pos.2 hy
  have hr2 : r t ^ 2 = t^2-1 := Real.sq_sqrt hy.le
  have hz : 0 < μ*t*Real.sqrt 2 := by positivity
  simp only [Function.comp, CylinderLiouvilleGreen.amplitude]
  rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  simp only [E, C₀, parabolicCylinderXi]
  have e1 : 1 / (1 + r t / t) = t^2 - t * r t := by
    field_simp
    nlinarith [hr2]
  have e2 : Real.log ((1 + r t / t)/2) = Real.log (t + r t) - Real.log 2 - Real.log t := by
    rw [show (1 + r t / t)/2 = (t + r t)/(2*t) by field_simp, Real.log_div (by positivity)
      (by positivity), Real.log_mul (by norm_num) ht0.ne']; ring
  have e3 : Real.log (t^2/(t^2-1)) = 2 * Real.log t - Real.log (t^2-1) := by
    rw [Real.log_div (by positivity) hy.ne', Real.log_pow]; push_cast; ring
  obtain ⟨e4, e5⟩ := CylinderLiouvilleGreen.log_mul_mul_sqrt_two hμ ht0
  rw [e1, e2, e3, e4, e5]
  simp only [r]
  ring

/-- The positive real axis tends to infinity inside every sector. -/
theorem CylinderLiouvilleGreen.tendsto_sector {α : ℝ} (hα : 0 ≤ α) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => ((μ*t*Real.sqrt 2 : ℝ) : ℂ)) atTop (sector α) := by
  have hm : 0 < μ * Real.sqrt 2 := by positivity
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have : Tendsto (fun t : ℝ => μ * Real.sqrt 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop hm
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; ring
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hx : 0 < μ*t*Real.sqrt 2 := by positivity
    refine ⟨by exact_mod_cast hx.ne', ?_⟩
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; exact hα

/-- `z⁻² → 0` along every sector filter. -/
theorem CylinderLiouvilleGreen.tendsto_zpow_neg_two_sector (α : ℝ) :
    Tendsto (fun z : ℂ => z ^ (-(2*(1:ℕ):ℤ))) (sector α) (𝓝 0) := by
  have : Tendsto (fun z : ℂ => ‖z‖) (sector α) atTop :=
    tendsto_comap.mono_left inf_le_left
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h2 := (tendsto_pow_atTop (two_ne_zero)).comp this |>.inv_tendsto_atTop
  refine h2.congr fun z => ?_
  simp

/-- **The normalization of `U` at infinity** (from DLMF 12.9.1): for fixed `μ > 0`,
`U(-μ²/2, μ t √2) / (A(t) e^{-μ² ξ(t)}) → h(μ)` as `t → ∞`. -/
theorem CylinderLiouvilleGreen.tendsto_U_div {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) /
      ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) : ℂ))
          atTop
          (𝓝 (parabolicCylinderH μ)) := by
  set a : ℂ := -(μ:ℂ)^2/2
  have hO := parabolicCylinderU_sector_asymptotic a (δ := π/4) (by positivity) 1
  have hz2 : Tendsto (fun z : ℂ => z ^ (-(2*(1:ℕ):ℤ))) (sector (3*π/4-π/4)) (𝓝 0) :=
    CylinderLiouvilleGreen.tendsto_zpow_neg_two_sector _
  have hE := (hO.trans_tendsto hz2).add_const 1
  simp only [zero_add, Finset.sum_range_one] at hE
  have hE' : Tendsto (fun z : ℂ => cexp (z^2/4) * z^(a+1/2) * parabolicCylinderU a z)
      (sector (3*π/4-π/4))
      (𝓝 1) := by
    refine hE.congr fun z => ?_
    simp [parabolicCylinderUTerm, pochhammer_zero]
  have hT := hE'.comp (CylinderLiouvilleGreen.tendsto_sector (α := 3*π/4-π/4)
      (by linarith [Real.pi_pos]) hμ)
  have hR := (Complex.continuous_ofReal.tendsto _).comp
      (CylinderLiouvilleGreen.tendsto_normalization hμ)
  have hRne : ((CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) ≠ 0 :=
      inv_ne_zero (CylinderLiouvilleGreen.normalizer_pos hμ).ne'
  have := hT.div hR (by exact_mod_cast hRne)
  rw [CylinderLiouvilleGreen.parabolicCylinderH_eq hμ, show (CylinderLiouvilleGreen.normalizer μ :
      ℂ) = 1 /
      (((CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) by
    push_cast; field_simp]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hx : 0 < μ*t*Real.sqrt 2 := by have : 0 < t := by linarith
                                      positivity
  have hcp : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) = (((μ*t*Real.sqrt 2)^(1/2-μ^2/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; congr 1; simp only [a]; push_cast; ring
  have hp : 0 < (μ*t*Real.sqrt 2)^(1/2-μ^2/2) := Real.rpow_pos_of_pos hx _
  have hA : 0 < CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) :=
    mul_pos (CylinderLiouvilleGreen.amplitude_pos ht) (Real.exp_pos _)
  have hden : ((Real.exp ((μ*t*Real.sqrt 2)^2/4) * (μ*t*Real.sqrt 2)^(1/2-μ^2/2) *
      CylinderLiouvilleGreen.amplitude t *
      Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) : ℂ) = cexp (((μ*t*Real.sqrt 2 : ℝ) : ℂ)^2/4) *
      ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) *
          ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) : ℂ)
              := by
    rw [hcp]; push_cast; ring
  have hp' : ((μ*t*Real.sqrt 2 : ℝ):ℂ)^(a+1/2) ≠ 0 := by rw [hcp]; exact_mod_cast hp.ne'
  have hA' : ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) :
      ℂ) ≠ 0 := by
      exact_mod_cast hA.ne'
  have he : cexp (((μ*t*Real.sqrt 2 : ℝ) : ℂ)^2/4) ≠ 0 := Complex.exp_ne_zero _
  simp only [Function.comp, Pi.div_apply]
  rw [hden, mul_div_mul_left _ _ (mul_ne_zero he hp')]
  push_cast; ring

/-- Continuity of `P(t) (t²-1)^c` on `(1, ∞)`. -/
theorem CylinderLiouvilleGreen.continuousOn_poly_rpow (P : Polynomial ℝ) (c : ℝ) :
    ContinuousOn (fun t => P.eval t * (t^2-1) ^ c) (Ioi 1) := fun _t ht =>
  ((CylinderLiouvilleGreen.hasDerivAt_poly_rpow P c ht).continuousAt).continuousWithinAt

/-- Continuity of `A''` on `(1, ∞)`. -/
theorem CylinderLiouvilleGreen.continuousOn_amplitudeDeriv2 : ContinuousOn
    CylinderLiouvilleGreen.amplitudeDeriv2 (Ioi 1) := by
  have := CylinderLiouvilleGreen.continuousOn_poly_rpow (C (3/4:ℝ) * X^2 + C (1/2:ℝ)) (-9/4)
  refine this.congr fun t _ => ?_
  simp only [CylinderLiouvilleGreen.amplitudeDeriv2, eval_add, eval_mul, eval_C,
      eval_pow, eval_X]; ring

/-- Continuity of `A_s''` on `(1, ∞)`. -/
theorem CylinderLiouvilleGreen.continuousOn_coeffDeriv2 (s : ℕ) : ContinuousOn
    (CylinderLiouvilleGreen.coeffDeriv2 s) (Ioi 1) := by
  have := CylinderLiouvilleGreen.continuousOn_poly_rpow
    (derivative (parabolicCylinderOlverPair s).2 * (X^2 - 1) - C (3*(s:ℝ)+2) * X *
        (parabolicCylinderOlverPair s).2)
    (-((3*s+4)/2))
  refine this.congr fun t _ => ?_
  simp [CylinderLiouvilleGreen.coeffDeriv2]

end DLMF.Confluent
