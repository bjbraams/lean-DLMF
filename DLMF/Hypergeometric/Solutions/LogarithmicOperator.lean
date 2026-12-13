/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Solutions.Equation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Gauss operator on logarithmic series

The Gauss operator applied to power series times logarithms.

## Main definitions

* `logSing`: the pole part of the logarithmic solutions (DLMF 15.10.8–15.10.10).

## Main results

* `gaussOperator_mul_log`: the Gauss operator on `F · log`.
* `gaussOperator_logSolution`: a logarithmic solution from the recurrence for its coefficients.
* `wronskian_logSolution_ne_zero`: the Wronskian of `₂F₁(a,b;n;z)` and a logarithmic solution
  does not vanish.

-/

public section

open Complex Filter

open scoped Real Topology

noncomputable section

namespace DLMF.Hypergeometric

/-! ### Logarithmic solutions for integral `c` (DLMF 15.10.8–10) -/

section LogSolutions

open FormalMultilinearSeries
open scoped ENNReal

/-- The Gauss operator applied to a power series `f = ∑ cₙ zⁿ` on a ball about `0`, coefficientwise:
`(gaussOperator a b d f)(z) = ∑ ((n + 1)(d + n) c_{n+1} - (n + a)(n + b) cₙ) zⁿ`. -/
theorem hasSum_gaussOperator_of_hasFPowerSeriesOnBall {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 r) (a b d : ℂ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) r) :
    HasSum (fun n : ℕ => ((n + 1) * (d + n) * c (n + 1) - (n + a) * (n + b) * c n) * z ^ n)
      (gaussOperator a b d f z) := by
  have h0 := h.hasSum_mul_pow hz
  have h1 := h.deriv_ofScalars.hasSum_mul_pow hz
  have hz1 := h.hasSum_z_mul_deriv hz
  have hz2 := h.deriv_ofScalars.hasSum_z_mul_deriv hz
  have hzz2 : HasSum (fun n : ℕ => (n : ℂ) * (n - 1) * c n * z ^ n)
      (z ^ 2 * deriv (deriv f) z) := by
    have hs : HasSum (fun n : ℕ =>
        (n + 1 : ℂ) * ((n + 1 : ℂ) - 1) * c (n + 1) * z ^ n)
        (z * deriv (deriv f) z) := by
      convert hz2 using 1
      funext n
      ring
    have ht := HasSum.mul_pow_shift (c := fun n => (n : ℂ) * (n - 1) * c n)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hs) (by simp)
    convert ht using 1
    ring
  have hall := ((hz2.add (h1.mul_left d)).sub (hzz2.add (hz1.mul_left (a + b + 1)))).sub
    (h0.mul_left (a * b))
  convert hall using 1
  · funext n; ring
  · simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero]; ring

/-- The Gauss operator on `F · log`. -/
theorem gaussOperator_mul_log {a b c : ℂ} {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z)
    (hz : z ∈ slitPlane) :
    gaussOperator a b c (fun v => F v * log v) z =
      log z * gaussOperator a b c F z + (2 * (1 - z) * deriv F z + (c - 1) * F z / z -
        (a + b) * F z) := by
  have hz0 := slitPlane_ne_zero hz
  have hd : deriv (fun v => F v * log v) =ᶠ[𝓝 z] fun v => deriv F v * log v + F v * v⁻¹ := by
    filter_upwards [hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hz] with v hv hvs
    exact (hv.differentiableAt.hasDerivAt.mul (hasDerivAt_log hvs)).deriv
  have hdd : deriv (deriv (fun v => F v * log v)) z =
      deriv (deriv F) z * log z + deriv F z * z⁻¹ + (deriv F z * z⁻¹ + F z * (-(z ^ 2)⁻¹)) := by
    rw [hd.deriv_eq]
    have h := (hF.deriv.differentiableAt.hasDerivAt.mul (hasDerivAt_log hz)).add
      (hF.differentiableAt.hasDerivAt.mul (hasDerivAt_inv hz0))
    exact h.deriv
  simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hdd, hd.eq_of_nhds]
  field_simp
  ring

/-- For `v ≠ 0`, the derivative of `w ↦ w⁻ᵖ` at `v` is `-p v^{-(p+1)}`. -/
theorem hasDerivAt_recip_pow (p : ℕ) {v : ℂ} (hv : v ≠ 0) :
    HasDerivAt (fun w : ℂ => w⁻¹ ^ p) (-(p : ℂ) * v⁻¹ ^ (p + 1)) v := by
  have h := (hasDerivAt_inv hv).pow p
  refine h.congr_deriv ?_
  rcases p with _ | p
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [show v⁻¹ ^ (p + 1 + 1) = v⁻¹ ^ p * (v ^ 2)⁻¹ by rw [← inv_pow v 2, ← pow_add]]
    push_cast
    ring

/-- The pole part of the logarithmic solutions (DLMF 15.10.8–10). -/
@[expose]
def logSing (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n - 1),
    ((n - 1).factorial : ℂ) * (j.factorial : ℂ) /
      (((n - j - 2).factorial : ℂ) * pochhammer (1 - a) (j + 1) * pochhammer (1 - b) (j + 1)) *
          ((-z)⁻¹) ^ (j + 1)

/-- For `c = n ≥ 1`, the Gauss operator maps the pole part `logSing` to `(n - 1)/z`. -/
theorem gaussOperator_logSing {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (ha : pochhammer (1 - a) (n - 1) ≠ 0) (hb : pochhammer (1 - b) (n - 1) ≠ 0)
        {z : ℂ} (hz : z ≠ 0) :
    gaussOperator a b n (logSing a b n) z = (n - 1) / z := by
  set e : ℕ → ℂ := fun j => ((n - 1).factorial : ℂ) * (j.factorial : ℂ) /
      (((n - j - 2).factorial : ℂ) * pochhammer (1 - a) (j + 1) *
          pochhammer (1 - b) (j + 1)) with he
  set σ : ℕ → ℂ := fun j => e j * (-1) ^ (j + 1) with hσ
  have hS : logSing a b n = fun v => ∑ j ∈ Finset.range (n - 1), σ j * v⁻¹ ^ (j + 1) := by
    funext v
    simp only [logSing, hσ, he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow]
    ring
  have hS1 : ∀ v : ℂ, v ≠ 0 → HasDerivAt (logSing a b n)
      (∑ j ∈ Finset.range (n - 1), σ j * (-((j + 1 : ℕ) : ℂ) * v⁻¹ ^ (j + 2))) v := by
    intro v hv
    rw [hS]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_recip_pow (j + 1) hv).const_mul (σ j)
  have hS2 : HasDerivAt
      (fun v => ∑ j ∈ Finset.range (n - 1), σ j * (-((j + 1 : ℕ) : ℂ) * v⁻¹ ^ (j + 2)))
      (∑ j ∈ Finset.range (n - 1), σ j *
          (-((j + 1 : ℕ) : ℂ) * (-((j + 2 : ℕ) : ℂ) * z⁻¹ ^ (j + 3))))
      z :=
    HasDerivAt.fun_sum fun j _ => ((hasDerivAt_recip_pow (j + 2) hz).const_mul _).const_mul (σ j)
  have hev : deriv (logSing a b n) =ᶠ[𝓝 z]
      fun v => ∑ j ∈ Finset.range (n - 1), σ j * (-((j + 1 : ℕ) : ℂ) * v⁻¹ ^ (j + 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with v hv
    exact (hS1 v hv).deriv
  simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [hev.deriv_eq, hS2.deriv, (hS1 z hz).deriv, hS]
  set u := z⁻¹ with hu
  have hzu : z * u = 1 := mul_inv_cancel₀ hz
  set t : ℕ → ℂ := fun j => if j < n - 1 then σ j * (j + 1 - a) * (j + 1 - b) * u ^ (j + 1) else 0
    with ht
  have hterm : ∀ j ∈ Finset.range (n - 1),
      z * (1 - z) * (σ j * (-((j + 1 : ℕ) : ℂ) * (-((j + 2 : ℕ) : ℂ) * u ^ (j + 3)))) +
        (n - (a + b + 1) * z) * (σ j * (-((j + 1 : ℕ) : ℂ) * u ^ (j + 2))) -
        a * b * (σ j * u ^ (j + 1)) = t (j + 1) - t j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have htj : t j = σ j * (j + 1 - a) * (j + 1 - b) * u ^ (j + 1) := by simp [ht, hj]
    have key : t (j + 1) = σ j * (j + 1) * (j + 2 - n) * u ^ (j + 2) := by
      by_cases hj1 : j + 1 < n - 1
      · obtain ⟨N, hN⟩ : ∃ N, n = N + j + 3 := ⟨n - j - 3, by omega⟩
        have hpa := pochhammer_ne_zero_of_le (show j + 2 ≤ n - 1 by omega) ha
        have hpb := pochhammer_ne_zero_of_le (show j + 2 ≤ n - 1 by omega) hb
        have hpa1 := pochhammer_ne_zero_of_le (show j + 1 ≤ j + 2 by omega) hpa
        have hpb1 := pochhammer_ne_zero_of_le (show j + 1 ≤ j + 2 by omega) hpb
        rw [pochhammer_succ] at hpa hpb
        have h1 : n - j - 2 = N + 1 := by omega
        have h2 : n - (j + 1) - 2 = N := by omega
        simp only [ht, ite_eq_left_iff.mpr (fun h => absurd hj1 h), hσ, he, h1, h2]
        rw [pochhammer_succ (1 - a) (j + 1), pochhammer_succ (1 - b) (j + 1), Nat.factorial_succ j,
          Nat.factorial_succ N]
        have hn' : (n : ℂ) = N + j + 3 := by rw [hN]; push_cast; ring
        rw [hn']
        generalize pochhammer (1 - a) (j + 1) = Pa at *
        generalize pochhammer (1 - b) (j + 1) = Pb at *
        generalize ((n - 1).factorial : ℂ) = M
        have hF : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
        have hJ : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hpa hpb hN1 ⊢
        have hA := right_ne_zero_of_mul hpa
        have hB := right_ne_zero_of_mul hpb
        have hPa := left_ne_zero_of_mul hpa
        have hPb := left_ne_zero_of_mul hpb
        field_simp
        ring
      · have hjn : j + 2 = n := by omega
        simp only [ht, ite_eq_right_iff.mpr (fun h => absurd h hj1)]
        rw [← hjn]; push_cast; ring
    rw [key, htj]
    have e3 : u ^ (j + 3) = u ^ (j + 1) * u * u := by ring
    have e2 : u ^ (j + 2) = u ^ (j + 1) * u := by ring
    rw [e3, e2]
    generalize σ j = sj
    generalize u ^ (j + 1) = U
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination (sj * U * (j + 1) * (j + 2) * (u - z * u - 1) +
      sj * U * (a + b + 1) * (j + 1)) * hzu
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_range_sub]
  have htn : t (n - 1) = 0 := by simp [ht]
  rw [htn, zero_sub]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : n = 1 := by omega
    subst this
    simp [ht]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    have h0 : (0 : ℕ) < N + 2 - 1 := by omega
    have hpa := pochhammer_ne_zero_of_le (show 1 ≤ N + 2 - 1 by omega) ha
    have hpb := pochhammer_ne_zero_of_le (show 1 ≤ N + 2 - 1 by omega) hb
    rw [pochhammer_one] at hpa hpb
    have ht0 : t 0 = σ 0 * (1 - a) * (1 - b) * u := by
      simp only [ht]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      simp
    have he0 : e 0 = ((N + 1 : ℕ) : ℂ) / ((1 - a) * (1 - b)) := by
      simp only [he]
      rw [show N + 2 - 1 = N + 1 by omega, show N + 2 - 0 - 2 = N by omega, Nat.factorial_succ N,
        Nat.factorial_zero, zero_add, pochhammer_one, pochhammer_one]
      have hF : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
      push_cast
      field_simp
    rw [ht0, hσ]
    simp only
    rw [he0, hu]
    push_cast
    field_simp
    ring

/-- The pole part `logSing` is analytic away from `0`. -/
theorem analyticAt_logSing (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ
    (logSing a b n) z := by
  unfold logSing
  have h : ∀ j ∈ Finset.range (n - 1), AnalyticAt ℂ (fun v : ℂ => ((n - 1).factorial : ℂ) *
      (j.factorial : ℂ) / (((n - j - 2).factorial : ℂ) * pochhammer (1 - a) (j + 1) *
        pochhammer (1 - b) (j + 1)) * ((-v)⁻¹) ^ (j + 1)) z := fun j _ =>
    analyticAt_const.mul ((analyticAt_id.neg.inv (neg_ne_zero.mpr hz)).pow _)
  exact (Finset.analyticAt_fun_sum _ h)

/-- A logarithmic solution of the Gauss equation with integral denominator `n`, given the
recurrence for the coefficients of its power-series part. -/
theorem gaussOperator_logSolution {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (ha : pochhammer (1 - a) (n - 1) ≠ 0) (hb : pochhammer (1 - b) (n - 1) ≠ 0)
        {h : ℕ → ℂ} {H : ℂ → ℂ}
    (hH : HasFPowerSeriesOnBall H (ofScalars ℂ h) 0 1)
    (hrec : ∀ k : ℕ, (k + 1) * (n + k) * h (k + 1) - (k + a) * (k + b) * h k +
      2 * (k + 1) * gaussHypergeometricCoeff a b n (k + 1) - (2 * k + a + b) *
          gaussHypergeometricCoeff a b n k +
      (n - 1) * gaussHypergeometricCoeff a b n (k + 1) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hs : z ∈ slitPlane) :
    gaussOperator a b n (fun v => ₂F₁ a b (n : ℂ) v * log v - logSing a b n v + H v) z = 0 := by
  have hz0 := slitPlane_ne_zero hs
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  set F : ℂ → ℂ := ₂F₁ a b (n : ℂ) with hFdef
  have hFs := hasFPowerSeriesOnBall_ordinaryHypergeometric a b (n : ℂ)
  have hzb : z ∈ Metric.eball (0 : ℂ) 1 := mem_eball_one_of_norm_lt_one hz
  have hFa : AnalyticAt ℂ F z := hFs.analyticAt_of_mem hzb
  have hFlog : AnalyticAt ℂ (fun v => F v * log v) z := hFa.mul (analyticAt_clog hs)
  have hHa : AnalyticAt ℂ H z := hH.analyticAt_of_mem hzb
  have hfun : (fun v => F v * log v - logSing a b n v + H v) =
      fun v => F v * log v - 1 * logSing a b n v - (-1) * H v := by funext v; ring
  rw [hfun, gaussOperator_sub_smul hFlog (analyticAt_logSing a b n hz0) hHa,
    gaussOperator_mul_log hFa hs, gaussOperator_logSing hn ha hb hz0]
  have hnc : ∀ k : ℕ, (n : ℂ) ≠ -(k : ℂ) := by
    intro k hk
    have := congrArg re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have hLF : gaussOperator a b n F z = 0 := by
    have := ordinaryHypergeometric_ode (a := a) (b := b) hnc hz
    simpa [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero] using this
  rw [hLF]
  -- the series parts
  set f := gaussHypergeometricCoeff a b (n : ℂ) with hf
  have h0 := hFs.hasSum_mul_pow hzb
  have h1 := hFs.deriv_ofScalars.hasSum_mul_pow hzb
  have hz1' := hFs.hasSum_z_mul_deriv hzb
  have hsh : HasSum (fun k : ℕ => f (k + 1) * z ^ k) ((F z - 1) / z) := by
    have h0' := (hasSum_nat_add_iff' 1).mpr h0
    have hf0 : f 0 = 1 := by simp [hf, gaussHypergeometricCoeff, pochhammer_zero]
    simp only [Finset.sum_range_one, pow_zero, mul_one, hf0] at h0'
    have h2 := h0'.mul_left z⁻¹
    convert h2 using 1
    · funext k; rw [pow_succ]; field_simp
    · field_simp; rfl
  have hLH := hasSum_gaussOperator_of_hasFPowerSeriesOnBall hH a b (n : ℂ) hzb
  have hall := ((((h1.mul_left 2).sub (hz1'.mul_left 2)).add (hsh.mul_left ((n : ℂ) - 1))).sub
    (h0.mul_left (a + b))).add hLH
  have hzero : (fun k : ℕ => 2 * ((k + 1) * f (k + 1) * z ^ k) - 2 * ((k : ℂ) * f k * z ^ k) +
      ((n : ℂ) - 1) * (f (k + 1) * z ^ k) - (a + b) * (f k * z ^ k) +
      ((k + 1) * ((n : ℂ) + k) * h (k + 1) - (k + a) * (k + b) * h k) * z ^ k) = fun _ => 0 := by
    funext k
    linear_combination z ^ k * hrec k
  rw [hzero] at hall
  have hval := hall.unique hasSum_zero
  rw [← hFdef] at hval
  field_simp at hval ⊢
  linear_combination hval

/-- Signed coefficients of the pole part `logSing`. -/
@[expose]
def logSingCoeff (a b : ℂ) (n j : ℕ) : ℂ :=
  ((n - 1).factorial : ℂ) * (j.factorial : ℂ) /
    (((n - j - 2).factorial : ℂ) * pochhammer (1 - a) (j + 1) * pochhammer (1 - b) (j + 1))
        * (-1) ^ (j + 1)

/-- The pole part `logSing` written with the signed coefficients `logSingCoeff`. -/
theorem logSing_eq (a b : ℂ) (n : ℕ) (v : ℂ) :
    logSing a b n v = ∑ j ∈ Finset.range (n - 1), logSingCoeff a b n j * v⁻¹ ^ (j + 1) := by
  simp only [logSing, logSingCoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow]
  ring

/-- Termwise derivative of the pole part `logSing` away from `0`. -/
theorem hasDerivAt_logSing (a b : ℂ) (n : ℕ) {v : ℂ} (hv : v ≠ 0) :
    HasDerivAt (logSing a b n)
      (∑ j ∈ Finset.range (n - 1), logSingCoeff a b n j *
          (-((j + 1 : ℕ) : ℂ) * v⁻¹ ^ (j + 2))) v := by
  have h : logSing a b n = fun v => ∑ j ∈ Finset.range (n - 1), logSingCoeff a b n j *
      v⁻¹ ^ (j + 1) :=
    funext (logSing_eq a b n)
  rw [h]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_recip_pow (j + 1) hv).const_mul _

/-- `z^n` times the pole part, a polynomial. -/
@[expose]
def logSingPoly0 (a b : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n - 1), logSingCoeff a b n j * v ^ (n - j - 1)

/-- `z^n` times the derivative of the pole part, a polynomial. -/
@[expose]
def logSingPoly1 (a b : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n - 1), logSingCoeff a b n j * (-((j + 1 : ℕ) : ℂ) * v ^ (n - j - 2))

/-- For `v ≠ 0` and `k ≤ n`, `vⁿ v⁻ᵏ = v^{n-k}`. -/
theorem pow_mul_recip_pow {v : ℂ} (hv : v ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    v ^ n * v⁻¹ ^ k = v ^ (n - k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

/-- `zⁿ` times the pole part is the polynomial `logSingPoly0`. -/
theorem pow_mul_logSing (a b : ℂ) (n : ℕ) {v : ℂ} (hv : v ≠ 0) :
    v ^ n * logSing a b n v = logSingPoly0 a b n v := by
  rw [logSing_eq, logSingPoly0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [mul_left_comm, pow_mul_recip_pow hv (by omega), show n - (j + 1) = n - j - 1 by omega]

/-- `zⁿ` times the derivative of the pole part is the polynomial `logSingPoly1`. -/
theorem pow_mul_deriv_logSing (a b : ℂ) (n : ℕ) {v : ℂ} (hv : v ≠ 0) :
    v ^ n * deriv (logSing a b n) v = logSingPoly1 a b n v := by
  rw [(hasDerivAt_logSing a b n hv).deriv, logSingPoly1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show v ^ n * (logSingCoeff a b n j * (-((j + 1 : ℕ) : ℂ) * v⁻¹ ^ (j + 2))) =
      logSingCoeff a b n j * (-((j + 1 : ℕ) : ℂ) * (v ^ n * v⁻¹ ^ (j + 2))) by ring,
    pow_mul_recip_pow hv (by omega), show n - (j + 2) = n - j - 2 by omega]

/-- The polynomial `logSingPoly0` is entire. -/
theorem differentiable_logSingPoly0 (a b : ℂ) (n : ℕ) : Differentiable ℂ (logSingPoly0 a b n) := by
  unfold logSingPoly0
  fun_prop

/-- The polynomial `logSingPoly1` is entire. -/
theorem differentiable_logSingPoly1 (a b : ℂ) (n : ℕ) : Differentiable ℂ (logSingPoly1 a b n) := by
  unfold logSingPoly1
  fun_prop

/-- The leading coefficient of the pole part is nonzero when `n ≥ 2` and the Pochhammer factors do
  not vanish. -/
theorem logSingCoeff_ne_zero {a b : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (ha : pochhammer (1 - a) (n - 1) ≠ 0) (hb : pochhammer (1 - b) (n - 1) ≠ 0) :
    logSingCoeff a b n (n - 2) ≠ 0 := by
  unfold logSingCoeff
  rw [show n - 2 + 1 = n - 1 by omega]
  have h1 : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n - (n - 2) - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero (mul_ne_zero h3 ha) hb))
    (pow_ne_zero _ (by norm_num))

/-- The analytic factor of the Wronskian of `F` and the logarithmic solution
`w = F log - logSing + H`: `v^{n-1} F² + F (vⁿ H' - P₁) - F' (vⁿ H - P₀) = vⁿ W(F, w)` off the
cut, where `vⁿ logSing = P₀` and `vⁿ logSing' = P₁`. -/
private theorem logWronskianFactor_eq {a b : ℂ} {n : ℕ} (hn : 0 < n) {F H : ℂ → ℂ} {v : ℂ}
    (hv : v ∈ slitPlane) (hFa : AnalyticAt ℂ F v) (hHa : AnalyticAt ℂ H v) :
    v ^ (n - 1) * F v ^ 2 + F v * (v ^ n * deriv H v - logSingPoly1 a b n v) -
        deriv F v * (v ^ n * H v - logSingPoly0 a b n v) =
      v ^ n * ODE.wronskian F (fun v => F v * log v - logSing a b n v + H v) v := by
  have hv0 := slitPlane_ne_zero hv
  have hdw : deriv (fun v => F v * log v - logSing a b n v + H v) v =
      deriv F v * log v + F v * v⁻¹ - deriv (logSing a b n) v + deriv H v := by
    have := (((hFa.differentiableAt.hasDerivAt.mul (hasDerivAt_log hv)).sub
      (hasDerivAt_logSing a b n hv0)).add hHa.differentiableAt.hasDerivAt)
    rw [← (hasDerivAt_logSing a b n hv0).deriv] at this
    exact this.deriv
  have hP0 := pow_mul_logSing a b n hv0
  have hP1 := pow_mul_deriv_logSing a b n hv0
  have hvn : v ^ n * v⁻¹ = v ^ (n - 1) := by
    rw [← pow_mul_recip_pow hv0 (show 1 ≤ n by omega), pow_one]
  simp only [ODE.wronskian]
  rw [hdw, ← hP0, ← hP1]
  linear_combination (-(F v) ^ 2) * hvn

/-- Abel's identity integrated: if `G = vⁿ W` near `v`, `W' = W'₀` at `v` and
`v (1 - v) W'₀ = -(n - (a + b + 1) v) W(v)`, then `G (1 - v)^s` with `s = a + b + 1 - n` has
derivative zero at `v`. -/
private theorem deriv_mul_one_sub_cpow_eq_zero {a b s v W' : ℂ} {n : ℕ} {G W : ℂ → ℂ}
    (hn : 0 < n) (hs : s = a + b + 1 - n) (hv1 : 1 - v ∈ slitPlane)
    (hGev : G =ᶠ[𝓝 v] fun u => u ^ n * W u) (hW : HasDerivAt W W' v)
    (hA : v * (1 - v) * W' = -((n : ℂ) - (a + b + 1) * v) * W v) :
    deriv (fun u => G u * (1 - u) ^ s) v = 0 := by
  have hv1' : 1 - v ≠ 0 := slitPlane_ne_zero hv1
  have hGv : G v = v ^ n * W v := hGev.eq_of_nhds
  have hGd : HasDerivAt G ((n : ℂ) * v ^ (n - 1) * W v + v ^ n * W') v := by
    have := (hasDerivAt_pow n v).mul hW
    exact (this.congr_of_eventuallyEq hGev).congr_deriv (by ring)
  have hp := ((hasDerivAt_const v (1 : ℂ)).sub (hasDerivAt_id v)).cpow_const (c := s) hv1
  have hKd : HasDerivAt (fun u => G u * (1 - u) ^ s) _ v := hGd.mul hp
  rw [hKd.deriv]
  simp only [_root_.id, Pi.sub_apply]
  rw [cpow_sub _ _ hv1', cpow_one]
  have hvn : v ^ n = v ^ (n - 1) * v := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  rw [hvn] at hGv ⊢
  have hdi : (1 - v) * (1 - v)⁻¹ = 1 := mul_inv_cancel₀ hv1'
  rw [div_eq_mul_inv]
  apply mul_left_cancel₀ hv1'
  linear_combination (1 - v) ^ s * v ^ (n - 1) * hA - s * (1 - v) ^ s * hGv -
    (1 - v) ^ s * v ^ (n - 1) * v * W v * hs - G v * s * (1 - v) ^ s * hdi

/-- A function analytic on the unit disk whose derivative vanishes on the disk off the cut
`(-1, 0]` is constant on the disk. -/
private theorem eq_at_zero_of_deriv_eq_zero_off_cut {K : ℂ → ℂ}
    (hKa : AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) 1))
    (hKd0 : ∀ v ∈ Metric.ball (0 : ℂ) 1 ∩ slitPlane, deriv K v = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    K z = K 0 := by
  have hUo : IsOpen (Metric.ball (0 : ℂ) 1 ∩ slitPlane) :=
    Metric.isOpen_ball.inter isOpen_slitPlane
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩ slitPlane := ⟨by simp; norm_num, by
    refine mem_slitPlane_iff.mpr (Or.inl ?_); norm_num⟩
  have hev : deriv K =ᶠ[𝓝 (1 / 2 : ℂ)] 0 := by
    filter_upwards [hUo.mem_nhds hhalf] with v hv
    exact hKd0 v hv
  have hzero := hKa.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hhalf.1 hev
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun v hv => (hKa v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => hzero hv) (x := z) (y := 0) hzb (by simp)

/-- At `v = 0` the analytic factor of `logWronskianFactor_eq` is `-P₁(0) ≠ 0`
(and `1` for `n = 1`). -/
private theorem logWronskianFactor_zero_ne_zero {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (ha : pochhammer (1 - a) (n - 1) ≠ 0) (hb : pochhammer (1 - b) (n - 1) ≠ 0)
    {F H : ℂ → ℂ} (hF0 : F 0 = 1) :
    (0 : ℂ) ^ (n - 1) * F 0 ^ 2 + F 0 * ((0 : ℂ) ^ n * deriv H 0 - logSingPoly1 a b n 0) -
      deriv F 0 * ((0 : ℂ) ^ n * H 0 - logSingPoly0 a b n 0) ≠ 0 := by
  have hP0 : logSingPoly0 a b n 0 = 0 := by
    unfold logSingPoly0
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [zero_pow (by omega), mul_zero]
  have h0n : (0 : ℂ) ^ n = 0 := zero_pow (by omega)
  simp only [hF0, h0n, hP0, zero_mul, zero_sub, sub_zero, mul_zero, one_pow, mul_one]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : n = 1 := by omega
    subst this
    simp [logSingPoly1]
  · have hP1 : logSingPoly1 a b n 0 = logSingCoeff a b n (n - 2) * (-((n - 1 : ℕ) : ℂ)) := by
      unfold logSingPoly1
      rw [Finset.sum_eq_single (n - 2)]
      · rw [show n - 2 + 1 = n - 1 by omega, show n - (n - 2) - 2 = 0 by omega, pow_zero, mul_one]
      · intro j hj hjn
        rw [Finset.mem_range] at hj
        rw [zero_pow (by omega), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hP1]
    have hc := logSingCoeff_ne_zero hn2 ha hb
    have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [zero_pow (by omega)]
    simp only [zero_add, one_mul, mul_neg, neg_neg]
    exact mul_ne_zero hc hn1

/-- The Wronskian of `₂F₁(a,b;n;z)` and a logarithmic solution does not vanish. -/
theorem wronskian_logSolution_ne_zero {a b : ℂ} {n : ℕ} (hn : 0 < n)
    (ha : pochhammer (1 - a) (n - 1) ≠ 0) (hb : pochhammer (1 - b) (n - 1) ≠ 0)
        {h : ℕ → ℂ} {H : ℂ → ℂ}
    (hH : HasFPowerSeriesOnBall H (ofScalars ℂ h) 0 1)
    (hrec : ∀ k : ℕ, (k + 1) * (n + k) * h (k + 1) - (k + a) * (k + b) * h k +
      2 * (k + 1) * gaussHypergeometricCoeff a b n (k + 1) - (2 * k + a + b) *
          gaussHypergeometricCoeff a b n k +
      (n - 1) * gaussHypergeometricCoeff a b n (k + 1) = 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hs : z ∈ slitPlane) :
    ODE.wronskian (₂F₁ a b (n : ℂ))
      (fun v => ₂F₁ a b (n : ℂ) v * log v - logSing a b n v + H v) z ≠ 0 := by
  set F : ℂ → ℂ := ₂F₁ a b (n : ℂ) with hFdef
  set w : ℂ → ℂ := fun v => F v * log v - logSing a b n v + H v with hw
  set U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ slitPlane with hU
  have hUo : IsOpen U := Metric.isOpen_ball.inter isOpen_slitPlane
  have hFs := hasFPowerSeriesOnBall_ordinaryHypergeometric a b (n : ℂ)
  have hball : ∀ v ∈ Metric.ball (0 : ℂ) 1, ‖v‖ < 1 := fun v hv => by simpa using hv
  have hFa : ∀ v ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ F v := fun v hv =>
    hFs.analyticAt_of_mem (mem_eball_one_of_norm_lt_one (hball v hv))
  have hHa : ∀ v ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ H v := fun v hv =>
    hH.analyticAt_of_mem (mem_eball_one_of_norm_lt_one (hball v hv))
  have hwa : ∀ v ∈ U, AnalyticAt ℂ w v := fun v hv =>
    (((hFa v hv.1).mul (analyticAt_clog hv.2)).sub
      (analyticAt_logSing a b n (slitPlane_ne_zero hv.2))).add (hHa v hv.1)
  have hnc : ∀ k : ℕ, (n : ℂ) ≠ -(k : ℂ) := by
    intro k hk
    have := congrArg re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have hodeF : ∀ v ∈ U, gaussOperator a b n F v = 0 := by
    intro v hv
    have := ordinaryHypergeometric_ode (a := a) (b := b) hnc (hball v hv.1)
    simpa [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero] using this
  have hodew : ∀ v ∈ U, gaussOperator a b n w v = 0 := fun v hv =>
    gaussOperator_logSolution hn ha hb hH hrec (hball v hv.1) hv.2
  -- Abel's identity
  set W : ℂ → ℂ := ODE.wronskian F w with hWdef
  have hWd : ∀ v ∈ U, HasDerivAt W (F v * deriv (deriv w) v - deriv (deriv F) v * w v) v := by
    intro v hv
    have h1 := (hFa v hv.1).differentiableAt.hasDerivAt
    have h2 := (hFa v hv.1).deriv.differentiableAt.hasDerivAt
    have h3 := (hwa v hv).differentiableAt.hasDerivAt
    have h4 := (hwa v hv).deriv.differentiableAt.hasDerivAt
    exact ((h1.mul h4).sub (h3.mul h2)).congr_deriv (by ring)
  have hAbel : ∀ v ∈ U, v * (1 - v) * (F v * deriv (deriv w) v - deriv (deriv F) v * w v) =
      -((n : ℂ) - (a + b + 1) * v) * W v := by
    intro v hv
    have e1 := hodeF v hv
    have e2 := hodew v hv
    simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero] at e1 e2
    simp only [hWdef, ODE.wronskian]
    linear_combination F v * e2 - w v * e1
  -- the analytic factor `G = vⁿ W`, and `G (1 - v)^s` is constant on the disk
  set G : ℂ → ℂ := fun v => v ^ (n - 1) * F v ^ 2 +
    F v * (v ^ n * deriv H v - logSingPoly1 a b n v) -
    deriv F v * (v ^ n * H v - logSingPoly0 a b n v) with hG
  have hGW : ∀ v ∈ U, G v = v ^ n * W v := fun v hv =>
    logWronskianFactor_eq hn hv.2 (hFa v hv.1) (hHa v hv.1)
  set s : ℂ := a + b + 1 - n with hsdef
  clear_value s
  set K : ℂ → ℂ := fun v => G v * (1 - v) ^ s with hK
  have hslit1 : ∀ v ∈ Metric.ball (0 : ℂ) 1, 1 - v ∈ slitPlane := by
    intro v hv
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (re_le_norm v).trans_lt (hball v hv)
    simp only [sub_re, one_re]; linarith
  have hGa : ∀ v ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ G v := by
    intro v hv
    have hP0 : AnalyticAt ℂ (logSingPoly0 a b n) v :=
      (differentiable_logSingPoly0 a b n).analyticAt v
    have hP1 : AnalyticAt ℂ (logSingPoly1 a b n) v :=
      (differentiable_logSingPoly1 a b n).analyticAt v
    exact ((analyticAt_id.pow _).mul ((hFa v hv).pow 2)).add
      ((hFa v hv).mul (((analyticAt_id.pow _).mul (hHa v hv).deriv).sub hP1)) |>.sub
      ((hFa v hv).deriv.mul (((analyticAt_id.pow _).mul (hHa v hv)).sub hP0))
  have hKa : AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) 1) := fun v hv =>
    (hGa v hv).mul ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hslit1 v hv))
  have hKd0 : ∀ v ∈ U, deriv K v = 0 := fun v hv =>
    deriv_mul_one_sub_cpow_eq_zero hn hsdef (hslit1 v hv.1)
      (by filter_upwards [hUo.mem_nhds hv] with u hu; exact hGW u hu) (hWd v hv) (hAbel v hv)
  have hKc := eq_at_zero_of_deriv_eq_zero_off_cut hKa hKd0 hz
  have hK0 : K 0 = G 0 := by simp [hK]
  have hF0 : F 0 = 1 := by simp [hFdef, ordinaryHypergeometric_zero]
  have hG0 : G 0 ≠ 0 := logWronskianFactor_zero_ne_zero hn ha hb hF0
  intro hW0
  have hGz : G z = 0 := by rw [hGW z ⟨by simpa using hz, hs⟩, hW0, mul_zero]
  have : K z = 0 := by simp [hK, hGz]
  rw [hKc, hK0] at this
  exact hG0 this

/-- The Gauss operator at `z` depends only on the germ of the function at `z`. -/
theorem gaussOperator_congr {a b c : ℂ} {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    gaussOperator a b c f z = gaussOperator a b c g z := by
  simp only [gaussOperator, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h.deriv.deriv_eq, h.deriv_eq, h.eq_of_nhds]

/-- The Wronskian at `z` depends only on the germ of the second function at `z`. -/
theorem solutionWronskian_congr {f g₁ g₂ : ℂ → ℂ} {z : ℂ} (h : g₁ =ᶠ[𝓝 z] g₂) :
    ODE.wronskian f g₁ z = ODE.wronskian f g₂ z := by
  simp only [ODE.wronskian]
  rw [h.deriv_eq, h.eq_of_nhds]

/-- A coefficient sequence with `∑ ‖h k‖ r^k < ∞` for all `r < 1` has radius at least one. -/
theorem one_le_radius_ofScalars {h : ℕ → ℂ}
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k => ‖h k‖ * r ^ k) :
    1 ≤ (ofScalars ℂ h).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (ofScalars ℂ h).le_radius_of_summable ?_
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  refine (hs r r.2 hr').congr fun k => ?_
  rw [ofScalars_norm]

end LogSolutions

end DLMF.Hypergeometric
end
end
