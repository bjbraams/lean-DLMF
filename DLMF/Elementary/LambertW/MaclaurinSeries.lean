/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.LambertW.Asymptotics
public import DLMF.Gamma.Asymptotics.Stirling
public import DLMF.Core.Basic
import DLMF.Elementary.LambertW.GammaCoefficients
import DLMF.Gamma.SaddleCoefficients
import DLMF.Gamma.SectorExpansions
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import DLMFMathlib.Analysis.Complex.LagrangeBurmann
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Maclaurin and Lagrange–Bürmann series of Lambert W

The Lagrange–Bürmann series of the principal branch and the power series of Lambert W.

## Main definitions

* `powMulExpTaylorCoeff`: the truncated Taylor coefficients `K_j`.

## Main results

* `lambertW_hasSum`: the Maclaurin series with its exact disk of convergence (DLMF 4.13.5).
* `lambertW_power_hasSum`, `lambertW_reciprocal_hasSum`: series for complex powers and the
  reciprocal of `W` (DLMF 4.13.5_1–4.13.5_2).

-/

public section

open Complex Filter Set Finset

open scoped Topology Real

noncomputable section

namespace DLMF.Elementary

section LambertSeries
open Metric
open scoped Nat

/-- Near the origin the principal branch is small. -/
private lemma exists_norm_lambertW_zero_lt_half : ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ‖lambertW 0 z‖ < 1 /
    2 := by
  have h0 : (0 : ℂ) ∈ lambertPrincipalDomain := by
    left; simp [Real.exp_pos]
  have hc := (analyticOnNhd_lambertW_zero 0 h0).continuousAt
  have hW0 : lambertW 0 0 = 0 := (Classical.choice exists_lambertBranchFamily).zero 0
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have := h (x := z) (by simpa using hz)
  simpa [hW0] using this

/-- The fixed-point equation `t = z e^{-t}` has at most one root in the unit disc
when `‖z‖ e ≤ 1/2`. -/
private lemma eq_of_eq_mul_exp_neg_of_mem_closedBall {z t w : ℂ} (hz : ‖z‖ * Real.exp 1 ≤ 1 / 2)
    (ht : t ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1)
    (h1 : t = z * Complex.exp (-t)) (h2 : w = z * Complex.exp (-w)) : t = w := by
  have hlip : ‖Complex.exp (-t) - Complex.exp (-w)‖ ≤ Real.exp 1 * ‖t - w‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => Complex.exp (-u))
      (f' := fun u => -Complex.exp (-u)) (fun u _ => ?_) (fun u hu => ?_) (convex_closedBall 0 1)
      hw ht
    · simpa using ((hasDerivAt_neg u).cexp).hasDerivWithinAt
    · rw [norm_neg, Complex.norm_exp, Real.exp_le_exp, neg_re]
      have := Complex.abs_re_le_norm u
      simp only [mem_closedBall, dist_zero_right] at hu
      rw [abs_le] at this; linarith
  have : ‖t - w‖ ≤ 1 / 2 * ‖t - w‖ := by
    calc ‖t - w‖ = ‖z‖ * ‖Complex.exp (-t) - Complex.exp (-w)‖ := by
          rw [← norm_mul, mul_sub, ← h1, ← h2]
      _ ≤ ‖z‖ * (Real.exp 1 * ‖t - w‖) := by gcongr
      _ = (‖z‖ * Real.exp 1) * ‖t - w‖ := by ring
      _ ≤ 1 / 2 * ‖t - w‖ := by gcongr
  have : ‖t - w‖ = 0 := by linarith [norm_nonneg (t - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Lagrange–Bürmann for the principal Lambert branch near the origin:
`F(W(z)) / (1 + W(z)) = ∑ zⁿ [tⁿ] (F(t) e^{-nt})`. -/
lemma hasSum_lagrangeBurmann_lambertW_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ →
      HasSum (fun n : ℕ => z ^ n *
        (iteratedDeriv n (fun t => F t * Complex.exp (-t) ^ n) 0 / n.factorial))
        (F (lambertW 0 z) / (1 + lambertW 0 z)) := by
  obtain ⟨δ₁, hδ₁, hsmall⟩ := exists_norm_lambertW_zero_lt_half
  refine ⟨min δ₁ (Real.exp (-1) / 2), lt_min hδ₁ (by positivity), fun z hz => ?_⟩
  set w := lambertW 0 z with hwdef
  have hw : ‖w‖ < 1 / 2 := hsmall z (lt_of_lt_of_le hz (min_le_left _ _))
  have hze : ‖z‖ * Real.exp 1 ≤ 1 / 2 := by
    have h := lt_of_lt_of_le hz (min_le_right _ _)
    have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 1]
  have heq : w * Complex.exp w = z := lambertW_equation 0 z (Or.inr rfl)
  have hwfix : w = z * Complex.exp (-w) := by
    rw [← heq, mul_assoc, ← Complex.exp_add]; simp
  set h : ℂ → ℂ := fun t => t - z * Complex.exp (-t) with hh
  have hhd : ∀ t, HasDerivAt h (1 + z * Complex.exp (-t)) t := by
    intro t
    have := (hasDerivAt_id' t).fun_sub (((hasDerivAt_neg t).cexp).const_mul z)
    convert this using 1; ring
  have hhw : h w = 0 := by show w - z * Complex.exp (-w) = 0; rw [← hwfix]; ring
  set g := dslope h w
  have hwball : w ∈ ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 w :=
    mem_of_superset (isOpen_ball.mem_nhds hwball) ball_subset_closedBall
  have hgd : DifferentiableOn ℂ g (closedBall 0 1) :=
    (Complex.differentiableOn_dslope hnhds).mpr
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt)
  have hgw : g w = 1 + w := by
    simp only [g, dslope_same, (hhd w).deriv]; rw [← hwfix]
  have hg0 : ∀ t ∈ closedBall (0 : ℂ) 1, g t ≠ 0 := by
    intro t ht
    by_cases htw : t = w
    · rw [htw, hgw]; intro h0
      have : ‖w‖ = 1 := by rw [show w = -1 by linear_combination h0]; simp
      linarith
    · intro h0
      have hs := sub_smul_dslope h w t
      rw [show dslope h w t = g t from rfl, h0, smul_zero, hhw, sub_zero] at hs
      apply htw
      refine eq_of_eq_mul_exp_neg_of_mem_closedBall hze ht (ball_subset_closedBall hwball) ?_ hwfix
      simp only [hh] at hs; linear_combination -hs
  have hfac : ∀ t ∈ sphere (0 : ℂ) 1, t - z * Complex.exp (-t) = (t - w) * g t := by
    intro t _
    have hs := sub_smul_dslope h w t
    rw [hhw, sub_zero, smul_eq_mul] at hs
    rw [hs]
  have hzΦ : ∀ t ∈ sphere (0 : ℂ) 1, ‖z * Complex.exp (-t)‖ ≤ 1 / 2 := by
    intro t ht
    rw [norm_mul, Complex.norm_exp, neg_re]
    have := Complex.abs_re_le_norm t
    simp only [mem_sphere, dist_zero_right] at ht
    rw [abs_le] at this
    calc ‖z‖ * Real.exp (-t.re) ≤ ‖z‖ * Real.exp 1 := by
          gcongr; linarith
      _ ≤ 1 / 2 := hze
  have := Complex.lagB_hasSum_iteratedDeriv (F := F) (Φ := fun t => Complex.exp (-t)) (g := g)
    (r := 1) (ρ := 1 / 2) one_pos hF.differentiableOn
    (fun t _ => ((hasDerivAt_neg t).cexp).differentiableAt.differentiableWithinAt) hgd hg0
    (by norm_num) hzΦ (by linarith) hfac
  rw [hgw] at this
  exact this

/-- Taylor coefficients of `t^j e^{ct}` at the origin. -/
private lemma iteratedDeriv_pow_mul_exp_zero (j n : ℕ) (c : ℂ) :
    iteratedDeriv n (fun t : ℂ => t ^ j * Complex.exp (c * t)) 0 =
      if j ≤ n then (n.choose j * j.factorial : ℂ) * c ^ (n - j) else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul, mul_zero,
    Complex.exp_zero, mul_one]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; simp at hj; omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp at hi
    have : i ≠ j := by omega
    simp [this]

/-- The truncated Taylor coefficient `K_j`. -/
@[expose]
def powMulExpTaylorCoeff (n j : ℕ) (c : ℂ) : ℂ := if j ≤ n then (n.choose j * j.factorial : ℂ) * c ^
    (n - j) else 0

/-- The defining equation of `powMulExpTaylorCoeff`. -/
theorem powMulExpTaylorCoeff_def (n j : ℕ) (c : ℂ) :
    powMulExpTaylorCoeff n j c = if j ≤ n then (n.choose j * j.factorial : ℂ) * c ^ (n - j) else 0
        := rfl

/-- Taylor coefficients of a cubic polynomial times `e^{ct}`. -/
lemma iteratedDeriv_cubic_mul_exp_zero (α β γ δ c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => (α + β * t + γ * t ^ 2 + δ * t ^ 3) * Complex.exp (c * t)) 0 =
      α * powMulExpTaylorCoeff n 0 c + β * powMulExpTaylorCoeff n 1 c + γ * powMulExpTaylorCoeff n 2
          c + δ * powMulExpTaylorCoeff n 3 c := by
  have hfun : (fun t : ℂ => (α + β * t + γ * t ^ 2 + δ * t ^ 3) * Complex.exp (c * t)) =
      fun t => ((α * (t ^ 0 * Complex.exp (c * t)) + β * (t ^ 1 * Complex.exp (c * t))) +
        γ * (t ^ 2 * Complex.exp (c * t))) + δ * (t ^ 3 * Complex.exp (c * t)) := by
    funext t; ring
  rw [hfun, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_exp_zero, powMulExpTaylorCoeff]

/-- Rewriting `F(t) e^{-nt}` with `F(t) = q(t) e^{-at}`. -/
lemma cubic_mul_exp_mul_exp_pow_eq (α β γ δ a : ℂ) (n : ℕ) :
    (fun t : ℂ => ((α + β * t + γ * t ^ 2 + δ * t ^ 3) * Complex.exp (-a * t)) *
      Complex.exp (-t) ^ n) =
    fun t => (α + β * t + γ * t ^ 2 + δ * t ^ 3) * Complex.exp (-(a + n) * t) := by
  funext t
  rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- The open disc of radius `1/e` lies in the principal domain. -/
private lemma ball_exp_neg_one_subset_lambertPrincipalDomain : ball (0 : ℂ) (Real.exp (-1)) ⊆
    lambertPrincipalDomain := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  left
  have := Complex.abs_re_le_norm z
  rw [abs_le] at this
  linarith

/-- The principal branch is differentiable on the disc of radius `1/e`. -/
lemma differentiableOn_lambertW_zero_ball : DifferentiableOn ℂ (lambertW 0)
    (Metric.ball 0 (Real.exp (-1))) :=
  fun z hz => (analyticOnNhd_lambertW_zero z
      (ball_exp_neg_one_subset_lambertPrincipalDomain hz)).differentiableAt.differentiableWithinAt

/-- `1 + W₀(z) ≠ 0` on the disc of radius `1/e`. -/
lemma one_add_lambertW_zero_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) : 1 +
    lambertW 0 z ≠ 0 :=
  one_add_lambertW_ne_zero (k := 0) (z := z) (by
    simp only [lambertBranchDomain, ↓reduceIte]; exact
        ball_exp_neg_one_subset_lambertPrincipalDomain (mem_ball_zero_iff.mpr hz))

/-- The series part of 4.13.E5_1 with the coefficients of `zⁿ`. -/
private lemma hasSum_exp_neg_mul_lambertW_zero (a : ℂ) {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    HasSum (fun n : ℕ => ((if n = 0 then 1 else a * (n + a) ^ (n - 1) / n.factorial) * (-1) ^ n) * z
        ^ n)
      (Complex.exp (-a * lambertW 0 z)) := by
  obtain ⟨δ, hδ, hLB⟩ := hasSum_lagrangeBurmann_lambertW_zero
      (F := fun t => (1 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) *
    Complex.exp (-a * t)) (by fun_prop)
  refine Complex.lagB_hasSum_of_differentiableOn (f := fun z => Complex.exp (-a * lambertW 0 z))
    (lt_min hδ (Real.exp_pos (-1))) ?_ (fun z hz => ?_) (by simpa using hz)
  · exact (differentiableOn_lambertW_zero_ball.const_mul _).cexp
  · rw [Metric.mem_ball, dist_zero_right] at hz
    have h := hLB z (lt_of_lt_of_le hz (min_le_left _ _))
    have h1 := one_add_lambertW_zero_ne_zero_of_norm_lt (lt_of_lt_of_le hz (min_le_right _ _))
    have hval : (1 + 1 * lambertW 0 z + 0 * lambertW 0 z ^ 2 + 0 * lambertW 0 z ^ 3) *
        Complex.exp (-a * lambertW 0 z) / (1 + lambertW 0 z) = Complex.exp (-a * lambertW 0 z) := by
      field_simp; ring
    simp only [cubic_mul_exp_mul_exp_pow_eq, iteratedDeriv_cubic_mul_exp_zero, hval] at h
    convert h using 2 with n
    rcases n with _ | m
    · simp [powMulExpTaylorCoeff]
    · simp only [powMulExpTaylorCoeff, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
          Nat.factorial_zero,
        Nat.cast_one, one_mul, Nat.sub_zero, show 1 ≤ m + 1 by omega, Nat.choose_one_right,
        Nat.factorial_one, mul_one, zero_mul, add_zero,
        Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      simp only [neg_pow (a + _)]
      push_cast
      have := Nat.factorial_ne_zero (m + 1)
      field_simp
      ring

end LambertSeries
/-- Maclaurin series with its exact open convergence disk. -/
@[dlmf 4.13.E5]
theorem lambertW_hasSum {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    HasSum (fun n : ℕ => (-(n + 1) : ℂ) ^ n / (n + 1).factorial * z ^ (n + 1))
      (lambertW 0 z) := by
  have h := (hasSum_exp_neg_mul_lambertW_zero 1 hz).mul_left z
  have heq : lambertW 0 z * Complex.exp (lambertW 0 z) = z := lambertW_equation 0 z (Or.inr rfl)
  have hW : z * Complex.exp (-1 * lambertW 0 z) = lambertW 0 z := by
    have h' := heq
    generalize lambertW 0 z = w at h' ⊢
    subst h'
    rw [mul_assoc, ← Complex.exp_add]; simp
  rw [hW] at h
  convert h using 1
  funext n
  rcases n with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      one_mul]
    rw [neg_pow, Nat.factorial_succ]
    push_cast
    have := Nat.factorial_ne_zero m
    have h2 : (m : ℂ) + 1 + 1 ≠ 0 := by norm_cast
    field_simp
    ring

section LambertSeries
open Metric
open scoped Nat

/-- On the disc of radius `1/e` the principal branch has modulus less than one. -/
private lemma norm_lambertW_zero_lt_one {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) : ‖lambertW 0 z‖ < 1 :=
    by
  have hr : ‖(-(‖z‖ : ℂ))‖ < Real.exp (-1) := by simpa using hz
  have hs := lambertW_hasSum hr
  have hterm : ∀ n : ℕ, (-(n + 1) : ℂ) ^ n / (n + 1).factorial * (-(‖z‖ : ℂ)) ^ (n + 1) =
      -((‖(-(n + 1) : ℂ) ^ n / (n + 1).factorial * z ^ (n + 1)‖ : ℝ) : ℂ) := by
    intro n
    have hn : ‖(-(n + 1) : ℂ)‖ = (n + 1 : ℝ) := by
      rw [norm_neg, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    rw [norm_mul, norm_div, norm_pow, norm_pow, hn, Complex.norm_natCast]
    rw [neg_pow, neg_pow (‖z‖ : ℂ)]
    have h1 : (-1 : ℂ) ^ n * (-1) ^ (n + 1) = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩
    push_cast
    linear_combination ((n + 1 : ℂ) ^ n / ((n + 1).factorial : ℂ) * (‖z‖ : ℂ) ^ (n + 1)) * h1
  simp only [hterm] at hs
  have hreal := im_lambertW_zero_ofReal_and_neg_one_lt_re (x := -‖z‖) (by linarith)
  push_cast at hreal
  have hs' : HasSum (fun n : ℕ => ‖(-(n + 1) : ℂ) ^ n / (n + 1).factorial * z ^ (n + 1)‖)
      (-(lambertW 0 (-(‖z‖ : ℂ))).re) := by
    have := hs.neg
    simp only [neg_neg] at this
    have hW : -lambertW 0 (-(‖z‖ : ℂ)) = ((-(lambertW 0 (-(‖z‖ : ℂ))).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hreal.1]
    rw [hW] at this
    exact Complex.hasSum_ofReal.mp this
  have hle : ‖lambertW 0 z‖ ≤ -(lambertW 0 (-(‖z‖ : ℂ))).re := by
    rw [← (lambertW_hasSum hz).tsum_eq, ← hs'.tsum_eq]
    exact norm_tsum_le_tsum_norm hs'.summable
  linarith [hreal.2]

end LambertSeries
/-- General complex power series, with the n=0 coefficient continued to one for every a. -/
@[dlmf 4.13.E5_1]
theorem lambertW_power_hasSum (a : ℂ) {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    lambertWOver z ^ a = Complex.exp (-a * lambertW 0 z) ∧
    HasSum (fun n : ℕ => (if n = 0 then 1 else a * (n + a) ^ (n - 1) / n.factorial) * (-z) ^ n)
      (Complex.exp (-a * lambertW 0 z)) := by
  refine ⟨?_, ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0
      have hW0 : lambertW 0 0 = 0 := (Classical.choice exists_lambertBranchFamily).zero 0
      simp [lambertWOver, hW0]
    · have heq : lambertW 0 z * Complex.exp (lambertW 0 z) = z :=
        lambertW_equation 0 z (Or.inr rfl)
      have hover : lambertWOver z = Complex.exp (-lambertW 0 z) := by
        simp only [lambertWOver, hz0, ↓reduceIte]
        rw [eq_comm, eq_div_iff hz0]
        calc Complex.exp (-lambertW 0 z) * z =
            Complex.exp (-lambertW 0 z) * (lambertW 0 z * Complex.exp (lambertW 0 z)) := by
              rw [heq]
          _ = lambertW 0 z := by
              rw [mul_comm (lambertW 0 z), ← mul_assoc, ← Complex.exp_add]; simp
      have hn := norm_lambertW_zero_lt_one hz
      have him := Complex.abs_im_le_norm (-lambertW 0 z)
      rw [norm_neg, abs_le] at him
      have hpi := Real.pi_gt_three
      rw [hover, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by linarith) (by linarith)]
      ring_nf
  · convert hasSum_exp_neg_mul_lambertW_zero a hz using 2 with n
    rw [neg_pow z]; ring

/-- Reciprocal series, including its constant term `0^0=1`. -/
@[dlmf 4.13.E5_2]
theorem lambertW_reciprocal_hasSum {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    HasSum (fun n : ℕ => (n : ℂ) ^ n / n.factorial * z ^ n)
      (1 / (1 + lambertW 0 (-z))) := by
  obtain ⟨δ, hδ, hLB⟩ := hasSum_lagrangeBurmann_lambertW_zero
      (F := fun t => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) *
    Complex.exp (-0 * t)) (by fun_prop)
  refine Complex.lagB_hasSum_of_differentiableOn (f := fun z => 1 / (1 + lambertW 0 (-z)))
    (lt_min hδ (Real.exp_pos (-1))) ?_ (fun z hz => ?_) (by simpa using hz)
  · have hd : DifferentiableOn ℂ (fun z => lambertW 0 (-z)) (Metric.ball 0 (Real.exp (-1))) :=
      differentiableOn_lambertW_zero_ball.comp (differentiableOn_neg _)
          (fun z hz => by simpa using hz)
    refine (differentiableOn_const 1).div (hd.const_add 1) (fun z hz => ?_)
    exact one_add_lambertW_zero_ne_zero_of_norm_lt (by simpa using hz)
  · rw [Metric.mem_ball, dist_zero_right] at hz
    have h := hLB (-z) (by rw [norm_neg]; exact lt_of_lt_of_le hz (min_le_left _ _))
    have h1 := one_add_lambertW_zero_ne_zero_of_norm_lt (z := -z)
      (by rw [norm_neg]; exact lt_of_lt_of_le hz (min_le_right _ _))
    have hval : (1 + 0 * lambertW 0 (-z) + 0 * lambertW 0 (-z) ^ 2 + 0 * lambertW 0 (-z) ^ 3) *
        Complex.exp (-0 * lambertW 0 (-z)) / (1 + lambertW 0 (-z)) =
          1 / (1 + lambertW 0 (-z)) := by simp
    simp only [cubic_mul_exp_mul_exp_pow_eq, iteratedDeriv_cubic_mul_exp_zero, hval] at h
    convert h using 2 with n
    simp only [powMulExpTaylorCoeff, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
        Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.sub_zero, zero_mul, add_zero, zero_add]
    have hp : (-z) ^ n * (-(n : ℂ)) ^ n = (n : ℂ) ^ n * z ^ n := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    rw [← mul_div_assoc, hp]; ring

section LambertSeries
open Metric
open scoped Nat

end LambertSeries

end DLMF.Elementary

end

end
