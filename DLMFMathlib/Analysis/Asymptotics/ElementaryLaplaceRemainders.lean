/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import DLMFMathlib.Analysis.Asymptotics.StieltjesRemainder
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact elementary Laplace remainders

Olver, *Asymptotics and Special Functions*, Chapter 1, §1, pp. 1–4,
synopsis O-1.01. Finite identities and first-omitted-term bounds remain
meaningful even when the associated full factorial series diverges. The proofs reuse
TauCeti's exact cosine Laplace transform and Gamma moments, the project's finite
Stieltjes identity, and Mathlib's exponential-series coefficient decay. Strict remainder
bounds follow from positivity of the residual integral, including at truncation zero.
-/

@[expose] public section

open MeasureTheory Filter Set
open Finset hiding Ioi
open scoped Topology

namespace Real

/-- The cosine Laplace integral has an exact finite geometric remainder.
Olver, Chapter 1, §1, pp. 1–2, synopsis O-1.01. Its value is the already known
`s/(s²+1)`; the finite identity is valid at every positive `s`. -/
theorem integral_exp_neg_mul_cos_eq_sum_add {x : ℝ} (hx : 0 < x) (N : ℕ) :
    let F := ∫ t : ℝ in Set.Ioi 0, exp (-x * t) * cos t
    F = (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / x ^ (2 * k + 1)) +
      (-1 : ℝ) ^ N / x ^ (2 * N) * F := by
  have hv : (∫ t : ℝ in Set.Ioi 0, exp (-x * t) * cos t) = x / (x ^ 2 + 1) := by
    calc
      _ = ∫ t : ℝ in Set.Ioi 0, exp (-(t * x)) * cos (1 * t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only
        rw [one_mul]
        congr 2
        ring
      _ = _ := by simpa only [one_pow] using
        TauCeti.integral_Ioi_exp_neg_mul_mul_cos hx 1
  dsimp only
  rw [hv]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have he : (-1 : ℝ) ^ n / x ^ (2 * n) * (x / (x ^ 2 + 1)) =
        (-1 : ℝ) ^ n / x ^ (2 * n + 1) +
          (-1 : ℝ) ^ (n + 1) / x ^ (2 * (n + 1)) * (x / (x ^ 2 + 1)) := by
      simp only [pow_add, pow_mul, pow_one]
      field_simp [hx.ne']
      ring
    calc
      x / (x ^ 2 + 1) = (∑ k ∈ range n, (-1 : ℝ) ^ k / x ^ (2 * k + 1)) +
          (-1 : ℝ) ^ n / x ^ (2 * n) * (x / (x ^ 2 + 1)) := ih
      _ = _ := by rw [he]; ring

/-- The factorial Laplace prototype has an exact signed integral remainder strictly
between zero and the first omitted term. Olver, Chapter 1, §1, pp. 2–4,
synopsis O-1.01. The assertion includes truncation index zero. -/
theorem integral_exp_neg_mul_div_one_add_remainder {x : ℝ} (hx : 0 < x) (N : ℕ) :
    let G := ∫ t : ℝ in Set.Ioi 0, exp (-x * t) / (1 + t)
    let R := G - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * k.factorial / x ^ (k + 1)
    IntegrableOn (fun t : ℝ => exp (-x * t) * t ^ N / (1 + t)) (Set.Ioi 0) ∧
      R = (-1 : ℝ) ^ N * ∫ t : ℝ in Set.Ioi 0, exp (-x * t) * t ^ N / (1 + t) ∧
      0 < (-1 : ℝ) ^ N * R ∧ (-1 : ℝ) ^ N * R < N.factorial / x ^ (N + 1) := by
  let w (n : ℕ) (t : ℝ) := exp (-x * t) * t ^ n
  let v (n : ℕ) (t : ℝ) := w n t / (1 + t)
  have hew (n : ℕ) : w n = fun t => t ^ n * exp (-(x * t)) := by
    funext t
    dsimp only [w]
    rw [neg_mul]
    ring
  have hw (n : ℕ) : IntegrableOn (w n) (Ioi 0) := by
    rw [hew]
    exact TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hx
  have hv (n : ℕ) : IntegrableOn (v n) (Ioi 0) := by
    refine (hw n).norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [v]
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t)]
    exact div_le_self (norm_nonneg _) (by linarith)
  have hm (n : ℕ) : (∫ t in Ioi (0 : ℝ), w n t) = n.factorial / x ^ (n + 1) := by
    rw [hew]
    exact TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hx
  have heq : (∫ t in Ioi (0 : ℝ), v 0 t) =
      (∑ k ∈ range N, (-1 : ℝ) ^ k * k.factorial / x ^ (k + 1)) +
        (-1 : ℝ) ^ N * ∫ t in Ioi (0 : ℝ), v N t := by
    have he (t : ℝ) (ht : t ∈ Ioi 0) : v 0 t =
        (∑ k ∈ range N, (-1 : ℝ) ^ k * w k t) + (-1 : ℝ) ^ N * v N t := by
      have h := StieltjesRemainder.geom t (by linarith [show 0 < t from ht]) N
      dsimp only [v, w]
      simp only [pow_zero, mul_one]
      rw [div_eq_mul_one_div, h, mul_add, mul_sum]
      simp only [neg_pow t]
      congr 1
      · apply sum_congr rfl
        intro k _
        ring
      · ring
    rw [setIntegral_congr_fun measurableSet_Ioi he,
      integral_add (integrable_finsetSum _ fun k _ => (hw k).const_mul _)
        ((hv N).const_mul _),
      integral_finsetSum _ fun k _ => (hw k).const_mul _, integral_const_mul]
    simp only [integral_const_mul, hm, mul_div_assoc]
  have hpos (n : ℕ) : 0 < ∫ t in Ioi (0 : ℝ), v n t := by
    apply setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by
        dsimp only [v, w]; positivity) (hv n) |>.2
    have hs : Function.support (v n) ∩ Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · exact And.right
      · intro (ht : 0 < t)
        exact ⟨(by dsimp only [v, w]; positivity : 0 < v n t).ne', ht⟩
    rw [hs]
    simp
  have hlt : (∫ t in Ioi (0 : ℝ), v N t) < N.factorial / x ^ (N + 1) := by
    have hd : (fun t => w N t - v N t) =ᵐ[volume.restrict (Ioi 0)] v (N + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [w, v]
      rw [pow_succ]
      field_simp [show 1 + t ≠ 0 by linarith]
      ring
    have hp := hpos (N + 1)
    rw [← integral_congr_ae hd, integral_sub (hw N) (hv N), hm] at hp
    linarith
  have hsign : (-1 : ℝ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  have hv0 : v 0 = fun t : ℝ => exp (-x * t) / (1 + t) := by
    funext t
    simp only [v, w, pow_zero, mul_one]
  rw [hv0] at heq
  have heR : (∫ t in Ioi (0 : ℝ), exp (-x * t) / (1 + t)) -
      ∑ k ∈ range N, (-1 : ℝ) ^ k * k.factorial / x ^ (k + 1) =
        (-1 : ℝ) ^ N * ∫ t in Ioi (0 : ℝ), v N t := by linarith
  refine ⟨hv N, heR, ?_, ?_⟩
  · rw [heR, ← mul_assoc, hsign, one_mul]
    exact hpos N
  · rw [heR, ← mul_assoc, hsign, one_mul]
    exact hlt

/-- At every fixed positive argument the factorial Laplace terms grow without bound.
Olver, Chapter 1, §1, pp. 2–4, synopsis O-1.01. Consequently the full formal
series cannot converge, despite its strictly controlled finite remainders. -/
theorem tendsto_factorial_div_pow_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (N.factorial : ℝ) / x ^ (N + 1)) atTop atTop := by
  have hz : Tendsto (fun n : ℕ => x ^ (n + 1) / (n.factorial : ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    simpa only [pow_succ, mul_div_right_comm, zero_mul] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop x).mul_const x
  exact hz.inv_tendsto_nhdsGT_zero.congr'
    (Eventually.of_forall fun n => by simp only [Pi.inv_apply, inv_div])

end Real
