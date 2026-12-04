/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Analytic functions of an asymptotically expanded pair

Compose an analytic function of two variables with the small variable itself and a function
having an asymptotic power series. Analytic compositions with successive polynomial
truncations have compatible Taylor coefficients.
-/

public noncomputable section

open Asymptotics Filter Set Finset PowerSeries
open scoped Real Topology

namespace Asymptotics

private theorem coeff_eq_zero_of_isBigO_pow {α : Type*} {l : Filter α} [l.NeBot]
    {u f : α → ℝ} {P : ℝ⟦X⟧} {m : ℕ} (hu : Tendsto u l (𝓝 0))
    (hne : ∀ᶠ x in l, u x ≠ 0) (hf : HasAsymptoticPowerSeries l u P f)
    (hO : f =O[l] fun x => u x ^ m) : ∀ n < m, coeff n P = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hp : ∀ᶠ x in l, (trunc (n + 1) P).eval (u x) = u x ^ n * coeff n P := by
      refine .of_forall fun x => ?_
      simp only [Polynomial.eval, eval₂_trunc_eq_sum_range, RingHom.id_apply,
        Finset.sum_range_succ]
      have hz : ∑ i ∈ range n, coeff i P * u x ^ i = 0 :=
        sum_eq_zero fun i hi => by
          rw [ih i (mem_range.mp hi) (lt_trans (mem_range.mp hi) hn), zero_mul]
      rw [hz, zero_add, mul_comm]
    have he : (fun x => u x ^ n * coeff n P - f x) =O[l] fun x => u x ^ (n + 1) := by
      refine (hf.remainder (n + 1)).neg_left.congr' (hp.mono fun x hx => ?_) EventuallyEq.rfl
      dsimp only
      rw [hx, neg_sub]
    have hl := (isLittleO_pow_pow (𝕜 := ℝ) hn).comp_tendsto hu
    have hl' := (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self n)).comp_tendsto hu
    have h : (fun x => u x ^ n * coeff n P) =o[l] fun x => u x ^ n := by
      refine ((he.trans_isLittleO hl').add (hO.trans_isLittleO hl)).congr_left ?_
      intro x
      ring
    by_contra hn0
    have hh := h.bound (show 0 < ‖coeff n P‖ / 2 by positivity)
    obtain ⟨x, hx, hx'⟩ := (hh.and hne).exists
    have hn' : 0 < ‖u x ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ hx')
    rw [norm_mul, mul_comm (‖coeff n P‖ / 2), mul_le_mul_iff_right₀ hn'] at hx
    linarith [norm_pos_iff.mpr hn0]

/-- Two asymptotic power series whose functions differ by `O(u^m)` have equal coefficients
below order `m` when `u` tends to zero through nonzero values. -/
theorem power_series_coeff_eq_of_remainder {α : Type*} {l : Filter α} [l.NeBot]
    {u f g : α → ℝ} {P Q : ℝ⟦X⟧} {m : ℕ} (hu : Tendsto u l (𝓝 0))
    (hne : ∀ᶠ x in l, u x ≠ 0) (hf : HasAsymptoticPowerSeries l u P f)
    (hg : HasAsymptoticPowerSeries l u Q g) (hO : (fun x => f x - g x) =O[l] fun x => u x ^ m)
    {n : ℕ} (hn : n < m) : coeff n P = coeff n Q := by
  have h := coeff_eq_zero_of_isBigO_pow hu hne (hf.sub hg) hO n hn
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

/-- An analytic function of a small variable and a function with an asymptotic power series
has an asymptotic power series in the same variable. -/
theorem HasAsymptoticPowerSeries.exists_analytic_prod_comp {α : Type*} {l : Filter α} [l.NeBot]
    {u f : α → ℝ} {P : ℝ⟦X⟧} {F : ℝ × ℝ → ℝ}
    (hf : HasAsymptoticPowerSeries l u P f) (hu : Tendsto u l (𝓝 0))
    (hne : ∀ᶠ x in l, u x ≠ 0) (hF : AnalyticAt ℝ F (0, constantCoeff P)) :
    ∃ Q : ℝ⟦X⟧, HasAsymptoticPowerSeries l u Q (fun x => F (u x, f x)) := by
  let p (n : ℕ) : Polynomial ℝ := trunc (n + 1) P
  let G (n : ℕ) (v : ℝ) := F (v, (p n).eval v)
  have hp0 (n : ℕ) : (p n).eval 0 = constantCoeff P := by
    change (trunc (n + 1) P).eval 0 = constantCoeff P
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc]
    simp [coeff_zero_eq_constantCoeff_apply]
  have hA (n : ℕ) : AnalyticAt ℝ (G n) 0 := by
    have ha : AnalyticAt ℝ (fun v : ℝ => (p n).eval v) 0 :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (p n) 0 (Set.mem_univ _)
    exact hF.comp_of_eq (analyticAt_id.prod ha) (Prod.ext rfl (hp0 n))
  have hAll (n : ℕ) : ∃ S : ℝ⟦X⟧,
      HasAsymptoticPowerSeries l u S (fun x => G n (u x)) := by
    obtain ⟨s, hs⟩ := hA n
    refine ⟨PowerSeries.mk fun k => s.coeff k, ?_⟩
    simpa only [sub_zero, Function.comp_apply] using
      (hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hs).comp_tendsto hu
  choose S hS using hAll
  obtain ⟨K, U, hU, hLip⟩ := hF.hasStrictFDerivAt.exists_lipschitzOnWith
  have ht := hu.prodMk_nhds (hf.tendsto hu)
  have hG (n : ℕ) : (fun x => F (u x, f x) - G n (u x)) =O[l] fun x => u x ^ (n + 1) := by
    have hx : Tendsto (fun x => (u x, (p n).eval (u x))) l (𝓝 (0, constantCoeff P)) := by
      have hc : Continuous (fun v : ℝ => (p n).eval v) := (p n).continuous
      have ht' := (hc.continuousAt.tendsto (x := 0)).comp hu
      rw [hp0] at ht'
      exact hu.prodMk_nhds ht'
    have he : (fun x => F (u x, f x) - G n (u x)) =O[l] fun x => f x - (p n).eval (u x) := by
      have htu : ∀ᶠ x in l, (u x, f x) ∈ U := ht.eventually hU
      have hxu : ∀ᶠ x in l, (u x, (p n).eval (u x)) ∈ U := hx.eventually hU
      refine IsBigO.of_bound (K : ℝ) ((htu.and hxu).mono fun x h => ?_)
      have hd := hLip.dist_le_mul (u x, f x) h.1 (u x, (p n).eval (u x)) h.2
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm] at hd
      exact hd
    exact he.trans (hf.remainder (n + 1))
  let Q : ℝ⟦X⟧ := PowerSeries.mk fun n => coeff n (S n)
  refine ⟨Q, HasAsymptoticPowerSeries.of_remainder fun n => ?_⟩
  have hSn := hS n
  have hcoeff (k : ℕ) (hk : k < n) : coeff k (S n) = coeff k (S k) := by
    refine power_series_coeff_eq_of_remainder hu hne (hS n) (hS k) ?_ (Nat.lt_succ_self k)
    have hp : (fun x => u x ^ (n + 1)) =O[l] fun x => u x ^ (k + 1) :=
      ((isLittleO_pow_pow (𝕜 := ℝ) (by omega : k + 1 < n + 1)).comp_tendsto hu).isBigO
    refine (((hG n).trans hp).neg_left.add (hG k)).congr_left fun x => ?_
    ring
  have he : trunc n (S n) = trunc n Q := by
    ext k
    by_cases hk : k < n
    · simpa only [coeff_trunc, hk, ite_true, Q, coeff_mk] using hcoeff k hk
    · simp [coeff_trunc, hk]
  have hN := hSn.remainder n
  rw [he] at hN
  have hO : (fun x => u x ^ (n + 1)) =O[l] fun x => u x ^ n :=
    ((isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self n)).comp_tendsto hu).isBigO
  exact (((hG n).trans hO).add hN).congr_left fun x => by ring

end Asymptotics
