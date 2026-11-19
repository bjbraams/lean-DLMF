/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of Picard iterates on compact intervals

For a continuous time-dependent vector field that is uniformly Lipschitz in space,
Picard iterates approach any continuous fixed curve uniformly on a compact interval.
The error is bounded by the exponential-series term `(K |t - t₀|)ⁿ / n!` times the
initial uniform error. The initial time may lie anywhere in the interval.
The target is an arbitrary real normed vector space; completeness is not needed.

The factorial estimate adapts Mathlib's
`ODE.FunSpace.dist_iterate_next_apply_le` from
`Mathlib.Analysis.ODE.PicardLindelof`, without a bounded solution-space constraint.

## Main results

* `ODE.continuousOn_picard`: the Picard operator preserves continuity.
* `ODE.dist_iterate_picard_le`: the factorial error bound.
* `ODE.tendstoUniformlyOn_iterate_picard`: compact-uniform convergence to a fixed curve.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology Nat NNReal
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Picard integral operator preserves continuity on a compact real interval when its
initial time belongs to that interval and the vector field is jointly continuous. -/
theorem continuousOn_picard {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {f : ℝ → E → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    {y : ℝ → E} (hy : ContinuousOn y (Icc a b)) (x₀ : E) :
    ContinuousOn (picard f t₀ x₀ y) (Icc a b) := by
  have hc : ContinuousOn (fun t => f t (y t)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk hy) (fun t ht => ⟨ht, mem_univ _⟩)
  have hi : IntervalIntegrable (fun t => f t (y t)) volume a b :=
    hc.intervalIntegrable_of_Icc (ht₀.1.trans ht₀.2)
  rw [show picard f t₀ x₀ y = (fun t => x₀ + ∫ s in t₀..t, f s (y s)) from
    funext fun t => picard_apply]
  simpa only [Pi.add_def, uIcc_of_le (ht₀.1.trans ht₀.2)] using
    (continuousOn_const (c := x₀)).add
    (intervalIntegral.continuousOn_primitive_interval' hi
      (by simpa only [uIcc_of_le (ht₀.1.trans ht₀.2)] using ht₀))

/-- Picard iterates approach a continuous fixed curve with a factorial error bound. The
bound applies on either side of the initial time and requires a global Lipschitz bound only
at times in the compact interval. -/
theorem dist_iterate_picard_le {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {f : ℝ → E → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {x y : ℝ → E} (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    {x₀ : E} (hfix : EqOn x (picard f t₀ x₀ x) (Icc a b)) {C : ℝ}
    (hbound : ∀ t ∈ Icc a b, dist (y t) (x t) ≤ C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    dist ((picard f t₀ x₀)^[n] y t) (x t) ≤
      (K * |t - t₀|) ^ n / n ! * C := by
  have hc : ∀ n : ℕ, ContinuousOn ((picard f t₀ x₀)^[n] y) (Icc a b) := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => simpa only [Function.iterate_succ_apply'] using
        continuousOn_picard ht₀ hf ih x₀
  induction n generalizing t with
  | zero => simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul] using hbound t ht
  | succ n ih =>
    have hi (z : ℝ → E) (hz : ContinuousOn z (Icc a b)) :
        IntervalIntegrable (fun s => f s (z s)) volume t₀ t :=
      (hf.comp (continuousOn_id.prodMk hz) (fun s hs => ⟨hs, mem_univ _⟩)).mono
        (uIcc_subset_Icc ht₀ ht) |>.intervalIntegrable
    rw [Function.iterate_succ_apply', hfix ht, dist_eq_norm, picard_apply, picard_apply,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi _ (hc n)) (hi x hx)]
    -- Adapt the factorial estimate in Mathlib's ODE.FunSpace.dist_iterate_next_apply_le.
    calc
      _ ≤ ∫ s in uIoc t₀ t, (K : ℝ) ^ (n + 1) * |s - t₀| ^ n / n ! * C := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le
          (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsin := (uIcc_subset_Icc ht₀ ht) (uIoc_subset_uIcc hs)
        have hk := (hK s hsin).dist_le_mul ((picard f t₀ x₀)^[n] y s) (x s)
        rw [← dist_eq_norm]
        calc
          _ ≤ K * dist ((picard f t₀ x₀)^[n] y s) (x s) := hk
          _ ≤ K * ((K * |s - t₀|) ^ n / n ! * C) :=
            mul_le_mul_of_nonneg_left (ih hsin) K.coe_nonneg
          _ = (K : ℝ) ^ (n + 1) * |s - t₀| ^ n / n ! * C := by
            rw [mul_pow, pow_succ]
            ring
      _ = (K * |t - t₀|) ^ (n + 1) / (n + 1)! * C := by
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_div,
          MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp

/-- Picard iterates converge uniformly to a continuous fixed curve on a compact interval,
for a jointly continuous vector field with a uniform global Lipschitz bound. -/
theorem tendstoUniformlyOn_iterate_picard {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {f : ℝ → E → E} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {x y : ℝ → E} (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    {x₀ : E} (hfix : EqOn x (picard f t₀ x₀ x) (Icc a b)) :
    TendstoUniformlyOn (fun n => (picard f t₀ x₀)^[n] y) x atTop (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.sub hx)
  have hbound : ∀ t ∈ Icc a b, dist (y t) (x t) ≤ C := by
    simpa only [dist_eq_norm, Pi.sub_apply] using hC
  have hC₀ : 0 ≤ C := (dist_nonneg (x := y t₀) (y := x t₀)).trans (hbound t₀ ht₀)
  let L : ℝ := max |a - t₀| |b - t₀|
  have hL (t : ℝ) (ht : t ∈ Icc a b) : |t - t₀| ≤ L := by
    dsimp only [L]
    rw [abs_le]
    constructor
    · have h := abs_le.mp (le_max_left |a - t₀| |b - t₀|)
      linarith [h.1, ht.1]
    · have h := abs_le.mp (le_max_right |a - t₀| |b - t₀|)
      linarith [h.2, ht.2]
  have hlim : Tendsto (fun n : ℕ => ((K : ℝ) * L) ^ n / n ! * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * L)).mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  refine (dist_iterate_picard_le ht₀ hf hK hx hy hfix hbound n ht).trans_lt ?_
  apply lt_of_le_of_lt ?_ hn
  gcongr
  exact hL t ht
end ODE
