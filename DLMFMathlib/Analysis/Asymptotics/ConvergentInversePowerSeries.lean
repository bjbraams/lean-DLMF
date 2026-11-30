/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Asymptotic expansions of convergent inverse-power series

A geometrically bounded inverse-power series gives its full asymptotic expansion along
any filter where the denominator tends to infinity in norm. The coefficient field need
not be complete because convergence to the specified function is assumed.

The proof bounds each remainder by a geometric tail, using Mathlib's geometric sum
and `HasSum.norm_le_of_bounded`.
-/

public noncomputable section

open Finset Filter
open scoped Topology Asymptotics

namespace Asymptotics

/-- An inverse-power series with a geometric coefficient bound gives a full asymptotic
expansion wherever its denominator tends to infinity in norm. -/
theorem HasAsymptoticExpansion.of_hasSum_of_norm_le_geometric {𝕜 α : Type*} [NormedField 𝕜]
    {l : Filter α} {a : ℕ → 𝕜} {z f : α → 𝕜} {M R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ M * R ^ n)
    (hz : Tendsto (fun x => ‖z x‖) l atTop)
    (hf : ∀ᶠ x in l, HasSum (fun n => a n / z x ^ (n + 1)) (f x)) :
    HasAsymptoticExpansion l (fun n x => (z x ^ (n + 1))⁻¹) a f := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (by simpa only [pow_zero, mul_one] using ha 0)
  intro N
  have hb : (fun x => f x - ∑ j ∈ range N, a j / z x ^ (j + 1)) =O[l]
      fun x => (z x ^ (N + 1))⁻¹ := by
    refine IsBigO.of_bound (2 * M * R ^ N) ?_
    filter_upwards [hf, hz.eventually (eventually_ge_atTop (2 * R)),
      hz.eventually (eventually_gt_atTop 0)] with x hx hxR hx0
    let r := ‖z x‖
    let q := R / r
    let c := M * R ^ N / r ^ (N + 1)
    have hr : 0 < r := hx0
    have hq0 : 0 ≤ q := div_nonneg hR hr.le
    have hq : q ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by dsimp only [r]; linarith)
    have hq1 : |q| < 1 := by rw [abs_of_nonneg hq0]; linarith
    have hc : 0 ≤ c := div_nonneg (mul_nonneg hM (pow_nonneg hR N)) (pow_nonneg hr.le _)
    have hs := (hasSum_nat_add_iff' N).mpr hx
    have hg : HasSum (fun n : ℕ => c * q ^ n) (c / (1 - q)) := by
      simpa only [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hq1).mul_left c
    have ht (n : ℕ) : ‖a (n + N) / z x ^ (n + N + 1)‖ ≤ c * q ^ n := by
      rw [norm_div, norm_pow]
      calc
        ‖a (n + N)‖ / ‖z x‖ ^ (n + N + 1) ≤
            (M * R ^ (n + N)) / r ^ (n + N + 1) := by
          gcongr
          exact ha (n + N)
        _ = c * q ^ n := by
          dsimp only [c, q]
          rw [div_pow, show n + N + 1 = (N + 1) + n by omega, pow_add, pow_add]
          ring
    calc
      ‖f x - ∑ j ∈ range N, a j / z x ^ (j + 1)‖ ≤ c / (1 - q) :=
        hs.norm_le_of_bounded hg ht
      _ ≤ c / (1 / 2) := div_le_div_of_nonneg_left hc (by norm_num) (by linarith)
      _ = 2 * M * R ^ N * ‖(z x ^ (N + 1))⁻¹‖ := by
        dsimp only [c, r]
        rw [norm_inv, norm_pow]
        ring
  exact hb.congr_left fun x => by
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

end Asymptotics
