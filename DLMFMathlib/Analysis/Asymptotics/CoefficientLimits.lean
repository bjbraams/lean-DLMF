/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Recovering asymptotic coefficients by normalized limits

If `f` has an asymptotic expansion in scalar functions `φ n`, subtracting the terms below
index `N` and dividing by `φ N` recovers the vector coefficient `a N`. Only the local scale
condition `φ (N + 1) = o(φ N)` and eventual nonvanishing of `φ N` are needed. The coefficients
may lie in any normed space over any normed field; completeness is unnecessary.

`HasAsymptoticExpansion.tendsto_inv_smul_sub_sum` uses Mathlib's normalized little-o limit.
`HasAsymptoticExpansion.isEquivalent_leading` identifies the leading term when its
coefficient is nonzero, requiring only the first adjacent scale comparison.
-/

public noncomputable section

open Filter Finset
open scoped Topology

namespace Asymptotics

variable {α K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  {l : Filter α} {φ : ℕ → α → K} {a : ℕ → E} {f : α → E}

/-- The normalized remainder after the terms below `N` tends to the coefficient at `N`.
Only the scale comparison at these two adjacent indices is assumed. -/
theorem HasAsymptoticExpansion.tendsto_inv_smul_sub_sum (hf : HasAsymptoticExpansion l φ a f)
    (N : ℕ) (hφ : φ (N + 1) =o[l] φ N) (hne : ∀ᶠ x in l, φ N x ≠ 0) :
    Tendsto (fun x => (φ N x)⁻¹ • (f x - ∑ n ∈ range N, φ n x • a n)) l (𝓝 (a N)) := by
  have hs : (fun x => f x - ∑ n ∈ range N, φ n x • a n - φ N x • a N) =o[l] φ N :=
    ((hf (N + 1)).trans_isLittleO hφ).congr_left fun x => by rw [sum_range_succ]; abel
  have h := hs.tendsto_inv_smul_nhds_zero
  have he := h.add_const (a N)
  simp only [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hne] with x hx
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ hx, one_smul, sub_add_cancel]

/-- If the next scale is negligible and the initial coefficient is nonzero,
an asymptotic expansion is equivalent to its initial term. -/
theorem HasAsymptoticExpansion.isEquivalent_leading
    (hf : HasAsymptoticExpansion l φ a f) (hscale : φ 1 =o[l] φ 0) (ha : a 0 ≠ 0) :
    f ~[l] (fun x => φ 0 x • a 0) := by
  have he : (fun x => f x - φ 0 x • a 0) =o[l] φ 0 := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      (hf 1).trans_isLittleO hscale
  have ht : (fun x => f x - φ 0 x • a 0) =o[l]
      (fun x => ‖a 0‖ * ‖φ 0 x‖) :=
    (isLittleO_const_mul_right_iff (norm_ne_zero_iff.mpr ha)).mpr he.norm_right
  exact (ht.congr_right (fun x => by rw [norm_smul, mul_comm])).of_norm_right

end Asymptotics
