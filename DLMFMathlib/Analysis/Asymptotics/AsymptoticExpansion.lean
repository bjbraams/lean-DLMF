/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Asymptotic expansions: complements to TauCeti

Poincaré asymptotic expansions `f ~ ∑ aₙ φₙ` along a filter `l` (Temme, *Special Functions*,
§2.2; DLMF §2.1(iii)) are defined in TauCeti
(`TauCeti.Analysis.Asymptotics.AsymptoticExpansion`, adapted from an earlier version of this
file): `Asymptotics.IsAsymptoticScale l φ` says `φ (n + 1) =o[l] φ n` for all `n`, and
`Asymptotics.HasAsymptoticExpansion l φ a f` says that for every `N` the remainder
`f - ∑_{n<N} φₙ • aₙ` is `O(φ_N)` along `l`. TauCeti also supplies their defining lemmas,
linearity, congruence, change of scale, the `o(φ_N)` remainder and uniqueness of the
coefficients. This module re-exports that API and adds the results TauCeti lacks.

## Main results

* `Asymptotics.HasAsymptoticExpansion.unique_pow_sub`: coefficients in powers of `z - c` are
  unique on a punctured relative neighbourhood of an accumulation point `c`.
* `Asymptotics.isAsymptoticScale_rpow_neg`: the scale `x ↦ x^{-(n+μ)}` at `+∞`.
-/

public section

noncomputable section

open Filter Finset

open scoped Topology

namespace Asymptotics

variable {α 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {l : Filter α} {φ : ℕ → α → 𝕜}

@[deprecated HasAsymptoticExpansion.smul_left (since := "2026-11-28")]
alias HasAsymptoticExpansion.mul_left := HasAsymptoticExpansion.smul_left

/-- Coefficients in powers of `z - c` are unique on the punctured relative neighbourhood
`𝓝[X \ {c}] c`, provided that filter is nontrivial (`c` is an accumulation point of `X`). No
value of the function at `c` is prescribed. -/
theorem HasAsymptoticExpansion.unique_pow_sub {X : Set 𝕜} {c : 𝕜} {a b : ℕ → E}
    {f : 𝕜 → E} (hX : (𝓝[X \ {c}] c).NeBot)
    (ha : HasAsymptoticExpansion (𝓝[X \ {c}] c) (fun n z => (z - c) ^ n) a f)
    (hb : HasAsymptoticExpansion (𝓝[X \ {c}] c) (fun n z => (z - c) ^ n) b f) : a = b := by
  have hw : Tendsto (fun z : 𝕜 => z - c) (𝓝[X \ {c}] c) (𝓝 0) := by
    have ht : Tendsto (fun z : 𝕜 => z - c) (𝓝 c) (𝓝 (c - c)) :=
      (continuousAt_id.sub continuousAt_const).tendsto
    simpa only [sub_self] using ht.mono_left (nhdsWithin_le_nhds (s := X \ {c}))
  have hne : ∀ᶠ z : 𝕜 in 𝓝[X \ {c}] c, z ≠ c := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz.2
  exact HasAsymptoticExpansion.unique (isAsymptoticScale_pow hw)
    (fun n => (hne.mono fun z hz => pow_ne_zero n (sub_ne_zero.mpr hz)).frequently) ha hb

/-- For every real `μ`, the functions `x ↦ x^{-(n+μ)}`, `n ∈ ℕ`, form an asymptotic scale at
`+∞`. -/
theorem isAsymptoticScale_rpow_neg (μ : ℝ) :
    IsAsymptoticScale atTop (fun (n : ℕ) (x : ℝ) => x ^ (-((n : ℝ) + μ))) := by
  refine IsAsymptoticScale.of_isLittleO fun n => ?_
  have h0 : (fun x : ℝ => x⁻¹) =o[atTop] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr tendsto_inv_atTop_zero
  have h := h0.mul_isBigO (isBigO_refl (fun x : ℝ => x ^ (-((n : ℝ) + μ))) atTop)
  refine (h.congr' ?_ (Eventually.of_forall fun x => one_mul _)).congr_left fun x => rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  push_cast
  rw [show -((n : ℝ) + 1 + μ) = -1 + -((n : ℝ) + μ) by ring, Real.rpow_add hx,
    Real.rpow_neg_one]

end Asymptotics
