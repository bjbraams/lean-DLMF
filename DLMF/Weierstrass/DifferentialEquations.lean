/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

public import DLMF.Weierstrass.EllipticFunctionsAndInvariants

/-!
# Differential equations for `℘` (DLMF §23.3(ii))

The factored form of the differential equation of `℘` and the higher-order equations, stated
for `z ∉ 𝕃`.

## Main results

* `derivWeierstrassP_sq_eq_prod`: `℘'(z)² = 4(℘(z) - e₁)(℘(z) - e₂)(℘(z) - e₃)`
  (DLMF 23.3.11).
* `deriv_derivWeierstrassP`: `℘''(z) = 6℘(z)² - g₂/2` (DLMF 23.3.12).
* `deriv_deriv_derivWeierstrassP`: `℘'''(z) = 12℘(z)℘'(z)` (DLMF 23.3.13).

## Implementation notes

The first-order equation 23.3.10 is Mathlib's `PeriodPair.derivWeierstrassP_sq` (pointer in
`DLMF.Weierstrass.MathlibCoverage`). Derivatives are Lean's `deriv`; Mathlib's
`deriv_weierstrassP` identifies `deriv ℘` with `℘'` everywhere (with junk values on the
lattice).


## Upstream results

The proof of `DLMF.Weierstrass.deriv_derivWeierstrassP` uses `PeriodPair.deriv_derivWeierstrassP`
from `TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem`.

-/

public section

open Complex PeriodPair

noncomputable section

namespace DLMF.Weierstrass

namespace HalfPeriods

variable (H : HalfPeriods)

/-- DLMF 23.3.11: `℘'(z)² = 4(℘(z) - e₁)(℘(z) - e₂)(℘(z) - e₃)` for `z ∉ 𝕃`. -/
@[dlmf 23.3.E11]
theorem derivWeierstrassP_sq_eq_prod {z : ℂ} (hz : z ∉ H.lattice) :
    H.derivWeierstrassP z ^ 2 =
      4 * (H.weierstrassP z - H.e 1) * (H.weierstrassP z - H.e 2) * (H.weierstrassP z - H.e 3) := by
  rw [← H.cubic_eq_mul]
  exact H.periodPair.derivWeierstrassP_sq z hz

end HalfPeriods

/-- `℘'` does not vanish identically off the lattice. -/
private lemma not_forall_derivWeierstrassP_eq_zero (L : PeriodPair) :
    ¬ ∀ w ∈ (L.latticeᶜ : Set ℂ), ℘'[L] w = 0 := by
  intro h
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hD : ∀ w ∈ (L.latticeᶜ : Set ℂ), HasDerivAt ℘[L] 0 w := by
    intro w hw
    have := (L.differentiableOn_weierstrassP w hw).differentiableAt (hU.mem_nhds hw)
    simpa [h w hw] using this.hasDerivAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ L.lattice := ⟨_, L.ω₁_div_two_notMem_lattice⟩
  have hc : ∀ w ∈ (L.latticeᶜ : Set ℂ), ℘[L] w = ℘[L] z₀ := fun w hw =>
    hU.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).deriv) hw hz₀
  have hev : ℘[L] =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ ↦ ℘[L] z₀ := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    exact hc w fun hl => hw ⟨hl, hw0⟩
  have h1 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hev] at h1
  classical
  rw [meromorphicOrderAt_const] at h1
  split_ifs at h1 <;> revert h1 <;> decide

/-- DLMF 23.3.12: `℘''(z) = 6℘(z)² - g₂/2` for `z ∉ 𝕃`. -/
@[dlmf 23.3.E12]
theorem deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  apply_rules [PeriodPair.deriv_derivWeierstrassP]


/-- DLMF 23.3.13: `℘'''(z) = 12℘(z)℘'(z)` for `z ∉ 𝕃` (derived from 23.3.12). -/
@[dlmf 23.3.E13]
theorem deriv_deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (deriv ℘'[L]) z = 12 * ℘[L] z * ℘'[L] z := by
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hev : deriv ℘'[L] =ᶠ[nhds z] fun w ↦ 6 * ℘[L] w ^ 2 - L.g₂ / 2 :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ deriv_derivWeierstrassP L hw
  rw [hev.deriv_eq]
  have hd : HasDerivAt ℘[L] (℘'[L] z) z := by
    have := (L.differentiableOn_weierstrassP z hz).differentiableAt (hU.mem_nhds hz)
    simpa using this.hasDerivAt
  have : HasDerivAt (fun w ↦ 6 * ℘[L] w ^ 2 - L.g₂ / 2) (12 * ℘[L] z * ℘'[L] z) z := by
    convert ((hd.fun_pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1
    push_cast; ring
  exact this.deriv

end DLMF.Weierstrass
