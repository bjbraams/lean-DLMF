/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
public import DLMF.Mathieu.Basic.Functions
import DLMF.Mathieu.Hill.InceLimits
import DLMF.Mathieu.Hill.InceSpec

/-!
# Ince polynomials (DLMF §28.31(ii))

The Ince polynomials `C_p^m`, `S_p^m` of `DLMF.Mathieu.Hill.Basic` and their eigenvalues
`a_p^m`, `b_p^m` (DLMF 28.31.10–28.31.15). The limits 28.31.14–28.31.15 use the Mathieu
functions `ce_m`, `se_m` and eigenvalues `a_m`, `b_m` of `DLMF.Mathieu.Basic` (real `q`).

## Main results

* `inceC_spec`, `inceS_spec`: the Ince polynomials and their eigenvalues
  (DLMF 28.31.10–28.31.12).
* `ince_tendsto_xi_zero`: limits as `ξ → 0` (DLMF 28.31.13).
* `ince_tendsto_mathieu`: limit to Mathieu functions (DLMF 28.31.14–28.31.15).

## Implementation notes

The admissible indices are `m ≤ p`, `m ≡ p (mod 2)` (and `m ≥ 1` for `S_p^m`), as in
DLMF 28.31.10–28.31.11 (`m = 0, 1, …, n` with `p = 2n`, `2n + 1`, `2n + 2`). The limits
28.31.13 were checked numerically (finite eigenproblems for `p ≤ 6`, `ξ = 0.8`).
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Classical

namespace DLMF.Mathieu

/-! ### Ince polynomials (§28.31(ii)) -/

/-- **Ince polynomials `C_p^m` and eigenvalues `a_p^m`** (DLMF §28.31(ii), 28.31.10, 28.31.12):
for a nonnegative integer `p`, real `ξ` and `m ≤ p`, `m ≡ p (mod 2)`, `C_p^m(·, ξ)` is a cosine
Ince polynomial solving 28.31.3 with `η = a_p^m(ξ)`, with exactly `m` zeros in `[0, π)`, all
simple, normalized by 28.31.12 and positive at `0`; the `a_p^m(ξ)` are real and distinct; and
every (complex) `η` admitting a nontrivial cosine Ince polynomial solution is one of them. -/
@[dlmf 28.31.ii, dlmf 28.31.E10, dlmf 28.31.E12]
theorem inceC_spec {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re ∧
      (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) :=
  inceC_spec_aux hm hpm ξ

/-- **Ince polynomials `S_p^m` and eigenvalues `b_p^m`** (DLMF §28.31(ii), 28.31.11,
28.31.12): for `1 ≤ m ≤ p`, `m ≡ p (mod 2)` and real `ξ`, `S_p^m(·, ξ)` is a sine Ince
polynomial solving 28.31.3 with `η = b_p^m(ξ)`, with exactly `m` zeros in `[0, π)` (including
`z = 0`), all simple, normalized by 28.31.12 with `S_p^m'(0, ξ) > 0`; the `b_p^m(ξ)` are real
and distinct; and every `η` admitting a nontrivial sine Ince polynomial solution is one of
them. -/
@[dlmf 28.31.ii, dlmf 28.31.E11, dlmf 28.31.E12]
theorem inceS_spec {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) :=
  inceS_spec_aux hm1 hm hpm ξ

/-- **Limits as `ξ → 0`** (DLMF 28.31.13): `C_p^0(x, ξ) → 1/√2`, `C_p^m(x, ξ) → cos(mx)`,
`S_p^m(x, ξ) → sin(mx)` (`m ≠ 0`), and `a_p^m(ξ), b_p^m(ξ) → m²`, for fixed real `x` and
admissible `p, m`. -/
@[dlmf 28.31.E13]
theorem ince_tendsto_xi_zero {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (x : ℝ) :
    (m = 0 → Tendsto (fun ξ : ℝ => inceC p 0 x ξ) (𝓝 0) (𝓝 (1 / Real.sqrt 2 : ℝ))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0) (𝓝 (Complex.cos (m * x)))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceS p m x ξ) (𝓝 0) (𝓝 (Complex.sin (m * x)))) ∧
      Tendsto (fun ξ : ℝ => inceA p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2)) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceB p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2))) :=
  ince_tendsto_xi_zero_of_spec @inceC_spec @inceS_spec hm hpm x

/-- **Limit to Mathieu functions** (DLMF 28.31.14–28.31.15): if `p → ∞` (through integers
`≡ m mod 2`) and `ξ → 0` with `pξ → 2q` (real `q`), then `C_p^m(x, ξ) → ce_m(x, q)`,
`S_p^m(x, ξ) → se_m(x, q)` (`m ≥ 1`), `a_p^m(ξ) → a_m(q)` and `b_p^m(ξ) → b_m(q)` (`m ≥ 1`). -/
@[dlmf 28.31.E14, dlmf 28.31.E15]
theorem ince_tendsto_mathieu {m : ℕ} {q : ℝ} {P : ℕ → ℕ} {Ξ : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hPm : ∀ j, P j % 2 = m % 2) (hΞ : Tendsto Ξ atTop (𝓝 0))
    (hPΞ : Tendsto (fun j => (P j : ℝ) * Ξ j) atTop (𝓝 (2 * q))) (x : ℝ) :
    Tendsto (fun j => inceC (P j) m x (Ξ j)) atTop (𝓝 (mathieuCe m x q)) ∧
      Tendsto (fun j => inceA (P j) m (Ξ j)) atTop (𝓝 (mathieuA m q)) ∧
      (1 ≤ m → Tendsto (fun j => inceS (P j) m x (Ξ j)) atTop (𝓝 (mathieuSe m x q))) ∧
      (1 ≤ m → Tendsto (fun j => inceB (P j) m (Ξ j)) atTop (𝓝 (mathieuB m q))) := by
  sorry

end DLMF.Mathieu
