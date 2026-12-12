/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic

/-!
# The characterizing properties of the Ince polynomials (DLMF §28.31(ii))

The properties that characterize the Ince polynomials `C_p^m`, `S_p^m` and their eigenvalues
`a_p^m`, `b_p^m` (DLMF 28.31.10–28.31.12), packaged as structures.

## Main definitions

* `IsInceCosSpec p m ξ`: `C_p^m(·, ξ)` is a cosine Ince polynomial solving 28.31.3 with
  `η = a_p^m(ξ)`, with exactly `m` zeros in `[0, π)`, all simple, normalized by 28.31.12 and
  positive at `0`; the `a_p^m(ξ)` are distinct; and they exhaust the eigenvalues.
* `IsInceSinSpec p m ξ`: the same for `S_p^m(·, ξ)` and `b_p^m(ξ)`, normalized by
  `S_p^m'(0, ξ) > 0`.

## Main results

* `isInceCosSpec_iff`, `isInceSinSpec_iff`: the structures as conjunctions.
-/

public section

open Complex Set MeasureTheory intervalIntegral

namespace DLMF.Mathieu

/-- The characterizing properties of the cosine Ince polynomial `C_p^m(·, ξ)` and its eigenvalue
`a_p^m(ξ)` (DLMF §28.31(ii), 28.31.10, 28.31.12). -/
structure IsInceCosSpec (p m : ℕ) (ξ : ℝ) : Prop where
  /-- `C_p^m(·, ξ)` is a cosine Ince polynomial. -/
  isPoly : IsInceCosPoly p (fun z => inceC p m z ξ)
  /-- `C_p^m(·, ξ)` solves Ince's equation 28.31.3 with `η = a_p^m(ξ)`. -/
  isInceSolution : IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ)
  /-- `C_p^m(·, ξ)` has exactly `m` zeros in `[0, π)`. -/
  zerosIco_eq : zerosIco (fun z => inceC p m z ξ) = m
  /-- The zeros of `C_p^m(·, ξ)` in `[0, π)` are simple. -/
  deriv_ne_zero : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 →
    deriv (fun z => inceC p m z ξ) x ≠ 0
  /-- The normalization 28.31.12. -/
  normalized : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1
  /-- `C_p^m(0, ξ)` is positive. -/
  pos : 0 < (inceC p m 0 ξ).re
  /-- The eigenvalues `a_p^{m'}(ξ)` of the admissible indices are distinct. -/
  eigenvalue_ne : ∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ
  /-- Every eigenvalue with a nontrivial cosine Ince polynomial solution is some `a_p^{m'}`. -/
  exists_eq_eigenvalue : ∀ η : ℂ,
    (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
    ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ

/-- The characterizing properties of the sine Ince polynomial `S_p^m(·, ξ)` and its eigenvalue
`b_p^m(ξ)` (DLMF §28.31(ii), 28.31.11, 28.31.12). -/
structure IsInceSinSpec (p m : ℕ) (ξ : ℝ) : Prop where
  /-- `S_p^m(·, ξ)` is a sine Ince polynomial. -/
  isPoly : IsInceSinPoly p (fun z => inceS p m z ξ)
  /-- `S_p^m(·, ξ)` solves Ince's equation 28.31.3 with `η = b_p^m(ξ)`. -/
  isInceSolution : IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ)
  /-- `S_p^m(·, ξ)` has exactly `m` zeros in `[0, π)`. -/
  zerosIco_eq : zerosIco (fun z => inceS p m z ξ) = m
  /-- The zeros of `S_p^m(·, ξ)` in `[0, π)` are simple. -/
  deriv_ne_zero : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 →
    deriv (fun z => inceS p m z ξ) x ≠ 0
  /-- The normalization 28.31.12. -/
  normalized : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1
  /-- `S_p^m'(0, ξ)` is positive. -/
  pos : 0 < (deriv (fun z => inceS p m z ξ) 0).re
  /-- The eigenvalues `b_p^{m'}(ξ)` of the admissible indices are distinct. -/
  eigenvalue_ne : ∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m →
    inceB p m' ξ ≠ inceB p m ξ
  /-- Every eigenvalue with a nontrivial sine Ince polynomial solution is some `b_p^{m'}`. -/
  exists_eq_eigenvalue : ∀ η : ℂ,
    (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
    ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ

/-- `IsInceCosSpec p m ξ` as a conjunction. -/
theorem isInceCosSpec_iff {p m : ℕ} {ξ : ℝ} :
    IsInceCosSpec p m ξ ↔
      IsInceCosPoly p (fun z => inceC p m z ξ) ∧
        IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
        zerosIco (fun z => inceC p m z ξ) = m ∧
        (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 →
          deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
        (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
        0 < (inceC p m 0 ξ).re ∧
        (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
        (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
          ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- `IsInceSinSpec p m ξ` as a conjunction. -/
theorem isInceSinSpec_iff {p m : ℕ} {ξ : ℝ} :
    IsInceSinSpec p m ξ ↔
      IsInceSinPoly p (fun z => inceS p m z ξ) ∧
        IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
        zerosIco (fun z => inceS p m z ξ) = m ∧
        (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 →
          deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
        (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
        0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
        (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
        (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
          ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

end DLMF.Mathieu
