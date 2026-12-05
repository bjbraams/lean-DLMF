/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Multidimensional.LaguerreSelbergLimit
import DLMF.Selberg.IntegralExtensions

/-!
# The Laguerre form of the Selberg integral on its domain of convergence

DLMF 5.14.5 on the whole domain `Re a > 0`, `Re c > -min(1/n, Re a/(n-1))`, from the
Laguerre–Selberg moment integral `DLMF.Selberg.laguerre_selberg_moment` (Aomoto's formula
continued analytically in `c`, then the limit `(1 - x/N)^N → e^{-x}`).

## Main results

* `selberg_laguerrePolynomialL'`: DLMF 5.14.5 on its whole domain.
* `selberg_laguerrePolynomialL`: DLMF 5.14.5 for `Re c > 0`.
-/

public section

open Complex MeasureTheory

noncomputable section

namespace DLMF.Gamma

/-- Laguerre form of the Selberg integral, DLMF 5.14.5, on the whole domain of convergence
`Re a > 0`, `Re c > -1/n`, `Re a + (n - 1) Re c > 0` (that is, `Re c > -min(1/n, Re a/(n-1))`):
the integral over `(0, ∞)ⁿ` of `t₁ ⋯ tₘ ∏ tᵢ^(a-1) e^(-tᵢ) |Δ(t)|^(2c)` is an explicit product
of Gamma values. -/
@[dlmf 5.14.E5]
theorem selberg_laguerrePolynomialL' {n m : ℕ} {a c : ℂ} (hm : m ≤ n)
    (ha : 0 < a.re) (hc : -1 / (n : ℝ) < c.re) (hac : 0 < a.re + ((n - 1 : ℕ) : ℝ) * c.re) :
    ∫ t : Fin n → ℝ in Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ),
        (∏ i : Fin m, (t (Fin.castLE hm i) : ℂ)) *
          (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * Complex.exp (-(t i : ℂ))) *
          ((|vandermonde t| : ℝ) : ℂ) ^ (2 * c) =
      (∏ k : Fin m, (a + (n - 1 - k : ℕ) * c)) *
        (∏ k : Fin n, Complex.Gamma (a + (n - 1 - k : ℕ) * c) *
          Complex.Gamma (1 + ((k : ℕ) + 1) * c)) /
        Complex.Gamma (1 + c) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := Nat.le_zero.mp hm
    have hset : (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ) : Set (Fin 0 → ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun t => fun i => i.elim0
    rw [hset, Measure.restrict_univ]
    simp [vandermonde, Measure.real, volume_pi]
  have h := DLMF.Selberg.laguerre_selberg_moment hn hm ha (Or.inr ⟨hc, hac⟩)
  have hset : DLMF.Selberg.initialSegment n m = Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [DLMF.Selberg.initialSegment, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_filter, Fin.castLEEmb_apply]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; simp
  have hL : ∀ t : Fin n → ℝ, (∏ i ∈ DLMF.Selberg.initialSegment n m, (t i : ℂ)) *
      (∏ i, (t i : ℂ) ^ (a - 1) * exp (-(t i : ℂ))) * DLMF.Selberg.vandermondeAbsPow n c t =
      (∏ i : Fin m, (t (Fin.castLE hm i) : ℂ)) *
        (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * Complex.exp (-(t i : ℂ))) *
        ((|vandermonde t| : ℝ) : ℂ) ^ (2 * c) := fun t => by
    rw [hset, Finset.prod_map, ← prod_ite_abs_cpow_eq]
    rfl
  simp_rw [hL] at h
  rw [h]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : Complex.Gamma (1 + c) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    have := (div_lt_iff₀ hn0).mp hc
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Complex.add_re, Complex.one_re]
    nlinarith
  have hrefl : ∏ k : Fin n, Complex.Gamma (a + (n - 1 - k : ℕ) * c) =
      ∏ k : Fin n, Complex.Gamma (a + (k : ℕ) * c) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => Complex.Gamma (a + (n - 1 - k : ℕ) * c)) n,
      Fin.prod_univ_eq_prod_range (fun k => Complex.Gamma (a + (k : ℕ) * c)) n]
    exact Finset.prod_range_reflect (fun k => Complex.Gamma (a + (k : ℕ) * c)) n
  have hite : ∀ j ∈ Finset.range n, (Gamma (a + j * c) *
      if j = 0 then 1 else Gamma (1 + (j + 1) * c) / Gamma (1 + c)) =
      Gamma (a + j * c) * Gamma (1 + (j + 1) * c) / Gamma (1 + c) := by
    intro j _
    split_ifs with hj
    · subst hj; push_cast; field_simp; ring_nf
    · ring
  rw [Finset.prod_congr rfl hite, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← Fin.prod_univ_eq_prod_range (fun i => a + ((n - 1 - i : ℕ) : ℂ) * c) m,
    ← Fin.prod_univ_eq_prod_range (fun j : ℕ => Gamma (a + j * c) * Gamma (1 + (j + 1) * c)) n,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hrefl]
  ring

/-- Laguerre form of the Selberg integral, DLMF 5.14.5, for `Re a > 0` and `Re c > 0`: the
integral over `(0, ∞)ⁿ` of `t₁ ⋯ tₘ ∏ tᵢ^(a-1) e^(-tᵢ) |Δ(t)|^(2c)` is an explicit product of
Gamma values. -/
@[dlmf 5.14.E5]
theorem selberg_laguerrePolynomialL {n m : ℕ} {a c : ℂ} (hm : m ≤ n)
    (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t : Fin n → ℝ in Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ),
        (∏ i : Fin m, (t (Fin.castLE hm i) : ℂ)) *
          (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * Complex.exp (-(t i : ℂ))) *
          ((|vandermonde t| : ℝ) : ℂ) ^ (2 * c) =
      (∏ k : Fin m, (a + (n - 1 - k : ℕ) * c)) *
        (∏ k : Fin n, Complex.Gamma (a + (n - 1 - k : ℕ) * c) *
          Complex.Gamma (1 + ((k : ℕ) + 1) * c)) /
        Complex.Gamma (1 + c) ^ n := by
  refine selberg_laguerrePolynomialL' hm ha ?_ ?_
  · have : -1 / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
    linarith
  · positivity

end DLMF.Gamma
