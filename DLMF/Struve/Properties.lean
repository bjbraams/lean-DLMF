/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Functions
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Struve.SeriesAndEquations
import DLMF.Struve.Poisson
import DLMF.Bessel.NeumannSeries
import DLMF.Bessel.Elementary
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Bessel.WeberSeries
import DLMF.Bessel.RegularizedSeries
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Struve.HalfIntegerOrders

/-!
# Struve Bessel expansions, recurrences and derivatives

Expansions of the Struve functions in Bessel functions and products of Bessel functions, and
the recurrences and derivative formulas (DLMF §11.4, with the weighted derivatives of
DLMF 11.7.1–11.7.4). The half-integer orders, the nonnegativity of `H_ν` and the Bessel
expansions DLMF 11.4.18–11.4.19 live in `DLMF.Struve.HalfIntegerOrders`.

## Main results

* `hasSum_besselJ_half_struveH`: the expansion in Bessel functions DLMF 11.4.20.
* `struveH_zero_odd`, `struveH_zero_products`, `struveH_one_even`, `struveH_one_products`:
  DLMF 11.4.21–11.4.22.
* `struveH_recurrence`, `struveH_derivative`, `struveL_recurrence`, `struveL_derivative`:
  DLMF 11.4.23–11.4.26.
* `hasDerivAt_cpow_mul_struveH`, `hasDerivAt_cpow_neg_mul_struveH`, `hasDerivAt_cpow_mul_struveL`,
  `hasDerivAt_cpow_neg_mul_struveL`: DLMF 11.4.27–11.4.30.
* `struveH_iterated_weighted_deriv`, `struveL_iterated_weighted_deriv`: DLMF 11.4.31.
* `struveH_zero_deriv`, `struveH_one_weighted_deriv`, `struveL_zero_deriv`,
  `struveL_one_weighted_deriv`: DLMF 11.4.32–11.4.33.

## Implementation notes

The calculus uses the regularized quadratic gauge from `DLMF.Struve.Basic`; integral
orders extend across the origin by entire-function uniqueness.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Struve

open DLMF.Bessel


/-- The series DLMF 11.4.20: for `ν + 1/2 ≠ 0, -1, …` and `z` in the slit
plane, `H_ν(z) = (z/2)^{ν+1/2} / Γ(ν + 1/2) ∑_{k ≥ 0} (z/2)^k / (k! (k + ν + 1/2)) J_{k+1/2}(z)`. -/
@[dlmf 11.4.E20]
theorem hasSum_besselJ_half_struveH (ν : ℂ) (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (z / 2) ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) *
        ((z/2)^k/((k.factorial:ℂ)*(k+ν+1/2))*besselJ (k+1/2) z)) (struveH ν z) := by
  have hz0 := slitPlane_ne_zero hz
  have hw0 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  set a : ℕ → ℂ := fun k => 1 / ((k ! : ℂ) * (k + ν + 1 / 2)) with ha_def
  obtain ⟨B, hB0, hB⟩ := exists_norm_recip_nat_add_le (ν + 1 / 2 : ℂ)
  have ha : ∀ k, ‖a k‖ ≤ B * 1 ^ k := fun k => by
    have hf : (1 : ℝ) ≤ k ! := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [ha_def]
    rw [one_pow, mul_one, one_div, mul_inv, norm_mul, norm_inv, Complex.norm_natCast,
      show (k : ℂ) + ν + 1 / 2 = k + (ν + 1 / 2) by ring]
    calc (k ! : ℝ)⁻¹ * ‖((k : ℂ) + (ν + 1 / 2))⁻¹‖ ≤ 1 * B := by
          gcongr
          · exact inv_le_one_of_one_le₀ hf
          · exact hB k
      _ = B := one_mul B
  have hx : ∀ i : ℕ, (ν + 1 / 2 : ℂ) + i ≠ 0 := fun i h => hν i (by linear_combination h)
  have hcoeff : ∀ j, neumannCoeff (1 / 2) (-1) a (fun k => k) j =
      (-1) ^ j / (Gamma (1 / 2 + j + 1) * ∏ i ∈ Finset.range (j + 1), (ν + 1 / 2 + (i : ℂ))) := by
    intro j
    rw [div_mul_eq_div_div_swap, ← sum_antidiagonal_neg_one_pow_div_add j hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [regularizedHGFunCoeff_empty, ha_def]
    dsimp only
    have hj : (j : ℂ) = p.1 + p.2 := by exact_mod_cast hp.symm
    rw [hj, show 1 / 2 + ((p.1 : ℕ) : ℂ) + 1 + ((p.2 : ℕ) : ℂ) = 1 / 2 + (p.1 + p.2) + 1 by
      ring, show (p.1 : ℂ) + ν + 1 / 2 = ν + 1 / 2 + p.1 by ring]
    simp only [div_eq_mul_inv, one_mul, mul_inv]
    ring
  have h := hasSum_besselJ_neumann_of_coeff hz0 (1 / 2) a (fun k => k) (fun k => k)
    (fun k => by ring)
    (summable_neumann_of_norm_le zero_le_one ha _ (fun k => ⟨le_rfl, by omega⟩) _) _ hcoeff
  have h2 := h.mul_left ((z / 2) ^ (ν + 1 / 2) / Gamma (ν + 1 / 2))
  convert h2 using 1
  · funext k
    simp only [ha_def]
    rw [show (k : ℂ) + 1 / 2 = 1 / 2 + k by ring]
    ring
  · have hkey : (z / 2) ^ (ν + 1 / 2) / Gamma (ν + 1 / 2) * (z / 2) ^ (1 / 2 : ℂ) =
        (z / 2) ^ (ν + 1) / Gamma (ν + 1 / 2) := by
      rw [div_mul_eq_mul_div, ← cpow_add _ _ hw0]
      ring_nf
    rw [← mul_assoc, hkey, struveH, struveHCore,
      show ∀ X Y : ℂ, X / Gamma (ν + 1 / 2) * Y = X * ((Gamma (ν + 1 / 2))⁻¹ * Y) from
        fun X Y => by ring,
      ← tsum_mul_left (α := ℂ) (a := (Gamma (ν + 1 / 2))⁻¹)]
    congr 1
    refine tsum_congr fun j => ?_
    have hG := Gamma_add_nat_succ_eq_prod hx j
    have hG0 : Gamma (ν + 1 / 2) ≠ 0 :=
      Complex.Gamma_ne_zero fun m h => hν m (by linear_combination h)
    rw [struveCoeff, show (j : ℂ) + ν + 3 / 2 = ν + 1 / 2 + j + 1 by ring, hG,
      show (j : ℂ) + 3 / 2 = 1 / 2 + j + 1 by ring, pow_mul]
    field_simp

/-- The series with terms `(fun k : ℕ => 4/π*besselJ (2*k+1) z/(2*k+1))` converges to `(struveH 0
z)`. -/
@[dlmf 11.4.E21]
theorem struveH_zero_odd {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => 4 / π * besselJ (2 * k + 1) z / (2 * k + 1)) (struveH 0 z) := by
  have h := hasSum_besselJ_order_two_mul_struveH 0
      (fun n h => by have := congrArg re h; simp at this;
                     linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    (fun n h => by have := congrArg re h; simp at this;
                   linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hz
  have hhalf : Gamma (1 / 2) = (Real.sqrt π : ℂ) := by
    rw [Gamma_one_half_eq, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hpi : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  convert h using 1
  funext k
  have h3 : (2 * k + 1 : ℂ) ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [zero_add, mul_zero, add_zero]
  rw [hhalf, show (k : ℂ) + 1 = k + 1 by rfl, Complex.Gamma_nat_eq_factorial, ← hpi]
  field_simp

/-- The series with terms `(fun k : ℕ => 2*(-1)^k*(besselJ (k+1/2) (z/2))^2)` converges to
`(struveH 0 z)`. -/
@[dlmf 11.4.E21]
theorem struveH_zero_products {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => 2 * (-1) ^ k * (besselJ (k + 1 / 2) (z / 2)) ^ 2) (struveH 0 z) := by
  have hx := div_two_mem_slitPlane hz
  set u : ℂ := z / 4 with hu
  set f : ℕ × ℕ → ℂ := fun p => 2 * (-1) ^ p.1 * u ^ (2 * p.1 + 1) *
    (pochhammer (2 * p.1 + p.2 + 2 : ℂ) p.2 * (-(u ^ 2)) ^ p.2 / p.2 ! *
      ((Gamma (p.1 + p.2 + 3 / 2))⁻¹) ^ 2) with hf
  obtain ⟨C, hC0, hC⟩ := exists_norm_recip_Gamma_add_nat_le (3 / 2 : ℂ)
  -- absolute summability
  have hsum : Summable fun p => ‖f p‖ := by
    have hg := Real.summable_pow_div_factorial (16 * ‖u‖ ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)).mul_left
        (4 * C ^ 2 * ‖u‖))
    obtain ⟨k, m⟩ := p
    simp only [hf]
    rw [mul_div_right_comm, pochhammer_div_factorial_eq_choose]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_ofNat]
    have hch : ((2 * k + 2 * m + 1).choose m : ℝ) ≤ 2 * 4 ^ (k + m) := by
      have := Nat.choose_le_two_pow (2 * k + 2 * m + 1) m
      have h' : (2 : ℕ) ^ (2 * k + 2 * m + 1) = 2 * 4 ^ (k + m) := by
        rw [pow_succ, show 2 * k + 2 * m = 2 * (k + m) by ring, pow_mul]; norm_num; ring
      exact_mod_cast h' ▸ this
    have hG := hC (k + m)
    rw [show (3 / 2 : ℂ) + ((k + m : ℕ) : ℂ) = k + m + 3 / 2 by push_cast; ring] at hG
    have hfac : ((k ! : ℝ) * m !) ≤ ((k + m)! : ℝ) ^ 2 := by
      have h1 : ((k ! : ℝ) * m !) ≤ (k + m)! := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add k m)
      have h2 : (1 : ℝ) ≤ (k + m)! := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      nlinarith
    have hk0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hm0 : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    calc 2 * ‖u‖ ^ (2 * k + 1) * (((2 * k + 2 * m + 1).choose m : ℝ) * (‖u‖ ^ 2) ^ m *
          ‖(Gamma (k + m + 3 / 2))⁻¹‖ ^ 2)
        ≤ 2 * ‖u‖ ^ (2 * k + 1) * ((2 * 4 ^ (k + m)) * (‖u‖ ^ 2) ^ m *
          (C * (2 ^ (k + m) / (k + m)!)) ^ 2) := by gcongr
      _ = 4 * C ^ 2 * ‖u‖ * ((16 * ‖u‖ ^ 2) ^ k * (16 * ‖u‖ ^ 2) ^ m / ((k + m)! : ℝ) ^ 2) := by
          have e1 : (4 : ℝ) ^ (k + m) = (2 ^ (k + m)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have e2 : (16 * ‖u‖ ^ 2) ^ k * (16 * ‖u‖ ^ 2) ^ m =
              (2 ^ (k + m)) ^ 4 * (‖u‖ ^ (2 * k) * (‖u‖ ^ 2) ^ m) := by
            rw [mul_pow, mul_pow, show (16 : ℝ) ^ k = (2 ^ k) ^ 4 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num,
              show (16 : ℝ) ^ m = (2 ^ m) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
              pow_add, mul_pow, ← pow_mul]
            ring
          rw [e1, e2, pow_succ]
          generalize (2 : ℝ) ^ (k + m) = X
          field_simp
          ring
      _ ≤ 4 * C ^ 2 * ‖u‖ * ((16 * ‖u‖ ^ 2) ^ k * (16 * ‖u‖ ^ 2) ^ m / ((k ! : ℝ) * m !)) := by
          gcongr
      _ = _ := by field_simp
  have hs := hsum.of_norm
  -- inner sums
  have hinner : ∀ k : ℕ,
      HasSum (fun m => f (k, m)) (2 * (-1) ^ k * (besselJ (k + 1 / 2) (z / 2)) ^ 2) := by
    intro k
    rw [pow_two, besselJ_mul_besselJ _ _ hx]
    rw [show (k : ℂ) + 1 / 2 + (k + 1 / 2) = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      show z / 2 / 2 = u by rw [hu]; ring]
    convert (hs.prod_factor k).hasSum using 1
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [hf]
    rw [show (((2 * k + 1 : ℕ) : ℂ) + m + 1) = 2 * k + m + 2 by push_cast; ring,
      show (k : ℂ) + 1 / 2 + m + 1 = k + m + 3 / 2 by ring,
      show -((z / 2) ^ 2 / 4) = -(u ^ 2) by rw [hu]; ring]
    ring
  have h1 := hs.hasSum.prod_fiberwise hinner
  -- Finset.antidiagonal sums
  have hs2 := hs.hasSum
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff] at hs2
  have h2 := hs2.sigma fun j => hasSum_fintype _
  have hcoef : ∀ j : ℕ, ∑ b : Finset.antidiagonal j,
      (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨j, b⟩ =
      z / 2 * ((-1) ^ j * (z / 2) ^ (2 * j) * struveCoeff 0 j) := by
    intro j
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.sum_coe_sort (Finset.antidiagonal j) f]
    have hterm : ∀ p ∈ Finset.antidiagonal j, f p = 2 * (-1) ^ j * u ^ (2 * j + 1) *
        ((Gamma (j + 3 / 2))⁻¹) ^ 2 * ((2 * j + 1).choose p.2 : ℕ) := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      obtain ⟨k, m⟩ := p
      simp only at hp
      subst hp
      simp only [hf]
      rw [mul_div_right_comm, pochhammer_div_factorial_eq_choose,
        show 2 * (k + m) + 1 = 2 * k + 2 * m + 1 by ring, neg_pow (u ^ 2) m, ← pow_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsw := Finset.Nat.sum_antidiagonal_swap (n := j)
      (f := fun p : ℕ × ℕ => (((2 * j + 1).choose p.2 : ℕ) : ℂ))
    simp only [Prod.snd_swap] at hsw
    rw [← hsw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ =>
      (((2 * j + 1).choose a : ℕ) : ℂ)) j]
    rw [show ∑ k ∈ Finset.range j.succ, (((2 * j + 1).choose k : ℕ) : ℂ) = ((4 ^ j : ℕ) : ℂ) by
      rw [← Nat.sum_range_choose_halfway j]; push_cast; rfl]
    rw [struveCoeff, hu]
    push_cast
    rw [show (j : ℂ) + 0 + 3 / 2 = j + 3 / 2 by ring]
    have h4 : (4 : ℂ) = 2 ^ 2 := by norm_num
    rw [h4, div_pow, div_pow]
    simp only [← pow_mul]
    field_simp
    ring
  simp_rw [hcoef] at h2
  have h3 := (hasSum_struveHCore 0 z).mul_left (z / 2)
  have heq := h2.unique h3
  rw [struveH, show ((0 : ℂ) + 1) = ((1 : ℕ) : ℂ) by simp, cpow_natCast, pow_one, ← heq]
  exact h1

/-- The series with terms `(fun k : ℕ => 4/π*besselJ (2*(k+1)) z/(4*(k+1:ℂ)^2-1))` converges to
`(struveH 1 z-2/π*(1-besselJ 0 z))`. -/
@[dlmf 11.4.E22]
theorem struveH_one_even {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => 4 / π * besselJ (2 * (k + 1)) z / (4 * (k + 1:ℂ) ^ 2 - 1))
        (struveH 1 z - 2 / π * (1 - besselJ 0 z)) := by
  have h := hasSum_besselJ_order_two_mul_struveH 1
      (fun n h => by have := congrArg re h; simp at this;
                     linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    (fun n h => by have := congrArg re h; simp at this;
                   linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hz
  have hJ := (hasSum_besselJ_cos z 0).mul_left (2 / (π : ℂ))
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one, Complex.sin_zero] at hJ
  have hd := h.sub hJ
  have hΓ : Gamma (1 + 1 / 2) = (Real.sqrt π : ℂ) / 2 := by
    rw [show (1 + 1 / 2 : ℂ) = 1 / 2 + 1 by ring, Gamma_add_one _ (by norm_num), Gamma_one_half_eq,
      show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    push_cast; ring
  have hpi : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  convert hd using 1
  · funext k
    have h3 : (2 * k + 1 : ℂ) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h4 : (2 * k + 2 * 1 + 1 : ℂ) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h5 : (4 * (k + 1 : ℂ) ^ 2 - 1) ≠ 0 := by
      rw [show (4 * (k + 1 : ℂ) ^ 2 - 1) = (2 * k + 1) * (2 * k + 2 * 1 + 1) by ring]
      exact mul_ne_zero h3 h4
    have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hΓ, show (k : ℂ) + 1 + 1 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, show (2 * k + 1 + 1 : ℂ) = ((2 * k + 2 : ℕ) : ℂ) by
        push_cast; ring, show (2 * ((k : ℂ) + 1)) = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring,
      Nat.factorial_succ]
    generalize besselJ ((2 * k + 2 : ℕ) : ℂ) z = J
    rw [← hpi]
    push_cast
    rw [show (4 * ((k : ℂ) + 1) ^ 2 - 1) = (2 * k + 1) * (2 * k + 3) by ring,
      show (2 * (k : ℂ) + 2 * 1 + 1) = 2 * k + 3 by ring]
    have h4' : (2 * k + 3 : ℂ) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    field_simp
    ring

/-- `(n+1)_m / m! = C(n+m, m)` for natural `n`. -/
theorem pochhammer_natCast_add_one_div_factorial (n m : ℕ) :
    pochhammer ((n : ℂ) + 1) m / m ! = ((n + m).choose m : ℕ) := by
  have h1 := pochhammer_natCast_add_one_mul_factorial n m
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n + m by omega)
  rw [show n + m - m = n by omega] at h2
  rw [← h2] at h1
  have hf1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at h1 ⊢
  rw [div_eq_iff hf2]
  apply mul_right_cancel₀ hf1
  rw [h1]

/-- Parity-restricted binomial sums: `∑_{b ≤ j, j - b even} C(n+1, b) = ∑_{b ≤ j} C(n, b)`. -/
theorem sum_range_even_choose_succ (n j : ℕ) :
    ∑ b ∈ Finset.range (j + 1), (if Even (j - b) then (n + 1).choose b else 0) =
      ∑ b ∈ Finset.range (j + 1), n.choose b := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Finset.sum_range_succ]; omega
  | more j ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (fun b => n.choose b),
      Finset.sum_range_succ (fun b => n.choose b), ← ih]
    have : ∀ b ∈ Finset.range (j + 1), (if Even (j + 2 - b) then (n + 1).choose b else 0) =
        (if Even (j - b) then (n + 1).choose b else 0) := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [show j + 2 - b = (j - b) + 2 by omega]
      simp [Nat.even_add]
    rw [Finset.sum_congr rfl this]
    simp [show j + 2 - (j + 1) = 1 by omega, Nat.choose_succ_succ]
    ring

/-- `∑_{a ≤ j, a even} C(2j+2, j-a) = 4^j`. -/
theorem sum_range_even_choose_eq_four_pow (j : ℕ) : ∑ a ∈ Finset.range (j + 1),
    (if Even a then (2 * j + 2).choose (j - a) else 0)
    = 4 ^ j := by
  rw [← Finset.sum_range_reflect, ← Nat.sum_range_choose_halfway j]
  rw [← sum_range_even_choose_succ]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [show j + 1 - 1 - b = j - b by omega, show j - (j - b) = b by omega]

/-- The term `4 u^{4k+2} (4k+m+3)_m (-u²)^m / m! / (Γ(2k+m+3/2) Γ(2k+m+5/2))` of the double
series behind the expansion of `H_1(z)` in products of Bessel functions (DLMF 11.4.22), where
`u = z/4`; the sum over `m` is the `k`-th product term. -/
private noncomputable def struveHOneProductTerm (u : ℂ) (p : ℕ × ℕ) : ℂ :=
  4 * u ^ (4 * p.1 + 2) *
    (pochhammer (4 * p.1 + p.2 + 3 : ℂ) p.2 * (-(u ^ 2)) ^ p.2 / p.2 ! *
      ((Gamma (2 * p.1 + p.2 + 3 / 2))⁻¹ * (Gamma (2 * p.1 + p.2 + 5 / 2))⁻¹))

/-- `(4k+m+3)_m / m! = C(4k+2m+2, m)`. -/
private lemma pochhammer_four_mul_add_three_div_factorial (k m : ℕ) :
    pochhammer (4 * k + m + 3 : ℂ) m / m ! = ((4 * k + 2 * m + 2).choose m : ℕ) := by
  rw [show (4 * k + m + 3 : ℂ) = ((4 * k + m + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
    pochhammer_natCast_add_one_div_factorial, show 4 * k + m + 2 + m = 4 * k + 2 * m + 2 by ring]

/-- Termwise bound for the double series of `H_1` in products of Bessel functions, given bounds
`‖1/Γ(3/2 + n)‖ ≤ C 2ⁿ/n!` and `‖1/Γ(5/2 + n)‖ ≤ C' 2ⁿ/n!`. -/
private lemma norm_struveHOneProductTerm_le {u : ℂ} {C C' : ℝ} (hC0 : 0 ≤ C) (hC0' : 0 ≤ C')
    (hC : ∀ n : ℕ, ‖(Gamma (3 / 2 + n))⁻¹‖ ≤ C * (2 ^ n / n !))
    (hC' : ∀ n : ℕ, ‖(Gamma (5 / 2 + n))⁻¹‖ ≤ C' * (2 ^ n / n !)) (k m : ℕ) :
    ‖struveHOneProductTerm u (k, m)‖ ≤ 16 * C * C' * ‖u‖ ^ 2 *
      ((256 * ‖u‖ ^ 4) ^ k / k ! * ((16 * ‖u‖ ^ 2) ^ m / m !)) := by
  simp only [struveHOneProductTerm]
  rw [mul_div_right_comm, pochhammer_four_mul_add_three_div_factorial]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_ofNat]
  have hch : ((4 * k + 2 * m + 2).choose m : ℝ) ≤ 4 * 16 ^ k * 4 ^ m := by
    have := Nat.choose_le_two_pow (4 * k + 2 * m + 2) m
    have h' : (2 : ℕ) ^ (4 * k + 2 * m + 2) = 4 * 16 ^ k * 4 ^ m := by
      rw [pow_add, pow_add, pow_mul, pow_mul]; norm_num; ring
    exact_mod_cast h' ▸ this
  have hG := hC (2 * k + m)
  have hG' := hC' (2 * k + m)
  rw [show (3 / 2 : ℂ) + ((2 * k + m : ℕ) : ℂ) = 2 * k + m + 3 / 2 by push_cast; ring] at hG
  rw [show (5 / 2 : ℂ) + ((2 * k + m : ℕ) : ℂ) = 2 * k + m + 5 / 2 by push_cast; ring] at hG'
  have hfac : ((k ! : ℝ) * m !) ≤ ((2 * k + m)! : ℝ) ^ 2 := by
    have h1 : ((k ! : ℝ) * m !) ≤ (2 * k + m)! := by
      have h0 : k ! * m ! ≤ (k + m)! := Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k m)
      exact_mod_cast h0.trans (Nat.factorial_le (by omega))
    have h2 : (1 : ℝ) ≤ (2 * k + m)! := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    nlinarith
  have hk0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hm0 : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have hn0 : (0 : ℝ) < (2 * k + m)! := by exact_mod_cast Nat.factorial_pos _
  calc 4 * ‖u‖ ^ (4 * k + 2) * (((4 * k + 2 * m + 2).choose m : ℝ) * (‖u‖ ^ 2) ^ m *
        (‖(Gamma (2 * k + m + 3 / 2))⁻¹‖ * ‖(Gamma (2 * k + m + 5 / 2))⁻¹‖))
      ≤ 4 * ‖u‖ ^ (4 * k + 2) * ((4 * 16 ^ k * 4 ^ m) * (‖u‖ ^ 2) ^ m *
        ((C * (2 ^ (2 * k + m) / (2 * k + m)!)) * (C' * (2 ^ (2 * k + m) / (2 * k + m)!)))) := by
        gcongr
    _ = 16 * C * C' * ‖u‖ ^ 2 * ((256 * ‖u‖ ^ 4) ^ k * (16 * ‖u‖ ^ 2) ^ m /
          ((2 * k + m)! : ℝ) ^ 2) := by
        field_simp
        rw [mul_pow (‖u‖ ^ 4), mul_pow (‖u‖ ^ 2),
          show (256 : ℝ) ^ k = 16 ^ k * 16 ^ k by rw [← mul_pow]; norm_num,
          show (16 : ℝ) ^ m = 4 ^ m * 4 ^ m by rw [← mul_pow]; norm_num,
          show ((2 : ℝ) ^ (2 * k + m)) ^ 2 = 16 ^ k * 4 ^ m by
            rw [← pow_mul, show (2 * k + m) * 2 = 2 * (2 * k) + 2 * m by ring, pow_add, pow_mul,
              pow_mul, ← pow_mul]; norm_num; rw [pow_mul, pow_mul]; norm_num]
        ring
    _ ≤ 16 * C * C' * ‖u‖ ^ 2 * ((256 * ‖u‖ ^ 4) ^ k * (16 * ‖u‖ ^ 2) ^ m /
          ((k ! : ℝ) * m !)) := by
        gcongr
    _ = _ := by field_simp

/-- The double series of `H_1` in products of Bessel functions converges absolutely. -/
private lemma summable_norm_struveHOneProductTerm (u : ℂ) :
    Summable fun p => ‖struveHOneProductTerm u p‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_recip_Gamma_add_nat_le (3 / 2 : ℂ)
  obtain ⟨C', hC0', hC'⟩ := exists_norm_recip_Gamma_add_nat_le (5 / 2 : ℂ)
  have hA := Real.summable_pow_div_factorial (256 * ‖u‖ ^ 4)
  have hB := Real.summable_pow_div_factorial (16 * ‖u‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_struveHOneProductTerm_le hC0 hC0' hC hC' p.1 p.2)
    ((hA.mul_of_nonneg hB (fun _ => by positivity) (fun _ => by positivity)).mul_left
      (16 * C * C' * ‖u‖ ^ 2))

/-- The inner sums of the double series: the `k`-th term `4 J_{2k+1/2}(z/2) J_{2k+3/2}(z/2)` of
DLMF 11.4.22, by the product formula for Bessel functions. -/
private lemma hasSum_struveHOneProductTerm_inner {z : ℂ} (hz : z ∈ slitPlane) (k : ℕ) :
    HasSum (fun m => struveHOneProductTerm (z / 4) (k, m))
      (4 * besselJ (2 * k + 1 / 2) (z / 2) * besselJ (2 * k + 3 / 2) (z / 2)) := by
  have hs := (summable_norm_struveHOneProductTerm (z / 4)).of_norm
  rw [mul_assoc, besselJ_mul_besselJ _ _ (div_two_mem_slitPlane hz)]
  rw [show (2 * k : ℂ) + 1 / 2 + (2 * k + 3 / 2) = ((4 * k + 2 : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast, show z / 2 / 2 = z / 4 by ring]
  convert (hs.prod_factor k).hasSum using 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [struveHOneProductTerm]
  rw [show (((4 * k + 2 : ℕ) : ℂ) + m + 1) = 4 * k + m + 3 by push_cast; ring,
    show (2 * k : ℂ) + 1 / 2 + m + 1 = 2 * k + m + 3 / 2 by ring,
    show (2 * k : ℂ) + 3 / 2 + m + 1 = 2 * k + m + 5 / 2 by ring,
    show -((z / 2) ^ 2 / 4) = -((z / 4) ^ 2) by ring]
  ring

/-- The double-series term spread over even first indices: `h(2k, m) = f(k, m)` and
`h(a, m) = 0` for odd `a`. -/
private noncomputable def struveHOneSpreadTerm (u : ℂ) (p : ℕ × ℕ) : ℂ :=
  if Even p.1 then struveHOneProductTerm u (p.1 / 2, p.2) else 0

/-- The spread double series has the same sum as the original one. -/
private lemma hasSum_struveHOneSpreadTerm (u : ℂ) :
    HasSum (struveHOneSpreadTerm u) (∑' p, struveHOneProductTerm u p) := by
  set g : ℕ × ℕ → ℕ × ℕ := fun p => (2 * p.1, p.2) with hg
  have hginj : Function.Injective g := by
    intro p q hpq
    simp only [hg, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have hhg : struveHOneSpreadTerm u ∘ g = struveHOneProductTerm u := by
    funext p
    simp [struveHOneSpreadTerm, hg, Nat.mul_div_cancel_left _ two_pos]
  have hzero : ∀ x ∉ Set.range g, struveHOneSpreadTerm u x = 0 := by
    intro x hx'
    simp only [struveHOneSpreadTerm]
    split_ifs with he
    · exfalso; apply hx'
      obtain ⟨r, hr⟩ := he
      exact ⟨(r, x.2), Prod.ext (by simp only [hg]; omega) rfl⟩
    · rfl
  rw [← hginj.hasSum_iff hzero, hhg]
  exact (summable_norm_struveHOneProductTerm u).of_norm.hasSum

/-- The spread term on the antidiagonal `a + b = j`, as a multiple of a binomial coefficient. -/
private lemma struveHOneSpreadTerm_of_mem_antidiagonal (u : ℂ) {j : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.antidiagonal j) :
    struveHOneSpreadTerm u p = 4 * (-1) ^ j * u ^ (2 * j + 2) *
      ((Gamma (j + 3 / 2))⁻¹ * (Gamma (j + 5 / 2))⁻¹) *
      (if Even p.1 then (((2 * j + 2).choose (j - p.1) : ℕ) : ℂ) else 0) := by
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨a, b⟩ := p
  simp only at hp
  subst hp
  simp only [struveHOneSpreadTerm]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    simp only [struveHOneProductTerm]
    rw [show (k + k) / 2 = k by omega, mul_div_right_comm,
      pochhammer_four_mul_add_three_div_factorial,
      show 4 * k + 2 * b + 2 = 2 * (k + k + b) + 2 by ring,
      show k + k + b - (k + k) = b by omega, neg_pow (u ^ 2) b, ← pow_mul]
    rw [show (-1 : ℂ) ^ (k + k + b) = (-1) ^ b by
      rw [pow_add, ← two_mul, pow_mul]; norm_num]
    push_cast
    rw [show (2 * (k : ℂ) + b + 3 / 2) = k + k + b + 3 / 2 by ring,
      show (2 * (k : ℂ) + b + 5 / 2) = k + k + b + 5 / 2 by ring]
    ring
  · simp

/-- The antidiagonal sums of the spread double series are the terms of the power series of
`H_1(z) / (z/2)²` (DLMF 11.2.1), multiplied by `(z/2)²`. -/
private lemma sum_antidiagonal_struveHOneSpreadTerm (z : ℂ) (j : ℕ) :
    ∑ b : Finset.antidiagonal j, (struveHOneSpreadTerm (z / 4) ∘
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨j, b⟩ =
      (z / 2) ^ 2 * ((-1) ^ j * (z / 2) ^ (2 * j) * struveCoeff 1 j) := by
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (Finset.antidiagonal j) (struveHOneSpreadTerm (z / 4)),
    Finset.sum_congr rfl fun p hp => struveHOneSpreadTerm_of_mem_antidiagonal _ hp,
    ← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ =>
      (if Even a then (((2 * j + 2).choose (j - a) : ℕ) : ℂ) else 0)) j]
  have h4 : ∑ a ∈ Finset.range j.succ,
      (if Even a then (((2 * j + 2).choose (j - a) : ℕ) : ℂ) else 0) = ((4 ^ j : ℕ) : ℂ) := by
    rw [← sum_range_even_choose_eq_four_pow j]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [h4, struveCoeff]
  push_cast
  rw [show (j : ℂ) + 1 + 3 / 2 = j + 5 / 2 by ring]
  have h4' : (4 : ℂ) = 2 ^ 2 := by norm_num
  rw [h4', div_pow, div_pow]
  simp only [← pow_mul]
  field_simp
  congr 1
  rw [div_pow]
  field_simp
  ring

/-- The series with terms `(fun k : ℕ => 4*besselJ (2*k+1/2) (z/2)*besselJ (2*k+3/2) (z/2))`
converges to `(struveH 1 z)`. -/
@[dlmf 11.4.E22]
theorem struveH_one_products {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => 4*besselJ (2*k+1/2) (z/2)*besselJ (2*k+3/2) (z/2)) (struveH 1 z) := by
  have hs := (summable_norm_struveHOneProductTerm (z / 4)).of_norm
  have h1 := hs.hasSum.prod_fiberwise (hasSum_struveHOneProductTerm_inner hz)
  have hs2 := hasSum_struveHOneSpreadTerm (z / 4)
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff] at hs2
  have h2 := hs2.sigma fun j => hasSum_fintype _
  simp_rw [sum_antidiagonal_struveHOneSpreadTerm] at h2
  have heq := h2.unique ((hasSum_struveHCore 1 z).mul_left ((z / 2) ^ 2))
  rw [struveH, show ((1 : ℂ) + 1) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, ← heq]
  exact h1

/-- `H_{ν-1}(z) + H_{ν+1}(z) = (2ν/z) H_ν(z) + (z/2)^ν / (√π Γ(ν + 3/2))` on the slit
plane (DLMF 11.4.23). -/
@[dlmf 11.4.E23]
theorem struveH_recurrence (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (ν-1) z + struveH (ν+1) z = 2*ν/z*struveH ν z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)) := by
  have h := struveQuadratic_recurrence ν (-1) hz
  simpa only [struveQuadratic_H, neg_one_mul, sub_neg_eq_add, one_mul] using h

/-- At `z`, the function `(struveH ν)` has derivative `((struveH (ν-1) z - struveH (ν+1)
z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)))/2)`. -/
@[dlmf 11.4.E24]
theorem struveH_derivative (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveH ν)
        ((struveH (ν-1) z - struveH (ν+1) z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)))/2) z := by
  have hd := hasDerivAt_struveQuadratic ν (-1) hz
  rw [funext (struveQuadratic_H ν)] at hd
  simp only [struveQuadratic_H] at hd
  refine hd.congr_deriv ?_
  have hr := struveH_recurrence ν hz
  linear_combination hr / 2

/-- `(z^ν H_ν(z))' = z^ν H_{ν-1}(z)` on the slit plane (DLMF 11.4.27, 11.7.1). -/
@[dlmf 11.4.E27, dlmf 11.7.E1]
theorem hasDerivAt_cpow_mul_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ (1 * ν) * struveH ν z) (z ^ ν * struveH (ν - 1) z) z := by
  have hd := hasDerivAt_weighted_struveQuadratic ν (-1) hz
  simpa only [struveQuadratic_H, one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using hd

/-- `(z^{-ν} H_ν(z))' = 2^{-ν}/(√π Γ(ν + 3/2)) - z^{-ν} H_{ν+1}(z)` on the
slit plane (DLMF 11.4.28, 11.7.2). -/
@[dlmf 11.4.E28, dlmf 11.7.E2]
theorem hasDerivAt_cpow_neg_mul_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ (-1 * ν) * struveH ν z)
        (2 ^ (-ν) / (Real.sqrt π * Gamma (ν + 3 / 2)) - z ^ (-ν) * struveH (ν + 1) z) z := by
  have hd := hasDerivAt_reciprocal_weighted_struveQuadratic ν (-1) hz
  simpa only [struveQuadratic_H, one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using hd

/-- `((1/z) d/dz)^m (z^ν H_ν(z)) = z^{ν-m} H_{ν-m}(z)` on the slit plane
(DLMF 11.4.31, `H` case). -/
@[dlmf 11.4.E31]
theorem struveH_iterated_weighted_deriv (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ((fun f : ℂ → ℂ => fun z => deriv f z / z)^[m]) (fun z => z ^ ν * struveH ν z) z =
        z ^ (ν - m) * struveH (ν - m) z := by
  have he := iterated_weighted_struveQuadratic ν (-1) m hz
  simpa only [struveQuadratic_H] using he

/-- At `z`, the function `(struveH 0)` has derivative `(2/π - struveH 1 z)`. -/
@[dlmf 11.4.E32]
theorem struveH_zero_deriv (z : ℂ) :
    HasDerivAt (struveH 0) (2 / π - struveH 1 z) z := by
  have hf : Differentiable ℂ (struveH 0) := by simpa using differentiable_struveH_natCast 0
  have hg : Differentiable ℂ (struveH 1) := by simpa using differentiable_struveH_natCast 1
  have he : deriv (struveH 0)=(fun z => 2 / (π:ℂ) - struveH 1 z) := by
    apply Complex.eq_of_differentiable_of_eqOn_pos_reals
    · exact fun z => ((hf.differentiableOn.analyticOnNhd isOpen_univ) z
          (mem_univ z)).deriv.differentiableAt
    · fun_prop
    · intro x hx
      have hz : (x:ℂ)∈slitPlane := Or.inl (by simpa using hx)
      have hd := hasDerivAt_cpow_neg_mul_struveH 0 hz
      norm_num only [mul_zero,neg_zero,cpow_zero,one_mul,zero_add] at hd
      rw [hd.deriv]
      have hG := Gamma_oddProduct 0
      norm_num [oddProduct] at hG
      have hp : (Real.sqrt π:ℂ) ^ 2=(π:ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
      have hc : (Real.sqrt π:ℂ) * Gamma (3 / 2)=π / 2 := by rw [hG]; linear_combination hp / 2
      rw [hc]
      congr 1
      field_simp
  exact (hf z).hasDerivAt.congr_deriv (congrFun he z)

/-- At `z`, the function `(fun z => z*struveH 1 z)` has derivative `(z*struveH 0 z)`. -/
@[dlmf 11.4.E32]
theorem struveH_one_weighted_deriv (z : ℂ) :
    HasDerivAt (fun z => z * struveH 1 z) (z * struveH 0 z) z := by
  have h0 : Differentiable ℂ (struveH 0) := by simpa using differentiable_struveH_natCast 0
  have h1 : Differentiable ℂ (struveH 1) := by simpa using differentiable_struveH_natCast 1
  have hf : Differentiable ℂ (fun z => z * struveH 1 z) := by fun_prop
  have he : deriv (fun z => z * struveH 1 z)=(fun z => z * struveH 0 z) := by
    apply Complex.eq_of_differentiable_of_eqOn_pos_reals
    · exact fun z => ((hf.differentiableOn.analyticOnNhd isOpen_univ) z
          (mem_univ z)).deriv.differentiableAt
    · fun_prop
    · intro x hx
      have hz : (x:ℂ)∈slitPlane := Or.inl (by simpa using hx)
      simpa using (hasDerivAt_cpow_mul_struveH 1 hz).deriv
  exact (hf z).hasDerivAt.congr_deriv (congrFun he z)

/-- `L_{ν-1}(z) - L_{ν+1}(z) = (2ν/z) L_ν(z) + (z/2)^ν / (√π Γ(ν + 3/2))` on the slit
plane (DLMF 11.4.25). -/
@[dlmf 11.4.E25]
theorem struveL_recurrence (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (ν-1) z - struveL (ν+1) z = 2*ν/z*struveL ν z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)) := by
  have h := struveQuadratic_recurrence ν (1) hz
  simpa only [struveQuadratic_L, neg_one_mul, sub_neg_eq_add, one_mul] using h

/-- At `z`, the function `(struveL ν)` has derivative `((struveL (ν-1) z + struveL (ν+1)
z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)))/2)`. -/
@[dlmf 11.4.E26]
theorem struveL_derivative (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveL ν)
        ((struveL (ν-1) z + struveL (ν+1) z+(z/2)^ν/(Real.sqrt π*Gamma (ν+3/2)))/2) z := by
  have hd := hasDerivAt_struveQuadratic ν (1) hz
  rw [funext (struveQuadratic_L ν)] at hd
  simp only [struveQuadratic_L] at hd
  refine hd.congr_deriv ?_
  have hr := struveL_recurrence ν hz
  linear_combination hr / 2

/-- `(z^ν L_ν(z))' = z^ν L_{ν-1}(z)` on the slit plane (DLMF 11.4.29, 11.7.3). -/
@[dlmf 11.4.E29, dlmf 11.7.E3]
theorem hasDerivAt_cpow_mul_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ (1 * ν) * struveL ν z) (z ^ ν * struveL (ν - 1) z) z := by
  have hd := hasDerivAt_weighted_struveQuadratic ν (1) hz
  simpa only [struveQuadratic_L, one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using hd

/-- `(z^{-ν} L_ν(z))' = 2^{-ν}/(√π Γ(ν + 3/2)) + z^{-ν} L_{ν+1}(z)` on the
slit plane (DLMF 11.4.30, 11.7.4). -/
@[dlmf 11.4.E30, dlmf 11.7.E4]
theorem hasDerivAt_cpow_neg_mul_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ (-1 * ν) * struveL ν z)
        (2 ^ (-ν) / (Real.sqrt π * Gamma (ν + 3 / 2)) + z ^ (-ν) * struveL (ν + 1) z) z := by
  have hd := hasDerivAt_reciprocal_weighted_struveQuadratic ν (1) hz
  simpa only [struveQuadratic_L, one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using hd

/-- `((1/z) d/dz)^m (z^ν L_ν(z)) = z^{ν-m} L_{ν-m}(z)` on the slit plane
(DLMF 11.4.31, `L` case). -/
@[dlmf 11.4.E31]
theorem struveL_iterated_weighted_deriv (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ((fun f : ℂ → ℂ => fun z => deriv f z / z)^[m]) (fun z => z ^ ν * struveL ν z) z =
        z ^ (ν - m) * struveL (ν - m) z := by
  have he := iterated_weighted_struveQuadratic ν (1) m hz
  simpa only [struveQuadratic_L] using he

/-- At `z`, the function `(struveL 0)` has derivative `(2/π + struveL 1 z)`. -/
@[dlmf 11.4.E33]
theorem struveL_zero_deriv (z : ℂ) :
    HasDerivAt (struveL 0) (2 / π + struveL 1 z) z := by
  have hf : Differentiable ℂ (struveL 0) := by simpa using differentiable_struveL_natCast 0
  have hg : Differentiable ℂ (struveL 1) := by simpa using differentiable_struveL_natCast 1
  have he : deriv (struveL 0)=(fun z => 2 / (π:ℂ) + struveL 1 z) := by
    apply Complex.eq_of_differentiable_of_eqOn_pos_reals
    · exact fun z => ((hf.differentiableOn.analyticOnNhd isOpen_univ) z
          (mem_univ z)).deriv.differentiableAt
    · fun_prop
    · intro x hx
      have hz : (x:ℂ)∈slitPlane := Or.inl (by simpa using hx)
      have hd := hasDerivAt_cpow_neg_mul_struveL 0 hz
      norm_num only [mul_zero,neg_zero,cpow_zero,one_mul,zero_add] at hd
      rw [hd.deriv]
      have hG := Gamma_oddProduct 0
      norm_num [oddProduct] at hG
      have hp : (Real.sqrt π:ℂ) ^ 2=(π:ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
      have hc : (Real.sqrt π:ℂ) * Gamma (3 / 2)=π / 2 := by rw [hG]; linear_combination hp / 2
      rw [hc]
      congr 1
      field_simp
  exact (hf z).hasDerivAt.congr_deriv (congrFun he z)

/-- At `z`, the function `(fun z => z*struveL 1 z)` has derivative `(z*struveL 0 z)`. -/
@[dlmf 11.4.E33]
theorem struveL_one_weighted_deriv (z : ℂ) :
    HasDerivAt (fun z => z * struveL 1 z) (z * struveL 0 z) z := by
  have h0 : Differentiable ℂ (struveL 0) := by simpa using differentiable_struveL_natCast 0
  have h1 : Differentiable ℂ (struveL 1) := by simpa using differentiable_struveL_natCast 1
  have hf : Differentiable ℂ (fun z => z * struveL 1 z) := by fun_prop
  have he : deriv (fun z => z * struveL 1 z)=(fun z => z * struveL 0 z) := by
    apply Complex.eq_of_differentiable_of_eqOn_pos_reals
    · exact fun z => ((hf.differentiableOn.analyticOnNhd isOpen_univ) z
          (mem_univ z)).deriv.differentiableAt
    · fun_prop
    · intro x hx
      have hz : (x:ℂ)∈slitPlane := Or.inl (by simpa using hx)
      simpa using (hasDerivAt_cpow_mul_struveL 1 hz).deriv
  exact (hf z).hasDerivAt.congr_deriv (congrFun he z)

end DLMF.Struve
