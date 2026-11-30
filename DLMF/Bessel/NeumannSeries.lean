/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
public import DLMF.Bessel.NeumannExpansions

/-!
# Neumann series of Bessel functions

A *Neumann series* is an expansion `∑ₖ aₖ J_{ν+nₖ}(z)` (or with `I`) in Bessel functions whose
orders increase by integers. The rearrangement into a power series, the coefficients `neumannCoeff`
for `eₖ = 2k` and the general summation theorems live in `DLMF.Bessel.NeumannExpansions`; this
file gives Neumann's expansion of a power, Lommel-type series, the series with `eₖ = k`, and
two terminating hypergeometric identities used for them.

## Main definitions

* `neumannLinCoeff`: the power-series coefficients for `eₖ = k`.

## Main results

* `hasSum_besselJ_neumann_power`: Neumann's expansion of a power,
  `(z/2)^λ = ∑ₖ (λ+2k)Γ(λ+k)/k! J_{λ+2k}(z)` (Watson §5.2).
* `hasSum_besselJ_neumann_lommel`: Lommel-type Neumann series, obtained from the Bessel
  operator at coefficient level.
* `exists_norm_powerNeumannCoeff_le`, `summable_neumann_of_norm_le`: growth bounds for the
  coefficients.
* `hasSum_neumannLinCoeff`, `hasSum_besselJ_neumann_linear`, `hasSum_besselI_neumann_linear`:
  Neumann series with `eₖ = k` (orders of both parities).
* `sum_range_vwpTerm`, `sum_range_kumTerm`: two terminating hypergeometric identities in
  polynomial form, proved by WZ certificates and valid for all parameters.
* `hasSum_regularized0F1_mul_exp`: the power series of `₀F̃₁(;c;w²) e^{2w}` (the regularized
  form of DLMF 13.6.9).
-/

public noncomputable section

open Complex Finset
open scoped Real Nat Topology

namespace DLMF.Bessel

/-- Neumann coefficients of a power grow at most geometrically. -/
theorem exists_norm_powerNeumannCoeff_le (l : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖powerNeumannCoeff l k‖ ≤ C * 4 ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_Gamma_add_nat_le l
  refine ⟨C * (‖l‖ + 2), by positivity, fun k => ?_⟩
  have hk : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hl2 : ‖l + 2 * k‖ ≤ (‖l‖ + 2) * 2 ^ k := by
    have := norm_add_le l (2 * (k : ℂ))
    rw [norm_mul, Complex.norm_natCast, Complex.norm_two] at this
    nlinarith [norm_nonneg l]
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [powerNeumannCoeff, norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hf]
  calc ‖l + 2 * k‖ * ‖Gamma (l + k)‖ ≤ ((‖l‖ + 2) * 2 ^ k) * (C * (2 ^ k * k !)) := by
        gcongr; exact hC k
    _ = C * (‖l‖ + 2) * 4 ^ k * k ! := by
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring

/-- Summability hypothesis of the Neumann theorems for geometrically bounded coefficients and
orders `ν + nₖ` with `k ≤ nₖ ≤ 2k`. -/
theorem summable_neumann_of_norm_le {a : ℕ → ℂ} {C D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k, ‖a k‖ ≤ C * D ^ k) (n : ℕ → ℕ) (hn : ∀ k, k ≤ n k ∧ n k ≤ 2 * k) (r : ℝ) :
    Summable fun k => ‖a k‖ * r ^ (2 * k) * (2 ^ n k / (n k)!) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  have hr : ∀ k : ℕ, 0 ≤ r ^ (2 * k) := fun k => by rw [pow_mul]; positivity
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (norm_nonneg _) (hr k))
    (by positivity)) (fun k => ?_)
    ((Real.summable_pow_div_factorial (4 * D * r ^ 2)).mul_left C)
  have h2 : (2 : ℝ) ^ n k ≤ 4 ^ k := by
    rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) (hn k).2
  have hf : (k ! : ℝ) ≤ (n k)! := by exact_mod_cast Nat.factorial_le (hn k).1
  have hf0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  calc ‖a k‖ * r ^ (2 * k) * (2 ^ n k / (n k)!) ≤ (C * D ^ k) * r ^ (2 * k) * (4 ^ k / k !) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (h k) (hr k)) (div_le_div₀ (by positivity) h2 hf0 hf)
          (by positivity) (mul_nonneg (by positivity) (hr k))
    _ = C * ((4 * D * r ^ 2) ^ k / k !) := by rw [pow_mul]; ring

/-- Division by a positive real commutes with complex powers. -/
theorem div_ofReal_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    (z / r) ^ c = z ^ c / (r : ℂ) ^ c := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hlog : log (z / r) = log z - log r := by
    rw [div_eq_mul_inv, ← ofReal_inv, log_mul_ofReal _ (inv_pos.mpr hr) _ hz, Real.log_inv,
      ofReal_neg, ofReal_log hr.le]
    ring
  rw [cpow_def_of_ne_zero (div_ne_zero hz hr'), hlog, sub_mul, exp_sub,
    ← cpow_def_of_ne_zero hz, ← cpow_def_of_ne_zero hr']

/-- `(z/2)^c = z^c / 2^c` for `z ≠ 0`. -/
theorem div_two_cpow {z : ℂ} (hz : z ≠ 0) (c : ℂ) : (z / 2) ^ c = z ^ c / 2 ^ c := by
  simpa using div_ofReal_cpow (r := 2) two_pos hz c

/-- `Γ(x+j+1) = Γ(x) ∏_{i ≤ j} (x+i)` away from the poles. -/
theorem Gamma_add_nat_succ_eq_prod {x : ℂ} (hx : ∀ i : ℕ, x + i ≠ 0) (j : ℕ) :
    Gamma (x + j + 1) = Gamma x * ∏ i ∈ range (j + 1), (x + i) := by
  induction j with
  | zero => simpa [mul_comm] using Complex.Gamma_add_one x (by simpa using hx 0)
  | succ j ih =>
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (by
      simpa [add_assoc] using hx (j + 1)), ih]
    ring

/-- **Neumann's expansion of a power** (Watson §5.2):
`(z/2)^λ = ∑ₖ (λ+2k) Γ(λ+k)/k! J_{λ+2k}(z)` for `λ ∉ -ℕ`, `z ≠ 0`. -/
theorem hasSum_besselJ_neumann_power {l z : ℂ} (hl : ∀ n : ℕ, l ≠ -n) (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (l + 2 * k) * Gamma (l + k) / k ! * besselJ (l + 2 * k) z)
      ((z / 2) ^ l) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_powerNeumannCoeff_le l
  have h := hasSum_besselJ_neumann_of_coeff hz l (powerNeumannCoeff l) (fun _ => 0)
    (fun k => 2 * k) (fun k => by simp)
    (summable_neumann_of_norm_le (by norm_num) hC _ (fun k => ⟨by omega, le_rfl⟩) _)
    (fun j => if j = 0 then 1 else 0) (neumannCoeff_powerNeumannCoeff hl)
  have ht : ∑' j : ℕ, (if j = 0 then (1 : ℂ) else 0) * (z / 2) ^ (2 * j) = 1 := by
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]; simp
  rw [ht, mul_one] at h
  convert h using 1
  funext k
  simp [powerNeumannCoeff]

/-- **Lommel-type Neumann series.** For `a + b = λ`, `λ ∉ -ℕ`, `a, b ∉ -ℕ`, `z ≠ 0`:
`∑ₖ (λ+2k)Γ(λ+k)/(k!(k+a)(k+b)) J_{λ+2k}(z) = (z/2)^λ ∑ⱼ (-1)^j (z/2)^{2j}/∏_{i≤j}(i+a)(i+b)`.
This is the expansion of the Lommel function `s_{λ-1,b-a}` (DLMF 11.9.7) in coefficient form. -/
theorem hasSum_besselJ_neumann_lommel {l a b z : ℂ} (hab : a + b = l) (hl : ∀ n : ℕ, l ≠ -n)
    (ha : ∀ n : ℕ, (n : ℂ) + a ≠ 0) (hb : ∀ n : ℕ, (n : ℂ) + b ≠ 0) (hz : z ≠ 0) :
    HasSum (fun k : ℕ => powerNeumannCoeff l k / ((k + a) * (k + b)) * besselJ (l + 2 * k) z)
      ((z / 2) ^ l * ∑' j : ℕ, (-1) ^ j / (∏ i ∈ range (j + 1), (((i : ℂ) + a) * (i + b))) *
        (z / 2) ^ (2 * j)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_powerNeumannCoeff_le l
  obtain ⟨Ba, hBa0, hBa⟩ := exists_norm_recip_nat_add_le a
  obtain ⟨Bb, hBb0, hBb⟩ := exists_norm_recip_nat_add_le b
  have hbd : ∀ k : ℕ, ‖powerNeumannCoeff l k / ((k + a) * (k + b))‖ ≤ (C * Ba * Bb) * 4 ^ k := by
    intro k
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    calc ‖powerNeumannCoeff l k‖ * (‖((k : ℂ) + a)⁻¹‖ * ‖((k : ℂ) + b)⁻¹‖)
        ≤ (C * 4 ^ k) * (Ba * Bb) := by gcongr <;> simp_all
      _ = _ := by ring
  have h := hasSum_besselJ_neumann_of_coeff hz l
    (fun k => powerNeumannCoeff l k / ((k + a) * (k + b))) (fun _ => 0) (fun k => 2 * k)
    (fun k => by simp)
    (summable_neumann_of_norm_le (by norm_num) hbd _ (fun k => ⟨by omega, le_rfl⟩) _) _
    (neumannCoeff_lommel hab hl ha hb)
  convert h using 1
  funext k
  simp

/-- `(n+1)_m · n! = (n+m)!` for natural `n`. -/
theorem pochhammer_natCast_add_one_mul_factorial (n m : ℕ) :
    DLMF.Hypergeometric.pochhammer ((n : ℂ) + 1) m * n ! = ((n + m)! : ℕ) := by
  induction m with
  | zero => simp [DLMF.Hypergeometric.pochhammer_zero]
  | succ m ih =>
    rw [DLMF.Hypergeometric.pochhammer_succ, show n + (m + 1) = (n + m) + 1 by
        ring, Nat.factorial_succ]
    push_cast at ih ⊢
    rw [← ih]; ring

/-- The Pochhammer factor of the Bessel product series (DLMF 10.8.3) at half-integer orders:
`(2k+m+2)_m / m! = C(2k+2m+1, m)`. -/
theorem pochhammer_div_factorial_eq_choose (k m : ℕ) :
    DLMF.Hypergeometric.pochhammer (2 * k + m + 2 : ℂ) m / m ! =
        ((2 * k + 2 * m + 1).choose m : ℕ) := by
  have h1 := pochhammer_natCast_add_one_mul_factorial (2 * k + m + 1) m
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * k + 2 * m + 1 by omega)
  rw [show 2 * k + 2 * m + 1 - m = 2 * k + m + 1 by omega] at h2
  rw [show 2 * k + m + 1 + m = 2 * k + 2 * m + 1 by ring, ← h2] at h1
  have hf1 : ((2 * k + m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast at h1 ⊢
  rw [div_eq_iff hf2]
  apply mul_right_cancel₀ hf1
  rw [show (2 * (k : ℂ) + m + 2) = 2 * k + m + 1 + 1 by ring, h1]

/-! ### Very-well-poised and Kummer-type polynomial identities; Neumann series with `eₖ = k` -/

section LinearNeumann

open DLMF.Hypergeometric

/-- Summand of the very-well-poised polynomial identity `sum_range_vwpTerm`. -/
@[expose]
noncomputable def vwpTerm (A B : ℂ) (n s : ℕ) : ℂ :=
  (n.choose s : ℂ) * pochhammer A s * pochhammer B s * (A + 2 * s) *
      pochhammer (A + 1 - B + s) (n - s) *
    pochhammer (A + n + s + 1) (n - s)

/-- WZ certificate for `sum_range_vwpTerm`. -/
@[expose]
noncomputable def vwpCert (A B : ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | r + 1 => -((n.choose r : ℂ) * pochhammer A (r + 1) * pochhammer B (r + 1) *
               pochhammer (A - B + r + 1) (n - r) *
      pochhammer (A + n + r + 2) (n + 1 - r))

/-- `(x)_e (x+e)(x+e+1) = x (x+1)_{e+1}`. -/
theorem pochhammer_mul_two_succ (x : ℂ) (e : ℕ) :
    pochhammer x e * ((x + e) * (x + e + 1)) = x * pochhammer (x + 1) (e + 1) := by
  rw [← pochhammer_succ_left, pochhammer_succ, pochhammer_succ]; push_cast; ring

/-- The WZ step for `sum_range_vwpTerm`. -/
theorem vwpTerm_succ_sub (A B : ℂ) (n s : ℕ) (hs : s ≤ n + 1) :
    vwpTerm A B (n + 1) s - (A + 2 * n + 1) * (A + 2 * n + 2) * vwpTerm A B n s =
      vwpCert A B n (s + 1) - vwpCert A B n s := by
  rcases Nat.lt_or_ge n s with h | h
  · -- s = n + 1
    obtain rfl : s = n + 1 := by omega
    simp only [vwpTerm, vwpCert, Nat.choose_succ_self, Nat.choose_self, Nat.sub_self,
      Nat.cast_zero, zero_mul, mul_zero, sub_zero, show n + 1 - n = 1 by omega, pochhammer_zero,
      pochhammer_one, Nat.cast_one]
    push_cast
    ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have hY := pochhammer_mul_two_succ (A + 2 * s + e + 1) e
    have hR := pochhammer_succ (A + 1 - B + s) e
    rcases s with _ | r
    · simp only [vwpTerm, vwpCert, Nat.choose_zero_right, Nat.cast_one,
          pochhammer_zero, Nat.cast_zero,
        Nat.sub_zero, zero_add, pochhammer_one]
      simp only [Nat.cast_zero] at hY hR
      rw [hR, show A + ((e + 1 : ℕ) : ℂ) + 0 + 1 = A + 2 * 0 + e + 1 + 1 by push_cast; ring,
        show A + (e : ℂ) + 0 + 1 = A + 2 * 0 + e + 1 by ring,
        show A - B + 0 + 1 = A + 1 - B + 0 by ring,
        show A + (e : ℂ) + 0 + 2 = A + 2 * 0 + e + 1 + 1 by ring]
      generalize pochhammer (A + 1 - B + 0) e = X at *
      generalize pochhammer (A + 2 * 0 + ↑e + 1 + 1) (e + 1) = Y at *
      generalize pochhammer (A + 2 * 0 + ↑e + 1) e = Z at *
      linear_combination (-(A * X)) * hY
    · simp only [vwpTerm, vwpCert, show r + 1 + e + 1 - (r + 1) = e + 1 by omega,
        show r + 1 + e - (r + 1) = e by omega, show r + 1 + e - r = e + 1 by omega,
        show r + 1 + e + 1 - r = e + 2 by omega]
      have hb : ((r + 1 + e).choose (r + 1) : ℂ) * ((r : ℂ) + 1) =
          ((r + 1 + e).choose r : ℂ) * ((e : ℂ) + 1) := by
        have := Nat.choose_succ_right_eq (r + 1 + e) r
        rw [show r + 1 + e - r = e + 1 by omega] at this
        exact_mod_cast this
      have hC1 : ((r + 1 + e + 1).choose (r + 1) : ℂ) =
          ((r + 1 + e).choose r : ℂ) + ((r + 1 + e).choose (r + 1) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ (r + 1 + e) r
      rw [hR, pochhammer_succ A (r + 1), pochhammer_succ B (r + 1),
          pochhammer_succ_left (A - B + r + 1) e,
        show A + ((r + 1 + e + 1 : ℕ) : ℂ) + ((r + 1 : ℕ) : ℂ) + 1 =
          A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1 + 1 by push_cast; ring,
        show A + ((r + 1 + e : ℕ) : ℂ) + ((r + 1 : ℕ) : ℂ) + 1 =
          A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1 by push_cast; ring,
        show A - B + ((r + 1 : ℕ) : ℂ) + 1 = A + 1 - B + ((r + 1 : ℕ) : ℂ) by push_cast; ring,
        show A - B + (r : ℂ) + 1 + 1 = A + 1 - B + ((r + 1 : ℕ) : ℂ) by push_cast; ring,
        show A + ((r + 1 + e : ℕ) : ℂ) + ((r + 1 : ℕ) : ℂ) + 2 =
          A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1 + 1 by push_cast; ring,
        show A + ((r + 1 + e : ℕ) : ℂ) + (r : ℂ) + 2 = A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1 by
          push_cast; ring,
        pochhammer_succ_left (A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1) (e + 1)]
      rw [hC1]
      generalize pochhammer A (r + 1) = PA at *
      generalize pochhammer B (r + 1) = PB at *
      generalize pochhammer (A + 1 - B + ((r + 1 : ℕ) : ℂ)) e = X at *
      generalize pochhammer (A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1 + 1) (e + 1) = Y at *
      generalize pochhammer (A + 2 * ((r + 1 : ℕ) : ℂ) + e + 1) e = Z at *
      generalize ((r + 1 + e).choose (r + 1) : ℂ) = C0 at *
      generalize ((r + 1 + e).choose r : ℂ) = Cm at *
      push_cast at hY hb ⊢
      linear_combination (-(PA * PB * (A + 2 * (r + 1)) * X * C0)) * hY +
        (-(PA * PB * X * Y * (B + r + 1))) * hb

/-- A terminating very-well-poised `₄F₃(-1)` sum in polynomial form:
`∑ₛ C(n,s) (A)ₛ (B)ₛ (A+2s) (A+1-B+s)_{n-s} (A+n+s+1)_{n-s} = (A)_{2n+1}`. -/
theorem sum_range_vwpTerm (A B : ℂ) (n : ℕ) :
    ∑ s ∈ range (n + 1), vwpTerm A B n s = pochhammer A (2 * n + 1) := by
  induction n with
  | zero => simp [vwpTerm, pochhammer_one, pochhammer_zero]
  | succ n ih =>
    have h := Finset.sum_congr rfl fun s (hs : s ∈ range (n + 2)) =>
      vwpTerm_succ_sub A B n s (by rw [Finset.mem_range] at hs; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, ← Finset.mul_sum,
        Finset.sum_range_succ (fun s => vwpTerm A B n s) (n + 1),
      ih] at h
    have h0 : vwpTerm A B n (n + 1) = 0 := by simp [vwpTerm, Nat.choose_succ_self]
    have h1 : vwpCert A B n (n + 1 + 1) = 0 := by simp [vwpCert, Nat.choose_succ_self]
    rw [h0, h1, show vwpCert A B n 0 = 0 from rfl, add_zero, sub_zero, sub_eq_zero] at h
    rw [show n + 1 + 1 = n + 2 by ring, h, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
      pochhammer_succ A (2 * n + 1 + 1), pochhammer_succ A (2 * n + 1)]
    push_cast
    ring

/-- Summand of `sum_range_kumTerm`: `C(K,2m) (2m)!/m! 2^{K-2m} (c+m)_{K-m}`. -/
@[expose]
noncomputable def kumTerm (c : ℂ) (K m : ℕ) : ℂ :=
  (K.choose (2 * m) : ℂ) * ((2 * m)! / m ! : ℂ) * 2 ^ (K - 2 * m) * pochhammer (c + m) (K - m)

/-- WZ certificate for `sum_range_kumTerm`. -/
@[expose]
noncomputable def kumCert (c : ℂ) (K m : ℕ) : ℂ :=
  -(2 * m * ((2 * m)! / m ! : ℂ) * ((K + 1).choose (2 * m) : ℂ) / (K + 1) * 2 ^ (K + 1 - 2 * m) *
    pochhammer (c + m) (K + 1 - m))

/-- `(2m+2)!/(m+1)! = 2(2m+1) (2m)!/m!`. -/
theorem two_mul_succ_factorial_div (m : ℕ) :
    ((2 * (m + 1))! / (m + 1)! : ℂ) = 2 * (2 * m + 1) * ((2 * m)! / m ! : ℂ) := by
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ m]
  have h1 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

/-- The WZ step for `sum_range_kumTerm` (a contiguous relation in `c`). -/
theorem kumTerm_succ_sub (c : ℂ) (K m : ℕ) :
    kumTerm c (K + 1) m - (2 * c + K) * kumTerm (c + 1) K m =
      kumCert c K (m + 1) - kumCert c K m := by
  have hK : ((K : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  have hq := two_mul_succ_factorial_div m
  by_cases h1 : 2 * m + 2 ≤ K + 1
  · obtain ⟨e, rfl⟩ : ∃ e, K = 2 * m + e + 1 := ⟨K - 2 * m - 1, by omega⟩
    have hB1 : ((2 * m + e + 1 + 1).choose (2 * m) : ℂ) * ((e : ℂ) + 2) =
        ((2 * m + e + 1).choose (2 * m) : ℂ) * (2 * m + e + 2) := by
      have h2 := Nat.choose_mul_succ_eq (2 * m + e + 1) (2 * m)
      rw [show 2 * m + e + 1 + 1 - 2 * m = e + 2 by omega] at h2
      have h2' : ((2 * m + e + 1).choose (2 * m) : ℂ) * ((2 * m + e + 1 + 1 : ℕ) : ℂ) =
          ((2 * m + e + 1 + 1).choose (2 * m) : ℂ) * ((e + 2 : ℕ) : ℂ) := by exact_mod_cast h2
      push_cast at h2'
      linear_combination -h2'
    have hB2 : ((2 * m + e + 1 + 1).choose (2 * (m + 1)) : ℂ) * ((2 * m + 1) * (2 * m + 2)) =
        ((2 * m + e + 1 + 1).choose (2 * m) : ℂ) * ((e + 2) * (e + 1)) := by
      have h3 := Nat.choose_succ_right_eq (2 * m + e + 2) (2 * m)
      have h4 := Nat.choose_succ_right_eq (2 * m + e + 2) (2 * m + 1)
      rw [show 2 * m + e + 2 - 2 * m = e + 2 by omega] at h3
      rw [show 2 * m + e + 2 - (2 * m + 1) = e + 1 by omega] at h4
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, show 2 * m + e + 1 + 1 = 2 * m + e + 2 by ring]
      have h3' : ((2 * m + e + 2).choose (2 * m + 1) : ℂ) * (2 * m + 1) =
          ((2 * m + e + 2).choose (2 * m) : ℂ) * (e + 2) := by exact_mod_cast h3
      have h4' : ((2 * m + e + 2).choose (2 * m + 1 + 1) : ℂ) * (2 * m + 1 + 1) =
          ((2 * m + e + 2).choose (2 * m + 1) : ℂ) * (e + 1) := by exact_mod_cast h4
      linear_combination (2 * m + 1 : ℂ) * h4' + (e + 1 : ℂ) * h3'
    simp only [kumTerm, kumCert]
    rw [show 2 * m + e + 1 + 1 - 2 * m = e + 2 by omega, show 2 * m + e + 1 - 2 * m =
                                                    e + 1 by omega,
      show 2 * m + e + 1 + 1 - m = (m + e + 1) + 1 by omega,
      show 2 * m + e + 1 - m = m + e + 1 by omega,
      show 2 * m + e + 1 + 1 - 2 * (m + 1) = e by omega,
      show 2 * m + e + 1 + 1 - (m + 1) = m + e + 1 by omega,
                                                        pochhammer_succ_left (c + m) (m + e + 1),
      show c + (m : ℂ) + 1 = c + 1 + m by ring, hq]
    push_cast
    rw [show c + ((m : ℂ) + 1) = c + 1 + m by ring]
    generalize pochhammer (c + 1 + m) (m + e + 1) = X
    generalize ((2 * m)! / m ! : ℂ) = q at *
    have hD : (2 * (m : ℂ) + e + 1 + 1) ≠ 0 := by
                                                 exact_mod_cast (show 2 * m + e + 1 +
                                                   1 ≠ 0 by omega)
    have hI := mul_inv_cancel₀ hD
    simp only [div_eq_mul_inv]
    generalize (2 * (m : ℂ) + e + 1 + 1)⁻¹ = I at *
    generalize ((2 * m + e + 1 + 1).choose (2 * m) : ℂ) = B1 at *
    generalize ((2 * m + e + 1).choose (2 * m) : ℂ) = B0 at *
    generalize ((2 * m + e + 1 + 1).choose (2 * (m + 1)) : ℂ) = B2 at *
    linear_combination (q * 2 ^ e * X) *
        ((2 * (2 * c + 2 * m + e + 1) * B0 - 4 * B1 * (c + m)) * hI +
      2 * (2 * c + 2 * m + e + 1) * I * hB1 + 2 * I * hB2)
  · by_cases h2 : K = 2 * m
    · subst h2
      simp only [kumTerm, kumCert]
      rw [show 2 * m + 1 - 2 * m = 1 by omega, show 2 * m + 1 - m = m + 1 by omega, Nat.sub_self,
        show 2 * m - m = m by omega, show 2 * m + 1 - 2 * (m + 1) = 0 by omega,
        Nat.choose_eq_zero_of_lt (show 2 * m + 1 < 2 * (m + 1) by omega), Nat.choose_self,
        Nat.choose_succ_self_right, pochhammer_succ_left (c + m) m, show c + (m : ℂ) + 1 =
            c + 1 + m by ring]
      have hm : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
      push_cast
      field_simp
      ring
    by_cases h3 : K + 1 = 2 * m
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      obtain rfl : K = 2 * j + 1 := by omega
      simp only [kumTerm, kumCert]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Nat.choose_self,
        Nat.choose_eq_zero_of_lt (show 2 * j + 1 < 2 * (j + 1) by omega),
        Nat.choose_eq_zero_of_lt (show 2 * (j + 1) < 2 * (j + 1 + 1) by omega), Nat.sub_self,
        show 2 * (j + 1) - (j + 1) = j + 1 by omega]
      have hm : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
      have hm2 : (2 * (j : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (show 2 * j + 1 + 1 ≠ 0 by omega)
      push_cast
      generalize (((2 * (j + 1))! : ℕ) / ((j + 1)! : ℕ) : ℂ) = q
      simp only [zero_mul, mul_zero, zero_div, sub_zero, neg_zero, zero_sub, one_mul, pow_zero,
        mul_one]
      rw [show (2 * (j : ℂ) + 1 + 1) = 2 * ((j : ℂ) + 1) by ring]
      field_simp
    · simp only [kumTerm, kumCert]
      rw [Nat.choose_eq_zero_of_lt (show K + 1 < 2 * m by omega),
        Nat.choose_eq_zero_of_lt (show K < 2 * m by omega),
        Nat.choose_eq_zero_of_lt (show K + 1 < 2 * (m + 1) by omega)]
      simp

/-- The coefficient identity behind `e^{2w} ₀F₁(;c;w²) = M(c-1/2, 2c-1, 4w)` in polynomial form:
`∑ₘ C(K,2m) (2m)!/m! 2^{K-2m} (c+m)_{K-m} = (2c+K-1)_K`, valid for every `c`. -/
theorem sum_range_kumTerm (c : ℂ) (K : ℕ) :
    ∑ m ∈ range (K + 1), kumTerm c K m = pochhammer (2 * c + K - 1) K := by
  induction K generalizing c with
  | zero => simp [kumTerm, pochhammer_zero]
  | succ K ih =>
    have h := Finset.sum_congr rfl fun m (_ : m ∈ range (K + 2)) => kumTerm_succ_sub c K m
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, ← Finset.mul_sum,
      Finset.sum_range_succ (fun m => kumTerm (c + 1) K m) (K + 1), ih] at h
    have h0 : kumTerm (c + 1) K (K + 1) = 0 := by
      simp [kumTerm, Nat.choose_eq_zero_of_lt (show K < 2 * (K + 1) by omega)]
    have h1 : kumCert c K (K + 1 + 1) = 0 := by
      simp [kumCert, Nat.choose_eq_zero_of_lt (show K + 1 < 2 * (K + 1 + 1) by omega)]
    have h2 : kumCert c K 0 = 0 := by simp [kumCert]
    rw [h0, h1, h2, add_zero, sub_zero, sub_eq_zero] at h
    rw [show K + 1 + 1 = K + 2 by ring, h, pochhammer_succ_left]
    push_cast
    rw [show 2 * (c + 1) + K - 1 = 2 * c + (K + 1) - 1 + 1 by ring,
      show 2 * c + K = 2 * c + (K + 1) - 1 by ring]

/-- `Γ(x+n) = Γ(x) (x)_n` away from the poles. -/
theorem Gamma_add_nat_eq_mul_pochhammer {x : ℂ} (hx : ∀ i : ℕ, x + i ≠ 0) (n : ℕ) :
    Gamma (x + n) = Gamma x * pochhammer x n := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hx n), ih, pochhammer_succ]; ring

/-- Summing a summable family on `ℕ × ℕ` along the fibres of `(m, r) ↦ d m + r` (`d ≥ 1`). -/
theorem hasSum_sum_range_fiber {d : ℕ} (hd : 0 < d) {f : ℕ × ℕ → ℂ} {s : ℂ} (hf : HasSum f s) :
    HasSum (fun K => ∑ m ∈ range (K + 1), if d * m ≤ K then f (m, K - d * m) else 0) s := by
  set h : ℕ × ℕ → ℂ := fun p => if d * p.2 ≤ p.1 then f (p.2, p.1 - d * p.2) else 0 with hh
  set g : ℕ × ℕ → ℕ × ℕ := fun p => (d * p.1 + p.2, p.1) with hg
  have hginj : Function.Injective g := by
    intro p q hpq
    simp only [hg, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h2] at h1
    exact Prod.ext h2 (by omega)
  have hhg : h ∘ g = f := by
    funext p
    simp [hh, hg]
  have hzero : ∀ x ∉ Set.range g, h x = 0 := by
    intro x hx
    simp only [hh]
    split_ifs with hc
    · exact absurd ⟨(x.2, x.1 - d * x.2), Prod.ext (by simp only [hg]; omega) rfl⟩ hx
    · rfl
  have hH : HasSum h s := by rw [← hginj.hasSum_iff hzero, hhg]; exact hf
  have hin : ∀ K : ℕ, HasSum (fun m => h (K, m)) (∑ m ∈ range (K + 1), h (K, m)) := fun K =>
    hasSum_sum_of_ne_finset_zero fun m hm => by
      simp only [Finset.mem_range, not_lt] at hm
      have : m ≤ d * m := Nat.le_mul_of_pos_left m hd
      simp only [hh]
      split_ifs with hc
      · omega
      · rfl
  exact hH.prod_fiberwise hin

/-- Power series of `₀F̃₁(;c;w²) e^{2w}`: the coefficients are `(2c+K-1)_K / (K! Γ(c+K))`
(the regularized form of `M(c-1/2, 2c-1, 4w)`, DLMF 13.6.9), valid for every `c ∉ -ℕ`. -/
theorem hasSum_regularized0F1_mul_exp {c : ℂ} (hc : ∀ j : ℕ, c + j ≠ 0) (w : ℂ) :
    HasSum (fun K : ℕ => pochhammer (2 * c + K - 1) K / (K ! * Gamma (c + K)) * w ^ K)
      (regularizedHGFun (∅ : Multiset ℂ) {c} (w ^ 2) * exp (2 * w)) := by
  have h1 : HasSum (fun m => regularizedHGFunCoeff (∅ : Multiset ℂ) {c} m * (w ^ 2) ^ m)
      (regularizedHGFun (∅ : Multiset ℂ) {c} (w ^ 2)) :=
    (hasFPowerSeriesOnBall_regularized0F1 c).hasSum_mul_pow (by simp)
  have h2 : HasSum (fun r => (2 * w) ^ r / r !) (exp (2 * w)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (2 * w)
  obtain ⟨C, hC0, hC⟩ := exists_norm_regularized0F1Coeff_le (c - 1)
  have hs1 : Summable fun m => ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {c} m * (w ^ 2) ^ m‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (2 * ‖w‖ ^ 2)).mul_left C)
    have := hC 0 m
    simp only [Nat.cast_zero, add_zero, sub_add_cancel, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one] at this
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖regularizedHGFunCoeff (∅ : Multiset ℂ) {c} m‖ * (‖w‖ ^ 2) ^ m
        ≤ C * (2 ^ m / m !) * (‖w‖ ^ 2) ^ m := by gcongr
      _ = C * ((2 * ‖w‖ ^ 2) ^ m / m !) := by rw [mul_pow]; ring
  have hs2 : Summable fun r : ℕ => ‖(2 * w) ^ r / (r ! : ℂ)‖ := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖2 * w‖
  have hprod := h1.mul h2 (summable_mul_of_summable_norm (f := fun m =>
    regularizedHGFunCoeff (∅ : Multiset ℂ) {c} m *
        (w ^ 2) ^ m) (g := fun r : ℕ => (2 * w) ^ r / (r ! : ℂ)) hs1 hs2)
  have hfib := hasSum_sum_range_fiber (d := 2) two_pos hprod
  refine hfib.congr_fun ?_
  intro K
  rw [← sum_range_kumTerm c K, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h2m
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h2m
    have hcm : ∀ i : ℕ, c + m + i ≠ 0 := fun i => by
      rw [add_assoc, ← Nat.cast_add]; exact hc _
    have hG := Gamma_add_nat_eq_mul_pochhammer hcm (m + r)
    rw [show c + (m : ℂ) + ((m + r : ℕ) : ℂ) = c + ((2 * m + r : ℕ) : ℂ) by push_cast; ring] at hG
    have hΓm : Gamma (c + m) ≠ 0 := by
      have := Gamma_add_nat_ne_zero_of_ne (l := c) (fun n h => hc n (by rw [h]; ring)) m
      exact this
    have hΓK : Gamma (c + ((2 * m + r : ℕ) : ℂ)) ≠ 0 :=
      Gamma_add_nat_ne_zero_of_ne (l := c) (fun n h => hc n (by rw [h]; ring)) _
    have hP : pochhammer (c + m) (m + r) ≠ 0 := by
      intro h; rw [h, mul_zero] at hG; exact hΓK hG
    have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 2 * m + r by omega)
    rw [show 2 * m + r - 2 * m = r by omega] at hfac
    have hfac' : ((2 * m + r).choose (2 * m) : ℂ) * (2 * m)! * r ! = (2 * m + r)! := by
      exact_mod_cast hfac
    simp only [kumTerm, regularizedHGFunCoeff_empty]
    rw [hG, show 2 * m + r - 2 * m = r by omega, show 2 * m + r - m = m + r by omega]
    have hm0 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr0 : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hK0 : ((2 * m + r)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch : ((2 * m + r).choose (2 * m) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h2m0 : ((2 * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hfac']
    field_simp
    ring
  · simp [kumTerm, Nat.choose_eq_zero_of_lt (show K < 2 * m by omega)]

/-- `‖(x)_K‖ ≤ (‖x‖ + K)^K`. -/
theorem norm_pochhammer_le_pow (x : ℂ) (K : ℕ) : ‖pochhammer x K‖ ≤ (‖x‖ + K) ^ K := by
  induction K with
  | zero => simp [pochhammer_zero]
  | succ K ih =>
    rw [pochhammer_succ, norm_mul, pow_succ]
    have h1 : ‖x + K‖ ≤ ‖x‖ + (K + 1 : ℕ) := by
      calc ‖x + K‖ ≤ ‖x‖ + ‖(K : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖x‖ + (K + 1 : ℕ) := by simp
    have h2 : (‖x‖ + K) ^ K ≤ (‖x‖ + (K + 1 : ℕ)) ^ K :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K
    exact mul_le_mul (ih.trans h2) h1 (norm_nonneg _) (by positivity)

/-- `‖(x)_K‖ ≤ K! e^{‖x‖+K}`. -/
theorem norm_pochhammer_le_factorial_mul_exp (x : ℂ) (K : ℕ) :
    ‖pochhammer x K‖ ≤ K ! * Real.exp (‖x‖ + K) := by
  have h := Real.pow_div_factorial_le_exp (‖x‖ + K) (by positivity) K
  have hK : (0 : ℝ) < K ! := by exact_mod_cast Nat.factorial_pos K
  rw [div_le_iff₀ hK] at h
  linarith [norm_pochhammer_le_pow x K]

/-- Odd duplication: `(2ν)_{2N+1} = 2·4^N (ν)_{N+1} (ν+1/2)_N`. -/
theorem pochhammer_two_mul_two_mul_add_one (ν : ℂ) (N : ℕ) :
    pochhammer (2 * ν) (2 * N + 1) = 2 * 4 ^ N * pochhammer ν (N + 1) *
        pochhammer (ν + 1 / 2) N := by
  induction N with
  | zero => simp [pochhammer_one, pochhammer_zero]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, pochhammer_succ, pochhammer_succ, ih,
      pochhammer_succ ν (N + 1), pochhammer_succ (ν + 1 / 2) N, pow_succ]
    push_cast
    ring

/-- Uniform bound on the coefficients of `₀F̃₁(;ν+k+1;w²) e^{2w}` (`hasSum_regularized0F1_mul_exp`).
-/
theorem exists_norm_regularized0F1_mul_exp_coeff_le (ν : ℂ) :
    ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ k K : ℕ,
      ‖pochhammer (2 * (ν + k + 1) + K - 1) K / (K ! * Gamma (ν + k + 1 + K))‖ ≤
        C * (X ^ (k + K) / (k + K)!) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_recip_Gamma_add_nat_le (ν + 1)
  refine ⟨C * Real.exp ‖2 * ν + 1‖, 2 * Real.exp 1 ^ 2, by positivity, ?_, fun k K => ?_⟩
  · nlinarith [Real.add_one_le_exp 1, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) 2]
  have hK : (0 : ℝ) < K ! := by exact_mod_cast Nat.factorial_pos K
  have hx : ‖2 * (ν + k + 1) + K - 1‖ ≤ ‖2 * ν + 1‖ + 2 * k + K := by
    rw [show 2 * (ν + k + 1) + (K : ℂ) - 1 = (2 * ν + 1) + ((2 * k + K : ℕ) : ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_natCast]; push_cast; ring
  have h1 := norm_pochhammer_le_factorial_mul_exp (2 * (ν + k + 1) + K - 1) K
  have h2 := hC (k + K)
  rw [show ν + 1 + ((k + K : ℕ) : ℂ) = ν + k + 1 + K by push_cast; ring] at h2
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv (K ! : ℂ), Complex.norm_natCast]
  calc ‖pochhammer (2 * (ν + k + 1) + K - 1) K‖ * ((K ! : ℝ)⁻¹ * ‖(Gamma (ν + k + 1 + K))⁻¹‖)
      ≤ (K ! * Real.exp (‖2 * ν + 1‖ + 2 * k + K + K)) *
          ((K ! : ℝ)⁻¹ * (C * (2 ^ (k + K) / (k + K)!))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        have e1 : Real.exp (‖2 * ν + 1‖ + 2 * k + K + K) =
            Real.exp ‖2 * ν + 1‖ * (Real.exp 1 ^ 2) ^ (k + K) := by
          rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        rw [e1, mul_pow]
        field_simp

/-- Coefficient of `w^N` in a Neumann series with `eₖ = k`:
`∑_{k+2m=N} aₖ σ^m / (m! Γ(ν+nₖ+m+1))`. -/
@[expose]
noncomputable def neumannLinCoeff (ν σ : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) : ℂ :=
  ∑ m ∈ range (N + 1), if 2 * m ≤ N then a (N - 2 * m) * σ ^ m *
    regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + n (N - 2 * m) + 1} m else 0

/-- **Neumann series as a power series** (`eₖ = k`, all integer order shifts). -/
theorem hasSum_neumannLinCoeff (ν σ w : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ k * (2 ^ n k / (n k)!)) :
    HasSum (fun N => neumannLinCoeff ν σ a n N * w ^ N)
      (∑' p, neumannTerm ν σ w a n (fun k => k) p) := by
  have hT := (summable_norm_neumannTerm ν σ w a n (fun k => k) ha).of_norm.hasSum
  rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff] at hT
  refine (hasSum_sum_range_fiber (d := 2) two_pos hT).congr_fun fun N => ?_
  rw [neumannLinCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, neumannTerm]
    rw [show w ^ N = w ^ (N - 2 * m) * (w ^ 2) ^ m by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hm], mul_pow]
    ring
  · simp

/-- Neumann series with `eₖ = k` summed as a power series. -/
theorem hasSum_neumann_linear_tsum (ν σ w : ℂ) (a : ℕ → ℂ) (n : ℕ → ℕ)
    (ha : Summable fun k => ‖a k‖ * ‖w‖ ^ k * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * w ^ k * regularizedHGFun (∅ : Multiset ℂ) {ν + n k + 1} (σ * w ^ 2))
      (∑' N, neumannLinCoeff ν σ a n N * w ^ N) := by
  rw [(hasSum_neumannLinCoeff ν σ w a n ha).tsum_eq]
  exact hasSum_neumann ν σ w a n (fun k => k) ha

/-- **Neumann series `∑ₖ aₖ (z/2)^{pₖ} J_{ν+nₖ}(z)` with `pₖ + nₖ = k`** (orders of both
parities) as a power series in `z/2`. -/
theorem hasSum_besselJ_neumann_linear {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (a : ℕ → ℂ) (p n : ℕ → ℕ)
    (hpn : ∀ k, p k + n k = k)
    (ha : Summable fun k => ‖a k‖ * ‖z / 2‖ ^ k * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * (z / 2) ^ p k * besselJ (ν + n k) z)
      ((z / 2) ^ ν * ∑' N, neumannLinCoeff ν (-1) a n N * (z / 2) ^ N) := by
  refine ((hasSum_neumann_linear_tsum ν (-1) (z / 2) a n ha).mul_left ((z / 2) ^ ν)).congr_fun
    fun k => ?_
  rw [besselJ_add_nat hz]
  rw [show (z / 2) ^ k = (z / 2) ^ p k * (z / 2) ^ n k by rw [← pow_add, hpn k]]
  ring

/-- The modified-Bessel analogue of `hasSum_besselJ_neumann_linear`. -/
theorem hasSum_besselI_neumann_linear {z : ℂ} (hz : z ≠ 0) (ν : ℂ) (a : ℕ → ℂ) (p n : ℕ → ℕ)
    (hpn : ∀ k, p k + n k = k)
    (ha : Summable fun k => ‖a k‖ * ‖z / 2‖ ^ k * (2 ^ n k / (n k)!)) :
    HasSum (fun k => a k * (z / 2) ^ p k * besselI (ν + n k) z)
      ((z / 2) ^ ν * ∑' N, neumannLinCoeff ν 1 a n N * (z / 2) ^ N) := by
  refine ((hasSum_neumann_linear_tsum ν 1 (z / 2) a n ha).mul_left ((z / 2) ^ ν)).congr_fun
    fun k => ?_
  rw [besselI_add_nat hz]
  rw [show (z / 2) ^ k = (z / 2) ^ p k * (z / 2) ^ n k by rw [← pow_add, hpn k]]
  ring

end LinearNeumann

end DLMF.Bessel
