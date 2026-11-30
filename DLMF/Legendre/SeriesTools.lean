/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Integer
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.NumberTheory.Harmonic.Defs
import DLMF.Legendre.Laplace
import DLMF.Legendre.Recurrences
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Topics
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import DLMF.Hypergeometric.Elementary.ElementaryValueTools
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DLMF.Legendre.GeneratingPolynomials

/-!
# Legendre generating functions and the polynomials `W_{n-1}`

Tools for the polynomials `W_{n-1}(z) = R_n(z)` with `Q_n = P_n Q_0 - R_n` (DLMF §14.7): the
coefficients of `P_n` and `W_{n-1}` in powers of `z - 1`, the explicit formula DLMF 14.7.3, and
the generating functions of `W_{n-1}`. The polynomiality of the hypergeometric representation
of `P_n(z)`, the formal power series identities in `ℂ⟦X⟧` and the generating function of
DLMF 14.7.19 live in `DLMF.Legendre.GeneratingPolynomials`.

## Main definitions

* `GeneratingSeries.pCoeff`, `GeneratingSeries.secondKindCoeff`, `GeneratingSeries.secondKind`: the
  coefficients of `P_n` and `W_{n-1}` in powers of `z - 1` and the explicit polynomial of DLMF
  14.7.3.

## Main results

* `GeneratingSeries.secondKind_eq`: the explicit formula of DLMF 14.7.3 for `W_{n-1}`.
* `GeneratingSeries.hasSum_secondKind`, `GeneratingSeries.tsum_primitiveSeries_real`,
  `GeneratingSeries.hasSum_legendreQ_real`: generating functions of `W_{n-1}` and of combinations
  `c P_n - W_{n-1}` for real arguments.

## Implementation notes

Helper names live in the namespace `GeneratingSeries`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric
open scoped Real Topology Nat PowerSeries
namespace DLMF.Legendre

/-! ### The explicit form of `W_{n-1}` (DLMF 14.7.3) -/

/-- Coefficients `(n+s)!/(2^s (n-s)! s!²)` of `P_n` in powers of `z-1`, extended by zero. -/
@[expose]
noncomputable def GeneratingSeries.pCoeff (n s : ℕ) : ℝ :=
  if s ≤ n then ((n+s).factorial : ℝ) / (2^s * ((n-s).factorial : ℝ) * (s.factorial : ℝ)^2) else 0

/-- The defining equation of `pCoeff`. -/
theorem GeneratingSeries.pCoeff_def (n s : ℕ) :
    pCoeff n s =
      if s ≤ n then ((n+s).factorial : ℝ) / (2^s * ((n-s).factorial : ℝ) * (s.factorial : ℝ)^2)
        else 0 :=
  rfl

/-- Coefficients of `W_{n-1}` in powers of `z-1` (DLMF 14.7.3). -/
@[expose]
noncomputable def GeneratingSeries.secondKindCoeff (n s : ℕ) : ℝ := GeneratingSeries.pCoeff n s *
    ((harmonic n : ℝ) - harmonic s)

/-- The defining equation of `secondKindCoeff`. -/
theorem GeneratingSeries.secondKindCoeff_def (n s : ℕ) :
    secondKindCoeff n s =
      GeneratingSeries.pCoeff n s *
        ((harmonic n : ℝ) - harmonic s) := rfl

/-- `m! ≠ 0` as a real number. -/
theorem GeneratingSeries.factorial_ne (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr m.factorial_ne_zero

/-- `GeneratingSeries.pCoeff n 0 = 1`: the constant coefficient of `P_n` in powers of `z - 1`. -/
theorem GeneratingSeries.pCoeff_zero (n : ℕ) : GeneratingSeries.pCoeff n 0 = 1 := by
  have := GeneratingSeries.factorial_ne n
  simp [GeneratingSeries.pCoeff, this]

/-- Factorial identity behind the three-term recurrence of `P_n` in powers of `z-1`. -/
theorem GeneratingSeries.pCoeff_recurrence (n s : ℕ) :
    ((n:ℝ)+2) * GeneratingSeries.pCoeff (n+2) (s+1) = (2*n+3) *
        (GeneratingSeries.pCoeff (n+1) (s+1) + GeneratingSeries.pCoeff (n+1) s) -
      ((n:ℝ)+1) * GeneratingSeries.pCoeff n (s+1) := by
  rcases Nat.lt_or_ge n (s+1) with h | h
  · rcases Nat.lt_or_ge (n+1) (s+1) with h' | h'
    · rcases Nat.lt_or_ge (n+2) (s+1) with h'' | h''
      · simp [GeneratingSeries.pCoeff, show ¬ s+1 ≤ n+2 by omega, show ¬ s+1 ≤ n+1 by omega,
          show ¬ s+1 ≤ n by omega, show ¬ s ≤ n+1 by omega]
      · -- s = n+1
        obtain rfl : s = n+1 := by omega
        simp only [GeneratingSeries.pCoeff, show n+1+1 ≤ n+2 by omega, show ¬ n+1+1 ≤ n+1 by omega,
          show ¬ n+1+1 ≤ n by omega, show n+1 ≤ n+1 by omega, ↓reduceIte, Nat.sub_self,
          show n+2-(n+1+1) = 0 by omega]
        rw [show n+2+(n+1+1) = (2*n+1+1+1)+1 by ring, show n+1+(n+1) = 2*n+1+1 by ring,
          Nat.factorial_succ (2*n+1+1+1), Nat.factorial_succ (2*n+1+1), Nat.factorial_succ (n+1)]
        have := GeneratingSeries.factorial_ne (2*n+1+1); have := GeneratingSeries.factorial_ne (n+1)
        push_cast; field_simp; ring
    · -- s = n
      obtain rfl : s = n := by omega
      simp only [GeneratingSeries.pCoeff, show s+1 ≤ s+2 by omega, show s+1 ≤ s+1 by omega,
        show ¬ s+1 ≤ s by omega, show s ≤ s+1 by omega, ↓reduceIte, Nat.sub_self,
        show s+2-(s+1) = 1 by omega, show s+1-s = 1 by omega]
      rw [show s+2+(s+1) = (2*s+1+1)+1 by ring, show s+1+(s+1) = 2*s+1+1 by ring,
        show s+1+s = 2*s+1 by ring, Nat.factorial_succ (2*s+1+1), Nat.factorial_succ (2*s+1),
        Nat.factorial_succ s]
      have := GeneratingSeries.factorial_ne (2*s+1); have := GeneratingSeries.factorial_ne s
      push_cast; field_simp; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [GeneratingSeries.pCoeff, show s+1 ≤ s+1+d+2 by omega, show s+1 ≤ s+1+d+1 by omega,
      show s+1 ≤ s+1+d by omega, show s ≤ s+1+d+1 by omega, ↓reduceIte,
      show s+1+d+2-(s+1) = d+2 by omega, show s+1+d+1-(s+1) = d+1 by omega,
      show s+1+d-(s+1) = d by omega, show s+1+d+1-s = d+2 by omega]
    rw [show s+1+d+2+(s+1) = (2*s+d+2+1)+1 by ring, show s+1+d+1+(s+1) = 2*s+d+2+1 by ring,
      show s+1+d+(s+1) = 2*s+d+2 by ring, show s+1+d+1+s = 2*s+d+2 by ring,
      Nat.factorial_succ (2*s+d+2+1), Nat.factorial_succ (2*s+d+2), Nat.factorial_succ (d+1),
      Nat.factorial_succ d, Nat.factorial_succ s]
    have := GeneratingSeries.factorial_ne (2*s+d+2); have := GeneratingSeries.factorial_ne d;
        have := GeneratingSeries.factorial_ne s
    push_cast; field_simp; ring

/-- `A(n+2,s+1) - A(n,s+1) = (2n+3) A(n+1,s)/(s+1)`. -/
theorem GeneratingSeries.pCoeff_diff (n s : ℕ) :
    GeneratingSeries.pCoeff (n+2) (s+1) - GeneratingSeries.pCoeff n (s+1) = (2*n+3) *
        GeneratingSeries.pCoeff (n+1) s / ((s:ℝ)+1) := by
  rcases Nat.lt_or_ge n (s+1) with h | h
  · rcases Nat.lt_or_ge (n+1) s with h' | h'
    · simp [GeneratingSeries.pCoeff, show ¬ s+1 ≤ n+2 by omega, show ¬ s+1 ≤ n by
                                                           omega, show ¬ s ≤ n+1 by omega]
    · rcases Nat.lt_or_ge (n+1) (s+1) with h'' | h''
      · obtain rfl : s = n+1 := by omega
        simp only [GeneratingSeries.pCoeff, show n+1+1 ≤ n+2 by omega, show ¬ n+1+1 ≤ n by omega,
          show n+1 ≤ n+1 by omega, ↓reduceIte, Nat.sub_self, show n+2-(n+1+1) = 0 by omega]
        rw [show n+2+(n+1+1) = (2*n+1+1+1)+1 by ring, show n+1+(n+1) = 2*n+1+1 by ring,
          Nat.factorial_succ (2*n+1+1+1), Nat.factorial_succ (2*n+1+1), Nat.factorial_succ (n+1)]
        have := GeneratingSeries.factorial_ne (2*n+1+1); have := GeneratingSeries.factorial_ne (n+1)
        push_cast; field_simp; ring
      · obtain rfl : s = n := by omega
        simp only [GeneratingSeries.pCoeff, show s+1 ≤ s+2 by omega, show ¬ s+1 ≤ s by omega,
          show s ≤ s+1 by omega, ↓reduceIte, show s+2-(s+1) = 1 by omega,
          show s+1-s = 1 by omega]
        rw [show s+2+(s+1) = (2*s+1+1)+1 by ring, show s+1+s = 2*s+1 by ring,
          Nat.factorial_succ (2*s+1+1), Nat.factorial_succ (2*s+1), Nat.factorial_succ s]
        have := GeneratingSeries.factorial_ne (2*s+1); have := GeneratingSeries.factorial_ne s
        push_cast; field_simp; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [GeneratingSeries.pCoeff, show s+1 ≤ s+1+d+2 by omega, show s+1 ≤ s+1+d by omega,
      show s ≤ s+1+d+1 by omega, ↓reduceIte,
      show s+1+d+2-(s+1) = d+2 by omega, show s+1+d-(s+1) = d by omega,
      show s+1+d+1-s = d+2 by omega]
    rw [show s+1+d+2+(s+1) = (2*s+d+2+1)+1 by ring, show s+1+d+(s+1) = 2*s+d+2 by ring,
      show s+1+d+1+s = 2*s+d+2 by ring,
      Nat.factorial_succ (2*s+d+2+1), Nat.factorial_succ (2*s+d+2), Nat.factorial_succ (d+1),
      Nat.factorial_succ d, Nat.factorial_succ s]
    have := GeneratingSeries.factorial_ne (2*s+d+2); have := GeneratingSeries.factorial_ne d;
        have := GeneratingSeries.factorial_ne s
    push_cast; field_simp; ring

/-- `GeneratingSeries.secondKindCoeff n 0 = H_n`, the `n`-th harmonic number. -/
theorem GeneratingSeries.secondKindCoeff_zero_right (n : ℕ) : GeneratingSeries.secondKindCoeff n 0 =
    harmonic n := by
  simp [GeneratingSeries.secondKindCoeff, GeneratingSeries.pCoeff_zero]

/-- For `n ≤ s`, `GeneratingSeries.secondKindCoeff n s = 0`. -/
theorem GeneratingSeries.secondKindCoeff_eq_zero {n s : ℕ} (h : n ≤ s) :
    GeneratingSeries.secondKindCoeff n s = 0 := by
  rcases h.lt_or_eq with h | rfl
  · simp [GeneratingSeries.secondKindCoeff, GeneratingSeries.pCoeff, show ¬ s ≤ n by omega]
  · simp [GeneratingSeries.secondKindCoeff]

/-- The coefficients `GeneratingSeries.secondKindCoeff n 0 = H_n` satisfy the Legendre recurrence
`(n+2)E_{n+2} = (2n+3)E_{n+1} - (n+1)E_n`. -/
theorem GeneratingSeries.secondKindCoeff_recurrence_zero (n : ℕ) :
    ((n:ℝ)+2) * GeneratingSeries.secondKindCoeff (n+2) 0 = (2*n+3) *
        GeneratingSeries.secondKindCoeff (n+1) 0 - ((n:ℝ)+1) *
        GeneratingSeries.secondKindCoeff n 0 := by
  simp only [GeneratingSeries.secondKindCoeff_zero_right, harmonic_succ]
  push_cast
  field_simp
  ring

/-- For `s ≥ 0`, `(n+2) E(n+2,s+1) = (2n+3)(E(n+1,s+1) + E(n+1,s)) - (n+1) E(n,s+1)`, the
coefficient form of the Legendre recurrence in powers of `z - 1`. -/
theorem GeneratingSeries.secondKindCoeff_recurrence_succ (n s : ℕ) :
    ((n:ℝ)+2) * GeneratingSeries.secondKindCoeff (n+2) (s+1) = (2*n+3) *
        (GeneratingSeries.secondKindCoeff (n+1) (s+1) + GeneratingSeries.secondKindCoeff (n+1) s) -
      ((n:ℝ)+1) * GeneratingSeries.secondKindCoeff n (s+1) := by
  have R1 := GeneratingSeries.pCoeff_recurrence n s
  have R2 := GeneratingSeries.pCoeff_diff n s
  simp only [GeneratingSeries.secondKindCoeff]
  have e1 : (harmonic (n+2) : ℝ) = harmonic (n+1) + 1/((n:ℝ)+2) := by
    rw [harmonic_succ]; push_cast; ring
  have e2 : (harmonic n : ℝ) = harmonic (n+1) - 1/((n:ℝ)+1) := by
    rw [harmonic_succ]; push_cast; ring
  have e3 : (harmonic s : ℝ) = harmonic (s+1) - 1/((s:ℝ)+1) := by
    rw [harmonic_succ]; push_cast; ring
  rw [e1, e2, e3]
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have h3 : (s:ℝ)+1 ≠ 0 := by positivity
  rw [eq_div_iff h3] at R2
  have u1 := mul_inv_cancel₀ h1
  have u2 := mul_inv_cancel₀ h2
  have us := mul_inv_cancel₀ h3
  linear_combination ((harmonic (n+1):ℝ) - harmonic (s+1)) * R1 +
    GeneratingSeries.pCoeff (n+2) (s+1) * u2 - GeneratingSeries.pCoeff n (s+1) * u1 -
    (GeneratingSeries.pCoeff (n+2) (s+1) - GeneratingSeries.pCoeff n (s+1)) * us + ((s:ℝ)+1)⁻¹ * R2

/-- The explicit polynomial of DLMF 14.7.3 evaluated at `z`. -/
@[expose]
noncomputable def GeneratingSeries.secondKind (n : ℕ) (z : ℂ) : ℂ :=
  ∑ s ∈ Finset.range n, (GeneratingSeries.secondKindCoeff n s : ℂ) * (z-1)^s

/-- The defining equation of `secondKind`. -/
theorem GeneratingSeries.secondKind_def (n : ℕ) (z : ℂ) :
    secondKind n z = ∑ s ∈ Finset.range n, (GeneratingSeries.secondKindCoeff n s : ℂ) * (z-1)^s :=
  rfl

/-- The sum defining `GeneratingSeries.secondKind n z` may be extended to `s < n + k`, since the
extra coefficients vanish. -/
theorem GeneratingSeries.secondKind_extend (n k : ℕ) (z : ℂ) :
    GeneratingSeries.secondKind n z = ∑ s ∈ Finset.range (n+k),
        (GeneratingSeries.secondKindCoeff n s : ℂ) * (z-1)^s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih, ← add_assoc, Finset.sum_range_succ,
        GeneratingSeries.secondKindCoeff_eq_zero (by omega)]; simp

/-- The polynomials `GeneratingSeries.secondKind n` satisfy the Legendre recurrence
`(n+2)W_{n+2}(z) = (2n+3) z W_{n+1}(z) - (n+1) W_n(z)`. -/
theorem GeneratingSeries.secondKind_recurrence (n : ℕ) (z : ℂ) :
    ((n:ℂ)+2) * GeneratingSeries.secondKind (n+2) z = (2*n+3) * z *
        GeneratingSeries.secondKind (n+1) z - ((n:ℂ)+1) * GeneratingSeries.secondKind n z := by
  obtain ⟨t, rfl⟩ : ∃ t, z = 1 + t := ⟨z-1, by ring⟩
  rw [GeneratingSeries.secondKind_extend (n+2) 1, GeneratingSeries.secondKind_extend (n+1) 2,
      GeneratingSeries.secondKind_extend n 3]
  simp only [add_sub_cancel_left]
  have htE : t * ∑ s ∈ Finset.range (n+1+1), (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s =
      ∑ s ∈ Finset.range (n+2), (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^(s+1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  have hE1 : ∑ s ∈ Finset.range (n+1+2), (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s =
      ∑ s ∈ Finset.range (n+1+1), (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s := by
    rw [show n+1+2 = n+1+1+1 by ring, Finset.sum_range_succ,
                                  GeneratingSeries.secondKindCoeff_eq_zero (by omega)]; simp
  rw [show (2*(n:ℂ)+3) * (1+t) * ∑ s ∈ Finset.range (n+1+2),
      (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s =
      (2*(n:ℂ)+3) * (∑ s ∈ Finset.range (n+1+2),
          (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s +
        t * ∑ s ∈ Finset.range (n+1+1), (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^s) by
            rw [hE1]; ring, htE]
  rw [show n+2+1 = n+2+1 by rfl, show n+1+2 = n+2+1 by ring, show n+3 = n+2+1 by ring,
    Finset.sum_range_succ' _ (n+2), Finset.sum_range_succ' _ (n+2), Finset.sum_range_succ' _ (n+2)]
  have key : ∀ s ∈ Finset.range (n+2),
      ((n:ℂ)+2) * ((GeneratingSeries.secondKindCoeff (n+2) (s+1) : ℂ) * t^(s+1)) =
        (2*n+3) * ((GeneratingSeries.secondKindCoeff (n+1) (s+1) : ℂ) * t^(s+1) +
            (GeneratingSeries.secondKindCoeff (n+1) s : ℂ) * t^(s+1)) -
          ((n:ℂ)+1) * ((GeneratingSeries.secondKindCoeff n (s+1) : ℂ) * t^(s+1)) := by
    intro s _
    have := congrArg (fun r : ℝ => (r : ℂ)) (GeneratingSeries.secondKindCoeff_recurrence_succ n s)
    push_cast at this
    linear_combination t^(s+1) * this
  have key0 := congrArg (fun r : ℝ => (r : ℂ)) (GeneratingSeries.secondKindCoeff_recurrence_zero n)
  push_cast at key0
  rw [mul_add ((n:ℂ)+2), Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [pow_zero, mul_one]
  linear_combination key0

/-- The explicit polynomial of DLMF 14.7.3 equals `R_n = legendreQPoly n`: `∑_{s<n} A(n,s)(H_n -
H_s)(z-1)^s = R_n(z)`. -/
theorem GeneratingSeries.secondKind_eq (n : ℕ) (z : ℂ) : GeneratingSeries.secondKind n z =
    (legendreQPoly n).eval z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [GeneratingSeries.secondKind, legendreQPoly]
    | 1, _ =>
      simp [GeneratingSeries.secondKind, legendreQPoly, GeneratingSeries.secondKindCoeff_zero_right]
    | n+2, ih =>
      have e := GeneratingSeries.secondKind_recurrence n z
      rw [ih n (by omega), ih (n+1) (by omega)] at e
      have hn : (n:ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
      rw [legendreQPoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      rw [eq_inv_mul_iff_mul_eq₀ hn, e]

/-! ### Generating functions of `W_{n-1}` and of `Q_n` (DLMF 14.7.20, 14.7.22) -/

/-- Absolute convergence of `∑ P_n(z) hⁿ` inside the circle of the two roots. -/
theorem GeneratingSeries.summable_generatingSeries (z ζ₁ ζ₂ h : ℂ) (hs : ζ₁ + ζ₂ = 2*z)
    (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖h*ζ₁‖ < 1) (h2 : ‖h*ζ₂‖ < 1) :
    Summable fun n => ‖GeneratingSeries.legendreSeq z n * h^n‖ := by
  have hs1 := GeneratingSeries.summable_binomialSeries ζ₁ h h1
  have hs2 := GeneratingSeries.summable_binomialSeries ζ₂ h h2
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).congr fun n => ?_
  congr 1
  rw [show GeneratingSeries.legendreSeq z n =
      PowerSeries.coeff n (GeneratingSeries.generatingSeries z) by
      simp [GeneratingSeries.generatingSeries],
    ← GeneratingSeries.binomialSeries_mul z ζ₁ ζ₂ hs hp, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

/-- The `n`-th term of `GeneratingSeries.primitiveSeries z` satisfies
`‖f_n hⁿ‖ ≤ ‖h‖ ‖P_{n-1}(z) h^{n-1}‖`. -/
theorem GeneratingSeries.norm_coeff_primitiveSeries_le (z h : ℂ) (n : ℕ) :
    ‖PowerSeries.coeff n (GeneratingSeries.primitiveSeries z) * h^n‖ ≤ ‖h‖ *
        ‖GeneratingSeries.legendreSeq z (n-1) * h^(n-1)‖ := by
  simp only [GeneratingSeries.primitiveSeries, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp; positivity
  · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast, pow_succ]
    have : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have h0 : 0 ≤ ‖GeneratingSeries.legendreSeq z n‖ * (‖h‖^n * ‖h‖) := by positivity
    calc ‖GeneratingSeries.legendreSeq z n‖ / ((n+1:ℕ):ℝ) * (‖h‖^n * ‖h‖) =
           (‖GeneratingSeries.legendreSeq z n‖ * (‖h‖^n * ‖h‖)) /
           ((n+1:ℕ):ℝ) := by ring
      _ ≤ ‖GeneratingSeries.legendreSeq z n‖ * (‖h‖^n * ‖h‖) := div_le_self h0 this
      _ = _ := by ring

/-- If `ζ₁ + ζ₂ = 2z`, `ζ₁ζ₂ = 1` and `‖hζ₁‖, ‖hζ₂‖ < 1`, then `∑ f_n hⁿ` for
`GeneratingSeries.primitiveSeries z` converges absolutely. -/
theorem GeneratingSeries.summable_primitiveSeries (z ζ₁ ζ₂ h : ℂ) (hs : ζ₁ + ζ₂ = 2*z)
    (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖h*ζ₁‖ < 1) (h2 : ‖h*ζ₂‖ < 1) :
    Summable fun n => ‖PowerSeries.coeff n (GeneratingSeries.primitiveSeries z) * h^n‖ := by
  have hG := GeneratingSeries.summable_generatingSeries z ζ₁ ζ₂ h hs hp h1 h2
  have hG' : Summable fun n => ‖h‖ * ‖GeneratingSeries.legendreSeq z (n-1) * h^(n-1)‖ := by
    refine Summable.mul_left _ ?_
    rw [← summable_nat_add_iff 1]
    simpa using hG
  exact hG'.of_nonneg_of_le (fun _ => norm_nonneg _)
      (GeneratingSeries.norm_coeff_primitiveSeries_le z h)

/-- Cauchy product: `∑ W_{n-1}(z) hⁿ = (∑ F_n hⁿ) (1-2zh+h²)^{-1/2}`. -/
theorem GeneratingSeries.hasSum_secondKind (z ζ₁ ζ₂ h : ℂ) (hs : ζ₁ + ζ₂ = 2*z) (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖h*ζ₁‖ < 1) (h2 : ‖h*ζ₂‖ < 1) :
    HasSum (fun n => (legendreQPoly n).eval z * h^n)
      ((∑' n, PowerSeries.coeff n (GeneratingSeries.primitiveSeries z) * h^n) *
          (1 - 2*z*h + h^2)^(-1/2:ℂ)) := by
  have hF := GeneratingSeries.summable_primitiveSeries z ζ₁ ζ₂ h hs hp h1 h2
  have hG := GeneratingSeries.summable_generatingSeries z ζ₁ ζ₂ h hs hp h1 h2
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG
  rw [(GeneratingSeries.generating z ζ₁ ζ₂ h hs hp h1 h2).tsum_eq] at hprod
  rw [hprod]
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).of_norm
  refine (hsum.hasSum).congr_fun fun n => ?_
  rw [← GeneratingSeries.product_eq z n, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; simp [GeneratingSeries.generatingSeries]; ring

/-- Derivative of the closed form `log(1+x) - log(x - t + √(1-2xt+t²))`. -/
theorem GeneratingSeries.hasDerivAt_closedForm {x t : ℝ} (hq : 0 < 1-2*x*t+t^2)
    (hl : 0 < x - t + √(1-2*x*t+t^2)) :
    HasDerivAt (fun s : ℝ => Real.log (1+x) - Real.log (x - s + √(1-2*x*s+s^2)))
      (1 / √(1-2*x*t+t^2)) t := by
  have hQ : HasDerivAt (fun s : ℝ => 1-2*x*s+s^2) (-2*x + 2*t) t := by
    have := (((hasDerivAt_id' t).const_mul (2*x)).const_sub 1).add (hasDerivAt_pow 2 t)
    convert this using 1; push_cast; ring
  have hS := hQ.sqrt hq.ne'
  have hU : HasDerivAt (fun s : ℝ => x - s + √(1-2*x*s+s^2))
      (-1 + (-2*x + 2*t) / (2 * √(1-2*x*t+t^2))) t := by
    exact ((hasDerivAt_id' t).const_sub x).add hS
  have hL := (hU.log hl.ne').const_sub (Real.log (1+x))
  refine hL.congr_deriv ?_
  have hsq : 0 < √(1-2*x*t+t^2) := Real.sqrt_pos.mpr hq
  have hsq2 := Real.sq_sqrt hq.le
  field_simp
  ring

/-- `∑ P_{n-1}(x) tⁿ / n = log(1+x) - log(x - t + √(1-2xt+t²))` for real `t` in a disc where the
binomial factors converge and the logarithm is real. -/
theorem GeneratingSeries.tsum_primitiveSeries_real {x r : ℝ} (ζ₁ ζ₂ : ℂ) (hs : ζ₁ + ζ₂ = 2*x)
    (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖(r:ℂ)*ζ₁‖ < 1) (h2 : ‖(r:ℂ)*ζ₂‖ < 1)
    (hq : ∀ t : ℝ, |t| < r → 0 < 1-2*x*t+t^2)
    (hl : ∀ t : ℝ, |t| < r → 0 < x - t + √(1-2*x*t+t^2)) {t : ℝ} (ht : |t| < r) :
    ∑' n, PowerSeries.coeff n (GeneratingSeries.primitiveSeries x) * (t:ℂ)^n =
      ((Real.log (1+x) - Real.log (x - t + √(1-2*x*t+t^2)) : ℝ) : ℂ) := by
  set c : ℕ → ℂ := fun n => PowerSeries.coeff n (GeneratingSeries.primitiveSeries x) with hc
  have hc0 : c 0 = 0 := by simp [hc, GeneratingSeries.primitiveSeries]
  have hcn : ∀ n : ℕ, c (n+1) * ((n+1:ℕ):ℂ) = GeneratingSeries.legendreSeq x n := fun n => by
    simp only [hc, GeneratingSeries.primitiveSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel]
    have : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  set S : Set ℝ := Ioo (-r) r
  have hSo : IsOpen S := isOpen_Ioo
  have hSc : IsPreconnected S := isPreconnected_Ioo
  have hmem : ∀ y ∈ S, |y| < r := fun y hy => abs_lt.mpr hy
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg t) ht
  have h0S : (0:ℝ) ∈ S := ⟨by linarith, hr0⟩
  have htS : t ∈ S := abs_lt.mp ht
  have hnorm : ∀ y : ℝ, |y| < r → ∀ ζ : ℂ, ‖(r:ℂ)*ζ‖ < 1 → ‖(y:ℂ)*ζ‖ < 1 := fun y hy ζ hζ => by
    refine lt_of_le_of_lt ?_ hζ
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs,
      abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  -- termwise derivative
  set g : ℕ → ℝ → ℂ := fun n y => c n * (y:ℂ)^n
  set g' : ℕ → ℝ → ℂ := fun n y => c n * ((n:ℂ) * (y:ℂ)^(n-1))
  have hg : ∀ n y, y ∈ S → HasDerivAt (g n) (g' n y) y := fun n y _ =>
    ((hasDerivAt_pow n (y:ℂ)).comp_ofReal).const_mul (c n)
  set u : ℕ → ℝ := fun n => ‖GeneratingSeries.legendreSeq x (n-1) * (r:ℂ)^(n-1)‖
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using GeneratingSeries.summable_generatingSeries x ζ₁ ζ₂ r hs hp h1 h2
  have hg' : ∀ n y, y ∈ S → ‖g' n y‖ ≤ u n := fun n y hy => by
    rcases n with _ | n
    · simp [g', hc0, u]
    · simp only [g', u, Nat.add_sub_cancel]
      rw [← mul_assoc, hcn, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0]
      gcongr
      exact (hmem y hy).le
  have hsum0 : Summable fun n => g n 0 := by
    refine (summable_of_ne_finset_zero (s := {0}) fun n hn => ?_)
    rcases n with _ | n
    · simp at hn
    · simp [g]
  have hD : ∀ y ∈ S, HasDerivAt (fun z => ∑' n, g n z) ((1 - 2*(x:ℂ)*y + (y:ℂ)^2)^(-1/2:ℂ)) y := by
    intro y hy
    have := hasDerivAt_tsum_of_isPreconnected hu hSo hSc hg hg' h0S hsum0 hy
    convert this using 1
    have hsg : Summable fun n => g' n y :=
      Summable.of_norm_bounded hu fun n => hg' n y hy
    rw [hsg.tsum_eq_zero_add]
    simp only [g', hc0, zero_mul, zero_add, Nat.add_sub_cancel]
    rw [← (GeneratingSeries.generating x ζ₁ ζ₂ y hs hp (hnorm y (hmem y hy) ζ₁ h1)
      (hnorm y (hmem y hy) ζ₂ h2)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← mul_assoc, hcn]
  set Φf : ℝ → ℂ := fun y => ((Real.log (1+x) - Real.log (x - y + √(1-2*x*y+y^2)) : ℝ) : ℂ)
  have hΦ : ∀ y ∈ S, HasDerivAt Φf ((1 - 2*(x:ℂ)*y + (y:ℂ)^2)^(-1/2:ℂ)) y := by
    intro y hy
    have := (GeneratingSeries.hasDerivAt_closedForm (hq y (hmem y hy))
        (hl y (hmem y hy))).ofReal_comp
    convert this using 1
    have hq0 := (hq y (hmem y hy)).le
    rw [show (1 - 2*(x:ℂ)*y + (y:ℂ)^2) = ((1-2*x*y+y^2 : ℝ) : ℂ) by push_cast; ring,
      show (-1/2:ℂ) = ((-1/2:ℝ):ℂ) by push_cast; ring, ← Complex.ofReal_cpow hq0,
      Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hq0]
    norm_num
  have heq := hSo.eqOn_of_deriv_eq hSc (f := fun z => ∑' n, g n z) (g := Φf)
    (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hΦ y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by simp only [(hD y hy).deriv, (hΦ y hy).deriv]) h0S (by
      have : (fun n => g n 0) = fun _ => 0 := funext fun n => by
        rcases n with _ | n
        · simp [g, hc0]
        · simp [g]
      simp only [this, tsum_zero, Φf]
      norm_num [show x - 0 + √1 = 1 + x by simp; ring]
      rw [add_comm x 1, sub_self])
  exact heq htS

/-- Combination of the generating functions of `P_n` and `W_{n-1}` for real `x` and `h`. -/
theorem GeneratingSeries.hasSum_legendreQ_real {x h r : ℝ} (ζ₁ ζ₂ : ℂ) (hs : ζ₁ + ζ₂ = 2*x)
    (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖(r:ℂ)*ζ₁‖ < 1) (h2 : ‖(r:ℂ)*ζ₂‖ < 1)
    (hq : ∀ t : ℝ, |t| < r → 0 < 1-2*x*t+t^2)
    (hl : ∀ t : ℝ, |t| < r → 0 < x - t + √(1-2*x*t+t^2)) (hh : |h| < r) (c : ℂ) :
    HasSum (fun n : ℕ =>
        (c * GeneratingSeries.legendreSeq x n - (legendreQPoly n).eval (x:ℂ)) * (h:ℂ)^n)
      ((c - ((Real.log (1+x) - Real.log (x - h + √(1-2*x*h+h^2)) : ℝ) : ℂ)) *
        (1-2*x*h+h^2:ℂ)^(-1/2:ℂ)) := by
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg h) hh
  have hn : ∀ ζ : ℂ, ‖(r:ℂ)*ζ‖ < 1 → ‖(h:ℂ)*ζ‖ < 1 := fun ζ hζ => by
    refine lt_of_le_of_lt ?_ hζ
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs,
      abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hP := (GeneratingSeries.generating x ζ₁ ζ₂ h hs hp (hn ζ₁ h1) (hn ζ₂ h2)).mul_left c
  have hW := GeneratingSeries.hasSum_secondKind x ζ₁ ζ₂ h hs hp (hn ζ₁ h1) (hn ζ₂ h2)
  rw [GeneratingSeries.tsum_primitiveSeries_real ζ₁ ζ₂ hs hp h1 h2 hq hl hh] at hW
  convert hP.sub hW using 1
  · funext n; ring
  · ring

end DLMF.Legendre
