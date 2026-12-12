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
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Legendre polynomials through generating series

Legendre polynomials `P_n(z)` of complex argument, their recurrence, and the formal power
series identities in `ℂ⟦X⟧` behind the generating function of DLMF 14.7.19.

## Main definitions

* `GeneratingSeries.legendreSeq`, `GeneratingSeries.generatingSeries`,
  `GeneratingSeries.primitiveSeries`: the sequence `n ↦ P_n(z)`, its generating series `∑ P_n(z) Xⁿ`
  and the primitive `∑ P_{n-1}(z) Xⁿ / n`.
* `GeneratingSeries.quadratic`, `GeneratingSeries.linear`: the power series `1 - 2zX + X²` and
  `z - X`.
* `GeneratingSeries.binomialSeries`: the formal binomial series of `(1 - ζX)^{-1/2}`.

## Main results

* `GeneratingSeries.legendreP_nat_eq_legendrePolynomialP`: the terminating hypergeometric function
  `P_n(z)` equals the Legendre polynomial for every `z ∈ ℂ`, including the cut `(-∞,-1]` of the
  continuation.
* `GeneratingSeries.generatingSeries_ode`, `GeneratingSeries.quadratic_generatingSeries_sq`:
  `(1-2zX+X²) G' = (z-X) G` and `(1-2zX+X²) G² = 1`.
* `GeneratingSeries.product_eq`: the coefficients of `F G` are the polynomials `R_n = W_{n-1}`
  (DLMF 14.7.4).
* `GeneratingSeries.binomialSeries_mul`: `G` is the product of the binomial series of
  `(1-ζ₁X)^{-1/2}` and `(1-ζ₂X)^{-1/2}` when `ζ₁+ζ₂ = 2z`, `ζ₁ζ₂ = 1`.
* `GeneratingSeries.generating`: the generating function of `P_n(z)` (DLMF 14.7.19) for complex `z`.

## Implementation notes

The polynomiality of `P_n` on all of `ℂ` is proved by showing that the continuation recursion
at `a = -n` produces a polynomial function of `z` (`GeneratingSeries.recursion_poly`) and applying
the identity principle for polynomials.

TauCeti's `mul_cpow_of_re_pos` factors principal powers when both factors have positive
real part.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric
open scoped Real Topology Nat PowerSeries
namespace DLMF.Legendre

/-- The Euler integral with `a = -m` is a polynomial function of `z` on all of `ℂ`. -/
theorem GeneratingSeries.integral_poly (m : ℕ) {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c-b).re) :
    ∃ p : Polynomial ℂ, ∀ z, regularizedGaussHypergeometricIntegral (-(m:ℂ)) b c z = p.eval z := by
  set g : ℝ → ℂ := fun t => (t:ℂ)^(b-1) * (1-(t:ℂ))^(c-b-1) with hg
  have hgI : IntervalIntegrable g volume 0 1 := betaIntegral_convergent hb hcb
  set w : ℕ → ℂ := fun i => (Gamma b * Gamma (c-b))⁻¹ *
    ((-1)^i * (m.choose i : ℂ) * ∫ t in (0:ℝ)..1, g t * (t:ℂ)^i) with hw
  refine ⟨∑ i ∈ Finset.range (m+1), Polynomial.C (w i) * Polynomial.X^i, fun z => ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hexp : ∀ t : ℝ, eulerKernel (-(m:ℂ)) b c z t =
      ∑ i ∈ Finset.range (m+1), z^i * ((-1)^i * (m.choose i : ℂ) * (g t * (t:ℂ)^i)) := by
    intro t
    simp only [eulerKernel, neg_neg, cpow_natCast, hg]
    rw [show (1:ℂ) - z*t = -(z*t) + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, mul_pow, one_pow, mul_one]; ring
  unfold regularizedGaussHypergeometricIntegral
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    refine IntervalIntegrable.const_mul ?_ _
    refine IntervalIntegrable.const_mul ?_ _
    exact hgI.mul_continuousOn (by fun_prop)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [hw]; ring

/-- With `Re b ≥ 1`, the continuation recursion at `a = -m` is a polynomial function of `z`. -/
lemma GeneratingSeries.recursion_poly (k : ℕ) : ∀ (m : ℕ) (b c : ℂ), shiftB b = 0 → shiftC b c ≤ k →
    ∃ p : Polynomial ℂ, ∀ z,
        regularizedGaussHypergeometricByShifts k (-(m:ℂ)) b c z = p.eval z := by
  induction k with
  | zero =>
    intro m b c hB hC
    obtain ⟨h1, h2⟩ := euler_region_of_shift_eq_zero hB (Nat.le_zero.mp hC)
    obtain ⟨p, hp⟩ := GeneratingSeries.integral_poly m (b := b) (c := c) (by linarith) (by linarith)
    exact ⟨p, fun z => by rw [regularizedGaussHypergeometricByShifts]; exact hp z⟩
  | succ k ih =>
    intro m b c hB hC
    by_cases hc : 0 < shiftC b c
    · have hlt := shiftC_add_one_lt hc
      obtain ⟨p1, hp1⟩ := ih m b (c+1) hB (by omega)
      rcases m with _ | m
      · refine ⟨Polynomial.C (c - 0) * p1, fun z => ?_⟩
        rw [regularizedGaussHypergeometricByShifts_succ_of_pos_c hc, hp1]; simp
      · obtain ⟨p2, hp2⟩ := ih m b (c+1) hB (by omega)
        refine ⟨Polynomial.C (c - -((m+1:ℕ):ℂ)) * p1 + Polynomial.C (-((m+1:ℕ):ℂ)) * p2,
          fun z => ?_⟩
        rw [regularizedGaussHypergeometricByShifts_succ_of_pos_c hc, hp1,
          show -((m+1:ℕ):ℂ) + 1 = -(m:ℂ) by push_cast; ring, hp2]
        simp
    · have hb : ¬ 0 < shiftB b := by omega
      have hC0 : shiftC b c = 0 := by omega
      obtain ⟨h1, h2⟩ := euler_region_of_shift_eq_zero hB hC0
      obtain ⟨p, hp⟩ := GeneratingSeries.integral_poly m (b := b) (c := c)
          (by linarith) (by linarith)
      exact ⟨p, fun z => by
          rw [regularizedGaussHypergeometricByShifts_succ_of_zero hc hb]; exact hp z⟩

/-- `P_n` is a polynomial function on all of `ℂ`. -/
theorem GeneratingSeries.legendreP_poly (n : ℕ) : ∃ q : Polynomial ℂ, ∀ z,
    legendreP n z = q.eval z := by
  have hB : shiftB ((n:ℂ)+1) = 0 := by
    unfold shiftB; rw [Nat.ceil_eq_zero]; simp
  obtain ⟨p, hp⟩ := GeneratingSeries.recursion_poly (shiftMeasure ((n:ℂ)+1) 1) n ((n:ℂ)+1) 1 hB
    (by unfold shiftMeasure; omega)
  refine ⟨p.comp (Polynomial.C (1/2) - Polynomial.C (1/2) * Polynomial.X), fun z => ?_⟩
  rw [legendreP, regularizedGaussHypergeometric, hp]
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X]
  congr 1; ring

/-- The set `{z | 1 + z ∈ slitPlane}` is infinite. -/
theorem GeneratingSeries.infinite : {z : ℂ | 1 + z ∈ slitPlane}.Infinite := by
  have hinj : Function.Injective (fun n : ℕ => ((n:ℝ):ℂ)) := fun a b h => by
    simpa using h
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  show 1 + ((n:ℝ):ℂ) ∈ slitPlane
  exact Or.inl (by simp; positivity)

/-- Two polynomial functions agreeing on `{1 + z ∈ slitPlane}` agree everywhere. -/
theorem GeneratingSeries.poly_ext {p q : Polynomial ℂ}
    (h : ∀ z : ℂ, 1 + z ∈ slitPlane → p.eval z = q.eval z)
    (z : ℂ) : p.eval z = q.eval z := by
  rw [Polynomial.eq_of_infinite_eval_eq p q (GeneratingSeries.infinite.mono fun w hw => h w hw)]

/-- The three-term recurrence for `P_n(z)` holds for every `z ∈ ℂ`. -/
theorem GeneratingSeries.legendreP_nat_recurrence (n : ℕ) (z : ℂ) :
    ((n:ℂ)+2) * legendreP ((n+2:ℕ):ℂ) z =
      (2*n+3) * z * legendreP ((n+1:ℕ):ℂ) z - ((n:ℂ)+1) * legendreP (n:ℂ) z := by
  obtain ⟨q0, h0⟩ := GeneratingSeries.legendreP_poly n
  obtain ⟨q1, h1⟩ := GeneratingSeries.legendreP_poly (n+1)
  obtain ⟨q2, h2⟩ := GeneratingSeries.legendreP_poly (n+2)
  have key := GeneratingSeries.poly_ext (p := Polynomial.C ((n:ℂ)+2) * q2)
    (q := Polynomial.C (2*(n:ℂ)+3) * Polynomial.X * q1 - Polynomial.C ((n:ℂ)+1) * q0)
    (fun w hw => by
      have e := DLMF.Legendre.legendreP_recurrence ((n:ℂ)+1) hw
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        ← h0, ← h1, ← h2]
      push_cast
      rw [show (n:ℂ)+1+1 = n+2 by ring, show (n:ℂ)+1-1 = n by ring] at e
      linear_combination e) z
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    ← h0, ← h1, ← h2] at key
  linear_combination key

/-- `P_0(z) = 1` for every `z`. -/
theorem GeneratingSeries.legendreP_zero (z : ℂ) : legendreP ((0:ℕ):ℂ) z = 1 := by
  obtain ⟨q, h⟩ := GeneratingSeries.legendreP_poly 0
  have key := GeneratingSeries.poly_ext (p := q) (q := 1) (fun w hw => by
    rw [← h, DLMF.Legendre.legendreP_nat 0 hw];
        simp [DLMF.OrthogonalPolynomials.legendrePolynomialP_zero]) z
  rw [h, key]; simp

/-- `P_1(z) = z` for every `z`. -/
theorem GeneratingSeries.legendreP_one_left (z : ℂ) : legendreP ((1:ℕ):ℂ) z = z := by
  obtain ⟨q, h⟩ := GeneratingSeries.legendreP_poly 1
  have key := GeneratingSeries.poly_ext (p := q) (q := Polynomial.X) (fun w hw => by
    rw [← h, DLMF.Legendre.legendreP_nat 1 hw];
        simp [DLMF.OrthogonalPolynomials.legendrePolynomialP_one]) z
  rw [h, key]; simp

/-- `P_n(z)` equals the Legendre polynomial for every `z ∈ ℂ` (the hypergeometric
representation terminates). -/
theorem GeneratingSeries.legendreP_nat_eq_legendrePolynomialP (n : ℕ) (z : ℂ) :
    legendreP n z = DLMF.OrthogonalPolynomials.legendrePolynomialP n z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [GeneratingSeries.legendreP_zero,
                DLMF.OrthogonalPolynomials.legendrePolynomialP_zero]
    | 1, _ => rw [GeneratingSeries.legendreP_one_left,
                DLMF.OrthogonalPolynomials.legendrePolynomialP_one]
    | n+2, ih =>
      have e1 := GeneratingSeries.legendreP_nat_recurrence n z
      have e2 := DLMF.OrthogonalPolynomials.legendrePolynomialP_recurrence n z
      rw [ih n (by omega), ih (n+1) (by omega)] at e1
      have hn : (n:ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
      exact mul_left_cancel₀ hn (e1.trans e2.symm)

/-- The quadratic `1 - 2zX + X²` as a power series. -/
@[expose]
noncomputable def GeneratingSeries.quadratic (z : ℂ) : ℂ⟦X⟧ :=
  1 - PowerSeries.C (2*z) * PowerSeries.X + PowerSeries.X^2

/-- The defining equation of `quadratic`. -/
theorem GeneratingSeries.quadratic_def (z : ℂ) :
    quadratic z = 1 - PowerSeries.C (2*z) * PowerSeries.X + PowerSeries.X^2 := rfl

/-- The linear factor `z - X` as a power series. -/
@[expose]
noncomputable def GeneratingSeries.linear (z : ℂ) : ℂ⟦X⟧ := PowerSeries.C z - PowerSeries.X

/-- The defining equation of `linear`. -/
theorem GeneratingSeries.linear_def (z : ℂ) :
    linear z = PowerSeries.C z - PowerSeries.X := rfl

/-- Multiplication by `GeneratingSeries.quadratic z = 1 - 2zX + X²` expands as `S - 2z·X S + X·X S`.
-/
theorem GeneratingSeries.quadratic_eq (z : ℂ) (S : ℂ⟦X⟧) : GeneratingSeries.quadratic z * S =
    S - PowerSeries.C (2*z) * (PowerSeries.X * S) + PowerSeries.X * (PowerSeries.X * S) := by
  unfold GeneratingSeries.quadratic; ring

/-- The constant coefficient of `(1 - 2zX + X²) S` equals that of `S`. -/
theorem GeneratingSeries.coeff_quadratic_zero (z : ℂ) (S : ℂ⟦X⟧) :
    PowerSeries.coeff 0 (GeneratingSeries.quadratic z * S) = PowerSeries.coeff 0 S := by
  rw [GeneratingSeries.quadratic_eq]; simp

/-- The coefficient of `X` in `(1 - 2zX + X²) S` is `s₁ - 2z s₀`. -/
theorem GeneratingSeries.coeff_quadratic_one (z : ℂ) (S : ℂ⟦X⟧) :
    PowerSeries.coeff 1 (GeneratingSeries.quadratic z * S) = PowerSeries.coeff 1 S -
        2*z*PowerSeries.coeff 0 S := by
  rw [GeneratingSeries.quadratic_eq, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul]
  simp

/-- The coefficient of `X^(n+2)` in `(1 - 2zX + X²) S` is `s_{n+2} - 2z s_{n+1} + s_n`. -/
theorem GeneratingSeries.coeff_quadratic_add_two (z : ℂ) (S : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n+2) (GeneratingSeries.quadratic z * S) = PowerSeries.coeff (n+2) S -
      2*z*PowerSeries.coeff (n+1) S + PowerSeries.coeff n S := by
  rw [GeneratingSeries.quadratic_eq, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of `(z - X) S` is `z s₀`. -/
theorem GeneratingSeries.coeff_linear_zero (z : ℂ) (S : ℂ⟦X⟧) :
    PowerSeries.coeff 0 (GeneratingSeries.linear z * S) = z * PowerSeries.coeff 0 S := by
  unfold GeneratingSeries.linear; rw [sub_mul, map_sub, PowerSeries.coeff_C_mul]; simp

/-- The coefficient of `X^(n+1)` in `(z - X) S` is `z s_{n+1} - s_n`. -/
theorem GeneratingSeries.coeff_linear_succ (z : ℂ) (S : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n+1) (GeneratingSeries.linear z * S) = z * PowerSeries.coeff (n+1) S -
      PowerSeries.coeff n S := by
  unfold GeneratingSeries.linear;
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- The sequence `n ↦ P_n(z)`. -/
@[expose]
noncomputable def GeneratingSeries.legendreSeq (z : ℂ) (n : ℕ) : ℂ := legendreP (n:ℂ) z

/-- The defining equation of `legendreSeq`. -/
theorem GeneratingSeries.legendreSeq_def (z : ℂ) (n : ℕ) :
    legendreSeq z n = legendreP (n:ℂ) z := rfl

/-- `P_0(z) = 1`. -/
theorem GeneratingSeries.legendreSeq_zero (z : ℂ) : GeneratingSeries.legendreSeq z 0 = 1 :=
    GeneratingSeries.legendreP_zero z
/-- `P_1(z) = z`. -/
theorem GeneratingSeries.legendreSeq_one (z : ℂ) : GeneratingSeries.legendreSeq z 1 = z :=
    GeneratingSeries.legendreP_one_left z
/-- Bonnet's recurrence `(n+2) P_{n+2}(z) = (2n+3) z P_{n+1}(z) - (n+1) P_n(z)`. -/
theorem GeneratingSeries.legendreSeq_recurrence (z : ℂ) (n : ℕ) :
    ((n:ℂ)+2) * GeneratingSeries.legendreSeq z (n+2) = (2*n+3) * z *
        GeneratingSeries.legendreSeq z (n+1) - ((n:ℂ)+1) * GeneratingSeries.legendreSeq z n :=
  GeneratingSeries.legendreP_nat_recurrence n z

/-- The generating series `∑ P_n(z) Xⁿ`. -/
@[expose]
noncomputable def GeneratingSeries.generatingSeries (z : ℂ) : ℂ⟦X⟧ :=
    PowerSeries.mk (GeneratingSeries.legendreSeq z)

/-- The defining equation of `generatingSeries`. -/
theorem GeneratingSeries.generatingSeries_def (z : ℂ) :
    generatingSeries z = PowerSeries.mk (GeneratingSeries.legendreSeq z) := rfl

/-- Its primitive `∑ P_{n-1}(z) Xⁿ / n`. -/
@[expose]
noncomputable def GeneratingSeries.primitiveSeries (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else GeneratingSeries.legendreSeq z (n-1) / n

/-- The defining equation of `primitiveSeries`. -/
theorem GeneratingSeries.primitiveSeries_def (z : ℂ) :
    primitiveSeries z =
      PowerSeries.mk fun n => if n = 0 then 0 else GeneratingSeries.legendreSeq z (n-1) / n := rfl

/-- The `k`-th coefficient of the formal derivative of `∑ P_n(z) Xⁿ` is `(k+1) P_{k+1}(z)`. -/
theorem GeneratingSeries.coeff_derivative_generatingSeries (z : ℂ) (k : ℕ) :
    PowerSeries.coeff k (d⁄dX (GeneratingSeries.generatingSeries z)) =
        GeneratingSeries.legendreSeq z (k+1) * (k+1) := by
  rw [PowerSeries.coeff_derivative, GeneratingSeries.generatingSeries, PowerSeries.coeff_mk]

/-- `(1 - 2zX + X²) G' = (z - X) G`. -/
theorem GeneratingSeries.generatingSeries_ode (z : ℂ) : GeneratingSeries.quadratic z *
    d⁄dX (GeneratingSeries.generatingSeries z) = GeneratingSeries.linear z *
    GeneratingSeries.generatingSeries z := by
  ext n
  rcases n with _ | _ | n
  · rw [GeneratingSeries.coeff_quadratic_zero, GeneratingSeries.coeff_linear_zero,
        GeneratingSeries.coeff_derivative_generatingSeries]
    simp only [GeneratingSeries.generatingSeries, PowerSeries.coeff_mk, zero_add,
        GeneratingSeries.legendreSeq_one, GeneratingSeries.legendreSeq_zero]; ring
  · rw [GeneratingSeries.coeff_quadratic_one, GeneratingSeries.coeff_linear_succ,
        GeneratingSeries.coeff_derivative_generatingSeries,
        GeneratingSeries.coeff_derivative_generatingSeries]
    simp only [GeneratingSeries.generatingSeries, PowerSeries.coeff_mk]
    have e := GeneratingSeries.legendreSeq_recurrence z 0
    simp only [GeneratingSeries.legendreSeq_one, GeneratingSeries.legendreSeq_zero, zero_add] at e ⊢
    push_cast at e ⊢
    linear_combination e
  · rw [GeneratingSeries.coeff_quadratic_add_two, GeneratingSeries.coeff_linear_succ,
        GeneratingSeries.coeff_derivative_generatingSeries,
        GeneratingSeries.coeff_derivative_generatingSeries,
      GeneratingSeries.coeff_derivative_generatingSeries]
    simp only [GeneratingSeries.generatingSeries, PowerSeries.coeff_mk]
    have e := GeneratingSeries.legendreSeq_recurrence z (n+1)
    push_cast at e ⊢
    linear_combination e

/-- The formal derivative of `1 - 2zX + X²` is `-2z + 2X`. -/
theorem GeneratingSeries.derivative_quadratic (z : ℂ) : d⁄dX (GeneratingSeries.quadratic z) =
    -PowerSeries.C (2*z) + 2 * PowerSeries.X := by
  unfold GeneratingSeries.quadratic
  rw [map_add, map_sub, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_C,
    PowerSeries.derivative_X, PowerSeries.derivative_one]
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub]
  push_cast; ring_nf

/-- `(1 - 2zX + X²) G² = 1`. -/
theorem GeneratingSeries.quadratic_generatingSeries_sq (z : ℂ) : GeneratingSeries.quadratic z *
    GeneratingSeries.generatingSeries z ^ 2 = 1 := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_one,
        GeneratingSeries.derivative_quadratic]
    simp only [smul_eq_mul]
    have h := GeneratingSeries.generatingSeries_ode z
    have : GeneratingSeries.quadratic z *
        (((2:ℕ):ℂ⟦X⟧) * GeneratingSeries.generatingSeries z ^ (2-1) *
        d⁄dX (GeneratingSeries.generatingSeries z)) =
        2 * GeneratingSeries.generatingSeries z *
            (GeneratingSeries.linear z * GeneratingSeries.generatingSeries z) := by
      rw [← h]; push_cast; ring
    rw [this]; unfold GeneratingSeries.linear; simp only [map_mul, map_ofNat]; ring
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      GeneratingSeries.coeff_quadratic_zero, pow_two, PowerSeries.coeff_mul]
    simp [GeneratingSeries.generatingSeries, GeneratingSeries.legendreSeq_zero]

/-- The formal derivative of `GeneratingSeries.primitiveSeries z = ∑ P_{n-1}(z) Xⁿ/n` is the
generating series `GeneratingSeries.generatingSeries z = ∑ P_n(z) Xⁿ`. -/
theorem GeneratingSeries.derivative_primitiveSeries (z : ℂ) : d⁄dX
    (GeneratingSeries.primitiveSeries z) = GeneratingSeries.generatingSeries z := by
  ext k
  rw [PowerSeries.coeff_derivative, GeneratingSeries.primitiveSeries, PowerSeries.coeff_mk,
      GeneratingSeries.generatingSeries, PowerSeries.coeff_mk]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have : ((k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast at this ⊢
  field_simp

/-- `(1 - 2zX + X²) (FG)' = 1 + (z - X) FG`. -/
theorem GeneratingSeries.product_ode (z : ℂ) : GeneratingSeries.quadratic z *
    d⁄dX (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) =
    1 + GeneratingSeries.linear z *
        (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) := by
  rw [Derivation.leibniz, GeneratingSeries.derivative_primitiveSeries]
  simp only [smul_eq_mul]
  rw [← GeneratingSeries.quadratic_generatingSeries_sq z, mul_add,
      show GeneratingSeries.quadratic z *
      (GeneratingSeries.primitiveSeries z * d⁄dX (GeneratingSeries.generatingSeries z)) =
    GeneratingSeries.primitiveSeries z *
        (GeneratingSeries.quadratic z * d⁄dX (GeneratingSeries.generatingSeries z)) by
        ring, GeneratingSeries.generatingSeries_ode]
  ring

/-- The coefficients of `F G` are the convolution sums of DLMF 14.7.4. -/
theorem GeneratingSeries.coeff_product (z : ℂ) (n : ℕ) : PowerSeries.coeff n
    (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) =
    ∑ j ∈ Finset.range n, GeneratingSeries.legendreSeq z j *
        GeneratingSeries.legendreSeq z (n-j-1) / (j+1:ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [GeneratingSeries.primitiveSeries, GeneratingSeries.generatingSeries,
      PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero,
    Nat.add_one_ne_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show n - (j+1) = n - j - 1 by omega]
  push_cast; ring

/-- The convolution sums satisfy the recurrence of the polynomials `W_{n-1}`. -/
theorem GeneratingSeries.product_recurrence (z : ℂ) (n : ℕ) :
    ((n:ℂ)+2) * PowerSeries.coeff (n+2)
        (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) =
      (2*n+3) * z * PowerSeries.coeff (n+1)
          (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) -
        ((n:ℂ)+1) * PowerSeries.coeff n
            (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) := by
  have h := congrArg (PowerSeries.coeff (n+1)) (GeneratingSeries.product_ode z)
  set U := GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z
  rcases n with _ | n
  · rw [GeneratingSeries.coeff_quadratic_one, map_add, GeneratingSeries.coeff_linear_succ,
        PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative] at h
    simp only [PowerSeries.coeff_one] at h
    push_cast at h ⊢
    linear_combination h
  · rw [GeneratingSeries.coeff_quadratic_add_two, map_add, GeneratingSeries.coeff_linear_succ,
        PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
    simp only [PowerSeries.coeff_one] at h
    push_cast at h ⊢
    linear_combination h

/-- The constant coefficient of
`GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z` is `0`. -/
theorem GeneratingSeries.product_zero (z : ℂ) : PowerSeries.coeff 0
    (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) = 0 := by
  rw [GeneratingSeries.coeff_product]; simp

/-- The coefficient of `X` in
`GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z` is `1`. -/
theorem GeneratingSeries.product_one (z : ℂ) : PowerSeries.coeff 1
    (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) = 1 := by
  rw [GeneratingSeries.coeff_product]; simp [GeneratingSeries.legendreSeq_zero]

/-- The `n`-th coefficient of
`GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z` equals
`R_n(z) = (legendreQPoly n).eval z`, the polynomial with `Q_n = P_n Q_0 - R_n`. -/
theorem GeneratingSeries.product_eq (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (GeneratingSeries.primitiveSeries z * GeneratingSeries.generatingSeries z) =
        (legendreQPoly n).eval z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [GeneratingSeries.product_zero]; simp [legendreQPoly]
    | 1, _ => rw [GeneratingSeries.product_one]; simp [legendreQPoly]
    | n+2, ih =>
      have e := GeneratingSeries.product_recurrence z n
      rw [ih n (by omega), ih (n+1) (by omega)] at e
      have hn : (n:ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
      rw [legendreQPoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      rw [eq_inv_mul_iff_mul_eq₀ hn, e]

/-- The formal binomial series of `(1 - ζX)^{-1/2}`. -/
@[expose]
noncomputable def GeneratingSeries.binomialSeries (ζ : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => pochhammer (1/2) j * ζ^j / (j.factorial : ℂ)

/-- The binomial series `B = GeneratingSeries.binomialSeries ζ` of `(1 - ζX)^{-1/2}` satisfies
`(1 - ζX) B' = (ζ/2) B`. -/
theorem GeneratingSeries.binomialSeries_ode (ζ : ℂ) :
    (1 - PowerSeries.C ζ * PowerSeries.X) * d⁄dX (GeneratingSeries.binomialSeries ζ) =
        PowerSeries.C (ζ/2) * GeneratingSeries.binomialSeries ζ := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  rcases n with _ | n
  · simp [GeneratingSeries.binomialSeries, PowerSeries.coeff_mk, pochhammer_succ,
        pochhammer_zero]; ring
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [GeneratingSeries.binomialSeries, PowerSeries.coeff_mk]
    rw [pochhammer_succ (1/2) (n+1), pochhammer_succ (1/2) n, Nat.factorial_succ (n+1),
        Nat.factorial_succ n]
    have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2 : (n:ℂ) + 1 + 1 ≠ 0 := by
      have : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this; exact this
    have h3 : (n:ℂ) + 1 ≠ 0 := by
      have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this; exact this
    push_cast
    field_simp
    ring

/-- `(1 - ζX) B(ζ)² = 1`. -/
theorem GeneratingSeries.binomialSeries_sq (ζ : ℂ) : (1 - PowerSeries.C ζ * PowerSeries.X) *
    GeneratingSeries.binomialSeries ζ ^ 2 = 1 := by
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_one, map_sub,
      Derivation.leibniz, PowerSeries.derivative_one, PowerSeries.derivative_C,
          PowerSeries.derivative_X]
    simp only [smul_eq_mul]
    have h := GeneratingSeries.binomialSeries_ode ζ
    have : (1 - PowerSeries.C ζ * PowerSeries.X) *
        (((2:ℕ):ℂ⟦X⟧) * GeneratingSeries.binomialSeries ζ ^ (2-1) *
        d⁄dX (GeneratingSeries.binomialSeries ζ)) = 2 * GeneratingSeries.binomialSeries ζ *
            (PowerSeries.C (ζ/2) * GeneratingSeries.binomialSeries ζ) := by
      rw [← h]; push_cast; ring
    rw [this, show PowerSeries.C (ζ/2) = PowerSeries.C ζ * PowerSeries.C (1/2) by
      rw [← map_mul]; ring_nf]
    have h2 : (2:ℂ⟦X⟧) * PowerSeries.C (1/2) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    linear_combination (PowerSeries.C ζ * GeneratingSeries.binomialSeries ζ ^ 2) * h2
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      pow_two, PowerSeries.coeff_mul]
    simp [GeneratingSeries.binomialSeries, pochhammer_zero]

/-- Square roots of a power series with the same nonzero constant term coincide. -/
theorem GeneratingSeries.sq_inj {A B : ℂ⟦X⟧} (h : A^2 = B^2)
    (h0 : PowerSeries.constantCoeff A = PowerSeries.constantCoeff B)
    (h1 : PowerSeries.constantCoeff A ≠ 0) : A = B := by
  have hfac : (A - B) * (A + B) = 0 := by linear_combination h
  have hne : A + B ≠ 0 := by
    intro hab
    have := congrArg PowerSeries.constantCoeff hab
    rw [map_add, ← h0, map_zero] at this
    exact h1 (by linear_combination this/2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

/-- `B(ζ₁) B(ζ₂) = ∑ P_n(z) Xⁿ` when `ζ₁ + ζ₂ = 2z` and `ζ₁ ζ₂ = 1`. -/
theorem GeneratingSeries.binomialSeries_mul (z ζ₁ ζ₂ : ℂ) (hs : ζ₁ + ζ₂ = 2*z) (hp : ζ₁ * ζ₂ = 1) :
    GeneratingSeries.binomialSeries ζ₁ * GeneratingSeries.binomialSeries ζ₂ =
        GeneratingSeries.generatingSeries z := by
  have hQ : GeneratingSeries.quadratic z = (1 - PowerSeries.C ζ₁ * PowerSeries.X) *
      (1 - PowerSeries.C ζ₂ * PowerSeries.X) := by
    unfold GeneratingSeries.quadratic
    rw [show (2:ℂ)*z = ζ₁ + ζ₂ by rw [hs], map_add]
    have : PowerSeries.C ζ₁ * PowerSeries.C ζ₂ = (1:ℂ⟦X⟧) := by rw [← map_mul, hp, map_one]
    linear_combination -(PowerSeries.X^2 : ℂ⟦X⟧) * this
  have hQ0 : GeneratingSeries.quadratic z ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    simp [GeneratingSeries.quadratic] at this
  refine GeneratingSeries.sq_inj ?_ ?_ ?_
  · refine mul_left_cancel₀ hQ0 ?_
    rw [GeneratingSeries.quadratic_generatingSeries_sq, hQ]
    linear_combination (GeneratingSeries.binomialSeries_sq ζ₂) *
        ((1 - PowerSeries.C ζ₁ * PowerSeries.X) * GeneratingSeries.binomialSeries ζ₁ ^ 2) +
      GeneratingSeries.binomialSeries_sq ζ₁
  · rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [GeneratingSeries.binomialSeries, GeneratingSeries.generatingSeries, pochhammer_zero,
        GeneratingSeries.legendreSeq_zero]
  · rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [GeneratingSeries.binomialSeries, pochhammer_zero]

/-- `‖(1/2)_n‖ ≤ n!`. -/
theorem GeneratingSeries.norm_pochhammer_le (n : ℕ) : ‖pochhammer (1/2:ℂ) n‖ ≤ n.factorial := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul]
    have h : ‖(1/2:ℂ) + n‖ ≤ n + 1 := by
      calc ‖(1/2:ℂ) + n‖ ≤ ‖(1/2:ℂ)‖ + ‖(n:ℂ)‖ := norm_add_le _ _
        _ ≤ n + 1 := by simp; linarith
    calc ‖pochhammer (1/2:ℂ) n‖ * ‖(1/2:ℂ) + n‖ ≤ n.factorial * (n + 1) :=
          mul_le_mul ih h (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

/-- The `j`-th term of the binomial series satisfies `‖b_j h^j‖ ≤ ‖hζ‖^j`. -/
theorem GeneratingSeries.norm_coeff_binomialSeries_le (ζ h : ℂ) (j : ℕ) :
    ‖PowerSeries.coeff j (GeneratingSeries.binomialSeries ζ) * h^j‖ ≤ ‖h*ζ‖^j := by
  simp only [GeneratingSeries.binomialSeries, PowerSeries.coeff_mk]
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, norm_mul, mul_pow]
  calc ‖pochhammer (1/2:ℂ) j‖ * ‖ζ‖^j / j.factorial * ‖h‖^j ≤ j.factorial * ‖ζ‖^j /
         j.factorial * ‖h‖^j := by
        gcongr; exact GeneratingSeries.norm_pochhammer_le j
    _ = ‖h‖^j * ‖ζ‖^j := by field_simp

/-- For `‖hζ‖ < 1`, the binomial series `∑ b_j h^j` of `GeneratingSeries.binomialSeries ζ` converges
absolutely. -/
theorem GeneratingSeries.summable_binomialSeries (ζ h : ℂ) (hl : ‖h*ζ‖ < 1) :
    Summable fun j => ‖PowerSeries.coeff j (GeneratingSeries.binomialSeries ζ) * h^j‖ :=
  (summable_geometric_of_lt_one (norm_nonneg _) hl).of_nonneg_of_le (fun _ => norm_nonneg _)
    (GeneratingSeries.norm_coeff_binomialSeries_le ζ h)

/-- For `‖hζ‖ < 1`, the binomial series `∑ b_j h^j` of `GeneratingSeries.binomialSeries ζ` sums to
`(1 - hζ)^{-1/2}` (principal branch). -/
theorem GeneratingSeries.hasSum_binomialSeries (ζ h : ℂ) (hl : ‖h*ζ‖ < 1) :
    HasSum (fun j => PowerSeries.coeff j (GeneratingSeries.binomialSeries ζ) * h^j)
        ((1 - h*ζ)^(-1/2:ℂ)) := by
  have ht : ‖-(h*ζ)‖ < 1 := by rwa [norm_neg]
  have e := hasSum_one_add_cpow (-1/2:ℂ) ht
  rw [show (1:ℂ) + -(h*ζ) = 1 - h*ζ by ring, show -(-1/2:ℂ) = 1/2 by ring] at e
  refine e.congr_fun fun j => ?_
  simp only [GeneratingSeries.binomialSeries, PowerSeries.coeff_mk, neg_neg]
  ring

/-- Generating function of `P_n(z)` in the product form. -/
theorem GeneratingSeries.generating (z ζ₁ ζ₂ h : ℂ) (hs : ζ₁ + ζ₂ = 2*z) (hp : ζ₁ * ζ₂ = 1)
    (h1 : ‖h*ζ₁‖ < 1) (h2 : ‖h*ζ₂‖ < 1) :
    HasSum (fun n => GeneratingSeries.legendreSeq z n * h^n) ((1 - 2*z*h + h^2)^(-1/2:ℂ)) := by
  have hB1 := GeneratingSeries.hasSum_binomialSeries ζ₁ h h1
  have hB2 := GeneratingSeries.hasSum_binomialSeries ζ₂ h h2
  have hs1 := GeneratingSeries.summable_binomialSeries ζ₁ h h1
  have hs2 := GeneratingSeries.summable_binomialSeries ζ₂ h h2
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
  rw [hB1.tsum_eq, hB2.tsum_eq] at hprod
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
  have hre : ∀ ζ : ℂ, ‖h*ζ‖ < 1 → 0 < (1 - h*ζ).re := fun ζ hl => by
    have := Complex.re_le_norm (h*ζ)
    simp only [sub_re, one_re]; linarith
  rw [show (1:ℂ) - 2*z*h + h^2 = (1 - h*ζ₁) * (1 - h*ζ₂) by
      rw [show 2*z = ζ₁ + ζ₂ from hs.symm]; linear_combination -h^2 * hp,
    TauCeti.mul_cpow_of_re_pos (hre ζ₁ h1) (hre ζ₂ h2), hprod]
  refine (hsum.hasSum).congr_fun fun n => ?_
  rw [show GeneratingSeries.legendreSeq z n =
      PowerSeries.coeff n (GeneratingSeries.generatingSeries z) by
      simp [GeneratingSeries.generatingSeries],
    ← GeneratingSeries.binomialSeries_mul z ζ₁ ζ₂ hs hp, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

/-- The two roots `z ± √(z²-1)` of `ζ² - 2zζ + 1`, with the exterior square root. -/
theorem GeneratingSeries.roots {z : ℂ} (hz : z-1 ∈ slitPlane) :
    let s := exp ((log (z-1)+log (z+1))/2)
    (z + s) + (z - s) = 2*z ∧ (z + s) * (z - s) = 1 := by
  intro s
  have hm0 := slitPlane_ne_zero hz
  have hp0 := slitPlane_ne_zero (one_add_mem_slitPlane_of_sub_one hz)
  have hp0' : z + 1 ≠ 0 := by rwa [add_comm]
  have hs2 : s^2 = (z-1)*(z+1) := by
    simp only [s]
    rw [← Complex.exp_nat_mul, show ((2:ℕ):ℂ) * ((log (z-1)+log (z+1))/2) = log (z-1) + log (z+1) by
      push_cast; ring, Complex.exp_add, Complex.exp_log hm0, Complex.exp_log hp0']
  constructor
  · ring
  · linear_combination -hs2

end DLMF.Legendre
