/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Series.SigmaCoefficients
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import DLMFMathlib.RingTheory.PowerSeries.Convolution
import Mathlib.Tactic.Algebra.Basic

/-!
# Formal differential equations for the Weierstrass sigma function

Put `t = z²`, `x = g₂/2` and `y = 2g₃`. The polynomial coefficients
of `z²℘` and `zζ` satisfy the scaled Weierstrass differential equations.
Their parameter derivatives are computed with the derivation
`9y ∂x + 16x² ∂y`. This yields the formal heat equation for `σ(z)/z`.

The factorial-normalized DLMF coefficients obey that same equation, whose
positive-degree coefficients are determined by the two preceding degrees.
The resulting formal identity uses only algebra over the rational polynomial ring.
-/

public noncomputable section

open Finset PowerSeries

namespace DLMF.Weierstrass.SigmaPowerSeries

/-- The polynomial ring in the two scaled lattice invariants. -/
abbrev Coefficient := MvPolynomial (Fin 2) ℚ
/-- Formal series in the square of the argument with polynomial invariant coefficients. -/
abbrev Series := PowerSeries Coefficient
local notation "x" => (MvPolynomial.X (0 : Fin 2) : Coefficient)
local notation "y" => (MvPolynomial.X (1 : Fin 2) : Coefficient)
local notation "t" => (PowerSeries.X : Series)
local notation "X₁" => (PowerSeries.C x : Series)
local notation "X₂" => (PowerSeries.C y : Series)
local notation "rat" => algebraMap ℚ Coefficient

/-- Invariant derivation with components 9y and 16x². -/
private def parameterDerivation : Derivation ℚ Coefficient Coefficient :=
  (9 * y : Coefficient) • MvPolynomial.pderiv 0 +
    (16 * x ^ 2 : Coefficient) • MvPolynomial.pderiv 1

/-- Derivative of x is 9y. -/
@[simp] private theorem parameterDerivation_x : parameterDerivation x = 9 * y := by
  simp [parameterDerivation, smul_eq_mul, MvPolynomial.pderiv_X]

/-- Derivative of y is 16x². -/
@[simp] private theorem parameterDerivation_y : parameterDerivation y = 16 * x ^ 2 := by
  simp [parameterDerivation, smul_eq_mul, MvPolynomial.pderiv_X]

/-- Extend coefficient derivations termwise. -/
private def liftDerivation (d : Derivation ℚ Coefficient Coefficient) : Derivation ℚ Series
  Series where
  toLinearMap :=
    { toFun := fun f => PowerSeries.mk fun n => d (coeff n f)
      map_add' := fun f g => by
        apply PowerSeries.ext
        intro n
        simp only [coeff_mk, map_add]
      map_smul' := fun r f => by
        apply PowerSeries.ext
        intro n
        simp only [coeff_mk, coeff_smul, RingHom.id_apply]
        exact (d : Coefficient →ₗ[ℚ] Coefficient).map_smul r _
    }
  map_one_eq_zero' := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  leibniz' f g := by
    apply PowerSeries.ext
    intro n
    change coeff n (PowerSeries.mk (fun k => d (coeff k (f * g)))) =
      coeff n (f • PowerSeries.mk (fun k => d (coeff k g)) +
        g • PowerSeries.mk (fun k => d (coeff k f)))
    simp only [smul_eq_mul, map_add, coeff_mk, coeff_mul]
    rw [map_sum]
    simp_rw [d.leibniz, smul_eq_mul, sum_add_distrib]
    congr 1
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p => coeff p.1 g * d (coeff p.2 f))

/-- Invariant variation on series. -/
private def delta := liftDerivation parameterDerivation

/-- Each coefficient varies by the invariant derivation. -/
private theorem coeff_delta (f : Series) (n : ℕ) :
    coeff n (delta f) = parameterDerivation (coeff n f) := by
  change coeff n (PowerSeries.mk fun k => parameterDerivation (coeff k f)) = _
  rw [coeff_mk]

/-- The Euler derivation for the squared argument, `2t · d/dt`. -/
@[expose] def euler : Derivation Coefficient Series Series :=
  (2 * t : Series) • PowerSeries.derivative

/-- The Euler derivation multiplies each coefficient by twice its index. -/
theorem coeff_euler (f : Series) (n : ℕ) :
    coeff n (euler f) = 2 * n * coeff n f := by
  change coeff n ((2 * t) * derivative f) = _
  rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul]
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; ring

/-- Euler product rule. -/
private theorem euler_mul (f g : Series) : euler (f * g) = euler f * g + f * euler g := by
  rw [euler.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

/-- Product rule for invariant variation. -/
private theorem delta_mul (f g : Series) : delta (f * g) = delta f * g + f * delta g := by
  rw [delta.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

/-- Euler power rule. -/
private theorem euler_pow (f : Series) (k : ℕ) :
    euler (f ^ k) = k * f ^ (k - 1) * euler f := by
  simp [smul_eq_mul, mul_assoc]

/-- Power rule for invariant variation. -/
private theorem delta_pow (f : Series) (k : ℕ) :
    delta (f ^ k) = k * f ^ (k - 1) * delta f := by
  simp [smul_eq_mul, mul_assoc]

/-- Euler differentiation kills constants. -/
@[simp] private theorem euler_C (c : Coefficient) : euler (C c) = 0 := by
  simpa using euler.map_algebraMap c

/-- Variation of constant series. -/
@[simp] private theorem delta_C (c : Coefficient) : delta (C c) = C (parameterDerivation c) := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coeff_delta, coeff_C]

/-- Series variable independent of the invariants. -/
@[simp] private theorem delta_X : delta t = 0 := by
  apply PowerSeries.ext
  intro n
  simp [coeff_delta, coeff_X, apply_ite]

/-- Series variable of Euler weight two. -/
@[simp] private theorem euler_X : euler t = 2 * t := by
  simp [euler, smul_eq_mul]

/-- Euler differentiation respects natural multiples. -/
private theorem euler_map_nat_mul (k : ℕ) (f : Series) :
    euler ((k : Series) * f) = k * euler f := by
  rw [euler_mul, euler.map_natCast, zero_mul, zero_add]

/-- Invariant variation respects natural multiples. -/
private theorem delta_map_nat_mul (k : ℕ) (f : Series) :
    delta ((k : Series) * f) = k * delta f := by
  rw [delta_mul, delta.map_natCast, zero_mul, zero_add]

/-- Euler differentiation commutes with invariant variation. -/
private theorem euler_delta (f : Series) : euler (delta f) = delta (euler f) := by
  apply PowerSeries.ext
  intro n
  have h : parameterDerivation (2 : Coefficient) = 0 := parameterDerivation.map_natCast 2
  simp [coeff_delta, coeff_euler, parameterDerivation.leibniz, smul_eq_mul, h]

/-- Euler operator shifted by a natural weight. -/
private def shiftEuler (k : ℕ) (f : Series) : Series := euler f - k * f

/-- Degree n has shifted weight 2n − k. -/
@[simp] private theorem coeff_shiftEuler (k n : ℕ) (f : Series) :
    coeff n (shiftEuler k f) = (2 * n - k) * coeff n f := by
  rw [shiftEuler, map_sub, coeff_euler, ← map_natCast C k, coeff_C_mul]
  ring

/-- Shifted Euler differentiation preserves differences. -/
private theorem shiftEuler_sub (k : ℕ) (f g : Series) :
    shiftEuler k (f - g) = shiftEuler k f - shiftEuler k g := by
  simp only [shiftEuler, map_sub]
  ring

/-- Invariant variation commutes with Euler shifts. -/
private theorem delta_shiftEuler (k : ℕ) (f : Series) :
    delta (shiftEuler k f) = shiftEuler k (delta f) := by
  rw [shiftEuler, map_sub, ← euler_delta, delta_map_nat_mul, shiftEuler]

/-- Multiplication by t raises Euler weight by two. -/
private theorem shiftEuler_X_mul (k : ℕ) (f : Series) :
    shiftEuler (k + 2) (t * f) = t * shiftEuler k f := by
  simp only [shiftEuler, euler_mul, euler_X, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The universal coefficients of the regularized Weierstrass ℘. -/
@[expose] def ellipticPCoeff (n : ℕ) : Coefficient :=
  if n = 0 then 1 else if n = 1 then 0 else if n = 2 then rat (1 / 10) * x
  else if n = 3 then rat (1 / 56) * y else
    rat (3 / ((2 * n + 1) * (n - 3))) *
      ∑ i ∈ (Icc 2 (n - 2)).attach, ellipticPCoeff i.1 * ellipticPCoeff (n - i.1)
termination_by n
decreasing_by all_goals
  have hi := Finset.mem_Icc.mp i.property
  omega

/-- Normalized ℘ starts at one. -/
@[simp] private theorem ellipticPCoeff_zero : ellipticPCoeff 0 = 1 := by rw [ellipticPCoeff]; simp
/-- Normalized ℘ has zero linear term. -/
@[simp] private theorem ellipticPCoeff_one : ellipticPCoeff 1 = 0 := by rw [ellipticPCoeff]; simp
/-- The degree-two coefficient of the universal regularized ℘. -/
@[simp] theorem ellipticPCoeff_two : ellipticPCoeff 2 = rat (1 / 10) * x := by
  rw [ellipticPCoeff]; simp
/-- The degree-three coefficient of the universal regularized ℘. -/
@[simp] theorem ellipticPCoeff_three : ellipticPCoeff 3 = rat (1 / 56) * y := by
  rw [ellipticPCoeff]; simp

/-- The Laurent recursion over the polynomial ring in the invariants. -/
theorem ellipticPCoeff_recursion {n : ℕ} (hn : 4 ≤ n) :
    ellipticPCoeff n = rat (3 / ((2 * n + 1) * (n - 3))) *
      ∑ i ∈ Icc 2 (n - 2), ellipticPCoeff i * ellipticPCoeff (n - i) := by
  conv_lhs => rw [ellipticPCoeff]
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, ↓reduceIte]
  rw [Finset.sum_attach _ (fun i => ellipticPCoeff i * ellipticPCoeff (n - i))]

/-- Formal normalized Weierstrass ℘ series. -/
private def ellipticP : Series := PowerSeries.mk ellipticPCoeff
local notation "U" => ellipticP

/-- Coefficients of normalized ℘. -/
@[simp] private theorem coeff_ellipticP (n : ℕ) : coeff n U = ellipticPCoeff n :=
  coeff_mk _ _

/-- Normalized derivative of ℘ via Euler shift two. -/
private def ellipticPDerivative : Series := shiftEuler 2 U
local notation "R" => ellipticPDerivative

/-- Derivative coefficients weighted by 2n − 2. -/
private theorem coeff_ellipticPDerivative (n : ℕ) :
    coeff n R = (2 * n - 2) * ellipticPCoeff n := by simp [ellipticPDerivative]

/-- Convolution for squared normalized ℘ beyond degree three. -/
private theorem ellipticPCoeff_convolution {n : ℕ} (hn : 4 ≤ n) :
    coeff n (U ^ 2) = 2 * ellipticPCoeff n +
      ∑ i ∈ Icc 2 (n - 2), ellipticPCoeff i * ellipticPCoeff (n - i) := by
  rw [pow_two, coeff_mul_range]
  simp only [coeff_ellipticP]
  rw [sum_range_succ]
  simp only [Nat.sub_self, ellipticPCoeff_zero, mul_one]
  have he := sum_range_succ' (fun i => ellipticPCoeff i * ellipticPCoeff (n - i)) (n - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at he
  rw [he]
  simp only [Nat.sub_zero, ellipticPCoeff_zero, one_mul]
  have h : (∑ i ∈ range (n - 1), ellipticPCoeff (i + 1) * ellipticPCoeff (n - (i + 1))) =
      ∑ i ∈ Icc 2 (n - 2), ellipticPCoeff i * ellipticPCoeff (n - i) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 1 = (k + 2) + 1 by omega, sum_range_succ, sum_range_succ']
    simp only [zero_add, ellipticPCoeff_one, zero_mul, add_zero, zero_add]
    have hm : k + 4 - (k + 2 + 1) = 1 := by omega
    rw [hm, ellipticPCoeff_one, mul_zero, add_zero]
    apply Finset.sum_bij (fun i _ => i + 2)
    · intro i hi
      simp only [mem_range] at hi
      simp only [mem_Icc]
      omega
    · intro i hi j hj hij
      omega
    · intro j hj
      have hh := mem_Icc.mp hj
      exact ⟨j - 2, mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Nat.add_assoc]
  rw [h]
  ring

/-- Formal second-order equation for ℘. -/
private theorem ellipticP_second : shiftEuler 3 R = 6 * U ^ 2 - X₁ * t ^ 2 := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_shiftEuler, coeff_ellipticPDerivative, map_sub, ← map_ofNat C 6, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : 4 ≤ n
  · rw [ite_eq_right (by omega), sub_zero, ellipticPCoeff_convolution hn]
    let s := ∑ i ∈ Icc 2 (n - 2), ellipticPCoeff i * ellipticPCoeff (n - i)
    have h₁ : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have h₂ : (n : ℚ) - 3 ≠ 0 := by
      have hh : (4 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    have hcalc : ((2 * (n : ℚ) - 3) * (2 * n - 2) - 12) *
        (3 / ((2 * n + 1) * (n - 3))) = 6 := by
      field_simp
      ring
    have hcore :
        rat ((2 * (n : ℚ) - 3) * (2 * n - 2) - 12) * ellipticPCoeff n = 6 * s := by
      rw [ellipticPCoeff_recursion hn]
      change _ * (_ * s) = _
      rw [← mul_assoc, ← map_mul, hcalc, map_ofNat]
    simp only [map_sub, map_mul, map_natCast, map_ofNat] at hcore
    linear_combination hcore
  · interval_cases n <;>
      norm_num [pow_two, coeff_mul_range, sum_range_succ] <;>
      rw [← MvPolynomial.algebraMap_eq] <;> algebra with ℚ


/-- Fourth normalized ℘ coefficient. -/
private theorem ellipticPCoeff_four :
    ellipticPCoeff 4 = rat (1 / 3) * (rat (1 / 10) * x) ^ 2 := by
  rw [ellipticPCoeff_recursion (le_refl 4), show Icc 2 (4 - 2) = {2} by decide]
  norm_num [pow_two]

/-- The formal series for `z · ζ(z)` in the variable `z²`. -/
@[expose] def ellipticZeta : Series :=
  PowerSeries.mk fun n => rat (-1 / (2 * n - 1)) * ellipticPCoeff n
local notation "V" => ellipticZeta

/-- The regularized zeta coefficients obtained by integrating the ℘ coefficients. -/
theorem coeff_ellipticZeta (n : ℕ) :
    coeff n V = rat (-1 / (2 * n - 1)) * ellipticPCoeff n := coeff_mk _ _

/-- The normalized constant coefficient of the regularized zeta. -/
@[simp] theorem coeff_ellipticZeta_zero : coeff 0 V = 1 := by
  norm_num [coeff_ellipticZeta]

/-- The linear coefficient in `z²` of the regularized zeta is zero. -/
@[simp] theorem coeff_ellipticZeta_one : coeff 1 V = 0 := by
  simp [coeff_ellipticZeta]

/-- Euler form of the zeta derivative identity. -/
private theorem ellipticZeta_euler : euler V = V - U := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, map_sub, coeff_ellipticZeta, coeff_ellipticP]
  have hn : (2 * (n : ℚ) - 1) ≠ 0 := by
    cases n with
    | zero => norm_num
    | succ n =>
      push_cast
      have h : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      linarith
  have h : (2 * (n : ℚ) - 1) * (-1 / (2 * n - 1)) = -1 := by field_simp
  have h' := congrArg (rat) h
  simp only [map_mul, map_sub, map_ofNat, map_natCast, map_neg, map_one] at h'
  linear_combination h' * ellipticPCoeff n

/-- Recover Euler differentiation of ℘ from its normalized derivative. -/
private theorem euler_ellipticP : euler U = R + 2 * U := by
  simp only [ellipticPDerivative, shiftEuler]
  ring

/-- Euler equation for the normalized ℘ derivative. -/
private theorem euler_ellipticPDerivative : euler R = 3 * R + 6 * U ^ 2 - X₁ * t ^ 2 := by
  have h := ellipticP_second
  simp only [shiftEuler] at h
  linear_combination h

/-- Formal cubic first integral for ℘. -/
private theorem ellipticP_energy :
    2 * R ^ 2 = 8 * U ^ 3 - 4 * X₁ * t ^ 2 * U - X₂ * t ^ 3 := by
  let f := 2 * R ^ 2 - 8 * U ^ 3 + 4 * X₁ * t ^ 2 * U
  have hf : shiftEuler 6 f = 0 := by
    simp only [f, shiftEuler, map_add, map_sub, euler_mul, euler_C, euler_pow, euler_X,
      euler_ellipticP, euler_ellipticPDerivative,
      show euler (2 : Series) = 0 from euler.map_natCast 2,
      show euler (4 : Series) = 0 from euler.map_natCast 4,
      show euler (8 : Series) = 0 from euler.map_natCast 8]
    ring
  have h3 : coeff 3 f = -y := by
    simp only [f, map_add, map_sub, ← map_ofNat C 2, ← map_ofNat C 8, ← map_ofNat C 4,
      ← map_mul, pow_succ, pow_zero, one_mul, coeff_mul_range,
      sum_range_succ, Finset.sum_range_zero, zero_add, coeff_ellipticP,
      coeff_ellipticPDerivative]
    norm_num [coeff_X]
    simp only [← MvPolynomial.algebraMap_eq]
    algebra with ℚ
  have hF : f = -(X₂ * t ^ 3) := by
    apply PowerSeries.ext
    intro n
    rw [map_neg, coeff_C_mul_X_pow]
    by_cases hn : n = 3
    · simpa [hn] using h3
    · rw [ite_eq_right hn, neg_zero]
      have h := congrArg (coeff n) hf
      rw [coeff_shiftEuler, map_zero] at h
      have hne : (2 * (n : Coefficient) - 6) ≠ 0 := by
        have hI : (2 * (n : ℤ) - 6) ≠ 0 := by omega
        exact_mod_cast hI
      exact (mul_eq_zero.mp h).resolve_left hne
  dsimp only [f] at hF
  linear_combination hF


/-- Candidate variation of normalized ℘. -/
private def ellipticParameterChange : Series := 12 * U ^ 2 + 6 * R * V - 4 * X₁ * t ^ 2
local notation "B" => ellipticParameterChange

/-- The candidate satisfies the linearized ℘ equation. -/
private theorem ellipticParameterChange_second :
    shiftEuler 5 (shiftEuler 4 B) = 12 * U * B - 9 * X₂ * t ^ 3 := by
  have hB : shiftEuler 4 B = 18 * U * R + 36 * U ^ 2 * V - 6 * X₁ * t ^ 2 * V := by
    simp only [ellipticParameterChange, shiftEuler, map_add, map_sub, euler_mul, euler_C,
      euler_pow, euler_X, euler_ellipticP, euler_ellipticPDerivative,
      ellipticZeta_euler, show euler (4 : Series) = 0 from euler.map_natCast 4,
      show euler (6 : Series) = 0 from euler.map_natCast 6,
      show euler (12 : Series) = 0 from euler.map_natCast 12]
    norm_num
    ring
  rw [hB]
  simp only [shiftEuler, ellipticParameterChange, map_add, map_sub, euler_mul, euler_C,
    euler_pow, euler_X, euler_ellipticP, euler_ellipticPDerivative, ellipticZeta_euler,
    show euler (18 : Series) = 0 from euler.map_natCast 18,
    show euler (36 : Series) = 0 from euler.map_natCast 36,
    show euler (6 : Series) = 0 from euler.map_natCast 6]
  norm_num
  linear_combination 9 * ellipticP_energy

/-- The actual variation satisfies the linearized equation. -/
private theorem delta_ellipticP_second :
    shiftEuler 5 (shiftEuler 4 (t * delta U)) = 12 * U * (t * delta U) - 9 * X₂ * t ^ 3 := by
  rw [shiftEuler_X_mul 2, shiftEuler_X_mul 3, ← delta_shiftEuler, ← delta_shiftEuler]
  change t * delta (shiftEuler 3 R) = _
  rw [ellipticP_second]
  simp only [map_sub, delta_mul, delta_pow, delta_X, delta_C, parameterDerivation_x, map_mul,
    map_ofNat, show delta (6 : Series) = 0 from delta.map_natCast 6]
  norm_num
  ring

/-- The variations agree at degree four. -/
private theorem ellipticParameterChange_coeff_four :
    coeff 4 B = coeff 4 (t * delta U) := by
  have hx : parameterDerivation (rat (1 / 56) * y) = rat (1 / 56) * (16 * x ^ 2) := by
    rw [parameterDerivation.leibniz, smul_eq_mul, smul_eq_mul, parameterDerivation.map_algebraMap,
      mul_zero, add_zero, parameterDerivation_y]
  rw [show (4 : ℕ) = 3 + 1 by decide, coeff_succ_X_mul, coeff_delta, coeff_ellipticP,
    ellipticPCoeff_three, hx]
  change coeff 4 B = _
  simp only [ellipticParameterChange, ← map_ofNat C 12, ← map_ofNat C 6, ← map_ofNat C 4,
    ← map_mul, mul_assoc (C _), map_sub, map_add, pow_two,
    coeff_mul_range, sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_ellipticP, coeff_ellipticZeta, coeff_ellipticPDerivative]
  norm_num [ellipticPCoeff_four, coeff_X]
  simp only [← MvPolynomial.algebraMap_eq]
  algebra with ℚ

/-- The candidate equals the parameter variation times t. -/
private theorem ellipticParameterChange_eq :
    B = t * delta U := by
  let f := B - t * delta U
  have he : shiftEuler 5 (shiftEuler 4 f) = 12 * U * f := by
    simp only [f, shiftEuler_sub, ellipticParameterChange_second, delta_ellipticP_second]
    ring
  have h4 : coeff 4 f = 0 := by
    simp only [f, map_sub, ellipticParameterChange_coeff_four, sub_self]
  have hz : ∀ n, coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 4
      · simpa [hn] using h4
      have h := congrArg (coeff n) he
      simp only [coeff_shiftEuler, ← map_ofNat C 12, coeff_C_mul,
        coeff_mul_eq_first_of_lower_zero ih, coeff_ellipticP, ellipticPCoeff_zero] at h
      have hc : (2 * (n : Coefficient) - 1) * (2 * n - 8) * coeff n f = 0 := by
        linear_combination h
      have h₁ : (2 * (n : Coefficient) - 1) ≠ 0 := by
        have hI : (2 * (n : ℤ) - 1) ≠ 0 := by omega
        exact_mod_cast hI
      have h₂ : (2 * (n : Coefficient) - 8) ≠ 0 := by
        have hI : (2 * (n : ℤ) - 8) ≠ 0 := by omega
        exact_mod_cast hI
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero h₁ h₂)
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact hz n


/-- Zeta expression governing variation of normalized sigma. -/
private def sigmaParameterChange : Series := 6 * (V ^ 2 - U) + X₁ * t ^ 2
local notation "K" => sigmaParameterChange

/-- Its shifted Euler derivative recovers the variation of zeta. -/
private theorem sigmaParameterChange_eq :
    shiftEuler 2 K = 2 * t * delta V := by
  have hK : shiftEuler 2 K = -12 * U * V - 6 * R + 2 * X₁ * t ^ 2 := by
    simp only [shiftEuler, sigmaParameterChange, map_add, map_sub, euler_mul, euler_pow,
      euler_X, euler_C, euler_ellipticP, ellipticZeta_euler,
      show euler (6 : Series) = 0 from euler.map_natCast 6]
    norm_num
    ring
  have h₁ : shiftEuler 3 (shiftEuler 2 K) = -2 * B := by
    rw [hK]
    simp only [shiftEuler, ellipticParameterChange, map_add, map_sub, map_neg, euler_mul, euler_pow,
      euler_X, euler_C, euler_ellipticP, euler_ellipticPDerivative, ellipticZeta_euler,
      show euler (2 : Series) = 0 from euler.map_natCast 2,
      show euler (6 : Series) = 0 from euler.map_natCast 6,
      show euler (12 : Series) = 0 from euler.map_natCast 12]
    norm_num
    ring
  have hV : shiftEuler 1 V = -U := by
    rw [shiftEuler, ellipticZeta_euler]
    ring
  have h₂ : shiftEuler 3 (2 * t * delta V) = -2 * B := by
    rw [mul_assoc, show shiftEuler 3 (2 * (t * delta V)) = 2 * shiftEuler 3 (t * delta V) by
      simp only [shiftEuler, euler_mul, show euler (2 : Series) = 0 from euler.map_natCast 2]
      ring,
      shiftEuler_X_mul 1, ← delta_shiftEuler, hV, map_neg, ellipticParameterChange_eq]
    ring
  apply PowerSeries.ext
  intro n
  have he := congrArg (coeff n) (h₁.trans h₂.symm)
  rw [coeff_shiftEuler 3 n (shiftEuler 2 K), coeff_shiftEuler 3 n (2 * t * delta V)] at he
  apply mul_left_cancel₀ _ he
  have hI : (2 * (n : ℤ) - 3) ≠ 0 := by omega
  exact_mod_cast hI

/-- Recursive coefficients for sigma divided by its argument. -/
private def sigmaNormalizedCoeff (n : ℕ) : Coefficient :=
  if n = 0 then 1 else rat (1 / (2 * n)) *
    ∑ i ∈ range n, coeff (i + 1) V * sigmaNormalizedCoeff (n - (i + 1))
termination_by n
decreasing_by omega

/-- The formal series for `σ(z)/z`, defined by its logarithmic derivative. -/
def sigmaNormalized : Series := PowerSeries.mk sigmaNormalizedCoeff
local notation "W" => sigmaNormalized

/-- Coefficients of normalized sigma. -/
private theorem coeff_sigmaNormalized (n : ℕ) : coeff n W = sigmaNormalizedCoeff n :=
  coeff_mk _ _

/-- The normalized constant coefficient of the formal sigma series. -/
@[simp] theorem coeff_sigmaNormalized_zero : coeff 0 W = 1 := by
  rw [coeff_sigmaNormalized, sigmaNormalizedCoeff]
  simp

/-- The logarithmic derivative equation of the normalized sigma series. -/
theorem euler_sigmaNormalized : euler W = (V - 1) * W := by
  apply PowerSeries.ext
  intro n
  rw [coeff_euler, sub_mul, one_mul, map_sub, coeff_mul_range, sum_range_succ']
  simp only [Nat.sub_zero, coeff_ellipticZeta_zero, one_mul, add_sub_cancel_right]
  by_cases hn : n = 0
  · simp [hn]
  · have hnq : (2 * (n : ℚ)) ≠ 0 := by positivity
    have h : (2 * (n : ℚ)) * (1 / (2 * n)) = 1 := by field_simp
    nth_rw 1 [coeff_sigmaNormalized, sigmaNormalizedCoeff]
    simp only [hn, ↓reduceIte]
    simp only [coeff_sigmaNormalized]
    rw [← mul_assoc, ← map_natCast rat n, ← map_ofNat rat 2, ← map_mul, ← map_mul, h,
      map_one, one_mul]

/-- Variation equation for normalized sigma. -/
private theorem delta_sigmaNormalized :
    2 * t * delta W = K * W := by
  let f := 2 * t * delta W - K * W
  have hd : euler (delta W) = delta V * W + (V - 1) * delta W := by
    rw [euler_delta, euler_sigmaNormalized, delta_mul, map_sub, Derivation.map_one_eq_zero,
      sub_zero]
  have hK : euler K = 2 * t * delta V + 2 * K := by
    have h := sigmaParameterChange_eq
    simp only [shiftEuler] at h
    linear_combination h
  have he : shiftEuler 2 f = (V - 1) * f := by
    simp only [f, shiftEuler, map_sub, euler_mul, euler_X, hd, hK, euler_sigmaNormalized,
      show euler (2 : Series) = 0 from euler.map_natCast 2]
    ring
  have hK₀ : coeff 0 K = 0 := by
    rw [sigmaParameterChange, map_add, ← map_ofNat C 6, coeff_C_mul, map_sub, pow_two,
      coeff_mul_range]
    norm_num [coeff_C_mul_X_pow]
  have hK₁ : coeff 1 K = 0 := by
    norm_num [sigmaParameterChange, pow_two, coeff_mul_range, sum_range_succ, ← map_ofNat C 6,
      coeff_C_mul, coeff_X]
  have hf₁ : coeff 1 f = 0 := by
    change coeff 1 (2 * t * delta W - K * W) = 0
    rw [map_sub, mul_assoc (2 : Series), ← map_ofNat C 2, coeff_C_mul,
      coeff_succ_X_mul 0, coeff_delta, coeff_sigmaNormalized_zero,
      Derivation.map_one_eq_zero, mul_zero, coeff_mul_range]
    norm_num [sum_range_succ, hK₀, hK₁]
  have hf : ∀ n, coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 1
      · simpa [hn] using hf₁
      have hh := congrArg (coeff n) he
      simp only [coeff_shiftEuler, coeff_mul_eq_first_of_lower_zero ih, map_sub,
        coeff_ellipticZeta_zero, coeff_one, ↓reduceIte, sub_self, zero_mul] at hh
      have hne : (2 * (n : Coefficient) - 2) ≠ 0 := by
        have hI : (2 * (n : ℤ) - 2) ≠ 0 := by omega
        exact_mod_cast hI
      exact (mul_eq_zero.mp hh).resolve_left hne
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact hf n

/-- Second-order Euler equation for normalized sigma. -/
private theorem euler_sigmaNormalized_second :
    6 * euler (euler W + W) = 2 * t * delta W - X₁ * t ^ 2 * W := by
  rw [delta_sigmaNormalized]
  have h : euler (euler W + W) = (V ^ 2 - U) * W := by
    rw [map_add, euler_sigmaNormalized, euler_mul, map_sub, Derivation.map_one_eq_zero,
      sub_zero, ellipticZeta_euler, euler_sigmaNormalized]
    ring
  rw [h]
  simp only [sigmaParameterChange]
  ring


/-- The multivariate exponents for degrees in the two scaled invariants. -/
@[expose] def exponents (m n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n

/-- First monomial exponent. -/
@[simp] private theorem exponents_first (m n : ℕ) : exponents m n 0 = m := by
  simp [exponents]
/-- Second monomial exponent. -/
@[simp] private theorem exponents_second (m n : ℕ) : exponents m n 1 = n := by
  simp [exponents]

/-- Exponent vectors determine both indices. -/
private theorem injective_exponents :
    Function.Injective (fun p : ℕ × ℕ => exponents p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · simpa only [exponents_first] using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  · simpa only [exponents_second] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h

/-- Every exponent vector comes from an index pair. -/
private theorem surjective_exponents :
    Function.Surjective (fun p : ℕ × ℕ => exponents p.1 p.2) := by
  intro d
  refine ⟨(d 0, d 1), ?_⟩
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- Constant monomial exponent vector. -/
@[simp] private theorem exponents_zero : exponents 0 0 = 0 := by simp [exponents]

/-- Truncated subtraction in the first exponent. -/
private theorem exponents_sub_first (m n a : ℕ) :
    exponents m n - Finsupp.single 0 a = exponents (m - a) n := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- Truncated subtraction in the second exponent. -/
private theorem exponents_sub_second (m n a : ℕ) :
    exponents m n - Finsupp.single 1 a = exponents m (n - a) := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- Increasing the first monomial exponent. -/
private theorem exponents_add_first (m n a : ℕ) :
    exponents m n + Finsupp.single 0 a = exponents (m + a) n := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- Increasing the second monomial exponent. -/
private theorem exponents_add_second (m n a : ℕ) :
    exponents m n + Finsupp.single 1 a = exponents m (n + a) := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- The DLMF double series collected by its degree in `z²`. -/
@[expose] def sigmaDoubleSeries : Series :=
  PowerSeries.mk fun k =>
    ∑ p ∈ weightIndices k, MvPolynomial.monomial (exponents p.1 p.2)
      (normalizedDoubleCoeff p.1 p.2)

/-- Only monomials of the chosen weight contribute. -/
private theorem coeff_sigmaDoubleSeries (k m n : ℕ) :
    (coeff k sigmaDoubleSeries).coeff (exponents m n) =
      if weight m n = k then normalizedDoubleCoeff m n else 0 := by
  classical
  simp only [sigmaDoubleSeries, coeff_mk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hk : weight m n = k
  · rw [ite_eq_left hk, sum_eq_single_of_mem (m, n) (mem_weightIndices.mpr hk)]
    · simp
    · intro p _ hp
      exact ite_eq_right (fun h => hp (injective_exponents h))
  · rw [ite_eq_right hk]
    apply sum_eq_zero
    intro p hp
    refine ite_eq_right fun h => ?_
    have he : p = (m, n) := injective_exponents h
    subst p
    exact hk (mem_weightIndices.mp hp)

/-- Multiplication by x² shifts the first exponent by two. -/
private theorem coeff_x_sq_mul (p : Coefficient) (m n : ℕ) :
    (x ^ 2 * p).coeff (exponents m n) =
      if 2 ≤ m then p.coeff (exponents (m - 2) n) else 0 := by
  have hx : x ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
    rw [MvPolynomial.X, pow_two, MvPolynomial.monomial_mul_monomial, ← Finsupp.single_add]
    simp
  rw [hx, MvPolynomial.coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, exponents_first, exponents_sub_first, one_mul]

/-- Coefficient formula for the two invariant derivatives. -/
private theorem coeff_parameterDerivation (p : Coefficient) (m n : ℕ) :
    (parameterDerivation p).coeff (exponents m n) =
      (if 1 ≤ n then 9 * (m + 1) * p.coeff (exponents (m + 1) (n - 1)) else 0) +
      (if 2 ≤ m then 16 * (n + 1) * p.coeff (exponents (m - 2) (n + 1)) else 0) := by
  rw [parameterDerivation]
  simp only [add_apply, smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    ← map_ofNat (MvPolynomial.C : ℚ →+* Coefficient) 9,
    ← map_ofNat (MvPolynomial.C : ℚ →+* Coefficient) 16,
    mul_assoc ((MvPolynomial.C 9) : Coefficient), mul_assoc ((MvPolynomial.C 16) : Coefficient),
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul', coeff_x_sq_mul,
    Finsupp.mem_support_iff, exponents_second, MvPolynomial.coeff_pderiv, exponents_sub_second,
    exponents_add_first, exponents_add_second, exponents_first]
  split_ifs <;> first | omega | ring

/-- Multiplication by x shifts the first exponent by one. -/
private theorem coeff_x_mul (p : Coefficient) (m n : ℕ) :
    (x * p).coeff (exponents m n) =
      if 1 ≤ m then p.coeff (exponents (m - 1) n) else 0 := by
  rw [MvPolynomial.coeff_X_mul']
  simp only [Finsupp.mem_support_iff, exponents_first, exponents_sub_first, Nat.one_le_iff_ne_zero]

/-- The series variable shifts coefficients and kills the constant term. -/
private theorem coeff_X_mul_cond (f : Series) (k : ℕ) :
    coeff k (t * f) = if 1 ≤ k then coeff (k - 1) f else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' f 1 k

/-- Unit normalization of the double sigma series. -/
private theorem sigmaDoubleSeries_constant : coeff 0 sigmaDoubleSeries = 1 := by
  have h : weightIndices 0 = {(0, 0)} := by
    ext p
    rcases p with ⟨m, n⟩
    simp only [weightIndices, mem_filter, mem_product, mem_range, Nat.zero_add,
      mem_singleton, Prod.mk.injEq, weight]
    omega
  simp [sigmaDoubleSeries, h, MvPolynomial.monomial_zero']


/-- Parameter derivative coefficient in the heat equation. -/
private theorem coeff_sigmaDoubleSeries_heat_one (k m n : ℕ) :
    (coeff k (2 * t * delta sigmaDoubleSeries)).coeff (exponents m n) =
      if weight m n = k then
        (if 1 ≤ n then 18 * (m + 1) * normalizedDoubleCoeff (m + 1) (n - 1) else 0) +
        (if 2 ≤ m then 32 * (n + 1) * normalizedDoubleCoeff (m - 2) (n + 1) else 0)
      else 0 := by
  rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_X_mul_cond,
    ← map_ofNat (MvPolynomial.C : ℚ →+* Coefficient) 2,
    MvPolynomial.coeff_C_mul]
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk, coeff_delta, coeff_parameterDerivation]
    simp only [coeff_sigmaDoubleSeries]
    unfold weight
    split_ifs <;> first | omega | ring
  · rw [ite_eq_right hk]
    by_cases hw : weight m n = k
    · have h : m = 0 ∧ n = 0 := by unfold weight at hw; omega
      simp [h.1, h.2]
    · simp [hw]

/-- Potential coefficient in the heat equation. -/
private theorem coeff_sigmaDoubleSeries_heat_two (k m n : ℕ) :
    (coeff k (X₁ * t ^ 2 * sigmaDoubleSeries)).coeff (exponents m n) =
      if weight m n = k then
        (if 1 ≤ m then normalizedDoubleCoeff (m - 1) n else 0)
      else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_x_mul]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    simp only [coeff_sigmaDoubleSeries]
    unfold weight
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hk]
    by_cases hw : weight m n = k
    · have hm : ¬ 1 ≤ m := by unfold weight at hw; omega
      simp [hw, hm]
    · simp [hw]

/-- Formal heat equation for the double sigma series. -/
private theorem sigmaDoubleSeries_heatEquation :
    6 * euler (euler sigmaDoubleSeries + sigmaDoubleSeries) =
      2 * t * delta sigmaDoubleSeries - X₁ * t ^ 2 * sigmaDoubleSeries := by
  apply PowerSeries.ext
  intro k
  apply MvPolynomial.ext
  intro d
  obtain ⟨⟨m, n⟩, rfl⟩ := surjective_exponents d
  simp only [← map_ofNat C 6, coeff_C_mul, coeff_euler, map_add, map_sub,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_sigmaDoubleSeries_heat_one, coeff_sigmaDoubleSeries_heat_two]
  simp only [mul_assoc, ← map_ofNat (MvPolynomial.C : ℚ →+* Coefficient) 2,
    ← map_ofNat (MvPolynomial.C : ℚ →+* Coefficient) 6, ← map_natCast MvPolynomial.C k,
    MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_sigmaDoubleSeries]
  by_cases hw : weight m n = k
  · simp only [hw, ↓reduceIte]
    have h := normalizedDoubleCoeff_recursion m n
    dsimp only at h
    rw [hw] at h
    split_ifs at h ⊢ <;> linear_combination h
  · simp [hw]

/-- The DLMF double series solves the formal logarithmic derivative equation. -/
theorem sigmaDoubleSeries_eq :
    sigmaDoubleSeries = W := by
  let f := sigmaDoubleSeries - W
  have he : 6 * euler (euler f + f) = 2 * t * delta f - X₁ * t ^ 2 * f := by
    simp only [f, map_sub]
    rw [show euler sigmaDoubleSeries - euler W + (sigmaDoubleSeries - W) =
      (euler sigmaDoubleSeries + sigmaDoubleSeries) - (euler W + W) by abel,
      map_sub]
    linear_combination sigmaDoubleSeries_heatEquation - euler_sigmaNormalized_second
  have h0 : coeff 0 f = 0 := by
    simp only [f, map_sub, sigmaDoubleSeries_constant, coeff_sigmaNormalized_zero, sub_self]
  have hf : ∀ k, coeff k f = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k = 0
      · simpa only [hk] using h0
      have hk₁ : 1 ≤ k := by omega
      have h₁ : coeff k (2 * t * delta f) = 0 := by
        rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_X_mul_cond, ite_eq_left hk₁,
          coeff_delta, ih _ (by omega), map_zero, mul_zero]
      have h₂ : coeff k (X₁ * t ^ 2 * f) = 0 := by
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        by_cases h : 2 ≤ k
        · rw [ite_eq_left h, ih (k - 2) (by omega), mul_zero]
        · rw [ite_eq_right h, mul_zero]
      have h := congrArg (coeff k) he
      simp only [← map_ofNat C 6, coeff_C_mul, map_add, coeff_euler, map_sub, h₁, h₂, sub_self] at h
      have hcore : 6 * (2 * (k : Coefficient)) * (2 * k + 1) * coeff k f = 0 := by
        linear_combination h
      have h₃ : (k : Coefficient) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have h₄ : (2 * (k : Coefficient) + 1) ≠ 0 := by
        have hI : (2 * (k : ℤ) + 1) ≠ 0 := by omega
        exact_mod_cast hI
      exact (mul_eq_zero.mp hcore).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero two_ne_zero h₃)) h₄)
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  exact hf k


end DLMF.Weierstrass.SigmaPowerSeries
