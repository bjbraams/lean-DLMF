/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GeneralizedEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Generalized hypergeometric contiguous functions (DLMF §16.3(ii))

The parameter shifts give polynomials in the Euler operator of a common series.
Its Euler jets generate a space of dimension at most `q + 1` over the rational
functions. When the family includes terminating members, the common equation
has order `q` with a constant right-hand side, so the same dimension bound
includes the terminating polynomials.
-/

public section
noncomputable section

open Complex Filter Set Polynomial Finset
open scoped Topology

namespace DLMF.Hypergeometric

/-- Generalized contiguity means integer shifts of corresponding vector parameters. -/
@[expose]
def GeneralizedContiguous {p q : ℕ} (a a' : Fin p → ℂ) (b b' : Fin q → ℂ) : Prop :=
  (∀ j, ∃ k : ℤ, a' j - a j = k) ∧ (∀ j, ∃ k : ℤ, b' j - b j = k)

namespace Contiguous

/-! ### Polynomial coordinates after clearing a common denominator -/

/-- A polynomial linear combination of a finite Euler family after clearing a fixed denominator
power. -/
private def HasEulerRepresentation {ι : Type*} [Fintype ι] (R : ℂ[X]) (Y : ι → ℂ → ℂ)
    (U : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (P : ι → ℂ[X]), ∀ z ∈ U, (R.eval z) ^ n * g z = ∑ i, (P i).eval z * Y i z

/-- The zero function admits an Euler representation. -/
private theorem hasEulerRepresentation_zero {ι : Type*} [Fintype ι] {R : ℂ[X]} {Y : ι → ℂ → ℂ}
    {U : Set ℂ} : HasEulerRepresentation R Y U 0 :=
  ⟨0, fun _ => 0, by simp⟩

/-- Euler representations are closed under addition. -/
private theorem hasEulerRepresentation_add {ι : Type*} [Fintype ι] {R : ℂ[X]} {Y : ι → ℂ → ℂ}
    {U : Set ℂ} {f g : ℂ → ℂ} (hf : HasEulerRepresentation R Y U f)
    (hg : HasEulerRepresentation R Y U g) : HasEulerRepresentation R Y U (f + g) := by
  obtain ⟨n, P, hf⟩ := hf
  obtain ⟨m, Q, hg⟩ := hg
  refine ⟨n + m, fun i => R ^ m * P i + R ^ n * Q i, fun z hz => ?_⟩
  simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, ← hf z hz, ← hg z hz]
  rw [pow_add]
  ring

/-- Polynomial multiples preserve Euler representability. -/
private theorem hasEulerRepresentation_mul_polynomial {ι : Type*} [Fintype ι] {R : ℂ[X]}
    {Y : ι → ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℂ} (hg : HasEulerRepresentation R Y U g) (P : ℂ[X]) :
    HasEulerRepresentation R Y U (fun z => P.eval z * g z) := by
  obtain ⟨n, Q, hQ⟩ := hg
  refine ⟨n, fun i => P * Q i, fun z hz => ?_⟩
  simp only [eval_mul, mul_assoc, ← Finset.mul_sum, ← hQ z hz]
  ring

/-- Finite sums preserve Euler representability. -/
private theorem hasEulerRepresentation_sum {ι τ : Type*} [Fintype ι] {R : ℂ[X]}
    {Y : ι → ℂ → ℂ} {U : Set ℂ} (s : Finset τ) {f : τ → ℂ → ℂ}
    (hf : ∀ i ∈ s, HasEulerRepresentation R Y U (f i)) :
    HasEulerRepresentation R Y U (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun z : ℂ => ∑ i ∈ (∅ : Finset τ), f i z) = 0 by ext z; simp]
    exact hasEulerRepresentation_zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact hasEulerRepresentation_add (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The Euler derivative preserves representability for a closed differential family. -/
private theorem hasEulerRepresentation_eulerTheta {ι : Type*} [Fintype ι] {R : ℂ[X]}
    {Y : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hY : ∀ i, AnalyticOnNhd ℂ (Y i) U)
    (M : ι → ι → ℂ[X])
    (hM : ∀ i, ∀ z ∈ U, R.eval z * eulerTheta (Y i) z = ∑ j, (M i j).eval z * Y j z)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hrep : HasEulerRepresentation R Y U g) :
    HasEulerRepresentation R Y U (eulerTheta g) := by
  obtain ⟨n, P, hP⟩ := hrep
  let Q : ι → ℂ[X] := fun j =>
    X * (R * (P j).derivative - C (n : ℂ) * R.derivative * P j) + ∑ i, P i * M i j
  refine ⟨n + 1, Q, fun z hz => ?_⟩
  have he : (fun w : ℂ => (R.eval w) ^ (n + 1) * g w) =ᶠ[𝓝 z]
      fun w => ∑ i, (R * P i).eval w * Y i w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp only [pow_succ, eval_mul, mul_assoc, ← Finset.mul_sum, ← hP w hw]
    ring
  have hleft := ((R.hasDerivAt z).pow (n + 1)).mul (hg z hz).differentiableAt.hasDerivAt
  have hright := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ =>
    ((R * P i).hasDerivAt z).mul ((hY i z hz).differentiableAt.hasDerivAt)
  have hd := hleft.unique (hright.congr_of_eventuallyEq he)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply] at hd
  have hs : z * (∑ i, ((R * P i).derivative.eval z * Y i z +
      (R * P i).eval z * deriv (Y i) z)) =
      (∑ j, (z * ((R * P j).derivative).eval z) * Y j z) +
        ∑ i, (P i).eval z * (∑ j, (M i j).eval z * Y j z) := by
    rw [Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hM i z hz, eulerTheta_def, eval_mul]
      ring
  have hre : (R.eval z) ^ (n + 1) * eulerTheta g z =
      z * (∑ i, ((R * P i).derivative.eval z * Y i z +
        (R * P i).eval z * deriv (Y i) z)) -
      (↑n + 1) * z * R.derivative.eval z * ∑ i, (P i).eval z * Y i z := by
    rw [← hP z hz, eulerTheta_def]
    linear_combination z * hd
  rw [hre, hs, mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  simp only [Q, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_finsetSum,
    add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_mul, eval_add, eval_mul, eval_mul]
    ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Polynomial expressions in the Euler derivative preserve representability. -/
private theorem hasEulerRepresentation_thetaPoly {ι : Type*} [Fintype ι] {R : ℂ[X]}
    {Y : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hY : ∀ i, AnalyticOnNhd ℂ (Y i) U)
    (M : ι → ι → ℂ[X])
    (hM : ∀ i, ∀ z ∈ U, R.eval z * eulerTheta (Y i) z = ∑ j, (M i j).eval z * Y j z)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hrep : HasEulerRepresentation R Y U g)
    (P : ℂ[X]) : HasEulerRepresentation R Y U (thetaPoly P g) := by
  have hstep (k : ℕ) : AnalyticOnNhd ℂ (eulerTheta^[k] g) U ∧
      HasEulerRepresentation R Y U (eulerTheta^[k] g) := by
    induction k with
    | zero => exact ⟨hg, hrep⟩
    | succ k h =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun z hz => analyticAt_id.mul (h.1 z hz).deriv,
        hasEulerRepresentation_eulerTheta hU hY M hM h.1 h.2⟩
  unfold thetaPoly
  exact hasEulerRepresentation_sum _ fun k _ => by
    simpa only [eval_C] using hasEulerRepresentation_mul_polynomial (hstep k).2 (C (P.coeff k))

/-- Excess functions represented in a finite Euler family satisfy a polynomial dependence. -/
private theorem exists_polynomial_relation_of_euler_representations {d : ℕ} {R : ℂ[X]}
    {Y : Fin d → ℂ → ℂ} {U : Set ℂ} {f : Fin (d + 1) → ℂ → ℂ} (hR : R ≠ 0)
    (hf : ∀ i, HasEulerRepresentation R Y U (f i)) :
    ∃ B : Fin (d + 1) → ℂ[X], (∃ i, B i ≠ 0) ∧
      ∀ z ∈ U, ∑ i, (B i).eval z * f i z = 0 := by
  choose n P hP using hf
  have hi : ¬ LinearIndependent ℂ[X] P := by
    intro h
    have hb := h.fintype_card_le_finrank
    simp only [Module.finrank_pi, Fintype.card_fin, Nat.not_succ_le_self] at hb
  obtain ⟨A, hA, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hi
  let B i := A i * R ^ (n i)
  have hd (j : Fin d) : (∑ i, A i * P i j) = 0 := by
    have he := congrFun hA j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
  refine ⟨B, ⟨i, mul_ne_zero hi (pow_ne_zero _ hR)⟩, fun z hz => ?_⟩
  simp only [B, eval_mul, eval_pow, mul_assoc, hP _ z hz, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← eval_mul, ← eval_finsetSum, hd, eval_zero, zero_mul]

open scoped ENNReal

/-! ### Integer shifts of the series -/

/-- An integral parameter shift gives a polynomial multiplier on series coefficients. -/
private theorem exists_coefficient_shift_polynomial {p q : ℕ} {a a₀ : Fin p → ℂ}
    {b b₀ : Fin q → ℂ} (ha₀ : LowerParametersRegular (parametersOfFin a₀))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hb₀ : LowerParametersRegular (parametersOfFin b₀))
    (haShift : ∀ i, ∃ m : ℕ, a i = a₀ i + m) (hbShift : ∀ i, ∃ m : ℕ, b₀ i = b i + m) :
    ∃ C : ℂ[X], ∀ n : ℕ,
      generalizedHypergeometricCoeff (parametersOfFin a) (parametersOfFin b) n =
        C.eval (n : ℂ) *
          generalizedHypergeometricCoeff (parametersOfFin a₀) (parametersOfFin b₀) n := by
  choose u hu using haShift
  choose v hv using hbShift
  let P (x : ℂ) (m : ℕ) := (ascPochhammer ℂ m).comp (X + C x) * C (pochhammer x m)⁻¹
  let A : ℂ[X] := ∏ j, P (a₀ j) (u j)
  let B : ℂ[X] := ∏ j, P (b j) (v j)
  refine ⟨A * B, fun n => ?_⟩
  have hau j : ∀ k : ℕ, a₀ j ≠ -(k : ℂ) := ha₀ (a₀ j) (by simp [parametersOfFin])
  have hbl j : ∀ k : ℕ, b j ≠ -(k : ℂ) := hb (b j) (by simp [parametersOfFin])
  have hA : pochhammerProduct (parametersOfFin a) n =
      A.eval (n : ℂ) * pochhammerProduct (parametersOfFin a₀) n := by
    rw [pochhammerProduct_parametersOfFin, pochhammerProduct_parametersOfFin]
    change _ = (evalRingHom (n : ℂ) (∏ j, P (a₀ j) (u j))) * _
    rw [map_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change _ = (P (a₀ j) (u j)).eval (n : ℂ) * _
    simp only [P]
    rw [hu j, ← pochhammer_add_nat_div_eq_polynomial_eval (a₀ j) (hau j),
      div_mul_cancel₀ _ (pochhammer_ne_zero_of_not_neg_nat (hau j) n)]
  have hB : pochhammerProduct (parametersOfFin b₀) n =
      B.eval (n : ℂ) * pochhammerProduct (parametersOfFin b) n := by
    rw [pochhammerProduct_parametersOfFin, pochhammerProduct_parametersOfFin]
    change _ = (evalRingHom (n : ℂ) (∏ j, P (b j) (v j))) * _
    rw [map_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change _ = (P (b j) (v j)).eval (n : ℂ) * _
    simp only [P]
    rw [hv j, ← pochhammer_add_nat_div_eq_polynomial_eval (b j) (hbl j),
      div_mul_cancel₀ _ (pochhammer_ne_zero_of_not_neg_nat (hbl j) n)]
  simp only [generalizedHypergeometricCoeff, eval_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hbn : pochhammerProduct (parametersOfFin b) n ≠ 0 := pochhammerProduct_ne_zero hb n
  have hb₀n : pochhammerProduct (parametersOfFin b₀) n ≠ 0 := pochhammerProduct_ne_zero hb₀ n
  field_simp [hn, hbn, hb₀n]
  rw [hA, hB]
  ring

/-- A shifted hypergeometric function agrees with an Euler polynomial on the regular domain. -/
private theorem exists_eqOn_thetaPoly_of_parameter_shift {p q : ℕ} {a a₀ : Fin p → ℂ}
    {b b₀ : Fin q → ℂ} (hpq : p ≤ q + 1) (ha₀ : LowerParametersRegular (parametersOfFin a₀))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hb₀ : LowerParametersRegular (parametersOfFin b₀))
    (haShift : ∀ i, ∃ m : ℕ, a i = a₀ i + m) (hbShift : ∀ i, ∃ m : ℕ, b₀ i = b i + m) :
    ∃ C : ℂ[X], EqOn (generalizedHypergeometric (parametersOfFin a) (parametersOfFin b))
      (thetaPoly C (generalizedHypergeometric (parametersOfFin a₀) (parametersOfFin b₀)))
      (Metric.ball 0 1) := by
  obtain ⟨C, hC⟩ := exists_coefficient_shift_polynomial ha₀ hb hb₀ haShift hbShift
  have hf := hasFPowerSeriesOnBall_generalizedHypergeometric
    (parametersOfFin a) (parametersOfFin b)
    (by simpa [parametersOfFin] using hpq) hb
  have hf₀ := hasFPowerSeriesOnBall_generalizedHypergeometric
    (parametersOfFin a₀) (parametersOfFin b₀)
    (by simpa [parametersOfFin] using hpq) hb₀
  refine ⟨C, fun z hz => ?_⟩
  have he := mem_eball_one_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  exact (hf.hasSum_mul_pow he).unique ((hasSum_thetaPoly hf₀ C he).congr_fun fun n => by rw [hC])

/-! ### Euler jet equations -/

/-- The leading term of the Euler equation determines its highest derivative. -/
private theorem theta_equation_leading {A B : ℂ[X]} {d : ℕ} {f : ℂ → ℂ} {z c : ℂ}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hB₁ : B.coeff d = 1)
    (hEq : thetaPoly B f z = z * thetaPoly A f z + c) :
    (C 1 - X * C (A.coeff d)).eval z * (eulerTheta^[d] f) z =
      (∑ j : Fin d, (X * C (A.coeff j) - C (B.coeff j)).eval z * (eulerTheta^[j.val] f) z) + c := by
  rw [thetaPoly_eq_sum_range hA, thetaPoly_eq_sum_range hB, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
  simp only [Fin.val_castSucc, Fin.val_last, hB₁, one_mul] at hEq
  simp only [eval_sub, eval_C, eval_mul, eval_X, sub_mul, mul_assoc, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  linear_combination hEq

/-- The differential equation reduces all Euler derivatives to a finite basis. -/
private theorem exists_euler_basis_of_theta_equation {A B : ℂ[X]} {d : ℕ} {f : ℂ → ℂ}
    {U : Set ℂ} {c : ℂ} (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hB₁ : B.coeff d = 1)
    {w : ℕ} (hw : d ≤ w) (hwd : w ≤ d + 1) (hw₀ : 0 < w) (hc : w = d → c = 0)
    (hf : AnalyticOnNhd ℂ f U) (hEq : ∀ z ∈ U, thetaPoly B f z = z * thetaPoly A f z + c) :
    ∃ (R : ℂ[X]) (Y : Fin w → ℂ → ℂ) (M : Fin w → Fin w → ℂ[X]), R ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (Y i) U) ∧
      (∀ i, ∀ z ∈ U, R.eval z * eulerTheta (Y i) z = ∑ j, (M i j).eval z * Y j z) ∧
      HasEulerRepresentation R Y U f ∧
      (w = d + 1 → HasEulerRepresentation R Y U (fun _ => 1)) := by
  let R : ℂ[X] := C 1 - X * C (A.coeff d)
  let Y (i : Fin w) : ℂ → ℂ := if i.val < d then eulerTheta^[i.val] f else fun _ => 1
  let C₀ (j : Fin w) : ℂ[X] :=
    if j.val < d then X * C (A.coeff j.val) - C (B.coeff j.val) else C c
  let M (i j : Fin w) : ℂ[X] := if i.val + 1 < d then
    if i.val + 1 = j.val then R else 0 else if i.val < d then C₀ j else 0
  have hR : R ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [R] at he
  have hY (i : Fin w) : AnalyticOnNhd ℂ (Y i) U := by
    by_cases hi : i.val < d
    · simpa only [Y, ite_eq_left hi] using analyticOnNhd_eulerTheta_iterate hf i.val
    · simpa only [Y, ite_eq_right hi] using (analyticOnNhd_const (v := (1 : ℂ)) (s := U))
  have hlead (z : ℂ) (hz : z ∈ U) :
      R.eval z * (eulerTheta^[d] f) z = ∑ j : Fin w, (C₀ j).eval z * Y j z := by
    have hh := theta_equation_leading hA hB hB₁ (hEq z hz)
    have he : w = d ∨ w = d + 1 := by omega
    obtain rfl | rfl := he
    · have hcz := hc rfl
      simpa only [R, C₀, Y, Fin.isLt, ite_true, hcz, add_zero] using hh
    · rw [Fin.sum_univ_castSucc]
      simp only [C₀, Y, Fin.val_castSucc, Fin.isLt, ite_true, Fin.val_last, lt_irrefl, ite_false,
        eval_C, mul_one]
      exact hh
  refine ⟨R, Y, M, hR, hY, ?_, ?_, ?_⟩
  · intro i z hz
    by_cases hi : i.val + 1 < d
    · have hi₀ : i.val < d := by omega
      let j : Fin w := ⟨i.val + 1, by omega⟩
      unfold M
      simp only [hi, ite_true]
      rw [Finset.sum_eq_single j]
      · have hj : j.val < d := hi
        rw [ite_eq_left rfl]
        simp only [Y, ite_eq_left hi₀, ite_eq_left hj]
        change _ = R.eval z * (eulerTheta^[i.val + 1] f) z
        rw [Function.iterate_succ_apply']
      · intro k _ hkj
        have hk : i.val + 1 ≠ k.val := fun h => hkj (Fin.ext h.symm)
        rw [ite_eq_right hk, eval_zero, zero_mul]
      · simp
    · by_cases hi₀ : i.val < d
      · have he : i.val + 1 = d := by omega
        have hθ : eulerTheta (Y i) = eulerTheta^[d] f := by
          simp only [Y, ite_eq_left hi₀]
          rw [← he, Function.iterate_succ_apply']
        simp only [M, ite_eq_right hi, ite_eq_left hi₀, hθ]
        exact hlead z hz
      · simp only [M, Y, hi, hi₀, ite_false, eval_zero, zero_mul, Finset.sum_const_zero]
        simp [eulerTheta_def]
  · by_cases hd : d = 0
    · exact ⟨1, C₀, by simpa only [pow_one, hd, Function.iterate_zero, id_eq] using hlead⟩
    · let j : Fin w := ⟨0, hw₀⟩
      have hj : j.val < d := Nat.pos_of_ne_zero hd
      refine ⟨0, fun i => if i = j then 1 else 0, fun z _ => ?_⟩
      classical
      rw [Finset.sum_eq_single j]
      · simp [Y, hj, j]
      · intro i _ hi
        simp [hi]
      · simp
  · intro hwd'
    let j : Fin w := ⟨d, by omega⟩
    refine ⟨0, fun i => if i = j then 1 else 0, fun z _ => ?_⟩
    classical
    rw [Finset.sum_eq_single j]
    · simp [Y, j]
    · intro i _ hi
      simp [hi]
    · simp

/-- Evaluation of the upper Euler polynomial is the product of shifted parameters. -/
private theorem generalizedThetaA_eval_prod (a : Multiset ℂ) (z : ℂ) :
    (generalizedThetaA a).eval z = (a.map fun x => z + x).prod := by
  unfold generalizedThetaA
  change (evalRingHom z) ((a.map fun x => X + C x).prod) = _
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun x _ => by simp

/-- Successive rising-factorial products differ by the evaluated Euler factor. -/
private theorem pochhammerProduct_succ_by_eval_theta (a : Multiset ℂ) (n : ℕ) :
    pochhammerProduct a (n + 1) = (generalizedThetaA a).eval (n : ℂ) * pochhammerProduct a n := by
  rw [generalizedThetaA_eval_prod, pochhammerProduct, pochhammerProduct, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [pochhammer_succ]
  ring

/-- A unit upper parameter gives the specialized Euler equation. -/
private theorem theta_equation_of_upper_one {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (hb : LowerParametersRegular b) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    let f := generalizedHypergeometric (1 ::ₘ a) b
    let B := generalizedThetaA (b.map fun x => x - 1)
    thetaPoly B f z = z * thetaPoly (generalizedThetaA a) f z + B.eval 0 := by
  dsimp only
  let f := generalizedHypergeometric (1 ::ₘ a) b
  let A := generalizedThetaA a
  let B := generalizedThetaA (b.map fun x => x - 1)
  let c := generalizedHypergeometricCoeff (1 ::ₘ a) b
  change thetaPoly B f z = z * thetaPoly A f z + B.eval 0
  have hB (n : ℕ) : B.eval ((n : ℂ) + 1) = (generalizedThetaA b).eval (n : ℂ) := by
    change (generalizedThetaA (b.map fun x => x - 1)).eval ((n : ℂ) + 1) = _
    rw [generalizedThetaA_eval_prod, generalizedThetaA_eval_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun x _ => by simp
  have hA (n : ℕ) : (generalizedThetaA ((1 : ℂ) ::ₘ a)).eval (n : ℂ) =
      ((n : ℂ) + 1) * A.eval (n : ℂ) := by
    simp only [A, generalizedThetaA, Multiset.map_cons, Multiset.prod_cons, eval_mul,
      eval_add, eval_X, eval_C]
  have hc (n : ℕ) : B.eval ((n : ℂ) + 1) * c (n + 1) = A.eval (n : ℂ) * c n := by
    simp only [c, generalizedHypergeometricCoeff, hB, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pochhammerProduct_succ_by_eval_theta, hA]
    have hn : (↑n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hp : (generalizedThetaA b).eval (n : ℂ) ≠ 0 := by
      intro hp
      have he := pochhammerProduct_succ_by_eval_theta b n
      rw [hp, zero_mul] at he
      exact pochhammerProduct_ne_zero hb (n + 1) he
    field_simp [hn, hnf, hp, pochhammerProduct_ne_zero hb n]
  have hf := hasFPowerSeriesOnBall_generalizedHypergeometric (1 ::ₘ a) b (by simpa using h) hb
  have he := mem_eball_one_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hs := hasSum_thetaPoly hf B he
  have hs' := (hasSum_thetaPoly hf A he).mul_left z
  have hsTail : HasSum (fun n : ℕ => B.eval ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ (n + 1))
      (thetaPoly B f z - B.eval 0) := by
    have ht := (hasSum_nat_add_iff' (f := fun n : ℕ => B.eval (n : ℂ) * c n * z ^ n) 1).2 hs
    simp only [Finset.sum_range_one, Nat.cast_zero, pow_zero, mul_one] at ht
    have hc₀ : c 0 = 1 := by
      simp [c, generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
    simpa only [hc₀, mul_one] using ht
  have hsComp : HasSum (fun n : ℕ => B.eval ((n + 1 : ℕ) : ℂ) * c (n + 1) * z ^ (n + 1))
      (z * thetaPoly A f z) := hs'.congr_fun fun n => by
    rw [Nat.cast_add, Nat.cast_one, hc, pow_succ]
    ring
  exact sub_eq_iff_eq_add.mp (hsTail.unique hsComp)

/-! ### Common parameters for the contiguous family -/

/-- Regularity of a parameter multiset is equivalent to coordinatewise regularity. -/
private theorem regular_parametersOfFin_iff {p : ℕ} (a : Fin p → ℂ) :
    LowerParametersRegular (parametersOfFin a) ↔ ∀ i (n : ℕ), a i ≠ -(n : ℂ) := by
  constructor
  · intro h i
    exact h (a i) (by simp [parametersOfFin])
  · intro h x hx
    obtain ⟨i, rfl⟩ : ∃ i, a i = x := by simpa [parametersOfFin, List.mem_ofFn] using hx
    exact h i

/-- Nontermination is equivalent to absence of exceptional upper parameters. -/
private theorem not_isTerminating_iff_regular (a : Multiset ℂ) :
    ¬ IsTerminating a ↔ LowerParametersRegular a := by
  constructor
  · intro hn x hx n he
    exact hn ⟨x, hx, n, he⟩
  · rintro h ⟨x, hx, n, he⟩
    exact h x hx n he

/-- A finite family of integer shifts has a common lower bound. -/
private theorem exists_minimum_integer_shift {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → ℂ} {x : ℂ} (h : ∀ i, ∃ k : ℤ, f i = x + k) :
    ∃ a : ℂ, (∃ i ∈ S, f i = a) ∧ ∀ i ∈ S, ∃ k : ℕ, f i = a + k := by
  classical
  choose k hk using h
  let r := (S.image k).min' (hS.image k)
  have hr : r ∈ S.image k := Finset.min'_mem _ _
  obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hr
  refine ⟨x + r, ⟨j, hj, by rw [hk j, hjr]⟩, fun i hi => ?_⟩
  have hh : r ≤ k i := Finset.min'_le _ _ (Finset.mem_image_of_mem k hi)
  let n := (k i - r).toNat
  have hn : (n : ℤ) = k i - r := Int.toNat_of_nonneg (sub_nonneg.mpr hh)
  have hcast : (n : ℂ) = (k i : ℂ) - (r : ℂ) := by exact_mod_cast hn
  refine ⟨n, ?_⟩
  rw [hk i, hcast]
  ring

/-- The upper parameter shifts admit a strict common offset. -/
private theorem exists_strict_upper_integer_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℂ} {x : ℂ} (h : ∀ i, ∃ k : ℤ, f i = x + k) :
    ∃ b : ℂ, ∀ i, ∃ k : ℕ, b = f i + ((k + 1 : ℕ) : ℂ) := by
  classical
  choose k hk using h
  let r := (Finset.univ.image k).max' (Finset.univ_nonempty.image k)
  refine ⟨x + (r : ℂ) + 1, fun i => ?_⟩
  have hle : k i ≤ r := Finset.le_max' _ _ (Finset.mem_image_of_mem k (Finset.mem_univ _))
  let n := (r - k i).toNat
  have hn : (n : ℤ) = r - k i := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  have hcast : (n : ℂ) = (r : ℂ) - (k i : ℂ) := by exact_mod_cast hn
  refine ⟨n, ?_⟩
  rw [hk i, Nat.cast_add, Nat.cast_one, hcast]
  ring

/-- The contiguous family admits common lower parameters. -/
private theorem exists_common_lower_parameters {p q : ℕ} {a : Fin (q + 2) → Fin p → ℂ}
    {b : Fin (q + 2) → Fin q → ℂ} (hb : ∀ i, LowerParametersRegular (parametersOfFin (b i)))
    (hc : ∀ i, GeneralizedContiguous (a 0) (a i) (b 0) (b i)) :
    ∃ b₀ : Fin q → ℂ, LowerParametersRegular (parametersOfFin b₀) ∧
      (∀ j, b₀ j ≠ 1) ∧ ∀ i j, ∃ m : ℕ, b₀ j = b i j + m := by
  have hShift (j : Fin q) (i : Fin (q + 2)) : ∃ k : ℤ, b i j = b 0 j + k := by
    obtain ⟨k, hk⟩ := (hc i).2 j
    exact ⟨k, by linear_combination hk⟩
  choose b₀ hb₀ using fun j => exists_strict_upper_integer_shift (hShift j)
  refine ⟨b₀, (regular_parametersOfFin_iff b₀).mpr ?_, ?_, ?_⟩
  · intro j n hn
    obtain ⟨m, hm⟩ := hb₀ j 0
    apply ((regular_parametersOfFin_iff _).mp (hb 0)) j (n + m + 1)
    push_cast at hm ⊢
    linear_combination hn - hm
  · intro j h
    obtain ⟨m, hm⟩ := hb₀ j 0
    apply ((regular_parametersOfFin_iff _).mp (hb 0)) j m
    push_cast at hm
    linear_combination h - hm
  · intro i j
    obtain ⟨m, hm⟩ := hb₀ j i
    exact ⟨m + 1, hm⟩

/-- The contiguous family admits common upper parameters. -/
private theorem exists_common_upper_parameters {p q : ℕ} {a : Fin (q + 2) → Fin p → ℂ}
    {b : Fin (q + 2) → Fin q → ℂ} (hc : ∀ i, GeneralizedContiguous (a 0) (a i) (b 0) (b i))
    (hne : ∃ i, LowerParametersRegular (parametersOfFin (a i))) :
    ∃ a₀ : Fin p → ℂ, LowerParametersRegular (parametersOfFin a₀) ∧
      (∀ i, LowerParametersRegular (parametersOfFin (a i)) →
        ∀ j, ∃ m : ℕ, a i j = a₀ j + m) ∧
      ((∃ i, IsTerminating (parametersOfFin (a i))) → 1 ∈ parametersOfFin a₀) := by
  classical
  let S := Finset.univ.filter fun i => LowerParametersRegular (parametersOfFin (a i))
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hShift (j : Fin p) (i : Fin (q + 2)) : ∃ k : ℤ, a i j = a 0 j + k := by
    obtain ⟨k, hk⟩ := (hc i).1 j
    exact ⟨k, by linear_combination hk⟩
  choose A hA using fun j => exists_minimum_integer_shift hS (hShift j)
  have hRegA : ∀ j (n : ℕ), A j ≠ -(n : ℂ) := by
    intro j n
    obtain ⟨i, hi, hia⟩ := (hA j).1
    have hr := ((regular_parametersOfFin_iff (a i)).mp (Finset.mem_filter.mp hi).2) j n
    rwa [hia] at hr
  by_cases hT : ∃ i, IsTerminating (parametersOfFin (a i))
  · obtain ⟨i, x, hx, n, hxn⟩ := hT
    obtain ⟨j₀, hj₀⟩ : ∃ j, a i j = x := by simpa [parametersOfFin, List.mem_ofFn] using hx
    let a₀ (j : Fin p) := if j = j₀ then (1 : ℂ) else A j
    have h1 (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
      intro h
      have he := congrArg Complex.re h
      norm_num at he
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨a₀, (regular_parametersOfFin_iff a₀).mpr ?_, ?_, fun _ => ?_⟩
    · intro j m
      by_cases hj : j = j₀
      · simpa only [a₀, ite_eq_left hj] using h1 m
      · simpa only [a₀, ite_eq_right hj] using hRegA j m
    · intro k hk j
      by_cases hj : j = j₀
      · subst j
        obtain ⟨u, hu⟩ := hShift j₀ i
        obtain ⟨v, hv⟩ := hShift j₀ k
        let t := v - u - (n : ℤ)
        have ht : a k j₀ = (t : ℂ) := by
          dsimp only [t]
          push_cast
          linear_combination hv - hu + hj₀ + hxn
        have htpos : 0 < t := by
          by_contra ht'
          have htn : 0 ≤ -t := by omega
          have htN : (Int.toNat (-t) : ℤ) = -t := Int.toNat_of_nonneg htn
          apply (regular_parametersOfFin_iff _).mp hk j₀ (Int.toNat (-t))
          exact ht.trans (by exact_mod_cast (show t = -(Int.toNat (-t) : ℤ) by omega))
        let m := (t - 1).toNat
        have hm : (m : ℤ) = t - 1 := Int.toNat_of_nonneg (by omega)
        have hmC : (m : ℂ) = (t : ℂ) - 1 := by exact_mod_cast hm
        refine ⟨m, ?_⟩
        dsimp only [a₀]
        rw [ite_eq_left rfl, ht, hmC]
        ring
      · simpa only [a₀, ite_eq_right hj] using (hA j).2 k (Finset.mem_filter.mpr ⟨by simp, hk⟩)
    · have hJ : a₀ j₀ ∈ parametersOfFin a₀ := by simp [parametersOfFin]
      simpa only [a₀, ite_eq_left rfl] using hJ
  · refine ⟨A, (regular_parametersOfFin_iff A).mpr hRegA, ?_, fun h => (hT h).elim⟩
    exact fun i hi j => (hA j).2 i (Finset.mem_filter.mpr ⟨by simp, hi⟩)

/-- A terminating generalized series agrees with a polynomial. -/
private theorem exists_polynomial_of_terminating {a b : Multiset ℂ}
    (hb : LowerParametersRegular b) (ha : IsTerminating a) :
    ∃ P : ℂ[X], ∀ z, generalizedHypergeometric a b z = P.eval z := by
  obtain ⟨x, hx, m, rfl⟩ := ha
  refine ⟨∑ n ∈ Finset.range (m + 1), C (generalizedHypergeometricCoeff a b n) * X ^ n, fun z => ?_⟩
  rw [generalizedHypergeometric_eq_finite hb hx, generalizedHypergeometricTruncated,
    Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- The generalized series satisfies its Euler equation inside the convergence disk. -/
private theorem generalizedHypergeometric_theta_equation_on_ball {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    thetaPoly (generalizedThetaB b) (generalizedHypergeometric a b) z =
      z * thetaPoly (generalizedThetaA a) (generalizedHypergeometric a b) z := by
  have hr : (1 : ENNReal) ≤ (regularizedHGFunSeries a b).radius := by
    by_cases hc : a.card ≤ b.card
    · rw [Complex.radius_regularizedHGFunSeries_eq_top hc]; exact le_top
    · exact Complex.radius_regularizedHGFunSeries_ge_one (by omega)
  have hz' := Metric.eball_subset_eball hr
    (mem_eball_one_of_norm_lt_one (mem_ball_zero_iff.mp hz))
  have hEq : generalizedHypergeometric a b =ᶠ[𝓝 z]
      fun w => gammaProduct b * regularizedHGFun a b w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [generalizedHypergeometric, regularizedGeneralizedHypergeometric_eq_series
      (mem_ball_zero_iff.mp hw)]
  rw [thetaPoly_congr hEq, thetaPoly_congr hEq, thetaPoly_const_mul, thetaPoly_const_mul]
  have hODE := regularizedHGFun_ode a b (one_pos.trans_le hr) hz'
  rw [generalizedThetaB, generalizedThetaA, hODE]
  ring

/-! ### A common basis on the disk of convergence -/

/-- The chosen parameter family admits a common finite Euler basis. -/
private theorem exists_common_euler_basis {p q : ℕ} (hpq : p ≤ q + 1) {a₀ : Fin p → ℂ}
    {b₀ : Fin q → ℂ} (hb₀ : LowerParametersRegular (parametersOfFin b₀)) (t : Prop)
    (hTerm : t → (1 : ℂ) ∈ parametersOfFin a₀) :
    let f := generalizedHypergeometric (parametersOfFin a₀) (parametersOfFin b₀)
    let U := Metric.ball (0 : ℂ) 1
    ∃ (R : ℂ[X]) (Y : Fin (q + 1) → ℂ → ℂ) (M : Fin (q + 1) → Fin (q + 1) → ℂ[X]),
      R ≠ 0 ∧ (∀ i, AnalyticOnNhd ℂ (Y i) U) ∧
      (∀ i, ∀ z ∈ U, R.eval z * eulerTheta (Y i) z = ∑ j, (M i j).eval z * Y j z) ∧
      HasEulerRepresentation R Y U f ∧
      (t → HasEulerRepresentation R Y U (fun _ => 1)) := by
  dsimp only
  let a := parametersOfFin a₀
  let b := parametersOfFin b₀
  let f := generalizedHypergeometric a b
  let U := Metric.ball (0 : ℂ) 1
  have ha : a.card = p := by simp [a, parametersOfFin]
  have hb : b.card = q := by simp [b, parametersOfFin]
  have hab : a.card ≤ b.card + 1 := by rwa [ha, hb]
  have hf : AnalyticOnNhd ℂ f U :=
    (analyticOnNhd_generalizedHypergeometric_cutPlane hab).mono fun z hz =>
      mem_cutPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  classical
  by_cases ht : t
  · let a' := a.erase 1
    have hae : (1 : ℂ) ::ₘ a' = a := Multiset.cons_erase (hTerm ht)
    have hac : a'.card ≤ b.card := by
      have he := congrArg Multiset.card hae
      rw [Multiset.card_cons] at he
      omega
    let A := generalizedThetaA a'
    let B := generalizedThetaA (b.map (· - 1))
    have hA : A.natDegree ≤ q := by
      dsimp only [A]
      rw [generalizedThetaA_natDegree]
      omega
    have hB : B.natDegree = q := by
      dsimp only [B]
      rw [generalizedThetaA_natDegree, Multiset.card_map, hb]
    have hB₁ : B.coeff q = 1 := hB ▸ (generalizedThetaA_monic _).coeff_natDegree
    have hEq : ∀ z ∈ U, thetaPoly B f z = z * thetaPoly A f z + B.eval 0 := by
      intro z hz
      have he := theta_equation_of_upper_one hac hb₀ hz
      dsimp only at he
      rwa [hae] at he
    obtain ⟨R, Y, M, hR, hY, hM, hF, hC⟩ := exists_euler_basis_of_theta_equation (d := q)
      hA hB.le hB₁ (w := q + 1) (by omega) le_rfl (Nat.succ_pos _) (fun h => by omega) hf hEq
    exact ⟨R, Y, M, hR, hY, hM, hF, fun _ => hC rfl⟩
  · let A := generalizedThetaA a
    let B := generalizedThetaB b
    have hA : A.natDegree ≤ q + 1 := (generalizedThetaA_natDegree _).trans_le (ha ▸ hpq)
    have hB : B.natDegree = q + 1 := by
      dsimp only [B]
      rw [generalizedThetaB_eq_generalizedThetaA, generalizedThetaA_natDegree]
      simp [hb]
    have hBmonic : B.Monic := by
      change (generalizedThetaB b).Monic
      rw [generalizedThetaB_eq_generalizedThetaA]
      exact generalizedThetaA_monic _
    have hB₁ : B.coeff (q + 1) = 1 := hB ▸ hBmonic.coeff_natDegree
    have hEq : ∀ z ∈ U, thetaPoly B f z = z * thetaPoly A f z + 0 := by
      intro z hz
      simpa only [add_zero] using generalizedHypergeometric_theta_equation_on_ball hab hz
    obtain ⟨R, Y, M, hR, hY, hM, hF, -⟩ := exists_euler_basis_of_theta_equation (d := q + 1)
      hA hB.le hB₁ (w := q + 1) le_rfl (by omega) (Nat.succ_pos _) (fun _ => rfl) hf hEq
    exact ⟨R, Y, M, hR, hY, hM, hF, fun h => (ht h).elim⟩

/-- Agreement on the working domain transports an Euler representation. -/
private theorem hasEulerRepresentation_of_eqOn {ι : Type*} [Fintype ι] {R : ℂ[X]}
    {Y : ι → ℂ → ℂ} {U : Set ℂ} {f g : ℂ → ℂ} (h : EqOn f g U)
    (hg : HasEulerRepresentation R Y U g) : HasEulerRepresentation R Y U f := by
  obtain ⟨d, P, hP⟩ := hg
  exact ⟨d, P, fun z hz => by rw [h hz, hP z hz]⟩

end Contiguous

open Contiguous in
/-- Any q+2 contiguous functions are linearly dependent over rational functions. -/
theorem generalizedContiguous_linear_relation {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin (q + 2) → Fin p → ℂ) (b : Fin (q + 2) → Fin q → ℂ)
    (hb : ∀ i, LowerParametersRegular (parametersOfFin (b i)))
    (hc : ∀ i, GeneralizedContiguous (a 0) (a i) (b 0) (b i)) :
    ∃ P : Fin (q + 2) → Polynomial ℂ, (∃ i, P i ≠ 0) ∧
      ∀ z ∈ cutPlane, ∑ i, (P i).eval z *
          generalizedHypergeometric (parametersOfFin (a i)) (parametersOfFin (b i)) z = 0 := by
  classical
  let U := Metric.ball (0 : ℂ) 1
  let F (i : Fin (q + 2)) :=
    generalizedHypergeometric (parametersOfFin (a i)) (parametersOfFin (b i))
  have hp (i : Fin (q + 2)) : (parametersOfFin (a i)).card ≤ (parametersOfFin (b i)).card + 1 := by
    simpa [parametersOfFin] using hpq
  have lift (P : Fin (q + 2) → ℂ[X]) (h : ∀ z ∈ U, ∑ i, (P i).eval z * F i z = 0) :
      ∀ z ∈ cutPlane, ∑ i, (P i).eval z * F i z = 0 := by
    refine eqOn_cutPlane_of_eqOn_disk ?_ analyticOnNhd_const fun z hz =>
      h z (mem_ball_zero_iff.mpr hz)
    refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
    have hP : AnalyticOnNhd ℂ (fun z => (P i).eval z) cutPlane :=
      fun z _ => (Polynomial.differentiable (P i)).analyticAt z
    exact hP.mul (analyticOnNhd_generalizedHypergeometric_cutPlane (hp i))
  suffices hh : ∃ P : Fin (q + 2) → ℂ[X], (∃ i, P i ≠ 0) ∧ ∀ z ∈ U, ∑ i, (P i).eval z * F i z = 0 by
    obtain ⟨P, hP, h⟩ := hh
    exact ⟨P, hP, lift P h⟩
  by_cases ht : ∃ i, LowerParametersRegular (parametersOfFin (a i))
  · obtain ⟨a₀, ha₀, haShift, hOne⟩ := exists_common_upper_parameters hc ht
    obtain ⟨b₀, hb₀, -, hbShift⟩ := exists_common_lower_parameters hb hc
    obtain ⟨R, Y, M, hR, hY, hM, hF, hC⟩ := exists_common_euler_basis hpq hb₀
      (∃ i, IsTerminating (parametersOfFin (a i))) hOne
    have hf : AnalyticOnNhd ℂ
        (generalizedHypergeometric (parametersOfFin a₀) (parametersOfFin b₀)) U :=
      (analyticOnNhd_generalizedHypergeometric_cutPlane (by simpa [parametersOfFin] using hpq)).mono
        fun z hz => mem_cutPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)
    refine exists_polynomial_relation_of_euler_representations (Y := Y) hR (fun i => ?_)
    by_cases haI : LowerParametersRegular (parametersOfFin (a i))
    · obtain ⟨P, hP⟩ := exists_eqOn_thetaPoly_of_parameter_shift hpq ha₀ (hb i) hb₀
        (haShift i haI) (hbShift i)
      exact hasEulerRepresentation_of_eqOn hP
        (hasEulerRepresentation_thetaPoly Metric.isOpen_ball hY M hM hf hF P)
    · have hT : IsTerminating (parametersOfFin (a i)) :=
        not_not.mp fun h => haI ((not_isTerminating_iff_regular _).mp h)
      obtain ⟨P, hP⟩ := exists_polynomial_of_terminating (hb i) hT
      refine hasEulerRepresentation_of_eqOn (fun z hz => ?_) (hasEulerRepresentation_mul_polynomial
        (hC ⟨i, hT⟩) P)
      simp only [F, hP z, mul_one]
  · let Y : Fin (q + 1) → ℂ → ℂ := fun _ _ => 1
    have hC : HasEulerRepresentation (1 : ℂ[X]) Y U (fun _ => 1) := by
      refine ⟨0, fun j => if j = 0 then 1 else 0, fun z _ => ?_⟩
      rw [Finset.sum_eq_single 0]
      · simp [Y]
      · intro j _ hj
        simp [hj]
      · simp
    refine exists_polynomial_relation_of_euler_representations (R := 1) (Y := Y)
      one_ne_zero (fun i => ?_)
    have hT : IsTerminating (parametersOfFin (a i)) := not_not.mp fun h =>
      ht ⟨i, (not_isTerminating_iff_regular _).mp h⟩
    obtain ⟨P, hP⟩ := exists_polynomial_of_terminating (hb i) hT
    refine hasEulerRepresentation_of_eqOn (fun z hz => ?_)
      (hasEulerRepresentation_mul_polynomial hC P)
    simp only [F, hP z, mul_one]

end DLMF.Hypergeometric
