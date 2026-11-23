/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Basic.Equations
public import DLMF.Painleve.Basic.Solutions

import DLMFMathlib.Analysis.Calculus.PolynomialQuotient
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Forms of rational Painlevé solutions (DLMF §32.8)

For a rational solution on a nonempty complex open set, clearing denominators gives a
polynomial identity. The degrees of its terms determine the polynomial part of the
solution in the DLMF normalizations.

## Main results

* `painleveIII_rational_form` (32.8.15): the coprime numerator and denominator have equal degree.
* `painleveIV_rational_form` (32.8.19–32.8.21): the polynomial part is one of
  `0`, `-2z`, and `-(2/3)z`, with a strictly proper rational remainder.
* `painleveV_rational_form` (32.8.27): the polynomial part is affine for `δ = -1/2`,
  with a strictly proper rational remainder.

The remainder may vanish. A nonzero remainder has numerator degree strictly less
than the denominator degree.
-/

public noncomputable section

open Polynomial Set Filter
open scoped Topology

namespace DLMF.Painleve

/-- A rational function on a set has a coprime presentation with denominator nonzero there. -/
private lemma IsRationalOn.exists_isCoprime {w : ℂ → ℂ} {U : Set ℂ}
    (hrat : IsRationalOn w U) :
    ∃ p q : ℂ[X], IsCoprime p q ∧ ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z := by
  obtain ⟨p, q, hpq⟩ := hrat
  obtain ⟨P, Q, hP, hQ, hcop⟩ := extract_gcd p q
  set g := gcd p q
  refine ⟨P, Q, (gcd_isUnit_iff _ _).mp hcop, fun z hz => ?_⟩
  obtain ⟨hq, hv⟩ := hpq z hz
  rw [hQ, eval_mul] at hq
  refine ⟨right_ne_zero_of_mul hq, ?_⟩
  rw [hv, hP, hQ, eval_mul, eval_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul hq)]

/-- Derivatives of a rational presentation on an open set after clearing denominators. -/
private lemma derivatives_of_rational_presentation {p q : ℂ[X]} {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hw : ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z) :
    let A := p.derivative * q - p * q.derivative
    let B := A.derivative * q - C 2 * A * q.derivative
    ∀ z ∈ U, deriv w z = A.eval z / q.eval z ^ 2 ∧
      HasDerivAt (deriv w) (B.eval z / q.eval z ^ 3) z := by
  dsimp only
  let A := p.derivative * q - p * q.derivative
  have hd (z : ℂ) (hz : z ∈ U) : deriv w z = A.eval z / q.eval z ^ 2 := by
    have he : w =ᶠ[𝓝 z] fun t => p.eval t / q.eval t ^ 1 := by
      filter_upwards [hU.mem_nhds hz] with t ht
      simpa only [pow_one] using (hw t ht).2
    have hquot := (p.hasDerivAt_eval_div_pow q 1 (hw z hz).1).congr_of_eventuallyEq he
    simpa only [A, Nat.cast_one, map_one, one_mul] using hquot.deriv
  refine fun z hz => ⟨hd z hz, ?_⟩
  have he : deriv w =ᶠ[𝓝 z] fun t => A.eval t / q.eval t ^ 2 := by
    filter_upwards [hU.mem_nhds hz] with t ht using hd t ht
  exact (A.hasDerivAt_eval_div_pow q 2 (hw z hz).1).congr_of_eventuallyEq he

/-- Subtracting a polynomial multiple of the denominator preserves coprimality and
separates the polynomial part of a rational presentation. -/
private lemma rational_presentation_sub_mul {p q : ℂ[X]} {w : ℂ → ℂ} {U : Set ℂ}
    (hcop : IsCoprime p q) (hw : ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z)
    (L : ℂ[X]) :
    IsCoprime (p - L * q) q ∧
      ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = L.eval z + (p - L * q).eval z / q.eval z := by
  constructor
  · apply IsCoprime.of_add_mul_right_left (z := L)
    rwa [sub_add_cancel]
  · intro z hz
    obtain ⟨hq, he⟩ := hw z hz
    refine ⟨hq, ?_⟩
    rw [he, eval_sub, eval_mul]
    field_simp
    ring

/-! ## Third Painlevé equation -/

/-- After clearing denominators, a rational solution of the normalized third Painlevé
equation gives a polynomial identity on the whole plane. -/
private lemma painleveIII_rational_identity {p q : ℂ[X]} {α β : ℂ} {w : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (h : IsPainleveIIIOn α β 1 (-1) w U)
    (hw : ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z) :
    let A := p.derivative * q - p * q.derivative
    let B := A.derivative * q - C 2 * A * q.derivative
    X * (p ^ 4 - q ^ 4) =
      X * p * B - X * A ^ 2 + p * q * A - p * q * (C α * p ^ 2 + C β * q ^ 2) := by
  dsimp only
  apply eq_of_infinite_eval_eq
  obtain ⟨w₀, hw₀⟩ := hne
  refine (infinite_of_mem_nhds w₀ (hU.mem_nhds hw₀)).mono fun z hz => ?_
  change _ = _
  obtain ⟨hq, he⟩ := hw z hz
  have hp : p.eval z ≠ 0 := fun hp => h.w_ne_zero z hz (by rw [he, hp, zero_div])
  have hz0 := h.ne_zero z hz
  obtain ⟨hd, hd2⟩ := derivatives_of_rational_presentation hU hw z hz
  have hov := hd2.unique (h.ode.hasDerivAt_deriv z hz)
  rw [he, hd, painleveIIIRhs] at hov
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X]
  field_simp [hq, hp, hz0] at hov
  simp only [eval_mul, eval_sub, eval_C] at hov
  linear_combination -hov

/-- In the cleared third Painlevé equation, unequal degrees would leave a unique
term of highest degree in the difference of fourth powers. -/
private lemma natDegree_eq_of_painleveIII_identity {p q : ℂ[X]} {α β : ℂ}
    (h : let A := p.derivative * q - p * q.derivative
         let B := A.derivative * q - C 2 * A * q.derivative
         X * (p ^ 4 - q ^ 4) =
           X * p * B - X * A ^ 2 + p * q * A - p * q * (C α * p ^ 2 + C β * q ^ 2)) :
    p.natDegree = q.natDegree := by
  by_contra hne
  let m := p.natDegree
  let n := q.natDegree
  change m ≠ n at hne
  let A := p.derivative * q - p * q.derivative
  let B := A.derivative * q - C 2 * A * q.derivative
  change X * (p ^ 4 - q ^ 4) =
    X * p * B - X * A ^ 2 + p * q * A - p * q * (C α * p ^ 2 + C β * q ^ 2) at h
  have hA : A.natDegree ≤ m + n := by
    have hh : A.natDegree ≤ m + n - 1 := by
      simpa only [A, map_one, one_mul] using
        natDegree_derivative_mul_sub_C_mul_mul_derivative_le p q 1
    exact hh.trans (Nat.sub_le _ _)
  have hB : B.natDegree ≤ m + n + n :=
    (natDegree_derivative_mul_sub_C_mul_mul_derivative_le A q 2).trans (by omega)
  have h₁ : (X * p * B).natDegree ≤ 1 + m + (m + n + n) :=
    natDegree_mul_le_of_le (by simpa using (natDegree_mul_le (p := (X : ℂ[X])) (q := p))) hB
  have h₂ : (X * A ^ 2).natDegree ≤ 1 + 2 * (m + n) :=
    natDegree_mul_le_of_le (by simp) (natDegree_pow_le_of_le 2 hA)
  have h₃ : (p * q * A).natDegree ≤ m + n + (m + n) :=
    natDegree_mul_le_of_le natDegree_mul_le hA
  have h₄ : (p * q * (C α * p ^ 2 + C β * q ^ 2)).natDegree ≤ m + n + max (2 * m) (2 * n) := by
    apply natDegree_mul_le_of_le natDegree_mul_le
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (le_max_left _ _))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (le_max_right _ _))
  have hR : (X * p * B - X * A ^ 2 + p * q * A - p * q * (C α * p ^ 2 + C β * q ^ 2)).natDegree
      ≤ 4 * max m n := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le (h₁.trans (by omega)) (h₂.trans (by omega))
      · exact h₃.trans (by omega)
    · exact h₄.trans (by omega)
  have hne' : p ^ 4 - q ^ 4 ≠ 0 := by
    intro hz
    have he := congrArg natDegree (sub_eq_zero.mp hz)
    rw [natDegree_pow, natDegree_pow] at he
    change 4 * m = 4 * n at he
    omega
  have hL : (p ^ 4 - q ^ 4).natDegree = 4 * max m n := by
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_pow, natDegree_pow]; omega),
        natDegree_pow, max_eq_right hmn.le]
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow, natDegree_pow]; omega),
        natDegree_pow, max_eq_left hnm.le]
  rw [← h, mul_comm X, natDegree_mul_X hne', hL] at hR
  omega

/-- DLMF 32.8.15: with `γ = 1`, `δ = -1`, every rational solution of `PIII` is `P_m/Q_m` with
polynomials `P_m`, `Q_m` of the same degree `m` and without common zeros. -/
@[dlmf 32.8.E15]
theorem painleveIII_rational_form {α β : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hrat : IsRationalOn w U) (h : IsPainleveIIIOn α β 1 (-1) w U) :
    ∃ (m : ℕ) (P Q : ℂ[X]), P.natDegree = m ∧ Q.natDegree = m ∧ IsCoprime P Q ∧
      ∀ z ∈ U, Q.eval z ≠ 0 ∧ w z = P.eval z / Q.eval z := by
  obtain ⟨p, q, hcop, hw⟩ := hrat.exists_isCoprime
  exact ⟨q.natDegree, p, q, natDegree_eq_of_painleveIII_identity
    (painleveIII_rational_identity hU hne h hw), rfl, hcop, hw⟩

/-! ## Fourth Painlevé equation -/

/-- The polynomial balance of the fourth Painlevé equation for a rational solution. -/
private lemma painleveIV_rational_identity {p q : ℂ[X]} {α β : ℂ} {w : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (h : IsPainleveIVOn α β w U)
    (hw : ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z) :
    let A := p.derivative * q - p * q.derivative
    let B := A.derivative * q - C 2 * A * q.derivative
    p ^ 2 * (p + 2 * X * q) * (3 * p + 2 * X * q) =
      2 * p * B - A ^ 2 + C (4 * α) * p ^ 2 * q ^ 2 - C (2 * β) * q ^ 4 := by
  dsimp only
  apply eq_of_infinite_eval_eq
  obtain ⟨z₀, hz₀⟩ := hne
  refine (infinite_of_mem_nhds z₀ (hU.mem_nhds hz₀)).mono fun z hz => ?_
  change _ = _
  obtain ⟨hq, he⟩ := hw z hz
  have hp : p.eval z ≠ 0 := fun hp => h.w_ne_zero z hz (by rw [he, hp, zero_div])
  obtain ⟨hd, hd2⟩ := derivatives_of_rational_presentation hU hw z hz
  have hov := hd2.unique (h.ode.hasDerivAt_deriv z hz)
  rw [he, hd, painleveIVRhs] at hov
  rw [show 2 * (p.eval z / q.eval z) = 2 * p.eval z / q.eval z by ring] at hov
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
  field_simp [hq, hp] at hov
  simp only [eval_mul, eval_sub, eval_C] at hov
  linear_combination -hov

/-- In the cleared fourth Painlevé equation, the top-degree product forces one of the
two nonzero slopes, except when the original quotient is already strictly proper. -/
private lemma exists_proper_painleveIV_remainder {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {α β : ℂ}
    (h : let A := p.derivative * q - p * q.derivative
         let B := A.derivative * q - C 2 * A * q.derivative
         p ^ 2 * (p + 2 * X * q) * (3 * p + 2 * X * q) =
           2 * p * B - A ^ 2 + C (4 * α) * p ^ 2 * q ^ 2 - C (2 * β) * q ^ 4) :
    ∃ c : ℂ, (c = 0 ∨ c = -2 ∨ c = -2 / 3) ∧
      (p - C c * X * q = 0 ∨ (p - C c * X * q).natDegree < q.natDegree) := by
  by_cases hlt : p.natDegree < q.natDegree
  · exact ⟨0, Or.inl rfl, Or.inr (by simpa using hlt)⟩
  let m := p.natDegree
  let n := q.natDegree
  let A := p.derivative * q - p * q.derivative
  let B := A.derivative * q - C 2 * A * q.derivative
  let F := p + 2 * X * q
  let G := 3 * p + 2 * X * q
  have hF (hf : F = 0 ∨ F.natDegree < n) :
      ∃ c : ℂ, (c = 0 ∨ c = -2 ∨ c = -2 / 3) ∧
        (p - C c * X * q = 0 ∨ (p - C c * X * q).natDegree < q.natDegree) := by
    refine ⟨-2, Or.inr (Or.inl rfl), ?_⟩
    simpa only [map_neg, C_ofNat, neg_mul, sub_neg_eq_add, F] using hf
  have hG (hg : G = 0 ∨ G.natDegree < n) :
      ∃ c : ℂ, (c = 0 ∨ c = -2 ∨ c = -2 / 3) ∧
        (p - C c * X * q = 0 ∨ (p - C c * X * q).natDegree < q.natDegree) := by
    refine ⟨-2 / 3, Or.inr (Or.inr rfl), ?_⟩
    rw [show p - C (-2 / 3) * X * q = C (1 / 3) * G by
      change _ = C (1 / 3) * (C 3 * p + C 2 * X * q)
      calc
        _ = C (1 / 3 * 3) * p + C (1 / 3 * 2) * X * q := by
          rw [show (1 / 3 * 3 : ℂ) = 1 by ring, map_one, one_mul,
            show (-2 / 3 : ℂ) = -(1 / 3 * 2) by ring, map_neg]
          ring
        _ = _ := by simp only [map_mul]; ring]
    exact hg.imp (fun h => by rw [h, mul_zero]) (fun h =>
      (natDegree_C_mul_le _ _).trans_lt h)
  by_cases hzF : F = 0
  · exact hF (Or.inl hzF)
  by_cases hzG : G = 0
  · exact hG (Or.inl hzG)
  have hA : A.natDegree ≤ m + n := by
    have hh : A.natDegree ≤ m + n - 1 := by
      simpa only [A, map_one, one_mul] using
        natDegree_derivative_mul_sub_C_mul_mul_derivative_le p q 1
    exact hh.trans (Nat.sub_le _ _)
  have hB : B.natDegree ≤ m + n + n :=
    (natDegree_derivative_mul_sub_C_mul_mul_derivative_le A q 2).trans (by omega)
  have h₂ : (2 * p * B).natDegree ≤ 2 * m + 2 * n := by
    exact (natDegree_mul_le_of_le (natDegree_C_mul_le 2 p) hB).trans (by omega)
  have h₃ : (A ^ 2).natDegree ≤ 2 * m + 2 * n :=
    (natDegree_pow_le_of_le 2 hA).trans (by omega)
  have h₄ : (C (4 * α) * p ^ 2 * q ^ 2).natDegree ≤ 2 * m + 2 * n :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans natDegree_pow_le) natDegree_pow_le
  have h₅ : (C (2 * β) * q ^ 4).natDegree ≤ 2 * m + 2 * n :=
    ((natDegree_C_mul_le _ _).trans natDegree_pow_le).trans (by omega)
  have hsum : F.natDegree + G.natDegree ≤ 2 * n := by
    have hR : (2 * p * B - A ^ 2 + C (4 * α) * p ^ 2 * q ^ 2 -
        C (2 * β) * q ^ 4).natDegree ≤ 2 * m + 2 * n :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le h₂ h₃)) h₄)) h₅)
    change p ^ 2 * F * G = _ at h
    rw [← h, natDegree_mul (mul_ne_zero (pow_ne_zero _ hp) hzF) hzG,
      natDegree_mul (pow_ne_zero _ hp) hzF, natDegree_pow] at hR
    omega
  by_cases hsmall : F.natDegree < n
  · exact hF (Or.inr hsmall)
  apply hG
  right
  by_contra! hnG
  have hmax : (G - C 3 * F).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))
  have hlin : G - C 3 * F = C (-4) * (q * X) := by
    dsimp only [F, G]
    rw [C_ofNat, map_neg, C_ofNat]
    ring
  rw [hlin, natDegree_C_mul (by norm_num : (-4 : ℂ) ≠ 0), natDegree_mul_X hq] at hmax
  omega

/-- Corrected form of DLMF 32.8.19–32.8.21. On a nonempty open set, a rational
solution of `PIV` is `cz + P/Q`, where `c ∈ {0, -2, -2/3}` and `P, Q`
are coprime. The remainder is zero or has numerator degree strictly less than
the denominator degree. -/
@[dlmf 32.8.E19 "corrected degree bound: strictly proper remainder",
  dlmf 32.8.E20 "corrected degree bound: strictly proper remainder",
  dlmf 32.8.E21 "corrected degree bound: strictly proper remainder"]
theorem painleveIV_rational_form {α β : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hrat : IsRationalOn w U) (h : IsPainleveIVOn α β w U) :
    ∃ (n : ℕ) (P Q : ℂ[X]) (c : ℂ), (c = 0 ∨ c = -2 ∨ c = -2 / 3) ∧ Q.natDegree = n ∧
      (P = 0 ∨ P.natDegree < n) ∧ IsCoprime P Q ∧
      ∀ z ∈ U, Q.eval z ≠ 0 ∧ w z = c * z + P.eval z / Q.eval z := by
  obtain ⟨p, q, hcop, hw⟩ := hrat.exists_isCoprime
  obtain ⟨z, hz⟩ := hne
  have hp : p ≠ 0 := by
    intro hp
    exact h.w_ne_zero z hz (by rw [(hw z hz).2, hp, eval_zero, zero_div])
  have hq : q ≠ 0 := fun hq => (hw z hz).1 (by rw [hq, eval_zero])
  obtain ⟨c, hc, hdeg⟩ := exists_proper_painleveIV_remainder hp hq
    (painleveIV_rational_identity hU ⟨z, hz⟩ h hw)
  obtain ⟨hpq, hform⟩ := rational_presentation_sub_mul hcop hw (C c * X)
  exact ⟨q.natDegree, p - C c * X * q, q, c, hc, rfl, hdeg, hpq, fun x hx => by
    simpa only [eval_mul, eval_C, eval_X] using hform x hx⟩

/-! ## Fifth Painlevé equation -/

/-- The polynomial balance of the fifth Painlevé equation with `δ = -1/2`. -/
private lemma painleveV_rational_identity {p q : ℂ[X]} {α β γ : ℂ} {w : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (h : IsPainleveVOn α β γ (-1 / 2) w U)
    (hw : ∀ z ∈ U, q.eval z ≠ 0 ∧ w z = p.eval z / q.eval z) :
    let A := p.derivative * q - p * q.derivative
    let B := A.derivative * q - C 2 * A * q.derivative
    C (2 * α) * (p - q) ^ 3 * p ^ 2 - X ^ 2 * p ^ 2 * (p + q) * q ^ 2 =
      2 * X ^ 2 * p * (p - q) * B - X ^ 2 * (3 * p - q) * A ^ 2 +
        2 * X * p * (p - q) * q * A - C (2 * β) * (p - q) ^ 3 * q ^ 2 -
        C (2 * γ) * X * p ^ 2 * (p - q) * q ^ 2 := by
  dsimp only
  apply eq_of_infinite_eval_eq
  obtain ⟨z₀, hz₀⟩ := hne
  refine (infinite_of_mem_nhds z₀ (hU.mem_nhds hz₀)).mono fun z hz => ?_
  change _ = _
  obtain ⟨hq, he⟩ := hw z hz
  have hp : p.eval z ≠ 0 := fun hp => h.w_ne_zero z hz (by rw [he, hp, zero_div])
  have hpq : p.eval z - q.eval z ≠ 0 := fun h' =>
    h.w_ne_one z hz (he.trans (div_eq_one_iff_eq hq |>.mpr (sub_eq_zero.mp h')))
  obtain ⟨hd, hd2⟩ := derivatives_of_rational_presentation hU hw z hz
  have hov := hd2.unique (h.ode.hasDerivAt_deriv z hz)
  rw [he, hd, painleveVRhs] at hov
  rw [show 2 * (p.eval z / q.eval z) = 2 * p.eval z / q.eval z by ring,
    show p.eval z / q.eval z - 1 = (p.eval z - q.eval z) / q.eval z by field_simp] at hov
  have hz0 := h.ne_zero z hz
  simp only [eval_sub, eval_mul] at hov
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
  field_simp [hq, hp, hpq, hz0] at hov
  simp only [eval_C] at hov
  linear_combination -hov

/-- With `δ = -1/2`, growth faster than linear in the fifth Painlevé equation first
forces `α = 0`, and then leaves the `δ` term unbalanced. -/
private lemma natDegree_le_of_painleveV_identity {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {α β γ : ℂ}
    (h : let A := p.derivative * q - p * q.derivative
         let B := A.derivative * q - C 2 * A * q.derivative
         C (2 * α) * (p - q) ^ 3 * p ^ 2 - X ^ 2 * p ^ 2 * (p + q) * q ^ 2 =
           2 * X ^ 2 * p * (p - q) * B - X ^ 2 * (3 * p - q) * A ^ 2 +
             2 * X * p * (p - q) * q * A - C (2 * β) * (p - q) ^ 3 * q ^ 2 -
             C (2 * γ) * X * p ^ 2 * (p - q) * q ^ 2) :
    p.natDegree ≤ q.natDegree + 1 := by
  by_contra! hlarge
  let m := p.natDegree
  let n := q.natDegree
  change n + 1 < m at hlarge
  have hnm : n < m := by omega
  let A := p.derivative * q - p * q.derivative
  let B := A.derivative * q - C 2 * A * q.derivative
  let V := p - q
  let S := p + q
  let N := 1 + 3 * m + 2 * n
  have hV : V.natDegree = m := natDegree_sub_eq_left_of_natDegree_lt hnm
  have hS : S.natDegree = m := natDegree_add_eq_left_of_natDegree_lt hnm
  have hV₀ : V ≠ 0 := fun he => by rw [he, natDegree_zero] at hV; omega
  have hS₀ : S ≠ 0 := fun he => by rw [he, natDegree_zero] at hS; omega
  have hT : (3 * p - q).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le 3 p) hnm.le)
  have hA : A.natDegree ≤ m + n - 1 := by
    simpa only [A, map_one, one_mul] using
      natDegree_derivative_mul_sub_C_mul_mul_derivative_le p q 1
  have hB : B.natDegree ≤ m + n + n - 1 :=
    (natDegree_derivative_mul_sub_C_mul_mul_derivative_le A q 2).trans (by omega)
  have hX : (X : ℂ[X]).natDegree ≤ 1 := by simp
  have hXX : (X ^ 2 : ℂ[X]).natDegree ≤ 2 := by simp
  have hp₂ : (p ^ 2).natDegree ≤ 2 * m := natDegree_pow_le
  have hq₂ : (q ^ 2).natDegree ≤ 2 * n := natDegree_pow_le
  have hV₃ : (V ^ 3).natDegree ≤ 3 * m := natDegree_pow_le_of_le 3 hV.le
  have h₁ : (2 * X ^ 2 * p * V * B).natDegree ≤ N := by
    have hh := natDegree_mul_le_of_le (natDegree_C_mul_le 2 (X ^ 2) |>.trans hXX)
      (le_refl m)
    have hh' := natDegree_mul_le_of_le hh hV.le
    exact (natDegree_mul_le_of_le hh' hB).trans (by dsimp only [N]; omega)
  have h₂ : (X ^ 2 * (3 * p - q) * A ^ 2).natDegree ≤ N :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le hXX hT)
      (natDegree_pow_le_of_le 2 hA)).trans (by dsimp only [N]; omega)
  have h₃ : (2 * X * p * V * q * A).natDegree ≤ N := by
    have hh := natDegree_mul_le_of_le (natDegree_C_mul_le 2 X |>.trans hX) (le_refl m)
    have hh' := natDegree_mul_le_of_le (natDegree_mul_le_of_le hh hV.le) (le_refl n)
    exact (natDegree_mul_le_of_le hh' hA).trans (by dsimp only [N]; omega)
  have h₄ : (C (2 * β) * V ^ 3 * q ^ 2).natDegree ≤ N :=
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hV₃) hq₂).trans (by
      dsimp only [N]; omega)
  have h₅ : (C (2 * γ) * X * p ^ 2 * V * q ^ 2).natDegree ≤ N := by
    have hh := natDegree_mul_le_of_le ((natDegree_C_mul_le (2 * γ) X).trans hX) hp₂
    exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hh hV.le) hq₂).trans (by
      dsimp only [N]; omega)
  let D := X ^ 2 * p ^ 2 * S * q ^ 2
  have hD : D.natDegree = N + 1 := by
    dsimp only [D, N]
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hp)) hS₀) (pow_ne_zero _ hq),
      natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hp)) hS₀,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hp),
      natDegree_pow, natDegree_pow, natDegree_pow, natDegree_X, hS]
    omega
  have hR : (C (2 * α) * V ^ 3 * p ^ 2 - D).natDegree ≤ N := by
    change C (2 * α) * V ^ 3 * p ^ 2 - D = _ at h
    rw [h]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h₁ h₂)) h₃))
      h₄)) h₅)
  by_cases hα : α = 0
  · rw [hα, mul_zero, map_zero, zero_mul, zero_mul, zero_sub, natDegree_neg, hD] at hR
    omega
  have hC : C (2 * α) ≠ 0 := C_ne_zero.mpr (mul_ne_zero (by norm_num) hα)
  have hL : (C (2 * α) * V ^ 3 * p ^ 2).natDegree = 5 * m := by
    rw [natDegree_mul (mul_ne_zero hC (pow_ne_zero _ hV₀)) (pow_ne_zero _ hp),
      natDegree_C_mul (mul_ne_zero (by norm_num) hα), natDegree_pow, natDegree_pow, hV]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hD, hL]; dsimp only [N]; omega), hL] at hR
  dsimp only [N] at hR
  omega

/-- Corrected form of DLMF 32.8.27. With `δ = -1/2`, a rational solution of
`PV` on a nonempty open set is `λz + μ + P/Q` for constants `λ, μ` and
coprime `P, Q`. The remainder is zero or has numerator degree strictly less
than the denominator degree. -/
@[dlmf 32.8.E27 "corrected degree bound: strictly proper remainder"]
theorem painleveV_rational_form {α β γ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hrat : IsRationalOn w U) (h : IsPainleveVOn α β γ (-1 / 2) w U) :
    ∃ (n : ℕ) (P Q : ℂ[X]) (l μ : ℂ), Q.natDegree = n ∧
      (P = 0 ∨ P.natDegree < n) ∧ IsCoprime P Q ∧
      ∀ z ∈ U, Q.eval z ≠ 0 ∧ w z = l * z + μ + P.eval z / Q.eval z := by
  obtain ⟨p, q, hcop, hw⟩ := hrat.exists_isCoprime
  obtain ⟨z, hz⟩ := hne
  have hp : p ≠ 0 := by
    intro hp
    exact h.w_ne_zero z hz (by rw [(hw z hz).2, hp, eval_zero, zero_div])
  have hq : q ≠ 0 := fun hq => (hw z hz).1 (by rw [hq, eval_zero])
  have hdeg := natDegree_le_of_painleveV_identity hp hq
    (painleveV_rational_identity hU ⟨z, hz⟩ h hw)
  have hquot : (p / q).natDegree ≤ 1 := by
    by_cases he : p / q = 0
    · simp [he]
    have hd := degree_add_div hq (not_lt.mp (mt (Polynomial.div_eq_zero_iff hq).2 he))
    rw [degree_eq_natDegree hq, degree_eq_natDegree he, degree_eq_natDegree hp,
      ← Nat.cast_add] at hd
    have hn : q.natDegree + (p / q).natDegree = p.natDegree := WithBot.coe_eq_coe.mp hd
    omega
  obtain ⟨l, μ, hL⟩ := exists_eq_X_add_C_of_natDegree_le_one hquot
  have hr : p - (p / q) * q = p % q := sub_eq_iff_eq_add.mpr (EuclideanDomain.mod_add_div' _ _).symm
  obtain ⟨hpq, hform⟩ := rational_presentation_sub_mul hcop hw (p / q)
  rw [hr] at hpq hform
  refine ⟨q.natDegree, p % q, q, l, μ, rfl, ?_, hpq, fun x hx => ?_⟩
  · by_cases hzero : p % q = 0
    · exact Or.inl hzero
    · exact Or.inr (natDegree_lt_natDegree hzero (degree_mod_lt p hq))
  · simpa only [hL, eval_add, eval_mul, eval_C, eval_X] using hform x hx

end DLMF.Painleve
