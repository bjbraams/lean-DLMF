/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.WignerSymbols.SixJ
import DLMF.WignerSymbols.SixJDefinition
import DLMF.Gamma.Pochhammer
import DLMF.Hypergeometric.Basic.Pochhammer
public import DLMF.GeneralizedHypergeometric.Basic.ParametersAndSeries
public import DLMF.WignerSymbols.Basic.Definitions

/-!
# Bargmann–Shelepin coordinates and all finite hypergeometric forms

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§§6.2–6.5, (6.28)–(6.120). Permuting the four face sums and three
quadrilateral sums specifies all 144 Regge transformations.

## Main definitions

* `alpha`: the four triangular sums for labels `(a,b,c,d,e,f)` and symbol `{a b e; d c f}`,
  Rao–Lakshminarayanan (6.26).
* `beta`: the three quadrilateral sums, Rao–Lakshminarayanan (6.27).
* `labels`: the inverse linear parameter map on the hyperplane `Σα=Σβ`, Rao–Lakshminarayanan
  (6.100)–(6.120).
* `array`: the nonnegative integer Bargmann–Shelepin array at admissible labels,
  Rao–Lakshminarayanan (6.61)–(6.67).

## Main results

* `labels_alpha_beta`: recovering the six spins from the seven sums, Rao–Lakshminarayanan
  (6.100)–(6.120).
* `sum_alpha_eq_sum_beta`: the sums of the two coordinate blocks agree, Rao–Lakshminarayanan
  (6.100)–(6.120).
* `alpha_labels`: the inverse gives the prescribed triangular coordinates on the balanced
  hyperplane, Rao–Lakshminarayanan (6.100)–(6.120).
* `beta_labels`: the inverse gives the prescribed quadrilateral coordinates on the balanced
  hyperplane, Rao–Lakshminarayanan (6.100)–(6.120).
* `array_rectangle`: opposite rectangle sums coincide in the Bargmann–Shelepin array,
  Rao–Lakshminarayanan (6.61)–(6.67).
* `isNatQ_array`: the twelve factorial arguments in the triangle coefficients are the array entries.
* `wigner6j_permute`: the four triangle factors combine as the factorial product over the array.
* `isAdmissible6j_permute`: the 144 parameter actions preserve admissibility, Rao–Lakshminarayanan
  (6.100)–(6.120).
* `wigner6j_set_one`: all three set-I representations, choosing any minimal quadrilateral sum,
  Rao–Lakshminarayanan (6.28), (6.31)–(6.42).
* `wigner6j_set_two`: all four set-II representations, choosing any maximal triangular sum,
  Rao–Lakshminarayanan (6.29), (6.47)–(6.56).
-/

public noncomputable section
open Complex Finset DLMF.Hypergeometric
namespace DLMF.WignerSymbols.SixJCoordinates

/-- The four triangular sums for labels `(a,b,c,d,e,f)` and symbol `{a b e; d c f}`,
Rao–Lakshminarayanan (6.26). -/
@[expose]
def alpha (v : Fin 6 → ℚ) : Fin 4 → ℚ :=
  ![v 0 + v 1 + v 4, v 2 + v 3 + v 4,
    v 0 + v 2 + v 5, v 1 + v 3 + v 5]

/-- The three quadrilateral sums, Rao–Lakshminarayanan (6.27). -/
@[expose]
def beta (v : Fin 6 → ℚ) : Fin 3 → ℚ :=
  ![v 0 + v 1 + v 2 + v 3, v 0 + v 3 + v 4 + v 5, v 1 + v 2 + v 4 + v 5]

/-- The inverse linear parameter map on the hyperplane `Σα=Σβ`,
Rao–Lakshminarayanan (6.100)–(6.120). -/
@[expose]
def labels (α : Fin 4 → ℚ) (β : Fin 3 → ℚ) : Fin 6 → ℚ :=
  ![(α 0 + α 2 - β 2) / 2, (α 0 + α 3 - β 1) / 2,
    (α 1 + α 2 - β 1) / 2, (α 1 + α 3 - β 2) / 2,
    (α 0 + α 1 - β 0) / 2, (α 2 + α 3 - β 0) / 2]

/-- The nonnegative integer Bargmann–Shelepin array at admissible labels,
Rao–Lakshminarayanan (6.61)–(6.67). -/
@[expose]
def array (v : Fin 6 → ℚ) (i : Fin 4) (k : Fin 3) : ℚ := beta v k - alpha v i

/-- The four explicit triangular sums of Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem alpha_def (v : Fin 6 → ℚ) : alpha v =
    ![v 0 + v 1 + v 4, v 2 + v 3 + v 4,
      v 0 + v 2 + v 5, v 1 + v 3 + v 5] := rfl

/-- The three explicit quadrilateral sums of Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem beta_def (v : Fin 6 → ℚ) : beta v =
    ![v 0 + v 1 + v 2 + v 3, v 0 + v 3 + v 4 + v 5, v 1 + v 2 + v 4 + v 5] := rfl

/-- The inverse-map formula of Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem labels_def (α : Fin 4 → ℚ) (β : Fin 3 → ℚ) : labels α β =
    ![(α 0 + α 2 - β 2) / 2, (α 0 + α 3 - β 1) / 2,
      (α 1 + α 2 - β 1) / 2, (α 1 + α 3 - β 2) / 2,
      (α 0 + α 1 - β 0) / 2, (α 2 + α 3 - β 0) / 2] := rfl

/-- Each array entry is a quadrilateral sum minus a triangular sum, Rao–Lakshminarayanan
(6.61)–(6.67). -/
theorem array_def (v : Fin 6 → ℚ) (i : Fin 4) (k : Fin 3) :
    array v i k = beta v k - alpha v i := rfl

/-- Recovering the six spins from the seven sums, Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem labels_alpha_beta (v : Fin 6 → ℚ) : labels (alpha v) (beta v) = v := by
  funext i
  fin_cases i <;> simp [labels, alpha, beta] <;> ring

/-- The sums of the two coordinate blocks agree, Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem sum_alpha_eq_sum_beta (v : Fin 6 → ℚ) : ∑ i, alpha v i = ∑ k, beta v k := by
  simp [alpha, beta, Fin.sum_univ_succ]
  ring

/-- The inverse gives the prescribed triangular coordinates on the balanced hyperplane,
Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem alpha_labels (α : Fin 4 → ℚ) (β : Fin 3 → ℚ)
    (h : ∑ i, α i = ∑ k, β k) : alpha (labels α β) = α := by
  have h' : α 0 + α 1 + α 2 + α 3 = β 0 + β 1 + β 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using h
  funext i
  fin_cases i <;> simp [alpha, labels] <;> linarith

/-- The inverse gives the prescribed quadrilateral coordinates on the balanced hyperplane,
Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem beta_labels (α : Fin 4 → ℚ) (β : Fin 3 → ℚ)
    (h : ∑ i, α i = ∑ k, β k) : beta (labels α β) = β := by
  have h' : α 0 + α 1 + α 2 + α 3 = β 0 + β 1 + β 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using h
  funext i
  fin_cases i <;> simp [beta, labels] <;> linarith

/-- Opposite rectangle sums coincide in the Bargmann–Shelepin array,
Rao–Lakshminarayanan (6.61)–(6.67). -/
theorem array_rectangle (v : Fin 6 → ℚ) (i l : Fin 4) (j k : Fin 3) :
    array v i j + array v l k = array v i k + array v l j := by
  simp only [array]
  ring

/-- The twelve factorial arguments in the triangle coefficients are the array entries. -/
private theorem isAdmissible6j_iff_array (v : Fin 6 → ℚ) :
    IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) ↔
      ∀ i : Fin 4, ∀ k : Fin 3, IsNatQ (array v i k) := by
  simp only [IsAdmissible6j, IsTriad, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    array, alpha, beta, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  ring_nf
  tauto

/-- Admissible angular momenta give nonnegative integer array entries,
Rao–Lakshminarayanan (6.61)–(6.67). -/
theorem isNatQ_array (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    (i : Fin 4) (k : Fin 3) : IsNatQ (array v i k) := by
  exact (isAdmissible6j_iff_array v).mp hv i k

/-- The four triangle factors combine as the factorial product over the array. -/
private lemma triangleDelta_product (v : Fin 6 → ℚ) :
    triangleDelta (v 0) (v 1) (v 4) * triangleDelta (v 0) (v 2) (v 5) *
      triangleDelta (v 3) (v 1) (v 5) * triangleDelta (v 3) (v 2) (v 4) =
      Real.sqrt ((∏ i, ∏ k, ratFactorial (array v i k)) /
        (∏ i, ratFactorial (alpha v i + 1))) := by
  simp only [triangleDelta]
  rw [← Real.sqrt_mul (by unfold ratFactorial; positivity),
    ← Real.sqrt_mul (by unfold ratFactorial; positivity),
    ← Real.sqrt_mul (by unfold ratFactorial; positivity)]
  congr 1
  simp [Fin.prod_univ_succ, array, alpha, beta]
  ring_nf

/-- The Racah summand uses the triangular and quadrilateral coordinates separately. -/
private lemma racahTerm6j_eq_coordinate_product (v : Fin 6 → ℚ) (s : ℕ) :
    racahTerm6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) s =
      (-1 : ℝ) ^ s * ((s + 1).factorial : ℝ) *
        (∏ i, ratInvFactorial (s - alpha v i)) * (∏ k, ratInvFactorial (beta v k - s)) := by
  simp [racahTerm6j, alpha, beta, Fin.prod_univ_succ]
  ring_nf

/-- Arbitrary independent block permutations preserve the 6-j symbol,
Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem wigner6j_permute (v : Fin 6 → ℚ) (ρ : Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin 3)) :
    let w := labels (alpha v ∘ ρ) (beta v ∘ π)
    wigner6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) =
      wigner6j (w 0) (w 1) (w 4) (w 3) (w 2) (w 5) := by
  let w := labels (alpha v ∘ ρ) (beta v ∘ π)
  have hsum : ∑ i, (alpha v ∘ ρ) i = ∑ k, (beta v ∘ π) k :=
    (Equiv.sum_comp ρ (alpha v)).trans
      ((sum_alpha_eq_sum_beta v).trans (Equiv.sum_comp π (beta v)).symm)
  have hα (i) : alpha w i = alpha v (ρ i) := congrFun (alpha_labels _ _ hsum) i
  have hβ (k) : beta w k = beta v (π k) := congrFun (beta_labels _ _ hsum) k
  have had : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) ↔
      IsAdmissible6j (w 0) (w 1) (w 4) (w 3) (w 2) (w 5) := by
    simp only [isAdmissible6j_iff_array, array, hα, hβ]
    exact ⟨fun h i k => h (ρ i) (π k), fun h i k => by
      simpa using h (ρ.symm i) (π.symm k)⟩
  by_cases hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5)
  · have hw := had.mp hv
    have hproduct : (∏ i, ∏ k, ratFactorial (array w i k)) =
        ∏ i, ∏ k, ratFactorial (array v i k) := by
      simp only [array, hα, hβ]
      calc
        _ = ∏ i, ∏ k, ratFactorial (beta v k - alpha v (ρ i)) :=
          Finset.prod_congr rfl (fun i _ => Equiv.prod_comp π _)
        _ = _ := Equiv.prod_comp ρ (fun i => ∏ k, ratFactorial (beta v k - alpha v i))
    have htriangle := triangleDelta_product w
    rw [hproduct, show (∏ i, ratFactorial (alpha w i + 1)) = ∏ i, ratFactorial (alpha v i + 1) from
      by
        simp only [hα]
        exact Equiv.prod_comp ρ (fun i => ratFactorial (alpha v i + 1))] at htriangle
    have hracah (n : ℕ) :
        racahTerm6j (w 0) (w 1) (w 4) (w 3) (w 2) (w 5) n =
          racahTerm6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) n := by
      simp only [racahTerm6j_eq_coordinate_product, hα, hβ]
      rw [Equiv.prod_comp ρ (fun i => ratInvFactorial (n - alpha v i)),
        Equiv.prod_comp π (fun k => ratInvFactorial (beta v k - n))]
    let N := ⌊v 0 + v 1 + v 3 + v 2⌋.toNat + ⌊w 0 + w 1 + w 3 + w 2⌋.toNat
    change wigner6j _ _ _ _ _ _ = wigner6j (w 0) (w 1) (w 4) (w 3) (w 2) (w 5)
    unfold wigner6j
    simp only [ite_eq_left hv, ite_eq_left hw]
    rw [sum_racahTerm6j_extend hv N (Nat.le_add_right _ _),
      sum_racahTerm6j_extend hw N (Nat.le_add_left _ _),
      triangleDelta_product v, htriangle]
    simp only [hracah]
  · exact (wigner6j_of_not hv).trans (wigner6j_of_not (mt had.mpr hv)).symm

/-- The 144 parameter actions preserve admissibility, Rao–Lakshminarayanan (6.100)–(6.120). -/
theorem isAdmissible6j_permute (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    (ρ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 3)) :
    let w := labels (alpha v ∘ ρ) (beta v ∘ π)
    IsAdmissible6j (w 0) (w 1) (w 4) (w 3) (w 2) (w 5) := by
  have hsum : ∑ i, (alpha v ∘ ρ) i = ∑ k, (beta v ∘ π) k := by
    exact (Equiv.sum_comp ρ (alpha v)).trans
      ((sum_alpha_eq_sum_beta v).trans (Equiv.sum_comp π (beta v)).symm)
  change IsAdmissible6j _ _ _ _ _ _
  refine (isAdmissible6j_iff_array (labels (alpha v ∘ ρ) (beta v ∘ π))).mpr fun i k => ?_
  unfold array
  rw [alpha_labels _ _ hsum, beta_labels _ _ hsum]
  exact isNatQ_array v hv (ρ i) (π k)

/-- The sum of an admissible triad is a natural number in the rationals. -/
private theorem isNatQ_triad_sum {x y z : ℚ} (h : IsTriad x y z) : IsNatQ (x + y + z) :=
  ((h.1.add h.2.1).add h.2.2).of_eq (by ring)

/-- Each lower 6j coordinate is a natural number in the rationals. -/
private theorem isNatQ_alpha (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5)) (i : Fin 4) :
    IsNatQ (alpha v i) := by
  fin_cases i
  · exact isNatQ_triad_sum hv.1
  · exact (isNatQ_triad_sum hv.2.2.2).of_eq (by simp [alpha]; ring)
  · exact isNatQ_triad_sum hv.2.1
  · exact (isNatQ_triad_sum hv.2.2.1).of_eq (by simp [alpha]; ring)

/-- Each upper 6j coordinate is a natural number in the rationals. -/
private theorem isNatQ_beta (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5)) (j : Fin 3) :
    IsNatQ (beta v j) := by
  refine ((isNatQ_array v hv 0 j).add (isNatQ_alpha v hv 0)).of_eq ?_
  simp [array]

/-- The Racah summand in integer triangular and quadrilateral coordinates. -/
private def coordinateTerm (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (s : ℕ) : ℂ :=
  (-1 : ℂ) ^ s * ((s + 1).factorial : ℂ) *
    (∏ i, (ratInvFactorial ((s : ℚ) - a i) : ℂ)) *
    ∏ j, (ratInvFactorial ((b j : ℚ) - s) : ℂ)

/-- The four triangle coefficients in the order used by the hypergeometric forms. -/
private def triangleProduct (v : Fin 6 → ℚ) : ℝ :=
  triangleDelta (v 0) (v 1) (v 4) * triangleDelta (v 2) (v 3) (v 4) *
    triangleDelta (v 0) (v 2) (v 5) * triangleDelta (v 1) (v 3) (v 5)

/-- The triangle factor is symmetric in its first two arguments. -/
private theorem triangleDelta_comm (x y z : ℚ) : triangleDelta x y z = triangleDelta y x z := by
  simp only [triangleDelta_def]
  congr 1
  ring_nf

/-- Racah’s formula expressed through its integer coordinates. -/
private theorem wigner6j_eq_coordinate_sum (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    (ha : ∀ i, (a i : ℚ) = alpha v i) (hb : ∀ j, (b j : ℚ) = beta v j) :
    (wigner6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) : ℂ) =
      (triangleProduct v : ℂ) * ∑ s ∈ range (b 0 + 1), coordinateTerm a b s := by
  have hβ : v 0 + v 1 + v 3 + v 2 = (b 0 : ℚ) := by rw [hb, beta]; simp; ring
  have hT : triangleDelta (v 0) (v 1) (v 4) * triangleDelta (v 0) (v 2) (v 5) *
      triangleDelta (v 3) (v 1) (v 5) * triangleDelta (v 3) (v 2) (v 4) = triangleProduct v := by
    rw [triangleDelta_comm (v 3) (v 1), triangleDelta_comm (v 3) (v 2)]
    unfold triangleProduct
    ring
  rw [wigner6j, ite_eq_left hv, hβ, Int.floor_natCast, Int.toNat_natCast, hT, ofReal_mul,
    ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [racahTerm6j_eq_coordinate_product]
  simp only [coordinateTerm, ← ha, ← hb, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one,
    ofReal_natCast, ofReal_prod]

/-- A summand below a lower coordinate vanishes. -/
private theorem coordinateTerm_eq_zero_of_lt (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    {s : ℕ} (i : Fin 4) (h : s < a i) : coordinateTerm a b s = 0 := by
  unfold coordinateTerm
  have hz : (∏ i, (ratInvFactorial ((s : ℚ) - a i) : ℂ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ratInvFactorial_of_neg (sub_neg.2 (by exact_mod_cast h)), ofReal_zero]
  rw [hz, mul_zero, zero_mul]

/-- A summand above an upper coordinate vanishes. -/
private theorem coordinateTerm_eq_zero_of_gt (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    {s : ℕ} (j : Fin 3) (h : b j < s) : coordinateTerm a b s = 0 := by
  unfold coordinateTerm
  have hz : (∏ j, (ratInvFactorial ((b j : ℚ) - s) : ℂ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [ratInvFactorial_of_neg (sub_neg.2 (by exact_mod_cast h)), ofReal_zero]
  rw [hz, mul_zero]

/-- Pochhammer symbol of a positive integer as a factorial quotient. -/
private theorem pochhammer_one_add_nat_factorial (n r : ℕ) :
    pochhammer (1 + (n : ℂ)) r = ((n + r).factorial : ℂ) / n.factorial := by
  induction r with
  | zero => simp [pochhammer_zero, Nat.factorial_ne_zero]
  | succ r ih =>
    rw [pochhammer_succ, ih, show n + (r + 1) = n + r + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

/-- Factorial of an increased index via a rising factorial. -/
private theorem factorial_add_eq_pochhammer (n r : ℕ) :
    ((n + r).factorial : ℂ) = (n.factorial : ℂ) * pochhammer (1 + (n : ℂ)) r := by
  rw [pochhammer_one_add_nat_factorial]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Reciprocal factorial of an increased index via a rising factorial. -/
private theorem invFactorial_add_eq_pochhammer (n r : ℕ) :
    (ratInvFactorial ((n : ℚ) + (r : ℚ)) : ℂ) =
      ((n.factorial : ℂ) * pochhammer (1 + (n : ℂ)) r)⁻¹ := by
  rw [← Nat.cast_add, ratInvFactorial_natCast, ofReal_inv, ofReal_natCast,
    ← factorial_add_eq_pochhammer]

/-- The product of two equal powers of −1 is one. -/
private theorem neg_one_pow_mul_self (r : ℕ) : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Reciprocal factorial of a decreased index via a negative-parameter rising factorial. -/
private theorem invFactorial_sub_eq_pochhammer (n r : ℕ) :
    (ratInvFactorial ((n : ℚ) - (r : ℚ)) : ℂ) =
      (-1 : ℂ) ^ r * pochhammer (-(n : ℂ)) r / n.factorial := by
  rw [DLMF.Gamma.pochhammer_neg_nat_eq]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr, ← Nat.cast_sub hr, ratInvFactorial_natCast, ofReal_inv, ofReal_natCast,
      ← mul_div_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))]
  · rw [ite_eq_right hr, mul_zero, zero_div, ratInvFactorial_of_neg, ofReal_zero]
    exact sub_neg.2 (by exact_mod_cast Nat.lt_of_not_ge hr)

/-- Factorial of a decreased index via a negative-parameter rising factorial. -/
private theorem factorial_sub_eq_pochhammer (n r : ℕ) (hr : r ≤ n) :
    ((n - r).factorial : ℂ) = (-1 : ℂ) ^ r * n.factorial / pochhammer (-(n : ℂ)) r := by
  have hne (s : ℕ) : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hr]
  field_simp [hne n, hne (n - r), pow_ne_zero r (by norm_num : (-1 : ℂ) ≠ 0)]

/-- The parameter multiset of a finite family gives the corresponding indexed Pochhammer product.
-/
private theorem pochhammerProduct_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (r : ℕ) :
    pochhammerProduct (parametersOfFin a) r = ∏ i, pochhammer (a i) r := by
  simp [pochhammerProduct, parametersOfFin, List.map_ofFn, List.prod_ofFn]

/-- Removing one index gives the product over the remaining parameters. -/
private theorem pochhammerProduct_erase {p : ℕ} (i : Fin p) (a : Fin p → ℂ) (r : ℕ) :
    pochhammerProduct ((univ.erase i).val.map a) r =
      ∏ j ∈ univ.erase i, pochhammer (a j) r := by
  unfold pochhammerProduct
  rw [Multiset.map_map]
  rfl

/-- The Racah anchor term at the chosen quadrilateral sum. -/
private def setOneFactor (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (k : Fin 3) : ℂ :=
  (-1 : ℂ) ^ b k * ((b k + 1).factorial : ℂ) /
    ((∏ i, ((b k - a i).factorial : ℂ)) * ∏ j ∈ univ.erase k, ((b j - b k).factorial : ℂ))

/-- Series coefficient for the first set of hypergeometric parameters. -/
private def setOneCoefficient (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (k : Fin 3) (r : ℕ) : ℂ :=
  (∏ i, pochhammer (-((b k - a i : ℕ) : ℂ)) r) /
    ((pochhammer (-((b k + 1 : ℕ) : ℂ)) r *
      ∏ j ∈ univ.erase k, pochhammer (1 + ((b j - b k : ℕ) : ℂ)) r) * (r.factorial : ℂ))

/-- Reverse the summation at the minimal quadrilateral sum. -/
private theorem coordinateTerm_setOne (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (k : Fin 3) (r : ℕ)
    (ha : ∀ i, a i ≤ b k) (hb : ∀ j, b k ≤ b j) (hr : r ≤ b k) :
    coordinateTerm a b (b k - r) = setOneFactor a b k * setOneCoefficient a b k r := by
  have hA_i (i : Fin 4) : ((b k - r : ℕ) : ℚ) - a i = ((b k - a i : ℕ) : ℚ) - r := by
    rw [Nat.cast_sub hr, Nat.cast_sub (ha i)]
    ring
  have hA : (∏ i, (ratInvFactorial (((b k - r : ℕ) : ℚ) - a i) : ℂ)) =
      (∏ i, pochhammer (-((b k - a i : ℕ) : ℂ)) r) / ∏ i, ((b k - a i).factorial : ℂ) := by
    have hs : ((-1 : ℂ) ^ r) ^ 4 = 1 := by
      calc
        _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by ring
        _ = _ := by rw [neg_one_pow_mul_self, one_mul]
    simp_rw [hA_i, invFactorial_sub_eq_pochhammer, Finset.prod_div_distrib,
      Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs, one_mul]
  have hB_j (j : Fin 3) : (b j : ℚ) - ((b k - r : ℕ) : ℚ) = ((b j - b k : ℕ) : ℚ) + r := by
    rw [Nat.cast_sub hr, Nat.cast_sub (hb j)]
    ring
  have hB : (∏ j, (ratInvFactorial ((b j : ℚ) - ((b k - r : ℕ) : ℚ)) : ℂ)) =
      ((∏ j ∈ univ.erase k, ((b j - b k).factorial : ℂ)) *
        ∏ j ∈ univ.erase k, pochhammer (1 + ((b j - b k : ℕ) : ℂ)) r)⁻¹ * (r.factorial : ℂ)⁻¹ := by
    rw [← Finset.prod_erase_mul univ (fun j =>
      (ratInvFactorial ((b j : ℚ) - ((b k - r : ℕ) : ℚ)) : ℂ)) (mem_univ k)]
    rw [show (b k : ℚ) - ((b k - r : ℕ) : ℚ) = r by rw [Nat.cast_sub hr]; ring,
      ratInvFactorial_natCast, ofReal_inv, ofReal_natCast]
    simp_rw [hB_j, invFactorial_add_eq_pochhammer, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib]
  have hN : (-1 : ℂ) ^ (b k - r) * ((b k - r + 1).factorial : ℂ) =
      (-1 : ℂ) ^ b k * ((b k + 1).factorial : ℂ) / pochhammer (-((b k + 1 : ℕ) : ℂ)) r := by
    rw [show b k - r + 1 = b k + 1 - r by omega, factorial_sub_eq_pochhammer _ _ (by omega),
      ← mul_div_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
  unfold coordinateTerm setOneFactor setOneCoefficient
  rw [hN, hA, hB]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The Racah anchor term at the chosen triangular sum. -/
private def setTwoFactor (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (l : Fin 4) : ℂ :=
  (-1 : ℂ) ^ a l * ((a l + 1).factorial : ℂ) /
    ((∏ i ∈ univ.erase l, ((a l - a i).factorial : ℂ)) * ∏ j, ((b j - a l).factorial : ℂ))

/-- Series coefficient for the second set of hypergeometric parameters. -/
private def setTwoCoefficient (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (l : Fin 4) (r : ℕ) : ℂ :=
  (pochhammer (1 + ((a l + 1 : ℕ) : ℂ)) r * ∏ j, pochhammer (-((b j - a l : ℕ) : ℂ)) r) /
    ((∏ i ∈ univ.erase l, pochhammer (1 + ((a l - a i : ℕ) : ℂ)) r) * (r.factorial : ℂ))

/-- Translate the summation from the maximal triangular sum. -/
private theorem coordinateTerm_setTwo (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (l : Fin 4) (r : ℕ)
    (ha : ∀ i, a i ≤ a l) (hb : ∀ j, a l ≤ b j) :
    coordinateTerm a b (a l + r) = setTwoFactor a b l * setTwoCoefficient a b l r := by
  have hA_i (i : Fin 4) : ((a l + r : ℕ) : ℚ) - a i = ((a l - a i : ℕ) : ℚ) + r := by
    rw [Nat.cast_add, Nat.cast_sub (ha i)]
    ring
  have hA : (∏ i, (ratInvFactorial (((a l + r : ℕ) : ℚ) - a i) : ℂ)) =
      ((∏ i ∈ univ.erase l, ((a l - a i).factorial : ℂ)) *
        ∏ i ∈ univ.erase l, pochhammer (1 + ((a l - a i : ℕ) : ℂ)) r)⁻¹ * (r.factorial : ℂ)⁻¹ := by
    rw [← Finset.prod_erase_mul univ (fun i =>
      (ratInvFactorial (((a l + r : ℕ) : ℚ) - a i) : ℂ)) (mem_univ l)]
    rw [show ((a l + r : ℕ) : ℚ) - a l = r by rw [Nat.cast_add]; ring,
      ratInvFactorial_natCast, ofReal_inv, ofReal_natCast]
    simp_rw [hA_i, invFactorial_add_eq_pochhammer, Finset.prod_inv_distrib,
      Finset.prod_mul_distrib]
  have hB_j (j : Fin 3) : (b j : ℚ) - ((a l + r : ℕ) : ℚ) = ((b j - a l : ℕ) : ℚ) - r := by
    rw [Nat.cast_add, Nat.cast_sub (hb j)]
    ring
  have hB : (∏ j, (ratInvFactorial ((b j : ℚ) - ((a l + r : ℕ) : ℚ)) : ℂ)) =
      ((-1 : ℂ) ^ r * ∏ j, pochhammer (-((b j - a l : ℕ) : ℂ)) r) /
        ∏ j, ((b j - a l).factorial : ℂ) := by
    have hs : ((-1 : ℂ) ^ r) ^ 3 = (-1 : ℂ) ^ r := by
      rw [show 3 = 2 + 1 by norm_num, pow_add, pow_two, neg_one_pow_mul_self, pow_one, one_mul]
    simp_rw [hB_j, invFactorial_sub_eq_pochhammer, Finset.prod_div_distrib,
      Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs]
  calc
    _ = setTwoFactor a b l * setTwoCoefficient a b l r * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by
      unfold coordinateTerm setTwoFactor setTwoCoefficient
      rw [hA, hB, pow_add, show a l + r + 1 = a l + 1 + r by omega, factorial_add_eq_pochhammer]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [neg_one_pow_mul_self, mul_one]


/-- Terms outside the indicated triangular and quadrilateral bounds vanish. -/
private theorem coordinateSum_support (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) (i : Fin 4) (j : Fin 3)
    (h : b j ≤ b 0) :
    ∑ s ∈ range (b 0 + 1), coordinateTerm a b s =
      ∑ s ∈ Icc (a i) (b j), coordinateTerm a b s := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro s hs
    have hs' := (Finset.mem_Icc.mp hs).2
    exact Finset.mem_range.mpr (by omega)
  · intro s _ hs
    by_cases hlt : s < a i
    · exact coordinateTerm_eq_zero_of_lt a b i hlt
    · have hgt : b j < s := by simp only [Finset.mem_Icc] at hs; omega
      exact coordinateTerm_eq_zero_of_gt a b j hgt

/-- Reverse an inclusive interval sum by counting down from its upper endpoint. -/
private theorem sum_Icc_reflected (f : ℕ → ℂ) (A B : ℕ) (h : A ≤ B) :
    ∑ s ∈ Icc A B, f s = ∑ r ∈ range (B - A + 1), f (B - r) := by
  symm
  refine Finset.sum_bij' (fun r _ => B - r) (fun s _ => B - s) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr
    apply Finset.mem_Icc.mpr
    omega
  · intro s hs
    have hs' := Finset.mem_Icc.mp hs
    apply Finset.mem_range.mpr
    omega
  · intro r hr
    simp only [Finset.mem_range] at hr
    omega
  · intro s hs
    have hs' := Finset.mem_Icc.mp hs
    omega
  · intro r _
    rfl

/-- Translate an inclusive interval sum to a range starting at zero. -/
private theorem sum_Icc_translated (f : ℕ → ℂ) (A B : ℕ) (h : A ≤ B) :
    ∑ s ∈ Icc A B, f s = ∑ r ∈ range (B - A + 1), f (A + r) := by
  symm
  refine Finset.sum_bij' (fun r _ => A + r) (fun s _ => s - A) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr
    apply Finset.mem_Icc.mpr
    omega
  · intro s hs
    have hs' := Finset.mem_Icc.mp hs
    apply Finset.mem_range.mpr
    omega
  · intro r _
    omega
  · intro s hs
    have hs' := Finset.mem_Icc.mp hs
    omega
  · intro r _
    rfl

/-- Adding a singleton parameter extracts one Pochhammer factor. -/
private theorem pochhammerProduct_singleton_add (c : ℂ) (b : Multiset ℂ) (r : ℕ) :
    pochhammerProduct ({c} + b) r = pochhammer c r * pochhammerProduct b r := by
  simp [pochhammerProduct]

/-- Identification of the first coefficient with a generalized hypergeometric coefficient. -/
private theorem setOneCoefficient_eq_generalizedCoeff (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    (k : Fin 3) (ha : ∀ i, a i ≤ b k) (hb : ∀ j, b k ≤ b j) (r : ℕ) :
    setOneCoefficient a b k r =
      generalizedHypergeometricCoeff
        (parametersOfFin (fun i : Fin 4 => (((a i : ℚ) - b k : ℚ) : ℂ)))
        ({((-(b k : ℚ) - 1 : ℚ) : ℂ)} +
          ((univ.erase k).val.map (fun j => (((1 : ℚ) + b j - b k : ℚ) : ℂ)))) r := by
  simp only [setOneCoefficient, generalizedHypergeometricCoeff, pochhammerProduct_parametersOfFin,
    pochhammerProduct_singleton_add, pochhammerProduct_erase]
  push_cast
  simp_rw [Nat.cast_sub (ha _), Nat.cast_sub (hb _), neg_sub, add_sub_assoc]
  rw [show -(↑(b k : ℕ) + 1 : ℂ) = -(b k : ℂ) - 1 by ring]

/-- Identification of the second coefficient with a generalized hypergeometric coefficient. -/
private theorem setTwoCoefficient_eq_generalizedCoeff (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    (l : Fin 4) (ha : ∀ i, a i ≤ a l) (hb : ∀ j, a l ≤ b j) (r : ℕ) :
    setTwoCoefficient a b l r =
      generalizedHypergeometricCoeff
        ({(((a l : ℚ) + 2 : ℚ) : ℂ)} +
          parametersOfFin (fun j : Fin 3 => (((a l : ℚ) - b j : ℚ) : ℂ)))
        ((univ.erase l).val.map (fun i => (((1 : ℚ) + a l - a i : ℚ) : ℂ))) r := by
  simp only [setTwoCoefficient, generalizedHypergeometricCoeff, pochhammerProduct_singleton_add,
    pochhammerProduct_parametersOfFin, pochhammerProduct_erase]
  push_cast
  simp_rw [Nat.cast_sub (ha _), Nat.cast_sub (hb _), neg_sub, add_sub_assoc]
  rw [show (1 : ℂ) + ((a l : ℂ) + 1) = (a l : ℂ) + 2 by ring]

/-- Rational factorial after subtracting a natural index. -/
private theorem ratFactorial_sub_natCast {m n : ℕ} (h : n ≤ m) :
    ratFactorial ((m : ℚ) - n) = ((m - n).factorial : ℝ) := by
  rw [← Nat.cast_sub h, ratFactorial_natCast]

/-- Real expression for the first hypergeometric prefactor. -/
private theorem setOneFactor_eq_real (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    (k : Fin 3) (ha : ∀ i, a i ≤ b k) (hb : ∀ j, b k ≤ b j) :
    ((signPow (b k : ℚ) * ratFactorial ((b k : ℚ) + 1) /
      ((∏ i, ratFactorial ((b k : ℚ) - a i)) * ∏ j ∈ univ.erase k,
        ratFactorial ((b j : ℚ) - b k)) : ℝ) : ℂ) = setOneFactor a b k := by
  rw [show (b k : ℚ) + 1 = ((b k + 1 : ℕ) : ℚ) by push_cast; rfl]
  simp only [setOneFactor, signPow_natCast, ratFactorial_natCast, ratFactorial_sub_natCast (ha _),
    ratFactorial_sub_natCast (hb _), ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_one, ofReal_natCast, ofReal_prod]

/-- Real expression for the second hypergeometric prefactor. -/
private theorem setTwoFactor_eq_real (a : Fin 4 → ℕ) (b : Fin 3 → ℕ)
    (l : Fin 4) (ha : ∀ i, a i ≤ a l) (hb : ∀ j, a l ≤ b j) :
    ((signPow (a l : ℚ) * ratFactorial ((a l : ℚ) + 1) /
      ((∏ i ∈ univ.erase l, ratFactorial ((a l : ℚ) - a i)) * ∏ j,
        ratFactorial ((b j : ℚ) - a l)) : ℝ) : ℂ) = setTwoFactor a b l := by
  rw [show (a l : ℚ) + 1 = ((a l + 1 : ℕ) : ℚ) by push_cast; rfl]
  simp only [setTwoFactor, signPow_natCast, ratFactorial_natCast, ratFactorial_sub_natCast (ha _),
    ratFactorial_sub_natCast (hb _), ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_one, ofReal_natCast, ofReal_prod]

/-- Every lower coordinate is bounded above by every upper coordinate. -/
private theorem coordinate_le {v : Fin 6 → ℚ}
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    {a : Fin 4 → ℕ} {b : Fin 3 → ℕ}
    (ha : ∀ i, (a i : ℚ) = alpha v i) (hb : ∀ j, (b j : ℚ) = beta v j)
    (i : Fin 4) (j : Fin 3) : a i ≤ b j := by
  have h := (isNatQ_array v hv i j).nonneg
  rw [array, ← ha i, ← hb j] at h
  exact_mod_cast sub_nonneg.mp h

/-- All three set-I representations, choosing any minimal quadrilateral sum,
Rao–Lakshminarayanan (6.28), (6.31)–(6.42).
The truncation includes all nonzero terms even if another upper parameter terminates first. -/
theorem wigner6j_set_one (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    (k : Fin 3) (hk : ∀ j, beta v k ≤ beta v j) :
    (wigner6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) : ℂ) =
      ((triangleDelta (v 0) (v 1) (v 4) * triangleDelta (v 2) (v 3) (v 4) *
        triangleDelta (v 0) (v 2) (v 5) * triangleDelta (v 1) (v 3) (v 5) *
        signPow (beta v k) * ratFactorial (beta v k + 1) /
          ((∏ i, ratFactorial (beta v k - alpha v i)) *
            ∏ j ∈ univ.erase k, ratFactorial (beta v j - beta v k)) : ℝ) : ℂ) *
        generalizedHypergeometricTruncated ⌊beta v k - alpha v 0⌋.toNat
          (parametersOfFin (fun i : Fin 4 => ((alpha v i - beta v k : ℚ) : ℂ)))
          ({((-beta v k - 1 : ℚ) : ℂ)} +
            ((univ.erase k).val.map (fun j => ((1 + beta v j - beta v k : ℚ) : ℂ)))) 1 := by
  let a (i : Fin 4) := ⌊alpha v i⌋.toNat
  let b (j : Fin 3) := ⌊beta v j⌋.toNat
  have ha (i : Fin 4) : (a i : ℚ) = alpha v i := (isNatQ_alpha v hv i).floor_toNat
  have hb (j : Fin 3) : (b j : ℚ) = beta v j := (isNatQ_beta v hv j).floor_toNat
  have hk' (j : Fin 3) : b k ≤ b j := by
    have he : (b k : ℚ) ≤ b j := by simpa only [hb] using hk j
    exact_mod_cast he
  have hAB (i : Fin 4) : a i ≤ b k := coordinate_le hv ha hb i k
  have hN : ⌊beta v k - alpha v 0⌋.toNat = b k - a 0 := by
    rw [← hb k, ← ha 0, ← Nat.cast_sub (hAB 0), Int.floor_natCast, Int.toNat_natCast]
  let U := parametersOfFin (fun i : Fin 4 => ((alpha v i - beta v k : ℚ) : ℂ))
  let L : Multiset ℂ := {((-beta v k - 1 : ℚ) : ℂ)} +
    ((univ.erase k).val.map (fun j => ((1 + beta v j - beta v k : ℚ) : ℂ)))
  change _ = _ * generalizedHypergeometricTruncated _ U L 1
  have hsum : (∑ r ∈ range (b k - a 0 + 1), coordinateTerm a b (b k - r)) =
      setOneFactor a b k *
        generalizedHypergeometricTruncated ⌊beta v k - alpha v 0⌋.toNat U L 1 := by
    simp only [generalizedHypergeometricTruncated, hN, one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ b k := by have := Finset.mem_range.mp hr; omega
    rw [coordinateTerm_setOne a b k r hAB hk' hr',
      setOneCoefficient_eq_generalizedCoeff a b k hAB hk']
    simp only [U, L, ha, hb]
  have hP := setOneFactor_eq_real a b k hAB hk'
  simp only [ha, hb] at hP
  rw [wigner6j_eq_coordinate_sum v hv a b ha hb, coordinateSum_support a b 0 k (hk' 0),
    sum_Icc_reflected _ _ _ (hAB 0), hsum, ← hP]
  simp only [triangleProduct, ofReal_mul, ofReal_div]
  ring

/-- All four set-II representations, choosing any maximal triangular sum,
Rao–Lakshminarayanan (6.29), (6.47)–(6.56). -/
theorem wigner6j_set_two (v : Fin 6 → ℚ)
    (hv : IsAdmissible6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5))
    (l : Fin 4) (hl : ∀ i, alpha v i ≤ alpha v l) :
    (wigner6j (v 0) (v 1) (v 4) (v 3) (v 2) (v 5) : ℂ) =
      ((triangleDelta (v 0) (v 1) (v 4) * triangleDelta (v 2) (v 3) (v 4) *
        triangleDelta (v 0) (v 2) (v 5) * triangleDelta (v 1) (v 3) (v 5) *
        signPow (alpha v l) * ratFactorial (alpha v l + 1) /
          ((∏ i ∈ univ.erase l, ratFactorial (alpha v l - alpha v i)) *
            ∏ j, ratFactorial (beta v j - alpha v l)) : ℝ) : ℂ) *
        generalizedHypergeometricTruncated ⌊beta v 0 - alpha v l⌋.toNat
          ({((alpha v l + 2 : ℚ) : ℂ)} +
            parametersOfFin (fun j : Fin 3 => ((alpha v l - beta v j : ℚ) : ℂ)))
          ((univ.erase l).val.map (fun i => ((1 + alpha v l - alpha v i : ℚ) : ℂ))) 1 := by
  let a (i : Fin 4) := ⌊alpha v i⌋.toNat
  let b (j : Fin 3) := ⌊beta v j⌋.toNat
  have ha (i : Fin 4) : (a i : ℚ) = alpha v i := (isNatQ_alpha v hv i).floor_toNat
  have hb (j : Fin 3) : (b j : ℚ) = beta v j := (isNatQ_beta v hv j).floor_toNat
  have hl' (i : Fin 4) : a i ≤ a l := by
    have he : (a i : ℚ) ≤ a l := by simpa only [ha] using hl i
    exact_mod_cast he
  have hAB (j : Fin 3) : a l ≤ b j := coordinate_le hv ha hb l j
  have hN : ⌊beta v 0 - alpha v l⌋.toNat = b 0 - a l := by
    rw [← hb 0, ← ha l, ← Nat.cast_sub (hAB 0), Int.floor_natCast, Int.toNat_natCast]
  let U : Multiset ℂ := {((alpha v l + 2 : ℚ) : ℂ)} +
    parametersOfFin (fun j : Fin 3 => ((alpha v l - beta v j : ℚ) : ℂ))
  let L : Multiset ℂ := (univ.erase l).val.map (fun i => ((1 + alpha v l - alpha v i : ℚ) : ℂ))
  change _ = _ * generalizedHypergeometricTruncated _ U L 1
  have hsum : (∑ r ∈ range (b 0 - a l + 1), coordinateTerm a b (a l + r)) =
      setTwoFactor a b l *
        generalizedHypergeometricTruncated ⌊beta v 0 - alpha v l⌋.toNat U L 1 := by
    simp only [generalizedHypergeometricTruncated, hN, one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coordinateTerm_setTwo a b l r hl' hAB, setTwoCoefficient_eq_generalizedCoeff a b l hl' hAB]
    simp only [U, L, ha, hb]
  have hP := setTwoFactor_eq_real a b l hl' hAB
  simp only [ha, hb] at hP
  rw [wigner6j_eq_coordinate_sum v hv a b ha hb, coordinateSum_support a b l 0 le_rfl,
    sum_Icc_translated _ _ _ (hAB 0), hsum, ← hP]
  simp only [triangleProduct, ofReal_mul, ofReal_div]
  ring

end DLMF.WignerSymbols.SixJCoordinates
