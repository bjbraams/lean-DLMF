/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.WignerSymbols.SixJ
import DLMF.WignerSymbols.SixJDefinition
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
open Finset DLMF.Hypergeometric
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
  sorry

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
  sorry

end DLMF.WignerSymbols.SixJCoordinates
