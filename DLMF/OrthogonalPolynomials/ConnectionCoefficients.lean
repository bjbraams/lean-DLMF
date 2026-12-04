/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
import DLMF.OrthogonalPolynomials.ClassicalInstances
import DLMF.OrthogonalPolynomials.PolynomialContinuation

/-!
# Jacobi connection coefficients with removable factors canceled

Andrews, Askey and Roy, *Special Functions*, §7.1. The all-parameter Jacobi
polynomial continuation is used for the polynomial being expanded. In the
closed coefficients, `(α+β+1)_k/(α+β+1)` is canceled before specialization.
The closed formulas are proved by comparing coefficients of `((z-1)/2)^j`, which reduces
them to a terminating very-well-poised sum evaluated by a Wilf–Zeilberger pair.
-/

public section

open MeasureTheory DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Fourier coefficient of one Jacobi polynomial in a positive Jacobi-weight basis.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.1.1. -/
@[expose]
def jacobiConnectionCoefficient (α β : ℝ) (γ δ : ℂ) (n k : ℕ) : ℂ :=
  (∫ x : ℝ in Set.Ioo (-1) 1,
    jacobiExtended γ δ n x * jacobiExtended α β k x *
      ((1 - x) ^ α * (1 + x) ^ β : ℝ)) /
  (∫ x : ℝ in Set.Ioo (-1) 1,
    jacobiExtended α β k x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β : ℝ))

/-- The explicit Jacobi-weight integral quotient. -/
theorem jacobiConnectionCoefficient_def (α β : ℝ) (γ δ : ℂ) (n k : ℕ) :
    jacobiConnectionCoefficient α β γ δ n k =
      (∫ x : ℝ in Set.Ioo (-1) 1,
        jacobiExtended γ δ n x * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ)) /
      (∫ x : ℝ in Set.Ioo (-1) 1,
        jacobiExtended α β k x ^ 2 * ((1 - x) ^ α * (1 + x) ^ β : ℝ)) := rfl

open Polynomial in
/-- A continued Jacobi polynomial with complex parameters splits as `F + i G` with real
polynomials `F, G` of degree at most `n`. -/
theorem exists_real_polynomials_jacobiExtended (γ δ : ℂ) (n : ℕ) :
    ∃ Fr Fi : ℝ[X], Fr.degree < (n + 1 : ℕ) ∧ Fi.degree < (n + 1 : ℕ) ∧ ∀ z : ℂ,
      jacobiExtended γ δ n z =
        Fr.eval₂ (algebraMap ℝ ℂ) z + Complex.I * Fi.eval₂ (algebraMap ℝ ℂ) z := by
  let c : ℕ → ℂ := fun s => ((2 : ℂ) ^ n)⁻¹ * ((pochhammer (γ + n - s + 1) s / s.factorial) *
      (pochhammer (δ + s + 1) (n - s) / (n - s).factorial))
  let B : ℕ → ℝ[X] := fun s => (X - C 1) ^ (n - s) * (X + C 1) ^ s
  let Fr : ℝ[X] := ∑ s ∈ Finset.range (n + 1), C (c s).re * B s
  let Fi : ℝ[X] := ∑ s ∈ Finset.range (n + 1), C (c s).im * B s
  have hF (z : ℂ) : jacobiExtended γ δ n z =
      Fr.eval₂ (algebraMap ℝ ℂ) z + Complex.I * Fi.eval₂ (algebraMap ℝ ℂ) z := by
    simp only [Fr, Fi, B, eval₂_finsetSum, jacobiExtended_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X]
    have hc := Complex.re_add_im (c s)
    calc _ = c s * ((z - 1) ^ (n - s) * (z + 1) ^ s) := by simp only [c]; ring
      _ = _ := by
        conv_lhs => rw [← hc]
        simp only [map_one, Complex.coe_algebraMap]
        ring
  have hdeg (a : ℕ → ℝ) : (∑ s ∈ Finset.range (n + 1), C (a s) * B s).degree < (n + 1 : ℕ) := by
    refine (degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun s hs => ?_)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n)
    have hs' : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := natDegree_pow_le_of_le (n - s) (natDegree_X_sub_C_le (1 : ℝ))
    have h2 := natDegree_pow_le_of_le s (natDegree_X_add_C (1 : ℝ)).le
    omega
  exact ⟨Fr, Fi, hdeg _, hdeg _, hF⟩

open Polynomial in
/-- The integral connection formula for every continued numerator parameter.
Andrews–Askey–Roy, *Special Functions*, Lemma 7.1.1. -/
theorem jacobiExtended_connection {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (γ δ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended γ δ n z = ∑ k ∈ Finset.range (n + 1),
      jacobiConnectionCoefficient α β γ δ n k * jacobiExtended α β k z := by
  have h := jacobi_isOrthogonalPolynomials hα hβ
  set P := jacobiRealPolynomial α β
  have hP (k : ℕ) (x : ℝ) : jacobiExtended α β k x = (((P k).eval x : ℝ) : ℂ) := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα), eval_jacobiRealPolynomial hα]
  have hPz (k : ℕ) (z : ℂ) : jacobiExtended α β k z = (P k).eval₂ (algebraMap ℝ ℂ) z := by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα),
      ← eval_map_jacobiRealPolynomial hα, eval_map]
  have hI (Q : ℝ[X]) (k : ℕ) :
      (∫ x : ℝ in Set.Ioo (-1) 1, ((Q.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        ((h.basis.repr Q k * ∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) := by
    rw [← h.integral_mul, jacobiMeasure_eq_weightMeasure,
      integral_weightMeasure measurableSet_Ioo (by unfold jacobiWeight; fun_prop)
        (fun x hx => by
          unfold jacobiWeight
          exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
            (Real.rpow_nonneg (by linarith [hx.1]) _)), ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [hP, jacobiWeight]
    push_cast
    ring
  obtain ⟨Fr, Fi, hdr, hdi, hF⟩ := exists_real_polynomials_jacobiExtended γ δ n
  have hint (Q : ℝ[X]) (k : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ =>
      ((Q.eval x : ℝ) : ℂ) * jacobiExtended α β k x * ((1 - x) ^ α * (1 + x) ^ β : ℝ))
      (Set.Ioo (-1) 1) := by
    refine ((integrableOn_eval_mul_jacobiWeight hα hβ (Q * P k)).ofReal (𝕜 := ℂ)).congr_fun
      (fun x _ => ?_) measurableSet_Ioo
    simp only [hP, jacobiWeight_def, eval_mul, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  have hreal (Q : ℝ[X]) (x : ℝ) : Q.eval₂ (algebraMap ℝ ℂ) (x : ℂ) = ((Q.eval x : ℝ) : ℂ) :=
    eval₂_at_apply (algebraMap ℝ ℂ) x
  have hN (k : ℕ) : ((∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (h.2.2.1 k).ne'
  have hcoef (k : ℕ) : jacobiConnectionCoefficient α β γ δ n k =
      (h.basis.repr Fr k : ℂ) + Complex.I * (h.basis.repr Fi k : ℂ) := by
    have hnum : (∫ x : ℝ in Set.Ioo (-1) 1, jacobiExtended γ δ n x * jacobiExtended α β k x *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        (∫ x : ℝ in Set.Ioo (-1) 1, ((Fr.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ)) + Complex.I *
        ∫ x : ℝ in Set.Ioo (-1) 1, ((Fi.eval x : ℝ) : ℂ) * jacobiExtended α β k x *
          ((1 - x) ^ α * (1 + x) ^ β : ℝ) := by
      rw [← integral_const_mul, ← integral_add (hint Fr k) ((hint Fi k).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hF, hreal]
      ring
    have hden : (∫ x : ℝ in Set.Ioo (-1) 1, jacobiExtended α β k x ^ 2 *
        ((1 - x) ^ α * (1 + x) ^ β : ℝ)) =
        ((∫ x, (P k).eval x ^ 2 ∂jacobiMeasure α β : ℝ) : ℂ) := by
      have := hI (P k) k
      rw [← h.basis_apply, h.basis.repr_self, Finsupp.single_eq_same, one_mul,
        h.basis_apply] at this
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hP]
      ring
    rw [jacobiConnectionCoefficient_def, hnum, hden, hI, hI]
    field_simp [hN k]
    push_cast
    ring
  have hexp (Q : ℝ[X]) (hQ : Q.degree < (n + 1 : ℕ)) : Q.eval₂ (algebraMap ℝ ℂ) z =
      ∑ k ∈ Finset.range (n + 1), (h.basis.repr Q k : ℂ) * jacobiExtended α β k z := by
    conv_lhs => rw [h.expansion hQ]
    simp only [eval₂_finsetSum, hPz, eval₂_smul, Complex.coe_algebraMap]
  rw [hF, hexp Fr hdr, hexp Fi hdi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoef]
  ring

/-- The WZ step for the terms of `sum_wellPoised_eq_pochhammer` at an interior index: the
difference in `N` of the summands is a difference in the summation index. -/
theorem wellPoisedTerm_wz_step (w F : ℂ) (hw : -1 < w.re) (N j l : ℕ) (hN : N = j + 1 + l) :
    ((N + 1).choose (j + 1) : ℂ) * (-1) ^ (l + 1) * pochhammer (F - w) (l + 1) *
        pochhammer (F + (N + 1 : ℕ)) (j + 1) * (pochhammer (w + 1) j * (w + 2 * (j + 1 : ℕ))) /
        pochhammer (w + (N + 1 : ℕ) + 1) (j + 1) -
      (w + N + 1) * ((N.choose (j + 1) : ℂ) * (-1) ^ l * pochhammer (F - w) l *
        pochhammer (F + N) (j + 1) * (pochhammer (w + 1) j * (w + 2 * (j + 1 : ℕ))) /
        pochhammer (w + N + 1) (j + 1)) =
      -(F + 2 * N + 1) * (N.choose (j + 1) : ℂ) * (-1) ^ l * pochhammer (F - w) l *
          pochhammer (F + N + 1) (j + 1) * pochhammer (w + 1) (j + 1) /
          pochhammer (w + N + 2) (j + 1) -
        -(F + 2 * N + 1) * (N.choose j : ℂ) * (-1) ^ (l + 1) * pochhammer (F - w) (l + 1) *
          pochhammer (F + N + 1) j * pochhammer (w + 1) j / pochhammer (w + N + 2) j := by
  have hpos (m : ℕ) (hm : 0 < m) : 0 < (w + m).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hZ : pochhammer (w + N + 2) j ≠ 0 := pochhammer_ne_zero_of_re_pos
    (by simpa [add_assoc] using hpos (N + 2) (by omega)) j
  have h1 : w + N + 1 ≠ 0 := by
    have := hpos (N + 1) (by omega); push_cast at this
    intro h; rw [← add_assoc, h] at this; simp at this
  have h2 : w + N + 2 + j ≠ 0 := by
    have := hpos (N + 2 + j) (by omega); push_cast at this
    intro h; rw [← add_assoc, ← add_assoc, h] at this; simp at this
  have hc1 : ((N + 1).choose (j + 1) : ℂ) * (j + 1) = N.choose j * (N + 1) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N j).symm.trans (Nat.mul_comm _ _)
  have hc2 : (N.choose (j + 1) : ℂ) * (j + 1) = N.choose j * (l + 1) := by
    have := Nat.choose_succ_right_eq N j
    rw [show N - j = l + 1 by omega] at this
    exact_mod_cast this
  have hNc : (N : ℂ) = j + 1 + l := by exact_mod_cast hN
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have e1 : ((N + 1).choose (j + 1) : ℂ) = N.choose j * (N + 1) / (j + 1) := by
    rw [eq_div_iff hj, hc1]
  have e2 : (N.choose (j + 1) : ℂ) = N.choose j * (l + 1) / (j + 1) := by
    rw [eq_div_iff hj, hc2]
  push_cast
  rw [show w + (N + 1) + 1 = w + N + 2 by ring, show F + (N + 1) = F + N + 1 by ring,
    pochhammer_succ_left (F + N), pochhammer_succ_left (w + N + 1),
    show w + N + 1 + 1 = w + N + 2 by ring, pochhammer_succ (F - w),
    pochhammer_succ (F + N + 1), pochhammer_succ (w + 1), pochhammer_succ (w + N + 2), e1, e2]
  generalize pochhammer (w + N + 2) j = Z at *
  generalize pochhammer (F + N + 1) j = X
  generalize pochhammer (w + 1) j = Y
  generalize pochhammer (F - w) l = P
  generalize (N.choose j : ℂ) = c
  subst hN
  push_cast at *
  field_simp
  ring

/-- The terminating very-well-poised sum
`∑ᵢ C(N,i) (-1)^{N-i} (F-w)_{N-i} (F+N)ᵢ mᵢ(w) / (w+N+1)ᵢ = (w+1)_N`, where
`mᵢ(w) = (w)ᵢ (w+2i)/w` is written without the division. Proved by a WZ pair in `N`. -/
theorem sum_wellPoised_eq_pochhammer (w F : ℂ) (hw : -1 < w.re) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℂ) * (-1) ^ (N - i) * pochhammer (F - w) (N - i) *
        pochhammer (F + N) i * (if i = 0 then 1 else pochhammer (w + 1) (i - 1) * (w + 2 * i)) /
        pochhammer (w + N + 1) i = pochhammer (w + 1) N := by
  induction N with
  | zero => simp [pochhammer_zero]
  | succ N ih =>
    let T : ℕ → ℕ → ℂ := fun N i => (N.choose i : ℂ) * (-1) ^ (N - i) *
      pochhammer (F - w) (N - i) * pochhammer (F + N) i *
      (if i = 0 then 1 else pochhammer (w + 1) (i - 1) * (w + 2 * i)) / pochhammer (w + N + 1) i
    let g : ℕ → ℂ := fun j => -(F + 2 * N + 1) * (N.choose j : ℂ) * (-1) ^ (N - j) *
      pochhammer (F - w) (N - j) * pochhammer (F + N + 1) j * pochhammer (w + 1) j /
      pochhammer (w + N + 2) j
    let G : ℕ → ℂ := fun i => if i = 0 then 0 else g (i - 1)
    have hrel : ∀ i ∈ Finset.range (N + 1 + 1),
        T (N + 1) i - (w + N + 1) * T N i = G (i + 1) - G i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rcases i with _ | j
      · simp only [T, G, g, Nat.choose_zero_right, Nat.sub_zero, pochhammer_zero,
          pochhammer_succ (F - w) N, Nat.add_sub_cancel]
        push_cast
        ring
      rcases (show j = N ∨ j < N by omega) with rfl | hjN
      · have h0 : T j (j + 1) = 0 := by simp [T]
        have h1 : G (j + 1 + 1) = 0 := by simp [G, g]
        rw [h0, h1, mul_zero, sub_zero, zero_sub]
        have hZ : pochhammer (w + j + 2) j ≠ 0 := pochhammer_ne_zero_of_re_pos (by
          simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat]
          linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) j
        have h2 : w + j + 2 + j ≠ 0 := by
          intro h; have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofNat, Complex.zero_re] at this
          linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        simp only [T, G, g, Nat.sub_self, pow_zero, pochhammer_zero, Nat.choose_self,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        push_cast
        rw [show w + (j + 1) + 1 = w + j + 2 by ring, show F + (j + 1) = F + j + 1 by ring,
          pochhammer_succ (F + j + 1), pochhammer_succ (w + j + 2)]
        field_simp
        ring
      · obtain ⟨l, hl⟩ : ∃ l, N = j + 1 + l := ⟨N - j - 1, by omega⟩
        have key := wellPoisedTerm_wz_step w F hw N j l hl
        simp only [T, G, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel, show N + 1 - (j + 1) = l + 1 by omega,
          show N - (j + 1) = l by omega, show N - j = l + 1 by omega]
        convert key using 3
    have hsum := Finset.sum_congr rfl hrel
    rw [Finset.sum_range_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_range_succ (T N)] at hsum
    have h0 : T N (N + 1) = 0 := by simp [T]
    have hG : G (N + 1 + 1) = 0 := by simp [G, g]
    have hG0 : G 0 = 0 := by simp [G]
    rw [h0, add_zero, hG, hG0, sub_zero, sub_eq_zero] at hsum
    change ∑ i ∈ Finset.range (N + 1 + 1), T (N + 1) i = _
    rw [hsum, show ∑ i ∈ Finset.range (N + 1), T N i = pochhammer (w + 1) N from ih,
      pochhammer_succ]
    ring

/-- The removable-factor coefficient of the connection formula times the leading part of a
Jacobi coefficient. -/
theorem equalFirstConnection_factor_mul_pochhammer (a b : ℂ) (j i : ℕ) :
    (if j + i = 0 then 1 else pochhammer (a + b + 2) (j + i - 1) * (a + b + 2 * (j + i : ℕ) + 1)) *
        pochhammer ((j + i : ℕ) + a + b + 1) j =
      pochhammer (a + b + 2) (2 * j) *
        (if i = 0 then 1 else pochhammer (a + b + 1 + 2 * j + 1) (i - 1) *
          (a + b + 1 + 2 * j + 2 * i)) := by
  rcases j with _ | j
  · rcases i with _ | i
    · simp [pochhammer_zero]
    · simp only [zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, pochhammer_zero, mul_one, mul_zero, one_mul, CharP.cast_eq_zero,
        add_zero]
      congr 1
      · congr 1; ring
      · push_cast; ring
  · have hk : j + 1 + i ≠ 0 := by omega
    rw [ite_eq_right hk]
    rcases i with _ | i
    · rw [ite_eq_left rfl, mul_one, show 2 * (j + 1) = j + (j + 1) + 1 by ring,
        pochhammer_succ (a + b + 2) (j + (j + 1)), pochhammer_add (a + b + 2) j (j + 1),
        show j + 1 + 0 - 1 = j by omega]
      simp only [pochhammer_succ]
      push_cast
      rw [show a + b + 2 + j = (j + 1 + 0 : ℂ) + a + b + 1 by ring]
      ring
    · rw [ite_eq_right (Nat.succ_ne_zero i), show j + 1 + (i + 1) - 1 = j + i + 1 by omega,
        show i + 1 - 1 = i by omega,
        show ((j + 1 + (i + 1) : ℕ) : ℂ) + a + b + 1 = a + b + 2 + (j + i + 1 : ℕ) by
          push_cast; ring]
      calc _ = pochhammer (a + b + 2) (j + i + 1) *
            pochhammer (a + b + 2 + (j + i + 1 : ℕ)) (j + 1) *
            (a + b + 2 * ((j + 1 + (i + 1) : ℕ) : ℂ) + 1) := by ring
        _ = _ := by
          rw [← pochhammer_add, show j + i + 1 + (j + 1) = 2 * (j + 1) + i by ring, pochhammer_add]
          push_cast
          rw [show a + b + 2 + 2 * ((j : ℂ) + 1) = a + b + 1 + 2 * (j + 1) + 1 by ring]
          ring

/-- One term of the connection sum, rewritten as a constant times a term of the
well-poised sum. -/
theorem equalFirstConnection_term_eq (a b d : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) (j N i : ℕ)
    (hi : i ≤ N) :
    (-1 : ℂ) ^ (j + N - (j + i)) * pochhammer (d - b) (j + N - (j + i)) *
        (if j + i = 0 then 1 else
          pochhammer (a + b + 2) (j + i - 1) * (a + b + 2 * (j + i : ℕ) + 1)) *
        pochhammer (a + d + (j + N : ℕ) + 1) (j + i) /
        ((j + N - (j + i)).factorial * pochhammer (a + 1) (j + i) *
          pochhammer (a + b + (j + N : ℕ) + 2) (j + i)) *
      (pochhammer ((j + i : ℕ) + a + b + 1) j * pochhammer (a + j + 1) (j + i - j) /
        (j.factorial * (j + i - j).factorial)) =
      pochhammer (a + b + 2) (2 * j) * pochhammer (a + d + (j + N : ℕ) + 1) j /
          (pochhammer (a + 1) j * pochhammer (a + b + (j + N : ℕ) + 2) j * j.factorial *
            N.factorial) *
        ((N.choose i : ℂ) * (-1) ^ (N - i) *
          pochhammer (a + d + 1 + 2 * j - (a + b + 1 + 2 * j)) (N - i) *
          pochhammer (a + d + 1 + 2 * j + N) i *
          (if i = 0 then 1 else pochhammer (a + b + 1 + 2 * j + 1) (i - 1) *
            (a + b + 1 + 2 * j + 2 * i)) /
          pochhammer (a + b + 1 + 2 * j + N + 1) i) := by
  have hre (z : ℂ) (m : ℕ) (hz : 0 < z.re) : pochhammer z m ≠ 0 :=
    pochhammer_ne_zero_of_re_pos hz m
  have hn (m : ℕ) : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hPj : pochhammer ((j + i : ℕ) + a + b + 1) j ≠ 0 := by
    rcases j with _ | j
    · simp [pochhammer_zero]
    · exact hre _ _ (by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; push_cast
        linarith [hn j, hn i])
  have hM := equalFirstConnection_factor_mul_pochhammer a b j i
  rw [← eq_div_iff hPj] at hM
  rw [hM, show j + N - (j + i) = N - i by omega, show j + i - j = i by omega,
    pochhammer_add (a + d + (j + N : ℕ) + 1) j i, pochhammer_add (a + 1) j i,
    pochhammer_add (a + b + (j + N : ℕ) + 2) j i,
    show a + d + 1 + 2 * j - (a + b + 1 + 2 * j) = d - b by ring,
    show a + d + ((j + N : ℕ) : ℂ) + 1 + j = a + d + 1 + 2 * j + N by push_cast; ring,
    show a + 1 + (j : ℂ) = a + j + 1 by ring,
    show a + b + ((j + N : ℕ) : ℂ) + 2 + j = a + b + 1 + 2 * j + N + 1 by push_cast; ring]
  have h1 := hre (a + 1) j (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h2 := hre (a + j + 1) i (by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]; linarith [hn j])
  have h3 := hre (a + b + ((j + N : ℕ) : ℂ) + 2) j (by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re]; linarith [hn (j + N)])
  have h4 := hre (a + b + 1 + 2 * j + N + 1) i (by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im]; linarith [hn j, hn N])
  have hc : (N.choose i : ℂ) * i.factorial * (N - i).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hf (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← hc]
  have key : ∀ (S D A m P5 X Y fNi P1 P2 P3 P4 fj fi c : ℂ), P5 ≠ 0 → fNi ≠ 0 → P1 ≠ 0 →
      P2 ≠ 0 → P3 ≠ 0 → P4 ≠ 0 → fj ≠ 0 → fi ≠ 0 → c ≠ 0 →
      S * D * (A * m / P5) * (X * Y) / (fNi * (P1 * P2) * (P3 * P4)) *
          (P5 * P2 / (fj * fi)) =
        A * X / (P1 * P3 * fj * (c * fi * fNi)) * (c * S * D * Y * m / P4) := by
    intros
    field_simp
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPj (hf _) h1 h2 h3 h4 (hf _) (hf _)
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')

/-- The coefficient of `((z-1)/2)^j` in the equal-first-parameter connection formula. -/
theorem equalFirstConnection_coeff_eq (a b d : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) (j N : ℕ) :
    pochhammer ((j + N : ℕ) + a + d + 1) j * pochhammer (a + j + 1) (j + N - j) /
        (j.factorial * (j + N - j).factorial) =
      pochhammer (a + 1) (j + N) / pochhammer (a + b + 2) (j + N) *
        ∑ i ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ (j + N - (j + i)) * pochhammer (d - b) (j + N - (j + i)) *
              (if j + i = 0 then 1 else
                pochhammer (a + b + 2) (j + i - 1) * (a + b + 2 * (j + i : ℕ) + 1)) *
              pochhammer (a + d + (j + N : ℕ) + 1) (j + i) /
              ((j + N - (j + i)).factorial * pochhammer (a + 1) (j + i) *
                pochhammer (a + b + (j + N : ℕ) + 2) (j + i)) *
            (pochhammer ((j + i : ℕ) + a + b + 1) j * pochhammer (a + j + 1) (j + i - j) /
              (j.factorial * (j + i - j).factorial)) := by
  have hn (m : ℕ) : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hw : -1 < (a + b + 1 + 2 * j).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im]
    linarith [hn j]
  rw [Finset.sum_congr rfl fun i hi => equalFirstConnection_term_eq a b d ha hb j N i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), ← Finset.mul_sum,
    sum_wellPoised_eq_pochhammer _ _ hw, show j + N - j = N by omega,
    pochhammer_add (a + 1) j N]
  have hP : pochhammer (a + b + 2) (2 * j) * pochhammer (a + b + 1 + 2 * j + 1) N =
      pochhammer (a + b + 2) (j + N) * pochhammer (a + b + (j + N : ℕ) + 2) j := by
    rw [show a + b + 1 + 2 * (j : ℂ) + 1 = a + b + 2 + (2 * j : ℕ) by push_cast; ring,
      show a + b + ((j + N : ℕ) : ℂ) + 2 = a + b + 2 + (j + N : ℕ) by ring,
      ← pochhammer_add, ← pochhammer_add, show 2 * j + N = j + N + j by ring]
  have hre (z : ℂ) (m : ℕ) (hz : 0 < z.re) : pochhammer z m ≠ 0 :=
    pochhammer_ne_zero_of_re_pos hz m
  have h1 := hre (a + 1) j (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h3 := hre (a + b + ((j + N : ℕ) : ℂ) + 2) j (by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re]; linarith [hn (j + N)])
  have h5 := hre (a + b + 2) (j + N) (by
    simp only [Complex.add_re, Complex.re_ofNat]; linarith)
  have hf (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [show a + 1 + (j : ℂ) = a + j + 1 by ring,
    show ((j + N : ℕ) : ℂ) + a + d + 1 = a + d + (j + N : ℕ) + 1 by ring]
  have key : ∀ (X Y P1 A5 B C P3 fj fN : ℂ), A5 ≠ 0 → P1 ≠ 0 → P3 ≠ 0 → fj ≠ 0 →
      fN ≠ 0 → B * C = A5 * P3 →
      X * Y / (fj * fN) = P1 * Y / A5 * (B * X / (P1 * P3 * fj * fN) * C) := by
    intro X Y P1 A5 B C P3 fj fN h5 h1 h3 hj hN hBC
    rw [show P1 * Y / A5 * (B * X / (P1 * P3 * fj * fN) * C) =
      X * Y * (B * C) / (A5 * P3 * fj * fN) by field_simp, hBC]
    field_simp
  exact key _ _ _ _ _ _ _ _ _ h5 h1 h3 (hf _) (hf _) hP

/-- Summation over the triangle `j ≤ k ≤ n` in either order. -/
theorem sum_range_sum_range_succ_comm (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), f k j =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1 - j), f (j + i) j := by
  have h := Finset.sum_Ico_Ico_comm 0 (n + 1) (fun i k => f k i)
  simp only [Finset.range_eq_Ico]
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_Ico_eq_sum_range, Finset.range_eq_Ico]

/-- Closed connection coefficients when the first parameter is fixed, including
`α+β+1=0` by cancellation. Andrews–Askey–Roy, *Special Functions*, Theorem 7.1.2. -/
theorem jacobiExtended_equal_first_connection {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (δ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended α δ n z =
      pochhammer ((α : ℂ) + 1) n / pochhammer ((α : ℂ) + β + 2) n *
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * pochhammer (δ - β) (n - k) *
          (if k = 0 then 1 else
            pochhammer ((α : ℂ) + β + 2) (k - 1) * ((α : ℂ) + β + 2 * k + 1)) *
          pochhammer ((α : ℂ) + δ + n + 1) k /
          ((n - k).factorial * pochhammer ((α : ℂ) + 1) k *
            pochhammer ((α : ℂ) + β + n + 2) k)) * jacobiExtended α β k z := by
  simp only [jacobiExtended_eq_finite_sum, Finset.mul_sum]
  rw [sum_range_sum_range_succ_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = j + N := ⟨n - j, by
    have := Finset.mem_range.mp hj; omega⟩
  rw [show j + N + 1 - j = N + 1 by omega,
    equalFirstConnection_coeff_eq α β δ (by simpa using hα) (by simpa using hβ) j N, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The reflected closed connection formula with the second parameter fixed.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.1.3. -/
theorem jacobiExtended_equal_second_connection {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (γ : ℂ) (n : ℕ) (z : ℂ) :
    jacobiExtended γ β n z =
      pochhammer ((β : ℂ) + 1) n / pochhammer ((α : ℂ) + β + 2) n *
      ∑ k ∈ Finset.range (n + 1),
        (pochhammer (γ - α) (n - k) *
          (if k = 0 then 1 else
            pochhammer ((α : ℂ) + β + 2) (k - 1) * ((α : ℂ) + β + 2 * k + 1)) *
          pochhammer ((β : ℂ) + γ + n + 1) k /
          ((n - k).factorial * pochhammer ((β : ℂ) + 1) k *
            pochhammer ((α : ℂ) + β + n + 2) k)) * jacobiExtended α β k z := by
  have h := jacobiExtended_equal_first_connection hβ hα γ n (-z)
  simp only [jacobiExtended_neg] at h
  rw [add_comm (β : ℂ) (α : ℂ)] at h
  have hn : jacobiExtended γ β n z = (-1) ^ n * ((-1) ^ n * jacobiExtended γ β n z) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hn, h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by have := Finset.mem_range.mp hk; omega⟩
  have hs : (-1 : ℂ) ^ (k + m) * (-1) ^ (k + m - k) * (-1) ^ k = 1 := by
    rw [Nat.add_sub_cancel_left, mul_assoc, ← pow_add, ← pow_add,
      show k + m + (m + k) = 2 * (k + m) by ring, pow_mul]
    norm_num
  linear_combination (pochhammer ((β : ℂ) + 1) (k + m) / pochhammer ((α : ℂ) + β + 2) (k + m) *
    ((pochhammer (γ - α) (k + m - k) *
          (if k = 0 then 1 else
            pochhammer ((α : ℂ) + β + 2) (k - 1) * ((α : ℂ) + β + 2 * k + 1)) *
          pochhammer ((β : ℂ) + γ + (k + m : ℕ) + 1) k /
          ((k + m - k).factorial * pochhammer ((β : ℂ) + 1) k *
            pochhammer ((α : ℂ) + β + (k + m : ℕ) + 2) k)) * jacobiExtended α β k z)) * hs

end DLMF.OrthogonalPolynomials
