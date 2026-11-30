/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.NormsAndKernels
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import DLMF.OrthogonalPolynomials.General
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import Mathlib.LinearAlgebra.Lagrange

/-!
# Kernels, moments, recurrence coefficients, and zeros

Further identities of the general theory of orthogonal polynomials (DLMF §18.2): the moment
determinant formulas, interlacing of zeros, parity for symmetric measures, and the `L²`
expansion for compactly supported measures.

## Main results

* `monic_moment_determinant`, `monic_offdiagonal_moment_determinant`,
  `monic_diagonal_moment_determinant`: determinant formulas DLMF 18.2.29–18.2.30.
* `zeros_interlace`: interlacing of the zeros of consecutive polynomials (DLMF §18.2(vi)).
* `symmetric_measure_parity`: parity for a symmetric measure (DLMF 18.2.21).
* `compact_support_L2_expansion`: convergence of the orthogonal expansion in `L²(μ)`
  (DLMF 18.2.25).

## Implementation notes

The definitions of squared norms, kernels, moments and Hankel determinants, and their basic
identities (DLMF 18.2.5–18.2.16, 18.2.27), are in
`DLMF.OrthogonalPolynomials.Basic.NormsAndKernels`. The moment determinant formulas use Tau
Ceti's corner-minor lemma with Mathlib's column-replacement identity. The compact-support expansion
uses Tau Ceti's polynomial completeness and weighted Hilbert-basis construction, as in
`General`. Jacobi and Gegenbauer statements retain regularity hypotheses because the project's
hypergeometric definitions do not implement continuation in singular parameters.
-/

public section

open Complex Polynomial MeasureTheory Filter
open scoped Real Nat Topology

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-- For strictly increasing nodes `y₀ < ⋯ < yₙ`, the products `∏_{j ≠ i} (yᵢ - yⱼ)` at
consecutive nodes have opposite signs. -/
private lemma prod_erase_sub_mul_succ_neg {n : ℕ} {y : Fin (n + 1) → ℝ} (hymono : StrictMono y)
    (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i.castSucc, (y i.castSucc - y j)) *
      (∏ j ∈ Finset.univ.erase i.succ, (y i.succ - y j)) < 0 := by
  set d : Fin (n + 1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (y i - y j) with hd_def
  change d i.castSucc * d i.succ < 0
  set a := i.castSucc
  set b := i.succ
  have hab : a ≠ b := Fin.castSucc_lt_succ.ne
  have hlt : y a < y b := hymono Fin.castSucc_lt_succ
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.2 ⟨hab, Finset.mem_univ _⟩
  have hda : d a = (y a - y b) * ∏ j ∈ (Finset.univ.erase a).erase b, (y a - y j) :=
    (Finset.mul_prod_erase _ (fun j => y a - y j) hb).symm
  have hdb : d b = (y b - y a) * ∏ j ∈ (Finset.univ.erase a).erase b, (y b - y j) := by
    rw [Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ (fun j => y b - y j) ha).symm
  have hP : 0 < ∏ j ∈ (Finset.univ.erase a).erase b, ((y a - y j) * (y b - y j)) := by
    refine Finset.prod_pos fun j hj => ?_
    obtain ⟨hjb, hja⟩ : j ≠ b ∧ j ≠ a := by
      simp only [Finset.mem_erase] at hj
      exact ⟨hj.1, hj.2.1⟩
    have hja' : j.val ≠ i.val := fun h' => hja (Fin.ext (by simp [a, h']))
    have hjb' : j.val ≠ i.val + 1 := fun h' => hjb (Fin.ext (by simp [b, h']))
    rcases lt_or_gt_of_ne hja' with hjl | hjg
    · have h1 : y j < y a := hymono (by simp [Fin.lt_def, a, hjl])
      exact mul_pos (by linarith) (by linarith)
    · have h2 : y b < y j := hymono (by simp [Fin.lt_def, b]; omega)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [hda, hdb]
  have : (y a - y b) * (∏ j ∈ (Finset.univ.erase a).erase b, (y a - y j)) *
      ((y b - y a) * ∏ j ∈ (Finset.univ.erase a).erase b, (y b - y j)) =
      -((y b - y a) ^ 2) * ∏ j ∈ (Finset.univ.erase a).erase b, ((y a - y j) * (y b - y j)) := by
    rw [Finset.prod_mul_distrib]
    ring
  rw [this]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by nlinarith)) hP

/-- A real polynomial taking values of opposite signs at `a ≤ b` has a zero in `(a, b)`. -/
private lemma exists_eval_eq_zero_of_mul_neg {f : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (h : f.eval a * f.eval b < 0) : ∃ ξ ∈ Set.Ioo a b, f.eval ξ = 0 := by
  have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc a b) := f.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab hcont ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab hcont ⟨ha, hb⟩

/-- The zeros of consecutive orthogonal polynomials are real, simple and interlace, for
`IsOrthogonalPolynomials μ p` (DLMF §18.2(vi)): `∃ x : Fin n → ℝ, ∃ y : Fin (n + 1) → ℝ,
StrictMono x ∧ StrictMono y ∧ (∀ i, (p n).eval (x i) = 0) ∧ (∀ i, (p (n + 1)).eval (y i) = 0) ∧
∀ i : Fin n, y i.castSucc < x i ∧ x i < y i.succ`. -/
@[dlmf 18.2.vi]
theorem zeros_interlace {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p) (n : ℕ) :
    ∃ x : Fin n → ℝ, ∃ y : Fin (n + 1) → ℝ, StrictMono x ∧ StrictMono y ∧
      (∀ i, (p n).eval (x i) = 0) ∧ (∀ i, (p (n + 1)).eval (y i) = 0) ∧
      ∀ i : Fin n, y i.castSucc < x i ∧ x i < y i.succ := by
  classical
  -- The zeros `y` of `p (n+1)`, listed increasingly, and the factorization over them.
  set q := p (n + 1) with hq_def
  have hq0 : q ≠ 0 := h.ne_zero (n + 1)
  obtain ⟨hcard, hnodup⟩ : q.roots.card = n + 1 ∧ q.roots.Nodup :=
    orthogonal_polynomials_roots h (n + 1)
  have hdegq : q.natDegree = n + 1 := h.1 (n + 1)
  have hs : q.roots.toFinset.card = n + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  set y := q.roots.toFinset.orderEmbOfFin hs with hy_def
  have hymono : StrictMono y := y.strictMono
  have hyinj : Function.Injective y := y.injective
  have hyroot (i : Fin (n + 1)) : q.eval (y i) = 0 :=
    (mem_roots hq0).1 (Multiset.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hs i))
  have hfac : q = C q.leadingCoeff * Lagrange.nodal Finset.univ y := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hdegq.symm)]
    congr 1
    have hm : (q.roots.map fun a => X - C a).prod = ∏ a ∈ q.roots.toFinset, (X - C a) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
    rw [hm, ← Finset.image_orderEmbOfFin_univ _ hs,
      Finset.prod_image fun a _ b _ hab => hyinj hab, Lagrange.nodal]
  -- `d i = ∏_{j ≠ i} (y i - y j)`, so that `q'(y i) = lc · d i`.
  set d : Fin (n + 1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (y i - y j) with hd_def
  have hderiv (i : Fin (n + 1)) : (derivative q).eval (y i) = q.leadingCoeff * d i := by
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, eval_mul, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]
  -- Consecutive values of `d` have opposite signs.
  have hdd (i : Fin n) : d i.castSucc * d i.succ < 0 := prod_erase_sub_mul_succ_neg hymono i
  -- The kernel on the diagonal is positive.
  have hK (t : ℝ) : 0 < christoffelDarbouxKernel μ p n t t := by
    unfold christoffelDarbouxKernel
    rw [Finset.sum_range_succ']
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ =>
      div_nonneg (mul_self_nonneg _) (h.2.2.1 _).le) (div_pos ?_ (h.2.2.1 0))
    have hp0 : p 0 = C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero (h.1 0)
    have hc : (p 0).coeff 0 ≠ 0 := fun hc => h.ne_zero 0 (by rw [hp0, hc, C_0])
    rw [hp0, eval_C]
    exact mul_self_pos.2 hc
  -- Hence `B d_i p_n(y_i) > 0` for a constant `B`.
  set B := (p n).leadingCoeff / (squaredNorm μ p n * q.leadingCoeff) * q.leadingCoeff with hB
  have hpos (i : Fin (n + 1)) : 0 < B * d i * (p n).eval (y i) := by
    have := hK (y i)
    rw [christoffel_darboux_diagonal h n (y i), ← hq_def, hyroot i, hderiv i] at this
    convert this using 1
    rw [hB]
    ring
  have hsign (i : Fin n) : (p n).eval (y i.castSucc) * (p n).eval (y i.succ) < 0 := by
    have h1 := hpos i.castSucc
    have h2 := hpos i.succ
    by_contra hge
    push Not at hge
    have hprod := mul_pos h1 h2
    have hBB : 0 ≤ B * B := mul_self_nonneg B
    have : (B * d i.castSucc * (p n).eval (y i.castSucc)) * (B * d i.succ * (p n).eval (y i.succ))
        = (B * B) * (d i.castSucc * d i.succ) *
          ((p n).eval (y i.castSucc) * (p n).eval (y i.succ)) := by ring
    rw [this] at hprod
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hBB (hdd i).le) hge
    linarith
  -- A zero of `p n` strictly between consecutive zeros of `p (n+1)`.
  have hex (i : Fin n) : ∃ ξ ∈ Set.Ioo (y i.castSucc) (y i.succ), (p n).eval ξ = 0 :=
    exists_eval_eq_zero_of_mul_neg (hymono Fin.castSucc_lt_succ).le (hsign i)
  choose x hxI hx0 using hex
  refine ⟨x, y, fun i j hij => ?_, hymono, hx0, hyroot, fun i => hxI i⟩
  have hle : y i.succ ≤ y j.castSucc :=
    hymono.monotone (by simp [Fin.le_def]; omega)
  exact ((hxI i).2.trans_le hle).trans (hxI j).1

/-- Orthogonal polynomials of a symmetric measure have the parity of their degree, for
`IsOrthogonalPolynomials μ p` and `Measure.map (fun x : ℝ => -x) μ = μ` (DLMF 18.2.21): `(p
n).eval (-x) = (-1 : ℝ) ^ n * (p n).eval x`. -/
@[dlmf 18.2.E21]
theorem symmetric_measure_parity {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (hμ : Measure.map (fun x : ℝ => -x) μ = μ) (n : ℕ) (x : ℝ) :
    (p n).eval (-x) = (-1 : ℝ) ^ n * (p n).eval x := by
  set r : ℝ[X] := (p n).comp (-X) - C ((-1 : ℝ) ^ n) * p n with hr_def
  have hpn : (p n).natDegree = n := h.1 n
  -- the leading terms cancel
  have hdeg : r.degree < n := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0, degree_zero]; exact WithBot.bot_lt_coe n
    have hf : ((p n).comp (-X)).degree = n := by
      rw [degree_comp_neg_X, degree_eq_natDegree (h.ne_zero n), hpn]
    have hg : (C ((-1 : ℝ) ^ n) * p n).degree = n := by
      rw [degree_C_mul (pow_ne_zero _ (by norm_num)), degree_eq_natDegree (h.ne_zero n), hpn]
    have hlc : ((p n).comp (-X)).leadingCoeff = (C ((-1 : ℝ) ^ n) * p n).leadingCoeff := by
      rw [comp_neg_X_leadingCoeff_eq, leadingCoeff_C_mul_of_isUnit (by simp), hpn]
    have := degree_sub_lt_left (hf.trans hg.symm)
      (by rw [Ne, ← degree_eq_bot, hf]; exact WithBot.coe_ne_bot) hlc
    rwa [hf] at this
  -- reflection moves onto the lower-degree polynomial
  have hrefl (k : ℕ) (hk : k < n) : ∫ t, ((p n).comp (-X)).eval t * (p k).eval t ∂μ = 0 := by
    have hmap : ∫ t, (p n).eval t * ((p k).comp (-X)).eval t ∂(Measure.map (fun x : ℝ => -x) μ) =
        ∫ t, (p n).eval (-t) * ((p k).comp (-X)).eval (-t) ∂μ :=
      integral_map (by fun_prop) (by fun_prop : Continuous _).aestronglyMeasurable
    rw [hμ] at hmap
    have hdk : ((p k).comp (-X)).degree < n := by
      rw [degree_comp_neg_X, degree_eq_natDegree (h.ne_zero k), h.1 k]; exact_mod_cast hk
    have h0 := h.integral_mul_eq_zero_of_degree_lt hdk
    simp only [eval_comp, eval_neg, eval_X, neg_neg] at hmap
    rw [show (∫ t, ((p n).comp (-X)).eval t * (p k).eval t ∂μ) =
        ∫ t, (p n).eval (-t) * (p k).eval t ∂μ by simp [eval_comp]]
    rw [← hmap]
    rw [← h0]
    congr 1; ext t; simp only [eval_comp, eval_neg, eval_X]; ring
  have hcoord (k : ℕ) (hk : k < n) : h.basis.repr r k = 0 := by
    have hint := h.integral_mul r k
    have hsplit : ∫ t, r.eval t * (p k).eval t ∂μ =
        ∫ t, ((p n).comp (-X)).eval t * (p k).eval t ∂μ -
          (-1 : ℝ) ^ n * ∫ t, (p n).eval t * (p k).eval t ∂μ := by
      rw [← integral_const_mul, ← integral_sub (h.integrable_mul _ _)
        ((h.integrable_mul _ _).const_mul _)]
      congr 1; ext t; simp only [hr_def, eval_sub, eval_mul, eval_C]; ring
    rw [hsplit, hrefl k hk, h.2.2.2 n k (by omega), mul_zero, sub_zero] at hint
    exact (mul_eq_zero.mp hint.symm).resolve_right (ne_of_gt (h.2.2.1 k))
  have hr0 : r = 0 := by
    rw [h.expansion hdeg]
    exact Finset.sum_eq_zero fun k hk => by rw [hcoord k (Finset.mem_range.mp hk), zero_smul]
  have := congrArg (fun q : ℝ[X] => q.eval x) hr0
  simp only [hr_def, eval_sub, eval_comp, eval_neg, eval_X, eval_mul, eval_C, eval_zero] at this
  linarith



/-- Integration against a monomial is the corresponding finite sum of moments. -/
theorem moment_coeff_sum {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (q : ℝ[X]) (n : ℕ) (hq : q.natDegree ≤ n) (i : ℕ) :
    ∑ j : Fin (n + 1), q.coeff j * moment μ (i + j) =
      ∫ t, t ^ i * q.eval t ∂μ := by
  have he (t : ℝ) : t ^ i * q.eval t =
      ∑ j : Fin (n + 1), q.coeff j * t ^ (i + j) := by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hq (Nat.lt_succ_self n)), ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, moment]
  · intro j hj
    exact (show Integrable (fun t : ℝ => t ^ (i + j)) μ by
      simpa using h.integrable_mul (X ^ (i + j)) 1).const_mul _

/-- The monic orthogonal polynomial as a ratio of a bordered moment determinant and a Hankel
determinant, for `IsOrthogonalPolynomials μ p` and `∀ n, (p n).Monic` (DLMF 18.2.29): `(p
n).eval x = Matrix.det (fun i j : Fin (n + 1) => if i.val = n then x ^ j.val else moment μ
(i.val + j.val)) / hankelDeterminant μ n`. -/
@[dlmf 18.2.E29]
theorem monic_moment_determinant {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)
    (hmonic : ∀ n, (p n).Monic) (n : ℕ) (x : ℝ) :
    (p n).eval x = Matrix.det (fun i j : Fin (n + 1) =>
      if i.val = n then x ^ j.val else moment μ (i.val + j.val)) / hankelDeterminant μ n := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if i.val = n then x ^ j.val else moment μ (i.val + j.val)
  let B := A.updateCol (Fin.last n) (fun i => ∑ j : Fin (n + 1), (p n).coeff j * A i j)
  have hc : (p n).coeff n = 1 := by simpa only [h.1] using (hmonic n).coeff_natDegree
  have hdet : B.det = A.det := by
    simpa only [B, smul_eq_mul, Fin.val_last, hc, one_mul] using
      Matrix.det_updateCol_sum A (Fin.last n) (fun j => (p n).coeff j)
  have hlast : B (Fin.last n) (Fin.last n) = (p n).eval x := by
    change (A.updateCol (Fin.last n) _) _ _ = _
    rw [Matrix.updateCol_self]
    simp only [A, Fin.val_last, ↓reduceIte]
    change (∑ j : Fin (n + 1), (fun k : ℕ => (p n).coeff k * x ^ k) j) = _
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (p n).coeff k * x ^ k) (n + 1)]
    rw [← eval_eq_sum_range' (n := n + 1) (by rw [h.1]; omega) x]

  have hzero (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : B i (Fin.last n) = 0 := by
    have hin : i.val ≠ n := fun he => hi (Fin.ext he)
    change (A.updateCol (Fin.last n) _) _ _ = _
    rw [Matrix.updateCol_self]
    simp only [A, hin, ↓reduceIte]
    rw [moment_coeff_sum h _ _ (by rw [h.1])]
    have hil : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hin
    simpa only [eval_pow, eval_X] using
      h.integral_mul_eq_zero_of_degree_lt (q := X ^ i.val) (by
        rw [degree_X_pow]
        exact_mod_cast hil)
  have hminor : B.submatrix Fin.castSucc Fin.castSucc =
      (fun i j : Fin n => moment μ (i.val + j.val)) := by
    ext i j
    have hj : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    rw [Matrix.submatrix_apply]
    change (A.updateCol (Fin.last n) (fun k => ∑ l : Fin (n + 1), (p n).coeff l * A k l))
        i.castSucc j.castSucc = _
    rw [Matrix.updateCol_ne hj]
    simp [A, Nat.ne_of_lt i.isLt]
  -- Tau Ceti’s corner-minor formula after the orthogonal column replacement.
  have hh := Matrix.det_eq_mul_det_submatrix_castSucc_of_col B hzero
  rw [hdet, hlast, hminor] at hh
  exact (eq_div_iff (hankelDeterminant_pos h n).ne').mpr hh.symm

/-- The Hankel determinant quotient is the squared norm of the monic polynomial. -/
theorem hankelDeterminant_succ_eq_squaredNorm_mul {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) (n : ℕ) :
    hankelDeterminant μ (n + 1) = squaredNorm μ p n * hankelDeterminant μ n := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => moment μ (i.val + j.val)
  let B := A.updateCol (Fin.last n)
    (fun i => ∑ j : Fin (n + 1), (p n).coeff j * A i j)
  have hc : (p n).coeff n = 1 := by simpa only [h.1] using (hmonic n).coeff_natDegree
  have hdet : B.det = A.det := by
    simpa only [B, smul_eq_mul, Fin.val_last, hc, one_mul] using
      Matrix.det_updateCol_sum A (Fin.last n) (fun j => (p n).coeff j)
  have hcol (i : Fin (n + 1)) : B i (Fin.last n) = ∫ t, t ^ (i.val) * (p n).eval t ∂μ := by
    change (A.updateCol (Fin.last n) _) _ _ = _
    rw [Matrix.updateCol_self]
    exact moment_coeff_sum h _ _ (by rw [h.1]) _
  have hzero (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : B i (Fin.last n) = 0 := by
    rw [hcol]
    have hil : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      (fun he => hi (Fin.ext he))
    simpa only [eval_pow, eval_X] using h.integral_mul_eq_zero_of_degree_lt
      (q := X ^ i.val) (by rw [degree_X_pow]; exact_mod_cast hil)
  have hlast : B (Fin.last n) (Fin.last n) = squaredNorm μ p n := by
    rw [hcol]
    simp only [Fin.val_last]
    have hdeg : (X ^ n - p n).degree < (n : WithBot ℕ) := by
      rw [← degree_X_pow (R := ℝ) (n := n)]
      apply degree_sub_lt_left (by rw [degree_X_pow,
        degree_eq_natDegree (h.ne_zero n), h.1]) (by simp)
      simp only [leadingCoeff_X_pow, (hmonic n).leadingCoeff]
    have hz := h.integral_mul_eq_zero_of_degree_lt hdeg
    simp only [eval_sub, eval_pow, eval_X, sub_mul] at hz
    have hi : Integrable (fun t : ℝ => t ^ n * (p n).eval t) μ := by
      simpa only [eval_pow, eval_X] using h.integrable_mul (X ^ n) (p n)
    rw [integral_sub hi (h.integrable_mul (p n) (p n))] at hz
    simp only [← pow_two] at hz
    change (∫ t, t ^ n * (p n).eval t ∂μ) - squaredNorm μ p n = 0 at hz
    exact sub_eq_zero.mp hz
  have hminor : B.submatrix Fin.castSucc Fin.castSucc =
      (fun i j : Fin n => moment μ (i.val + j.val)) := by
    ext i j
    rw [Matrix.submatrix_apply]
    change (A.updateCol (Fin.last n) _) i.castSucc j.castSucc = _
    rw [Matrix.updateCol_ne (Fin.castSucc_ne_last j)]
    rfl
  -- Tau Ceti’s corner-minor formula after the orthogonal column replacement.
  have hh := Matrix.det_eq_mul_det_submatrix_castSucc_of_col B hzero
  rw [hdet, hlast, hminor] at hh
  exact hh

/-- The off-diagonal recurrence coefficient of monic orthogonal polynomials in terms of Hankel
determinants, for `IsOrthogonalPolynomials μ p` and `∀ n, (p n).Monic` (DLMF 18.2.30):
`h.basis.repr (X * p (n + 1)) n = hankelDeterminant μ (n + 2) * hankelDeterminant μ n /
hankelDeterminant μ (n + 1) ^ 2`. -/
@[dlmf 18.2.E30]
theorem monic_offdiagonal_moment_determinant {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) (n : ℕ) :
    h.basis.repr (X * p (n + 1)) n =
      hankelDeterminant μ (n + 2) * hankelDeterminant μ n / hankelDeterminant μ (n + 1) ^ 2 := by
  rw [monic_squaredNorm_ratio h hmonic]
  have hn := hankelDeterminant_succ_eq_squaredNorm_mul h hmonic n
  have hn1 := hankelDeterminant_succ_eq_squaredNorm_mul h hmonic (n + 1)
  have h0 := (hankelDeterminant_pos h n).ne'
  have h1 := (hankelDeterminant_pos h (n + 1)).ne'
  have hs := (h.2.2.1 n).ne'
  change squaredNorm μ p n ≠ 0 at hs
  rw [show n + 1 + 1 = n + 2 by omega] at hn1
  rw [hn1, hn]
  field_simp

/-- The coefficient immediately below the leading term is a shifted moment determinant. -/
theorem monic_subleading_coeff_moment_determinant {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) (n : ℕ) :
    (p (n + 1)).coeff n = -shiftedHankelDeterminant μ (n + 1) / hankelDeterminant μ (n + 1) := by
  classical
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => moment μ (i.val + j.val)
  let v : Fin (n + 1) → ℝ := fun i => moment μ (i.val + (n + 1))
  have hc : (p (n + 1)).coeff (n + 1) = 1 := by
    simpa only [h.1] using (hmonic (n + 1)).coeff_natDegree
  have hcol : (fun i => ∑ j : Fin (n + 1), (p (n + 1)).coeff j * A i j) = (-1 : ℝ) • v := by
    funext i
    have hh := moment_coeff_sum h (p (n + 1)) (n + 1) (by rw [h.1]) i.val
    rw [Fin.sum_univ_castSucc] at hh
    have hz : (∫ t, t ^ (i.val) * (p (n + 1)).eval t ∂μ) = 0 := by
      simpa only [eval_pow, eval_X] using h.integral_mul_eq_zero_of_degree_lt
        (q := X ^ i.val) (k := n + 1) (by rw [degree_X_pow]; exact_mod_cast i.isLt)
    rw [hz] at hh
    simp only [Fin.val_castSucc, Fin.val_last, hc, one_mul] at hh
    change (∑ j : Fin (n + 1), (p (n + 1)).coeff j * moment μ (i.val + j.val)) =
      -1 * moment μ (i.val + (n + 1))
    linarith
  have hshift : (A.updateCol (Fin.last n) v).det = shiftedHankelDeterminant μ (n + 1) := by
    rw [shiftedHankelDeterminant, ite_eq_right (Nat.succ_ne_zero n)]
    congr 1
    ext i j
    rw [Matrix.updateCol_apply]
    have hj : j = Fin.last n ↔ j.val + 1 = n + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    simp only [hj, v, A]
    split <;> rfl
  have hh := Matrix.det_updateCol_sum A (Fin.last n) (fun j => (p (n + 1)).coeff j)
  simp only [smul_eq_mul, Fin.val_last] at hh
  rw [hcol, Matrix.det_updateCol_smul, hshift] at hh
  exact (eq_div_iff (hankelDeterminant_pos h (n + 1)).ne').mpr
      (by simpa only [A, hankelDeterminant, neg_one_mul] using hh.symm)

/-- The diagonal recurrence coefficient of monic orthogonal polynomials in terms of Hankel
determinants, for `IsOrthogonalPolynomials μ p` and `∀ n, (p n).Monic` (DLMF 18.2.30):
`recurrenceDiagonal h n = shiftedHankelDeterminant μ (n + 1) / hankelDeterminant μ (n + 1) -
shiftedHankelDeterminant μ n / hankelDeterminant μ n`. -/
@[dlmf 18.2.E30]
theorem monic_diagonal_moment_determinant {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p) (hmonic : ∀ n, (p n).Monic) (n : ℕ) :
    recurrenceDiagonal h n = shiftedHankelDeterminant μ (n + 1) / hankelDeterminant μ (n + 1) -
      shiftedHankelDeterminant μ n / hankelDeterminant μ n := by
  have hs (k : ℕ) : ∑ j ∈ Finset.range (k + 1), recurrenceDiagonal h j =
      shiftedHankelDeterminant μ (k + 1) / hankelDeterminant μ (k + 1) := by
    rw [sum_recurrenceDiagonal h, (hmonic (k + 1)).leadingCoeff, div_one,
      monic_subleading_coeff_moment_determinant h hmonic]
    ring
  cases n with
  | zero => simpa [shiftedHankelDeterminant] using hs 0
  | succ n =>
    have hh := hs (n + 1)
    rw [Finset.sum_range_succ, hs n] at hh
    linarith

/-- The map `(fun N : ℕ => ∫ x, (f x - ∑ n ∈ Finset.range N, ((∫ t, f t * (p n).eval t ∂μ) /
squaredNorm μ p n) * (p n).eval x) ^ 2 ∂μ)` tends to `(𝓝 0)` along `atTop`. -/
@[dlmf 18.2.E25]
theorem compact_support_L2_expansion {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (h : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun N : ℕ => ∫ x, (f x - ∑ n ∈ Finset.range N,
      ((∫ t, f t * (p n).eval t ∂μ) / squaredNorm μ p n) * (p n).eval x) ^ 2 ∂μ) atTop (𝓝 0) := by
  classical
  have hfinite : IsFiniteMeasure μ := by
    have hi := h.integrable_mul (1 : ℝ[X]) 1
    exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (by simpa using hi)
  let := hfinite
  have hexp : ∃ r : ℝ, 0 < r ∧ Integrable (fun x : ℝ => Real.exp (r * |x|)) μ := by
    refine ⟨1, one_pos, ?_⟩
    have hi := (show Continuous (fun x : ℝ => Real.exp (1 * |x|))
        by fun_prop).continuousOn.integrableOn_compact
      (μ := μ) (isCompact_Icc (a := a) (b := b))
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)] using hi
  let c : ℕ → ℝ := fun n => ∫ x, (p n).eval x ^ 2 ∂μ
  have hc : ∀ n, 0 < c n := h.2.2.1
  have hmem : ∀ n, MemLp (fun x => (algebraMap ℝ ℝ) ((p n).eval x / Real.sqrt (c n))) 2
      (μ.withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) := by
    intro n
    simpa [div_eq_mul_inv] using (h.memLp_eval (p n)).mul_const (Real.sqrt (c n))⁻¹
  -- Reuse the Tau Ceti contributors' polynomial completeness and basis APIs.
  have hcomplete := TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
    p (fun _ => 1) c (fun n => (degree_eq_natDegree (h.ne_zero n)).trans (by rw [h.1 n]))
    hc (by simpa using hexp) hmem
  have horth : ∀ m n, (∫ x, (p m).eval x * (p n).eval x * 1 ∂μ) =
      if m = n then c n else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst m; simp [c, pow_two]
    · simpa [hmn] using h.2.2.2 m n hmn
  let B := TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) (fun n x => (p n).eval x)
    (fun _ => 1) c (Filter.Eventually.of_forall fun _ => one_pos)
    aemeasurable_const hc horth hmem hcomplete
  have hB (n : ℕ) : ⇑(B n) =ᵐ[μ] fun x => (p n).eval x / Real.sqrt (c n) := by
    simpa [B] using TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
      (fun n x => (p n).eval x) (fun _ => 1) c
      (Filter.Eventually.of_forall fun _ => one_pos) aemeasurable_const hc horth hmem hcomplete n
  have hinner (n : ℕ) : inner ℝ (hf.toLp f) (B n) =
      (∫ x, f x * (p n).eval x ∂μ) / Real.sqrt (c n) := by
    rw [L2.inner_def, ← MeasureTheory.integral_div]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hB n] with x hx hb
    simp [hx, hb, mul_div_assoc, mul_comm]
  let v := hf.toLp f
  let S (N : ℕ) := ∑ n ∈ Finset.range N, B.repr v n • B n
  have hrepr (n : ℕ) : B.repr v n =
      (∫ x, f x * (p n).eval x ∂μ) / Real.sqrt (c n) := by
    rw [B.repr_apply_apply, real_inner_comm]
    exact hinner n
  have hS (N : ℕ) : ⇑(S N) =ᵐ[μ] fun x => ∑ n ∈ Finset.range N,
      ((∫ t, f t * (p n).eval t ∂μ) / c n) * (p n).eval x := by
    have hsmul (n : ℕ) : ⇑(B.repr v n • B n) =ᵐ[μ] fun x =>
        ((∫ t, f t * (p n).eval t ∂μ) / c n) * (p n).eval x := by
      filter_upwards [Lp.coeFn_smul (B.repr v n) (B n), hB n] with x hx hb
      rw [hx, Pi.smul_apply, smul_eq_mul, hb, hrepr]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (hc n)), ne_of_gt (hc n)]
      rw [Real.sq_sqrt (hc n).le]
      ring
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun n => B.repr v n • B n),
      ae_all_iff.mpr hsmul] with x hx hn
    rw [hx]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun n _ => hn n)
  have he (N : ℕ) : ∫ x, (f x - ∑ n ∈ Finset.range N,
      ((∫ t, f t * (p n).eval t ∂μ) / squaredNorm μ p n) * (p n).eval x) ^ 2 ∂μ =
        ‖v - S N‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v (S N), hf.coeFn_toLp, hS N] with x hx hv hs
    change (f x - ∑ n ∈ Finset.range N,
      ((∫ t, f t * (p n).eval t ∂μ) / c n) * (p n).eval x) ^ 2 =
      (v - S N) x * (v - S N) x
    rw [hx]
    simp only [Pi.sub_apply]
    rw [show v x = f x from hv, hs, pow_two]
  simp_rw [he]
  have ht := ((tendsto_const_nhds (x := v)).sub (B.hasSum_repr v).tendsto_sum_nat).norm.pow 2
  simpa [S] using ht


end DLMF.OrthogonalPolynomials
