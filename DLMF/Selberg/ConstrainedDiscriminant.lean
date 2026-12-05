/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Applications
public import DLMF.OrthogonalPolynomials.Basic.Definitions

import DLMF.OrthogonalPolynomials.JacobiParameterZeros
import DLMF.OrthogonalPolynomials.ClassicalWeights
import DLMF.OrthogonalPolynomials.HermiteFixedX
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseAndZeroBounds
import DLMFMathlib.Algebra.Polynomial.StieltjesRoots
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.OrthogonalPolynomials.JacobiDiscriminant
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Data.Fin.Tuple.Sort
import DLMF.OrthogonalPolynomials.BoundsZeros.Discriminants

/-!
# Maximum root discriminant with prescribed sum and product

Andrews, Askey and Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422.
The discriminant is the product of squared root differences without any
leading-coefficient factor.
## Main results

* `existsUnique_laguerre_discriminant_parameter`: the positive Laguerre parameter attaining the
  extremum is unique.
* `siegelDiscriminant_le_laguerre_maximum`: among positive configurations with prescribed sum
  and product, the discriminant is largest exactly at the scaled Laguerre zeros.

## Implementation notes

The namespace `Electrostatic` holds Stieltjes' concavity argument for energies
`(∏ w(xᵢ)) ∏_{i<j} |xᵢ - xⱼ|` with log-concave weight `w` (AAR §8.5), with the equilibrium
configurations given by the zeros of the Jacobi, Laguerre and Hermite polynomials; it is also
used for the electrostatic theorems in `DLMF.Selberg.EquilibriumAndTrace`. Lemma 8.6.3 follows
from the Laguerre case: on the constraint set, the squared energy for the weight
`x^{t/2} e^{-x}` at the configuration `(c/2) x` is a fixed positive multiple of the
discriminant of `x`, and the scaled Laguerre zeros satisfy the constraints.
-/

public section

open Polynomial Finset

namespace DLMF.Selberg

/-- The rising factorial `(t)ₙ` as the product `∏_{k<n} (t + k)`. -/
theorem eval_ascPochhammer_eq_prod (n : ℕ) (t : ℝ) :
    (ascPochhammer ℝ n).eval t = ∏ k ∈ range n, (t + k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- The Laguerre parameter quotient `(t)ₙ / ((n + t - 1)/s)ⁿ` as `sⁿ ∏_{k<n} (t+k)/(t+n-1)`. -/
theorem laguerre_parameter_eq_prod {n : ℕ} (hn : 2 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n =
      s ^ n * ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1)) := by
  have hc : 0 < t + ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [eval_ascPochhammer_eq_prod, prod_div_distrib, prod_const, card_range, div_pow,
    show (n : ℝ) + t - 1 = t + ((n : ℝ) - 1) by ring]
  field_simp

/-- The product `∏_{k<n} (t+k)/(t+n-1)` is strictly increasing on `[0, ∞)` for `n ≥ 2`. -/
theorem strictMonoOn_laguerre_parameter_prod {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun t : ℝ => ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1))) (Set.Ici 0) := by
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hpos : ∀ z : ℝ, 0 < z → ∀ k ∈ range n, 0 < (z + k) / (z + ((n : ℝ) - 1)) :=
    fun z hz k _ => div_pos (by positivity) (by linarith)
  dsimp only
  rcases hx.eq_or_lt with rfl | hx0
  · rw [prod_eq_zero (i := 0) (by simp; omega) (by simp)]
    exact prod_pos (hpos y hxy)
  refine prod_lt_prod₀ (hpos x hx0) (fun k hk => ?_) ⟨0, by simp; omega, ?_⟩
  · have hk : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have := mem_range.mp hk
      have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [Nat.cast_zero, add_zero]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith


/-- The product `∏_{k<n} (t+k)/(t+n-1)` exceeds every `q < 1` at a suitable `t ≥ 0`
(Bernoulli's inequality). -/
theorem exists_lt_laguerre_parameter_prod {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : q < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ q < ∏ k ∈ range n, (M + k) / (M + ((n : ℝ) - 1)) := by
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set c : ℝ := (n : ℝ) - 1
  have hn0 : (0 : ℝ) < n := by linarith
  set M : ℝ := n * c / (1 - q)
  have hM : 0 < M := div_pos (mul_pos hn0 (by linarith)) (by linarith)
  refine ⟨M, hM.le, ?_⟩
  have hMc : 0 < M + c := by linarith
  have h1 : (M / (M + c)) ^ n ≤ ∏ k ∈ range n, (M + k) / (M + c) := by
    rw [← card_range n, ← prod_const, card_range]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun k _ => ?_
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hMc.le
  have h2 : 1 + n * (-(c / (M + c))) ≤ (M / (M + c)) ^ n := by
    have := one_add_mul_le_pow (a := -(c / (M + c)))
      (by linarith [(div_le_one hMc).mpr (by linarith : c ≤ M + c)]) n
    rwa [show 1 + -(c / (M + c)) = M / (M + c) by field_simp; ring] at this
  have h3 : n * (c / (M + c)) < 1 - q := by
    rw [mul_div_assoc', div_lt_iff₀ hMc]
    have : n * c = M * (1 - q) := by simp only [M]; field_simp [show (1 - q) ≠ 0 by linarith]
    nlinarith
  linarith


/-- The positive parameter determining a Laguerre extremum is unique.
Andrews–Askey–Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422. -/
theorem existsUnique_laguerre_discriminant_parameter {n : ℕ} (hn : 2 ≤ n)
    {s P : ℝ} (hs : 0 < s) (hP : 0 < P) (hPs : P < s ^ n) :
    ∃! t : ℝ, 0 < t ∧
      (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P := by
  set G : ℝ → ℝ := fun t => ∏ k ∈ range n, (t + k) / (t + ((n : ℝ) - 1))
  have hsn : 0 < s ^ n := pow_pos hs n
  have hc : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hiff : ∀ t, 0 ≤ t → ((ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P ↔
      G t = P / s ^ n) := fun t ht => by
    rw [laguerre_parameter_eq_prod hn hs ht, eq_div_iff hsn.ne', mul_comm]
  have hG0 : G 0 = 0 := prod_eq_zero (i := 0) (by simp; omega) (by simp)
  have hGc : ContinuousOn G (Set.Ici 0) := continuousOn_finsetProd _ fun k _ =>
    ContinuousOn.div (continuous_id.add continuous_const).continuousOn
      (continuous_id.add continuous_const).continuousOn fun t ht =>
        (show (0 : ℝ) < id t + ((n : ℝ) - 1) by
          simp only [Set.mem_Ici] at ht; simp only [id_eq]; linarith).ne'
  obtain ⟨M, hM0, hMq⟩ := exists_lt_laguerre_parameter_prod hn
    ((div_lt_one hsn).mpr hPs)
  obtain ⟨t, ⟨ht0, -⟩, htq⟩ := intermediate_value_Ioo hM0 (hGc.mono Set.Icc_subset_Ici_self)
    ⟨by rw [hG0]; exact div_pos hP hsn, hMq⟩
  refine ⟨t, ⟨ht0, (hiff t ht0.le).mpr htq⟩, fun u ⟨hu0, huP⟩ =>
    (strictMonoOn_laguerre_parameter_prod hn).injOn (Set.mem_Ici.mpr hu0.le)
      (Set.mem_Ici.mpr ht0.le) (((hiff u hu0.le).mp huP).trans htq.symm)⟩


/-! ### Stieltjes' electrostatic maximizers

The logarithm of the energy `(∏ w(xᵢ)) ∏_{i<j} |xᵢ - xⱼ|` is concave on each chamber of
injective configurations; the zeros of the classical polynomial satisfy the equilibrium
equations (from the differential equation), so they give the strict maximum on their chamber,
and every chamber is a rearrangement of it. -/

namespace Electrostatic

open DLMF.OrthogonalPolynomials

/-- The square of a product over ordered pairs of a symmetric function is the product over all
pairs of distinct indices. -/
theorem prod_pairs_sq_of_symm {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    (∏ i, ∏ j, if i < j then g i j else 1) ^ 2 = ∏ i, ∏ j, if i ≠ j then g i j else 1 := by
  have h : (∏ i, ∏ j, if i < j then g i j else 1) = ∏ i, ∏ j, if j < i then g i j else 1 := by
    rw [prod_comm]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [hg]
  rw [sq]
  nth_rewrite 2 [h]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.ne, not_lt.2 hij.le]
  · simp
  · simp [hij, hij.ne', not_lt.2 hij.le]

/-- The square of the product of the distances over ordered pairs `i < j` is the product over
all pairs `i ≠ j`. -/
theorem prod_pairs_abs_sq {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, ∏ j, if i < j then |x i - x j| else 1) ^ 2 =
      ∏ i, ∏ j, if i ≠ j then |x i - x j| else 1 :=
  prod_pairs_sq_of_symm _ fun _ _ => abs_sub_comm _ _

/-- The product of the distances over ordered pairs is invariant under permutations. -/
theorem prod_pairs_abs_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, ∏ j, if i < j then |(x ∘ σ) i - (x ∘ σ) j| else 1) =
      ∏ i, ∏ j, if i < j then |x i - x j| else 1 := by
  have hnn : ∀ y : Fin n → ℝ, 0 ≤ ∏ i, ∏ j, if i < j then |y i - y j| else (1 : ℝ) :=
    fun y => prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> positivity
  refine (pow_left_inj₀ (hnn _) (hnn _) two_ne_zero).1 ?_
  rw [prod_pairs_abs_sq, prod_pairs_abs_sq]
  rw [← Equiv.prod_comp σ (fun i => ∏ j, if i ≠ j then |x i - x j| else 1)]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp σ (fun j => if σ i ≠ j then |x (σ i) - x j| else 1)]
  refine prod_congr rfl fun j _ => ?_
  simp [σ.injective.ne_iff]

/-- Antisymmetrization of the gradient of `∑_{i<j} log(y_j - y_i)`. -/
theorem sum_ite_lt_div_sub {n : ℕ} (d ξ : Fin n → ℝ) :
    ∑ q, ∑ r, (if q < r then (d r - d q) / (ξ r - ξ q) else 0) =
      ∑ p, d p * ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹ := by
  have h1 : ∀ p : Fin n, d p * ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹ =
      ∑ q, (if q < p then d p / (ξ p - ξ q) else 0) +
        ∑ q, (if p < q then d p / (ξ p - ξ q) else 0) := fun p => by
    rw [mul_sum, ← sum_add_distrib, ← sum_erase_add _ _ (mem_univ p)]
    simp only [lt_self_iff_false, ite_false, add_zero]
    refine sum_congr rfl fun q hq => ?_
    rcases lt_trichotomy q p with h | h | h
    · simp [h, not_lt.2 h.le, div_eq_mul_inv]
    · exact absurd h (ne_of_mem_erase hq)
    · simp [h, not_lt.2 h.le, div_eq_mul_inv]
  simp_rw [h1, sum_add_distrib]
  rw [sum_comm (f := fun p q => if q < p then d p / (ξ p - ξ q) else 0), ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [show ξ q - ξ r = -(ξ r - ξ q) by ring, div_neg]; ring
  · simp

/-- `log y - log x ≤ (y - x)/x`. -/
theorem log_sub_log_le_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne']
  have := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rwa [sub_div, div_self hx.ne']

/-- `log y - log x < (y - x)/x` for `y ≠ x`. -/
theorem log_sub_log_lt_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : y ≠ x) :
    Real.log y - Real.log x < (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne']
  have := Real.log_lt_sub_one_of_pos (div_pos hy hx) (by
    rw [Ne, div_eq_one_iff_eq hx.ne']; exact hxy)
  rwa [sub_div, div_self hx.ne']

/-- On a strictly increasing configuration, the distance over a pair `i < j` is `y j - y i`. -/
theorem prod_pairs_abs_of_strictMono {n : ℕ} {y : Fin n → ℝ} (hy : StrictMono y) :
    (∏ i, ∏ j, if i < j then |y i - y j| else 1) =
      ∏ i, ∏ j, if i < j then y j - y i else 1 := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hy h))]
  · rfl

/-- The energy `(∏ w(yᵢ)) ∏_{i<j} |yᵢ - yⱼ|` is positive on a strictly increasing configuration
with all `w(yᵢ) > 0`. -/
theorem energy_pos {n : ℕ} {w : ℝ → ℝ} {y : Fin n → ℝ} (hy : StrictMono y)
    (hw : ∀ i, 0 < w (y i)) :
    0 < (∏ i, w (y i)) * ∏ i, ∏ j, if i < j then |y i - y j| else 1 := by
  rw [prod_pairs_abs_of_strictMono hy]
  refine mul_pos (prod_pos fun i _ => hw i) (prod_pos fun i _ => prod_pos fun j _ => ?_)
  split_ifs with h
  · exact sub_pos.2 (hy h)
  · exact one_pos

/-- The logarithm of the energy on a strictly increasing configuration. -/
theorem log_energy {n : ℕ} {w : ℝ → ℝ} {y : Fin n → ℝ} (hy : StrictMono y)
    (hw : ∀ i, 0 < w (y i)) :
    Real.log ((∏ i, w (y i)) * ∏ i, ∏ j, if i < j then |y i - y j| else 1) =
      ∑ p, Real.log (w (y p)) + ∑ q, ∑ r, (if q < r then Real.log (y r - y q) else 0) := by
  have hv : ∀ q r : Fin n, (if q < r then y r - y q else 1) ≠ 0 := fun q r => by
    split_ifs with h
    · exact (sub_pos.2 (hy h)).ne'
    · exact one_ne_zero
  rw [prod_pairs_abs_of_strictMono hy, Real.log_mul (prod_ne_zero_iff.2 fun p _ => (hw p).ne')
    (prod_ne_zero_iff.2 fun q _ => prod_ne_zero_iff.2 fun r _ => hv q r),
    Real.log_prod (fun p _ => (hw p).ne'),
    Real.log_prod (fun q _ => prod_ne_zero_iff.2 fun r _ => hv q r)]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [Real.log_prod (fun r _ => hv q r)]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- Stieltjes' concavity argument: on the chamber of strictly increasing configurations in a set
`I` where `log w` lies below its tangent lines `(y - x) L(x)` (strictly for `y ≠ x`), the
configuration satisfying the equilibrium equations `L(ξₚ) + ∑_{q ≠ p} (ξₚ - ξ_q)⁻¹ = 0` is the
strict maximum of the energy `(∏ w(yᵢ)) ∏_{i<j} |yᵢ - yⱼ|`. -/
theorem energy_le_of_equilibrium {n : ℕ} {I : Set ℝ} {w L : ℝ → ℝ}
    (hw : ∀ x ∈ I, 0 < w x)
    (hconc : ∀ x ∈ I, ∀ y ∈ I, Real.log (w y) - Real.log (w x) ≤ (y - x) * L x ∧
      (y ≠ x → Real.log (w y) - Real.log (w x) < (y - x) * L x))
    {ξ y : Fin n → ℝ} (hξ : StrictMono ξ) (hξI : ∀ i, ξ i ∈ I) (hy : StrictMono y)
    (hyI : ∀ i, y i ∈ I) (heq : ∀ p, L (ξ p) + ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹ = 0) :
    (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, w (ξ i)) * (∏ i, ∏ j, if i < j then |ξ i - ξ j| else 1) ∧
      (y ≠ ξ → (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) <
        (∏ i, w (ξ i)) * (∏ i, ∏ j, if i < j then |ξ i - ξ j| else 1)) := by
  have hV : ∑ q, ∑ r, ((if q < r then Real.log (y r - y q) else 0) -
      (if q < r then Real.log (ξ r - ξ q) else 0)) ≤
      ∑ q, ∑ r, (if q < r then ((y r - ξ r) - (y q - ξ q)) / (ξ r - ξ q) else 0) := by
    refine sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
    split_ifs with h
    · have := log_sub_log_le_div (sub_pos.2 (hξ h)) (sub_pos.2 (hy h))
      convert this using 2; ring
    · simp
  have hsum : ∑ p, (y p - ξ p) * L (ξ p) +
      ∑ q, ∑ r, (if q < r then ((y r - ξ r) - (y q - ξ q)) / (ξ r - ξ q) else 0) = 0 := by
    rw [sum_ite_lt_div_sub (fun p => y p - ξ p) ξ, ← sum_add_distrib]
    refine sum_eq_zero fun p _ => ?_
    rw [← mul_add, heq p, mul_zero]
  have hwy : ∀ i, 0 < w (y i) := fun i => hw _ (hyI i)
  have hwξ : ∀ i, 0 < w (ξ i) := fun i => hw _ (hξI i)
  have hlog : Real.log ((∏ i, w (y i)) * ∏ i, ∏ j, if i < j then |y i - y j| else 1) -
      Real.log ((∏ i, w (ξ i)) * ∏ i, ∏ j, if i < j then |ξ i - ξ j| else 1) =
      ∑ p, (Real.log (w (y p)) - Real.log (w (ξ p))) +
      ∑ q, ∑ r, ((if q < r then Real.log (y r - y q) else 0) -
        (if q < r then Real.log (ξ r - ξ q) else 0)) := by
    rw [log_energy hy hwy, log_energy hξ hwξ, sum_sub_distrib]
    simp only [sum_sub_distrib]
    ring
  have hpos := energy_pos hy hwy
  have hξpos := energy_pos hξ hwξ
  refine ⟨?_, fun hne => ?_⟩
  · have hT : ∑ p, (Real.log (w (y p)) - Real.log (w (ξ p))) ≤ ∑ p, (y p - ξ p) * L (ξ p) :=
      sum_le_sum fun p _ => (hconc _ (hξI p) _ (hyI p)).1
    rw [← Real.log_le_log_iff hpos hξpos]
    linarith
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    have hT : ∑ p, (Real.log (w (y p)) - Real.log (w (ξ p))) < ∑ p, (y p - ξ p) * L (ξ p) :=
      sum_lt_sum (fun p _ => (hconc _ (hξI p) _ (hyI p)).1)
        ⟨p, mem_univ _, (hconc _ (hξI p) _ (hyI p)).2 hp⟩
    rw [← Real.log_lt_log_iff hpos hξpos]
    linarith

/-- Every injective configuration has a strictly increasing rearrangement. -/
theorem exists_perm_strictMono {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (y ∘ σ) :=
  ⟨Tuple.sort y, (Tuple.monotone_sort y).strictMono_of_injective
    (hy.comp (Tuple.sort y).injective)⟩

/-- The energy is invariant under rearrangement of the configuration. -/
theorem energy_comp_perm {n : ℕ} (w : ℝ → ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, w ((y ∘ σ) i)) * (∏ i, ∏ j, if i < j then |(y ∘ σ) i - (y ∘ σ) j| else 1) =
      (∏ i, w (y i)) * ∏ i, ∏ j, if i < j then |y i - y j| else 1 := by
  rw [prod_pairs_abs_comp_perm]
  congr 1
  exact Equiv.prod_comp σ (fun i => w (y i))

/-- A configuration of nonzero energy is injective and has all weights nonzero. -/
theorem injective_of_energy_ne_zero {n : ℕ} {w : ℝ → ℝ} {y : Fin n → ℝ}
    (h : (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≠ 0) :
    Function.Injective y ∧ ∀ i, w (y i) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine ⟨fun i j hij => ?_, fun i => prod_ne_zero_iff.1 h1 i (mem_univ i)⟩
  by_contra hne
  have key : ∀ a b : Fin n, a < b → y a = y b → False := fun a b hab he => by
    have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 h2 a (mem_univ a)) b (mem_univ b)
    simp [hab, he] at this
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt hij
  · exact key j i hlt hij.symm

/-- Stieltjes' characterization of the maximizers of the energy
`(∏ w(yᵢ)) ∏_{i<j} |yᵢ - yⱼ|` over configurations in `D`: if `w` is positive on `I ⊆ D`, vanishes
on `D \ I`, `log w` is strictly concave on `I` in the tangent-line form, and `ξ` is a strictly
increasing equilibrium configuration in `I`, then the maximizers are exactly the injective
rearrangements of `ξ`. -/
theorem energy_maximizes_iff {n : ℕ} {D I : Set ℝ} {w L : ℝ → ℝ} (hID : I ⊆ D)
    (hw : ∀ x ∈ I, 0 < w x) (hwD : ∀ x ∈ D, w x ≠ 0 → x ∈ I)
    (hconc : ∀ x ∈ I, ∀ y ∈ I, Real.log (w y) - Real.log (w x) ≤ (y - x) * L x ∧
      (y ≠ x → Real.log (w y) - Real.log (w x) < (y - x) * L x))
    {ξ : Fin n → ℝ} (hξ : StrictMono ξ) (hξI : ∀ i, ξ i ∈ I)
    (heq : ∀ p, L (ξ p) + ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹ = 0)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ D) :
    (∀ y : Fin n → ℝ, (∀ i, y i ∈ D) →
      (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, w (x i)) * (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i, ∃ j, x i = ξ j := by
  have hξpos := energy_pos hξ fun i => hw _ (hξI i)
  -- Every configuration in `D` has energy at most that of `ξ`.
  have hle : ∀ y : Fin n → ℝ, (∀ i, y i ∈ D) →
      (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, w (ξ i)) * (∏ i, ∏ j, if i < j then |ξ i - ξ j| else 1) := fun y hy => by
    by_cases h0 : (∏ i, w (y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) = 0
    · rw [h0]; exact hξpos.le
    obtain ⟨hinj, hwy⟩ := injective_of_energy_ne_zero h0
    obtain ⟨σ, hσ⟩ := exists_perm_strictMono hinj
    rw [← energy_comp_perm w y σ]
    exact (energy_le_of_equilibrium hw hconc hξ hξI hσ
      (fun i => hwD _ (hy _) (hwy _)) heq).1
  constructor
  · intro hmax
    have hge := hmax ξ fun i => hID (hξI i)
    obtain ⟨hinj, hwx⟩ := injective_of_energy_ne_zero (hξpos.trans_le hge).ne'
    obtain ⟨σ, hσ⟩ := exists_perm_strictMono hinj
    have hxσ : x ∘ σ = ξ := by
      by_contra hne
      have := (energy_le_of_equilibrium hw hconc hξ hξI hσ
        (fun i => hwD _ (hx _) (hwx _)) heq).2 hne
      rw [energy_comp_perm] at this
      exact absurd hge (not_le.2 this)
    refine ⟨hinj, fun i => ⟨σ.symm i, ?_⟩⟩
    rw [← hxσ]
    simp
  · rintro ⟨hinj, hmem⟩ y hy
    choose τ hτ using hmem
    have hτinj : Function.Injective τ := fun i j h => hinj (by rw [hτ i, hτ j, h])
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)
    have hxe : x = ξ ∘ e := funext hτ
    rw [hxe, energy_comp_perm]
    exact hle y hy

/-- The zeros of `H_n` form a strictly increasing equilibrium configuration for the weight
`e^{-x²/2}`. -/
theorem hermite_zeros_equilibrium (n : ℕ) :
    ∃ ξ : Fin n → ℝ, StrictMono ξ ∧
      (∀ t : ℝ, (DLMF.OrthogonalPolynomials.hermitePolynomialH n).eval₂ (Int.castRingHom ℝ) t = 0
        ↔ ∃ j, t = ξ j) ∧
      ∀ p, -ξ p + ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹ = 0 := by
  obtain ⟨ξ, hξ, hz⟩ := hermitePolynomialH_zeros_real n
  have hreal : ∀ t : ℝ, (hermiteRealPolynomial n).eval t = 0 ↔ ∃ j, t = ξ j := fun t => by
    have h := hz t
    rw [aeval_hermitePolynomialH_complex, eval_map_ofReal, Complex.ofReal_eq_zero] at h
    simpa only [Complex.ofReal_inj] using h
  refine ⟨ξ, hξ, fun t => by rw [← hreal t, hermiteRealPolynomial, eval_map], fun p => ?_⟩
  have hroot : ∀ i, (hermiteRealPolynomial n).eval (ξ i) = 0 := fun i => (hreal _).2 ⟨i, rfl⟩
  have hfact := eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero hξ.injective
    (by rw [hermiteRealPolynomial_natDegree, Fintype.card_fin]) hroot
  obtain ⟨hd, hdd⟩ := eval_derivative_ne_zero_and_eval_derivative_derivative_eq_sum_inv_sub
    (leadingCoeff_ne_zero.2 (hermiteRealPolynomial_ne_zero n)) hξ.injective hfact p
  have hode := HermiteFixedX.hermiteRealPolynomial_ode n (ξ p)
  rw [hroot p, hdd] at hode
  have h2 : (hermiteRealPolynomial n).derivative.eval (ξ p) *
      (2 * (-ξ p + ∑ q ∈ univ.erase p, (ξ p - ξ q)⁻¹)) = 0 := by linear_combination hode
  have := (mul_eq_zero.1 h2).resolve_left hd
  linarith


/-- Concavity of `-t²/2` in tangent-line form. -/
theorem hermite_concave (x y : ℝ) :
    Real.log (Real.exp (-y ^ 2 / 2)) - Real.log (Real.exp (-x ^ 2 / 2)) ≤ (y - x) * -x ∧
      (y ≠ x → Real.log (Real.exp (-y ^ 2 / 2)) - Real.log (Real.exp (-x ^ 2 / 2)) <
        (y - x) * -x) := by
  simp only [Real.log_exp]
  refine ⟨by nlinarith [sq_nonneg (y - x)], fun h => ?_⟩
  have : 0 < (y - x) ^ 2 := by positivity
  nlinarith

/-- Halving a configuration doubles the inverse gaps. -/
theorem sum_inv_sub_half {n : ℕ} (z : Fin n → ℝ) (p : Fin n) :
    ∑ q ∈ univ.erase p, (z p / 2 - z q / 2)⁻¹ = 2 * ∑ q ∈ univ.erase p, (z p - z q)⁻¹ := by
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [show z p / 2 - z q / 2 = (z p - z q) / 2 by ring, inv_div, div_eq_mul_inv]

/-- The zeros of `L_n^{(2p-1)}(2x)` form a strictly increasing equilibrium configuration in
`(0, ∞)` for the weight `x^p e^{-x}`. -/
theorem laguerre_zeros_equilibrium {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∃ ξ : Fin n → ℝ, StrictMono ξ ∧ (∀ i, 0 < ξ i) ∧
      (∀ t : ℝ, DLMF.OrthogonalPolynomials.laguerrePolynomialL (2 * p - 1 : ℂ) n
        (2 * (t : ℂ)) = 0 ↔ ∃ j, t = ξ j) ∧
      ∀ i, (p / ξ i - 1) + ∑ q ∈ univ.erase i, (ξ i - ξ q)⁻¹ = 0 := by
  have hα : -1 < 2 * p - 1 := by linarith
  obtain ⟨z, hz, hzpos, hzero⟩ := laguerrePolynomialL_zeros_pos hα n
  have hcast : ((2 * p - 1 : ℝ) : ℂ) = (2 * p - 1 : ℂ) := by push_cast; ring
  rw [hcast] at hzero
  have hreal : ∀ t : ℝ, (laguerreRealPolynomial (2 * p - 1) n).eval t = 0 ↔ ∃ j, t = z j :=
    fun t => by
      have h := hzero t
      rw [← hcast, ← eval_laguerreRealPolynomial, Complex.ofReal_eq_zero] at h
      simpa only [Complex.ofReal_inj] using h
  refine ⟨fun i => z i / 2, fun i j hij => by have := hz hij; dsimp only; linarith, fun i => by
    simpa using hzpos i, fun t => ?_, fun i => ?_⟩
  · rw [show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; ring, hzero]
    simp only [Complex.ofReal_inj]
    constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linarith⟩
  · have hroot : ∀ i, (laguerreRealPolynomial (2 * p - 1) n).eval (z i) = 0 :=
      fun i => (hreal _).2 ⟨i, rfl⟩
    have hfact := eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero hz.injective
      (by rw [laguerreRealPolynomial_natDegree hα, Fintype.card_fin]) hroot
    obtain ⟨hd, hdd⟩ := eval_derivative_ne_zero_and_eval_derivative_derivative_eq_sum_inv_sub
      (leadingCoeff_ne_zero.2 (laguerreRealPolynomial_ne_zero hα n)) hz.injective hfact i
    have hode := laguerreRealPolynomial_ode hα n (z i)
    rw [hroot i, hdd] at hode
    have hzi := hzpos i
    rw [sum_inv_sub_half]
    have h2 : (laguerreRealPolynomial (2 * p - 1) n).derivative.eval (z i) *
        (z i * ((p / (z i / 2) - 1) + 2 * ∑ q ∈ univ.erase i, (z i - z q)⁻¹)) = 0 := by
      have : z i * (p / (z i / 2)) = 2 * p := by field_simp
      linear_combination hode + (laguerreRealPolynomial (2 * p - 1) n).derivative.eval (z i) * this
    have := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hd)).resolve_left hzi.ne'
    exact this


/-- Concavity of `p log t - t` on `t > 0` in tangent-line form. -/
theorem laguerre_concave {p : ℝ} (hp : 0 < p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (y ^ p * Real.exp (-y)) - Real.log (x ^ p * Real.exp (-x)) ≤
        (y - x) * (p / x - 1) ∧
      (y ≠ x → Real.log (y ^ p * Real.exp (-y)) - Real.log (x ^ p * Real.exp (-x)) <
        (y - x) * (p / x - 1)) := by
  have e : ∀ t : ℝ, 0 < t → Real.log (t ^ p * Real.exp (-t)) = p * Real.log t - t := fun t ht => by
    rw [Real.log_mul (Real.rpow_pos_of_pos ht p).ne' (Real.exp_pos _).ne', Real.log_rpow ht,
      Real.log_exp]
    ring
  rw [e x hx, e y hy]
  have hexp : (y - x) * (p / x - 1) = p * ((y - x) / x) - (y - x) := by ring
  rw [hexp]
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_le_mul_of_nonneg_left (log_sub_log_le_div hx hy) hp.le
    linarith
  · have := mul_lt_mul_of_pos_left (log_sub_log_lt_div hx hy hne) hp
    linarith

/-- The zeros of `P_n^{(2p-1, 2q-1)}(1 - 2x)` form a strictly increasing equilibrium
configuration in `(0, 1)` for the weight `x^p (1 - x)^q`. -/
theorem jacobi_zeros_equilibrium {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    ∃ ξ : Fin n → ℝ, StrictMono ξ ∧ (∀ i, ξ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ t : ℝ, DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ) (2 * q - 1 : ℂ)
        n (1 - 2 * (t : ℂ)) = 0 ↔ ∃ j, t = ξ j) ∧
      ∀ i, (p / ξ i + q / (ξ i - 1)) + ∑ k ∈ univ.erase i, (ξ i - ξ k)⁻¹ = 0 := by
  have hα : -1 < 2 * p - 1 := by linarith
  have hβ : -1 < 2 * q - 1 := by linarith
  obtain ⟨z, hz, -, hzero⟩ := jacobiPolynomialP_zeros_Ioo hα hβ n
  have hcα : ((2 * p - 1 : ℝ) : ℂ) = (2 * p - 1 : ℂ) := by push_cast; ring
  have hcβ : ((2 * q - 1 : ℝ) : ℂ) = (2 * q - 1 : ℂ) := by push_cast; ring
  set ξ : Fin n → ℝ := fun i => (1 - z (Fin.rev i)) / 2 with hξdef
  have hξ : StrictMono ξ := fun i j hij => by
    have := hz (Fin.rev_lt_rev.2 hij)
    simp only [hξdef]
    linarith
  have hreal : ∀ t : ℝ, DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ)
      (2 * q - 1 : ℂ) n (1 - 2 * (t : ℂ)) = 0 ↔ ∃ j, t = ξ j := fun t => by
    rw [show (1 - 2 * (t : ℂ)) = ((1 - 2 * t : ℝ) : ℂ) by push_cast; ring, ← hcα, ← hcβ,
      hzero]
    simp only [Complex.ofReal_inj, hξdef]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨Fin.rev j, by rw [Fin.rev_rev]; linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨Fin.rev j, by linarith⟩
  have hroot : ∀ i, DLMF.OrthogonalPolynomials.jacobiExtended ((2 * p - 1 : ℝ) : ℂ)
      ((2 * q - 1 : ℝ) : ℂ) n (1 - 2 * (ξ i : ℂ)) = 0 := fun i => by
    rw [jacobiExtended_eq_jacobiPolynomialP (by simpa using hα), hcα, hcβ]
    exact (hreal _).2 ⟨i, rfl⟩
  obtain ⟨hmem, hst⟩ := mem_Ioo_and_stieltjes_equations_of_jacobiExtended_shifted_zeros hα hβ
    hξ hroot
  refine ⟨ξ, hξ, hmem, hreal, fun i => ?_⟩
  have := hst i
  rw [sub_zero, show 2 * p - 1 + 1 = 2 * p by ring, show 2 * q - 1 + 1 = 2 * q by ring] at this
  have e : 2 * ((p / ξ i + q / (ξ i - 1)) + ∑ k ∈ univ.erase i, (ξ i - ξ k)⁻¹) =
      2 * (∑ k ∈ univ.erase i, (ξ i - ξ k)⁻¹) + 2 * p / ξ i + 2 * q / (ξ i - 1) := by ring
  linarith

/-- Concavity of `p log t + q log (1 - t)` on `(0, 1)` in tangent-line form. -/
theorem jacobi_concave {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (y ^ p * (1 - y) ^ q) - Real.log (x ^ p * (1 - x) ^ q) ≤
        (y - x) * (p / x + q / (x - 1)) ∧
      (y ≠ x → Real.log (y ^ p * (1 - y) ^ q) - Real.log (x ^ p * (1 - x) ^ q) <
        (y - x) * (p / x + q / (x - 1))) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have e : ∀ t : ℝ, 0 < t → t < 1 →
      Real.log (t ^ p * (1 - t) ^ q) = p * Real.log t + q * Real.log (1 - t) := fun t h0 h1 => by
    rw [Real.log_mul (Real.rpow_pos_of_pos h0 p).ne'
      (Real.rpow_pos_of_pos (by linarith) q).ne', Real.log_rpow h0, Real.log_rpow (by linarith)]
  rw [e x hx0 hx1, e y hy0 hy1]
  have h1 := mul_le_mul_of_nonneg_left
    (log_sub_log_le_div (by linarith : (0 : ℝ) < 1 - x) (by linarith : (0 : ℝ) < 1 - y)) hq.le
  have hexp : (y - x) * (p / x + q / (x - 1)) =
      p * ((y - x) / x) + q * (((1 - y) - (1 - x)) / (1 - x)) := by
    have : x - 1 ≠ 0 := by linarith
    have : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  rw [hexp]
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_le_mul_of_nonneg_left (log_sub_log_le_div hx0 hy0) hp.le
    linarith
  · have := mul_lt_mul_of_pos_left (log_sub_log_lt_div hx0 hy0 hne) hp
    linarith

/-- A constant factor in a product over pairs of distinct indices. -/
theorem prod_ne_const_mul {n : ℕ} (c : ℝ) (a : Fin n → Fin n → ℝ) :
    (∏ i, ∏ j, if i ≠ j then c * a i j else 1) =
      c ^ (n * (n - 1)) * ∏ i, ∏ j, if i ≠ j then a i j else 1 := by
  have h : ∀ i : Fin n, (∏ j, if i ≠ j then c * a i j else 1) =
      c ^ (n - 1) * ∏ j, if i ≠ j then a i j else 1 := fun i => by
    have e : ∀ j, (if i ≠ j then c * a i j else 1) =
        (if i ≠ j then c else 1) * (if i ≠ j then a i j else 1) := fun j => by
      split_ifs <;> simp
    simp_rw [e, prod_mul_distrib]
    congr 1
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_ne, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  simp_rw [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm (n - 1)]

/-- `∏_{j=1}^n f(j) = ∏_{k<n} f(k+1)`. -/
theorem prod_Icc_one_eq_prod_range_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Icc 1 n, f j = ∏ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- The products `∏ ξᵢ` and `∏ (1 - ξᵢ)` over the zeros of `P_n^{(2p-1,2q-1)}(1 - 2x)`, from the
values at `±1` and the leading coefficient. -/
theorem jacobi_prod_zeros {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ} {ξ : Fin n → ℝ}
    (hinj : Function.Injective ξ)
    (hroot : ∀ i, DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ) (2 * q - 1 : ℂ)
      n (1 - 2 * (ξ i : ℂ)) = 0) :
    (∏ i, ξ i) * (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) =
        (ascPochhammer ℝ n).eval (2 * p) ∧
      (∏ i, (1 - ξ i)) * (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) =
        (ascPochhammer ℝ n).eval (2 * q) := by
  have hα : -1 < 2 * p - 1 := by linarith
  have hβ : -1 < 2 * q - 1 := by linarith
  have hz : Function.Injective fun i => 1 - 2 * ξ i := fun i j h => hinj (by
    simp only at h; linarith)
  have hPz : ∀ i, (jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).eval (1 - 2 * ξ i) = 0 :=
    fun i => by
      apply Complex.ofReal_injective
      rw [eval_jacobiRealPolynomial hα]
      push_cast
      exact hroot i
  have hfact := eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero hz
    (by rw [jacobiRealPolynomial_natDegree hα hβ, Fintype.card_fin]) hPz
  have hlc : (jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).leadingCoeff =
      (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1) / n.factorial *
        (1 / 2) ^ n := by
    apply Complex.ofReal_injective
    have h := (jacobiPolynomial_ofReal_natDegree_lc hα hβ n).2
    rw [← map_jacobiRealPolynomial, leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,
      ← jacobiCoeffR_ofReal] at h
    rw [show ((jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).leadingCoeff : ℂ) =
      algebraMap ℝ ℂ (jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).leadingCoeff from rfl, h]
    simp only [jacobiCoeffR, Nat.sub_self, ascPochhammer_zero, eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one]
    push_cast
    ring
  rw [hlc] at hfact
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).eval 1 =
      (ascPochhammer ℝ n).eval (2 * p) / n.factorial := by
    apply Complex.ofReal_injective
    rw [eval_jacobiRealPolynomial hα, Complex.ofReal_one, jacobiPolynomialP_one,
      show ((2 * p - 1 : ℝ) : ℂ) + 1 = ((2 * p : ℝ) : ℂ) by push_cast; ring,
      pochhammer_ofReal_eq_eval]
    push_cast
    rfl
  have hm1 : (jacobiRealPolynomial (2 * p - 1) (2 * q - 1) n).eval (-1) =
      (-1) ^ n * (ascPochhammer ℝ n).eval (2 * q) / n.factorial := by
    apply Complex.ofReal_injective
    rw [eval_jacobiRealPolynomial hα, ← jacobiExtended_eq_jacobiPolynomialP (by simpa using hα),
      Complex.ofReal_neg, Complex.ofReal_one, jacobiExtended_neg_one,
      show ((2 * q - 1 : ℝ) : ℂ) + 1 = ((2 * q : ℝ) : ℂ) by push_cast; ring,
      pochhammer_ofReal_eq_eval]
    push_cast
    rfl
  have e1 := congrArg (eval 1) hfact
  have em1 := congrArg (eval (-1)) hfact
  rw [h1] at e1
  rw [hm1] at em1
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at e1 em1
  have p1 : ∏ i, (1 - (1 - 2 * ξ i)) = 2 ^ n * ∏ i, ξ i := by
    rw [show (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have pm1 : ∏ i, (-1 - (1 - 2 * ξ i)) = (-1) ^ n * 2 ^ n * ∏ i, (1 - ξ i) := by
    rw [← mul_pow, show (-1 * 2 : ℝ) ^ n = ∏ _i : Fin n, (-1 * 2 : ℝ) by simp,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [p1] at e1
  rw [pm1] at em1
  have h2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  set E := (ascPochhammer ℝ n).eval (n + (2 * p - 1) + (2 * q - 1) + 1)
  field_simp at e1 em1
  constructor
  · linear_combination -e1 - (∏ i, ξ i) * E * h2
  · linear_combination -em1 - (∏ i, (1 - ξ i)) * E * h2

/-- The discriminant of the zeros of `P_n^{(2p-1,2q-1)}(1 - 2x)` (AAR Theorem 8.5.3 rescaled). -/
theorem jacobi_disc_zeros {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ} {ξ : Fin n → ℝ}
    (hinj : Function.Injective ξ)
    (hroot : ∀ i, DLMF.OrthogonalPolynomials.jacobiPolynomialP (2 * p - 1 : ℂ) (2 * q - 1 : ℂ)
      n (1 - 2 * (ξ i : ℂ)) = 0) :
    (∏ i, ∏ j, if i < j then (ξ i - ξ j) ^ 2 else 1) =
      ∏ j : Fin n, ((j : ℝ) + 1) ^ (j.val + 1) * ((j : ℝ) + 1 + (2 * p - 1)) ^ j.val *
        ((j : ℝ) + 1 + (2 * q - 1)) ^ j.val /
          ((n : ℝ) + j + 1 + (2 * p - 1) + (2 * q - 1)) ^ (n + j.val - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hα : -1 < 2 * p - 1 := by linarith
  have hβ : -1 < 2 * q - 1 := by linarith
  have hz : Function.Injective fun i => 1 - 2 * ξ i := fun i j h => hinj (by
    simp only at h; linarith)
  have hD := jacobiPolynomialP_prod_sq_sub hn.ne' hα hβ (fun i => 1 - 2 * ξ i)
    (fun i => by push_cast; exact hroot i) hz
  have hDR : (∏ i : Fin n, ∏ j : Fin n,
      if i < j then ((1 - 2 * ξ i) - (1 - 2 * ξ j)) ^ 2 else (1 : ℝ)) =
      (2 : ℝ) ^ (n * (n - 1)) * ∏ j : Fin n, ((j : ℝ) + 1) ^ (j.val + 1) *
        ((j : ℝ) + 1 + (2 * p - 1)) ^ j.val * ((j : ℝ) + 1 + (2 * q - 1)) ^ j.val /
          ((n : ℝ) + j + 1 + (2 * p - 1) + (2 * q - 1)) ^ (n + j.val - 1) := by
    apply Complex.ofReal_injective
    push_cast at hD ⊢
    convert hD using 3 with i _ j _
    · simp only [Fin.lt_def]
      split_ifs <;> push_cast <;> ring
  have hnn : ∀ g : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ g i j) →
      0 ≤ ∏ i, ∏ j, if i < j then g i j else (1 : ℝ) := fun g hg =>
    prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> simp [hg]
  have hsq : (∏ i : Fin n, ∏ j : Fin n,
      if i < j then ((1 - 2 * ξ i) - (1 - 2 * ξ j)) ^ 2 else (1 : ℝ)) =
      (2 : ℝ) ^ (n * (n - 1)) * ∏ i, ∏ j, if i < j then (ξ i - ξ j) ^ 2 else 1 := by
    refine (pow_left_inj₀ (hnn _ fun i j => sq_nonneg _)
      (mul_nonneg (by positivity) (hnn _ fun i j => sq_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, prod_pairs_sq_of_symm _ fun i j => by ring,
      prod_pairs_sq_of_symm _ fun i j => by ring, ← pow_mul,
      show (2 : ℝ) ^ (n * (n - 1) * 2) = 4 ^ (n * (n - 1)) by
        rw [mul_comm, pow_mul]; norm_num, ← prod_ne_const_mul]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by split_ifs <;> ring
  rw [hsq] at hDR
  exact mul_left_cancel₀ (by positivity) hDR

/-- The factorwise identity behind the closed form of AAR Theorem 8.5.2. -/
theorem jacobi_sq_factor {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n k : ℕ} (hn : 0 < n) :
    ((2 * p + k) / (n + (2 * p - 1) + (2 * q - 1) + 1 + k)) ^ (2 * p) *
        ((2 * q + k) / (n + (2 * p - 1) + (2 * q - 1) + 1 + k)) ^ (2 * q) *
        (((k : ℝ) + 1) ^ (k + 1) * ((k : ℝ) + 1 + (2 * p - 1)) ^ k *
          ((k : ℝ) + 1 + (2 * q - 1)) ^ k /
            ((n : ℝ) + k + 1 + (2 * p - 1) + (2 * q - 1)) ^ (n + k - 1)) =
      (2 * p + ((k + 1 : ℕ) : ℝ) - 1) ^ (2 * p + ((k + 1 : ℕ) : ℝ) - 1) *
          (2 * q + ((k + 1 : ℕ) : ℝ) - 1) ^ (2 * q + ((k + 1 : ℕ) : ℝ) - 1) *
          ((k + 1 : ℕ) : ℝ) ^ (k + 1) /
        (2 * p + 2 * q + n + ((k + 1 : ℕ) : ℝ) - 2) ^
          (2 * p + 2 * q + n + ((k + 1 : ℕ) : ℝ) - 2) := by
  set a : ℝ := 2 * p + k with ha
  set b : ℝ := 2 * q + k with hb
  set c : ℝ := 2 * p + 2 * q + n + k - 1 with hc
  have ha0 : 0 < a := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hb0 : 0 < b := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hnk : ((n + k - 1 : ℕ) : ℝ) = n + k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast
  rw [show (n : ℝ) + (2 * p - 1) + (2 * q - 1) + 1 + k = c by rw [hc]; ring,
    show (k : ℝ) + 1 + (2 * p - 1) = a by rw [ha]; ring,
    show (k : ℝ) + 1 + (2 * q - 1) = b by rw [hb]; ring,
    show (n : ℝ) + k + 1 + (2 * p - 1) + (2 * q - 1) = c by rw [hc]; ring,
    show 2 * p + ((k : ℝ) + 1) - 1 = a by rw [ha]; ring,
    show 2 * q + ((k : ℝ) + 1) - 1 = b by rw [hb]; ring,
    show 2 * p + 2 * q + n + ((k : ℝ) + 1) - 2 = c by rw [hc]; ring]
  rw [Real.div_rpow ha0.le hc0.le, Real.div_rpow hb0.le hc0.le]
  have e1 : a ^ a = a ^ (2 * p) * a ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha0, ha]
  have e2 : b ^ b = b ^ (2 * q) * b ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb0, hb]
  have e3 : c ^ c = c ^ (2 * p) * c ^ (2 * q) * c ^ (n + k - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc0, ← Real.rpow_add hc0, hnk, hc]; ring_nf
  rw [e1, e2, e3]
  have : 0 < c ^ (2 * p) := Real.rpow_pos_of_pos hc0 _
  have : 0 < c ^ (2 * q) := Real.rpow_pos_of_pos hc0 _
  have : 0 < c ^ (n + k - 1) := pow_pos hc0 _
  field_simp

/-- Scaling a configuration by `a` multiplies the product of squared gaps by `|a|^{n(n-1)}`. -/
theorem prod_pairs_sq_mul_left {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    (∏ i, ∏ j, if i < j then (a * x i - a * x j) ^ 2 else 1) =
      |a| ^ (n * (n - 1)) * ∏ i, ∏ j, if i < j then (x i - x j) ^ 2 else 1 := by
  have hnn : ∀ g : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ g i j) →
      0 ≤ ∏ i, ∏ j, if i < j then g i j else (1 : ℝ) := fun g hg =>
    prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> simp [hg]
  refine (pow_left_inj₀ (hnn _ fun i j => sq_nonneg _)
    (mul_nonneg (by positivity) (hnn _ fun i j => sq_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, prod_pairs_sq_of_symm _ fun i j => by ring,
    prod_pairs_sq_of_symm _ fun i j => by ring, ← pow_mul, mul_comm (n * (n - 1)), pow_mul,
    sq_abs, ← prod_ne_const_mul]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by split_ifs <;> ring

/-- Twice the number of ordered pairs `i < j` in `Fin n` is `n² - n`. -/
theorem two_mul_sum_ite_lt {n : ℕ} :
    2 * ∑ q : Fin n, ∑ r : Fin n, (if q < r then (1 : ℝ) else 0) = (n : ℝ) ^ 2 - n := by
  have h1 : ∑ _q : Fin n, ∑ _r : Fin n, (1 : ℝ) = (n : ℝ) ^ 2 := by simp [sq]
  have h2 : ∑ q : Fin n, ∑ r : Fin n, (if r < q then (1 : ℝ) else 0) =
      ∑ q : Fin n, ∑ r : Fin n, (if q < r then (1 : ℝ) else 0) := sum_comm
  have h3 : ∑ q : Fin n, ∑ r : Fin n, (if q = r then (1 : ℝ) else 0) = n := by simp
  have h4 : ∑ _q : Fin n, ∑ _r : Fin n, (1 : ℝ) =
      ∑ q : Fin n, ∑ r : Fin n, (if q < r then (1 : ℝ) else 0) +
        ∑ q : Fin n, ∑ r : Fin n, (if r < q then (1 : ℝ) else 0) +
          ∑ q : Fin n, ∑ r : Fin n, (if q = r then (1 : ℝ) else 0) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
    rcases lt_trichotomy q r with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  linarith

/-- The sum of a Laguerre equilibrium configuration: `∑ ξᵢ = n p + n(n-1)/2`. -/
theorem sum_of_laguerre_equilibrium {n : ℕ} {p : ℝ} {ξ : Fin n → ℝ} (hξ : StrictMono ξ)
    (hξpos : ∀ i, 0 < ξ i) (heq : ∀ i, (p / ξ i - 1) + ∑ q ∈ univ.erase i, (ξ i - ξ q)⁻¹ = 0) :
    2 * ∑ i, ξ i = 2 * n * p + ((n : ℝ) ^ 2 - n) := by
  have h := sum_ite_lt_div_sub ξ ξ
  have hl : ∑ q, ∑ r, (if q < r then (ξ r - ξ q) / (ξ r - ξ q) else 0) =
      ∑ q : Fin n, ∑ r : Fin n, (if q < r then (1 : ℝ) else 0) :=
    sum_congr rfl fun q _ => sum_congr rfl fun r _ => by
      split_ifs with hqr
      · exact div_self (sub_pos.2 (hξ hqr)).ne'
      · rfl
  have hr : ∀ i, ξ i * ∑ q ∈ univ.erase i, (ξ i - ξ q)⁻¹ = ξ i - p := fun i => by
    have := heq i
    have h0 := (hξpos i).ne'
    field_simp at this ⊢
    linarith
  rw [hl] at h
  simp_rw [hr, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [two_mul_sum_ite_lt (n := n)]

/-- The product of the zeros of `L_n^{(2p-1)}`. -/
theorem prod_of_laguerre_zeros {p : ℝ} (hp : 0 < p) {n : ℕ} {ξ : Fin n → ℝ}
    (hinj : Function.Injective ξ)
    (hroot : ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL (2 * p - 1 : ℂ) n
      (2 * (ξ i : ℂ)) = 0) :
    ∏ i, (2 * ξ i) = (ascPochhammer ℝ n).eval (2 * p) := by
  have hα : -1 < 2 * p - 1 := by linarith
  have hz : Function.Injective fun i => 2 * ξ i := fun i j h => hinj (by
    simp only at h; linarith)
  have hPz : ∀ i, (laguerreRealPolynomial (2 * p - 1) n).eval (2 * ξ i) = 0 := fun i => by
    apply Complex.ofReal_injective
    rw [eval_laguerreRealPolynomial]
    push_cast
    exact hroot i
  have hfact := eq_C_leadingCoeff_mul_prod_X_sub_C_of_eval_eq_zero hz
    (by rw [laguerreRealPolynomial_natDegree hα, Fintype.card_fin]) hPz
  have hlc0 : (laguerreRealPolynomial (2 * p - 1) n).leadingCoeff = (-1) ^ n / n.factorial ∧
      (laguerreRealPolynomial (2 * p - 1) n).eval 0 =
        (ascPochhammer ℝ n).eval (2 * p - 1 + 1) / n.factorial := by
    have hpoch : 0 < (ascPochhammer ℝ n).eval (2 * p - 1 + 1) := ascPochhammer_pos n _ (by linarith)
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    constructor
    · rw [leadingCoeff, laguerreRealPolynomial_natDegree hα, laguerreRealPolynomial_coeff]
      simp only [Nat.lt_add_one, ↓reduceIte]
      rw [laguerreCoeffR, ascPochhammer_eval_neg_eq_descPochhammer,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
      field_simp
    · rw [← coeff_zero_eq_eval_zero, laguerreRealPolynomial_coeff]
      simp [laguerreCoeffR]
  obtain ⟨hlc, h0⟩ := hlc0
  have e0 := congrArg (eval 0) hfact
  rw [h0, hlc] at e0
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub] at e0
  rw [prod_neg, card_univ, Fintype.card_fin, show 2 * p - 1 + 1 = 2 * p by ring] at e0
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp at e0
  linear_combination -e0 - (∏ i, (2 * ξ i)) * h1

/-- The product of the squared gaps of the zeros of `L_n^{(2p-1)}` (AAR (8.6.8), DLMF 18.16.20
without the leading-coefficient factor). -/
theorem disc_of_laguerre_zeros {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) {ξ : Fin n → ℝ}
    (hinj : Function.Injective ξ)
    (hroot : ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL (2 * p - 1 : ℂ) n
      (2 * (ξ i : ℂ)) = 0) :
    (∏ i, ∏ j, if i < j then (2 * ξ i - 2 * ξ j) ^ 2 else 1) =
      ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (2 * p + j - 1) ^ (j - 1) := by
  have hα : -1 < 2 * p - 1 := by linarith
  have hz : Function.Injective fun i => 2 * ξ i := fun i j h => hinj (by
    simp only at h; linarith)
  have h := laguerrePolynomialL_discriminant hα hn (fun i => 2 * ξ i) hz
    (fun i => by push_cast; exact hroot i)
  rw [rootDiscriminant_def] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hlc : ((-1 : ℝ) ^ n / n.factorial) ^ (2 * (n : ℤ) - 2) =
      ((n.factorial : ℝ) ^ (2 * (n - 1)))⁻¹ := by
    rw [show 2 * (n : ℤ) - 2 = ((2 * (n - 1) : ℕ) : ℤ) by omega, zpow_natCast, div_pow,
      ← pow_mul, show n * (2 * (n - 1)) = 2 * (n * (n - 1)) by ring, pow_mul, neg_one_sq,
      one_pow, one_div]
  rw [hlc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hf)] at h
  rw [h, ← Finset.prod_range_add_one_eq_factorial, prod_Icc_one_eq_prod_range_succ,
    prod_Icc_one_eq_prod_range_succ, Nat.cast_prod, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [← mul_assoc, ← zpow_natCast ((k : ℝ) + 1) (2 * (n - 1)), ← zpow_add₀ hk0,
    show ((2 * (n - 1) : ℕ) : ℤ) + ((k : ℤ) + 1 - 2 * n + 2) = ((k + 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  ring

/-- Stieltjes' characterization for the Laguerre weight `x^p e^{-x}` on `[0, ∞)`: given the
equilibrium configuration `ξ`, the maximizers of the energy are the rearrangements of `ξ`. -/
theorem laguerre_energy_maximizes_iff {n : ℕ} {p : ℝ} (hp : 0 < p) {ξ : Fin n → ℝ}
    (hξ : StrictMono ξ) (hξpos : ∀ i, 0 < ξ i)
    (heq : ∀ i, (p / ξ i - 1) + ∑ q ∈ univ.erase i, (ξ i - ξ q)⁻¹ = 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
      (∏ i, y i ^ p * Real.exp (-y i)) * (∏ i, ∏ j, if i < j then |y i - y j| else 1) ≤
        (∏ i, x i ^ p * Real.exp (-x i)) * (∏ i, ∏ j, if i < j then |x i - x j| else 1)) ↔
      Function.Injective x ∧ ∀ i, ∃ j, x i = ξ j := by
  have h := energy_maximizes_iff (D := Set.Ici 0) (I := Set.Ioi 0)
    (w := fun t => t ^ p * Real.exp (-t)) (L := fun t => p / t - 1) Set.Ioi_subset_Ici_self
    (fun t ht => mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos _))
    (fun t (ht : 0 ≤ t) hne => lt_of_le_of_ne ht (by
      rintro rfl; exact hne (by simp [Real.zero_rpow hp.ne'])))
    (fun x hx y hy => laguerre_concave hp hx hy) hξ hξpos heq (x := x) hx
  simpa only [Set.mem_Ici] using h

/-- The square of the product of the distances over ordered pairs. -/
theorem sq_prod_pairs_abs {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, ∏ j, if i < j then |x i - x j| else 1) ^ 2 =
      ∏ i, ∏ j, if i < j then (x i - x j) ^ 2 else 1 := by
  rw [← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [sq_abs]

/-- The squared Laguerre energy of a scaled configuration `a v`. -/
theorem sq_laguerre_energy_mul_left {n : ℕ} (t : ℝ) {a : ℝ} (ha : 0 < a) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    ((∏ i, (a * v i) ^ (t / 2) * Real.exp (-(a * v i))) *
        ∏ i, ∏ j, if i < j then |a * v i - a * v j| else 1) ^ 2 =
      (a ^ n * ∏ i, v i) ^ t * Real.exp (-(2 * a * ∑ i, v i)) * a ^ (n * (n - 1)) *
        ∏ i, ∏ j, if i < j then (v i - v j) ^ 2 else 1 := by
  have hav : ∀ i, 0 ≤ a * v i := fun i => mul_nonneg ha.le (hv i)
  rw [mul_pow, sq_prod_pairs_abs, prod_pairs_sq_mul_left, abs_of_pos ha, ← prod_pow]
  have hw : ∀ i, ((a * v i) ^ (t / 2) * Real.exp (-(a * v i))) ^ 2 =
      (a * v i) ^ t * Real.exp (-(2 * a * v i)) := fun i => by
    rw [mul_pow, ← Real.rpow_natCast ((a * v i) ^ (t / 2)) 2, ← Real.rpow_mul (hav i),
      ← Real.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  rw [prod_congr rfl fun i _ => hw i, prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun i _ => hav i), ← Real.exp_sum, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin,
    show ∑ i, -(2 * a * v i) = -(2 * a * ∑ i, v i) by rw [mul_sum, ← sum_neg_distrib]]
  ring

/-- The Laguerre zeros `ξ` of `L_n^{(t-1)}(2·)`, scaled to `yᵢ = 2ξᵢ / c` with
`c = (n + t - 1)/s`, have sum `n s`, product `(t)_n / cⁿ` and discriminant
`c^{-n(n-1)} ∏_{j=1}^n j^j (t + j - 1)^{j-1}`. -/
theorem scaled_laguerre_zeros_constraints {n : ℕ} (hn : 2 ≤ n) {s P t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (htP : (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P)
    {ξ : Fin n → ℝ} (hξ : StrictMono ξ) (hξpos : ∀ i, 0 < ξ i)
    (heq : ∀ i, (t / 2 / ξ i - 1) + ∑ q ∈ univ.erase i, (ξ i - ξ q)⁻¹ = 0)
    (hroot : ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL
      (2 * ((t / 2 : ℝ) : ℂ) - 1) n (2 * (ξ i : ℂ)) = 0) :
    ∑ i, (((n : ℝ) + t - 1) / s)⁻¹ * (2 * ξ i) = n * s ∧
      ∏ i, (((n : ℝ) + t - 1) / s)⁻¹ * (2 * ξ i) = P ∧
      siegelDiscriminant (fun i => (((n : ℝ) + t - 1) / s)⁻¹ * (2 * ξ i)) =
        (((n : ℝ) + t - 1) / s) ^ (-(n * (n - 1) : ℤ)) *
          ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1) := by
  set c : ℝ := ((n : ℝ) + t - 1) / s with hcdef
  have hn0 : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := div_pos (by linarith) hs
  have ht2 : 0 < t / 2 := half_pos ht
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_sum, ← mul_sum, sum_of_laguerre_equilibrium hξ hξpos heq]
    have hne : (n : ℝ) + t - 1 ≠ 0 := by linarith
    rw [hcdef]
    field_simp
    ring
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_of_laguerre_zeros ht2 hξ.injective hroot, show 2 * (t / 2) = t by ring, inv_pow,
      ← div_eq_inv_mul, ← htP]
  · rw [siegelDiscriminant_def]
    simp only [← Fin.lt_def]
    rw [prod_pairs_sq_mul_left, disc_of_laguerre_zeros ht2 hn0 hξ.injective hroot,
      abs_of_pos (inv_pos.2 hc), inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    · congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    · refine prod_congr rfl fun j _ => ?_
      ring_nf

end Electrostatic

/-- Among positive configurations of prescribed sum and product, the largest root
discriminant is attained exactly at the scaled Laguerre zero configurations.
Andrews–Askey–Roy, *Special Functions*, Lemma 8.6.3, pp. 420–422. The exact maximum is retained, as
are all permutations. -/
theorem siegelDiscriminant_le_laguerre_maximum {n : ℕ} (hn : 2 ≤ n)
    {s P t : ℝ} (hs : 0 < s) (hP : 0 < P) (hPs : P < s ^ n)
    (ht : 0 < t)
    (htP : (ascPochhammer ℝ n).eval t / (((n : ℝ) + t - 1) / s) ^ n = P)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = n * s) (hprod : ∏ i, x i = P) :
    let c := ((n : ℝ) + t - 1) / s
    let M := c ^ (-(n * (n - 1) : ℤ)) *
      ∏ j ∈ Icc 1 n, (j : ℝ) ^ j * (t + j - 1) ^ (j - 1)
    siegelDiscriminant x ≤ M ∧
      (siegelDiscriminant x = M ↔ Function.Injective x ∧
        ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL (t - 1 : ℂ) n
          (c * x i) = 0) := by
  intro c M
  -- `hPs` is not used by the proof.
  have _ := hPs
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := div_pos (by linarith) hs
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨ξ, hξ, hξpos, hroots, heq⟩ := Electrostatic.laguerre_zeros_equilibrium ht2 n
  have hroot : ∀ i, DLMF.OrthogonalPolynomials.laguerrePolynomialL
      (2 * ((t / 2 : ℝ) : ℂ) - 1) n (2 * (ξ i : ℂ)) = 0 := fun i => (hroots _).2 ⟨i, rfl⟩
  -- The energy and the constrained configurations.
  let F : (Fin n → ℝ) → ℝ := fun u => (∏ i, u i ^ (t / 2) * Real.exp (-u i)) *
    ∏ i, ∏ j, if i < j then |u i - u j| else 1
  let K : ℝ := ((c / 2) ^ n * P) ^ t * Real.exp (-(2 * (c / 2) * (n * s))) *
    (c / 2) ^ (n * (n - 1))
  have hKpos : 0 < K := by positivity
  have hFsq : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = n * s → ∏ i, v i = P →
      F (fun i => c / 2 * v i) ^ 2 = K * siegelDiscriminant v := fun v hv hvs hvp => by
    simp only [F, K]
    rw [Electrostatic.sq_laguerre_energy_mul_left t (half_pos hc) hv, hvs, hvp,
      siegelDiscriminant_def]
    simp only [Fin.lt_def]
  -- The scaled Laguerre zeros satisfy the constraints and give the value `M`.
  let y : Fin n → ℝ := fun i => c⁻¹ * (2 * ξ i)
  have hyξ : (fun i => c / 2 * y i) = ξ := funext fun i => by
    simp only [y]; field_simp
  obtain ⟨hysum, hyprod, hyΔ⟩ :=
    Electrostatic.scaled_laguerre_zeros_constraints hn hs ht htP hξ hξpos heq hroot
  -- Comparison of energies.
  have hFnn : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → 0 ≤ F v := fun v hv =>
    mul_nonneg (prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hv i) _) (Real.exp_pos _).le)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => by split_ifs <;> positivity)
  have hξnn : ∀ i, 0 ≤ ξ i := fun i => (hξpos i).le
  have hmax : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → F v ≤ F ξ :=
    (Electrostatic.laguerre_energy_maximizes_iff ht2 hξ hξpos heq hξnn).2
      ⟨hξ.injective, fun i => ⟨i, rfl⟩⟩
  have hFξ : F ξ ^ 2 = K * M := by
    have := hFsq y (fun i => mul_nonneg (inv_pos.2 hc).le (by linarith [hξpos i])) hysum hyprod
    rwa [hyξ, hyΔ] at this
  have hu : ∀ i, 0 ≤ c / 2 * x i := fun i => mul_nonneg (half_pos hc).le (hx i).le
  have hFx := hFsq x (fun i => (hx i).le) hsum hprod
  refine ⟨?_, ?_⟩
  · have := pow_le_pow_left₀ (hFnn _ hu) (hmax _ hu) 2
    rw [hFx, hFξ] at this
    exact le_of_mul_le_mul_left this hKpos
  have key : siegelDiscriminant x = M ↔ ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) →
      F v ≤ F (fun i => c / 2 * x i) := by
    constructor
    · intro h v hv
      rw [(pow_left_inj₀ (hFnn _ hu) (hFnn ξ hξnn) two_ne_zero).1 (by rw [hFx, hFξ, h])]
      exact hmax v hv
    · intro h
      have e := congrArg (· ^ 2) (le_antisymm (hmax _ hu) (h ξ hξnn))
      simp only [hFx, hFξ] at e
      exact mul_left_cancel₀ hKpos.ne' e
  rw [key, Electrostatic.laguerre_energy_maximizes_iff ht2 hξ hξpos heq hu]
  refine and_congr ⟨fun h i j hij => h (by simp only [hij]), fun h i j hij =>
    h (mul_left_cancel₀ (half_pos hc).ne' hij)⟩ (forall_congr' fun i => ?_)
  rw [← hroots]
  constructor <;> intro h <;> convert h using 2 <;> push_cast <;> ring

end DLMF.Selberg
