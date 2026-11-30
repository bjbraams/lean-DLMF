/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.OrthogonalPolynomials.Hahn.CharlierAndConnections
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Basic.GaussSeries

/-!
# Summation by parts for discrete orthogonal polynomials

The second-order difference operator, summation by parts and the resulting orthogonality
criteria on `{0, …, N}` and on `ℕ`, summability of the Charlier and Meixner weights, and the
Meixner recurrence (DLMF 18.22.2).

## Main definitions

* `differenceOperator`: the second-order difference operator `B Δ⁺ + D Δ⁻` at a point.
* `hgPoly`: the terminating sum `F(-n, -x; b; z)` as a polynomial in `x`.

## Main results

* `sum_range_orthogonal`, `tsum_orthogonal`, `hasSum_orthogonal_poly`: orthogonality from the
  eigenvalue equation of `differenceOperator`.
* `summable_charlierWeight`, `summable_meixnerWeight`: summability of the weighted series.
* `meixner_recurrence`: DLMF 18.22.2.
-/

public section

open Complex Polynomial MeasureTheory Filter

open scoped Real Nat Topology

open DLMF.Hypergeometric

open DLMF.Confluent

noncomputable section

set_option autoImplicit false

namespace DLMF.OrthogonalPolynomials

/-! ### Orthogonality and recurrences of the discrete families

Orthogonality is obtained from the symmetry of the second-order difference operator
`B Δ⁺ + D Δ⁻` against the weight (summation by parts with the Pearson relation
`w(x+1) D(x+1) = w(x) B(x)`) and from distinct eigenvalues. The squared norms follow from
the three-term recurrences in the degree. -/

namespace DiscreteOrthogonality

/-- The second-order difference operator `B Δ⁺ + D Δ⁻` at a point. -/
@[expose]
def differenceOperator (B D f : ℂ → ℂ) (x : ℂ) : ℂ :=
  B x * (f (x + 1) - f x) + D x * (f (x - 1) - f x)

/-- `differenceOperator` unfolds to its defining formula. -/
theorem differenceOperator_def (B D f : ℂ → ℂ) (x : ℂ) :
    differenceOperator B D f x = B x * (f (x + 1) - f x) + D x * (f (x - 1) - f x) := rfl

/-- Summation by parts on `{0, …, N}`. -/
theorem sum_range_mul_differenceOperator (N : ℕ) (w : ℕ → ℂ) (B D f g : ℂ → ℂ)
    (hD0 : D 0 = 0) (hBN : B N = 0)
    (hP : ∀ x < N, w (x + 1) * D ((x : ℂ) + 1) = w x * B x) :
    ∑ x ∈ Finset.range (N + 1), w x * g x * differenceOperator B D f x =
      -∑ x ∈ Finset.range N, w x * B x * (f ((x : ℂ) + 1) - f x) *
        (g ((x : ℂ) + 1) - g x) := by
  simp only [differenceOperator, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [hBN, Nat.cast_zero, hD0, mul_zero, zero_mul, add_zero]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := hP x (Finset.mem_range.mp hx)
  push_cast
  rw [show (x : ℂ) + 1 - 1 = x by ring]
  linear_combination (g ((x : ℂ) + 1) * (f x - f ((x : ℂ) + 1))) * h

/-- Symmetry of the operator on `{0, …, N}`. -/
theorem sum_range_mul_differenceOperator_symm (N : ℕ) (w : ℕ → ℂ) (B D f g : ℂ → ℂ)
    (hD0 : D 0 = 0) (hBN : B N = 0)
    (hP : ∀ x < N, w (x + 1) * D ((x : ℂ) + 1) = w x * B x) :
    ∑ x ∈ Finset.range (N + 1), w x * g x * differenceOperator B D f x =
      ∑ x ∈ Finset.range (N + 1), w x * f x * differenceOperator B D g x := by
  rw [sum_range_mul_differenceOperator N w B D f g hD0 hBN hP,
      sum_range_mul_differenceOperator N w B D g f hD0 hBN hP]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Finite orthogonality from the eigenvalue equation. -/
theorem sum_range_orthogonal (N : ℕ) (w : ℕ → ℂ) (B D f g : ℂ → ℂ) {ef eg : ℂ}
    (hD0 : D 0 = 0) (hBN : B N = 0)
    (hP : ∀ x < N, w (x + 1) * D ((x : ℂ) + 1) = w x * B x)
    (hf : ∀ x : ℕ, x ≤ N → differenceOperator B D f x = ef * f x)
    (hg : ∀ x : ℕ, x ≤ N → differenceOperator B D g x = eg * g x) (hne : ef ≠ eg) :
    ∑ x ∈ Finset.range (N + 1), f x * g x * w x = 0 := by
  have h := sum_range_mul_differenceOperator_symm N w B D f g hD0 hBN hP
  have e1 : ∑ x ∈ Finset.range (N + 1), w x * g x * differenceOperator B D f x =
      ef * ∑ x ∈ Finset.range (N + 1), f x * g x * w x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hf x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    ring
  have e2 : ∑ x ∈ Finset.range (N + 1), w x * f x * differenceOperator B D g x =
      eg * ∑ x ∈ Finset.range (N + 1), f x * g x * w x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    ring
  rw [e1, e2] at h
  have : (ef - eg) * ∑ x ∈ Finset.range (N + 1), f x * g x * w x = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- Summation by parts on `ℕ`. -/
theorem tsum_mul_differenceOperator (w : ℕ → ℂ) (B D f g : ℂ → ℂ) (hD0 : D 0 = 0)
    (hP : ∀ x : ℕ, w (x + 1) * D ((x : ℂ) + 1) = w x * B x)
    (h1 : Summable fun x : ℕ => w x * g x * (B x * (f ((x : ℂ) + 1) - f x)))
    (h2 : Summable fun x : ℕ => w x * g x * (D x * (f ((x : ℂ) - 1) - f x))) :
    ∑' x : ℕ, w x * g x * differenceOperator B D f x =
      -∑' x : ℕ, w x * B x * (f ((x : ℂ) + 1) - f x) * (g ((x : ℂ) + 1) - g x) := by
  have h2' := (summable_nat_add_iff 1).mpr h2
  have e : (fun x : ℕ => w x * g x * differenceOperator B D f x) = fun x =>
      w x * g x * (B x * (f ((x : ℂ) + 1) - f x)) +
        w x * g x * (D x * (f ((x : ℂ) - 1) - f x)) := by
    funext x; simp only [differenceOperator]; ring
  rw [e, h1.tsum_add h2, h2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, hD0, zero_mul, mul_zero, zero_add]
  rw [← h1.tsum_add h2', ← tsum_neg]
  congr 1
  funext x
  have h := hP x
  push_cast
  rw [show (x : ℂ) + 1 - 1 = x by ring]
  linear_combination (g ((x : ℂ) + 1) * (f x - f ((x : ℂ) + 1))) * h

/-- Infinite orthogonality from the eigenvalue equation. -/
theorem tsum_orthogonal (w : ℕ → ℂ) (B D f g : ℂ → ℂ) {ef eg : ℂ} (hD0 : D 0 = 0)
    (hP : ∀ x : ℕ, w (x + 1) * D ((x : ℂ) + 1) = w x * B x)
    (h1 : Summable fun x : ℕ => w x * g x * (B x * (f ((x : ℂ) + 1) - f x)))
    (h2 : Summable fun x : ℕ => w x * g x * (D x * (f ((x : ℂ) - 1) - f x)))
    (h1' : Summable fun x : ℕ => w x * f x * (B x * (g ((x : ℂ) + 1) - g x)))
    (h2' : Summable fun x : ℕ => w x * f x * (D x * (g ((x : ℂ) - 1) - g x)))
    (hf : ∀ x : ℕ, differenceOperator B D f x = ef * f x) (hg : ∀ x : ℕ,
        differenceOperator B D g x = eg * g x)
    (hne : ef ≠ eg) :
    ∑' x : ℕ, f x * g x * w x = 0 := by
  have e1 : (fun x : ℕ => w x * g x * differenceOperator B D f x) = fun x : ℕ => ef *
      (f x * g x * w x) := by
    funext x; rw [hf x]; ring
  have e2 : (fun x : ℕ => w x * f x * differenceOperator B D g x) = fun x : ℕ => eg *
      (f x * g x * w x) := by
    funext x; rw [hg x]; ring
  have h3 : ∑' x : ℕ, w x * B x * (f ((x : ℂ) + 1) - f x) * (g ((x : ℂ) + 1) - g x) =
      ∑' x : ℕ, w x * B x * (g ((x : ℂ) + 1) - g x) * (f ((x : ℂ) + 1) - f x) := by
    congr 1; funext x; ring
  have h4 := (tsum_mul_differenceOperator w B D f g hD0 hP h1 h2)
  have h5 := (tsum_mul_differenceOperator w B D g f hD0 hP h1' h2')
  rw [e1, tsum_mul_left] at h4
  rw [e2, tsum_mul_left, ← h3, ← h4] at h5
  have : (ef - eg) * ∑' x : ℕ, f x * g x * w x = 0 := by linear_combination -h5
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- Summability against a weight with polynomial moments. -/
theorem summable_mul_eval {w : ℕ → ℂ}
    (hw : ∀ K : ℕ, Summable fun x : ℕ => ‖w x‖ * ((x : ℝ) + 1) ^ K) (P : ℂ[X]) :
    Summable fun x : ℕ => w x * P.eval (x : ℂ) := by
  have e : (fun x : ℕ => w x * P.eval (x : ℂ)) = fun x =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (w x * (x : ℂ) ^ i) := by
    funext x
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  refine summable_sum fun i _ => Summable.mul_left _ ?_
  refine Summable.of_norm_bounded (hw i) fun x => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg x) (by linarith) i)
    (norm_nonneg _)

/-- Ratio test for positive real sequences. -/
theorem summable_of_ratio_pos {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) {l : ℝ} (hl : l < 1)
    (h : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 l)) : Summable u := by
  refine summable_of_ratio_test_tendsto_lt_one hl (Eventually.of_forall fun n => (hu n).ne') ?_
  simpa only [Real.norm_eq_abs, abs_of_pos (hu _)] using h

/-- `((n+2)/(n+1))^K → 1` as `n → ∞`. -/
theorem tendsto_succ_div_pow (K : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) ^ K) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
  rw [add_zero] at h
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    refine h.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simpa using this.pow K

/-- Orthogonality on `ℕ` for polynomial eigenfunctions. -/
theorem hasSum_orthogonal_poly {w : ℕ → ℂ}
    (hw : ∀ K : ℕ, Summable fun x : ℕ => ‖w x‖ * ((x : ℝ) + 1) ^ K) (Bp Dp F G : ℂ[X])
    {ef eg : ℂ} (hD0 : Dp.eval 0 = 0)
    (hP : ∀ x : ℕ, w (x + 1) * Dp.eval ((x : ℂ) + 1) = w x * Bp.eval (x : ℂ))
    (hf : ∀ x : ℕ, differenceOperator Bp.eval Dp.eval F.eval x = ef * F.eval (x : ℂ))
    (hg : ∀ x : ℕ, differenceOperator Bp.eval Dp.eval G.eval x = eg *
        G.eval (x : ℂ)) (hne : ef ≠ eg) :
    HasSum (fun x : ℕ => F.eval (x : ℂ) * G.eval (x : ℂ) * w x) 0 := by
  have key : ∀ P Q R : ℂ[X], Summable fun x : ℕ =>
      w x * Q.eval (x : ℂ) * (R.eval (x : ℂ) * (P.eval ((x : ℂ) + 1) - P.eval (x : ℂ))) := by
    intro P Q R
    refine (summable_mul_eval hw (Q * (R * (P.comp (X + 1) - P)))).congr fun x => ?_
    simp only [eval_mul, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    ring
  have key' : ∀ P Q R : ℂ[X], Summable fun x : ℕ =>
      w x * Q.eval (x : ℂ) * (R.eval (x : ℂ) * (P.eval ((x : ℂ) - 1) - P.eval (x : ℂ))) := by
    intro P Q R
    refine (summable_mul_eval hw (Q * (R * (P.comp (X - 1) - P)))).congr fun x => ?_
    simp only [eval_mul, eval_sub, eval_comp, eval_X, eval_one]
    ring
  have hs : Summable fun x : ℕ => F.eval (x : ℂ) * G.eval (x : ℂ) * w x :=
    (summable_mul_eval hw (F * G)).congr fun x => by simp only [eval_mul]; ring
  have h0 := tsum_orthogonal w Bp.eval Dp.eval F.eval G.eval hD0 hP (key F G Bp) (key' F G Dp)
    (key G F Bp) (key' G F Dp) hf hg hne
  rw [← h0]
  exact hs.hasSum

/-- For `a > 0` the Charlier weight `aˣ/x!` has finite moments of every order `K`. -/
theorem summable_charlierWeight {a : ℝ} (ha : 0 < a) (K : ℕ) :
    Summable fun x : ℕ => ‖(a : ℂ) ^ x / (x ! : ℂ)‖ * ((x : ℝ) + 1) ^ K := by
  have hu : ∀ n : ℕ, 0 < a ^ n / n ! * ((n : ℝ) + 1) ^ K := fun n => by positivity
  have h := summable_of_ratio_pos hu (l := 0) zero_lt_one ?_
  · refine h.congr fun x => ?_
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos ha]
  have e : ∀ n : ℕ, a ^ (n + 1) / (n + 1)! * (((n + 1 : ℕ) : ℝ) + 1) ^ K /
      (a ^ n / n ! * ((n : ℝ) + 1) ^ K) =
      a * (1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) ^ K := by
    intro n
    have h1 : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, div_pow]
    push_cast
    field_simp
    ring
  simp_rw [e]
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).mul (tendsto_succ_div_pow K))
  simpa using this

/-- The Charlier recurrence in the form `x C_n = …`. -/
theorem charlier_mul_x {a : ℂ} (ha : a ≠ 0) (n : ℕ) (x : ℂ) :
    x * charlier a n x = (n + a) * charlier a n x - a * charlier a (n + 1) x -
      n * charlier a (n - 1) x := by
  cases n with
  | zero =>
    rw [charlier_zero, charlier_one ha]
    field_simp
    ring
  | succ k =>
    have h := charlier_recurrence ha k x
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination h

/-- A two-numerator terminating sum `₂F_q(-n, -x; b; z)` as a polynomial in `x`. -/
@[expose]
def hgPoly (n : ℕ) (b : List ℂ) (z : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (pochhammer (-(n : ℂ)) k / (b.map (fun t => pochhammer t k)).prod *
    z ^ k / k.factorial) * (ascPochhammer ℂ k).comp (-X)

/-- `hgPoly` unfolds to its defining formula. -/
theorem hgPoly_def (n : ℕ) (b : List ℂ) (z : ℂ) :
    hgPoly n b z =
      ∑ k ∈ Finset.range (n + 1),
          C (pochhammer (-(n : ℂ)) k / (b.map (fun t => pochhammer t k)).prod *
          z ^ k / k.factorial) * (ascPochhammer ℂ k).comp (-X) := rfl

/-- Evaluating `hgPoly n b z` at `x` gives the terminating sum `F(-n, -x; b; z)`. -/
theorem eval_hgPoly (n : ℕ) (b : List ℂ) (z x : ℂ) :
    (hgPoly n b z).eval x = terminatingHypergeometric n [-(n : ℂ), -x] b z := by
  simp only [hgPoly, terminatingHypergeometric, eval_finsetSum, eval_mul, eval_C, eval_comp,
      eval_neg, eval_X,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pochhammer]; ring

/-- The Meixner polynomial is the evaluation of `hgPoly n [β] (1 - 1/c)`. -/
theorem eval_hgPoly_meixner (β c : ℂ) (n : ℕ) (x : ℂ) :
    (hgPoly n [β] (1 - c⁻¹)).eval x = meixner β c n x := eval_hgPoly _ _ _ _

/-- For `β > 0` and `0 < c < 1` the Meixner weight `(β)_x cˣ/x!` has finite moments of
every order. -/
theorem summable_meixnerWeight {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (hc1 : c < 1) (K : ℕ) :
    Summable fun x : ℕ => ‖pochhammer (β : ℂ) x * (c : ℂ) ^ x / (x ! : ℂ)‖ * ((x : ℝ) + 1) ^ K := by
  have hp : ∀ n : ℕ, pochhammer (β : ℂ) n ≠ 0 := pochhammer_ne_zero_of_re_pos (by simpa using hβ)
  have hu : ∀ n : ℕ, 0 < ‖pochhammer (β : ℂ) n‖ * c ^ n / n ! * ((n : ℝ) + 1) ^ K := fun n => by
    have := norm_pos_iff.mpr (hp n); positivity
  have h := summable_of_ratio_pos hu (l := c) hc1 ?_
  · refine h.congr fun x => ?_
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos hc]
  have hb : ∀ n : ℕ, ‖(β : ℂ) + n‖ = β + n := fun n => by
    rw [show (β : ℂ) + n = ((β + n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e : ∀ n : ℕ, ‖pochhammer (β : ℂ) (n + 1)‖ * c ^ (n + 1) / (n + 1)! *
      (((n + 1 : ℕ) : ℝ) + 1) ^ K / (‖pochhammer (β : ℂ) n‖ * c ^ n / n ! * ((n : ℝ) + 1) ^ K) =
      (1 + (β - 1) * (1 / ((n : ℝ) + 1))) * c *
        (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) ^ K := by
    intro n
    have h1 : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : ‖pochhammer (β : ℂ) n‖ ≠ 0 := norm_ne_zero_iff.mpr (hp n)
    rw [pochhammer_succ, norm_mul, hb, Nat.factorial_succ, div_pow]
    push_cast
    field_simp
    ring
  simp_rw [e]
  have := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (β - 1)).const_add 1).mul_const
    c).mul (tendsto_succ_div_pow K)
  simpa using this

end DiscreteOrthogonality

open DiscreteOrthogonality in
/-- The Meixner recurrence in the degree (DLMF 18.22.2 with Table 18.22.1). -/
@[dlmf 18.22.E2]
theorem meixner_recurrence {β c : ℂ} (hβ : 0 < β.re) (hc : c ≠ 0) (n : ℕ) (x : ℂ) :
    (c - 1) * x * meixner β c (n + 1) x =
      c * (n + 1 + β) * meixner β c (n + 2) x -
        (n + 1 + (n + 1 + β) * c) * meixner β c (n + 1) x + (n + 1) * meixner β c n x := by
  have hint : ∀ m : ℕ, (c - 1) * m * meixner β c (n + 1) m =
      c * (n + 1 + β) * meixner β c (n + 2) m -
        (n + 1 + (n + 1 + β) * c) * meixner β c (n + 1) m + (n + 1) * meixner β c n m := by
    intro m
    have h := meixner_difference_equation hβ hc m ((n + 1 : ℕ) : ℂ)
    rw [show ((n + 1 : ℕ) : ℂ) + 1 = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
      show ((n + 1 : ℕ) : ℂ) - 1 = ((n : ℕ) : ℂ) by push_cast; ring,
      meixner_duality β c m (n + 2), meixner_duality β c m (n + 1),
      meixner_duality β c m n] at h
    push_cast at h
    linear_combination -h
  have hpoly : C (c - 1) * X * hgPoly (n + 1) [β] (1 - c⁻¹) =
      C (c * (n + 1 + β)) * hgPoly (n + 2) [β] (1 - c⁻¹) -
        C (n + 1 + (n + 1 + β) * c) * hgPoly (n + 1) [β] (1 - c⁻¹) +
          C ((n : ℂ) + 1) * hgPoly n [β] (1 - c⁻¹) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ))
      Nat.cast_injective fun m => ?_
    simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_add, eval_C, eval_X,
      eval_hgPoly_meixner]
    rw [hint m]
  have := congrArg (eval x) hpoly
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_hgPoly_meixner] at this
  rw [this]

namespace DiscreteOrthogonality

end DiscreteOrthogonality

end DLMF.OrthogonalPolynomials

end

end
