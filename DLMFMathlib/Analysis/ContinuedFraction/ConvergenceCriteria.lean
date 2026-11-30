/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.PSeries

/-!
# Algebraic identities and convergence criteria for continued fractions

The continued fraction `GenContFract.ofFun` built from sequences, its continuant algebra,
and Pincherle-type convergence criteria over normed fields and over `ℝ`.

## Main definitions

* `GenContFract.ofFun`: the continued fraction built from the sequences `a` and `b`.
* `forwardSolution`: the forward solution `G_n = (-1)^n (∏_{k ≤ n} a_k) w_{n+1}` attached to a
  backward solution `w`.

## Main results

* `ofFun_determinant`: the determinant formula `A_{m+1}B_m - B_{m+1}A_m = (-1)^m ∏_{k ≤ m} a_k`.
* `ofFun_backward_invariant`: a *backward solution* `w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` pairs with
  the continuants: `A_{m+1} w_{m+1} + a_{m+1} A_m w_{m+2} = a₀ w₁ + h w₀` and similarly for `B`.
* `ofFun_convs_error`: the exact error `h + a₀w₁/w₀ - A_{m+1}/B_{m+1}`.
* `tendsto_ofFun_convs_of_minimal` (**Pincherle's theorem**, sufficiency): if the forward solution
  `G_m = (∏_{k ≤ m} a_k) w_{m+1}` attached to `w` is small compared with the denominators, the
  convergents tend to `h + a₀w₁/w₀`.
* `tendsto_ofFun_convs_of_ratio`: a checkable criterion: if eventually `q ‖a_{k+1} w_{k+2}‖ ≤ ‖w_k‖`
  with `q > 2` (that is, the true tails `τ_{k+1} = a_{k+1}w_{k+2}/w_{k+1}` satisfy
  `‖b_k + τ_{k+1}‖ ≥ q ‖τ_{k+1}‖`), then the convergents tend to `h + a₀w₁/w₀`.
* `tendsto_ofFun_convs_of_ratio_real`: the real analogue when `w_k` and `a_{k+1}w_{k+2}` have
  opposite signs and `|a_{k+1} w_{k+2}| ≤ |w_k|` (negative elements, Worpitzky type).
* `tendsto_ofFun_convs_of_ratio_pos`: the real analogue when `w_k` and `a_{k+1}w_{k+2}` have the
  same sign and `r |a_{k+1} w_{k+2}| ≤ |w_k|` with `r > 1` (positive elements).
* `tendsto_ofFun_convs_of_pos_linear`: convergence of a positive S-fraction with linearly bounded
  elements.
* `ofFun_convs_even_lt_of_pos`, `lt_ofFun_convs_odd_of_pos`: for positive elements and a positive
  backward solution, even convergents lie below and odd convergents above `h + a₀w₁/w₀`.
-/

public noncomputable section

open Filter Finset
open scoped Topology

namespace GenContFract

variable {K : Type*}

/-- The continued fraction `h + a₀/(b₀ + a₁/(b₁ + ⋯))` built from two sequences. -/
@[expose] def ofFun (h : K) (a b : ℕ → K) : GenContFract K where
  h := h
  s := Stream'.Seq.ofStream fun k => ⟨a k, b k⟩

section Algebra

variable [Field K] (h : K) (a b : ℕ → K)

/-- `A₀ = h`. -/
theorem ofFun_nums_zero : (ofFun h a b).nums 0 = h := rfl

/-- `B₀ = 1`. -/
theorem ofFun_dens_zero : (ofFun h a b).dens 0 = 1 := zeroth_den_eq_one

/-- `A₁ = b₀ h + a₀`. -/
theorem ofFun_nums_one : (ofFun h a b).nums 1 = b 0 * h + a 0 :=
  first_num_eq (g := ofFun h a b) (gp := ⟨a 0, b 0⟩) rfl

/-- `B₁ = b₀`. -/
theorem ofFun_dens_one : (ofFun h a b).dens 1 = b 0 :=
  first_den_eq (g := ofFun h a b) (gp := ⟨a 0, b 0⟩) rfl

/-- The numerator recurrence. -/
theorem ofFun_nums_add_two (n : ℕ) :
    (ofFun h a b).nums (n + 2) =
      b (n + 1) * (ofFun h a b).nums (n + 1) + a (n + 1) * (ofFun h a b).nums n :=
  nums_recurrence (g := ofFun h a b) (n := n) (gp := ⟨a (n + 1), b (n + 1)⟩) rfl rfl rfl

/-- The denominator recurrence. -/
theorem ofFun_dens_add_two (n : ℕ) :
    (ofFun h a b).dens (n + 2) =
      b (n + 1) * (ofFun h a b).dens (n + 1) + a (n + 1) * (ofFun h a b).dens n :=
  dens_recurrence (g := ofFun h a b) (n := n) (gp := ⟨a (n + 1), b (n + 1)⟩) rfl rfl rfl

/-- The denominators do not depend on the integer part. -/
theorem ofFun_dens_eq_of_head (h' : K) (n : ℕ) :
    (ofFun h a b).dens n = (ofFun h' a b).dens n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact (ofFun_dens_zero h a b).trans (ofFun_dens_zero h' a b).symm
    · exact (ofFun_dens_one h a b).trans (ofFun_dens_one h' a b).symm
    · rw [ofFun_dens_add_two, ofFun_dens_add_two, ih (n + 1) (by omega), ih n (by omega)]

/-- The numerators are affine in the integer part: `A_n(h) = A_n(0) + h B_n`. -/
theorem ofFun_nums_eq_add_mul_dens (n : ℕ) :
    (ofFun h a b).nums n =
      (ofFun 0 a b).nums n + h * (ofFun 0 a b).dens n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_nums_zero, ofFun_nums_zero, ofFun_dens_zero]; ring
    · rw [ofFun_nums_one, ofFun_nums_one, ofFun_dens_one]; ring
    · rw [ofFun_nums_add_two, ofFun_nums_add_two, ofFun_dens_add_two, ih (n + 1) (by omega),
        ih n (by omega)]
      ring

/-- The convergents with integer part `h` are `h` plus those with integer part `0`. -/
theorem ofFun_convs_eq_add_convs (n : ℕ) (hD : (ofFun 0 a b).dens n ≠ 0) :
    (ofFun h a b).convs n = h + (ofFun 0 a b).convs n := by
  change (ofFun h a b).nums n / (ofFun h a b).dens n =
    h + (ofFun 0 a b).nums n / (ofFun 0 a b).dens n
  rw [ofFun_nums_eq_add_mul_dens, ofFun_dens_eq_of_head h a b 0]
  field_simp
  ring

/-- The determinant formula `A_{m+1} B_m - B_{m+1} A_m = (-1)^m ∏_{k ≤ m} a_k`. -/
theorem ofFun_determinant (m : ℕ) :
    (ofFun h a b).nums (m + 1) * (ofFun h a b).dens m -
        (ofFun h a b).dens (m + 1) * (ofFun h a b).nums m =
      (-1) ^ m * ∏ k ∈ range (m + 1), a k := by
  induction m with
  | zero =>
    rw [ofFun_nums_one, ofFun_nums_zero, ofFun_dens_one, ofFun_dens_zero]
    simp
  | succ m ih =>
    rw [ofFun_nums_add_two, ofFun_dens_add_two, prod_range_succ]
    linear_combination (-a (m + 1)) * ih

/-- The continuants commute with field homomorphisms (numerators). -/
theorem ofFun_nums_map {L : Type*} [Field L] (f : K →+* L) (n : ℕ) :
    (ofFun (f h) (fun k => f (a k)) (fun k => f (b k))).nums n =
      f ((ofFun h a b).nums n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_nums_zero, ofFun_nums_zero]
    · rw [ofFun_nums_one, ofFun_nums_one, map_add, map_mul]
    · rw [ofFun_nums_add_two, ofFun_nums_add_two, ih (n + 1) (by omega), ih n (by omega)]
      simp only [map_add, map_mul]

/-- The continuants commute with field homomorphisms (denominators). -/
theorem ofFun_dens_map {L : Type*} [Field L] (f : K →+* L) (n : ℕ) :
    (ofFun (f h) (fun k => f (a k)) (fun k => f (b k))).dens n =
      f ((ofFun h a b).dens n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_dens_zero, ofFun_dens_zero, map_one]
    · rw [ofFun_dens_one, ofFun_dens_one]
    · rw [ofFun_dens_add_two, ofFun_dens_add_two, ih (n + 1) (by omega), ih n (by omega)]
      simp only [map_add, map_mul]

/-- The convergents commute with field homomorphisms. -/
theorem ofFun_convs_map {L : Type*} [Field L] (f : K →+* L) (n : ℕ) :
    (ofFun (f h) (fun k => f (a k)) (fun k => f (b k))).convs n =
      f ((ofFun h a b).convs n) := by
  change _ / _ = f (_ / _)
  rw [ofFun_nums_map, ofFun_dens_map, map_div₀]

variable {h a b}

/-- **Pincherle invariants**: a backward solution `w` pairs with the continuants. -/
theorem ofFun_backward_invariant {w : ℕ → K}
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (m : ℕ) :
    (ofFun h a b).nums (m + 1) * w (m + 1) +
        a (m + 1) * (ofFun h a b).nums m * w (m + 2) = a 0 * w 1 + h * w 0 ∧
      (ofFun h a b).dens (m + 1) * w (m + 1) +
        a (m + 1) * (ofFun h a b).dens m * w (m + 2) = w 0 := by
  induction m with
  | zero =>
    rw [ofFun_nums_one, ofFun_nums_zero, ofFun_dens_one, ofFun_dens_zero, hw 0]
    constructor <;> ring
  | succ m ih =>
    rw [ofFun_nums_add_two, ofFun_dens_add_two]
    constructor
    · rw [← ih.1, hw (m + 1)]; ring
    · rw [← ih.2, hw (m + 1)]; ring

/-- The exact error of the `(m+1)`-st convergent:
`h + a₀w₁/w₀ - A_{m+1}/B_{m+1} = (-1)^{m+1} (∏_{k ≤ m+1} a_k) w_{m+2} / (w₀ B_{m+1})`. -/
theorem ofFun_convs_error {w : ℕ → K} (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (m : ℕ) (hD : (ofFun h a b).dens (m + 1) ≠ 0) :
    h + a 0 * w 1 / w 0 - (ofFun h a b).convs (m + 1) =
      (-1) ^ (m + 1) * (∏ k ∈ range (m + 2), a k) * w (m + 2) /
        (w 0 * (ofFun h a b).dens (m + 1)) := by
  obtain ⟨h1, h2⟩ := ofFun_backward_invariant (h := h) hw m
  have hdet := ofFun_determinant h a b m
  change h + a 0 * w 1 / w 0 - (ofFun h a b).nums (m + 1) /
    (ofFun h a b).dens (m + 1) = _
  rw [prod_range_succ, pow_succ]
  field_simp
  linear_combination (-(ofFun h a b).dens (m + 1)) * h1 +
    (ofFun h a b).nums (m + 1) * h2 - (a (m + 1) * w (m + 2)) * hdet

/-- The forward solution `G_n = (-1)^n (∏_{k ≤ n} a_k) w_{n+1}` attached to a backward
solution `w`. -/
@[expose]
def forwardSolution (a w : ℕ → K) (n : ℕ) : K := (-1) ^ n * (∏ k ∈ range (n + 1), a k) * w (n + 1)

/-- The Casoratian of the denominators with `G`: `B_{n+1} G_n - B_n G_{n+1}` equals
`(-1)^n (∏_{k ≤ n} a_k) w₀`. -/
theorem ofFun_dens_casoratian {w : ℕ → K} (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (n : ℕ) :
    (ofFun h a b).dens (n + 1) * forwardSolution a w n -
        (ofFun h a b).dens n * forwardSolution a w (n + 1) =
      (-1) ^ n * (∏ k ∈ range (n + 1), a k) * w 0 := by
  have h2 := (ofFun_backward_invariant (h := h) hw n).2
  simp only [forwardSolution]
  rw [prod_range_succ _ (n + 1), pow_succ]
  linear_combination ((-1) ^ n * ∏ k ∈ range (n + 1), a k) * h2

/-- The quotients `T_i = (-1)^{N+i} (∏_{k ≤ N+i} a_k) w₀ / (G_{N+i} G_{N+i+1})` of the
telescoped expansion of `B_n / G_n` (see `ofFun_dens_div_forwardSolution`). -/
@[expose] def telescopeTerm (a w : ℕ → K) (N i : ℕ) : K :=
  (-1) ^ (N + i) * (∏ k ∈ range (N + i + 1), a k) * w 0 /
    (forwardSolution a w (N + i) * forwardSolution a w (N + i + 1))

/-- If all partial numerators `a k` are nonzero and `w (n + 1) ≠ 0`, the forward solution
does not vanish at `n`. -/
theorem forwardSolution_ne_zero {w : ℕ → K} (ha : ∀ k, a k ≠ 0) {n : ℕ} (hw : w (n + 1) ≠ 0) :
    forwardSolution a w n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (prod_ne_zero_iff.mpr fun k _ => ha k)) hw

/-- Telescoping: `B_{N+j}/G_{N+j} = B_N/G_N + ∑_{i<j} T_i`. -/
theorem ofFun_dens_div_forwardSolution {w : ℕ → K}
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (ha : ∀ k, a k ≠ 0)
    {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0) (j : ℕ) :
    (ofFun h a b).dens (N + j) / forwardSolution a w (N + j) =
      (ofFun h a b).dens N / forwardSolution a w N + ∑ i ∈ range j, telescopeTerm a w N i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := ofFun_dens_casoratian (h := h) hw (N + j)
    have g1 := forwardSolution_ne_zero (w := w) ha (n := N + j) (hwN _ (by omega))
    have g2 := forwardSolution_ne_zero (w := w) ha (n := N + j + 1) (hwN _ (by omega))
    have key : (ofFun h a b).dens (N + j + 1) / forwardSolution a w (N + j + 1) -
        (ofFun h a b).dens (N + j) / forwardSolution a w (N + j) = telescopeTerm a w N j := by
      rw [telescopeTerm, ← hc]
      field_simp
    rw [sum_range_succ, show N + (j + 1) = N + j + 1 by ring]
    linear_combination ih + key

/-- Consecutive quotients: `T_{i+1} = T_i · (-w_k/(a_{k+1} w_{k+2}))` with `k = N+i+1`. -/
theorem telescopeTerm_succ {w : ℕ → K} (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0)
    (i : ℕ) :
    telescopeTerm a w N (i + 1) =
      telescopeTerm a w N i * (-(w (N + i + 1) / (a (N + i + 2) * w (N + i + 3)))) := by
  have hP : ∀ n, ∏ k ∈ range n, a k ≠ 0 := fun n => prod_ne_zero_iff.mpr fun k _ => ha k
  simp only [telescopeTerm, forwardSolution]
  rw [show N + (i + 1) = N + i + 1 by ring, show N + i + 1 + 1 = N + i + 2 by ring,
    show N + i + 2 + 1 = N + i + 3 by ring]
  rw [prod_range_succ _ (N + i + 2), prod_range_succ _ (N + i + 1)]
  have := ha (N + i + 1); have := ha (N + i + 2)
  have := hP (N + i + 1)
  have := hwN (N + i + 1) (by omega); have := hwN (N + i + 2) (by omega)
  have := hwN (N + i + 3) (by omega)
  have s1 : ((-1 : K) ^ (N + i)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [pow_succ, pow_succ, pow_succ]
  field_simp

/-- With `w 0 ≠ 0`, all `a k ≠ 0` and `w k ≠ 0` for `k ≥ N`, every telescoping term is
nonzero. -/
theorem telescopeTerm_ne_zero {w : ℕ → K} (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ}
    (hwN : ∀ k ≥ N, w k ≠ 0) (i : ℕ) : telescopeTerm a w N i ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (prod_ne_zero_iff.mpr fun k _ => ha k)) hw0)
    (mul_ne_zero (forwardSolution_ne_zero ha (hwN _ (by omega)))
      (forwardSolution_ne_zero ha (hwN _ (by omega))))

end Algebra

section Normed

variable [NormedField K] {h : K} {a b w : ℕ → K}

/-- **Pincherle's theorem** (sufficiency): if `w` is a backward solution with `w₀ ≠ 0` whose
forward companion `(∏_{k ≤ m} a_k) w_{m+1}` is negligible against the denominators `B_m`, the
convergents tend to `h + a₀ w₁ / w₀`. -/
theorem tendsto_ofFun_convs_of_minimal (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (hD : ∀ᶠ m in atTop, (ofFun h a b).dens m ≠ 0)
    (hmin : Tendsto (fun m => (∏ k ∈ range (m + 1), a k) * w (m + 1) /
      (ofFun h a b).dens m) atTop (𝓝 0)) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  show Tendsto (fun n => (ofFun h a b).convs n) atTop _
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hmin' := (hmin.comp (tendsto_add_atTop_nat 1)).norm.div_const ‖w 0‖
  rw [norm_zero, zero_div] at hmin'
  refine hmin'.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hD] with m hm
  rw [norm_sub_rev, ofFun_convs_error hw hw0 m hm]
  simp only [Function.comp_apply, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  ring

/-- Partial sums of a sequence whose terms eventually grow by a factor `q > 2` tend to infinity
in norm. -/
theorem tendsto_norm_sum_of_ratio_ge {T : ℕ → K} {q : ℝ} (hq : 2 < q) {N : ℕ} (hTN : T N ≠ 0)
    (hT : ∀ n ≥ N, q * ‖T n‖ ≤ ‖T (n + 1)‖) :
    Tendsto (fun n => ‖∑ k ∈ range n, T k‖) atTop atTop := by
  set C := ∑ k ∈ range N, ‖T k‖
  have hq1 : 0 < q - 1 := by linarith
  -- the tail sums are dominated by the last term
  have hR : ∀ n, N ≤ n → ∑ k ∈ Ico N n, ‖T k‖ ≤ ‖T n‖ / (q - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; positivity
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      have := hT n hn
      rw [le_div_iff₀ hq1] at ih ⊢
      nlinarith [norm_nonneg (T n)]
  -- geometric growth of the terms
  have hgrow : ∀ j, q ^ j * ‖T N‖ ≤ ‖T (N + j)‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hT (N + j) (by omega)
      rw [pow_succ, ← add_assoc]
      nlinarith [norm_nonneg (T N), pow_pos (by linarith : (0 : ℝ) < q) j]
  have hlow : ∀ j, (1 - 1 / (q - 1)) * ‖T (N + j)‖ - C ≤ ‖∑ k ∈ range (N + j + 1), T k‖ := by
    intro j
    have hsplit : ∑ k ∈ range (N + j + 1), T k =
        T (N + j) + (∑ k ∈ range N, T k + ∑ k ∈ Ico N (N + j), T k) := by
      rw [sum_range_succ, sum_range_add_sum_Ico _ (by omega)]; ring
    have h1 : ‖∑ k ∈ range N, T k + ∑ k ∈ Ico N (N + j), T k‖ ≤
        C + ‖T (N + j)‖ / (q - 1) :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _)
        ((norm_sum_le _ _).trans (hR (N + j) (by omega))))
    have h2 := norm_sub_norm_le (T (N + j))
      (-(∑ k ∈ range N, T k + ∑ k ∈ Ico N (N + j), T k))
    rw [sub_neg_eq_add, norm_neg] at h2
    rw [hsplit]
    have : ‖T (N + j)‖ / (q - 1) = 1 / (q - 1) * ‖T (N + j)‖ := by ring
    linarith
  have hc : 0 < 1 - 1 / (q - 1) := by
    rw [sub_pos, div_lt_one hq1]; linarith
  have hgeom : Tendsto (fun j : ℕ => q ^ j * ‖T N‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (norm_pos_iff.mpr hTN)
  have hj : Tendsto (fun j : ℕ => ‖∑ k ∈ range (N + j + 1), T k‖) atTop atTop := by
    refine tendsto_atTop_mono hlow ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_atTop_mono hgrow hgeom).const_mul_atTop hc
  rw [← tendsto_add_atTop_iff_nat (N + 1)]
  refine hj.congr fun j => ?_
  congr 2
  ring_nf

/-- **Dominance criterion.** If the partial sums of the `T_i` tend to infinity in norm, the
denominators dominate the forward companion of `w` and the convergents tend to
`h + a₀ w₁ / w₀`. -/
theorem tendsto_ofFun_convs_of_sum (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0)
    (hsum : Tendsto (fun j => ‖∑ i ∈ range j, telescopeTerm a w N i‖) atTop atTop) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  have hdiv : Tendsto (fun j => ‖(ofFun h a b).dens (N + j) / forwardSolution a w (N + j)‖)
      atTop atTop := by
    have hc := tendsto_atTop_add_const_left atTop
      (-‖(ofFun h a b).dens N / forwardSolution a w N‖) hsum
    refine tendsto_atTop_mono (fun j => ?_) hc
    rw [ofFun_dens_div_forwardSolution (h := h) hw ha hwN j]
    have := norm_sub_norm_le
      ((ofFun h a b).dens N / forwardSolution a w N + ∑ i ∈ range j, telescopeTerm a w N i)
      ((ofFun h a b).dens N / forwardSolution a w N)
    rw [add_sub_cancel_left] at this
    have := norm_sub_norm_le (∑ i ∈ range j, telescopeTerm a w N i)
      (-((ofFun h a b).dens N / forwardSolution a w N +
        ∑ i ∈ range j, telescopeTerm a w N i))
    rw [sub_neg_eq_add, norm_neg, add_comm (_ / _), ← add_assoc] at this
    have := norm_add_le ((ofFun h a b).dens N / forwardSolution a w N)
      (∑ i ∈ range j, telescopeTerm a w N i)
    have := norm_sub_norm_le (∑ i ∈ range j, telescopeTerm a w N i)
      (-((ofFun h a b).dens N / forwardSolution a w N))
    rw [sub_neg_eq_add, norm_neg, add_comm] at this
    linarith
  have hdiv' : Tendsto (fun m => ‖(ofFun h a b).dens m / forwardSolution a w m‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact hdiv.congr fun j => by rw [add_comm]
  have hDev : ∀ᶠ m in atTop, (ofFun h a b).dens m ≠ 0 := by
    filter_upwards [hdiv'.eventually_gt_atTop 0] with m hm hD
    rw [hD, zero_div, norm_zero] at hm
    exact lt_irrefl _ hm
  refine tendsto_ofFun_convs_of_minimal hw hw0 hDev ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (hdiv'.inv_tendsto_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  simp only [forwardSolution, Pi.inv_apply, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow,
    one_mul]
  rw [inv_div]

/-- **Ratio criterion.** Let `w` be a backward solution with `w₀ ≠ 0`, all `a_k ≠ 0`, and
`w_k ≠ 0` for `k ≥ N`. If `q ‖a_{k+1} w_{k+2}‖ ≤ ‖w_k‖` for `k ≥ N` with `q > 2`, then the
convergents of `h + a₀/(b₀ + a₁/(b₁ + ⋯))` tend to `h + a₀ w₁ / w₀`. -/
theorem tendsto_ofFun_convs_of_ratio (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0) {q : ℝ} (hq : 2 < q)
    (hrat : ∀ k ≥ N, q * ‖a (k + 1) * w (k + 2)‖ ≤ ‖w k‖) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  refine tendsto_ofFun_convs_of_sum hw hw0 ha hwN (tendsto_norm_sum_of_ratio_ge hq
    (telescopeTerm_ne_zero hw0 ha hwN 0) fun i _ => ?_)
  rw [telescopeTerm_succ ha hwN i, norm_mul, norm_neg, norm_div, mul_comm q]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpos : 0 < ‖a (N + i + 2) * w (N + i + 3)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (ha _) (hwN _ (by omega)))
  rw [le_div_iff₀ hpos]
  simpa [show N + i + 1 + 1 = N + i + 2 by ring, show N + i + 1 + 2 = N + i + 3 by ring]
    using hrat (N + i + 1) (by omega)

/-- Under the hypotheses of the ratio criterion `tendsto_ofFun_convs_of_ratio`, the denominators
`B_m` are eventually nonzero. -/
theorem ofFun_dens_eventually_ne_of_ratio
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0) {q : ℝ} (hq : 2 < q)
    (hrat : ∀ k ≥ N, q * ‖a (k + 1) * w (k + 2)‖ ≤ ‖w k‖) :
    ∀ᶠ m in atTop, (ofFun h a b).dens m ≠ 0 := by
  have hsum : Tendsto (fun j => ‖∑ i ∈ range j, telescopeTerm a w N i‖) atTop atTop := by
    refine tendsto_norm_sum_of_ratio_ge hq (telescopeTerm_ne_zero hw0 ha hwN 0) fun i _ => ?_
    rw [telescopeTerm_succ ha hwN i, norm_mul, norm_neg, norm_div, mul_comm q]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hpos : 0 < ‖a (N + i + 2) * w (N + i + 3)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (ha _) (hwN _ (by omega)))
    rw [le_div_iff₀ hpos]
    simpa [show N + i + 1 + 1 = N + i + 2 by ring, show N + i + 1 + 2 = N + i + 3 by ring]
      using hrat (N + i + 1) (by omega)
  have hdiv : Tendsto (fun j => ‖(ofFun h a b).dens (N + j) / forwardSolution a w (N + j)‖)
      atTop atTop := by
    have hc := tendsto_atTop_add_const_left atTop
      (-‖(ofFun h a b).dens N / forwardSolution a w N‖) hsum
    refine tendsto_atTop_mono (fun j => ?_) hc
    rw [ofFun_dens_div_forwardSolution (h := h) hw ha hwN j]
    have := norm_sub_norm_le
      ((ofFun h a b).dens N / forwardSolution a w N + ∑ i ∈ range j, telescopeTerm a w N i)
      ((ofFun h a b).dens N / forwardSolution a w N)
    rw [add_sub_cancel_left] at this
    have := norm_add_le ((ofFun h a b).dens N / forwardSolution a w N)
      (∑ i ∈ range j, telescopeTerm a w N i)
    have := norm_sub_norm_le (∑ i ∈ range j, telescopeTerm a w N i)
      (-((ofFun h a b).dens N / forwardSolution a w N))
    rw [sub_neg_eq_add, norm_neg, add_comm] at this
    linarith
  have hdiv' : Tendsto (fun m => ‖(ofFun h a b).dens m / forwardSolution a w m‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact hdiv.congr fun j => by rw [add_comm]
  filter_upwards [hdiv'.eventually_gt_atTop 0] with m hm hD
  rw [hD, zero_div, norm_zero] at hm
  exact lt_irrefl _ hm

end Normed

section Real

variable {h : ℝ} {a b w : ℕ → ℝ}

/-- Partial sums of real terms with `T_{n+1}/T_n ≥ 1` (hence of one sign and non-decreasing
modulus) tend to infinity in absolute value. -/
theorem tendsto_abs_sum_of_one_le_ratio {T : ℕ → ℝ} (hT0 : T 0 ≠ 0)
    (hT : ∀ n, 1 ≤ T (n + 1) / T n) :
    Tendsto (fun n => |∑ k ∈ range n, T k|) atTop atTop := by
  have hsq : 0 < T 0 ^ 2 := by positivity
  have hmono : ∀ n, T 0 ^ 2 ≤ T 0 * T n := by
    intro n
    induction n with
    | zero => rw [sq]
    | succ n ih =>
      have hn : T n ≠ 0 := by intro h0; rw [h0, mul_zero] at ih; linarith
      have hr := hT n
      have e : T (n + 1) = T (n + 1) / T n * T n := by field_simp
      rw [e]
      have : 0 < T 0 * T n := by linarith
      nlinarith
  have hlow : ∀ n, n * |T 0| ≤ |∑ k ∈ range n, T k| := by
    intro n
    have h1 : (n : ℝ) * T 0 ^ 2 ≤ T 0 * ∑ k ∈ range n, T k := by
      rw [mul_sum]
      have := sum_le_sum (s := range n) fun k _ => hmono k
      simpa [mul_comm] using this
    have h2 : T 0 * ∑ k ∈ range n, T k ≤ |T 0| * |∑ k ∈ range n, T k| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : (n : ℝ) * T 0 ^ 2 = |T 0| * (n * |T 0|) := by rw [← sq_abs]; ring
    have hpos : 0 < |T 0| := abs_pos.mpr hT0
    nlinarith
  refine tendsto_atTop_mono hlow ?_
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hT0)

/-- **Real ratio criterion** (negative elements, Worpitzky type). Let `w` be a real backward
solution with `w₀ ≠ 0`, all `a_k ≠ 0` and `w_k ≠ 0` for `k ≥ N`. If for `k ≥ N` the numbers
`w_k` and `a_{k+1} w_{k+2}` have opposite signs and `|a_{k+1} w_{k+2}| ≤ |w_k|`, then the
convergents tend to `h + a₀ w₁ / w₀`. -/
theorem tendsto_ofFun_convs_of_ratio_real (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0)
    (hsign : ∀ k ≥ N, w k * (a (k + 1) * w (k + 2)) < 0)
    (hrat : ∀ k ≥ N, |a (k + 1) * w (k + 2)| ≤ |w k|) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  refine tendsto_ofFun_convs_of_sum hw hw0 ha hwN ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_abs_sum_of_one_le_ratio (telescopeTerm_ne_zero hw0 ha hwN 0) fun i => ?_
  have hTi := telescopeTerm_ne_zero hw0 ha hwN i
  rw [telescopeTerm_succ ha hwN i, mul_div_cancel_left₀ _ hTi]
  have hs := hsign (N + i + 1) (by omega)
  have hr := hrat (N + i + 1) (by omega)
  simp only [show N + i + 1 + 1 = N + i + 2 by ring, show N + i + 1 + 2 = N + i + 3 by ring]
    at hs hr
  set u := w (N + i + 1)
  set v := a (N + i + 2) * w (N + i + 3)
  have hv : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl _ hs
  have hlt : u / v < 0 := by
    have : u / v = u * v / v ^ 2 := by field_simp
    rw [this]; exact div_neg_of_neg_of_pos hs (by positivity)
  rw [show -(u / v) = |u| / |v| by rw [← abs_div, abs_of_neg hlt],
    le_div_iff₀ (abs_pos.mpr hv), one_mul]
  exact hr

/-- Partial sums of real terms with `T_{n+1}/T_n ≤ -r`, `r > 1` (alternating signs and
geometrically growing moduli) tend to infinity in absolute value. -/
theorem tendsto_abs_sum_of_ratio_le_neg {T : ℕ → ℝ} {r : ℝ} (hr : 1 < r) (hT0 : T 0 ≠ 0)
    (hT : ∀ n, T (n + 1) / T n ≤ -r) :
    Tendsto (fun n => |∑ k ∈ range n, T k|) atTop atTop := by
  have hr0 : 0 < r := by linarith
  have hne : ∀ n, T n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hT0
    | succ n ih =>
      intro h0
      have := hT n
      rw [h0, zero_div] at this
      linarith
  have hgrow : ∀ n, r * |T n| ≤ |T (n + 1)| := by
    intro n
    have hq := hT n
    have e : T (n + 1) = T (n + 1) / T n * T n := by field_simp [hne n]
    rw [e, abs_mul, abs_of_neg (by linarith : T (n + 1) / T n < 0)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hpow : ∀ n, r ^ n * |T 0| ≤ |T n| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_comm (r ^ n) r, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (hgrow n)
  -- `u_n = S_{n+1} / T_n` stays in `[1 - 1/r, 1]`
  set u : ℕ → ℝ := fun n => (∑ k ∈ range (n + 1), T k) / T n with hu
  have hrec : ∀ n, u (n + 1) = 1 + T n / T (n + 1) * u n := by
    intro n
    simp only [u]
    rw [sum_range_succ _ (n + 1)]
    field_simp [hne n, hne (n + 1)]
    ring
  have hρ : ∀ n, -(1 / r) ≤ T n / T (n + 1) ∧ T n / T (n + 1) < 0 := by
    intro n
    have hq := hT n
    have hqn : T (n + 1) / T n < 0 := by linarith
    have e : T n / T (n + 1) = (T (n + 1) / T n)⁻¹ := by
      rw [inv_div]
    rw [e]
    refine ⟨?_, inv_lt_zero.mpr hqn⟩
    rw [neg_le, ← inv_neg, one_div]
    have : r ≤ -(T (n + 1) / T n) := by linarith
    exact inv_anti₀ hr0 this
  have hub : ∀ n, 1 - 1 / r ≤ u n ∧ u n ≤ 1 := by
    intro n
    induction n with
    | zero =>
      simp only [u, zero_add, range_one, sum_singleton, div_self (hne 0)]
      constructor
      · have : 0 < 1 / r := by positivity
        linarith
      · exact le_rfl
    | succ n ih =>
      rw [hrec n]
      obtain ⟨h1, h2⟩ := hρ n
      have hu0 : 0 ≤ u n := le_trans (by
        have : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr
        linarith) ih.1
      constructor
      · nlinarith [ih.2]
      · nlinarith
  have hc : 0 < 1 - 1 / r := by
    have : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr
    linarith
  have hlow : ∀ n, (1 - 1 / r) * |T 0| * r ^ n ≤ |∑ k ∈ range (n + 1), T k| := by
    intro n
    have e : ∑ k ∈ range (n + 1), T k = u n * T n := by
      simp only [u]; field_simp [hne n]
    rw [e, abs_mul, abs_of_nonneg (le_trans hc.le (hub n).1)]
    calc (1 - 1 / r) * |T 0| * r ^ n = (1 - 1 / r) * (r ^ n * |T 0|) := by ring
      _ ≤ u n * |T n| := mul_le_mul (hub n).1 (hpow n) (by positivity)
          (le_trans hc.le (hub n).1)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_mono hlow ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop (by positivity)

/-- **Real ratio criterion, positive elements.** Let `w` be a real backward solution with
`w₀ ≠ 0`, all `a_k ≠ 0` and `w_k ≠ 0` for `k ≥ N`. If for `k ≥ N` the numbers `w_k` and
`a_{k+1} w_{k+2}` have the same sign and `r |a_{k+1} w_{k+2}| ≤ |w_k|` with `r > 1`, then the
convergents tend to `h + a₀ w₁ / w₀`. -/
theorem tendsto_ofFun_convs_of_ratio_pos (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hw0 : w 0 ≠ 0) (ha : ∀ k, a k ≠ 0) {N : ℕ} (hwN : ∀ k ≥ N, w k ≠ 0)
    (hsign : ∀ k ≥ N, 0 < w k * (a (k + 1) * w (k + 2))) {r : ℝ} (hr : 1 < r)
    (hrat : ∀ k ≥ N, r * |a (k + 1) * w (k + 2)| ≤ |w k|) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  refine tendsto_ofFun_convs_of_sum hw hw0 ha hwN ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_abs_sum_of_ratio_le_neg hr (telescopeTerm_ne_zero hw0 ha hwN 0) fun i => ?_
  have hTi := telescopeTerm_ne_zero hw0 ha hwN i
  rw [telescopeTerm_succ ha hwN i, mul_div_cancel_left₀ _ hTi]
  have hs := hsign (N + i + 1) (by omega)
  have hr' := hrat (N + i + 1) (by omega)
  simp only [show N + i + 1 + 1 = N + i + 2 by ring, show N + i + 1 + 2 = N + i + 3 by ring]
    at hs hr'
  set u := w (N + i + 1)
  set v := a (N + i + 2) * w (N + i + 3)
  have hv : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl _ hs
  have hgt : 0 < u / v := by
    have : u / v = u * v / v ^ 2 := by field_simp
    rw [this]; exact div_pos hs (by positivity)
  rw [show u / v = |u| / |v| by rw [← abs_div, abs_of_pos hgt], neg_le_neg_iff,
    le_div_iff₀ (abs_pos.mpr hv)]
  exact hr'

/-- The denominators are positive when all elements are positive. -/
theorem ofFun_dens_pos (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (m : ℕ) :
    0 < (ofFun h a b).dens m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · rw [ofFun_dens_zero]; norm_num
    · rw [ofFun_dens_one]; exact hb 0
    · rw [ofFun_dens_add_two]
      have := ih (m + 1) (by omega)
      have := ih m (by omega)
      have := ha (m + 1)
      have := hb (m + 1)
      positivity

/-- **Bracketing.** With positive elements and a positive backward solution, the convergents
`A_{2n}/B_{2n}` (`n ≥ 1`) lie strictly below `h + a₀w₁/w₀`. -/
theorem ofFun_convs_even_lt_of_pos (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hwpos : ∀ k, 0 < w k)
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) {n : ℕ} (hn : 1 ≤ n) :
    (ofFun h a b).convs (2 * n) < h + a 0 * w 1 / w 0 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  have he := ofFun_convs_error (h := h) hw (hwpos 0).ne' m (ofFun_dens_pos ha hb (m + 1)).ne'
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hk
    · omega
    · exact hk
  have hsgn : ((-1 : ℝ) ^ (m + 1)) = 1 := (hodd.add_one).neg_one_pow
  have hP : 0 < ∏ k ∈ range (m + 2), a k := prod_pos fun k _ => ha k
  have hpos : 0 < (-1) ^ (m + 1) * (∏ k ∈ range (m + 2), a k) * w (m + 2) /
      (w 0 * (ofFun h a b).dens (m + 1)) := by
    rw [hsgn, one_mul]
    exact div_pos (mul_pos hP (hwpos _)) (mul_pos (hwpos 0) (ofFun_dens_pos ha hb _))
  linarith

/-- **Bracketing.** With positive elements and a positive backward solution, the convergents
`A_{2n+1}/B_{2n+1}` lie strictly above `h + a₀w₁/w₀`. -/
theorem lt_ofFun_convs_odd_of_pos (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hwpos : ∀ k, 0 < w k)
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (n : ℕ) :
    h + a 0 * w 1 / w 0 < (ofFun h a b).convs (2 * n + 1) := by
  have he := ofFun_convs_error (h := h) hw (hwpos 0).ne' (2 * n) (ofFun_dens_pos ha hb _).ne'
  have hsgn : ((-1 : ℝ) ^ (2 * n + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hP : 0 < ∏ k ∈ range (2 * n + 2), a k := prod_pos fun k _ => ha k
  have hpos : 0 < (∏ k ∈ range (2 * n + 2), a k) * w (2 * n + 2) /
      (w 0 * (ofFun h a b).dens (2 * n + 1)) :=
    div_pos (mul_pos hP (hwpos _)) (mul_pos (hwpos 0) (ofFun_dens_pos ha hb _))
  rw [hsgn, neg_one_mul, neg_mul, neg_div] at he
  linarith

/-- **Convergence of a positive S-fraction with linearly bounded elements.** Let `b_k = 1`,
`a_k > 0` with `a_k ≤ C (k + 1)`, and let `w` be a positive backward solution. Then the
convergents of `h + a₀/(1 + a₁/(1 + ⋯))` tend to `h + a₀ w₁ / w₀`. (The differences of
consecutive convergents decay like `1/(1 + ∑ 1/a_k)`, and the value is bracketed by them.) -/
theorem tendsto_ofFun_convs_of_pos_linear (ha : ∀ k, 0 < a k) (hwpos : ∀ k, 0 < w k)
    (hw : ∀ k, w k = 1 * w (k + 1) + a (k + 1) * w (k + 2)) {C : ℝ}
    (hC : ∀ k, a k ≤ C * (k + 1)) :
    Tendsto (ofFun h a (fun _ => 1)).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  set g := ofFun h a (fun _ => (1 : ℝ)) with hg
  have hb : ∀ k, (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) k := fun _ => one_pos
  have hB : ∀ m, 0 < g.dens m := ofFun_dens_pos ha hb
  have hstepB : ∀ m, g.dens (m + 1 + 1) = g.dens (m + 1) + a (m + 1) * g.dens m := by
    intro m
    have := ofFun_dens_add_two h a (fun _ => (1 : ℝ)) m
    simpa using this
  have hBmono : ∀ m, g.dens m ≤ g.dens (m + 1) := by
    intro m
    rcases m with _ | m
    · rw [ofFun_dens_one, ofFun_dens_zero]
    · rw [hstepB m]
      have := ha (m + 1)
      have := hB m
      nlinarith
  set D : ℕ → ℝ := fun m => (∏ k ∈ range (m + 1), a k) / (g.dens m * g.dens (m + 1)) with hD
  have hDpos : ∀ m, 0 < D m := fun m =>
    div_pos (prod_pos fun k _ => ha k) (mul_pos (hB m) (hB (m + 1)))
  have hdiff : ∀ m, |g.convs (m + 1) - g.convs m| = D m := by
    intro m
    have hdet := ofFun_determinant h a (fun _ => (1 : ℝ)) m
    change |g.nums (m + 1) / g.dens (m + 1) - g.nums m / g.dens m| = _
    have hb0 := (hB m).ne'
    have hb1 := (hB (m + 1)).ne'
    have e : g.nums (m + 1) / g.dens (m + 1) - g.nums m / g.dens m = (-1) ^ m * D m := by
      simp only [D]
      field_simp
      linear_combination hdet
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hDpos m)]
  have hstep : ∀ m, D (m + 1) * (1 + 1 / a (m + 1)) ≤ D m := by
    intro m
    simp only [D]
    rw [prod_range_succ, hstepB m]
    have hP : 0 < ∏ k ∈ range (m + 1), a k := prod_pos fun k _ => ha k
    have hak := ha (m + 1)
    have hb0 := hB m
    have hb1 := hB (m + 1)
    have key : (∏ k ∈ range (m + 1), a k) * a (m + 1) /
        (g.dens (m + 1) * (g.dens (m + 1) + a (m + 1) * g.dens m)) * (1 + 1 / a (m + 1)) =
        (∏ k ∈ range (m + 1), a k) * (a (m + 1) + 1) /
        (g.dens (m + 1) * (g.dens (m + 1) + a (m + 1) * g.dens m)) := by
      field_simp
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (hBmono m) (mul_pos hP hb1).le
    nlinarith
  have hprod : ∀ m, D m * ∏ k ∈ range m, (1 + 1 / a (k + 1)) ≤ D 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ]
      have hp : 0 ≤ ∏ k ∈ range m, (1 + 1 / a (k + 1)) :=
        prod_nonneg fun k _ => by have := ha (k + 1); positivity
      calc D (m + 1) * ((∏ k ∈ range m, (1 + 1 / a (k + 1))) * (1 + 1 / a (m + 1)))
          = (D (m + 1) * (1 + 1 / a (m + 1))) * ∏ k ∈ range m, (1 + 1 / a (k + 1)) := by ring
        _ ≤ D m * ∏ k ∈ range m, (1 + 1 / a (k + 1)) := mul_le_mul_of_nonneg_right (hstep m) hp
        _ ≤ D 0 := ih
  have hprod_ge : ∀ m, 1 + ∑ k ∈ range m, 1 / a (k + 1) ≤ ∏ k ∈ range m, (1 + 1 / a (k + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, sum_range_succ]
      have he : 0 ≤ 1 / a (m + 1) := by have := ha (m + 1); positivity
      have hs : 0 ≤ ∑ k ∈ range m, 1 / a (k + 1) :=
        sum_nonneg fun k _ => by have := ha (k + 1); positivity
      nlinarith
  have hC0 : 0 < C := by
    have h0 := hC 0
    have := ha 0
    simp only [Nat.cast_zero, zero_add, mul_one] at h0
    linarith
  have hsum : Tendsto (fun m => ∑ k ∈ range m, 1 / a (k + 1)) atTop atTop := by
    have hh := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
      (show (0 : ℝ) < 1 / (2 * C) by positivity)
    refine tendsto_atTop_mono (fun m => ?_) hh
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk := hC (k + 1)
    have hk' : a (k + 1) ≤ 2 * C * (k + 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast at hk
      nlinarith
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (ha _) hk'
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have hden : Tendsto (fun m => 1 + ∑ k ∈ range m, 1 / a (k + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 hsum
    have hlim : Tendsto (fun m => D 0 / (1 + ∑ k ∈ range m, 1 / a (k + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine squeeze_zero (fun m => (hDpos m).le) (fun m => ?_) hlim
    have hs : 0 < 1 + ∑ k ∈ range m, 1 / a (k + 1) := by
      have : 0 ≤ ∑ k ∈ range m, 1 / a (k + 1) :=
        sum_nonneg fun k _ => by have := ha (k + 1); positivity
      linarith
    rw [le_div_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left (hprod_ge m) (hDpos m).le).trans (hprod m)
  show Tendsto (fun n => g.convs n) atTop _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hD0
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have h1 := ofFun_convs_even_lt_of_pos (h := h) ha hb hwpos hw (n := n) (by omega)
    have h2 := lt_ofFun_convs_odd_of_pos (h := h) ha hb hwpos hw n
    rw [← hdiff (2 * n), abs_of_neg (by linarith)]
    exact le_trans (by linarith) (le_abs_self _)
  · have h1 := lt_ofFun_convs_odd_of_pos (h := h) ha hb hwpos hw n
    have h2 := ofFun_convs_even_lt_of_pos (h := h) ha hb hwpos hw (n := n + 1) (by omega)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] at h2
    rw [← hdiff (2 * n + 1), abs_of_pos (by linarith), abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

end Real

end GenContFract

end
