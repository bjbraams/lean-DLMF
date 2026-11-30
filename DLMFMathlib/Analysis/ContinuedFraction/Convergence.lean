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
public import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria

/-!
# Convergence of generalized continued fractions with field elements

Mathlib's `GenContFract` theory proves convergence mainly for simple continued fractions of
real numbers. This file supplies a Pincherle-type convergence theory for the continued fraction

  `h + a₀/(b₀ + a₁/(b₁ + a₂/(b₂ + ⋯)))`

with arbitrary partial numerators and denominators in a (normed) field, given by sequences:
finite backward solutions, equivalence transformations, value regions of S-fractions,
holomorphy of the convergents, and the passage of convergence to and from tails. The
continuant algebra and the convergence criteria (Pincherle's theorem and its checkable forms)
live in `DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria`.

## Main definitions

* `backwardSolution`: the finite backward solution of the `N`-th truncation.

## Main results

* `ofFun_continuants_of_backward`, `ofFun_convs_equiv`, `ofFun_convs_mul_first_num`: finite backward
  solutions, equivalence transformations, and linearity in `a₀`.
* `ofFun_sFraction_bound`: the value region of an S-fraction `b_k = 1`, `a_k = c_k s²` (`c_k > 0`,
  `Re s > 0`): nonzero denominators and `‖A_n/B_n - h‖ ≤ ‖a₀‖‖s‖/Re s`; with
  `ofFun_convs_differentiableOn` this gives the local boundedness and holomorphy needed for the
  Stieltjes–Vitali convergence argument.
* `tendsto_ofFun_tail_convs`, `tendsto_ofFun_convs_of_tail_succ`,
  `tendsto_ofFun_convs_of_tail_invariant`: passing convergence between a continued fraction and its
  tails.
-/

public noncomputable section

open Filter Finset
open scoped Topology

namespace GenContFract

variable {K : Type*}

section Finite

variable {K : Type*} [Field K] {h : K} {a b : ℕ → K}

/-- The Pincherle invariants for a solution of the recurrence up to index `m` only. -/
theorem ofFun_backward_invariant_of_le {w : ℕ → K} (m : ℕ)
    (hw : ∀ k ≤ m, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) :
    (ofFun h a b).nums (m + 1) * w (m + 1) +
        a (m + 1) * (ofFun h a b).nums m * w (m + 2) = a 0 * w 1 + h * w 0 ∧
      (ofFun h a b).dens (m + 1) * w (m + 1) +
        a (m + 1) * (ofFun h a b).dens m * w (m + 2) = w 0 := by
  induction m with
  | zero =>
    rw [ofFun_nums_one, ofFun_nums_zero, ofFun_dens_one, ofFun_dens_zero, hw 0 le_rfl]
    constructor <;> ring
  | succ m ih =>
    have ih := ih fun k hk => hw k (by omega)
    rw [ofFun_nums_add_two, ofFun_dens_add_two]
    have e := hw (m + 1) le_rfl
    constructor
    · rw [← ih.1, e]; ring
    · rw [← ih.2, e]; ring

/-- A finite backward solution with `w_{N+1} = 1`, `w_{N+2} = 0` computes the `(N+1)`-st
continuants: `B_{N+1} = w₀` and `A_{N+1} = a₀ w₁ + h w₀`. -/
theorem ofFun_continuants_of_backward {w : ℕ → K} (N : ℕ)
    (hw : ∀ k ≤ N, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (h1 : w (N + 1) = 1) (h2 : w (N + 2) = 0) :
    (ofFun h a b).dens (N + 1) = w 0 ∧
      (ofFun h a b).nums (N + 1) = a 0 * w 1 + h * w 0 := by
  obtain ⟨e1, e2⟩ := ofFun_backward_invariant_of_le (h := h) N hw
  rw [h1, h2] at e1 e2
  constructor
  · linear_combination e2
  · linear_combination e1

/-- The backward recursion for the pairs `(w_{N+1-j}, w_{N+2-j})`. -/
@[expose] def backwardPair (a b : ℕ → K) (N : ℕ) : ℕ → K × K
  | 0 => (1, 0)
  | j + 1 => ((b (N - j)) * (backwardPair a b N j).1 + a (N - j + 1) * (backwardPair a b N j).2,
      (backwardPair a b N j).1)

/-- The finite backward solution of the `N`-th truncation. -/
@[expose] def backwardSolution (a b : ℕ → K) (N k : ℕ) : K :=
  if k ≤ N + 1 then (backwardPair a b N (N + 1 - k)).1 else 0

/-- The backward pair at step `0` is `(1, 0)`. -/
@[simp]
theorem backwardPair_zero (N : ℕ) : backwardPair a b N 0 = (1, 0) := rfl

/-- The backward recursion step of `backwardPair`. -/
theorem backwardPair_succ (N j : ℕ) :
    backwardPair a b N (j + 1) =
      (b (N - j) * (backwardPair a b N j).1 + a (N - j + 1) * (backwardPair a b N j).2,
        (backwardPair a b N j).1) := rfl

/-- The defining formula of `backwardSolution`. -/
theorem backwardSolution_def (N k : ℕ) :
    backwardSolution a b N k = if k ≤ N + 1 then (backwardPair a b N (N + 1 - k)).1 else 0 :=
  rfl

/-- The backward solution started at `N` takes the value `1` at index `N + 1`. -/
theorem backwardSolution_succ (N : ℕ) : backwardSolution a b N (N + 1) = 1 := by
  simp [backwardSolution]

/-- The backward solution started at `N` takes the value `0` at index `N + 2`. -/
theorem backwardSolution_succ_succ (N : ℕ) : backwardSolution a b N (N + 2) = 0 := by
  simp [backwardSolution]

/-- Below its starting index the backward solution satisfies the three-term recurrence
`y k = b k y (k + 1) + a (k + 1) y (k + 2)`. -/
theorem backwardSolution_rec (N : ℕ) :
    ∀ k ≤ N, backwardSolution a b N k =
      b k * backwardSolution a b N (k + 1) + a (k + 1) * backwardSolution a b N (k + 2) := by
  intro k hk
  have e : N + 1 - k = (N - k) + 1 := by omega
  have h1 : k ≤ N + 1 := by omega
  have h2 : k + 1 ≤ N + 1 := by omega
  simp only [backwardSolution, h1, h2, ↓reduceIte,
    e, backwardPair, show N - (N - k) = k by omega, show N + 1 - (k + 1) = N - k by omega]
  congr 2
  rcases Nat.eq_zero_or_pos (N - k) with h0 | hpos
  · have h3 : ¬ (k + 2 ≤ N + 1) := by omega
    simp only [h0, h3, ↓reduceIte]; rfl
  · obtain ⟨j, hj⟩ : ∃ j, N - k = j + 1 := ⟨N - k - 1, by omega⟩
    have h3 : k + 2 ≤ N + 1 := by omega
    simp only [hj, h3, ↓reduceIte, show N + 1 - (k + 2) = j by omega]
    rfl

/-- Equivalence transformations: scaling `b_k ↦ r_k b_k`, `a_0 ↦ r_0 a_0`,
`a_k ↦ r_{k-1} r_k a_k` multiplies the continuants by `∏_{k<n} r_k`. -/
theorem ofFun_continuants_equiv (r : ℕ → K) (n : ℕ) :
    (ofFun h (fun k => (if k = 0 then r 0 else r (k - 1) * r k) * a k)
        (fun k => r k * b k)).dens n = (∏ k ∈ range n, r k) * (ofFun h a b).dens n ∧
      (ofFun h (fun k => (if k = 0 then r 0 else r (k - 1) * r k) * a k)
        (fun k => r k * b k)).nums n = (∏ k ∈ range n, r k) * (ofFun h a b).nums n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_dens_zero, ofFun_dens_zero, ofFun_nums_zero, ofFun_nums_zero]; simp
    · simp [ofFun_dens_one, ofFun_nums_one]; ring
    · obtain ⟨d1, n1⟩ := ih (n + 1) (by omega)
      obtain ⟨d0, n0⟩ := ih n (by omega)
      rw [ofFun_dens_add_two, ofFun_dens_add_two, ofFun_nums_add_two, ofFun_nums_add_two,
          d1, d0, n1, n0]
      simp only [show n + 1 ≠ 0 by omega, ↓reduceIte, show n + 1 - 1 = n by omega,
        prod_range_succ]
      constructor <;> ring

/-- Equivalence transformations do not change the convergents. -/
theorem ofFun_convs_equiv (r : ℕ → K) (hr : ∀ k, r k ≠ 0) (n : ℕ) :
    (ofFun h (fun k => (if k = 0 then r 0 else r (k - 1) * r k) * a k)
        (fun k => r k * b k)).convs n = (ofFun h a b).convs n := by
  obtain ⟨d, e⟩ := ofFun_continuants_equiv (h := h) (a := a) (b := b) r n
  change _ / _ = _ / _
  rw [d, e]
  have : ∏ k ∈ range n, r k ≠ 0 := prod_ne_zero_iff.mpr fun k _ => hr k
  rw [mul_div_mul_left _ _ this]

/-- With `h = 0`, the convergents are linear in `a₀`. -/
theorem ofFun_convs_mul_first_num (c : K) (n : ℕ) :
    (ofFun 0 (fun k => if k = 0 then c * a 0 else a k) b).convs n =
      c * (ofFun 0 a b).convs n := by
  have hd : ∀ n, (ofFun 0 (fun k => if k = 0 then c * a 0 else a k) b).dens n =
      (ofFun 0 a b).dens n ∧
      (ofFun 0 (fun k => if k = 0 then c * a 0 else a k) b).nums n =
      c * (ofFun 0 a b).nums n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · rw [ofFun_dens_zero, ofFun_dens_zero, ofFun_nums_zero, ofFun_nums_zero]; simp
      · simp [ofFun_dens_one, ofFun_nums_one]
      · obtain ⟨d1, n1⟩ := ih (n + 1) (by omega)
        obtain ⟨d0, n0⟩ := ih n (by omega)
        rw [ofFun_dens_add_two, ofFun_dens_add_two, ofFun_nums_add_two, ofFun_nums_add_two,
            d1, d0, n1, n0]
        simp only [show n + 1 ≠ 0 by omega, ↓reduceIte]
        exact ⟨trivial, by ring⟩
  change _ / _ = c * (_ / _)
  rw [(hd n).1, (hd n).2, mul_div_assoc]

end Finite

section Stieltjes

variable {h : ℂ} {a b : ℕ → ℂ}

/-- The inverse of a complex number with positive real part has positive real part. -/
theorem re_inv_pos_of_re_pos {u : ℂ} (hu : 0 < u.re) : 0 < (u⁻¹).re := by
  rw [Complex.inv_re]
  have : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hu; exact lt_irrefl _ hu
  exact div_pos hu (Complex.normSq_pos.mpr this)

/-- **Value region of an S-fraction.** Let `b_k = 1` and `a_k = c_k s²` for `k ≥ 1`, with
`c_k > 0` and `Re s > 0`. Then every denominator `B_n` is nonzero and every convergent satisfies
`‖A_n/B_n - h‖ ≤ ‖a₀‖ ‖s‖ / Re s`. (The tails `t` stay in the half-plane `Re (t/s) ≥ 0`.) -/
theorem ofFun_sFraction_bound {s : ℂ} (hs : 0 < s.re) (hb : ∀ k, b k = 1) {c : ℕ → ℝ}
    (hc : ∀ k, 1 ≤ k → 0 < c k) (ha : ∀ k, 1 ≤ k → a k = c k * s ^ 2) (n : ℕ) :
    (ofFun h a b).dens n ≠ 0 ∧
      ‖(ofFun h a b).convs n - h‖ ≤ ‖a 0‖ * ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hinv : 0 < (s⁻¹).re := re_inv_pos_of_re_pos hs
  rcases n with _ | N
  · refine ⟨by rw [ofFun_dens_zero]; exact one_ne_zero, ?_⟩
    change ‖(ofFun h a b).nums 0 / (ofFun h a b).dens 0 - h‖ ≤ _
    rw [ofFun_nums_zero, ofFun_dens_zero, div_one, sub_self, norm_zero]
    positivity
  set w := backwardSolution a b N with hw
  have hrec : ∀ k ≤ N, w k = b k * w (k + 1) + a (k + 1) * w (k + 2) :=
    backwardSolution_rec (a := a) (b := b) N
  -- the tails `ρ_k = w_k / (s w_{k+1})` have `Re ρ_k ≥ Re (1/s)`
  have key : ∀ j ≤ N, w (N - j + 1) ≠ 0 ∧ (s⁻¹).re ≤ (w (N - j) / (s * w (N - j + 1))).re := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 : w (N + 1) = 1 := backwardSolution_succ N
      have e0 : w N = 1 := by
        rw [hrec N le_rfl, e1, show w (N + 2) = 0 from backwardSolution_succ_succ N, hb]; ring
      simp only [Nat.sub_zero, e1, e0, mul_one, one_div]
      exact ⟨one_ne_zero, le_rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      set k := N - (j + 1) with hk
      have hk1 : N - j = k + 1 := by omega
      rw [hk1] at h1 h2
      have hρ : 0 < (w (k + 1) / (s * w (k + 1 + 1))).re := lt_of_lt_of_le hinv h2
      have hw1 : w (k + 1) ≠ 0 := by
        intro h0; rw [h0, zero_div, Complex.zero_re] at hρ; exact lt_irrefl _ hρ
      refine ⟨hw1, ?_⟩
      have e := hrec k (by omega)
      rw [hb, ha (k + 1) (by omega), one_mul, show k + 2 = k + 1 + 1 by ring] at e
      have hc1 := hc (k + 1) (by omega)
      have eq : w k / (s * w (k + 1)) =
          s⁻¹ + (c (k + 1) : ℂ) * (w (k + 1) / (s * w (k + 1 + 1)))⁻¹ := by
        rw [e, inv_div]; field_simp
      rw [eq, Complex.add_re, Complex.re_ofReal_mul]
      have := re_inv_pos_of_re_pos hρ
      nlinarith
  obtain ⟨h1, h2⟩ := key N le_rfl
  simp only [Nat.sub_self, zero_add] at h1 h2
  have hρ0 : 0 < (w 0 / (s * w 1)).re := lt_of_lt_of_le hinv h2
  have hw0 : w 0 ≠ 0 := by
    intro h0; rw [h0, zero_div, Complex.zero_re] at hρ0; exact lt_irrefl _ hρ0
  obtain ⟨hd, hn⟩ := ofFun_continuants_of_backward (h := h) N hrec (backwardSolution_succ N)
    (backwardSolution_succ_succ N)
  refine ⟨by rw [hd]; exact hw0, ?_⟩
  change ‖(ofFun h a b).nums (N + 1) / (ofFun h a b).dens (N + 1) - h‖ ≤ _
  rw [hd, hn]
  have e : (a 0 * w 1 + h * w 0) / w 0 - h = a 0 / (s * (w 0 / (s * w 1))) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul]
  have hlow : s.re / ‖s‖ ≤ ‖s‖ * ‖w 0 / (s * w 1)‖ := by
    have hre : (s⁻¹).re = s.re / ‖s‖ ^ 2 := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have := (Complex.re_le_norm (w 0 / (s * w 1))).trans' h2
    rw [hre] at this
    calc s.re / ‖s‖ = ‖s‖ * (s.re / ‖s‖ ^ 2) := by field_simp
      _ ≤ ‖s‖ * ‖w 0 / (s * w 1)‖ := by gcongr
  have hpos : 0 < s.re / ‖s‖ := div_pos hs (norm_pos_iff.mpr hs0)
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hlow)]
  calc ‖a 0‖ = ‖a 0‖ * ‖s‖ / s.re * (s.re / ‖s‖) := by
        field_simp [norm_pos_iff.mpr hs0 |>.ne']
    _ ≤ ‖a 0‖ * ‖s‖ / s.re * (‖s‖ * ‖w 0 / (s * w 1)‖) := by gcongr

end Stieltjes

section Tails

/-- **Shifting off the first level.** With `h = 0`, the continuants of
`a₀/(b₀ + a₁/(b₁ + ⋯))` are expressed through those of the tail `a₁/(b₁ + a₂/(b₂ + ⋯))`:
`A_{N+1} = a₀ B'_N` and `B_{N+1} = b₀ B'_N + A'_N`. -/
theorem ofFun_continuants_shift {K : Type*} [Field K] (a b : ℕ → K) (N : ℕ) :
    (ofFun 0 a b).nums (N + 1) =
        a 0 * (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).dens N ∧
      (ofFun 0 a b).dens (N + 1) =
        b 0 * (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).dens N +
          (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).nums N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | N
    · rw [ofFun_nums_one, ofFun_dens_one, ofFun_dens_zero, ofFun_nums_zero]
      constructor <;> ring
    · rw [ofFun_nums_add_two, ofFun_dens_add_two, ofFun_nums_one, ofFun_dens_one, ofFun_nums_zero,
        ofFun_dens_zero, ofFun_dens_one, ofFun_nums_one]
      constructor <;> ring
    · obtain ⟨h1, h1'⟩ := ih (N + 1) (by omega)
      obtain ⟨h0, h0'⟩ := ih N (by omega)
      refine ⟨?_, ?_⟩
      · rw [ofFun_nums_add_two 0 a b (N + 1), ofFun_dens_add_two 0 (fun k => a (k + 1))
          (fun k => b (k + 1)) N, h1, h0]
        ring
      · rw [ofFun_dens_add_two 0 a b (N + 1), ofFun_dens_add_two 0 (fun k => a (k + 1))
          (fun k => b (k + 1)) N, ofFun_nums_add_two 0 (fun k => a (k + 1))
          (fun k => b (k + 1)) N, h1', h0']
        ring

/-- **Convergence of the tail.** If the convergents of `a₀/(b₀ + a₁/(b₁ + ⋯))` tend to `v ≠ 0`,
then the convergents of the tail `a₁/(b₁ + a₂/(b₂ + ⋯))` tend to `a₀/v - b₀`. -/
theorem tendsto_ofFun_tail_convs {K : Type*} [NormedField K] {a b : ℕ → K} {v : K} (hv : v ≠ 0)
    (h : Tendsto (ofFun 0 a b).convs atTop (𝓝 v)) :
    Tendsto (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).convs atTop
      (𝓝 (a 0 / v - b 0)) := by
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun N => a 0 / (ofFun 0 a b).convs (N + 1) - b 0) atTop
      (𝓝 (a 0 / v - b 0)) :=
    (tendsto_const_nhds.div h1 hv).sub_const (b 0)
  refine hlim.congr' ?_
  filter_upwards [h1.eventually_ne hv] with N hN
  obtain ⟨e1, e2⟩ := ofFun_continuants_shift a b N
  change (ofFun 0 a b).nums (N + 1) / (ofFun 0 a b).dens (N + 1) ≠ 0 at hN
  change _ = (ofFun 0 _ _).nums N / (ofFun 0 _ _).dens N
  change a 0 / ((ofFun 0 a b).nums (N + 1) / (ofFun 0 a b).dens (N + 1)) - b 0 = _
  rw [e1, e2] at hN ⊢
  have hA : a 0 ≠ 0 := fun h0 => hN (by rw [h0, zero_mul, zero_div])
  have hD : (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).dens N ≠ 0 :=
    fun h0 => hN (by rw [h0, mul_zero, zero_div])
  have hE : b 0 * (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).dens N +
      (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).nums N ≠ 0 :=
    fun h0 => hN (by rw [h0, div_zero])
  field_simp
  ring

/-- **Value region of a constant-denominator S-fraction.** If `b_k = z` with `Re z > 0` and
`a_k = c_k > 0` for `k ≥ 1`, then every denominator `B_n` of `a₀/(z + a₁/(z + ⋯))` is nonzero
and every convergent satisfies `‖A_n/B_n‖ ≤ ‖a₀‖ / Re z`. -/
theorem ofFun_sFraction_const_bound {z : ℂ} (hz : 0 < z.re) {a : ℕ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ k, 1 ≤ k → 0 < c k) (ha : ∀ k, 1 ≤ k → a k = c k) (n : ℕ) :
    (ofFun 0 a (fun _ => z)).dens n ≠ 0 ∧
      ‖(ofFun 0 a (fun _ => z)).convs n‖ ≤ ‖a 0‖ / z.re := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl _ hz
  set r : ℕ → ℂ := fun _ => z⁻¹ with hr
  have hr0 : ∀ k, r k ≠ 0 := fun _ => inv_ne_zero hz0
  have hs : 0 < (z⁻¹).re := re_inv_pos_of_re_pos hz
  obtain ⟨hB, hval⟩ := ofFun_sFraction_bound (h := 0) (s := z⁻¹) hs
    (a := fun k => (if k = 0 then r 0 else r (k - 1) * r k) * a k)
    (b := fun k => r k * z) (fun k => inv_mul_cancel₀ hz0) (c := c) hc
    (fun k hk => by
      simp only [r, show k ≠ 0 by omega, ↓reduceIte, ha k hk]
      ring) n
  obtain ⟨hd, -⟩ := ofFun_continuants_equiv (h := (0 : ℂ)) (a := a) (b := fun _ => z) r n
  have hconv := ofFun_convs_equiv (h := (0 : ℂ)) (a := a) (b := fun _ => z) r hr0 n
  refine ⟨fun h0 => hB (by rw [hd, h0, mul_zero]), ?_⟩
  rw [← hconv]
  rw [sub_zero] at hval
  refine hval.trans (le_of_eq ?_)
  simp only [r, ↓reduceIte, norm_mul, norm_inv]
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  field_simp

/-- **The value of a constant-denominator S-fraction is nonzero.** If `b_k = z` with
`Re z > 0`, `a₀ ≠ 0` and `a_k = c_k > 0` for `k ≥ 1`, any limit of the convergents of
`a₀/(z + a₁/(z + ⋯))` is nonzero: the convergents stay outside the disc of radius
`‖a₀‖ / (‖z‖ + ‖a₁‖ / Re z)`. -/
theorem ofFun_sFraction_const_limit_ne_zero {z : ℂ} (hz : 0 < z.re) {a : ℕ → ℂ} {c : ℕ → ℝ}
    (hc : ∀ k, 1 ≤ k → 0 < c k) (ha : ∀ k, 1 ≤ k → a k = c k) (ha0 : a 0 ≠ 0) {v : ℂ}
    (h : Tendsto (ofFun 0 a (fun _ => z)).convs atTop (𝓝 v)) : v ≠ 0 := by
  set m : ℝ := ‖a 0‖ / (‖z‖ + ‖a 1‖ / z.re) with hm
  have hm0 : 0 < m := by
    have : 0 ≤ ‖a 1‖ / z.re := div_nonneg (norm_nonneg _) hz.le
    have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl _ hz
    exact div_pos (norm_pos_iff.mpr ha0) (by positivity)
  have hlow : ∀ N, m ≤ ‖(ofFun 0 a (fun _ => z)).convs (N + 1)‖ := by
    intro N
    obtain ⟨e1, e2⟩ := ofFun_continuants_shift a (fun _ => z) N
    obtain ⟨hD', hT⟩ := ofFun_sFraction_const_bound hz (a := fun k => a (k + 1))
      (c := fun k => c (k + 1)) (fun k _ => hc (k + 1) (by omega))
      (fun k _ => ha (k + 1) (by omega)) N
    obtain ⟨hD, -⟩ := ofFun_sFraction_const_bound hz hc ha (N + 1)
    set A' := (ofFun 0 (fun k => a (k + 1)) (fun _ => z)).nums N
    set D' := (ofFun 0 (fun k => a (k + 1)) (fun _ => z)).dens N
    replace hT : ‖A' / D'‖ ≤ ‖a 1‖ / z.re := hT
    change m ≤ ‖(ofFun 0 a (fun _ => z)).nums (N + 1) /
      (ofFun 0 a (fun _ => z)).dens (N + 1)‖
    rw [e2] at hD
    rw [e1, e2]
    have hE : z + A' / D' ≠ 0 := by
      intro h0; apply hD
      have : z * D' + A' = D' * (z + A' / D') := by field_simp
      rw [this, h0, mul_zero]
    have eq : a 0 * D' / (z * D' + A') = a 0 / (z + A' / D') := by
      field_simp
    rw [eq, norm_div, hm]
    have hpos : 0 < ‖z + A' / D'‖ := norm_pos_iff.mpr hE
    have hle : ‖z + A' / D'‖ ≤ ‖z‖ + ‖a 1‖ / z.re := (norm_add_le _ _).trans (by
      simpa using hT)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hle
  intro hv
  have hn := (h.comp (tendsto_add_atTop_nat 1)).norm
  rw [hv, norm_zero] at hn
  have := ge_of_tendsto hn (Eventually.of_forall hlow)
  linarith

/-- **Convergence from the tail.** If the convergents of the tail `a₁/(b₁ + a₂/(b₂ + ⋯))`
tend to `t`, its denominators are eventually nonzero, and `b₀ + t ≠ 0`, then the convergents
of `a₀/(b₀ + a₁/(b₁ + ⋯))` tend to `a₀/(b₀ + t)`, and its denominators are eventually nonzero. -/
theorem tendsto_ofFun_convs_of_tail_succ {K : Type*} [NormedField K] {a b : ℕ → K} {t : K}
    (hD : ∀ᶠ N in atTop, (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).dens N ≠ 0)
    (ht : Tendsto (ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))).convs atTop (𝓝 t))
    (hbt : b 0 + t ≠ 0) :
    Tendsto (ofFun 0 a b).convs atTop (𝓝 (a 0 / (b 0 + t))) ∧
      ∀ᶠ N in atTop, (ofFun 0 a b).dens N ≠ 0 := by
  set g' := ofFun 0 (fun k => a (k + 1)) (fun k => b (k + 1))
  have hbt' : ∀ᶠ N in atTop, b 0 + g'.convs N ≠ 0 :=
    (ht.const_add (b 0)).eventually_ne hbt
  have hev := hD.and hbt'
  have hdens : ∀ N, g'.dens N ≠ 0 → b 0 + g'.convs N ≠ 0 →
      (ofFun 0 a b).dens (N + 1) ≠ 0 ∧
        (ofFun 0 a b).convs (N + 1) = a 0 / (b 0 + g'.convs N) := by
    intro N hN hN'
    have e1 : (ofFun 0 a b).nums (N + 1) = a 0 * g'.dens N :=
      (ofFun_continuants_shift a b N).1
    have e2 : (ofFun 0 a b).dens (N + 1) = b 0 * g'.dens N + g'.nums N :=
      (ofFun_continuants_shift a b N).2
    change b 0 + g'.nums N / g'.dens N ≠ 0 at hN'
    have hE : b 0 * g'.dens N + g'.nums N ≠ 0 := by
      intro h0; apply hN'
      have : b 0 + g'.nums N / g'.dens N = (b 0 * g'.dens N + g'.nums N) / g'.dens N := by
        field_simp
      rw [this, h0, zero_div]
    refine ⟨by rw [e2]; exact hE, ?_⟩
    change (ofFun 0 a b).nums (N + 1) / (ofFun 0 a b).dens (N + 1) =
      a 0 / (b 0 + g'.nums N / g'.dens N)
    rw [e1, e2]
    field_simp
  refine ⟨?_, ?_⟩
  · show Tendsto (fun n => (ofFun 0 a b).convs n) atTop _
    rw [← tendsto_add_atTop_iff_nat 1]
    refine ((tendsto_const_nhds.div (ht.const_add (b 0)) hbt)).congr' ?_
    filter_upwards [hev] with N hN
    exact ((hdens N hN.1 hN.2).2).symm
  · obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
    refine eventually_atTop.mpr ⟨N0 + 1, fun N hN => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact (hdens M (hN0 M (by omega)).1 (hN0 M (by omega)).2).1

/-- **Convergence from a far tail.** Let `w` be a nowhere vanishing backward solution of the
recurrence `w_k = b_k w_{k+1} + a_{k+1} w_{k+2}`. If for some `j` the tail
`a_j/(b_j + a_{j+1}/(b_{j+1} + ⋯))` converges to `a_j w_{j+1}/w_j` with eventually nonzero
denominators, then `a₀/(b₀ + a₁/(b₁ + ⋯))` converges to `a₀ w₁/w₀`, again with eventually
nonzero denominators. -/
theorem tendsto_ofFun_convs_of_tail {K : Type*} [NormedField K] {a b w : ℕ → K}
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (hw0 : ∀ k, w k ≠ 0) (j : ℕ)
    (hD : ∀ᶠ N in atTop, (ofFun 0 (fun k => a (k + j)) (fun k => b (k + j))).dens N ≠ 0)
    (hj : Tendsto (ofFun 0 (fun k => a (k + j)) (fun k => b (k + j))).convs atTop
      (𝓝 (a j * w (j + 1) / w j))) :
    Tendsto (ofFun 0 a b).convs atTop (𝓝 (a 0 * w 1 / w 0)) ∧
      ∀ᶠ N in atTop, (ofFun 0 a b).dens N ≠ 0 := by
  induction j with
  | zero => exact ⟨by simpa using hj, by simpa using hD⟩
  | succ j ih =>
    have ea : (fun k => (fun k => a (k + j)) (k + 1)) = fun k => a (k + (j + 1)) :=
      funext fun k => congrArg a (by omega)
    have eb : (fun k => (fun k => b (k + j)) (k + 1)) = fun k => b (k + (j + 1)) :=
      funext fun k => congrArg b (by omega)
    have hbt : b j + a (j + 1) * w (j + 1 + 1) / w (j + 1) ≠ 0 := by
      have e : b j + a (j + 1) * w (j + 1 + 1) / w (j + 1) = w j / w (j + 1) := by
        rw [hw j]; field_simp [hw0 (j + 1)]
      rw [e]; exact div_ne_zero (hw0 j) (hw0 (j + 1))
    obtain ⟨h1, h2⟩ := tendsto_ofFun_convs_of_tail_succ (a := fun k => a (k + j))
        (b := fun k => b (k + j))
      (by rw [ea, eb]; exact hD) (by rw [ea, eb]; exact hj) (by simpa using hbt)
    refine ih h2 ?_
    convert h1 using 2
    simp only [zero_add]
    have e : b j + a (j + 1) * w (j + 1 + 1) / w (j + 1) = w j / w (j + 1) := by
      rw [hw j]; field_simp [hw0 (j + 1)]
    rw [e]
    field_simp [hw0 j, hw0 (j + 1)]

/-- **Composition with a tail.** The continuants of `h + a₀/(b₀ + ⋯)` at index `J + 1 + n`
are combinations of those at `J + 1` and `J` with the continuants of the tail
`a_{J+1}/(b_{J+1} + a_{J+2}/(b_{J+2} + ⋯))`. -/
theorem ofFun_continuants_compose {K : Type*} [Field K] (h : K) (a b : ℕ → K) (J n : ℕ) :
    (ofFun h a b).nums (J + 1 + n) =
        (ofFun h a b).nums (J + 1) *
            (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).dens n +
          (ofFun h a b).nums J *
            (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).nums n ∧
      (ofFun h a b).dens (J + 1 + n) =
        (ofFun h a b).dens (J + 1) *
            (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).dens n +
          (ofFun h a b).dens J *
            (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).nums n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [ofFun_dens_zero, ofFun_nums_zero]
      constructor <;> simp
    · rw [ofFun_dens_one, ofFun_nums_one, show J + 1 + 1 = J + 2 from rfl, ofFun_nums_add_two,
        ofFun_dens_add_two]
      simp only [zero_add, mul_zero]
      constructor <;> ring
    · obtain ⟨h1, h1'⟩ := ih (n + 1) (by omega)
      obtain ⟨h0, h0'⟩ := ih n (by omega)
      rw [show J + 1 + (n + 1 + 1) = J + 1 + n + 2 by ring, show n + 1 + 1 = n + 2 from rfl,
        ofFun_nums_add_two h a b (J + 1 + n), ofFun_dens_add_two h a b (J + 1 + n),
        ofFun_dens_add_two 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1))) n,
        ofFun_nums_add_two 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1))) n,
        show J + 1 + n + 1 = J + 1 + (n + 1) by ring, h1, h1', h0, h0']
      simp only [show n + 1 + (J + 1) = J + 1 + (n + 1) by ring]
      constructor <;> ring

/-- **Pincherle's theorem from a tail.** Let `w` be a backward solution of
`w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` with `w₀ ≠ 0` and `w_{J+1} ≠ 0`. If the tail
`a_{J+1}/(b_{J+1} + ⋯)` converges to `a_{J+1} w_{J+2}/w_{J+1}` with eventually nonzero
denominators, then the convergents of `h + a₀/(b₀ + a₁/(b₁ + ⋯))` tend to `h + a₀ w₁/w₀`.
No condition is imposed on the elements before the tail: they may vanish, and the
intermediate `w_k` may vanish. -/
theorem tendsto_ofFun_convs_of_tail_invariant {K : Type*} [NormedField K] {h : K} {a b w : ℕ → K}
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (hw0 : w 0 ≠ 0) (J : ℕ)
    (hwJ : w (J + 1) ≠ 0)
    (hD : ∀ᶠ n in atTop,
      (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).dens n ≠ 0)
    (hT : Tendsto (ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1)))).convs
      atTop (𝓝 (a (J + 1) * w (J + 2) / w (J + 1)))) :
    Tendsto (ofFun h a b).convs atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
  set g := ofFun h a b with hg
  set T := ofFun 0 (fun k => a (k + (J + 1))) (fun k => b (k + (J + 1))) with hTdef
  obtain ⟨i1, i2⟩ := ofFun_backward_invariant (h := h) hw J
  set τ := a (J + 1) * w (J + 2) / w (J + 1) with hτ
  have hden : g.dens (J + 1) + g.dens J * τ ≠ 0 := by
    have e : g.dens (J + 1) + g.dens J * τ = w 0 / w (J + 1) := by
      rw [hτ, eq_div_iff hwJ]
      field_simp
      linear_combination i2
    rw [e]; exact div_ne_zero hw0 hwJ
  have hval : (g.nums (J + 1) + g.nums J * τ) / (g.dens (J + 1) + g.dens J * τ) =
      h + a 0 * w 1 / w 0 := by
    have e1 : g.nums (J + 1) + g.nums J * τ = (a 0 * w 1 + h * w 0) / w (J + 1) := by
      rw [hτ, eq_div_iff hwJ]
      field_simp
      linear_combination i1
    have e2 : g.dens (J + 1) + g.dens J * τ = w 0 / w (J + 1) := by
      rw [hτ, eq_div_iff hwJ]
      field_simp
      linear_combination i2
    rw [e1, e2, div_div_div_cancel_right₀ hwJ]
    field_simp
    ring
  have hlim : Tendsto (fun n => (g.nums (J + 1) + g.nums J * T.convs n) /
      (g.dens (J + 1) + g.dens J * T.convs n)) atTop (𝓝 (h + a 0 * w 1 / w 0)) := by
    rw [← hval]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hT)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hT)) hden
  show Tendsto (fun n => g.convs n) atTop _
  rw [← tendsto_add_atTop_iff_nat (J + 1)]
  refine hlim.congr' ?_
  filter_upwards [hD] with n hn
  obtain ⟨c1, c2⟩ := ofFun_continuants_compose h a b J n
  change _ = g.nums (n + (J + 1)) / g.dens (n + (J + 1))
  rw [add_comm n (J + 1), c1, c2]
  change (g.nums (J + 1) + g.nums J * (T.nums n / T.dens n)) /
    (g.dens (J + 1) + g.dens J * (T.nums n / T.dens n)) = _
  have e1 : g.nums (J + 1) + g.nums J * (T.nums n / T.dens n) =
      (g.nums (J + 1) * T.dens n + g.nums J * T.nums n) / T.dens n := by
    field_simp
  have e2 : g.dens (J + 1) + g.dens J * (T.nums n / T.dens n) =
      (g.dens (J + 1) * T.dens n + g.dens J * T.nums n) / T.dens n := by
    field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hn]

end Tails

section Holomorphy

variable {Ω : Set ℂ} {h : ℂ → ℂ} {a b : ℕ → ℂ → ℂ}

/-- Continuants of a continued fraction with holomorphic elements are holomorphic. -/
theorem ofFun_continuants_differentiableOn (hh : DifferentiableOn ℂ h Ω)
    (ha : ∀ k, DifferentiableOn ℂ (a k) Ω) (hb : ∀ k, DifferentiableOn ℂ (b k) Ω) (n : ℕ) :
    DifferentiableOn ℂ (fun z => (ofFun (h z) (fun k => a k z) (fun k => b k z)).dens n) Ω ∧
      DifferentiableOn ℂ
        (fun z => (ofFun (h z) (fun k => a k z) (fun k => b k z)).nums n) Ω := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact ⟨(differentiableOn_const (1 : ℂ)).congr fun z _ => ofFun_dens_zero _ _ _,
        hh.congr fun z _ => ofFun_nums_zero _ _ _⟩
    · exact ⟨(hb 0).congr fun z _ => ofFun_dens_one _ _ _,
        (((hb 0).mul hh).add (ha 0)).congr fun z _ => ofFun_nums_one _ _ _⟩
    · obtain ⟨d1, n1⟩ := ih (n + 1) (by omega)
      obtain ⟨d0, n0⟩ := ih n (by omega)
      exact ⟨(((hb _).mul d1).add ((ha _).mul d0)).congr fun z _ => ofFun_dens_add_two _ _ _ n,
        (((hb _).mul n1).add ((ha _).mul n0)).congr fun z _ => ofFun_nums_add_two _ _ _ n⟩

/-- Convergents with holomorphic elements are holomorphic where the denominator is nonzero. -/
theorem ofFun_convs_differentiableOn (hh : DifferentiableOn ℂ h Ω)
    (ha : ∀ k, DifferentiableOn ℂ (a k) Ω) (hb : ∀ k, DifferentiableOn ℂ (b k) Ω) (n : ℕ)
    (hd : ∀ z ∈ Ω, (ofFun (h z) (fun k => a k z) (fun k => b k z)).dens n ≠ 0) :
    DifferentiableOn ℂ
      (fun z => (ofFun (h z) (fun k => a k z) (fun k => b k z)).convs n) Ω := by
  obtain ⟨d, e⟩ := ofFun_continuants_differentiableOn hh ha hb n
  exact (DifferentiableOn.div e d hd).congr fun z _ => rfl

end Holomorphy

end GenContFract
