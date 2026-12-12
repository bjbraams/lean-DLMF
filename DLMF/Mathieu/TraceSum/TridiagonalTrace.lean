module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.TraceSum.TridiagonalEnergy

/-!
# Finite spectral trace comparison for a tridiagonal matrix

The discrepancy between the first eigenvalue sum and the corresponding diagonal sum
is nonnegative. It is bounded by the squared entry coupling the two blocks divided
by their diagonal gap after allowing for the internal off-diagonal entries.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace DLMF.Mathieu

/-- Ordered spectral data for a symmetric tridiagonal matrix with reference diagonal `D`, actual
diagonal `d` and adjacent entries `b`. -/
private structure TridiagonalSpectralData (D d b lam : ℕ → ℝ) (x : ℕ → ℕ → ℝ) : Prop where
  /-- The comparison diagonal `D` is nondecreasing. -/
  diagonal_monotone : Monotone D
  /-- The eigenvalues are listed in nondecreasing order. -/
  eigenvalue_monotone : Monotone lam
  /-- Each row of eigenvector coefficients has squared norm one. -/
  row_norm (j : ℕ) : HasSum (fun k => x j k ^ 2) 1
  /-- The columns are orthonormal under summation over the eigenvalue index. -/
  column_pair (k l : ℕ) : HasSum (fun j => x j k * x j l) (if k = l then 1 else 0)
  /-- The rows solve the eigenvector recurrence with diagonal `d` and adjacent entries `b`,
  omitting the backward term at zero. -/
  recurrence (j k : ℕ) : lam j * x j k =
    d k * x j k + b k * x j (k + 1) + if k = 0 then 0 else b (k - 1) * x j (k - 1)

/-- Weighting eigenvalues by squared column entries recovers the corresponding diagonal element.
-/
private theorem hasSum_tridiagonal_eigenvalue_mul_sq {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (k : ℕ) :
    HasSum (fun j => lam j * x j k ^ 2) (d k) := by
  have H := (h.column_pair k k).mul_left (d k)
  simp only [↓reduceIte, mul_one, ← sq] at H
  have J := (h.column_pair k (k + 1)).mul_left (b k)
  simp only [Nat.ne_of_lt (Nat.lt_succ_self k), ↓reduceIte, mul_zero] at J
  have hm : HasSum (fun j => (if k = 0 then 0 else b (k - 1) * x j (k - 1)) * x j k) 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hne : k - 1 ≠ k := by omega
      simpa only [hk, ↓reduceIte, hne, mul_zero, mul_assoc] using
        (h.column_pair (k - 1) k).mul_left (b (k - 1))
  rw [← add_zero (d k), ← add_zero (d k)]
  refine ((H.add J).add hm).congr_fun fun j => ?_
  have he := congrArg (fun y : ℝ => y * x j k) (h.recurrence j k)
  simp only [add_mul, mul_assoc, ← sq] at he ⊢
  linear_combination he

/-- The squared mass of row `j` in coordinates zero through `N`. -/
private def tridiagonalLowMass (x : ℕ → ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑ k ∈ range (N + 1), x j k ^ 2

/-- The squared mass of row `j` in coordinates strictly above `N`. -/
private def tridiagonalHighMass (x : ℕ → ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑' k, x j (k + N + 1) ^ 2

/-- The coupling term between coordinates `N` and `N+1` for row `j`. -/
private def tridiagonalFlux (b : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (N j : ℕ) : ℝ :=
  b N * x j N * x j (N + 1)

/-- The two coordinate blocks partition the unit mass of an eigenvector. -/
private theorem tridiagonalMass_partition {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N j : ℕ) :
    tridiagonalLowMass x N j + tridiagonalHighMass x N j = 1 := by
  have H := (h.row_norm j).summable.sum_add_tsum_nat_add (N + 1)
  rw [(h.row_norm j).tsum_eq] at H
  simpa only [tridiagonalLowMass, tridiagonalHighMass, Nat.add_assoc] using H

/-- The sum of squared entries in the lower block is nonnegative. -/
private theorem tridiagonalLowMass_nonneg (x : ℕ → ℕ → ℝ) (N j : ℕ) :
    0 ≤ tridiagonalLowMass x N j := sum_nonneg fun _ _ => sq_nonneg _

/-- The squared tail mass is nonnegative. -/
private theorem tridiagonalHighMass_nonneg (x : ℕ → ℕ → ℝ) (N j : ℕ) :
    0 ≤ tridiagonalHighMass x N j := tsum_nonneg fun _ => sq_nonneg _

/-- The lower block masses sum over eigenvectors to the dimension `N+1`. -/
private theorem hasSum_tridiagonalLowMass {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    HasSum (tridiagonalLowMass x N) (N + 1 : ℝ) := by
  have H (k : ℕ) := h.column_pair k k
  simp only [↓reduceIte, ← sq] at H
  change HasSum (fun j => ∑ k ∈ range (N + 1), x j k ^ 2) (N + 1 : ℝ)
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] using hasSum_sum (s := range (N + 1)) (fun k _ => H k)

/-- The eigenvalue-weighted lower masses sum to the lower block trace. -/
private theorem hasSum_tridiagonalLowEnergy {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    HasSum (fun j => lam j * tridiagonalLowMass x N j) (∑ k ∈ range (N + 1), d k) := by
  simpa only [tridiagonalLowMass, mul_sum] using
    hasSum_sum (s := range (N + 1)) (fun k _ => hasSum_tridiagonal_eigenvalue_mul_sq h k)

/-- Orthogonality of adjacent columns makes the total coupling vanish. -/
private theorem hasSum_tridiagonalFlux {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    HasSum (tridiagonalFlux b x N) 0 := by
  change HasSum (fun j => b N * x j N * x j (N + 1)) 0
  simpa only [mul_assoc, Nat.ne_of_lt (Nat.lt_succ_self N), ↓reduceIte, mul_zero]
    using (h.column_pair N (N + 1)).mul_left (b N)

/-- The lower mass in high modes equals the upper mass in low modes. -/
private theorem tridiagonalLowMass_tail {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    (∑' j, tridiagonalLowMass x N (j + (N + 1))) =
      ∑ j ∈ range (N + 1), tridiagonalHighMass x N j := by
  have H := (hasSum_tridiagonalLowMass h N).summable.sum_add_tsum_nat_add (N + 1)
  rw [(hasSum_tridiagonalLowMass h N).tsum_eq] at H
  have J := sum_congr (s₁ := range (N + 1)) rfl (fun j _ => tridiagonalMass_partition h N j)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at J
  linarith

/-- The finite trace discrepancy is the difference of the two eigenvalue-weighted crossing masses.
-/
private theorem tridiagonalTrace_difference {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    (∑ k ∈ range (N + 1), d k) - (∑ j ∈ range (N + 1), lam j) =
      (∑' j, lam (j + (N + 1)) * tridiagonalLowMass x N (j + (N + 1))) -
        ∑ j ∈ range (N + 1), lam j * tridiagonalHighMass x N j := by
  have hs := hasSum_tridiagonalLowEnergy h N
  have H := hs.summable.sum_add_tsum_nat_add (N + 1)
  rw [hs.tsum_eq] at H
  have J (j : ℕ) := congrArg (fun t : ℝ => lam j * t) (tridiagonalMass_partition h N j)
  simp only [mul_add, mul_one] at J
  have K := sum_congr (s₁ := range (N + 1)) rfl (fun j _ => J j)
  rw [sum_add_distrib] at K
  linarith

set_option maxHeartbeats 800000 in
/-- Ordering the eigenvalues makes the finite diagonal sum dominate the finite eigenvalue sum. -/
private theorem tridiagonalTrace_difference_nonneg {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) (N : ℕ) :
    0 ≤ (∑ k ∈ range (N + 1), d k) - (∑ j ∈ range (N + 1), lam j) := by
  rw [tridiagonalTrace_difference h N]
  apply sub_nonneg.mpr
  let U := tridiagonalHighMass x N
  let L (j : ℕ) := tridiagonalLowMass x N (j + (N + 1))
  change (∑ j ∈ range (N + 1), lam j * U j) ≤ ∑' j, lam (j + (N + 1)) * L j
  have h₁ : (∑ j ∈ range (N + 1), lam j * U j) ≤ lam N * ∑ j ∈ range (N + 1), U j := by
    rw [mul_sum]
    exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
      (h.eigenvalue_monotone (Nat.le_of_lt_succ (mem_range.mp hj)))
      (tridiagonalHighMass_nonneg x N j))
  have h₂ : lam N * (∑ j ∈ range (N + 1), U j) = ∑' j, lam N * L j := by
    rw [tsum_mul_left]
    exact congrArg (fun t => lam N * t) (tridiagonalLowMass_tail h N).symm
  have hL : Summable L :=
    (summable_nat_add_iff (N + 1)).mpr (hasSum_tridiagonalLowMass h N).summable
  have hT : Summable (fun j => lam (j + (N + 1)) * L j) :=
    (summable_nat_add_iff (N + 1)).mpr (hasSum_tridiagonalLowEnergy h N).summable
  have h₃ : (∑' j, lam N * L j) ≤ ∑' j, lam (j + (N + 1)) * L j :=
    (hL.mul_left (lam N)).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right
      (h.eigenvalue_monotone (show N ≤ j + (N + 1) by omega))
      (tridiagonalLowMass_nonneg x N (j + (N + 1)))) hT
  exact h₁.trans (h₂.le.trans h₃)

/-- A positive gap parameter splits the mixed product into two weighted squares. -/
private theorem two_mul_abs_mul_le_gap {g B a c : ℝ} (hg : 0 < g) :
    2 * B * (|a| * |c|) ≤ g * c ^ 2 + B ^ 2 / g * a ^ 2 := by
  apply (mul_le_mul_iff_right₀ hg).mp
  have he : g * (g * c ^ 2 + B ^ 2 / g * a ^ 2) = g ^ 2 * c ^ 2 + B ^ 2 * a ^ 2 := by
    field_simp [hg.ne']
  rw [he, ← sq_abs a, ← sq_abs c]
  nlinarith [sq_nonneg (g * |c| - B * |a|)]

/-- A bound on the coupling controls the negative flux by the tail mass and reciprocal gap. -/
private theorem sum_neg_tridiagonalFlux_le {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) {M g : ℝ} (hb : ∀ k, |b k| ≤ M)
    (N : ℕ) (hg : 0 < g) :
    -(2 * ∑ j ∈ range (N + 1), tridiagonalFlux b x N j) ≤
      g * (∑ j ∈ range (N + 1), tridiagonalHighMass x N j) + M ^ 2 / g := by
  let F := tridiagonalFlux b x N
  let U := tridiagonalHighMass x N
  have hbound (j : ℕ) : -(2 * F j) ≤ g * x j (N + 1) ^ 2 + M ^ 2 / g * x j N ^ 2 := by
    refine (neg_le_abs _).trans ?_
    have H := mul_le_mul_of_nonneg_right (hb N)
      (show 0 ≤ 2 * (|x j N| * |x j (N + 1)|) by positivity)
    have H' := two_mul_abs_mul_le_gap hg (B := M) (a := x j N) (c := x j (N + 1))
    simp only [F, tridiagonalFlux, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hb' := sum_le_sum (s := range (N + 1)) (fun j _ => hbound j)
  simp only [sum_neg_distrib, ← mul_sum, sum_add_distrib] at hb'
  have hu (j : ℕ) : x j (N + 1) ^ 2 ≤ U j := by
    have hs := (summable_nat_add_iff (N + 1)).mpr (h.row_norm j).summable
    simpa only [U, tridiagonalHighMass, Nat.add_assoc, zero_add] using
      hs.le_tsum 0 (fun k _ => sq_nonneg _)
  have hUb := sum_le_sum (s := range (N + 1)) (fun j _ => hu j)
  have hCb : (∑ j ∈ range (N + 1), x j N ^ 2) ≤ 1 := by
    have H := h.column_pair N N
    simp only [← sq, ↓reduceIte] at H
    exact (H.summable.sum_le_tsum _ (fun j _ => sq_nonneg _)).trans_eq H.tsum_eq
  have hcomb₁ := mul_le_mul_of_nonneg_left hUb hg.le
  have hcomb₂ := mul_le_mul_of_nonneg_left hCb (show 0 ≤ M ^ 2 / g by positivity)
  linarith

/-- A positive adjusted diagonal gap bounds the trace error by the squared coupling divided by
that gap. -/
private theorem tridiagonalTrace_difference_le {D d b lam : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (h : TridiagonalSpectralData D d b lam x) {C M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k, |d k - D k| ≤ C) (hb : ∀ k, |b k| ≤ M)
    (N : ℕ) (hg : 0 < D (N + 1) - D N - 2 * C - 4 * M) :
    (∑ k ∈ range (N + 1), d k) - (∑ j ∈ range (N + 1), lam j) ≤
      M ^ 2 / (D (N + 1) - D N - 2 * C - 4 * M) := by
  let L := tridiagonalLowMass x N
  let U := tridiagonalHighMass x N
  let F := tridiagonalFlux b x N
  let lo := D N + C + 2 * M
  let hi := D (N + 1) - C - 2 * M
  let g := D (N + 1) - D N - 2 * C - 4 * M
  let op (j : ℕ) := j + (N + 1)
  have he (j : ℕ) : lam j * L j ≤ lo * L j + F j := by
    have H := tridiagonal_energy_range_succ_upper hM hb (h.recurrence j) (N := N)
      (B := D N + C) (fun k hk => by
        have := (abs_le.mp (hd k)).2
        linarith [h.diagonal_monotone hk])
    dsimp only [L, F, lo, tridiagonalLowMass, tridiagonalFlux]
    simpa only [zero_mul, sub_zero, sub_le_iff_le_add] using H
  have he' (j : ℕ) : hi * U j + F j ≤ lam j * U j := by
    have H := tridiagonal_energy_tail_lower hM hb (h.recurrence j) (h.row_norm j).summable
      (N := N) (A := D (N + 1) - C) (fun k hk => by
        have := (abs_le.mp (hd k)).1
        linarith [h.diagonal_monotone (Nat.succ_le_of_lt hk)])
    dsimp only [lo, hi, U, F, tridiagonalHighMass, tridiagonalFlux]
    exact (le_sub_iff_add_le).mp H
  have hL := (summable_nat_add_iff (N + 1)).mpr (hasSum_tridiagonalLowMass h N).summable
  have hF := (summable_nat_add_iff (N + 1)).mpr (hasSum_tridiagonalFlux h N).summable
  have hE := (summable_nat_add_iff (N + 1)).mpr (hasSum_tridiagonalLowEnergy h N).summable
  change Summable (fun j => L (op j)) at hL
  change Summable (fun j => F (op j)) at hF
  change Summable (fun j => lam (op j) * L (op j)) at hE
  have htail := hE.tsum_le_tsum (fun j => he (op j)) ((hL.mul_left lo).add hF)
  rw [(hL.mul_left lo).tsum_add hF, tsum_mul_left, tridiagonalLowMass_tail h N] at htail
  have hlow := sum_le_sum (s := range (N + 1)) (fun j _ => he' j)
  rw [sum_add_distrib, ← mul_sum] at hlow
  have hflux := (hasSum_tridiagonalFlux h N).summable.sum_add_tsum_nat_add (N + 1)
  rw [(hasSum_tridiagonalFlux h N).tsum_eq] at hflux
  have hb' := sum_neg_tridiagonalFlux_le h hb N hg
  change -(2 * ∑ j ∈ range (N + 1), F j) ≤ g * (∑ j ∈ range (N + 1), U j) + M ^ 2 / g at hb'
  rw [tridiagonalTrace_difference h N]
  change ((∑' j, lam (op j) * L (op j)) - ∑ j ∈ range (N + 1), lam j * U j) ≤ M ^ 2 / g
  have hg' : g = hi - lo := by dsimp only [g, hi, lo]; ring
  change (∑ j ∈ range (N + 1), F j) + (∑' j, F (op j)) = 0 at hflux
  change (∑' j, lam (op j) * L (op j)) ≤
    lo * (∑ j ∈ range (N + 1), U j) + ∑' j, F (op j) at htail
  rw [hg'] at hb' ⊢
  linarith

end DLMF.Mathieu
