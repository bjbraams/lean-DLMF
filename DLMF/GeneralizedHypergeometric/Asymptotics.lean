/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialEquations
public import DLMF.GeneralizedHypergeometric.AsymptoticResidues
public import DLMF.GeneralizedHypergeometric.AsymptoticData
public import DLMF.GeneralizedHypergeometric.PartialLargeParameter
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Convergence

/-!
# Asymptotic expansions of `ₚF_q` (DLMF §16.11)

Large-argument and large-parameter expansions on explicit logarithm sheets. The algebraic
series and its Barnes residues are available from
`DLMF.GeneralizedHypergeometric.AsymptoticResidues`.
The partial large-parameter expansion is in
`DLMF.GeneralizedHypergeometric.PartialLargeParameter`.
The formal exponential series and the asymptotic scales are in
`DLMF.GeneralizedHypergeometric.AsymptoticData`.
-/

public section

open Complex Filter Set Finset
open scoped Topology Real

namespace DLMF.Hypergeometric

/-- All orders of the equal-order expansion, with the full phase convention and resonant residues.
-/
@[dlmf 16.11.E7]
theorem generalizedHypergeometric_equal_order_asymptotic {q : ℕ} (a b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
        (hb : LowerParametersRegular (parametersOfFin b))
    (N : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Asymptotics.IsBigO (generalizedInfinityLogHalf ε)
      (fun w => gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) (Complex.exp w) -
        generalizedHTruncLog a b (w - ε * Real.pi *
            I) N - ∑ k ∈ range N, generalizedETermLog a b w k)
      (fun w => generalizedHScaleLog a (w - ε * Real.pi * I) N + ‖generalizedEScaleLog a b w
          N‖) := by
  sorry

/-- All orders with p=q−1, both shifted E branches, and the full algebraic residue series. -/
@[dlmf 16.11.E8]
theorem generalizedHypergeometric_one_lower_asymptotic {p : ℕ} (a : Fin p → ℂ) (b : Fin (p + 1) → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
        (hb : LowerParametersRegular (parametersOfFin b)) (N : ℕ) :
    Asymptotics.IsBigO (DLMF.Core.logSector Real.pi)
      (fun w => gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) (-Complex.exp w) -
            generalizedHTruncLog a b w N -
        ∑ k ∈ range N, (generalizedETermLog a b (w - Real.pi * I) k + generalizedETermLog a b (w +
            Real.pi * I) k))
      (fun w => generalizedHScaleLog a w N + ‖generalizedEScaleLog a b (w - Real.pi * I) N‖ +
        ‖generalizedEScaleLog a b (w + Real.pi * I) N‖) := by
  sorry

/-- All orders with p≤q−2 on the full principal sector, with both E branch contributions. -/
@[dlmf 16.11.E9]
theorem generalizedHypergeometric_fewer_upper_asymptotic {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hpq : p + 2 ≤ q)
    (ha : LowerParametersRegular (parametersOfFin a))
        (hb : LowerParametersRegular (parametersOfFin b)) (N : ℕ) :
    Asymptotics.IsBigO (DLMF.Core.logSector Real.pi)
      (fun w => gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) (-Complex.exp w) -
        ∑ k ∈ range N, (generalizedETermLog a b (w - Real.pi * I) k + generalizedETermLog a b (w +
            Real.pi * I) k))
      (fun w => ‖generalizedEScaleLog a b (w - Real.pi * I) N‖ +
        ‖generalizedEScaleLog a b (w + Real.pi * I) N‖) := by
  sorry

/-- The comparison product `∏_{k<n} (r/2+k)` dominates `(r/2)^n`. -/
private lemma pow_le_prod_half_add {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r / 2) ^ n ≤ ∏ k ∈ range n, (r / 2 + k) := by
  calc (r / 2) ^ n = ∏ _k ∈ range n, (r / 2) := by rw [prod_const, card_range]
    _ ≤ _ := by
      gcongr with k hk
      linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Upper bound for a rising factorial at a large real shift. -/
private lemma norm_pochhammer_add_le {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖pochhammer (x + r) n‖ ≤ 4 ^ n * ∏ k ∈ range n, (r / 2 + k) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, norm_mul, prod_range_succ, pow_succ]
    have h1 : ‖x + r + n‖ ≤ 4 * (r / 2 + n) := by
      refine (norm_add₃_le).trans ?_
      rw [Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hr.le]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    calc ‖pochhammer (x + r) n‖ * ‖x + r + n‖ ≤ (4 ^ n * ∏ k ∈ range n, (r / 2 + k)) *
           (4 * (r / 2 + n)) :=
          mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Lower bound for a rising factorial at a large real shift. -/
private lemma prod_le_norm_pochhammer_add {y : ℂ} {r : ℝ} (hr : 0 < r) (hy : ‖y‖ ≤ r / 2) (n : ℕ) :
    ∏ k ∈ range n, (r / 2 + k) ≤ ‖pochhammer (y + r) n‖ := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [pochhammer_succ, norm_mul, prod_range_succ]
    have h1 : r / 2 + n ≤ ‖y + r + n‖ := by
      have : ‖((r : ℂ) + n)‖ = r + n := by
        rw [show ((r : ℂ) + n) = ((r + n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have h2 := norm_sub_norm_le ((r : ℂ) + n) (-y)
      rw [sub_neg_eq_add, norm_neg, this] at h2
      rw [show y + r + n = (r : ℂ) + n + y by ring]
      linarith
    exact mul_le_mul ih h1 (by positivity) (norm_nonneg _)

/-- Upper bound for a shifted multiset rising-factorial product. -/
private lemma norm_pochhammerProduct_shiftParameters_le {r : ℝ} (hr : 0 < r) (c : Multiset ℂ)
    (hc : ∀ x ∈ c, ‖x‖ ≤ r)
    (n : ℕ) : ‖pochhammerProduct (shiftParameters c r) n‖ ≤
        (4 ^ n * ∏ k ∈ range n, (r / 2 + k)) ^ c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [pochhammerProduct, shiftParameters]
  | @cons x c ih =>
    simp only [pochhammerProduct, shiftParameters, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons,
      pow_succ] at ih ⊢
    rw [norm_mul, mul_comm _ (4 ^ n * _)]
    exact mul_le_mul (norm_pochhammer_add_le hr (hc x (Multiset.mem_cons_self x c)) n)
      (ih fun y hy => hc y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) (by positivity)

/-- Lower bound for a shifted multiset rising-factorial product. -/
private lemma le_norm_pochhammerProduct_shiftParameters {r : ℝ} (hr : 0 < r) (c : Multiset ℂ)
    (hc : ∀ x ∈ c, ‖x‖ ≤ r / 2)
    (n : ℕ) : (∏ k ∈ range n, (r / 2 + k)) ^ c.card ≤
        ‖pochhammerProduct (shiftParameters c r) n‖ := by
  induction c using Multiset.induction_on with
  | empty => simp [pochhammerProduct, shiftParameters]
  | @cons x c ih =>
    simp only [pochhammerProduct, shiftParameters, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons,
      pow_succ] at ih ⊢
    rw [norm_mul, mul_comm _ (∏ k ∈ range n, (r / 2 + k))]
    exact mul_le_mul (prod_le_norm_pochhammer_add hr (hc x (Multiset.mem_cons_self x c)) n)
      (ih fun y hy => hc y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)

/-- Uniform coefficient bound for large common real shifts, p≤q. -/
private lemma norm_generalizedHypergeometricCoeff_shiftParameters_le {r : ℝ} (hr : 0 < r)
    (a b : Multiset ℂ)
    (hab : a.card ≤ b.card)
    (ha : ∀ x ∈ a, ‖x‖ ≤ r) (hb : ∀ x ∈ b, ‖x‖ ≤ r / 2) (n : ℕ) :
    ‖generalizedHypergeometricCoeff (shiftParameters a r) (shiftParameters b r) n‖ ≤
      (4 ^ a.card * (2 / r) ^ (b.card - a.card)) ^ n / n.factorial := by
  set P := ∏ k ∈ range n, (r / 2 + k) with hP
  have hP0 : 0 < P := prod_pos fun k _ => by positivity
  have hPge := pow_le_prod_half_add hr n
  have h1 := norm_pochhammerProduct_shiftParameters_le hr a ha n
  have h2 := le_norm_pochhammerProduct_shiftParameters hr b hb n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  unfold generalizedHypergeometricCoeff
  rw [norm_div, norm_mul, Complex.norm_natCast]
  have hB : 0 < ‖pochhammerProduct (shiftParameters b r) n‖ := lt_of_lt_of_le (by positivity) h2
  rw [div_le_div_iff₀ (by positivity) hf]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hf.le
  have hsplit : P ^ b.card = P ^ (b.card - a.card) * P ^ a.card := by
    rw [← pow_add]; congr 1; omega
  have e : ((2 / r) ^ (b.card - a.card)) ^ n * ((r / 2) ^ n) ^ (b.card - a.card) = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm (b.card - a.card) n, ← mul_pow, div_mul_div_comm,
      mul_comm 2 r, div_self (by positivity), one_pow]
  calc ‖pochhammerProduct (shiftParameters a r) n‖ ≤ (4 ^ n * P) ^ a.card := h1
    _ = (4 ^ a.card) ^ n * P ^ a.card := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a.card n]
    _ = (4 ^ a.card) ^ n * ((2 / r) ^ (b.card - a.card)) ^ n *
          (((r / 2) ^ n) ^ (b.card - a.card) * P ^ a.card) := by
        rw [show (4 ^ a.card : ℝ) ^ n * ((2 / r) ^ (b.card - a.card)) ^ n *
          (((r / 2) ^ n) ^ (b.card - a.card) * P ^ a.card) = (4 ^ a.card) ^ n *
          (((2 / r) ^ (b.card - a.card)) ^ n * ((r / 2) ^ n) ^ (b.card - a.card)) * P ^ a.card
          by ring, e, mul_one]
    _ ≤ (4 ^ a.card) ^ n * ((2 / r) ^ (b.card - a.card)) ^ n *
          (P ^ (b.card - a.card) * P ^ a.card) := by gcongr
    _ ≤ (4 ^ a.card * (2 / r) ^ (b.card - a.card)) ^ n *
        ‖pochhammerProduct (shiftParameters b r) n‖ := by
        rw [← hsplit, mul_pow]; gcongr

/-- Every full large-parameter shift for p<q, without unnecessary exclusions on the unshifted
constants. -/
@[dlmf 16.11.E11]
theorem generalizedHypergeometric_all_large_parameter_asymptotic {p q : ℕ} (a : Fin p → ℂ)
    (b : Fin q → ℂ) (hpq : p < q)
    (z : ℂ) (m : ℕ) :
    Asymptotics.IsBigO atTop
      (fun r : ℝ => generalizedHypergeometric (shiftParameters (parametersOfFin a) r)
          (shiftParameters (parametersOfFin b) r) z -
        ∑ n ∈ range m, generalizedHypergeometricCoeff (shiftParameters (parametersOfFin a) r)
            (shiftParameters (parametersOfFin b) r) n * z ^ n)
      (fun r : ℝ => 1 / r ^ ((q - p) * m)) := by
  have hca : (parametersOfFin a).card = p := by simp [parametersOfFin]
  have hcb : (parametersOfFin b).card = q := by simp [parametersOfFin]
  set R0 : ℝ := 2 * (∑ i, ‖a i‖ + ∑ j, ‖b j‖) + 1 with hR0
  set K : ℝ := 4 ^ p * 2 ^ (q - p) * ‖z‖ with hK
  set S : ℝ := ∑' n : ℕ, K ^ n / n.factorial with hS
  have hK0 : 0 ≤ K := by positivity
  refine Asymptotics.IsBigO.of_bound (K ^ m * S) ?_
  filter_upwards [eventually_ge_atTop R0] with r hr
  have hsa : 0 ≤ ∑ i, ‖a i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsb : 0 ≤ ∑ j, ‖b j‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have ha : ∀ x ∈ parametersOfFin a, ‖x‖ ≤ r := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [parametersOfFin] using hx)
    have := single_le_sum (f := fun i => ‖a i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    linarith
  have hb : ∀ x ∈ parametersOfFin b, ‖x‖ ≤ r / 2 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [parametersOfFin] using hx)
    have := single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
    linarith
  have hreg : LowerParametersRegular (shiftParameters (parametersOfFin b) r) := by
    intro x hx n hxn
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have h1 := congrArg Complex.re hxn
    simp only [add_re, ofReal_re, neg_re, natCast_re] at h1
    have h2 := (abs_re_le_norm y).trans (hb y hy)
    have h3 := neg_abs_le y.re
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsum := generalizedHypergeometric_hasSum_entire (a := shiftParameters (parametersOfFin a) r)
      (b := shiftParameters (parametersOfFin b) r)
    (by simp [shiftParameters, hca, hcb]; omega) hreg z
  set c := fun n => generalizedHypergeometricCoeff (shiftParameters (parametersOfFin a) r)
      (shiftParameters (parametersOfFin b) r) n * z ^ n
    with hc
  have hrem : generalizedHypergeometric (shiftParameters (parametersOfFin a) r)
      (shiftParameters (parametersOfFin b) r) z -
      ∑ n ∈ range m, c n = ∑' n, c (n + m) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add m]; ring
  rw [hrem]
  set t : ℝ := (1 / r) ^ (q - p) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hr0]; exact hr1)
  have hbound : ∀ n, ‖c (n + m)‖ ≤ (K * t) ^ m * (K ^ n / n.factorial) := by
    intro n
    have hco := norm_generalizedHypergeometricCoeff_shiftParameters_le hr0 (parametersOfFin a)
        (parametersOfFin b) (by omega) ha hb (n + m)
    rw [hca, hcb] at hco
    simp only [hc, norm_mul, norm_pow]
    have hKt : 4 ^ p * (2 / r) ^ (q - p) * ‖z‖ = K * t := by
      rw [hK, ht, div_eq_mul_one_div 2 r, mul_pow]; ring
    calc ‖generalizedHypergeometricCoeff (shiftParameters (parametersOfFin a) r)
           (shiftParameters (parametersOfFin b) r) (n + m)‖ * ‖z‖ ^ (n + m)
        ≤ (4 ^ p * (2 / r) ^ (q - p)) ^ (n + m) / (n + m).factorial * ‖z‖ ^ (n + m) := by gcongr
      _ = (K * t) ^ (n + m) / (n + m).factorial := by rw [← hKt, mul_pow _ ‖z‖]; ring
      _ ≤ (K * t) ^ (n + m) / n.factorial := by
          gcongr
          omega
      _ = (K * t) ^ m * ((K * t) ^ n / n.factorial) := by rw [pow_add]; ring
      _ ≤ (K * t) ^ m * (K ^ n / n.factorial) := by
          gcongr
          calc K * t ≤ K * 1 := by gcongr
            _ = K := mul_one K
  have hS' := ((Real.summable_pow_div_factorial K).hasSum).mul_left ((K * t) ^ m)
  have hle := tsum_of_norm_bounded hS' hbound
  rw [← hS] at hle
  have hnorm : ‖(1 : ℝ) / r ^ ((q - p) * m)‖ = t ^ m := by
    rw [Real.norm_of_nonneg (by positivity), ht, ← pow_mul, one_div_pow]
  rw [hnorm]
  calc ‖∑' n, c (n + m)‖ ≤ (K * t) ^ m * S := hle
    _ = K ^ m * S * t ^ m := by rw [mul_pow]; ring

end DLMF.Hypergeometric
