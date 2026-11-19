/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Analytic.Constructions

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal forced Airy expansions with removable coefficient quotients

The zero values of the `A` coefficients are fixed by divisibility of each `G`
numerator, not by arbitrary integration constants. This is a formal construction;
no convergence of the parameter series or uniform remainder theorem is asserted.
Source: Olver, *Asymptotics and Special Functions*, Chapter 11,
§12, (12.01)–(12.06), pp. 429–431.
-/

@[expose] public noncomputable section

open Set Finset Complex Filter
open scoped Topology

namespace ODE

/-- Analytic forced Airy coefficients. Multiplication by `z` records every
removable quotient, including its divisibility condition at zero.
Olver, Chapter 11, (12.03)–(12.06), pp. 430–431. -/
def IsForcedTurningPointCoefficientSequence (ψ ω : ℂ → ℂ)
    (A B G : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ ψ D ∧ AnalyticOnNhd ℂ ω D ∧
    (∀ n, AnalyticOnNhd ℂ (A n) D ∧ AnalyticOnNhd ℂ (B n) D ∧
      AnalyticOnNhd ℂ (G n) D) ∧
    (∀ z ∈ D, A 0 z = ω 0) ∧
    (∀ n z, z ∈ D →
      2 * z * deriv (B n) z + B n z = ψ z * A n z - deriv (deriv (A n)) z) ∧
    (∀ n z, z ∈ D →
      2 * deriv (A (n + 1)) z = ψ z * B n z - deriv (deriv (B n)) z) ∧
    (∀ z ∈ D, z * G 0 z = A 0 z - ω z) ∧
    ∀ n z, z ∈ D → z * G (n + 1) z =
      A (n + 1) z + 2 * deriv (B n) z + deriv (deriv (G n)) z - ψ z * G n z

/-- The analytic and differential conditions defining forced Airy coefficients. -/
theorem isForcedTurningPointCoefficientSequence_iff (ψ ω : ℂ → ℂ)
    (A B G : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsForcedTurningPointCoefficientSequence ψ ω A B G D ↔
      AnalyticOnNhd ℂ ψ D ∧ AnalyticOnNhd ℂ ω D ∧
        (∀ n, AnalyticOnNhd ℂ (A n) D ∧ AnalyticOnNhd ℂ (B n) D ∧
          AnalyticOnNhd ℂ (G n) D) ∧ (∀ z ∈ D, A 0 z = ω 0) ∧
        (∀ n z, z ∈ D →
          2 * z * deriv (B n) z + B n z = ψ z * A n z - deriv (deriv (A n)) z) ∧
        (∀ n z, z ∈ D →
          2 * deriv (A (n + 1)) z = ψ z * B n z - deriv (deriv (B n)) z) ∧
        (∀ z ∈ D, z * G 0 z = A 0 z - ω z) ∧
        ∀ n z, z ∈ D → z * G (n + 1) z =
          A (n + 1) z + 2 * deriv (B n) z + deriv (deriv (G n)) z - ψ z * G n z := Iff.rfl

/-- Divisibility determines the integration constant of the next `A`.
Olver, Chapter 11, §12, p. 431. -/
theorem IsForcedTurningPointCoefficientSequence.A_succ_zero
    {ψ ω : ℂ → ℂ} {A B G : ℕ → ℂ → ℂ} {D : Set ℂ}
    (h : IsForcedTurningPointCoefficientSequence ψ ω A B G D) (hzero : 0 ∈ D) (n : ℕ) :
    A (n + 1) 0 = -2 * deriv (B n) 0 - deriv (deriv (G n)) 0 + ψ 0 * G n 0 := by
  have heq := h.2.2.2.2.2.2.2 n 0 hzero
  simp only [zero_mul] at heq
  linear_combination -heq

/-- All quotients extend analytically, and the normalized coefficient sequences
exist throughout a simply connected domain containing zero. The first removable
quotient is the negative divided difference of `omega`.
Olver, Chapter 11, §12, pp. 430–431. -/
theorem exists_forcedTurningPointCoefficientSequence {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {ψ ω : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (hω : AnalyticOnNhd ℂ ω D) :
    ∃ A B G : ℕ → ℂ → ℂ, IsForcedTurningPointCoefficientSequence ψ ω A B G D ∧
      ∀ z ∈ D, G 0 z = -dslope ω 0 z := by
  sorry

/-- The actual finite forced Airy sum, using any normalized particular solution
`Wi''-z*Wi=1`. Olver, Chapter 11, (12.02), p. 430. -/
def forcedTurningPointPartialSum (A B G : ℕ → ℂ → ℂ) (Wi : ℂ → ℂ)
    (u v : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  v / u ^ 2 * turningPointPartialSum A B Wi u v n z +
    ∑ s ∈ range n, G s z / u ^ (2 * s + 2)

/-- The defining compound particular sum. -/
theorem forcedTurningPointPartialSum_def (A B G : ℕ → ℂ → ℂ) (Wi : ℂ → ℂ)
    (u v : ℂ) (n : ℕ) (z : ℂ) : forcedTurningPointPartialSum A B G Wi u v n z =
    v / u ^ 2 * turningPointPartialSum A B Wi u v n z +
      ∑ s ∈ range n, G s z / u ^ (2 * s + 2) := rfl

/-- Its exact residual is supported at the next formal order, including both
forcing contributions from the normalized particular Airy function.
Olver, Chapter 11, §12, pp. 430–431. -/
theorem forcedTurningPointPartialSum_residual {D : Set ℂ} (hD : IsOpen D)
    {ψ ω : ℂ → ℂ} {A B G : ℕ → ℂ → ℂ}
    (hseq : IsForcedTurningPointCoefficientSequence ψ ω A B G D)
    {Wi : ℂ → ℂ} (hWi : AnalyticOnNhd ℂ Wi univ)
    (hforced : ∀ z, deriv (deriv Wi) z - z * Wi z = 1)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ^ 3 = u ^ 2) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    deriv (deriv (forcedTurningPointPartialSum A B G Wi u v n)) z -
      (u ^ 2 * z + ψ z) * forcedTurningPointPartialSum A B G Wi u v n z - ω z =
        (z * G n z - v / u ^ 2 * Wi (v * z) *
          (2 * z * deriv (B n) z + B n z)) / u ^ (2 * n) := by
  have hWiode (w : ℂ) : deriv (deriv Wi) w = w * Wi w + 1 := by
    linear_combination hforced w
  have hjets : let F := fun t : ℂ => Wi (v * t)
    let G := fun t : ℂ => v / u ^ 2 * deriv Wi (v * t)
    ∀ a b : ℂ → ℂ, ContDiffAt ℂ 2 a z → ContDiffAt ℂ 2 b z → ∀ ψ : ℂ,
      deriv (deriv (fun t => F t * a t + G t * b t)) z -
        (u ^ 2 * z + ψ) * (F z * a z + G z * b z) =
      F z * (deriv (deriv a) z + 2 * z * deriv b z + b z - ψ * a z) +
        G z * (deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ * b z) +
      v ^ 2 * a z + 2 * v ^ 2 / u ^ 2 * deriv b z := by
    intro F G
    have hξd (t : ℂ) : HasDerivAt (fun t : ℂ => v * t) v t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul v
    have hWitop : ContDiff ℂ (⊤ : ℕ∞) Wi := contDiffOn_univ.mp
      (fun t _ => (hWi t (mem_univ t)).contDiffAt.contDiffWithinAt)
    have hWidtop : ContDiff ℂ (⊤ : ℕ∞) (deriv Wi) := contDiffOn_univ.mp
      (fun t _ => (hWi.deriv t (mem_univ t)).contDiffAt.contDiffWithinAt)
    have hFtop : ContDiff ℂ (⊤ : ℕ∞) F :=
      (hWitop.restrict_scalars ℂ).comp (contDiff_const.mul contDiff_id)
    have hGtop : ContDiff ℂ (⊤ : ℕ∞) G :=
      contDiff_const.mul ((hWidtop.restrict_scalars ℂ).comp (contDiff_const.mul contDiff_id))
    have hFWi (t : ℂ) : HasDerivAt F (v * deriv Wi (v * t)) t := by
      simpa only [Function.comp_def, mul_comm] using
        ((hWi (v * t) (mem_univ _)).differentiableAt.hasDerivAt.comp t (hξd t))
    have hFd (t : ℂ) : HasDerivAt F (u ^ 2 * G t) t := by
      apply (hFWi t).congr_deriv
      dsimp only [G]
      field_simp [hu]
    have hGd (t : ℂ) : HasDerivAt G (t * F t + v ^ 2 / u ^ 2) t := by
      have hd' : HasDerivAt (fun t : ℂ => deriv Wi (v * t))
          (v * deriv (deriv Wi) (v * t)) t := by
        simpa only [Function.comp_def, mul_comm] using
          ((hWi.deriv (v * t) (mem_univ _)).differentiableAt.hasDerivAt.comp t (hξd t))
      apply (hd'.const_mul (v / u ^ 2)).congr_deriv
      dsimp only [F]
      rw [hWiode]
      field_simp [hu]
      linear_combination hv * (t * Wi (v * t))
    have hFderiv : deriv F = fun t => u ^ 2 * G t := funext fun t => (hFd t).deriv
    have hGderiv : deriv G = fun t => t * F t + v ^ 2 / u ^ 2 :=
      funext fun t => (hGd t).deriv
    have hFsecond (t : ℂ) : deriv (deriv F) t = u ^ 2 * t * F t + v ^ 2 := by
      rw [hFderiv]
      have hd := ((hGd t).const_mul (u ^ 2)).deriv
      rw [hd]
      field_simp [hu]
    have hGsecond (t : ℂ) : deriv (deriv G) t = F t +
        u ^ 2 * t * G t := by
      rw [hGderiv]
      simpa only [Pi.mul_def, id_eq, one_mul, mul_assoc, mul_left_comm] using
        (((hasDerivAt_id t).mul (hFd t)).add_const (v ^ 2 / u ^ 2)).deriv
    intro a b ha hb ψ
    have hF2 : ContDiffAt ℂ 2 F z := hFtop.contDiffAt.of_le (by simp)
    have hG2 : ContDiffAt ℂ 2 G z := hGtop.contDiffAt.of_le (by simp)
    have hsum := iteratedDeriv_fun_add (n := 2) (hF2.mul ha) (hG2.mul hb)
    have hFA := iteratedDeriv_fun_mul (n := 2) hF2 ha
    have hGB := iteratedDeriv_fun_mul (n := 2) hG2 hb
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ] at hsum hFA hGB
    rw [hsum, hFA, hGB, hFsecond, hGsecond, hFderiv, hGderiv]
    ring

  have hsums : let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
    let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
    ContDiffAt ℂ 2 a z ∧ ContDiffAt ℂ 2 b z ∧
      (deriv (deriv a) z + 2 * z * deriv b z + b z - ψ z * a z =
        -(B n z + 2 * z * deriv (B n) z) / u ^ (2 * n)) ∧
      deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z = 0 := by
    intro a b
    have hA (s : ℕ) : ContDiffAt ℂ 2 (A s) z :=
      ((hseq.2.2.1 s).1 z hz).contDiffAt
    have hB (s : ℕ) : ContDiffAt ℂ 2 (B s) z :=
      ((hseq.2.2.1 s).2.1 z hz).contDiffAt
    have ha : ContDiffAt ℂ 2 a z := ContDiffAt.sum fun s _ => (hA s).div_const _
    have hb : ContDiffAt ℂ 2 b z := ContDiffAt.sum fun s _ => (hB s).div_const _
    have hsum (Y : ℕ → ℂ → ℂ) (hY : ∀ s, ContDiffAt ℂ 2 (Y s) z)
        (r k : ℕ) (hk : k ≤ 2) :
        iteratedDeriv k (fun z => ∑ s ∈ Finset.range r, Y s z / u ^ (2 * s)) z =
          ∑ s ∈ Finset.range r, iteratedDeriv k (Y s) z / u ^ (2 * s) := by
      rw [iteratedDeriv_fun_sum (fun s _ => ((hY s).of_le (by exact_mod_cast hk)).div_const _)]
      simp only [iteratedDeriv_div_const]
    have ha1 : deriv a z = ∑ s ∈ Finset.range (n + 1), deriv (A s) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_one] using hsum A hA (n + 1) 1 (by omega)
    have ha2 : deriv (deriv a) z =
        ∑ s ∈ Finset.range (n + 1), deriv (deriv (A s)) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum A hA (n + 1) 2 le_rfl
    have hb1 : deriv b z = ∑ s ∈ Finset.range n, deriv (B s) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_one] using hsum B hB n 1 (by omega)
    have hb2 : deriv (deriv b) z =
        ∑ s ∈ Finset.range n, deriv (deriv (B s)) z / u ^ (2 * s) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum B hB n 2 le_rfl
    let H := fun s => B s z + 2 * z * deriv (B s) z
    let K := fun s => 2 * deriv (A (s + 1)) z
    have hAc (s : ℕ) : deriv (deriv (A s)) z - ψ z * A s z = -H s := by
      dsimp only [H]
      linear_combination hseq.2.2.2.2.1 s z hz
    have hBc (s : ℕ) : deriv (deriv (B s)) z - ψ z * B s z = -K s := by
      dsimp only [K]
      linear_combination hseq.2.2.2.2.2.1 s z hz
    have hAr : deriv (deriv a) z - ψ z * a z =
        -(∑ s ∈ Finset.range (n + 1), H s / u ^ (2 * s)) := by
      rw [ha2]
      dsimp only [a]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      calc
        deriv (deriv (A s)) z / u ^ (2 * s) - ψ z * (A s z / u ^ (2 * s)) =
            (deriv (deriv (A s)) z - ψ z * A s z) / u ^ (2 * s) := by ring
        _ = -(H s / u ^ (2 * s)) := by rw [hAc]; ring
    have hBr : 2 * z * deriv b z + b z =
        ∑ s ∈ Finset.range n, H s / u ^ (2 * s) := by
      rw [hb1]
      dsimp only [b]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [H]
      ring
    have hBs : deriv (deriv b) z - ψ z * b z =
        -(∑ s ∈ Finset.range n, K s / u ^ (2 * s)) := by
      rw [hb2]
      dsimp only [b]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      calc
        deriv (deriv (B s)) z / u ^ (2 * s) - ψ z * (B s z / u ^ (2 * s)) =
            (deriv (deriv (B s)) z - ψ z * B s z) / u ^ (2 * s) := by ring
        _ = -(K s / u ^ (2 * s)) := by rw [hBc]; ring
    have ha0 : deriv (A 0) z = 0 := by
      have he : A 0 =ᶠ[𝓝 z] fun _ => ω 0 :=
        eventually_of_mem (hD.mem_nhds hz) fun w hw => hseq.2.2.2.1 w hw
      rw [he.deriv_eq, deriv_const]
    have hAs : 2 * u ^ 2 * deriv a z = ∑ s ∈ Finset.range n, K s / u ^ (2 * s) := by
      rw [ha1, Finset.sum_range_succ']
      norm_num only [ha0, zero_div, add_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [K]
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
      field_simp [hu]
    refine ⟨ha, hb, ?_, ?_⟩
    · calc
        deriv (deriv a) z + 2 * z * deriv b z + b z - ψ z * a z =
            (deriv (deriv a) z - ψ z * a z) + (2 * z * deriv b z + b z) := by
          ring
        _ = -(H n / u ^ (2 * n)) := by rw [hAr, hBr, Finset.sum_range_succ]; ring
        _ = -(B n z + 2 * z * deriv (B n) z) / u ^ (2 * n) := by
          dsimp only [H]
          ring
    · calc
        deriv (deriv b) z + 2 * u ^ 2 * deriv a z - ψ z * b z =
            (deriv (deriv b) z - ψ z * b z) + 2 * u ^ 2 * deriv a z := by ring
        _ = 0 := by rw [hBs, hAs]; ring

  let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  obtain ⟨ha, hb, hRa, hRb⟩ := hsums
  have hp := hjets a b ha hb (ψ z)
  have hWres : deriv (deriv (turningPointPartialSum A B Wi u v n)) z -
      (u ^ 2 * z + ψ z) * turningPointPartialSum A B Wi u v n z =
      -Wi (v * z) * (B n z + 2 * z * deriv (B n) z) / u ^ (2 * n) +
        v ^ 2 * a z + 2 * v ^ 2 / u ^ 2 * deriv b z := by
    rw [hRa, hRb] at hp
    convert hp using 1
    · rfl
    · ring
  let S := fun w => ∑ s ∈ range n, G s w / u ^ (2 * s + 2)
  have hG (s : ℕ) : ContDiffAt ℂ 2 (G s) z :=
    ((hseq.2.2.1 s).2.2 z hz).contDiffAt
  have hS : ContDiffAt ℂ 2 S z := ContDiffAt.sum fun s _ => (hG s).div_const _
  have hSsecond : deriv (deriv S) z =
      ∑ s ∈ range n, deriv (deriv (G s)) z / u ^ (2 * s + 2) := by
    have hd := iteratedDeriv_fun_sum (n := 2) (I := range n)
      (f := fun s w => G s w / u ^ (2 * s + 2)) (x := z)
      (fun s _ => (hG s).div_const _)
    simpa only [iteratedDeriv_div_const, iteratedDeriv_succ, iteratedDeriv_zero] using hd
  have hSψ : deriv (deriv S) z - ψ z * S z =
      ∑ s ∈ range n, (z * G (s + 1) z - A (s + 1) z - 2 * deriv (B s) z) /
        u ^ (2 * s + 2) := by
    rw [hSsecond]
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have he := hseq.2.2.2.2.2.2.2 s z hz
    calc
      _ = (deriv (deriv (G s)) z - ψ z * G s z) / u ^ (2 * s + 2) := by ring
      _ = _ := by congr 1; linear_combination -he
  have hAzero : A 0 z = ω 0 := hseq.2.2.2.1 z hz
  have hGzero : z * G 0 z = ω 0 - ω z := by
    rw [← hAzero]
    exact hseq.2.2.2.2.2.2.1 z hz
  have hAsum : (∑ s ∈ range n, A (s + 1) z / u ^ (2 * s + 2)) = a z - ω 0 := by
    dsimp only [a]
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, div_one, hAzero]
    simp_rw [show ∀ s : ℕ, 2 * (s + 1) = 2 * s + 2 by omega]
    ring
  have hBsum : (∑ s ∈ range n, 2 * deriv (B s) z / u ^ (2 * s + 2)) =
      2 / u ^ 2 * deriv b z := by
    have hB (s : ℕ) : ContDiffAt ℂ 2 (B s) z := ((hseq.2.2.1 s).2.1 z hz).contDiffAt
    have hbd := deriv_fun_sum (u := range n)
      (fun s _ => ((hB s).differentiableAt (by norm_num)).div_const (u ^ (2 * s)))
    have hb' : deriv b z = ∑ s ∈ range n, deriv (B s) z / u ^ (2 * s) := by
      simpa only [deriv_div_const] using hbd
    rw [hb', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [pow_add]
    ring
  have hZsum (r : ℕ) :
      (∑ s ∈ range r, z * G (s + 1) z / u ^ (2 * s + 2)) -
        u ^ 2 * z * (∑ s ∈ range r, G s z / u ^ (2 * s + 2)) =
      z * G r z / u ^ (2 * r) - z * G 0 z := by
    induction r with
    | zero => simp only [Finset.sum_range_zero, mul_zero, sub_self,
        pow_zero, div_one]
    | succ r hr =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      calc
        _ = ((∑ s ∈ range r, z * G (s + 1) z / u ^ (2 * s + 2)) -
            u ^ 2 * z * (∑ s ∈ range r, G s z / u ^ (2 * s + 2))) +
          z * G (r + 1) z / u ^ (2 * r + 2) -
            u ^ 2 * z * (G r z / u ^ (2 * r + 2)) := by ring
        _ = _ := by
          rw [hr, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
          field_simp [hu]
          ring
  have hSres : deriv (deriv S) z - (u ^ 2 * z + ψ z) * S z =
      z * G n z / u ^ (2 * n) - a z + ω z - 2 / u ^ 2 * deriv b z := by
    calc
      _ = (deriv (deriv S) z - ψ z * S z) - u ^ 2 * z * S z := by ring
      _ = ((∑ s ∈ range n, z * G (s + 1) z / u ^ (2 * s + 2)) -
          u ^ 2 * z * S z) -
        (∑ s ∈ range n, A (s + 1) z / u ^ (2 * s + 2)) -
        (∑ s ∈ range n, 2 * deriv (B s) z / u ^ (2 * s + 2)) := by
          rw [hSψ]
          simp_rw [sub_div, Finset.sum_sub_distrib]
          ring
      _ = _ := by rw [hAsum, hBsum, hZsum n, hGzero]; ring
  have hW : ContDiffAt ℂ 2 (turningPointPartialSum A B Wi u v n) z := by
    have hWtop : ContDiff ℂ (⊤ : ℕ∞) Wi := contDiffOn_univ.mp
      (fun t _ => (hWi t (mem_univ t)).contDiffAt.contDiffWithinAt)
    have hWdtop : ContDiff ℂ (⊤ : ℕ∞) (deriv Wi) := contDiffOn_univ.mp
      (fun t _ => (hWi.deriv t (mem_univ t)).contDiffAt.contDiffWithinAt)
    exact (((hWtop.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
      (by simp)).mul ha).add
      ((contDiffAt_const.mul ((hWdtop.comp
        (contDiff_const.mul contDiff_id)).contDiffAt.of_le (by simp))).mul hb)
  have hsumSecond := iteratedDeriv_fun_add (n := 2)
    (f := fun t => v / u ^ 2 * turningPointPartialSum A B Wi u v n t)
    (contDiffAt_const.mul hW) hS
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_const_mul_field]
    at hsumSecond
  have hdef : forcedTurningPointPartialSum A B G Wi u v n =
      (fun w => v / u ^ 2 * turningPointPartialSum A B Wi u v n w + S w) := rfl
  rw [hdef, hsumSecond]
  calc
    _ = v / u ^ 2 *
        (deriv (deriv (turningPointPartialSum A B Wi u v n)) z -
          (u ^ 2 * z + ψ z) * turningPointPartialSum A B Wi u v n z) +
      (deriv (deriv S) z - (u ^ 2 * z + ψ z) * S z) - ω z := by ring
    _ = _ := by
      rw [hWres, hSres]
      field_simp [hu]
      ring_nf
      rw [hv]
      ring

end ODE
