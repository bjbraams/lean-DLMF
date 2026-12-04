/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive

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
theorem IsForcedTurningPointCoefficientSequence.coeffA_succ_zero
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
  have key : ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H D → ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b D ∧
      ∀ z ∈ D, 2 * z * deriv b z + b z = H z := by
    intro H hH
    obtain ⟨A, B, hseq, han, -⟩ :=
      exists_turningPointCoefficientSequence_complex_on_simplyConnected hD hsc hzero hH
        fun _ => 0
    refine ⟨B 0, (han 0).2, fun z hz => ?_⟩
    have hA : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem (hD.mem_nhds hz) hseq.2.2.1
    have h := hseq.2.2.2.1 0 z hz
    rw [hA.deriv.deriv_eq, hseq.2.2.1 z hz] at h
    simpa using h
  have hHull := hsc.filledHull_subset hD
  let S := {p : (ℂ → ℂ) × (ℂ → ℂ) // AnalyticOnNhd ℂ p.1 D ∧ AnalyticOnNhd ℂ p.2 D}
  have hBex : ∀ p : S, ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b D ∧
      ∀ z ∈ D, 2 * z * deriv b z + b z = ψ z * p.1.1 z - deriv (deriv p.1.1) z := fun p =>
    key _ fun z hz => ((hψ z hz).mul (p.2.1 z hz)).sub (p.2.1.deriv.deriv z hz)
  choose Bf hBfa hBf using hBex
  have hTex : ∀ p : S, ∃ q : S,
      (∀ z ∈ D, 2 * deriv q.1.1 z = ψ z * Bf p z - deriv (deriv (Bf p)) z) ∧
      ∀ z, z * q.1.2 z = q.1.1 z + 2 * deriv (Bf p) z + deriv (deriv p.1.2) z -
        ψ z * p.1.2 z := by
    intro p
    have hb := hBfa p
    have hK : AnalyticOnNhd ℂ (fun z => (1 / 2 : ℂ) * (ψ z * Bf p z - deriv (deriv (Bf p)) z))
        D := fun z hz => analyticAt_const.mul (((hψ z hz).mul (hb z hz)).sub
          (hb.deriv.deriv z hz))
    obtain ⟨P, hP0, hP⟩ := (TauCeti.Contour.isExactOn_of_filledHull_subset hD hHull
      hK.differentiableOn).with_val_at 0
        (-2 * deriv (Bf p) 0 - deriv (deriv p.1.2) 0 + ψ 0 * p.1.2 0)
    have hPd : DifferentiableOn ℂ P D := fun z hz =>
      (hP z hz).differentiableAt.differentiableWithinAt
    have hPa : AnalyticOnNhd ℂ P D := hPd.analyticOnNhd hD
    let K := fun z => P z + 2 * deriv (Bf p) z + deriv (deriv p.1.2) z - ψ z * p.1.2 z
    have hKa : AnalyticOnNhd ℂ K D := fun z hz =>
      (((hPa z hz).add (analyticAt_const.mul (hb.deriv z hz))).add
        (p.2.2.deriv.deriv z hz)).sub ((hψ z hz).mul (p.2.2 z hz))
    have hK0 : K 0 = 0 := by
      simp only [K, hP0]
      ring
    refine ⟨⟨(P, dslope K 0), hPa, hKa.dslope 0⟩, fun z hz => ?_, fun z => ?_⟩
    · rw [(hP z hz).deriv]
      ring
    · have h := sub_smul_dslope K 0 z
      rw [hK0, sub_zero, sub_zero, smul_eq_mul] at h
      exact h
  choose Tf hTfA hTfG using hTex
  let p₀ : S := ⟨(fun _ => ω 0, fun z => -dslope ω 0 z), fun _ _ => analyticAt_const,
    fun z hz => (hω.dslope 0 z hz).neg⟩
  let P : ℕ → S := Nat.rec p₀ (fun _ p => Tf p)
  refine ⟨fun n => (P n).1.1, fun n => Bf (P n), fun n => (P n).1.2,
    ⟨hψ, hω, fun n => ⟨(P n).2.1, hBfa (P n), (P n).2.2⟩, fun _ _ => rfl,
      fun n z hz => hBf (P n) z hz, fun n z hz => hTfA (P n) z hz, fun z _ => ?_,
      fun n z _ => hTfG (P n) z⟩, fun _ _ => rfl⟩
  have h := sub_smul_dslope ω 0 z
  simp only [sub_zero, smul_eq_mul] at h
  exact (by linear_combination -h : z * -dslope ω 0 z = ω 0 - ω z)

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

/-- Telescoping of the forcing coefficients: the shifted sum of `z G_(s+1)` minus `u² z` times
the sum of `G_s` leaves only the two boundary terms. -/
private theorem forcedSum_telescope (G : ℕ → ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) (z : ℂ) (r : ℕ) :
    (∑ s ∈ range r, z * G (s + 1) z / u ^ (2 * s + 2)) -
        u ^ 2 * z * (∑ s ∈ range r, G s z / u ^ (2 * s + 2)) =
      z * G r z / u ^ (2 * r) - z * G 0 z := by
  induction r with
  | zero => simp only [Finset.sum_range_zero, mul_zero, sub_self, pow_zero, div_one]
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

/-- The second-order jet of `F a + G b` for the scaled pair `F(t) = Wi(v t)`,
`G(t) = (v/u²) Wi'(v t)` of a particular solution of `Wi'' - z Wi = 1`: besides the `F` and
`G` parts it carries the two forcing terms `v² a + (2v²/u²) b'`. -/
private theorem forcedAiryPair_jets {Wi : ℂ → ℂ} (hWi : AnalyticOnNhd ℂ Wi univ)
    (hWiode : ∀ w, deriv (deriv Wi) w = w * Wi w + 1)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ^ 3 = u ^ 2) {z : ℂ} {a b : ℂ → ℂ}
    (ha : ContDiffAt ℂ 2 a z) (hb : ContDiffAt ℂ 2 b z) (ψ : ℂ) :
    let F := fun t : ℂ => Wi (v * t)
    let G := fun t : ℂ => v / u ^ 2 * deriv Wi (v * t)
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
  have hF2 : ContDiffAt ℂ 2 F z :=
    (hWitop.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le (by simp)
  have hG2 : ContDiffAt ℂ 2 G z := (contDiff_const.mul
    (hWidtop.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le (by simp)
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
  have hFsecond : deriv (deriv F) z = u ^ 2 * z * F z + v ^ 2 := by
    rw [hFderiv, ((hGd z).const_mul (u ^ 2)).deriv]
    field_simp [hu]
  have hGsecond : deriv (deriv G) z = F z + u ^ 2 * z * G z := by
    rw [hGderiv]
    exact (((hasDerivAt_id z).mul (hFd z)).add_const (v ^ 2 / u ^ 2)).deriv.trans
      (by simp only [id_eq, one_mul]; ring)
  rw [deriv_deriv_mul_add_mul hF2 hG2 ha hb, hFsecond, hGsecond]
  simp only [hFderiv, hGderiv]
  ring

/-- The forcing sum `S = ∑_{s<n} G_s / u^(2s+2)` has residual
`z G_n / u^(2n) - a + ω - (2/u²) b'` against `y'' - (u² z + ψ) y`, where
`a = ∑_{s ≤ n} A_s / u^(2s)` and `b = ∑_{s<n} B_s / u^(2s)`.
Olver, Chapter 11, §12, pp. 430–431. -/
private theorem forcedSum_residual {ψ ω : ℂ → ℂ} {A B G : ℕ → ℂ → ℂ} {D : Set ℂ}
    (hseq : IsForcedTurningPointCoefficientSequence ψ ω A B G D) {u : ℂ} (hu : u ≠ 0)
    (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
    let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
    let S := fun w => ∑ s ∈ range n, G s w / u ^ (2 * s + 2)
    deriv (deriv S) z - (u ^ 2 * z + ψ z) * S z =
      z * G n z / u ^ (2 * n) - a z + ω z - 2 / u ^ 2 * deriv b z := by
  intro a b S
  have hG (s : ℕ) : ContDiffAt ℂ 2 (G s) z := ((hseq.2.2.1 s).2.2 z hz).contDiffAt
  have hSψ : deriv (deriv S) z - ψ z * S z =
      ∑ s ∈ range n, (z * G (s + 1) z - A (s + 1) z - 2 * deriv (B s) z) /
        u ^ (2 * s + 2) := by
    rw [deriv_deriv_sum_div (range n) (fun s => u ^ (2 * s + 2)) hG]
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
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
    have hb' : deriv b z = ∑ s ∈ range n, deriv (B s) z / u ^ (2 * s) :=
      deriv_sum_div (range n) (fun s => u ^ (2 * s)) fun s =>
        (((hseq.2.2.1 s).2.1 z hz).contDiffAt (n := 2)).differentiableAt (by norm_num)
    rw [hb', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_add]
    ring
  calc
    _ = (deriv (deriv S) z - ψ z * S z) - u ^ 2 * z * S z := by ring
    _ = ((∑ s ∈ range n, z * G (s + 1) z / u ^ (2 * s + 2)) -
        u ^ 2 * z * S z) -
      (∑ s ∈ range n, A (s + 1) z / u ^ (2 * s + 2)) -
      (∑ s ∈ range n, 2 * deriv (B s) z / u ^ (2 * s + 2)) := by
        rw [hSψ]
        simp_rw [sub_div, Finset.sum_sub_distrib]
        ring
    _ = _ := by rw [hAsum, hBsum, forcedSum_telescope G hu z n, hGzero]; ring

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
  have hA (s : ℕ) : ContDiffAt ℂ 2 (A s) z := ((hseq.2.2.1 s).1 z hz).contDiffAt
  have hB (s : ℕ) : ContDiffAt ℂ 2 (B s) z := ((hseq.2.2.1 s).2.1 z hz).contDiffAt
  have hA0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => ω 0 :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => hseq.2.2.2.1 w hw
    rw [he.deriv_eq, deriv_const]
  obtain ⟨hRa, hRb⟩ := turningPointCoefficientSums_residual (ψ := ψ) hu n hA hB hA0
    (fun s => hseq.2.2.2.2.1 s z hz) (fun s => hseq.2.2.2.2.2.1 s z hz)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hRa
  let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  have ha : ContDiffAt ℂ 2 a z := ContDiffAt.sum fun s _ => (hA s).div_const _
  have hb : ContDiffAt ℂ 2 b z := ContDiffAt.sum fun s _ => (hB s).div_const _
  have hp := forcedAiryPair_jets hWi hWiode hu hv ha hb (ψ z)
  have hWres : deriv (deriv (turningPointPartialSum A B Wi u v n)) z -
      (u ^ 2 * z + ψ z) * turningPointPartialSum A B Wi u v n z =
      -Wi (v * z) * (B n z + 2 * z * deriv (B n) z) / u ^ (2 * n) +
        v ^ 2 * a z + 2 * v ^ 2 / u ^ 2 * deriv b z := by
    rw [hRa, hRb] at hp
    convert hp using 1
    · rfl
    · ring
  let S := fun w => ∑ s ∈ range n, G s w / u ^ (2 * s + 2)
  have hS : ContDiffAt ℂ 2 S z :=
    ContDiffAt.sum fun s _ => (((hseq.2.2.1 s).2.2 z hz).contDiffAt).div_const _
  have hSres : deriv (deriv S) z - (u ^ 2 * z + ψ z) * S z =
      z * G n z / u ^ (2 * n) - a z + ω z - 2 / u ^ 2 * deriv b z :=
    forcedSum_residual hseq hu n hz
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
