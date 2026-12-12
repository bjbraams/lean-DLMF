/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.ModulusPhase.ModulusPhaseCoefficients
import DLMF.Airy.ModulusPhase.PhaseExpansions
import DLMF.Airy.ModulusPhase.ReciprocalExpansionsCore
import DLMF.Airy.ModulusPhase.NicholsonStieltjes
import DLMFMathlib.Analysis.Asymptotics.StieltjesPowerRemainders

/-!
# Signed remainders for Airy phase expansions

The remainder in the reciprocal modulus expansion is enclosed by zero and the first
omitted term. Integration in the negative-axis variable transfers this enclosure to
the phase expansion.
-/

public noncomputable section

open Asymptotics Filter Set
open scoped Real Topology

namespace DLMF.Airy.ModulusPhase

/-- Recover a positive argument from its reciprocal cube root. -/
private theorem inverse_cube_rpow {v : ℝ} (hv : 0 < v) : (((v⁻¹) ^ (1 / 3 : ℝ)) ^ 3)⁻¹ = v := by
  rw [← Real.rpow_mul_natCast (inv_pos.mpr hv).le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one, inv_inv]

/-- Alternating signs of inverse powers of a negative cube. -/
private theorem phase_pow_eq {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (-s) ^ (-(3 * k : ℤ)) = (-1 : ℝ) ^ k * ((s ^ 3)⁻¹) ^ k := by
  have h := rpow_mul_zpow hs 0 k
  rw [Real.rpow_zero, one_mul, zero_sub, Real.rpow_neg hs.le] at h
  rw [show (3 : ℝ) * k = ((3 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    pow_mul, ← inv_pow] at h
  exact h

/-- Transfer a reciprocal asymptotic expansion to the phase scale. -/
private theorem phase_reciprocal_asymptotic {h g : ℝ → ℝ} {c : ℕ → ℝ}
    (hg : ∀ s > 0, g s = s ^ (1 / 2 : ℝ) * h ((s ^ 3)⁻¹))
    (hO : ∀ N : ℕ, (fun s => g s - ∑ k ∈ Finset.range N, s ^ (1 / 2 : ℝ) *
      (-s) ^ (-(3 * k : ℤ)) * c k) =O[atTop] (fun s => s ^ (1 / 2 : ℝ) * (-s) ^ (-(3 * N : ℤ))))
    (N : ℕ) : (fun v => h v - ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * c k) * v ^ k)
      =O[𝓝[>] 0] (· ^ N) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have he := ((hO N).mul (isBigO_refl (fun s : ℝ => (s ^ (1 / 2 : ℝ))⁻¹) atTop)).comp_tendsto ht
  have hp : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  refine (he.congr' (hp.mono fun v hv => ?_) (hp.mono fun v hv => ?_)).trans
    (isBigO_const_mul_self ((-1 : ℝ) ^ N) (fun v => v ^ N) _)
  · simp only [Function.comp_apply]
    set s := (v⁻¹) ^ (1 / 3 : ℝ)
    have hs : 0 < s := by positivity
    have hs' : s ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hsv : (s ^ 3)⁻¹ = v := inverse_cube_rpow hv
    rw [hg s hs, hsv]
    simp only [phase_pow_eq hs, hsv, mul_assoc (s ^ (1 / 2 : ℝ))]
    rw [← Finset.mul_sum, ← mul_sub]
    have heq : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * v ^ k * c k =
        ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * c k) * v ^ k := by
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    field_simp
  · simp only [Function.comp_apply]
    set s := (v⁻¹) ^ (1 / 3 : ℝ)
    have hs : 0 < s := by positivity
    have hs' : s ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hsv : (s ^ 3)⁻¹ = v := inverse_cube_rpow hv
    rw [phase_pow_eq hs, hsv]
    field_simp

/-- Higher phase scales decay at infinity. -/
private theorem phase_scale_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ => 2 / 3 * s ^ (3 / 2 : ℝ) * (-s) ^ (-(3 * m : ℤ))) atTop (𝓝 0) := by
  have hp : (3 / 2 : ℝ) < 3 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul (2 / 3 * (-1 : ℝ) ^ m)
  rw [mul_zero] at ht
  refine ht.congr' <| (eventually_gt_atTop 0).mono fun s hs => ?_
  dsimp only
  rw [show -(3 * (m : ℝ) - 3 / 2) = 3 / 2 - 3 * (m : ℝ) by ring,
    mul_assoc (2 / 3 : ℝ) (s ^ (3 / 2 : ℝ)),
    rpow_mul_zpow hs]
  ring

/-- Comparison of absolute values under a common sign constraint. -/
private theorem signed_interval_abs {r p ε : ℝ} (hε : ε ^ 2 = 1) (hr : ε * r ≤ 0)
    (hp : ε * p ≤ ε * r) : |r| ≤ |p| ∧ 0 ≤ r * p := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · simp only [one_mul] at hr hp
    rw [abs_of_nonpos hr, abs_of_nonpos (hp.trans hr)]
    exact ⟨neg_le_neg hp, mul_nonneg_of_nonpos_of_nonpos hr (hp.trans hr)⟩
  · simp only [neg_one_mul] at hr hp
    have h₁ : 0 ≤ r := by linarith
    have h₂ : r ≤ p := by linarith
    rw [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h₂)]
    exact ⟨h₂, mul_nonneg h₁ (h₁.trans h₂)⟩

/-- Integrating the signed error bounds the phase remainder. -/
private theorem integrated_phase_remainder {G g : ℝ → ℝ} {L ε : ℝ} {c : ℕ → ℝ}
    (hG : ∀ s > 0, HasDerivAt G (g s) s) (hε : ε ^ 2 = 1)
    (h : ∀ m : ℕ,
      (fun s => G s - L - ∑ k ∈ Finset.range m,
        2 / 3 * s ^ (3 / 2 : ℝ) * (-s) ^ (-(3 * k : ℤ)) * (c k / (1 - 2 * k))) =O[atTop]
      (fun s => 2 / 3 * s ^ (3 / 2 : ℝ) * (-s) ^ (-(3 * m : ℤ))))
    {m : ℕ} (hm : 1 ≤ m)
    (hb : ∀ s > 0, 0 ≤ ε * (g s - ∑ k ∈ Finset.range m,
        s ^ (1 / 2 : ℝ) * (-s) ^ (-(3 * k : ℤ)) * c k) ∧
      ε * (g s - ∑ k ∈ Finset.range m, s ^ (1 / 2 : ℝ) * (-s) ^ (-(3 * k : ℤ)) * c k) ≤
        ε * (s ^ (1 / 2 : ℝ) * (-s) ^ (-(3 * m : ℤ)) * c m))
    {s : ℝ} (hs : 0 < s) :
    let P (k : ℕ) (u : ℝ) :=
      2 / 3 * u ^ (3 / 2 : ℝ) * (-u) ^ (-(3 * k : ℤ)) * (c k / (1 - 2 * k))
    let r := G s - L - ∑ k ∈ Finset.range m, P k s
    |r| ≤ |P m s| ∧ 0 ≤ r * P m s := by
  intro P r
  let E (n : ℕ) (u : ℝ) := ε * (G u - L - ∑ k ∈ Finset.range n, P k u)
  let D (n : ℕ) (u : ℝ) :=
    ε * (g u - ∑ k ∈ Finset.range n, u ^ (1 / 2 : ℝ) * (-u) ^ (-(3 * k : ℤ)) * c k)
  have hE (n : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (E n) (D n u) u :=
    (((hG u hu).sub_const L).sub
      (HasDerivAt.fun_sum fun k _ => hasDerivAt_sigma hu k (c k))).const_mul ε
  have ht (n : ℕ) (hn : 1 ≤ n) : Tendsto (E n) atTop (𝓝 0) := by
    have hl := ((h n).trans_tendsto (phase_scale_tendsto hn)).const_mul ε
    simpa [E, P] using hl
  have hc (n : ℕ) : ContinuousOn (E n) (Ioi 0) := fun u (hu : 0 < u) =>
    (hE n hu).continuousAt.continuousWithinAt
  have hd (n : ℕ) : DifferentiableOn ℝ (E n) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    exact fun u (hu : 0 < u) => (hE n hu).differentiableAt.differentiableWithinAt
  have hi : MonotoneOn (E m) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hc m) (hd m) ?_
    intro u hu
    rw [interior_Ioi] at hu
    rw [(hE m hu).deriv]
    exact (hb u hu).1
  have hj : AntitoneOn (E (m + 1)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hc _) (hd _) ?_
    intro u hu
    rw [interior_Ioi] at hu
    rw [(hE _ hu).deriv]
    have he : D (m + 1) u = D m u - ε * (u ^ (1 / 2 : ℝ) * (-u) ^ (-(3 * m : ℤ)) * c m) := by
      simp only [D, Finset.sum_range_succ]; ring
    rw [he]
    exact sub_nonpos.mpr (hb u hu).2
  have hl : E m s ≤ 0 := ge_of_tendsto (ht m hm) <|
    (eventually_ge_atTop s).mono fun u hu => hi hs (hs.trans_le hu) hu
  have hr : 0 ≤ E (m + 1) s := le_of_tendsto (ht _ (by omega)) <|
    (eventually_ge_atTop s).mono fun u hu => hj hs (hs.trans_le hu) hu
  have he : E (m + 1) s = E m s - ε * P m s := by simp only [E, Finset.sum_range_succ]; ring
  exact signed_interval_abs hε hl (by rw [he] at hr; linarith)

/-- Reciprocal representation of the Airy phase integrand. -/
private theorem reciprocal_phase_integrand {s : ℝ} (hs : 0 < s) :
    1 / (π * airyModulus (-s) ^ 2) = s ^ (1 / 2 : ℝ) *
      (Real.sqrt π / nicholsonLaplace (-(1 / 2)) ((s ^ 3)⁻¹)) := by
  rw [nicholsonLaplace_scaling hs]
  have h1 := (airyModulus_pos (-s)).ne'
  have h2 := Real.pi_ne_zero
  have h3 : Real.sqrt π ≠ 0 := by positivity
  have h4 : s ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The signed Airy phase error at a negative argument. -/
theorem phase_error_at_neg {s : ℝ} (hs : 0 < s) (N : ℕ) :
    |(airyPhase (-s) - (π / 4)) - (2 / 3 * s ^ (3 / 2 : ℝ)) *
        airyPhaseSum false (N + 1) (-s)| ≤ |(2 / 3 * s ^ (3 / 2 : ℝ)) * airyPhaseCoeff (N + 1) *
        (-s) ^ (-(3 * (N + 1) : ℤ))| ∧
      0 ≤ ((airyPhase (-s) - (π / 4)) -
        (2 / 3 * s ^ (3 / 2 : ℝ)) * airyPhaseSum false (N + 1) (-s)) *
          ((2 / 3 * s ^ (3 / 2 : ℝ)) * airyPhaseCoeff (N + 1) * (-s) ^ (-(3 * (N + 1) : ℤ))) := by
  obtain ⟨L, hL, hExp⟩ := phase_expansion_s
  rw [phase_limit hL] at hExp
  have h0 : Real.sqrt π / nicholsonLaplace (-(1 / 2)) 0 =
      (-1 : ℝ) ^ 0 * airyReciprocalCoeff airyModulusCoeff 0 := by
    rw [nicholsonLaplace_zero, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    simp [airyReciprocalCoeff]
  have bound (u : ℝ) (hu : 0 < u) := TauCeti.IsCompleteBernsteinFunction.remainder_bounds
    isCompleteBernsteinFunction_nicholsonLaplace_inv h0
    (phase_reciprocal_asymptotic (fun _ hs => reciprocal_phase_integrand hs) phase_integrand)
    N (v := (u ^ 3)⁻¹) (by positivity)
  have hE : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm N, pow_mul]; norm_num
  have hh := integrated_phase_remainder (c := airyReciprocalCoeff airyModulusCoeff)
    (fun s _ => hasDerivAt_phase s) hE
    (by simpa only [airyPhaseCoeff] using hExp) (m := N + 1) (by omega)
    (fun u hu => ?_) hs
  · have he : (2 / 3 * s ^ (3 / 2 : ℝ)) * airyPhaseSum false (N + 1) (-s) =
        ∑ k ∈ Finset.range (N + 1), 2 / 3 * s ^ (3 / 2 : ℝ) * (-s) ^ (-(3 * k : ℤ)) *
          airyPhaseCoeff k := by
      simp only [airyPhaseSum, Bool.false_eq_true, ite_false, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he]
    simpa only [airyPhaseCoeff, Nat.cast_add, Nat.cast_one,
      mul_right_comm (2 / 3 * s ^ (3 / 2 : ℝ))]
      using hh
  · obtain ⟨h1, h2⟩ := bound u hu
    have hp : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
    have e (k : ℕ) :
        u ^ (1 / 2 : ℝ) * (-u) ^ (-(3 * k : ℤ)) * airyReciprocalCoeff airyModulusCoeff k =
          u ^ (1 / 2 : ℝ) * (((-1 : ℝ) ^ k * airyReciprocalCoeff airyModulusCoeff k) *
            ((u ^ 3)⁻¹) ^ k) := by
      rw [phase_pow_eq hu]; ring
    have hr (r : ℝ) : (-1 : ℝ) ^ N * (u ^ (1 / 2 : ℝ) * r) =
        u ^ (1 / 2 : ℝ) * ((-1 : ℝ) ^ N * r) := by ring
    simp only [reciprocal_phase_integrand hu, e, ← Finset.mul_sum, ← mul_sub, hr]
    exact ⟨mul_nonneg hp h1, mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h2) hp⟩


/-- Reciprocal representation of the derivative phase integrand. -/
private theorem reciprocal_derivPhase_integrand {s : ℝ} (hs : 0 < s) :
    s / (π * airyDerivModulus (-s) ^ 2) = s ^ (1 / 2 : ℝ) * (Real.sqrt π / wG ((s ^ 3)⁻¹)) := by
  have hw := wG_scaling hs
  have hp : π * Real.sqrt π ≠ 0 := by positivity
  have he : wG ((s ^ 3)⁻¹) = π * Real.sqrt π * s ^ (-(1 / 2) : ℝ) * airyDerivModulus (-s) ^ 2 := by
    rw [← (eq_div_iff hp).mp hw]
    ring
  rw [he, Real.rpow_neg hs.le]
  have h1 := (airyDerivModulus_pos (-s)).ne'
  have h2 := Real.pi_ne_zero
  have h3 : Real.sqrt π ≠ 0 := by positivity
  have h4 : s ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hs2 : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
    rw [← Real.rpow_mul_natCast hs.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  field_simp [h4]
  rw [hs2]

/-- The signed Airy derivative-phase error at a negative argument. -/
theorem derivPhase_error_at_neg {s : ℝ} (hs : 0 < s) (N : ℕ) :
    |(airyDerivPhase (-s) - (-π / 4)) - (2 / 3 * s ^ (3 / 2 : ℝ)) *
        airyPhaseSum true (N + 1) (-s)| ≤ |(2 / 3 * s ^ (3 / 2 : ℝ)) * airyDerivPhaseCoeff (N + 1) *
        (-s) ^ (-(3 * (N + 1) : ℤ))| ∧
      0 ≤ ((airyDerivPhase (-s) - (-π / 4)) - (2 / 3 * s ^ (3 / 2 : ℝ)) *
        airyPhaseSum true (N + 1) (-s)) *
          ((2 / 3 * s ^ (3 / 2 : ℝ)) * airyDerivPhaseCoeff (N + 1) *
            (-s) ^ (-(3 * (N + 1) : ℤ))) := by
  obtain ⟨L, hL, hExp⟩ := derivPhase_expansion_s
  rw [derivPhase_limit hL] at hExp
  have bound (u : ℝ) (hu : 0 < u) := TauCeti.IsStieltjesFunction.remainder_bounds
    isStieltjesFunction_wG_inv
    (phase_reciprocal_asymptotic (fun _ hs => reciprocal_derivPhase_integrand hs)
      derivPhase_integrand)
    (N + 1) (v := (u ^ 3)⁻¹) (by positivity)
  have hE : ((-1 : ℝ) ^ (N + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm (N + 1), pow_mul]; norm_num
  have hh := integrated_phase_remainder (c := airyReciprocalCoeff airyDerivModulusCoeff)
    (fun s _ => hasDerivAt_derivPhase s) hE
    (by simpa only [airyDerivPhaseCoeff] using hExp) (m := N + 1) (by omega)
    (fun u hu => ?_) hs
  · have he : (2 / 3 * s ^ (3 / 2 : ℝ)) * airyPhaseSum true (N + 1) (-s) =
        ∑ k ∈ Finset.range (N + 1), 2 / 3 * s ^ (3 / 2 : ℝ) * (-s) ^ (-(3 * k : ℤ)) *
          airyDerivPhaseCoeff k := by
      simp only [airyPhaseSum, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he]
    simpa only [airyDerivPhaseCoeff, Nat.cast_add, Nat.cast_one,
      mul_right_comm (2 / 3 * s ^ (3 / 2 : ℝ))]
      using hh
  · obtain ⟨h1, h2⟩ := bound u hu
    have hp : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
    have e (k : ℕ) :
        u ^ (1 / 2 : ℝ) * (-u) ^ (-(3 * k : ℤ)) * airyReciprocalCoeff airyDerivModulusCoeff k =
          u ^ (1 / 2 : ℝ) * (((-1 : ℝ) ^ k * airyReciprocalCoeff airyDerivModulusCoeff k) *
            ((u ^ 3)⁻¹) ^ k) := by
      rw [phase_pow_eq hu]; ring
    have hr (r : ℝ) : (-1 : ℝ) ^ (N + 1) * (u ^ (1 / 2 : ℝ) * r) =
        u ^ (1 / 2 : ℝ) * ((-1 : ℝ) ^ (N + 1) * r) := by ring
    simp only [reciprocal_derivPhase_integrand hu, e, ← Finset.mul_sum, ← mul_sub, hr]
    exact ⟨mul_nonneg hp h1, mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h2) hp⟩

end DLMF.Airy.ModulusPhase
