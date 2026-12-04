/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.ODE.RealBesselExpansion
public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.RCLike.Sqrt
import DLMF.Legendre.Associated.ConjugationAndValues
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Large-degree Legendre expansions with canonical simple-pole coefficients

The removable perturbation and every integration constant are explicit. Negative
coefficient order in the `P^{-m}` formula is paired with `I_m,I_(m-1)`, not
with `I_(-m),I_(1-m)`. The exterior `Q` normalization retains its exact
finite-truncation multiplier. Source: Olver, *Asymptotics and Special Functions*,
Chapter 12, §§12–13, pp. 463–474.
-/

public noncomputable section

open Complex Set Filter ODE
open DLMF.AsymptoticApproximations.Real
open scoped Real Topology

namespace DLMF.Legendre.SimplePole

/-- The analytic perturbation at `zeta=0`, with its exact removable value.
Its other poles are `zeta=-(k*pi)^2`, `k>=1`.
Olver, Chapter 12, (12.07), p. 464. -/
@[expose]
def perturbation (m ζ : ℂ) : ℂ :=
  if ζ = 0 then -(m ^ 2 - 1 / 4) / 12 else
    (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt ζ))⁻¹ ^ 2 - ζ⁻¹)

/-- The defining removable simple-pole perturbation. -/
theorem perturbation_def (m ζ : ℂ) : perturbation m ζ =
    if ζ = 0 then -(m ^ 2 - 1 / 4) / 12 else
      (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt ζ))⁻¹ ^ 2 - ζ⁻¹) := rfl

/-- The canonical coefficient normalization is
`A_(s+1)(0)=2*m*B_s(0)`. Substitution of negative `m` retains that sign.
Olver, Chapter 12, (12.10)–(12.12), p. 465. -/
@[expose]
def IsCoefficientSequence (m : ℂ) (A B : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  IsSimplePoleCoefficientSequence (perturbation m) m A B D ∧
    ∀ s, A (s + 1) 0 = 2 * m * B s 0

/-- The recurrence and the exact integration constants. -/
theorem isCoefficientSequence_iff (m : ℂ) (A B : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsCoefficientSequence m A B D ↔
      IsSimplePoleCoefficientSequence (perturbation m) m A B D ∧
        ∀ s, A (s + 1) 0 = 2 * m * B s 0 := Iff.rfl

/-- The principal square root squares back. -/
theorem sqrt_sq_eq (z : ℂ) : sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

/-- Fifth-order Taylor bound for `sinh` on the unit disc. -/
theorem norm_sinh_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖sinh w - w - w ^ 3 / 6‖ ≤ ‖w‖ ^ 5 := by
  have h1 := Complex.exp_bound hw (n := 5) (by norm_num)
  have h2 := Complex.exp_bound (x := -w) (by rwa [norm_neg]) (n := 5) (by norm_num)
  rw [norm_neg] at h2
  have he : sinh w - w - w ^ 3 / 6 = ((exp w - ∑ m ∈ Finset.range 5, w ^ m / m.factorial) -
      (exp (-w) - ∑ m ∈ Finset.range 5, (-w) ^ m / m.factorial)) / 2 := by
    rw [sinh]; simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [he, norm_div, Complex.norm_two]
  have := norm_sub_le (exp w - ∑ m ∈ Finset.range 5, w ^ m / m.factorial)
    (exp (-w) - ∑ m ∈ Finset.range 5, (-w) ^ m / m.factorial)
  norm_num [Nat.factorial] at h1 h2
  have h5 : 0 ≤ ‖w‖ ^ 5 := by positivity
  linarith

/-- Squares of `sinh` do not depend on the choice of square root. -/
theorem sinh_sq_eq_of_sq_eq {w v : ℂ} (h : w ^ 2 = v ^ 2) : sinh w ^ 2 = sinh v ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h, sinh_neg]

/-- `ζ ↦ sinh(√ζ)²` is complex differentiable away from zero. -/
theorem differentiableAt_sinh_sqrt_sq {ζ : ℂ} (hζ : ζ ≠ 0) :
    DifferentiableAt ℂ (fun z => sinh (sqrt z) ^ 2) ζ := by
  by_cases hs : ζ ∈ slitPlane
  · exact ((differentiableAt_sqrt hs).csinh).pow 2
  · have hs' : -ζ ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push Not at hs
      have : ζ.re ≠ 0 := fun h => hζ (Complex.ext h (by simpa using hs.2))
      left; simp only [neg_re]; exact neg_pos.mpr (lt_of_le_of_ne hs.1 this)
    have heq : (fun z => sinh (sqrt z) ^ 2) = fun z => sinh (I * sqrt (-z)) ^ 2 := by
      funext z
      exact sinh_sq_eq_of_sq_eq (by rw [sqrt_sq_eq, mul_pow, sqrt_sq_eq, I_sq]; ring)
    rw [heq]
    exact (((differentiableAt_sqrt hs').comp ζ differentiableAt_id.neg).const_mul I).csinh.pow 2

/-- `sinh(√ζ)` vanishes only at `ζ = -(kπ)²`. -/
theorem sinh_sqrt_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0)
    (hpoles : ∀ k : ℕ, 0 < k → ζ ≠ -((k : ℂ) * Real.pi) ^ 2) : sinh (sqrt ζ) ≠ 0 := by
  intro h0
  have : sin (sqrt ζ * I) = 0 := by rw [sin_mul_I, h0, zero_mul]
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp this
  have hsq : ζ = -((k : ℂ) * Real.pi) ^ 2 := by
    have := congrArg (· ^ 2) hk
    simp only [mul_pow, sqrt_sq_eq, I_sq] at this
    linear_combination -this
  have hk0 : k ≠ 0 := by rintro rfl; simp at hsq; exact hζ hsq
  refine hpoles k.natAbs (Int.natAbs_pos.mpr hk0) ?_
  rw [hsq]
  have h := congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_sq k)
  simp only [Int.cast_pow, Int.cast_natCast] at h
  rw [mul_pow, mul_pow, h]

/-- The removable value of the perturbation at zero is its limit. -/
theorem tendsto_perturbation (m : ℂ) :
    Tendsto (perturbation m) (𝓝[≠] 0) (𝓝 (perturbation m 0)) := by
  set b : ℂ → ℂ := fun ζ => (sinh (sqrt ζ) - sqrt ζ - sqrt ζ ^ 3 / 6) / (sqrt ζ * ζ)
  have hnorm (ζ : ℂ) : ‖sqrt ζ‖ ^ 2 = ‖ζ‖ := by rw [← norm_pow, sqrt_sq_eq]
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
    have hle : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖b ζ‖ ≤ ‖ζ‖ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with ζ hζ h1
      rw [mem_compl_singleton_iff] at hζ
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have hw1 : ‖sqrt ζ‖ ≤ 1 := by nlinarith [hnorm ζ, norm_nonneg (sqrt ζ)]
      have hw0 : 0 < ‖sqrt ζ‖ := by
        rcases (norm_nonneg (sqrt ζ)).lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [← hnorm, ← h]; simp) (norm_ne_zero_iff.mpr hζ)
      simp only [b, norm_div, norm_mul]
      rw [div_le_iff₀ (by positivity), ← hnorm ζ]
      calc _ ≤ ‖sqrt ζ‖ ^ 5 := norm_sinh_sub_le hw1
        _ = _ := by ring
    have h0 : Tendsto (fun ζ : ℂ => ‖ζ‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hle h0
  have hlim : Tendsto (fun ζ => (m ^ 2 - 1 / 4) / 4 *
      (-(2 * (1 / 6 + b ζ) + ζ * (1 / 6 + b ζ) ^ 2) / (1 + ζ * (1 / 6 + b ζ)) ^ 2))
      (𝓝[≠] 0) (𝓝 (perturbation m 0)) := by
    have hz : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have := (((hb.const_add (1 / 6)).const_mul 2).add
      (hz.mul ((hb.const_add (1 / 6)).pow 2))).neg.div
      (((hz.mul (hb.const_add (1 / 6))).const_add 1).pow 2) (by simp)
    convert this.const_mul ((m ^ 2 - 1 / 4) / 4) using 2
    simp [perturbation]; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
    (by positivity : (0 : ℝ) < Real.pi ^ 2))] with ζ hζ hball
  rw [mem_compl_singleton_iff] at hζ
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hsh : sinh (sqrt ζ) ≠ 0 := sinh_sqrt_ne_zero hζ fun k hk h => by
    rw [h, norm_neg, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at hball
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : Real.pi ≤ k * Real.pi := le_mul_of_one_le_left Real.pi_pos.le this
    nlinarith [Real.pi_pos]
  have hw : sqrt ζ ≠ 0 := fun h => hζ (by rw [← sqrt_sq_eq ζ, h]; ring)
  have hsinh : sinh (sqrt ζ) = sqrt ζ * (1 + ζ * (1 / 6 + b ζ)) := by
    have key : ∀ w : ℂ, w ≠ 0 →
        sinh w = w * (1 + w ^ 2 * (1 / 6 + (sinh w - w - w ^ 3 / 6) / (w * w ^ 2))) := by
      intro w hw; field_simp; ring
    have := key (sqrt ζ) hw
    rwa [sqrt_sq_eq] at this
  have h1 : (1 + ζ * (1 / 6 + b ζ)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hsinh; exact hsh hsinh
  simp only [perturbation, hζ, ↓reduceIte]
  rw [hsinh]
  generalize b ζ = β at h1 ⊢
  generalize hwdef : sqrt ζ = w at hw ⊢
  have hζw : ζ = w ^ 2 := by rw [← hwdef, sqrt_sq_eq]
  subst hζw
  congr 1
  generalize 1 / 6 + β = a at h1 ⊢
  have e : -(2 * a + w ^ 2 * a ^ 2) = (1 - (1 + w ^ 2 * a) ^ 2) / w ^ 2 := by
    field_simp; ring
  rw [e]
  generalize 1 + w ^ 2 * a = D at h1 ⊢
  field_simp

/-- The perturbation is analytic away from the action poles. -/
theorem analyticOnNhd_perturbation {D : Set ℂ} (hD : IsOpen D)
    (hpoles : ∀ k : ℕ, 0 < k → -((k : ℂ) * Real.pi) ^ 2 ∉ D) (m : ℂ) :
    AnalyticOnNhd ℂ (perturbation m) D := by
  have hdiff : DifferentiableOn ℂ (perturbation m) (D ∩ {0}ᶜ) := by
    intro ζ ⟨hζD, hζ⟩
    rw [mem_compl_singleton_iff] at hζ
    have hsh := sinh_sqrt_ne_zero hζ fun k hk h => hpoles k hk (h ▸ hζD)
    have hev : (fun z => (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt z) ^ 2)⁻¹ - z⁻¹)) =ᶠ[𝓝 ζ]
        perturbation m := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hζ)]
        with z hz
      have hz' : z ≠ 0 := hz
      simp only [perturbation, hz', ↓reduceIte, inv_pow]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm).differentiableWithinAt
    exact ((((differentiableAt_sinh_sqrt_sq hζ).inv (pow_ne_zero 2 hsh)).sub
      (differentiableAt_inv hζ)).const_mul _)
  intro ζ hζ
  by_cases h0 : ζ = 0
  · subst h0
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousWithinAt_compl_self.mp (tendsto_perturbation m))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hD.mem_nhds hζ)] with z hz hzD
    exact (hdiff z ⟨hzD, hz⟩).differentiableAt
      ((hD.inter isOpen_compl_singleton).mem_nhds ⟨hzD, hz⟩)
  · exact hdiff.analyticAt ((hD.inter isOpen_compl_singleton).mem_nhds
      ⟨hζ, mem_compl_singleton_iff.mpr h0⟩)

/-- Restriction of a coefficient sequence to a smaller set. -/
theorem coeffSeq_mono {ψ : ℂ → ℂ} {ν : ℂ} {A B : ℕ → ℂ → ℂ} {D U : Set ℂ}
    (h : IsSimplePoleCoefficientSequence ψ ν A B D) (hU : U ⊆ D) :
    IsSimplePoleCoefficientSequence ψ ν A B U :=
  ⟨h.1.mono hU, fun n => (h.2.1 n).mono hU, fun n => (h.2.2.1 n).mono hU,
    fun z hz => h.2.2.2.1 z (hU hz), fun n z hz => h.2.2.2.2.1 n z (hU hz),
    fun n z hz => h.2.2.2.2.2 n z (hU hz)⟩

open scoped ContDiff in
/-- On an open convex neighbourhood of zero, a coefficient sequence is determined up to
order `s` by its values `A_j(0)`, `j ≤ s`. -/
theorem coeffSeq_eqOn {ψ : ℂ → ℂ} {ν : ℂ} {A B A' B' : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : ℂ) ∈ U)
    (h : IsSimplePoleCoefficientSequence ψ ν A B U)
    (h' : IsSimplePoleCoefficientSequence ψ ν A' B' U) (s : ℕ)
    (hc : ∀ j ≤ s, A j 0 = A' j 0) :
    ∀ j ≤ s, EqOn (A j) (A' j) U ∧ EqOn (B j) (B' j) U := by
  have hstar : StarConvex ℝ 0 U := hconv.starConvex h0
  have hev {f g : ℂ → ℂ} (he : EqOn f g U) {z : ℂ} (hz : z ∈ U) : f =ᶠ[𝓝 z] g :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) he
  have hderiv {f g : ℂ → ℂ} (he : EqOn f g U) : EqOn (deriv f) (deriv g) U :=
    fun z hz => (hev he hz).deriv_eq
  have hB {j : ℕ} (hA : EqOn (A j) (A' j) U) : EqOn (B j) (B' j) U := by
    intro z hz
    rw [h.coeffB_eq_weightedRayPrimitive hU hstar j hz,
      h'.coeffB_eq_weightedRayPrimitive hU hstar j hz, hderiv hA hz]
    congr 1
    simp only [MeasureTheory.weightedRayPrimitive_def]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htz : (t : ℝ) • z ∈ U := hstar.smul_mem hz ht.1 ht.2
    simp only [hA htz, hderiv hA htz]
  have hdiff {f : ℂ → ℂ} (hf : ContDiffOn ℂ ω f U) : DifferentiableOn ℂ f U :=
    hf.differentiableOn (by simp)
  intro j hj
  induction j with
  | zero =>
    have hA : EqOn (A 0) (A' 0) U := fun z hz => by rw [h.2.2.2.1 z hz, h'.2.2.2.1 z hz]
    exact ⟨hA, hB hA⟩
  | succ j ih =>
    obtain ⟨-, hBj⟩ := ih (by omega)
    have hA : EqOn (A (j + 1)) (A' (j + 1)) U := by
      refine hU.eqOn_of_deriv_eq hconv.isPreconnected (hdiff (h.2.1 _)) (hdiff (h'.2.1 _))
        (fun z hz => ?_) h0 (hc _ hj)
      have e1 := h.2.2.2.2.2 j z hz
      have e2 := h'.2.2.2.2.2 j z hz
      rw [hBj hz, hderiv hBj hz, hderiv (hderiv hBj) hz] at e1
      linear_combination e1 - e2
    exact ⟨hA, hB hA⟩

/-- Analytic coefficient sequences with the normalization `A_{s+1}(0) = κ B_s(0)`. -/
theorem exists_coeffSeq_normalized {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    (hzero : 0 ∈ D) {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (ν κ : ℂ) :
    ∃ A B : ℕ → ℂ → ℂ, IsSimplePoleCoefficientSequence ψ ν A B D ∧
      (∀ s, A (s + 1) 0 = κ * B s 0) ∧
      ∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D := by
  have hex (c : ℕ → ℂ) := exists_simplePoleCoefficientSequence_complex hD hsc hzero hψ ν
    (Function.update c 0 1) (by simp)
  choose FA FB hFseq hFan hF0 using hex
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD 0 hzero
  set U := Metric.ball (0 : ℂ) r
  have hU0 : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  -- two sequences agreeing up to `s` give the same `B_s(0)`
  have huniq (c c' : ℕ → ℂ) (s : ℕ) (hcc : ∀ j ≤ s, c j = c' j) : FB c s 0 = FB c' s 0 := by
    have := coeffSeq_eqOn Metric.isOpen_ball (convex_ball 0 r) hU0
      (coeffSeq_mono (hFseq c) hball) (coeffSeq_mono (hFseq c') hball) s
      (fun j hj => by rw [hF0, hF0]; rcases j with _ | j
                      · simp
                      · simp [hcc _ hj]) s le_rfl
    exact this.2 hU0
  let T : ℕ → ℕ → ℂ := fun s => Nat.rec (fun _ => 0)
    (fun s Ts => Function.update Ts (s + 1) (κ * FB Ts s 0)) s
  have hT (s : ℕ) : T (s + 1) = Function.update (T s) (s + 1) (κ * FB (T s) s 0) := rfl
  have hTstable (s t : ℕ) (j : ℕ) (hj : j ≤ s) : T (s + t) j = T s j := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc, hT, Function.update_of_ne (by omega), ih]
  let c : ℕ → ℂ := fun j => T j j
  have hcT (s j : ℕ) (hj : j ≤ s) : c j = T s j := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (hTstable j t j le_rfl).symm
  refine ⟨FA c, FB c, hFseq c, fun s => ?_, hFan c⟩
  rw [hF0, Function.update_of_ne (by omega)]
  change T (s + 1) (s + 1) = _
  rw [hT, Function.update_self, huniq (T s) c s fun j hj => (hcT s j hj).symm]

/-- On every simply connected continuation domain containing zero and avoiding
the nonzero `pi*i` action poles, the canonical coefficients exist analytically.
Olver, Chapter 12, (12.11)–(12.12) and §13, pp. 465, 469–474. -/
theorem exists_coefficientSequence {D : Set ℂ} (hD : IsOpen D)
    (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    (hpoles : ∀ k : ℕ, 0 < k → -((k : ℂ) * Real.pi) ^ 2 ∉ D) (m : ℂ) :
    AnalyticOnNhd ℂ (perturbation m) D ∧
      ∃ A B : ℕ → ℂ → ℂ, IsCoefficientSequence m A B D ∧
        ∀ s, AnalyticOnNhd ℂ (A s) D ∧ AnalyticOnNhd ℂ (B s) D := by
  have hψ := analyticOnNhd_perturbation hD hpoles m
  obtain ⟨A, B, hseq, hA, han⟩ := exists_coeffSeq_normalized hD hsc hzero hψ m (2 * m)
  exact ⟨hψ, A, B, ⟨hseq, hA⟩, han⟩

/-- The actual exterior `P` compound approximation, using the signed coefficients
at `-m` and the consecutive orders `m,m-1`. Olver, Chapter 12,
(12.16), p. 466. -/
@[expose]
def approximationP (A B : ℕ → ℂ → ℂ) (m u ξ : ℝ) (n : ℕ) : ℂ :=
  DLMF.Bessel.besselI m (u * ξ) * ∑ s ∈ Finset.range (n + 1), A s (ξ ^ 2) / (u : ℂ) ^ (2 * s) +
    (ξ / u : ℝ) * DLMF.Bessel.besselI (m - 1) (u * ξ) *
      ∑ s ∈ Finset.range n, B s (ξ ^ 2) / (u : ℂ) ^ (2 * s)

/-- The defining normalized exterior `P` approximation. -/
theorem approximationP_def (A B : ℕ → ℂ → ℂ) (m u ξ : ℝ) (n : ℕ) :
    approximationP A B m u ξ n =
      DLMF.Bessel.besselI m (u * ξ) *
          ∑ s ∈ Finset.range (n + 1), A s (ξ ^ 2) / (u : ℂ) ^ (2 * s) +
        (ξ / u : ℝ) * DLMF.Bessel.besselI (m - 1) (u * ξ) *
          ∑ s ∈ Finset.range n, B s (ξ ^ 2) / (u : ℂ) ^ (2 * s) := rfl

/-- The actual exterior `Q` compound approximation. Olver, Chapter 12,
(12.13), p. 465. -/
@[expose]
def approximationQ (A B : ℕ → ℂ → ℂ) (m u ξ : ℝ) (n : ℕ) : ℂ :=
  DLMF.Bessel.besselK m (u * ξ) * ∑ s ∈ Finset.range (n + 1), A s (ξ ^ 2) / (u : ℂ) ^ (2 * s) -
    (ξ / u : ℝ) * DLMF.Bessel.besselK (m + 1) (u * ξ) *
      ∑ s ∈ Finset.range n, B s (ξ ^ 2) / (u : ℂ) ^ (2 * s)

/-- The defining normalized exterior `Q` approximation. -/
theorem approximationQ_def (A B : ℕ → ℂ → ℂ) (m u ξ : ℝ) (n : ℕ) :
    approximationQ A B m u ξ n =
      DLMF.Bessel.besselK m (u * ξ) *
          ∑ s ∈ Finset.range (n + 1), A s (ξ ^ 2) / (u : ℂ) ^ (2 * s) -
        (ξ / u : ℝ) * DLMF.Bessel.besselK (m + 1) (u * ξ) *
          ∑ s ∈ Finset.range n, B s (ξ ^ 2) / (u : ℂ) ^ (2 * s) := rfl

/-- Exact exterior identities and all four function/derivative variation bounds.
The `Q` identity is cleared of its possibly vanishing finite-truncation multiplier;
when its displayed bound is below one, division is valid. Olver,
Chapter 12, (12.13)–(12.17), pp. 465–466. -/
theorem exists_exterior_expansion_errors
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    (hpositive : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ∈ D)
    {m u : ℝ} (hm : 0 ≤ m) (hu : 0 < u)
    {Aplus Bplus Aminus Bminus : ℕ → ℂ → ℂ}
    (hplus : IsCoefficientSequence m Aplus Bplus D)
    (hminus : IsCoefficientSequence (-m) Aminus Bminus D) (n : ℕ) :
    ∃ (δ : ℂ) (ηP ηQ : ℝ → ℂ), ContDiffOn ℝ 1 ηP (Ioi 0) ∧
      ContDiffOn ℝ 1 ηQ (Ioi 0) ∧
      (let V := fun s => (eVariationOn
        (fun ξ : ℝ => (ξ : ℂ) * Bplus s (ξ ^ 2)) (Ioi 0)).toReal
       let c := BesselComparison.modifiedConstant m
       ‖δ‖ ≤ c * Real.exp (c * V 0 / u) * V n / u ^ (2 * n + 1)) ∧
      ∀ ξ : ℝ, 0 < ξ →
        let pref := Real.sqrt (ξ / Real.sinh ξ)
        let c := BesselComparison.modifiedConstant m
        let left := fun s => (eVariationOn
          (fun t : ℝ => (t : ℂ) * Bminus s (t ^ 2)) (Icc 0 ξ)).toReal
        let right := fun s => (eVariationOn
          (fun t : ℝ => (t : ℂ) * Bplus s (t ^ 2)) (Ici ξ)).toReal
        let I := (DLMF.Bessel.besselI m (u * ξ)).re
        let K := (DLMF.Bessel.besselK m (u * ξ)).re
        let Knext := (DLMF.Bessel.besselK (m + 1) (u * ξ)).re
        associatedP (u - 1 / 2) (-m) (Real.cosh ξ) =
          (u ^ (-m) * pref : ℝ) * (approximationP Aminus Bminus m u ξ n + ηP ξ) ∧
        (1 + δ) * associatedQ (u - 1 / 2) m (Real.cosh ξ) =
          exp (m * Real.pi * Complex.I) * (u ^ m * pref : ℝ) *
            (approximationQ Aplus Bplus m u ξ n + ηQ ξ) ∧
        ‖ηP ξ‖ ≤ c * I * Real.exp (c * left 0 / u) * left n / u ^ (2 * n + 1) ∧
        ‖ηQ ξ‖ ≤ c * K * Real.exp (c * right 0 / u) * right n / u ^ (2 * n + 1) ∧
        ‖deriv ηP ξ‖ ≤ m / ξ * ‖ηP ξ‖ +
          2 * c * Knext / K * I * Real.exp (c * left 0 / u) * left n / u ^ (2 * n) ∧
        ‖deriv ηQ ξ‖ ≤ m / ξ * ‖ηQ ξ‖ +
          2 * c * Knext * Real.exp (c * right 0 / u) * right n / u ^ (2 * n) := by
  sorry

/-- The full Ferrers `P^{-m}` expansion and its exact weighted `J` error,
uniformly up to the regular singular endpoint but away from the other pole.
Olver, Chapter 12, (12.18)–(12.19), p. 467. -/
theorem exists_ferrersP_expansion_error
    {D : Set ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D)
    (hinterval : ∀ x : ℝ, -(Real.pi ^ 2) < x → x ≤ 0 → (x : ℂ) ∈ D)
    {m u : ℝ} (hm : 0 ≤ m) (hu : 0 < u)
    {Aminus Bminus : ℕ → ℂ → ℂ}
    (hminus : IsCoefficientSequence (-m) Aminus Bminus D) (n : ℕ) :
    ∃ η : ℝ → ℂ, ContDiffOn ℝ 1 η (Ioo 0 Real.pi) ∧
      ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        let V := fun s => (eVariationOn
          (fun t : ℝ => (t : ℂ) * Bminus s (-(t ^ 2))) (Icc 0 θ)).toReal
        ferrersP (u - 1 / 2) (-m) (Real.cos θ) =
          (u ^ (-m) * Real.sqrt (θ / Real.sin θ) : ℝ) *
            (besselJ m (u * θ) *
              ∑ s ∈ Finset.range (n + 1), Aminus s (-(θ ^ 2)) / (u : ℂ) ^ (2 * s) +
            (θ / u : ℝ) * besselJ (m - 1) (u * θ) *
              ∑ s ∈ Finset.range n, Bminus s (-(θ ^ 2)) / (u : ℂ) ^ (2 * s) + η θ) ∧
        ‖η θ‖ ≤ BesselEnvelope.modulus m (u * θ) / BesselEnvelope.weight m (u * θ) *
          BesselComparison.oscillatoryErrorConstant 0 m *
          Real.exp (BesselComparison.oscillatoryConstant m * V 0 / u) *
            V n / u ^ (2 * n + 1) := by
  sorry

/-- The canonical coefficient variations are bounded uniformly on each bounded
signed-order interval, on the full positive ray and each negative interval
separated from the next action pole. This supplies the uniform-in-order constants
in all the exact expansion errors above. Olver, Chapter12 §§12–13, pp. 463–474. -/
theorem exists_uniform_coefficient_variation_bound
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hεpi : ε < Real.pi)
    (A B : ℝ → ℕ → ℂ → ℂ)
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(Real.pi ^ 2) < ζ.re}) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ Icc (-M) M,
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B m n x)
        (Ici (-((Real.pi - ε) ^ 2))) ∧
      (eVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B m n x)
        (Ici (-((Real.pi - ε) ^ 2)))).toReal ≤ C := by
  sorry

private lemma sin_ne_zero_of_abs_lt_pi {y : ℝ} (hy : |y| < π) (hne : y ≠ 0) :
    Real.sin y ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [(abs_lt.mp hy).1])
    rw [Real.sin_neg] at hh
    exact (neg_pos.mp hh).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h (abs_lt.mp hy).2).ne'

private lemma sinh_cartesian (z : ℂ) :
    sinh z = (Real.sinh z.re * Real.cos z.im : ℝ) +
      (Real.cosh z.re * Real.sin z.im : ℝ) * I := by
  nth_rw 1 [← Complex.re_add_im z]
  simp only [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_mul]
  ring

private lemma cosh_cartesian (z : ℂ) :
    cosh z = (Real.cosh z.re * Real.cos z.im : ℝ) +
      (Real.sinh z.re * Real.sin z.im : ℝ) * I := by
  nth_rw 1 [← Complex.re_add_im z]
  simp only [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_mul]
  ring

private lemma sinh_mem_slitPlane_of_strip {z : ℂ} (hz : 0 < z.re) (hy : |z.im| < π) :
    sinh z ∈ slitPlane := by
  rw [mem_slitPlane_iff, sinh_cartesian]
  by_cases h : z.im = 0
  · left
    simpa only [h, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero, ofReal_re] using Real.sinh_pos_iff.mpr hz
  · right
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_one, mul_zero, add_zero,
      zero_add]
    exact mul_ne_zero (Real.cosh_pos _).ne' (sin_ne_zero_of_abs_lt_pi hy h)

private lemma cosh_sub_one_mem_slitPlane_of_strip {z : ℂ} (hz : 0 < z.re) (hy : |z.im| < π) :
    cosh z - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff, cosh_cartesian]
  by_cases h : z.im = 0
  · left
    simpa [h, Complex.mul_re, sub_pos] using Real.one_lt_cosh.mpr hz.ne'
  · right
    simp only [sub_im, one_im, sub_zero, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
      mul_one, mul_zero, add_zero, zero_add]
    exact mul_ne_zero (Real.sinh_pos_iff.mpr hz).ne' (sin_ne_zero_of_abs_lt_pi hy h)

private def sinhWeight (t : ℂ) : ℂ := (sinh t) ^ (1 / 2 : ℂ)

private lemma hasDerivAt_sinhWeight {t : ℂ} (ht : sinh t ∈ slitPlane) :
    HasDerivAt sinhWeight (sinhWeight t * (cosh t / sinh t) / 2) t := by
  have h := (Complex.hasDerivAt_sinh t).cpow_const (c := (1 / 2 : ℂ)) ht
  rw [Complex.cpow_sub _ _ (slitPlane_ne_zero ht), Complex.cpow_one] at h
  exact h.congr_deriv (by rw [sinhWeight]; ring)

private lemma hasDerivAt_cosh_div_sinh {t : ℂ} (ht : sinh t ≠ 0) :
    HasDerivAt (fun v => cosh v / sinh v) (-1 / sinh t ^ 2) t := by
  have h := (Complex.hasDerivAt_cosh t).div (Complex.hasDerivAt_sinh t) ht
  refine h.congr_deriv ?_
  field_simp [ht]
  linear_combination -(Complex.cosh_sq_sub_sinh_sq t)

private lemma hasDerivAt_deriv_sinhWeight {t : ℂ} (ht : sinh t ∈ slitPlane) :
    HasDerivAt (deriv sinhWeight)
      (sinhWeight t * (1 / 4 - 1 / (4 * sinh t ^ 2))) t := by
  have he : deriv sinhWeight =ᶠ[𝓝 t] fun v => sinhWeight v * (cosh v / sinh v) / 2 := by
    filter_upwards [Complex.continuous_sinh.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds ht)] with v hv
    exact (hasDerivAt_sinhWeight hv).deriv
  have hne := slitPlane_ne_zero ht
  have h := ((hasDerivAt_sinhWeight ht).mul (hasDerivAt_cosh_div_sinh hne)).div_const 2
  refine (h.congr_deriv ?_).congr_of_eventuallyEq he
  field_simp [hne]
  linear_combination 4 * sinhWeight t * Complex.cosh_sq_sub_sinh_sq t

private lemma cosh_weighted_second_derivative {f : ℂ → ℂ} {t : ℂ}
    (ht : sinh t ∈ slitPlane) (hf : AnalyticAt ℂ f (cosh t)) :
    deriv (deriv (fun v => sinhWeight v * f (cosh v))) t =
      sinhWeight t * (sinh t ^ 2 * deriv (deriv f) (cosh t) + 2 * cosh t * deriv f (cosh t) +
        (1 / 4 - 1 / (4 * sinh t ^ 2)) * f (cosh t)) := by
  have hFd (v : ℂ) (hs : sinh v ∈ slitPlane) (ha : AnalyticAt ℂ f (cosh v)) :
      HasDerivAt (fun w => sinhWeight w * f (cosh w))
        (sinhWeight v * (cosh v / sinh v) / 2 * f (cosh v) +
          sinhWeight v * (deriv f (cosh v) * sinh v)) v := by
    exact (hasDerivAt_sinhWeight hs).mul (ha.differentiableAt.hasDerivAt.comp v
      (Complex.hasDerivAt_cosh v))
  have he : deriv (fun v => sinhWeight v * f (cosh v)) =ᶠ[𝓝 t] fun v =>
      deriv sinhWeight v * f (cosh v) + sinhWeight v * (deriv f (cosh v) * sinh v) := by
    filter_upwards [Complex.continuous_sinh.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds ht), Complex.continuous_cosh.continuousAt.preimage_mem_nhds
        hf.eventually_analyticAt] with v hv ha
    rw [(hFd v hv ha).deriv, (hasDerivAt_sinhWeight hv).deriv]
  have h1 := (hasDerivAt_deriv_sinhWeight ht).mul
    (hf.differentiableAt.hasDerivAt.comp t (Complex.hasDerivAt_cosh t))
  have h2 := (hasDerivAt_sinhWeight ht).mul
    ((hf.deriv.differentiableAt.hasDerivAt.comp t (Complex.hasDerivAt_cosh t)).mul
      (Complex.hasDerivAt_sinh t))
  have hne := slitPlane_ne_zero ht
  rw [he.deriv_eq]
  change deriv (deriv sinhWeight * (f ∘ cosh) +
    sinhWeight * ((deriv f ∘ cosh) * sinh)) t = _
  rw [(h1.add h2).deriv, (hasDerivAt_sinhWeight ht).deriv]
  simp only [Pi.mul_apply, Function.comp_apply]
  field_simp [hne]
  ring

private lemma cosh_normal_equation {f : ℂ → ℂ} {u m t : ℂ}
    (ht : sinh t ∈ slitPlane) (hf : AnalyticAt ℂ f (cosh t))
    (hode : (1 - cosh t ^ 2) * iteratedDeriv 2 f (cosh t) -
      2 * cosh t * deriv f (cosh t) + ((u - 1 / 2) * (u - 1 / 2 + 1) -
        m ^ 2 / (1 - cosh t ^ 2)) * f (cosh t) = 0) :
    deriv (deriv (fun v => sinhWeight v * f (cosh v))) t =
      (u ^ 2 + (m ^ 2 - 1 / 4) / sinh t ^ 2) * (sinhWeight t * f (cosh t)) := by
  rw [cosh_weighted_second_derivative ht hf]
  have hh : 1 - cosh t ^ 2 = -(sinh t ^ 2) := by
    linear_combination -(Complex.cosh_sq_sub_sinh_sq t)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hh, div_neg] at hode
  linear_combination (norm := (field_simp [slitPlane_ne_zero ht]; ring))
    -sinhWeight t * hode

-- The transformed equation also holds when the Gamma multiplier vanishes.
set_option linter.unusedVariables false in
/-- The actual principal Legendre functions pull back to the normal action
ODE, on the principal `cosh` chart. Analytic continuation of this identity along
paths avoiding the nonzero `pi*i` poles gives the comparison equation used in
§13. The generic complex simple-pole theorem supplies its progressive-path errors.
Olver, Chapter12 (13.01)–(13.04), pp. 469–470. -/
theorem principal_cosh_normal_equation {u m ξ : ℂ}
    (hξ : 0 < ξ.re) (hξim : |ξ.im| < Real.pi)
    (hregular : DLMF.Legendre.LegendreQRegular (u - 1 / 2) m) :
    let P := fun t : ℂ => (sinh t) ^ (1 / 2 : ℂ) * associatedP (u - 1 / 2) (-m) (cosh t)
    let Q := fun t : ℂ => (sinh t) ^ (1 / 2 : ℂ) * associatedQ (u - 1 / 2) m (cosh t)
    deriv (deriv P) ξ = (u ^ 2 + (m ^ 2 - 1 / 4) / sinh ξ ^ 2) * P ξ ∧
      deriv (deriv Q) ξ = (u ^ 2 + (m ^ 2 - 1 / 4) / sinh ξ ^ 2) * Q ξ := by
  have hS := sinh_mem_slitPlane_of_strip hξ hξim
  have hC := cosh_sub_one_mem_slitPlane_of_strip hξ hξim
  have hP := associatedP_ode (u - 1 / 2) (-m) hC
  rw [neg_sq] at hP
  refine ⟨cosh_normal_equation hS (associatedP_analytic _ _ _ hC) hP, ?_⟩
  let c := cexp (m * π * I) * Gamma (u - 1 / 2 + m + 1)
  have he : (fun t : ℂ => sinhWeight t * associatedQ (u - 1 / 2) m (cosh t)) =
      fun t => c * (sinhWeight t * olverQ (u - 1 / 2) m (cosh t)) := by
    funext t
    rw [associatedQ_def]
    dsimp [c]
    ring
  change deriv (deriv (fun t : ℂ => sinhWeight t * associatedQ _ m (cosh t))) ξ =
    _ * (fun t : ℂ => sinhWeight t * associatedQ _ m (cosh t)) ξ
  rw [he, deriv_const_mul_field', deriv_const_mul_field]
  have hQ := cosh_normal_equation hS (olverQ_analytic _ _ _ hC)
    (olverQ_ode (u - 1 / 2) m hC)
  rw [hQ]
  ring

end DLMF.Legendre.SimplePole
