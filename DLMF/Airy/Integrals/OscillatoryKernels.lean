/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import DLMF.Airy.Basic.Definitions
import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Airy.Integrals.HalfLineLaplace.MellinStieltjesAndTails
import DLMF.Airy.Integrals.RepeatedTailTools
import DLMF.Airy.Basic.Properties
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Iterated oscillatory Airy integrals

Olver, *Asymptotics and Special Functions*, Chapter 9, §8, pp. 342–344:
iterated tails of `Ai(-t)`, their endpoint values and the asymptotic expansion for
an Airy-kernel integral. The decay exponent is the source's equation (8.02).
All tail integrals are ordinary limits of interval integrals, not Bochner integrals
over the entire half-line. The integral and endpoint evaluation use the recursive tails
of DLMF 9.10.22. For the weighted integral, integration by parts combines the decay
of the Airy tails with the growth estimates for the weight's derivatives. After each
integration by parts the remainder is a uniformly bounded integral against a weighted tail.
-/

public section

open Filter Set Asymptotics MeasureTheory Complex DLMF.Core
open scoped Topology Real ContDiff

noncomputable section

namespace DLMF.Airy

/-- Olver, Chapter 9, §8.1, p. 342: `A₀(v)=Ai(-v)` and
`A_{n+1}(v)=∫_v^∞ A_n(t) dt`, with an ordinary oscillatory improper integral.
Existence of each limit is asserted separately. -/
@[expose]
def oscillatoryTail : ℕ → ℝ → ℂ
  | 0 => fun v => airyAi (-(v : ℂ))
  | n + 1 => fun v => improperAtTop (oscillatoryTail n) v

/-- The initial oscillatory kernel, Olver, Chapter 9, §8.1. -/
@[simp] theorem oscillatoryTail_zero (v : ℝ) :
    oscillatoryTail 0 v = airyAi (-(v : ℂ)) := rfl

/-- The iterated-tail equation, Olver, Chapter 9, §8.1, p. 342. -/
theorem oscillatoryTail_add_one (n : ℕ) (v : ℝ) :
    oscillatoryTail (n + 1) v = improperAtTop (oscillatoryTail n) v := rfl

/-- The two recursive tail conventions agree. -/
private lemma oscillatoryTail_eq_airyRepeatedTail (n : ℕ) :
    oscillatoryTail n = airyRepeatedTail n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext v
      change improperAtTop (oscillatoryTail n) v = improperAtTop (airyRepeatedTail n) v
      rw [ih]

/-- Olver, Chapter 9, §8.1, pp. 342–343: each iterated oscillatory tail exists
as an ordinary improper integral. -/
theorem hasIntegralAtTop_oscillatoryTail (n : ℕ) (v : ℝ) :
    HasIntegralAtTop (oscillatoryTail n) v (oscillatoryTail (n + 1) v) := by
  rw [oscillatoryTail_eq_airyRepeatedTail, oscillatoryTail_eq_airyRepeatedTail]
  exact hasIntegralAtTop_airyRepeatedTail n v

/-- Olver, Chapter 9, (8.02), p. 343: the `n`th oscillatory Airy tail has order
`v^(-n/2-1/4)` for `n≥1`. -/
theorem isBigO_oscillatoryTail (n : ℕ) (hn : 1 ≤ n) :
    oscillatoryTail n =O[atTop] (fun v : ℝ => v ^ (-(n : ℝ) / 2 - 1 / 4)) := by
  rw [oscillatoryTail_eq_airyRepeatedTail]
  exact isBigO_airyRepeatedTail hn

/-- Olver, Chapter 9, §8.2, p. 344: the endpoint values of the iterated Airy
tails, expressed with the reciprocal Gamma factor. -/
theorem oscillatoryTail_zero_arg (n : ℕ) (hn : 1 ≤ n) :
    oscillatoryTail n 0 =
      (2 * Real.cos (((n : ℝ) - 1) * Real.pi / 3) /
        (3 : ℝ) ^ (((n : ℝ) + 2) / 3) : ℝ) *
          (Complex.Gamma (((n : ℂ) + 2) / 3))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := (airyAi_repeated_integrals (n := k + 1) (by omega)).limUnder_eq
  rw [Nat.add_sub_cancel] at h
  change improperAtTop (airyRepeatedTail k) 0 = _ at h
  rw [oscillatoryTail_eq_airyRepeatedTail]
  change improperAtTop (airyRepeatedTail k) 0 = _
  rw [h, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
    Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_ofNat]
  push_cast
  rw [show ((k : ℂ) + 1) / 3 + 2 / 3 = ((k : ℂ) + 1 + 2) / 3 by ring,
    add_sub_cancel_right, div_mul_eq_div_div, div_eq_mul_inv]

/-- The first Airy tail under a fixed positive scaling has order `t^(-3/4)`. -/
private lemma isBigO_firstTail_scaled {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ => AiryTail.value 1 (x * t)) =O[atTop] (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) := by
  have h := (AiryTail.isBigO_value_succ 0).comp_tendsto (tendsto_id.const_mul_atTop hx)
  have h' : (fun t : ℝ => (x * t) ^ (-(3 / 4) : ℝ)) =O[atTop]
      (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) := by
    refine ((isBigO_refl (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) atTop).const_mul_left
      (x ^ (-(3 / 4) : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Real.mul_rpow hx.le ht).symm
  exact (h.congr (fun _ => rfl) (fun t => by norm_num)).trans h'

/-- Olver, Chapter 9, §8.1, p. 343: the Airy-kernel integral is an ordinary
convergent improper integral under the source's derivative-growth assumptions. -/
theorem hasIntegralAtTop_airyAi_neg_mul {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (hderiv : ∀ n : ℕ, 1 ≤ n → ∃ δ : ℝ, 0 < δ ∧
      (fun v => iteratedDeriv n f v) =O[atTop]
        (fun v : ℝ => v ^ ((2 * (n : ℝ) - 3 - δ) / 4)))
    {x : ℝ} (hx : 0 < x) :
    HasIntegralAtTop (fun v => airyAi (-((x * v : ℝ) : ℂ)) * f v) 0
      (improperAtTop (fun v => airyAi (-((x * v : ℝ) : ℂ)) * f v) 0) := by
  let d := iteratedDerivWithin 1 f (Ici 0)
  let A := fun t : ℝ => AiryTail.value 1 (x * t)
  let F := fun t : ℝ => airyAi (-((x * t : ℝ) : ℂ)) * f t
  let Q := fun t : ℝ => A t * d t
  have hdiff : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := by
    have ht' : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hc := hf.contDiffAt ht'
    unfold d
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hc.of_le (by norm_num)) ht.le,
      iteratedDeriv_one]
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hc : ContinuousOn d (Ici 0) := hf.continuousOn_iteratedDerivWithin (by simp) hdiff
  obtain ⟨δ, hδ, hD⟩ := hderiv 1 le_rfl
  have hdO : d =O[atTop] (fun t : ℝ => t ^ ((-1 - δ) / 4)) := by
    refine hD.congr' ?_ (Eventually.of_forall fun t => by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [iteratedDeriv_one] using (hd t ht).deriv
  have hAl : A =O[atTop] (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) :=
    isBigO_firstTail_scaled hx
  have hdL : d =o[atTop] (fun t : ℝ => t ^ ((3 / 4 : ℝ) - 1)) :=
    hdO.trans_isLittleO (TauCeti.isLittleO_rpow_rpow_atTop (by linarith))
  have hfL := IsLittleO.of_hasDerivAt_rpow (by norm_num : (0 : ℝ) < 3 / 4) hd hc hdL
  have haf : Tendsto (fun t : ℝ => A t * f t) atTop (𝓝 0) := by
    have h := hAl.mul_isLittleO hfL
    have h' : (fun t : ℝ => A t * f t) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      refine h.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    exact h'.tendsto_zero_of_tendsto tendsto_const_nhds
  have hA (t : ℝ) : HasDerivAt A (-((x : ℂ) * airyAi (-((x * t : ℝ) : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ => x * s) x t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul x
    have h := (AiryTail.hasDerivAt_value_succ 0 (x * t)).scomp t hlin
    simpa only [A, Nat.zero_add, Function.comp_def, AiryTail.value_zero, smul_neg,
      Complex.real_smul] using h
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hQc : ContinuousOn Q (Ici 0) := hAc.continuousOn.mul hc
  have hFc : ContinuousOn F (Ici 0) := by
    have hA := differentiable_airyAi.continuous
    exact (by fun_prop : Continuous fun t : ℝ => airyAi (-((x * t : ℝ) : ℂ))).continuousOn.mul
      hf.continuousOn
  have hQO : Q =O[atTop] (fun t : ℝ => t ^ (-1 - δ / 4)) := by
    refine (hAl.mul hdO).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hi : IntegrableOn Q (Ici 0) := hQc.locallyIntegrableOn measurableSet_Ici
    |>.integrableOn_of_isBigO_atTop hQO
      ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) one_pos⟩
  have hibr (b : ℝ) (hb : 0 ≤ b) :
      (∫ t in 0..b, F t) = (∫ t in 0..b, Q t) / (x : ℂ) -
        (A b * f b) / (x : ℂ) + (A 0 * f 0) / (x : ℂ) := by
    have hFi : IntervalIntegrable F volume 0 b :=
      (hFc.mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hQi : IntervalIntegrable Q volume 0 b :=
      (hQc.mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 b) :
        HasDerivAt (fun s : ℝ => A s * f s) (-(x : ℂ) * F t + Q t) t := by
      apply ((hA t).mul (hd t ht.1)).congr_deriv
      dsimp [F, Q]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      ((hAc.continuousOn.mul hf.continuousOn).mono Icc_subset_Ici_self) hDeriv
      ((hFi.const_mul (-(x : ℂ))).add hQi)
    simp only [Pi.mul_apply, intervalIntegral.integral_add (hFi.const_mul (-(x : ℂ))) hQi,
      intervalIntegral.integral_const_mul] at h
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
    linear_combination -h
  have hlim : Tendsto (fun b : ℝ => ∫ t in 0..b, F t) atTop
      (𝓝 ((∫ t in Ioi 0, Q t) / (x : ℂ) + (A 0 * f 0) / (x : ℂ))) := by
    have h := ((intervalIntegral_tendsto_integral_Ioi 0
      (hi.mono_set Ioi_subset_Ici_self) tendsto_id).div_const (x : ℂ)).sub
        (haf.div_const (x : ℂ)) |>.add_const ((A 0 * f 0) / (x : ℂ))
    have h' := h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun b hb => (hibr b hb).symm)
    simpa only [zero_div, sub_zero] using h'
  have h := hlim.limUnder_eq
  change improperAtTop F 0 = _ at h
  change HasIntegralAtTop F 0 (improperAtTop F 0)
  rw [h]
  exact ⟨fun _ hb => (hFc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb, hlim⟩

/-- The finite-contour realization of the tails agrees with the recursive improper integrals. -/
private lemma oscillatoryTail_eq_value (n : ℕ) : oscillatoryTail n = AiryTail.value n := by
  induction n with
  | zero => rw [AiryTail.value_zero]; rfl
  | succ n ih =>
    funext t
    have h := (hasIntegralAtTop_oscillatoryTail n t).tendsto
    rw [ih] at h
    exact tendsto_nhds_unique h (AiryTail.hasIntegralAtTop_value n t).tendsto

/-- The derivative of a positive-order tail is the negative of the preceding tail. -/
private lemma hasDerivAt_oscillatoryTail_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (oscillatoryTail (n + 1)) (-oscillatoryTail n t) t := by
  simp only [oscillatoryTail_eq_value]
  exact AiryTail.hasDerivAt_value_succ n t

/-- Every repeated tail is continuous. -/
private lemma continuous_oscillatoryTail (n : ℕ) : Continuous (oscillatoryTail n) := by
  cases n with
  | zero =>
    simp only [oscillatoryTail_eq_value, AiryTail.value_zero]
    exact differentiable_airyAi.continuous.comp continuous_ofReal.neg
  | succ n =>
    exact continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_oscillatoryTail_succ n t).continuousAt

/-- The positive-order tails obey a power bound up to and including the origin. -/
private lemma exists_norm_oscillatoryTail_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖oscillatoryTail (n + 1) t‖ ≤
      C * max 1 t ^ (-(n : ℝ) / 2 - 3 / 4) := by
  let p : ℝ := -(n : ℝ) / 2 - 3 / 4
  have hp : p ≤ 0 := by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hO : oscillatoryTail (n + 1) =O[atTop] (fun t : ℝ => t ^ p) := by
    rw [oscillatoryTail_eq_value]
    exact AiryTail.isBigO_value_succ n
  obtain ⟨K, hK, hKb⟩ := hO.exists_pos
  obtain ⟨r, hr⟩ := eventually_atTop.mp hKb.bound
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (continuous_oscillatoryTail (n + 1)).continuousOn
  let C := max K (B / R ^ p)
  have hC : 0 ≤ C := hK.le.trans (le_max_left _ _)
  refine ⟨C, hC, fun t ht => ?_⟩
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  rcases le_total R t with hRt | htR
  · have htr := (le_max_right (1 : ℝ) r).trans hRt
    have ht1 := hR.trans hRt
    rw [max_eq_right ht1]
    exact (hr t htr).trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht p)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht p))
  · calc
      _ ≤ B := hB t ⟨ht, htR⟩
      _ ≤ C * R ^ p := (div_le_iff₀ hRp).mp (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
          (max_le hR htR) hp) hC

/-- A positive-order weighted Airy tail is absolutely integrable and its integral is
bounded uniformly under scalings `x ≥ 1`. -/
private lemma exists_integral_norm_oscillatoryTail_mul_le {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0)) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : (iteratedDerivWithin (n + 1) f (Ici 0)) =O[atTop]
      (fun t : ℝ => t ^ ((2 * ((n + 1 : ℕ) : ℝ) - 3 - δ) / 4))) :
    ∃ C : ℝ, ∀ x ≥ 1,
      IntegrableOn (fun t => oscillatoryTail (n + 1) (x * t) *
        iteratedDerivWithin (n + 1) f (Ici 0) t) (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ), oscillatoryTail (n + 1) (x * t) *
        iteratedDerivWithin (n + 1) f (Ici 0) t‖ ≤ C := by
  let d := iteratedDerivWithin (n + 1) f (Ici 0)
  let p : ℝ := -(n : ℝ) / 2 - 3 / 4
  have hp : p ≤ 0 := by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : ContinuousOn d (Ici 0) :=
    hf.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Ici 0)
  obtain ⟨K, hK, htail⟩ := exists_norm_oscillatoryTail_le n
  let F : ℝ → ℝ := fun t => K * max 1 t ^ p
  let G : ℝ → ℝ := fun t => F t * ‖d t‖
  have hFc : Continuous F :=
    continuous_const.mul ((continuous_const.max continuous_id).rpow_const
      (fun t => Or.inl ((zero_lt_one.trans_le (le_max_left (1 : ℝ) t)).ne')))
  have hGc : ContinuousOn G (Ici 0) := hFc.continuousOn.mul hd.norm
  have hFO : F =O[atTop] (fun t : ℝ => t ^ p) := by
    apply ((isBigO_refl (fun t : ℝ => t ^ p) atTop).const_mul_left K).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using by simp only [F, max_eq_right ht]
  have hGO : G =O[atTop] (fun t : ℝ => t ^ (-1 - δ / 4)) := by
    refine (hFO.mul hderiv.norm_left).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hGi : IntegrableOn G (Ioi 0) :=
    (hGc.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop hGO
      ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) one_pos⟩).mono_set
      Ioi_subset_Ici_self
  refine ⟨∫ t in Ioi (0 : ℝ), G t, fun x hx => ?_⟩
  let Q : ℝ → ℂ := fun t => oscillatoryTail (n + 1) (x * t) * d t
  have hQc : ContinuousOn Q (Ioi 0) :=
    ((continuous_oscillatoryTail _).comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hd.mono Ioi_subset_Ici_self)
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖Q t‖ ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hxt : 0 ≤ x * t := mul_nonneg (zero_lt_one.trans_le hx).le ht0.le
    have hmax : max 1 t ≤ max 1 (x * t) :=
      max_le_max le_rfl (le_mul_of_one_le_left ht0.le hx)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((htail _ hxt).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (zero_lt_one.trans_le (le_max_left _ _)) hmax hp) hK)) (norm_nonneg _)
  exact ⟨hGi.mono' (hQc.aestronglyMeasurable measurableSet_Ioi) hle,
    norm_integral_le_of_norm_le hGi hle⟩

/-- Olver, Chapter 9, §8.1, p. 343: the full expansion of an oscillatory
Airy-kernel integral. The growth bound is `v^((2n-3-δₙ)/4)` for each derivative
of positive order, as in the source. -/
theorem airyAi_neg_kernel_expansion {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (hderiv : ∀ n : ℕ, 1 ≤ n → ∃ δ : ℝ, 0 < δ ∧
      (fun v => iteratedDeriv n f v) =O[atTop]
        (fun v : ℝ => v ^ ((2 * (n : ℝ) - 3 - δ) / 4))) :
    Asymptotics.HasAsymptoticExpansion atTop
      (fun (n : ℕ) (v : ℝ) => ((v : ℂ) ^ (n + 1))⁻¹)
      (fun n => oscillatoryTail (n + 1) 0 * iteratedDerivWithin n f (Ici 0) 0)
      (fun x => improperAtTop (fun v => airyAi (-((x * v : ℝ) : ℂ)) * f v) 0) := by
  let d (n : ℕ) := iteratedDerivWithin n f (Ici 0)
  let w (n : ℕ) (x t : ℝ) := oscillatoryTail n (x * t) * d n t
  let J (n : ℕ) (x : ℝ) := improperAtTop (w n x) 0
  let c (n : ℕ) := oscillatoryTail (n + 1) 0 * d n 0
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici _
  have hd (n : ℕ) : ContinuousOn (d n) (Ici 0) :=
    hf.continuousOn_iteratedDerivWithin (by simp) hU
  have hD (n : ℕ) (t : ℝ) (ht : 0 < t) : HasDerivAt (d n) (d (n + 1) t) t := by
    have hdiff : DifferentiableAt ℝ (d n) t :=
      ((hf.differentiableOn_iteratedDerivWithin (m := n)
        (by exact_mod_cast WithTop.coe_lt_top n) hU) t ht.le).differentiableAt (Ici_mem_nhds ht)
    simpa only [d, iteratedDerivWithin_succ, hdiff.derivWithin (hU t ht.le)] using
      hdiff.hasDerivAt
  have hdO (n : ℕ) (hn : 1 ≤ n) : ∃ δ : ℝ, 0 < δ ∧
      d n =O[atTop] (fun t : ℝ => t ^ ((2 * (n : ℝ) - 3 - δ) / 4)) := by
    obtain ⟨δ, hδ, hO⟩ := hderiv n hn
    refine ⟨δ, hδ, hO.congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (iteratedDerivWithin_eq_iteratedDeriv hU
      ((hf.contDiffAt (Ici_mem_nhds ht)).of_le (by simp)) ht.le).symm
  have hb (n : ℕ) : ∃ C : ℝ, ∀ x ≥ 1,
      IntegrableOn (w (n + 1) x) (Ioi 0) ∧
        ‖∫ t in Ioi (0 : ℝ), w (n + 1) x t‖ ≤ C := by
    obtain ⟨δ, hδ, hO⟩ := hdO (n + 1) (by omega)
    exact exists_integral_norm_oscillatoryTail_mul_le hf n hδ hO
  have hw (n : ℕ) (x : ℝ) : ContinuousOn (w n x) (Ici 0) :=
    ((continuous_oscillatoryTail n).comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hd n)
  have hlimit_succ (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
      Tendsto (fun R : ℝ => ∫ t in 0..R, w (n + 1) x t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), w (n + 1) x t)) := by
    obtain ⟨_, hC⟩ := hb n
    exact intervalIntegral_tendsto_integral_Ioi 0 (hC x hx).1 tendsto_id
  have hlim (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
      Tendsto (fun R : ℝ => ∫ t in 0..R, w n x t) atTop (𝓝 (J n x)) := by
    cases n with
    | zero =>
      simpa only [J, w, d, iteratedDerivWithin_zero, oscillatoryTail_zero] using
        (hasIntegralAtTop_airyAi_neg_mul hf hderiv (zero_lt_one.trans_le hx)).tendsto
    | succ n =>
      have h := hlimit_succ n hx
      rw [← h.limUnder_eq] at h
      exact h
  have hbound (n : ℕ) : ∃ C : ℝ, ∀ x ≥ 1, ‖J (n + 1) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb n
    refine ⟨C, fun x hx => ?_⟩
    have hJ : J (n + 1) x = ∫ t in Ioi (0 : ℝ), w (n + 1) x t :=
      (hlimit_succ n hx).limUnder_eq
    rw [hJ]
    exact (hC x hx).2
  have hboundary (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
      Tendsto (fun t : ℝ => oscillatoryTail (n + 1) (x * t) * d n t) atTop (𝓝 0) := by
    let p : ℝ := -(n : ℝ) / 2 - 3 / 4
    have hp : p ≤ 0 := by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨K, hK0, hK⟩ := exists_norm_oscillatoryTail_le n
    have hscale : (fun t : ℝ => oscillatoryTail (n + 1) (x * t)) =O[atTop]
        (fun t : ℝ => t ^ p) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have htpos := zero_lt_one.trans_le ht
      have htx : t ≤ x * t := le_mul_of_one_le_left htpos.le hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg htpos.le p)]
      exact (hK _ (htpos.le.trans htx)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos htpos (le_max_of_le_right htx) hp) hK0)
    suffices h : (fun t : ℝ => oscillatoryTail (n + 1) (x * t) * d n t) =o[atTop]
        (fun _ : ℝ => (1 : ℝ)) from h.tendsto_zero_of_tendsto tendsto_const_nhds
    cases n with
    | zero =>
      obtain ⟨δ, hδ, hO⟩ := hdO 1 le_rfl
      have hdL : d 1 =o[atTop] (fun t : ℝ => t ^ ((3 / 4 : ℝ) - 1)) :=
        hO.trans_isLittleO (TauCeti.isLittleO_rpow_rpow_atTop (by push_cast; linarith))
      have hL := IsLittleO.of_hasDerivAt_rpow (by norm_num : (0 : ℝ) < 3 / 4)
        (hD 0) (hd 1) hdL
      refine (hscale.mul_isLittleO hL).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      simp only [p, Nat.cast_zero, neg_zero, zero_div, zero_sub, neg_add_cancel, Real.rpow_zero]
    | succ n =>
      obtain ⟨δ, hδ, hO⟩ := hdO (n + 1) (by omega)
      have hLt : (fun t : ℝ => t ^ (-3 / 2 - δ / 4)) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
        (TauCeti.isLittleO_rpow_rpow_atTop (show -3 / 2 - δ / 4 < (0 : ℝ) by linarith)).congr
          (fun _ => rfl) Real.rpow_zero
      refine ((hscale.mul hO).congr' EventuallyEq.rfl ?_).trans_isLittleO hLt
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      congr 1
      dsimp only [p]
      ring
  have hrec (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
      J n x = (c n + J (n + 1) x) / (x : ℂ) := by
    let A : ℝ → ℂ := fun t => oscillatoryTail (n + 1) (x * t)
    have hA (t : ℝ) : HasDerivAt A (-(x : ℂ) * oscillatoryTail n (x * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => x * s) x t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul x
      simpa only [A, Function.comp_def, Complex.real_smul, mul_neg, neg_mul] using
        (hasDerivAt_oscillatoryTail_succ n (x * t)).scomp t hlin
    have hAc : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
    have hpart (b : ℝ) (hb : 0 ≤ b) :
        -(x : ℂ) * (∫ t in 0..b, w n x t) + (∫ t in 0..b, w (n + 1) x t) =
        A b * d n b - c n := by
      have hder (t : ℝ) (ht : t ∈ Ioo 0 b) :
          HasDerivAt (fun s => A s * d n s)
            (-(x : ℂ) * w n x t + w (n + 1) x t) t :=
        ((hA t).mul (hD n t ht.1)).congr_deriv (by simp only [w, A, mul_assoc])
      have hint (k : ℕ) : IntervalIntegrable (w k x) volume 0 b :=
        ((hw k x).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
      have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
        ((hAc.continuousOn.mul (hd n)).mono Icc_subset_Ici_self) hder
        (((hint n).const_mul (-(x : ℂ))).add (hint (n + 1)))
      simpa only [Pi.add_apply, Pi.mul_apply,
        intervalIntegral.integral_add ((hint n).const_mul (-(x : ℂ))) (hint (n + 1)),
        intervalIntegral.integral_const_mul, A, mul_zero, c] using h_int
    have hL := ((hlim n hx).const_mul (-(x : ℂ))).add (hlim (n + 1) hx)
    have hR := (hboundary n hx).sub_const (c n)
    have hev : (fun b : ℝ => -(x : ℂ) * (∫ t in 0..b, w n x t) +
        (∫ t in 0..b, w (n + 1) x t)) =ᶠ[atTop] (fun b => A b * d n b - c n) :=
      (eventually_ge_atTop (0 : ℝ)).mono hpart
    have he := tendsto_nhds_unique hL (hR.congr' hev.symm)
    apply (eq_div_iff (ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne')).mpr
    linear_combination -he
  have hfinite {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
      J 0 x - ∑ k ∈ Finset.range N, ((x : ℂ) ^ (k + 1))⁻¹ * c k =
        ((x : ℂ) ^ N)⁻¹ * J N x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, hrec N hx, pow_succ, mul_inv, div_eq_mul_inv]
      ring
  intro N
  obtain ⟨C, hC⟩ := hbound N
  refine IsBigO.of_bound (‖c N‖ + C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h0 : J 0 x =
      improperAtTop (fun v => airyAi (-((x * v : ℝ) : ℂ)) * f v) 0 := by
    simp only [J, w, d, iteratedDerivWithin_zero, oscillatoryTail_zero]
  simp only [smul_eq_mul, ← h0]
  rw [hfinite hx N, hrec N hx, div_eq_mul_inv, ← mul_assoc, mul_right_comm,
    ← mul_inv, ← pow_succ, norm_mul, mul_comm (‖((x : ℂ) ^ (N + 1))⁻¹‖)]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add_right (hC x hx) _)) (norm_nonneg _)

end DLMF.Airy
