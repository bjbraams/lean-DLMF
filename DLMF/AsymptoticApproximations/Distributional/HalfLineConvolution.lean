/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Convolution on the positive half-line (DLMF §2.6(iii))

The Riemann–Liouville integral is convolution with the power kernel divided by
the Gamma factor. The convolution of the power kernel with an inverse power
has the usual integrability range at the two endpoints.

In the algebra `K⁺`, the representative `(n, f)` denotes the `n`th distributional
derivative of the locally integrable function f extended by zero to the negative
half-line. The convolution of two representatives is commutative and independent of
their choice. For each compactly supported test function, the proof truncates both
factors and uses Mathlib's associativity and differentiation of ordinary convolution.

## Main results

* `riemannLiouvilleIntegral_eq_convolution` gives DLMF 2.6.35.
* `integrableOn_powKernel_mul_rpow_iff` proves DLMF 2.6.36 via TauCeti's beta integral.
* `halfLineConvolution_comm` and `kPlusPairing_convolution_congr` give DLMF 2.6.37.
-/

public noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.6.35: `I^μ f(x) = Γ(μ)⁻¹ (t^{μ-1} ∗ f)(x)`. -/
@[dlmf 2.6.E35]
theorem riemannLiouvilleIntegral_eq_convolution (μ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegral μ f x =
      (Real.Gamma μ : ℂ)⁻¹ * halfLineConvolution (rpowKernel μ) f x := rfl

/-- DLMF 2.6.36: for `x > 0`, `μ > 0`, `0 < α ≤ 1` and `s = 0, 1, 2, …`, the convolution
integral `∫₀^x (x-t)^{μ-1} t^{-s-α} dt` exists in the usual (Lebesgue) sense exactly when
`s = 0` and `α < 1`. -/
@[dlmf 2.6.E36]
theorem integrableOn_powKernel_mul_rpow_iff {x μ α : ℝ} (hx : 0 < x) (hμ : 0 < μ) (hα : 0 < α)
    (s : ℕ) :
    IntegrableOn (fun t : ℝ => (x - t) ^ (μ - 1) * t ^ (-(s : ℝ) - α)) (Ioo 0 x) ↔
      s = 0 ∧ α < 1 := by
  let F : ℝ → ℝ := fun t => (x - t) ^ (μ - 1) * t ^ (-(s : ℝ) - α)
  have hscale : IntegrableOn F (Ioo 0 x) ↔
      IntegrableOn (fun t => F (x * t)) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le,
      ← IntervalIntegrable.comp_mul_left_iff hx.ne',
      zero_div, div_self hx.ne', intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  change IntegrableOn F (Ioo 0 x) ↔ _
  rw [hscale]
  have heq : EqOn (fun t => F (x * t))
      (fun t : ℝ => (x ^ (μ - 1) * x ^ (-(s : ℝ) - α)) *
        (t ^ ((1 - (s : ℝ) - α) - 1) * (1 - t) ^ (μ - 1))) (Ioo 0 1) := by
    intro t ht
    have ht1 : t < 1 := ht.2
    dsimp [F]
    rw [show x - x * t = x * (1 - t) by ring,
      Real.mul_rpow hx.le (by linarith : 0 ≤ 1 - t), Real.mul_rpow hx.le ht.1.le]
    rw [show 1 - (s : ℝ) - α - 1 = -(s : ℝ) - α by ring]
    ring
  rw [integrableOn_congr_fun heq measurableSet_Ioo, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (Real.rpow_pos_of_pos hx _).ne'
        (Real.rpow_pos_of_pos hx _).ne')), ← IntegrableOn,
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  constructor
  · rintro ⟨h, _⟩
    have hs : s = 0 := by
      by_contra hs
      have hs' : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
      linarith
    refine ⟨hs, ?_⟩
    simp only [hs, Nat.cast_zero, sub_zero] at h
    linarith
  · rintro ⟨rfl, hα'⟩
    exact ⟨by simpa using hα', hμ⟩

/-- DLMF 2.6.iii: the convolution of `K⁺` is commutative on representatives,
`f ∗ g = g ∗ f`. -/
@[dlmf 2.6.iii]
theorem halfLineConvolution_comm (f g : ℝ → ℂ) (x : ℝ) :
    halfLineConvolution f g x = halfLineConvolution g f x := by
  unfold halfLineConvolution
  have h := intervalIntegral.integral_comp_sub_left (fun u => g (x - u) * f u) x (a := 0)
    (b := x)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [← h]
  congr 1
  ext t
  ring

open scoped Convolution

/-- Iterated real derivatives preserve smoothness and do not enlarge the support. -/
private lemma IsCompactTest.iteratedDeriv {φ : ℝ → ℂ} (hφ : IsCompactTest φ) (j : ℕ) :
    IsCompactTest (iteratedDeriv j φ) ∧ tsupport (iteratedDeriv j φ) ⊆ tsupport φ := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero, subset_rfl, and_true]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨⟨(contDiff_infty_iff_deriv.mp ih.1.1).2, ih.1.2.deriv⟩,
      tsupport_deriv_subset.trans ih.2⟩

/-- Smooth compactly supported kernels retain their derivative order under convolution. -/
private lemma iteratedDeriv_convolution_mul_right {f φ : ℝ → ℂ}
    (hf : LocallyIntegrable f) (hφ : IsCompactTest φ) (n : ℕ) :
    iteratedDeriv n (f ⋆[ContinuousLinearMap.mul ℝ ℂ] φ) =
      f ⋆[ContinuousLinearMap.mul ℝ ℂ] (iteratedDeriv n φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ (n := n)]
    exact funext fun x =>
      (((hφ.iteratedDeriv n).1.2).hasDerivAt_convolution_right
        (ContinuousLinearMap.mul ℝ ℂ) hf ((hφ.iteratedDeriv n).1.1.of_le (by simp)) x).deriv

/-- Truncating both factors above the cutoff preserves their half-line convolution below it. -/
private lemma halfLineConvolution_eq_convolution_indicator (f g : ℝ → ℂ) {R x : ℝ}
    (hx : x ∈ Ioc 0 R) :
    halfLineConvolution f g x =
      ((Ioc 0 R).indicator f ⋆[ContinuousLinearMap.mul ℝ ℂ] (Ioc 0 R).indicator g) x := by
  rw [halfLineConvolution_comm, halfLineConvolution, intervalIntegral.integral_of_le hx.1.le,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioo (0 : ℝ) x
  · have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.le.trans hx.2⟩
    have hxt : x - t ∈ Ioc 0 R := ⟨sub_pos.mpr ht.2, by linarith [hx.2, ht.1]⟩
    simp only [indicator_of_mem ht, indicator_of_mem htR, indicator_of_mem hxt,
      ContinuousLinearMap.mul_apply', mul_comm]
  · rw [indicator_of_notMem ht, ContinuousLinearMap.mul_apply']
    by_cases htR : t ∈ Ioc (0 : ℝ) R
    · have hxt : x - t ∉ Ioc (0 : ℝ) R := by
        intro h
        exact ht ⟨htR.1, sub_pos.mp h.1⟩
      rw [indicator_of_notMem hxt, mul_zero]
    · rw [indicator_of_notMem htR, zero_mul]

/-- Evaluate the convolution pairing by testing one factor against the convolution
of the test function and the reflected truncation of the other factor. -/
private lemma kPlusPairing_convolution_eq_pairing {f g φ : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R))
    (hφ : IsCompactTest φ) {R : ℝ} (hR : 0 < R) (hφR : tsupport φ ⊆ Iic R)
    (n m : ℕ) :
    let G := (Ioc 0 R).indicator g
    let ψ := (fun t => G (-t)) ⋆[ContinuousLinearMap.mul ℝ ℂ] (iteratedDeriv m φ)
    IsCompactTest ψ ∧ kPlusPairing (n + m) (halfLineConvolution f g) φ =
      (-1 : ℂ) ^ m * kPlusPairing n f ψ := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let F := (Ioc 0 R).indicator f
  let G := (Ioc 0 R).indicator g
  let D := iteratedDeriv (n + m) φ
  let Gᵣ (t : ℝ) := G (-t)
  let Dᵣ (t : ℝ) := D (-t)
  let ψ := Gᵣ ⋆[L] (iteratedDeriv m φ)
  have hF : Integrable F := (hf R hR).integrable_indicator measurableSet_Ioc
  have hG : Integrable G := (hg R hR).integrable_indicator measurableSet_Ioc
  have hGᵣ : Integrable Gᵣ := hG.comp_neg
  have hDeriv (j : ℕ) := (hφ.iteratedDeriv j).2
  have hD (j : ℕ) := (hφ.iteratedDeriv j).1
  have hDᵣ : IsCompactTest Dᵣ :=
    ⟨(hD (n + m)).1.comp contDiff_neg,
      (hD (n + m)).2.comp_homeomorph (Homeomorph.neg ℝ)⟩
  have hGᵣc : HasCompactSupport Gᵣ := by
    change HasCompactSupport (G ∘ (Homeomorph.neg ℝ))
    apply HasCompactSupport.comp_homeomorph _ (Homeomorph.neg ℝ)
    refine (isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_Icc)
    intro t ht
    by_contra ht'
    exact ht (indicator_of_notMem (fun h => ht' (Ioc_subset_Icc_self h)) _)
  have hψ : IsCompactTest ψ :=
    ⟨(hD m).2.contDiff_convolution_right L hGᵣ.locallyIntegrable (hD m).1,
      hGᵣc.convolution L (hD m).2⟩
  have horder : iteratedDeriv n (iteratedDeriv m φ) = D := by
    dsimp only [D]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hψDeriv : iteratedDeriv n ψ = Gᵣ ⋆[L] D := by
    rw [iteratedDeriv_convolution_mul_right hGᵣ.locallyIntegrable (hD m) n, horder]
  have hswap (t : ℝ) : (G ⋆[L] Dᵣ) (-t) = (Gᵣ ⋆[L] D) t := by
    simp only [convolution_def, L, ContinuousLinearMap.mul_apply', Gᵣ, Dᵣ, neg_sub,
      sub_neg_eq_add]
    rw [← integral_neg_eq_self (fun s => G s * D (s + t))]
    simp only [sub_eq_add_neg, add_comm]
  have hcut : (∫ t in Ioi (0 : ℝ), halfLineConvolution f g t * D t) =
      ∫ t, (F ⋆[L] G) t * D t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
      by_cases htR : t ≤ R
      · rw [halfLineConvolution_eq_convolution_indicator f g ⟨ht, htR⟩]
      · have hz : D t = 0 := image_eq_zero_of_notMem_tsupport
          (fun he => htR (hφR (hDeriv (n + m) he)))
        simp only [hz, mul_zero]
    · rw [indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]
      have hzero : (F ⋆[L] G) t = 0 := by
        rw [convolution_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards with s
        by_cases hs : s ∈ Ioc (0 : ℝ) R
        · have hn : t - s ∉ Ioc (0 : ℝ) R := fun h => ht (by linarith [h.1, hs.1])
          simp only [G, indicator_of_notMem hn, map_zero, Pi.zero_apply]
        · simp only [F, indicator_of_notMem hs, map_zero, zero_apply, Pi.zero_apply]
      rw [hzero, zero_mul]
  obtain ⟨C, hC⟩ := hDᵣ.1.continuous.norm.bddAbove_range_of_hasCompactSupport hDᵣ.2.norm
  have hi := (hF.convolution_integrand L hG).mul_bdd
    (hDᵣ.1.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
    (Eventually.of_forall fun p : ℝ × ℝ => hC ⟨0 - p.1, rfl⟩)
  have hAssoc := convolution_assoc' L L L L (fun a b c => mul_assoc a b c)
    (x₀ := 0) (hF.ae_convolution_exists L hG)
    (Eventually.of_forall (hDᵣ.2.convolutionExists_right L hG.locallyIntegrable hDᵣ.1.continuous))
    (hi.congr (Eventually.of_forall fun p => by
      change L (F p.2) (G (p.1 - p.2)) * Dᵣ (0 - p.1) =
        L (F p.2) (L (G (p.1 - p.2)) (Dᵣ (0 - p.1)))
      exact mul_assoc _ _ _))
  simp only [convolution_def (x := (0 : ℝ)), L, ContinuousLinearMap.mul_apply', zero_sub,
    Dᵣ, neg_neg, hswap] at hAssoc
  have hrestrict : (∫ t, F t * (Gᵣ ⋆[L] D) t) =
      ∫ t in Ioi (0 : ℝ), f t * (Gᵣ ⋆[L] D) t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioc (0 : ℝ) R
    · rw [show F t = f t from indicator_of_mem ht _, indicator_of_mem ht.1]
    · rw [show F t = 0 from indicator_of_notMem ht _, zero_mul]
      by_cases ht₀ : 0 < t
      · rw [indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht₀)]
        have hz : (Gᵣ ⋆[L] D) t = 0 := by
          rw [convolution_def]
          refine integral_eq_zero_of_ae ?_
          filter_upwards with s
          by_cases hs : -s ∈ Ioc (0 : ℝ) R
          · have hs₀ : s < 0 := by linarith [hs.1]
            have hd : D (t - s) = 0 := image_eq_zero_of_notMem_tsupport (fun he =>
              ht ⟨ht₀, (show t ≤ t - s by linarith).trans
                (show t - s ≤ R from hφR (hDeriv (n + m) he))⟩)
            rw [hd, map_zero, Pi.zero_apply]
          · rw [show Gᵣ s = 0 from indicator_of_notMem hs _, map_zero, zero_apply, Pi.zero_apply]
        rw [hz, mul_zero]
      · rw [indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht₀)]
  change IsCompactTest ψ ∧
    kPlusPairing (n + m) (halfLineConvolution f g) φ = (-1 : ℂ) ^ m * kPlusPairing n f ψ
  refine ⟨hψ, ?_⟩
  simp only [kPlusPairing]
  rw [hcut, hAssoc, hrestrict, hψDeriv, pow_add]
  ring

/-- DLMF 2.6.37: the convolution `Dⁿ f ∗ Dᵐ g = D^{n+m}(f ∗ g)` on `K⁺` is well defined: if
`(n, f)`, `(n', f')` represent the same distribution and `(m, g)`, `(m', g')` do, then so do
`(n + m, f ∗ g)` and `(n' + m', f' ∗ g')`. The representatives are locally integrable on
`[0, ∞)`; test functions are smooth with compact support. -/
@[dlmf 2.6.E37]
theorem kPlusPairing_convolution_congr {n n' m m' : ℕ} {f f' g g' : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hf' : ∀ R, 0 < R → IntegrableOn f' (Ioc 0 R))
    (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) (hg' : ∀ R, 0 < R → IntegrableOn g' (Ioc 0 R))
    (hff : ∀ φ, IsCompactTest φ → kPlusPairing n f φ = kPlusPairing n' f' φ)
    (hgg : ∀ φ, IsCompactTest φ → kPlusPairing m g φ = kPlusPairing m' g' φ)
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing (n + m) (halfLineConvolution f g) φ =
      kPlusPairing (n' + m') (halfLineConvolution f' g') φ := by
  obtain ⟨B, hB⟩ := hφ.2.isCompact.bddAbove
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hφR : tsupport φ ⊆ Iic R := fun t ht => (hB ht).trans (le_max_right _ _)
  have hleft := kPlusPairing_convolution_eq_pairing hf hg hφ hR hφR n m
  have hmiddle := kPlusPairing_convolution_eq_pairing hf' hg hφ hR hφR n' m
  have hmiddle' := kPlusPairing_convolution_eq_pairing hg hf' hφ hR hφR m n'
  have hright := kPlusPairing_convolution_eq_pairing hg' hf' hφ hR hφR m' n'
  calc
    kPlusPairing (n + m) (halfLineConvolution f g) φ = _ := hleft.2
    _ = _ := congrArg ((-1 : ℂ) ^ m * ·) (hff _ hleft.1)
    _ = kPlusPairing (n' + m) (halfLineConvolution f' g) φ := hmiddle.2.symm
    _ = kPlusPairing (m + n') (halfLineConvolution g f') φ := by
      rw [Nat.add_comm, show halfLineConvolution f' g = halfLineConvolution g f' from
        funext (halfLineConvolution_comm f' g)]
    _ = _ := hmiddle'.2
    _ = _ := congrArg ((-1 : ℂ) ^ n' * ·) (hgg _ hmiddle'.1)
    _ = kPlusPairing (m' + n') (halfLineConvolution g' f') φ := hright.2.symm
    _ = _ := by
      rw [Nat.add_comm, show halfLineConvolution g' f' = halfLineConvolution f' g' from
        funext (halfLineConvolution_comm g' f')]

end DLMF.AsymptoticApproximations
