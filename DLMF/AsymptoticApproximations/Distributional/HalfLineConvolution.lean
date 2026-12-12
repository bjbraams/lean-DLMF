/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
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
* `exists_riemannLiouvilleIntegral_compactTest` tests a fractional convolution by the reflected
  truncated power kernel.
* `kPlusPairing_riemannLiouvilleIntegral_euler` describes the action of the Euler derivative.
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
lemma IsCompactTest.iteratedDeriv {φ : ℝ → ℂ} (hφ : IsCompactTest φ) (j : ℕ) :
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

/-- The convolution of functions locally integrable up to zero is locally integrable up to zero. -/
theorem integrableOn_halfLineConvolution {f g : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (halfLineConvolution f g) (Ioc 0 R) := by
  have hI := ((hf R hR).integrable_indicator measurableSet_Ioc).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℂ) ((hg R hR).integrable_indicator measurableSet_Ioc)
  exact hI.integrableOn.congr_fun
    (fun x hx => (halfLineConvolution_eq_convolution_indicator f g hx).symm) measurableSet_Ioc

/-- The convolution integrand is integrable at positive arguments when the factors
are continuous away from zero and locally integrable up to zero. -/
theorem integrableOn_halfLineConvolution_integrand {f g : ℝ → ℂ}
    (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0))
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => f (x - t) * g t) (Ioc 0 x) := by
  let r := x / 2
  have hr : 0 < r := by positivity
  have hhalf {F G : ℝ → ℂ} (hF : ContinuousOn F (Ioi 0)) (hG : IntegrableOn G (Ioc 0 r)) :
      IntervalIntegrable (fun t => F (x - t) * G t) volume 0 r := by
    have hcont : ContinuousOn (fun t => F (x - t)) (Icc 0 r) :=
      hF.comp (by fun_prop) (fun t ht => by apply Set.mem_Ioi.mpr; dsimp [r] at ht; linarith [ht.2])
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact hG.bdd_mul
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
        fun t ht => hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩))
  have hleft := hhalf hfc (hg r hr)
  have hright := (hhalf hgc (hf r hr)).comp_sub_left x
  simp only [sub_zero, sub_sub_cancel] at hright
  rw [show x - r = r from by dsimp [r]; ring] at hright
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  exact hleft.trans (by simpa only [mul_comm] using hright.symm)

/-- Multiplication by a continuous compactly supported test function preserves integrability
on the positive half-line for a function locally integrable up to zero. -/
theorem integrableOn_mul_of_continuous_hasCompactSupport {f ψ : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) : IntegrableOn (fun t => f t * ψ t) (Ioi 0) := by
  obtain ⟨B, hB⟩ := hψs.isCompact.bddAbove
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hψzero (t : ℝ) (ht : R < t) : ψ t = 0 := by
    by_contra hn
    have hs : t ∈ tsupport ψ := subset_tsupport _ hn
    exact (not_le_of_gt ht) ((hB hs).trans (le_max_right _ _))
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
        hψc.norm.continuousOn).bddAbove
    exact (hf R hR).mul_bdd hψc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
        fun t ht => hC ⟨t, Ioc_subset_Icc_self ht, rfl⟩))
  · refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [hψzero t ht, mul_zero]

/-- Integration by parts identifies a function's weak derivative on the positive half-line
when the value at zero is zero. -/
private theorem kPlusPairing_one_eq_zero_of_hasDerivAt {f d : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hd : ∀ R, 0 < R → IntegrableOn d (Ioc 0 R))
    (hfd : ∀ t > 0, HasDerivAt f (d t) t) (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) : kPlusPairing 1 f φ = kPlusPairing 0 d φ := by
  have hv := hφ.1.differentiable (by simp)
  have hvc : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have h1 := integrableOn_mul_of_continuous_hasCompactSupport hf hvc hφ.2.deriv
  have h2 := integrableOn_mul_of_continuous_hasCompactSupport hd hφ.1.continuous hφ.2
  have hzero : Tendsto (fun t => f t * φ t) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.mul (hφ.1.continuous.continuousAt.continuousWithinAt :
      ContinuousWithinAt φ (Ioi 0) 0)
  have hinf : Tendsto (f * φ) atTop (𝓝 0) :=
    hφ.2.mul_left.is_zero_at_infty.mono_left atTop_le_cocompact
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hfd (fun t _ => (hv t).hasDerivAt)
    h1 h2 hzero hinf
  simp only [sub_self, zero_sub] at h
  simp only [kPlusPairing, iteratedDeriv_zero, iteratedDeriv_one, pow_zero, pow_one, one_mul,
    neg_one_mul, h, neg_neg]

/-- Multiplication by the output variable of a convolution distributes between its factors. -/
private theorem mul_halfLineConvolution_eq_add {f g : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (h : IntegrableOn (fun t => f (x - t) * g t) (Ioc 0 x)) :
    (x : ℂ) * halfLineConvolution f g x =
      halfLineConvolution (fun y => (y : ℂ) * f y) g x +
        halfLineConvolution f (fun t => (t : ℂ) * g t) x := by
  have hleft : IntegrableOn (fun t => (((x - t : ℝ) : ℂ) * f (x - t)) * g t) (Ioc 0 x) := by
    simp only [mul_assoc]
    apply h.bdd_mul (c := x) (by fun_prop)
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1])
  have hright : IntegrableOn (fun t => f (x - t) * ((t : ℂ) * g t)) (Ioc 0 x) := by
    simp only [mul_left_comm]
    apply h.bdd_mul (c := x) (by fun_prop)
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact ht.2)
  simp only [halfLineConvolution, intervalIntegral.integral_of_le hx.le]
  rw [← integral_const_mul, ← integral_add hleft hright]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  push_cast
  ring

/-- The factor `t` is bounded on each finite subinterval of the positive half-line. -/
private theorem integrableOn_mul_self_of_halfLine {f : ℝ → ℂ} {R : ℝ}
    (hf : IntegrableOn f (Ioc 0 R)) : IntegrableOn (fun t : ℝ => (t : ℂ) * f t) (Ioc 0 R) := by
  apply hf.bdd_mul (c := R) Complex.continuous_ofReal.aestronglyMeasurable
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
    exact ht.2)

/-- The half-line pairing depends only on the kernel values at strictly positive arguments. -/
theorem kPlusPairing_congr_positive {f g : ℝ → ℂ} (h : EqOn f g (Ioi 0)) (n : ℕ)
    (φ : ℝ → ℂ) : kPlusPairing n f φ = kPlusPairing n g φ := by
  unfold kPlusPairing
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [h ht])

/-- For a compact test function, the pairing is additive in kernels integrable on each `(0,R]`. -/
theorem kPlusPairing_add {f g : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) (n : ℕ)
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing n (fun t => f t + g t) φ = kPlusPairing n f φ + kPlusPairing n g φ := by
  have h := (hφ.iteratedDeriv n).1
  have hfi := integrableOn_mul_of_continuous_hasCompactSupport hf h.1.continuous h.2
  have hgi := integrableOn_mul_of_continuous_hasCompactSupport hg h.1.continuous h.2
  simp only [kPlusPairing, add_mul, integral_add hfi hgi, mul_add]

/-- A complex scalar multiplying the kernel factors out of the half-line pairing. -/
theorem kPlusPairing_const_mul (c : ℂ) (n : ℕ) (f φ : ℝ → ℂ) :
    kPlusPairing n (fun t => c * f t) φ = c * kPlusPairing n f φ := by
  simp only [kPlusPairing, mul_assoc, integral_const_mul]
  ring

/-- For positive order `μ` the power kernel is integrable on every finite interval `(0,R]` with `R
> 0`. -/
theorem integrableOn_rpowKernel {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) :
    IntegrableOn (rpowKernel μ) (Ioc 0 R) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := μ - 1) (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hi
  exact hi.ofReal (𝕜 := ℂ)

/-- For positive order, differentiating the power kernel times its argument multiplies the kernel
by its order. -/
private theorem kPlusPairing_rpowKernel_mul_self_deriv {μ : ℝ} (hμ : 0 < μ)
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing 1 (fun t => (t : ℂ) * rpowKernel μ t) φ =
      kPlusPairing 0 (fun t => (μ : ℂ) * rpowKernel μ t) φ := by
  have hcont : Continuous (fun t : ℝ => ((t ^ μ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_rpow_const hμ.le)
  have hEq : EqOn (fun t : ℝ => (t : ℂ) * rpowKernel μ t)
      (fun t : ℝ => ((t ^ μ : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    change (t : ℂ) * rpowKernel μ t = ((t ^ μ : ℝ) : ℂ)
    rw [rpowKernel_def, ← Complex.ofReal_mul]
    congr 1
    have h := Real.rpow_add_one ht.ne' (μ - 1)
    rw [sub_add_cancel] at h
    rw [mul_comm, ← h]
  rw [kPlusPairing_congr_positive hEq 1 φ]
  apply kPlusPairing_one_eq_zero_of_hasDerivAt _ _ _ _ hφ
  · intro R _hR
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact fun R hR => (integrableOn_rpowKernel hμ hR).const_mul _
  · intro t ht
    simpa only [rpowKernel_def, Complex.ofReal_mul] using
      (Real.hasDerivAt_rpow_const (p := μ) (Or.inl ht.ne')).ofReal_comp
  · have hh := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [Real.zero_rpow hμ.ne', Complex.ofReal_zero] using hh

/-- Duality for the Euler derivative `x D_x` on compact tests. -/
private theorem kPlusPairing_euler_test {f φ : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R)) (hφ : IsCompactTest φ) :
    kPlusPairing 0 f (fun t => -((t : ℂ) * deriv φ t + φ t)) =
      kPlusPairing 1 (fun t => (t : ℂ) * f t) φ - kPlusPairing 0 f φ := by
  have h1 := integrableOn_mul_of_continuous_hasCompactSupport
    (fun R hR => integrableOn_mul_self_of_halfLine (hf R hR))
    (hφ.1.continuous_deriv (by simp)) hφ.2.deriv
  have h2 := integrableOn_mul_of_continuous_hasCompactSupport hf hφ.1.continuous hφ.2
  simp only [kPlusPairing, iteratedDeriv_zero, iteratedDeriv_one, pow_zero, pow_one, one_mul,
    neg_one_mul, mul_neg, integral_neg, mul_add, mul_left_comm (f _), ← mul_assoc]
  rw [integral_add h1 h2]
  ring

/-- The power kernel intertwines the Euler derivative with the same derivative plus its order. -/
theorem kPlusPairing_riemannLiouvilleIntegral_euler {μ : ℝ} (hμ : 0 < μ) {h d : ℝ → ℂ}
    (hhc : ContinuousOn h (Ioi 0)) (hdc : ContinuousOn d (Ioi 0))
    (hh : ∀ R, 0 < R → IntegrableOn h (Ioc 0 R))
    (hd : ∀ R, 0 < R → IntegrableOn d (Ioc 0 R))
    (hderiv : ∀ t > 0, HasDerivAt (fun s : ℝ => (s : ℂ) * h s) (h t + d t) t)
    (hzero : Tendsto (fun t : ℝ => (t : ℂ) * h t) (𝓝[>] 0) (𝓝 0))
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing 0 (riemannLiouvilleIntegral μ h) (fun t => -((t : ℂ) * deriv φ t + φ t)) =
      (μ : ℂ) * kPlusPairing 0 (riemannLiouvilleIntegral μ h) φ +
        kPlusPairing 0 (riemannLiouvilleIntegral μ d) φ := by
  let K := rpowKernel μ
  let G := halfLineConvolution K h
  let J := halfLineConvolution K d
  let tK (y : ℝ) := (y : ℂ) * K y
  let th (t : ℝ) := (t : ℂ) * h t
  let μK (y : ℝ) := (μ : ℂ) * K y
  let hp (t : ℝ) := h t + d t
  have hK (R : ℝ) (hR : 0 < R) : IntegrableOn K (Ioc 0 R) := integrableOn_rpowKernel hμ hR
  have hKc : ContinuousOn K (Ioi 0) := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const (fun _ ht => Or.inl (ne_of_gt ht)))
  have hG (R : ℝ) (hR : 0 < R) : IntegrableOn G (Ioc 0 R) :=
    integrableOn_halfLineConvolution hK hh hR
  have hJ (R : ℝ) (hR : 0 < R) : IntegrableOn J (Ioc 0 R) :=
    integrableOn_halfLineConvolution hK hd hR
  have htK (R : ℝ) (hR : 0 < R) : IntegrableOn tK (Ioc 0 R) :=
    integrableOn_mul_self_of_halfLine (hK R hR)
  have hth (R : ℝ) (hR : 0 < R) : IntegrableOn th (Ioc 0 R) :=
    integrableOn_mul_self_of_halfLine (hh R hR)
  have hμK (R : ℝ) (hR : 0 < R) : IntegrableOn μK (Ioc 0 R) := (hK R hR).const_mul _
  have hhp (R : ℝ) (hR : 0 < R) : IntegrableOn hp (Ioc 0 R) := (hh R hR).add (hd R hR)
  have heq : EqOn (fun x : ℝ => (x : ℂ) * G x)
      (fun x => halfLineConvolution tK h x + halfLineConvolution K th x) (Ioi 0) := by
    intro x hx
    exact mul_halfLineConvolution_eq_add hx
      (integrableOn_halfLineConvolution_integrand hKc hhc hK hh hx)
  have hleft := kPlusPairing_convolution_congr (n := 1) (n' := 0) (m := 0) (m' := 0)
    htK hμK hh hh (fun _ => kPlusPairing_rpowKernel_mul_self_deriv hμ) (fun _ _ => rfl) hφ
  have hright := kPlusPairing_convolution_congr (n := 0) (n' := 0) (m := 1) (m' := 0)
    hK hK hth hhp (fun _ _ => rfl)
    (fun _ => kPlusPairing_one_eq_zero_of_hasDerivAt hth hhp hderiv hzero) hφ
  have hleft_eq : halfLineConvolution μK h = fun x => (μ : ℂ) * G x := by
    funext x
    simp only [halfLineConvolution, μK, G, mul_assoc, intervalIntegral.integral_const_mul]
  have hright_eq : EqOn (halfLineConvolution K hp) (fun x => G x + J x) (Ioi 0) := by
    intro x hx
    have hi1 := integrableOn_halfLineConvolution_integrand hKc hhc hK hh hx
    have hi2 := integrableOn_halfLineConvolution_integrand hKc hdc hK hd hx
    simp only [halfLineConvolution, hp, G, J, mul_add, intervalIntegral.integral_of_le hx.le]
    rw [integral_add hi1 hi2]
  have hsum : kPlusPairing 1 (fun x : ℝ => (x : ℂ) * G x) φ =
      (μ : ℂ) * kPlusPairing 0 G φ + (kPlusPairing 0 G φ + kPlusPairing 0 J φ) := by
    rw [kPlusPairing_congr_positive heq 1 φ, kPlusPairing_add
      (fun R hR => integrableOn_halfLineConvolution htK hh hR)
      (fun R hR => integrableOn_halfLineConvolution hK hth hR) 1 hφ]
    change kPlusPairing (1 + 0) (halfLineConvolution tK h) φ +
      kPlusPairing (0 + 1) (halfLineConvolution K th) φ = _
    rw [hleft, hright]
    change kPlusPairing 0 (halfLineConvolution μK h) φ +
      kPlusPairing 0 (halfLineConvolution K hp) φ = _
    rw [hleft_eq, kPlusPairing_const_mul, kPlusPairing_congr_positive hright_eq 0 φ,
      kPlusPairing_add hG hJ 0 hφ]
  have hnorm (g : ℝ → ℂ) : riemannLiouvilleIntegral μ g =
      fun x => (Real.Gamma μ : ℂ)⁻¹ * halfLineConvolution K g x :=
    funext (riemannLiouvilleIntegral_eq_convolution μ g)
  rw [hnorm h, hnorm d]
  simp only [kPlusPairing_const_mul]
  change (Real.Gamma μ : ℂ)⁻¹ * kPlusPairing 0 G _ =
    (μ : ℂ) * ((Real.Gamma μ : ℂ)⁻¹ * kPlusPairing 0 G φ) +
      (Real.Gamma μ : ℂ)⁻¹ * kPlusPairing 0 J φ
  rw [kPlusPairing_euler_test hG hφ, hsum]
  ring

/-- The positive half-line convolution is continuous away from zero when both factors
are continuous away from zero and locally integrable up to zero. -/
theorem continuousOn_halfLineConvolution {f g : ℝ → ℂ}
    (hfc : ContinuousOn f (Ioi 0)) (hgc : ContinuousOn g (Ioi 0))
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hg : ∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) :
    ContinuousOn (halfLineConvolution f g) (Ioi 0) := by
  intro x₀ hx₀
  let a := x₀ / 2
  let R := 2 * x₀
  let U := Ioo (3 * x₀ / 4) (5 * x₀ / 4)
  let G := (Ioi a).indicator g
  let low (x : ℝ) := ∫ t in Ioc 0 a, f (x - t) * g t
  let high (x : ℝ) := ∫ t in Ioc 0 R, f t * G (x - t)
  have hx : 0 < x₀ := hx₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : U ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hb (x t : ℝ) (hx : x ∈ U) (ht : t ∈ Icc (0 : ℝ) a) :
      x - t ∈ Icc (x₀ / 4) (5 * x₀ / 4) := by
    dsimp [a] at ht
    exact ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
  have hI : Icc (x₀ / 4) (5 * x₀ / 4) ⊆ Ioi 0 := fun _ h =>
    (show 0 < x₀ / 4 by positivity).trans_le h.1
  have hJ : Icc a (5 * x₀ / 4) ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hfc.mono hI).norm).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn (hgc.mono hJ).norm).bddAbove
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD ⟨a, ⟨le_rfl, by dsimp [a]; linarith⟩, rfl⟩)
  have hGc : Measurable G := (hgc.mono (Ioi_subset_Ioi ha.le)).measurable_piecewise
    continuousOn_const measurableSet_Ioi
  have hlow : ContinuousAt low x₀ := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => C * ‖g t‖)
    · filter_upwards [hU] with x hx
      exact (((hfc.mono hI).comp (by fun_prop)
        (fun t ht => hb x t hx (Ioc_subset_Icc_self ht))).aestronglyMeasurable
          measurableSet_Ioc).mul (hg a ha).aestronglyMeasurable
    · filter_upwards [hU] with x hx
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ⟨x - t, hb x t hx (Ioc_subset_Icc_self ht), rfl⟩)
        (norm_nonneg _)
    · exact (hg a ha).norm.const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have hxt : 0 < x₀ - t := by dsimp [a] at ht; linarith [ht.2]
      exact Tendsto.mul ((hfc _ hxt).continuousAt (Ioi_mem_nhds hxt) |>.tendsto.comp
        ((continuous_id.sub continuous_const).continuousAt : ContinuousAt (fun x => x - t) x₀))
        tendsto_const_nhds
  have hhigh : ContinuousAt high x₀ := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => D * ‖f t‖)
    · exact Eventually.of_forall fun x => (hf R hR).aestronglyMeasurable.mul
        (hGc.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards [hU] with x hx
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, mul_comm D]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases h : x - t ∈ Ioi a
      · rw [show G (x - t) = g (x - t) from indicator_of_mem h _]
        exact hD ⟨x - t, ⟨h.le, by linarith [hx.2, ht.1]⟩, rfl⟩
      · rw [show G (x - t) = 0 from indicator_of_notMem h _ , norm_zero]
        exact hD₀
    · exact (hf R hR).norm.const_mul _
    · have hne : ∀ᵐ t ∂volume.restrict (Ioc 0 R), t ≠ x₀ - a :=
        ae_restrict_of_ae (by
          simpa only [Set.mem_singleton_iff] using
            (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (x₀ - a) : volume {x₀ - a} = 0)))
      filter_upwards [hne] with t ht
      have hh : x₀ - t ≠ a := by intro h; exact ht (by linarith)
      apply Tendsto.mul tendsto_const_nhds
      rcases lt_or_gt_of_ne hh with h | h
      · have he : (fun x => G (x - t)) =ᶠ[𝓝 x₀] fun _ => 0 := by
          have hx : ContinuousAt (fun x : ℝ => x - t) x₀ := by fun_prop
          filter_upwards [hx.eventually_lt_const h] with x hx
          exact indicator_of_notMem (not_lt_of_ge hx.le) _
        have h₀ : G (x₀ - t) = 0 := indicator_of_notMem (not_lt_of_ge h.le) _
        rw [h₀]
        exact tendsto_const_nhds.congr' he.symm
      · have h₀ : 0 < x₀ - t := ha.trans h
        have he : (fun x => G (x - t)) =ᶠ[𝓝 x₀] fun x => g (x - t) := by
          have hx : ContinuousAt (fun x : ℝ => x - t) x₀ := by fun_prop
          filter_upwards [hx.eventually_const_lt h] with x hx
          exact indicator_of_mem hx _
        rw [show G (x₀ - t) = g (x₀ - t) from indicator_of_mem h _]
        exact (((hgc _ h₀).continuousAt (Ioi_mem_nhds h₀)).comp
          (f := fun x => x - t) (by fun_prop)).tendsto.congr' he.symm
  have heq : (fun x => low x + high x) =ᶠ[𝓝 x₀] halfLineConvolution f g := by
    filter_upwards [hU] with x (hx : x ∈ U)
    have hax : a < x := by dsimp [a]; linarith [hx.1]
    have hxpos : 0 < x := ha.trans hax
    have hxR : x - R ≤ a := by dsimp [a, R]; linarith [hx.2]
    have hhigh_eq : high x = ∫ t in Ioc a x, f (x - t) * g t := by
      dsimp only [high]
      rw [← intervalIntegral.integral_of_le hR.le]
      have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := R)
        (fun t => f (x - t) * G t) x
      simp only [sub_sub_cancel, sub_zero] at he
      rw [he, intervalIntegral.integral_of_le (by linarith : x - R ≤ x)]
      have he' (t : ℝ) : f (x - t) * G t = (Ioi a).indicator (fun t => f (x - t) * g t) t := by
        by_cases ht : t ∈ Ioi a <;> simp [G, ht]
      simp only [he', setIntegral_indicator measurableSet_Ioi]
      have hs : Ioc (x - R) x ∩ Ioi a = Ioc a x := by
        ext t
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hxR.trans_lt h.1, h.2⟩, h.1⟩⟩
      rw [hs]
    have hi := integrableOn_halfLineConvolution_integrand hfc hgc hf hg hxpos
    have hleft := hi.mono_set (Ioc_subset_Ioc_right hax.le)
    have hright := hi.mono_set (Ioc_subset_Ioc_left ha.le)
    dsimp only [low]
    rw [hhigh_eq, halfLineConvolution_def, ← intervalIntegral.integral_of_le ha.le,
      ← intervalIntegral.integral_of_le hax.le]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hleft)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr hright)
  exact ((hlow.add hhigh).congr heq).continuousWithinAt

/-- A continuous function on the positive ray is integrable against a test function
with compact support contained in that ray. -/
theorem integrable_mul_of_continuousOn_of_tsupport_subset {f ψ : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) : Integrable (fun t => f t * ψ t) := by
  have hI : IntegrableOn (fun t => f t * ψ t) (tsupport ψ) volume :=
    ((hf.mono hs).mul hψ.continuousOn).integrableOn_compact hc.isCompact
  have hclosed : IsClosed (tsupport ψ) := isClosed_closure
  refine (hI.integrable_indicator hclosed.measurableSet).congr (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ tsupport ψ
  · rw [indicator_of_mem ht]
  · have hz : ψ t = 0 := image_eq_zero_of_notMem_tsupport ht
    rw [indicator_of_notMem ht]
    change (0 : ℂ) = f t * ψ t
    rw [hz, mul_zero]

/-- On tests supported away from zero the weak derivative agrees with the ordinary derivative. -/
private theorem kPlusPairing_succ_deriv_pos {f ψ : ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (hψ : IsCompactTest ψ)
    (hs : tsupport ψ ⊆ Ioi 0) (n : ℕ) :
    kPlusPairing (n + 1) f ψ = kPlusPairing n (deriv f) ψ := by
  let v := iteratedDeriv n ψ
  have hv : IsCompactTest v := (hψ.iteratedDeriv n).1
  have hvS : tsupport v ⊆ Ioi 0 := ((hψ.iteratedDeriv n).2).trans hs
  have hv'S : tsupport (deriv v) ⊆ Ioi 0 := tsupport_deriv_subset.trans hvS
  have h1 := (integrable_mul_of_continuousOn_of_tsupport_subset hf.continuousOn
    (hv.1.continuous_deriv (by simp)) hv.2.deriv hv'S).integrableOn (s := Ioi 0)
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Ioi 0) :=
    hf.deriv_of_isOpen isOpen_Ioi (by simp)
  have h2 := (integrable_mul_of_continuousOn_of_tsupport_subset hdf.continuousOn
    hv.1.continuous hv.2 hvS).integrableOn (s := Ioi 0)
  have hfd (t : ℝ) (ht : 0 < t) : HasDerivAt f (deriv f t) t :=
    ((hf.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hzero : Tendsto (fun t => f t * v t) (𝓝[>] 0) (𝓝 0) := by
    have hnot : 0 ∉ tsupport v := fun h => (lt_irrefl (0 : ℝ)) (hvS h)
    have hclosed : IsClosed (tsupport v) := isClosed_closure
    have he : (fun t => f t * v t) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot)]
        with t ht
      rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]
    exact tendsto_const_nhds.congr' he.symm
  have hinf : Tendsto (fun t => f t * v t) atTop (𝓝 0) :=
    hv.2.mul_left.is_zero_at_infty.mono_left atTop_le_cocompact
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hfd
    (fun t _ => (hv.1.differentiable (by simp) t).hasDerivAt) h1 h2 hzero hinf
  simp only [sub_self, zero_sub, v] at h
  simp only [kPlusPairing, iteratedDeriv_succ, h, pow_succ]
  ring

/-- For a smooth kernel and a compact test function supported strictly inside the positive
half-line, the distributional derivative pairs as the ordinary derivative. -/
theorem kPlusPairing_eq_iteratedDeriv_pos {f ψ : ℝ → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (hψ : IsCompactTest ψ)
    (hs : tsupport ψ ⊆ Ioi 0) (n : ℕ) :
    kPlusPairing n f ψ = kPlusPairing 0 (iteratedDeriv n f) ψ := by
  induction n generalizing f with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [kPlusPairing_succ_deriv_pos hf hψ hs, ih (hf.deriv_of_isOpen isOpen_Ioi (by simp)),
      iteratedDeriv_succ']

/-- The derivative of order `s + 1` of the constant unit kernel on the positive half-line acts on
compact test functions as the order-`s` derivative of the Dirac mass. -/
theorem kPlusPairing_one_eq_diracDerivPairing (s : ℕ) {φ : ℝ → ℂ}
    (hφ : IsCompactTest φ) : kPlusPairing (s + 1) (fun _ => 1) φ = diracDerivPairing s φ := by
  have h := (hφ.iteratedDeriv s).1
  have hi := h.2.integral_Ioi_deriv_eq (h.1.of_le (by simp)) 0
  simp only [kPlusPairing, iteratedDeriv_succ, diracDerivPairing_def, one_mul, hi, pow_succ]
  ring

/-- Equality of half-line pairings against tests supported in the positive ray
implies equality there for continuous functions. -/
theorem eqOn_of_kPlusPairing_zero_eq {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0))
    (h : ∀ φ : ℝ → ℂ, IsCompactTest φ → tsupport φ ⊆ Ioi 0 →
      kPlusPairing 0 f φ = kPlusPairing 0 g φ) : EqOn f g (Ioi 0) := by
  have hfg := hf.sub hg
  have he : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → f t - g t = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfg.locallyIntegrableOn measurableSet_Ioi)
    intro ψ hd hs hψs
    let φ (t : ℝ) : ℂ := (ψ t : ℂ)
    have hφ : IsCompactTest φ :=
      ⟨Complex.ofRealCLM.contDiff.comp hd, hs.comp_left Complex.ofReal_zero⟩
    have hφs : tsupport φ ⊆ Ioi 0 := (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψs
    have hh := h φ hφ hφs
    have hfi : IntegrableOn (fun t => f t * φ t) (Ioi 0) :=
      (integrable_mul_of_continuousOn_of_tsupport_subset hf hφ.1.continuous hφ.2 hφs).integrableOn
    have hgi : IntegrableOn (fun t => g t * φ t) (Ioi 0) :=
      (integrable_mul_of_continuousOn_of_tsupport_subset hg hφ.1.continuous hφ.2 hφs).integrableOn
    simp only [kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul] at hh
    have hcut : (fun t => ψ t • (f t - g t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t => f t * φ t - g t * φ t) := by
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht]
        dsimp only [φ]
        rw [Complex.real_smul]
        ring
      · have hz : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hψs h)
        rw [hz, zero_smul, indicator_of_notMem ht]
    change (∫ t, ψ t • (f t - g t)) = 0
    rw [hcut, integral_indicator measurableSet_Ioi, integral_sub hfi hgi, hh, sub_self]
  have hae : (fun t => f t - g t) =ᵐ[volume.restrict (Ioi 0)] fun _ => (0 : ℂ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 he
  have hh := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hfg continuousOn_const
  exact fun t ht => sub_eq_zero.mp (hh ht)

/-- Convolution with the power kernel acts on compact tests by a reflected, truncated
convolution. The resulting test is independent of the order of the weak derivative. -/
theorem exists_riemannLiouvilleIntegral_compactTest {μ : ℝ} (hμ : 0 < μ)
    {χ : ℝ → ℂ} (hχ : IsCompactTest χ) :
    ∃ ψ : ℝ → ℂ, IsCompactTest ψ ∧ ∀ (n : ℕ) (g : ℝ → ℂ),
      (∀ R, 0 < R → IntegrableOn g (Ioc 0 R)) →
        kPlusPairing n (riemannLiouvilleIntegral μ g) χ = kPlusPairing n g ψ := by
  obtain ⟨B, hB⟩ := hχ.2.isCompact.bddAbove
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hχR : tsupport χ ⊆ Iic R := fun t ht => (hB ht).trans (le_max_right _ _)
  let G (t : ℝ) := (Real.Gamma μ : ℂ)⁻¹ * rpowKernel μ t
  have hG (R : ℝ) (hR : 0 < R) : IntegrableOn G (Ioc 0 R) :=
    (integrableOn_rpowKernel hμ hR).const_mul _
  let ψ := (fun t => (Ioc 0 R).indicator G (-t)) ⋆[ContinuousLinearMap.mul ℝ ℂ] χ
  have hψ := (kPlusPairing_convolution_eq_pairing (fun _ _ => integrableOn_zero)
    hG hχ hR hχR 0 0).1
  rw [iteratedDeriv_zero] at hψ
  refine ⟨ψ, hψ, fun n g hg => ?_⟩
  have he : riemannLiouvilleIntegral μ g = halfLineConvolution g G := by
    funext x
    rw [riemannLiouvilleIntegral_eq_convolution, halfLineConvolution_comm g G x]
    simp only [halfLineConvolution_def, G, mul_assoc, intervalIntegral.integral_const_mul]
  rw [he]
  simpa only [Nat.add_zero, pow_zero, iteratedDeriv_zero, one_mul] using
    (kPlusPairing_convolution_eq_pairing hg hG hχ hR hχR n 0).2

end DLMF.AsymptoticApproximations
