module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.LogLift
import all DLMF.Heun.Pochhammer.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Power germs along a path with a continuous logarithm

Given a continuous path `γ` and a continuous logarithm `L` of `γ - r`, we construct local
logarithms and power germs at each path point. The germs form analytic continuations along `γ`.
The derivative of the lifted power with exponent `s` is the power times `s/(z-r)`.
-/

noncomputable section

open Complex Set Filter TauCeti
open scoped Real Topology

namespace DLMF.Heun

/-- Two functions approaching the same limit and having eventually equal exponentials agree
eventually. -/
private theorem eventuallyEq_of_same_exp {X : Type*} {F : Filter X} {f g : X → ℂ} {c : ℂ}
    (hf : Tendsto f F (𝓝 c)) (hg : Tendsto g F (𝓝 c))
    (he : ∀ᶠ x in F, cexp (f x) = cexp (g x)) : f =ᶠ[F] g := by
  have H := (Complex.continuous_im.tendsto (c - c)).comp (hf.sub hg)
  rw [sub_self, zero_im] at H
  have hB := H.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [hB, he] with x hx he'
  have he'' := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he'
  have hs : (f x - g x).im ∈ Ioo (-π) π := hx
  apply sub_eq_zero.mp
  rw [← Complex.log_exp hs.1 hs.2.le, he'', Complex.log_one]

/-- A logarithm germ at `γ t` of the displacement from `r`, with branch prescribed by `L t`. -/
private def liftedLog (γ : ℝ → ℂ) (L : ℝ → ℂ) (r : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  L t + Complex.log ((z - r) / (γ t - r))

/-- The local logarithm takes the prescribed value at the path point away from `r`. -/
private theorem liftedLog_at {γ L : ℝ → ℂ} {r : ℂ} {t : ℝ} (h : γ t ≠ r) :
    liftedLog γ L r t (γ t) = L t := by
  rw [liftedLog, div_self (sub_ne_zero.mpr h), Complex.log_one, add_zero]

/-- Exponentiation recovers the displacement from the branch point. -/
private theorem exp_liftedLog {γ L : ℝ → ℂ} {r z : ℂ} {t : ℝ} (hL : cexp (L t) = γ t - r)
    (hz : z ≠ r) : cexp (liftedLog γ L r t z) = z - r := by
  have hn : γ t - r ≠ 0 := hL ▸ Complex.exp_ne_zero _
  rw [liftedLog, Complex.exp_add, Complex.exp_log (div_ne_zero (sub_ne_zero.mpr hz) hn), hL]
  field_simp [hn]

/-- The logarithm germ is analytic where its normalized argument lies in the slit plane. -/
private theorem analyticAt_liftedLog {γ L : ℝ → ℂ} {r z : ℂ} {t : ℝ}
    (hz : (z - r) / (γ t - r) ∈ slitPlane) :
    AnalyticAt ℂ (liftedLog γ L r t) z := by
  have H : AnalyticAt ℂ (fun w : ℂ => (w - r) / (γ t - r)) z :=
    (analyticAt_id.sub analyticAt_const).div_const
  exact analyticAt_const.add (H.clog hz)

/-- Away from the branch point the local logarithm is analytic at the path point. -/
private theorem analyticAt_liftedLog_at {γ L : ℝ → ℂ} {r : ℂ} {t : ℝ} (ht : γ t ≠ r) :
    AnalyticAt ℂ (liftedLog γ L r t) (γ t) := by
  apply analyticAt_liftedLog
  rw [div_self (sub_ne_zero.mpr ht)]
  exact Complex.one_mem_slitPlane

/-- A continuous logarithm along the path determines an analytic continuation of logarithm germs.
-/
private theorem isAnalyticContinuationAlong_liftedLog {γ L : ℝ → ℂ} {r : ℂ} {S : Set ℝ}
    (hγ : ContinuousOn γ S) (hL : ContinuousOn L S)
    (he : ∀ t ∈ S, cexp (L t) = γ t - r) :
    IsAnalyticContinuationAlong (liftedLog γ L r) γ S := by
  have hne (t : ℝ) (ht : t ∈ S) : γ t ≠ r := by
    exact sub_ne_zero.mp (he t ht ▸ Complex.exp_ne_zero _)
  refine ⟨hγ, fun t ht => analyticAt_liftedLog_at (hne t ht), fun t ht => ?_⟩
  have hT := (hγ t ht).tendsto
  have h₀ := liftedLog_at (L := L) (hne t ht)
  have hG := (analyticAt_liftedLog_at (L := L) (hne t ht)).continuousAt.tendsto.comp hT
  rw [h₀] at hG
  have hZ : ∀ᶠ u in 𝓝[S] t, (γ u - r) / (γ t - r) ∈ slitPlane := by
    have H := (hT.sub_const r).div_const (γ t - r)
    rw [div_self (sub_ne_zero.mpr (hne t ht))] at H
    exact H.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  have hmatch := eventuallyEq_of_same_exp (hL t ht).tendsto hG (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change cexp (L u) = cexp (liftedLog γ L r t (γ u))
    rw [exp_liftedLog (he t ht) (hne u hu), he u hu])
  filter_upwards [hmatch, hZ, self_mem_nhdsWithin] with u hu hU huS
  have h₁ := liftedLog_at (L := L) (hne u huS)
  change L u = liftedLog γ L r t (γ u) at hu
  have hU₀ := (analyticAt_liftedLog_at (L := L) (hne u huS)).continuousAt.tendsto
  have hT₀ := (analyticAt_liftedLog (L := L) hU).continuousAt.tendsto
  rw [h₁] at hU₀
  rw [← hu] at hT₀
  exact eventuallyEq_of_same_exp hU₀ hT₀ (by
    filter_upwards [isOpen_ne.mem_nhds (hne u huS)] with z hz
    rw [exp_liftedLog (he u huS) hz, exp_liftedLog (he t ht) hz])

/-- A power germ formed from the lifted logarithm and a fixed additive offset. -/
private def liftedPower (γ L : ℝ → ℂ) (r offset s : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  cexp (s * (offset + liftedLog γ L r t z))

/-- Exponentiating the lifted logarithm gives a continuation of the power germs. -/
private theorem isAnalyticContinuationAlong_liftedPower {γ L : ℝ → ℂ} {r : ℂ} {S : Set ℝ}
    (hγ : ContinuousOn γ S) (hL : ContinuousOn L S)
    (he : ∀ t ∈ S, cexp (L t) = γ t - r) (offset s : ℂ) :
    IsAnalyticContinuationAlong (liftedPower γ L r offset s) γ S := by
  have H := isAnalyticContinuationAlong_liftedLog hγ hL he
  refine ⟨hγ, fun t ht => ?_, fun t ht => ?_⟩
  · exact (analyticAt_const.mul (analyticAt_const.add (H.analyticAt t ht))).cexp
  · filter_upwards [H.locallyEq t ht] with u hu
    exact hu.fun_comp fun z => cexp (s * (offset + z))

/-- At the path point the power derivative is the power times `s/(γ t - r)`. -/
private theorem hasDerivAt_liftedPower {γ L : ℝ → ℂ} {r : ℂ} {t : ℝ}
    (ht : γ t ≠ r) (offset s : ℂ) :
    HasDerivAt (liftedPower γ L r offset s t)
      (s / (γ t - r) * liftedPower γ L r offset s t (γ t)) (γ t) := by
  have hγr := sub_ne_zero.mpr ht
  have hD := ((hasDerivAt_id (γ t)).sub_const r).div_const (γ t - r)
  have hS : ((γ t - r) / (γ t - r)) ∈ slitPlane := by
    rw [div_self hγr]
    exact one_mem_slitPlane
  have hd := (hD.clog hS).const_add (offset + L t)
  have hP := (hd.const_mul s).cexp
  convert hP using 1
  · funext z
    simp only [liftedPower, liftedLog, id_eq, ← add_assoc]
  · simp only [liftedPower, liftedLog, id_eq, div_self hγr]
    rw [div_eq_mul_inv]
    ring

/-- Raising the exponent by one introduces the displacement times the exponential of the offset.
-/
private theorem liftedPower_add_one {γ L : ℝ → ℂ} {r offset s : ℂ} {t : ℝ}
    (he : cexp (L t) = γ t - r) :
    liftedPower γ L r offset (s + 1) t (γ t) =
      (cexp offset * (γ t - r)) * liftedPower γ L r offset s t (γ t) := by
  have ht := sub_ne_zero.mp (he ▸ Complex.exp_ne_zero _)
  simp only [liftedPower, liftedLog_at (L := L) ht, add_mul, one_mul, Complex.exp_add, he]
  ring

end DLMF.Heun
