/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Analytic inverses in nested exterior sectors

Olver, *Asymptotics and Special Functions*, Chapter 1, Theorem 6.1,
pp. 14–16. Strictly nested arguments keep all sectors on one sheet.
-/

public noncomputable section

open Filter Set Asymptotics Metric
open scoped Topology Real

namespace Complex

private def closedSector (θ ω : ℝ) : Set ℂ := {z | |(z * exp (-I * θ)).arg| ≤ ω}

private def inverseSector (R θ ω : ℝ) : Set ℂ :=
  {z | R < ‖z‖ ∧ |(z * exp (-I * θ)).arg| < ω}

private lemma eventually_sector_of_isEquivalent {f : ℂ → ℂ} {θ ω : ℝ}
    (h : f ~[comap norm atTop ⊓ 𝓟 (closedSector θ ω)] id) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ z ∈ closedSector θ ω, B ≤ ‖z‖ → ‖f z - z‖ ≤ ε * ‖z‖ := by
  have he := h.isLittleO.def hε
  rw [eventually_inf_principal] at he
  rcases eventually_atTop.mp (eventually_comap.mp he) with ⟨B, hB⟩
  exact ⟨B, fun z hz hn => hB ‖z‖ hn z rfl hz⟩

private lemma exists_closedBall_mul_subset_openSector (θ α β : ℝ) (hαβ : α < β)
    (hβ : β < π) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      ∀ u : ℂ, u ≠ 0 → u ∈ closedSector θ α →
        ∀ z ∈ closedBall u (δ * ‖u‖), |(z * exp (-I * θ)).arg| < β := by
  have harg := continuousAt_arg
    (by norm_num [mem_slitPlane_iff] : (1 : ℂ) ∈ slitPlane)
  obtain ⟨d, hd, hdarg⟩ := Metric.continuousAt_iff.mp harg (β - α) (sub_pos.mpr hαβ)
  let δ := min (d / 2) (1 / 8)
  have hδp : 0 < δ := lt_min (half_pos hd) (by norm_num)
  have hδd : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hδl : δ ≤ 1 / 8 := min_le_right _ _
  refine ⟨δ, hδp, hδl, fun u hu hU z hz => ?_⟩
  have hUn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hzd : ‖z - u‖ ≤ δ * ‖u‖ := by simpa [dist_eq_norm] using hz
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg] at hzd
    nlinarith
  have hrat : dist (z / u) 1 < d := by
    rw [dist_eq_norm, div_sub_one hu, norm_div]
    exact (div_le_iff₀ hUn).mpr hzd |>.trans_lt hδd
  have hα : |(u * exp (-I * θ)).arg| ≤ α := hU
  have harg₂ : |(z / u).arg| < β - α := by
    simpa [Real.dist_eq] using hdarg hrat
  have habs : |(z / u).arg + (u * exp (-I * θ)).arg| < β :=
    (abs_add_le ..).trans_lt (by linarith)
  have hmem : (z / u).arg + (u * exp (-I * θ)).arg ∈ Ioc (-π) π := by
    obtain ⟨hl, hr⟩ := abs_lt.mp (habs.trans hβ)
    exact ⟨hl, hr.le⟩
  have hmul : z / u * (u * exp (-I * θ)) = z * exp (-I * θ) := by
    field_simp
  rw [← hmul, arg_mul (div_ne_zero hz0 hu) (mul_ne_zero hu (exp_ne_zero _)) hmem]
  exact habs

private lemma isOpen_inverseSector {R θ ω : ℝ} (hR : 0 ≤ R) (hω : ω < π) :
    IsOpen (inverseSector R θ ω) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hzR : R < ‖z‖ := hz.1
  have hzω : |(z * exp (-I * θ)).arg| < ω := hz.2
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hR.trans_lt hzR))
  have hzS : z * exp (-I * θ) ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero hz0 (exp_ne_zero _)⟩
    intro h
    rw [h, abs_of_pos Real.pi_pos] at hzω
    linarith
  have hm : ContinuousAt (fun w : ℂ => w * exp (-I * θ)) z := by fun_prop
  have ha : ContinuousAt (fun w : ℂ => (w * exp (-I * θ)).arg) z :=
    (continuousAt_arg hzS).comp' (f := fun w : ℂ => w * exp (-I * θ)) (x := z) hm
  have hc : ContinuousAt (fun w : ℂ => |(w * exp (-I * θ)).arg|) z := ha.abs
  have hr : ∀ᶠ w : ℂ in 𝓝 z, R < ‖w‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hzR
  have hw : ∀ᶠ w : ℂ in 𝓝 z, |(w * exp (-I * θ)).arg| < ω :=
    hc.eventually (Iio_mem_nhds hzω)
  filter_upwards [hr, hw] with w hwr hwω
  exact ⟨hwr, hwω⟩

private lemma existsUnique_preimage_of_ball_error {f : ℂ → ℂ} {u : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall u (2 * r)))
    (hsmall : ∀ z ∈ closedBall u (2 * r), ‖f z - z‖ ≤ r / 4) :
    ∃ x ∈ closedBall u r, f x = u ∧ deriv f x ≠ 0 ∧
      ∀ y ∈ closedBall u r, f y = u → y = x := by
  let e : ℂ → ℂ := fun z => f z - z
  have he : AnalyticOnNhd ℂ e (closedBall u (2 * r)) := hf.sub analyticOnNhd_id
  have hsub : closedBall u r ⊆ closedBall u (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have he' (z : ℂ) (hz : z ∈ closedBall u r) : ‖deriv e z‖ ≤ (1 : ℝ) / 4 := by
    have hc : closedBall z r ⊆ closedBall u (2 * r) :=
      closedBall_subset_closedBall' (by have := mem_closedBall.mp hz; linarith)
    have h := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le he.differentiableOn
      hr hc (fun w hw => hsmall w (hc hw))
    convert h using 1
    field_simp
  have heL {x y : ℂ} (hx : x ∈ closedBall u r) (hy : y ∈ closedBall u r) :
      ‖e x - e y‖ ≤ (1 : ℝ) / 4 * ‖x - y‖ :=
    (convex_closedBall u r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (he z (hsub hz)).differentiableAt) he' hy hx
  let X := closedBall u r
  let _ : CompleteSpace X := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty X := ⟨⟨u, mem_closedBall_self hr.le⟩⟩
  let T (z : X) : X := ⟨u - e z, by
    rw [mem_closedBall, dist_eq_norm, show u - e z - u = -e z by abel, norm_neg]
    exact (hsmall z (hsub z.2)).trans (by linarith)⟩
  have hT : ContractingWith (1 / 4 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (u - e x) (u - e y) ≤ ((1 / 4 : NNReal) : ℝ) * dist (x : ℂ) y
    rw [dist_eq_norm, dist_eq_norm, show (u - e x) - (u - e y) = -(e x - e y) by abel,
      norm_neg, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact heL x.2 y.2
  let x := hT.fixedPoint
  have hx : T x = x := hT.fixedPoint_isFixedPt
  have hfx : f x = u := by
    have h := congrArg Subtype.val hx
    change u - (f x - x) = (x : ℂ) at h
    linear_combination -h
  have hx' : deriv f x ≠ 0 := by
    intro hz
    have h := he' x x.2
    have hdiff := (hf x (hsub x.2)).differentiableAt
    rw [show deriv e x = deriv f x - 1 by
      exact (deriv_sub hdiff differentiableAt_id).trans (by simp [deriv_id]) ,
      hz, zero_sub, norm_neg, norm_one] at h
    norm_num at h
  refine ⟨x, x.2, hfx, hx', ?_⟩
  intro y hy hyf
  let y' : X := ⟨y, hy⟩
  have hfixed : T y' = y' := by
    apply Subtype.ext
    change u - (f y - y) = y
    rw [hyf]
    abel
  exact congrArg Subtype.val (hT.fixedPoint_unique hfixed)



private lemma analyticOnNhd_of_unique_preimages {f g : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f V) (hmap : MapsTo g U V)
    (hderiv : ∀ u ∈ U, deriv f (g u) ≠ 0) (hfg : ∀ u ∈ U, f (g u) = u)
    (hunique : ∀ u ∈ U, ∀ z ∈ V, f z = u → z = g u) : AnalyticOnNhd ℂ g U := by
  intro u hu
  let x := g u
  have hx : x ∈ V := hmap hu
  have hfx : f x = u := hfg u hu
  have ha := hf x hx
  have hne := hderiv u hu
  let r := ha.hasStrictDerivAt.localInverse f (deriv f x) x hne
  have har : AnalyticAt ℂ r u := hfx ▸ ha.analyticAt_localInverse hne
  have hright : ∀ᶠ v in 𝓝 u, f (r v) = v :=
    hfx ▸ ha.hasStrictDerivAt.eventually_right_inverse hne
  have hrx : r u = x := hfx ▸ (ha.hasStrictDerivAt.eventually_left_inverse hne).self_of_nhds
  have hV' : ∀ᶠ v in 𝓝 u, r v ∈ V := har.continuousAt.eventually
    (by rw [hrx]; exact hV.mem_nhds hx : V ∈ 𝓝 (r u))
  refine har.congr ?_
  filter_upwards [hU.mem_nhds hu, hV', hright] with v hv hrv hfv
  exact hunique v hv (r v) hrv hfv

-- Olver states the positivity of the inner angle as a separate hypothesis.
set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
/-- A uniformly near-identity holomorphic function has an analytic inverse sufficiently far
out on each properly interior sector. The root is unique in a common intermediate sector.
Olver, Chapter 1, Theorem 6.1. -/
theorem exists_analytic_inverse_of_isEquivalent_sector {f : ℂ → ℂ}
    {R θ ω ω₁ ω₂ : ℝ} (hω : ω < Real.pi) (hω₂ : 0 < ω₂)
    (h₂₁ : ω₂ < ω₁) (h₁ : ω₁ < ω)
    (hf : AnalyticOnNhd ℂ f {z | R < ‖z‖ ∧ |(z * exp (-I * θ)).arg| ≤ ω})
    (he : f ~[comap norm atTop ⊓ 𝓟 {z | |(z * exp (-I * θ)).arg| ≤ ω}] id) :
    ∃ R₁ M : ℝ, R < R₁ ∧ 0 < R₁ ∧ R₁ < M ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g {u | M < ‖u‖ ∧ |(u * exp (-I * θ)).arg| ≤ ω₂} ∧
      (∀ u, M < ‖u‖ → |(u * exp (-I * θ)).arg| ≤ ω₂ →
        R₁ < ‖g u‖ ∧ |(g u * exp (-I * θ)).arg| ≤ ω₁ ∧ f (g u) = u ∧
          ∀ z, R₁ < ‖z‖ → |(z * exp (-I * θ)).arg| ≤ ω₁ → f z = u → z = g u) ∧
      g ~[comap norm atTop ⊓ 𝓟 {u | |(u * exp (-I * θ)).arg| ≤ ω₂}] id := by
  let β := (ω₁ + ω₂) / 2
  have hβ : ω₂ < β := by dsimp [β]; linarith
  have hβ₁ : β < ω₁ := by dsimp [β]; linarith
  have h₁π : ω₁ < π := h₁.trans hω
  obtain ⟨d, hd, hdsmall, hdarg⟩ :=
    exists_closedBall_mul_subset_openSector θ β ω₁ hβ₁ h₁π
  let δ := d / 2
  have hδ : 0 < δ := half_pos hd
  have hδsmall : δ ≤ 1 / 8 := by dsimp [δ]; linarith
  obtain ⟨B, hB⟩ := eventually_sector_of_isEquivalent
    (θ := θ) (ω := ω) he (by positivity : 0 < δ / 8)
  let R₁ := max (max R B) 1 + 1
  have hR : R < R₁ := by
    exact (le_max_left R B |>.trans (le_max_left (max R B) 1)).trans_lt (by dsimp [R₁]; linarith)
  have hBR : B < R₁ := by
    exact (le_max_right R B |>.trans (le_max_left (max R B) 1)).trans_lt (by dsimp [R₁]; linarith)
  have hR₁ : 0 < R₁ := by linarith [le_max_right (max R B) (1 : ℝ)]
  let M := 2 * R₁
  have hM : R₁ < M := by dsimp [M]; linarith
  let U := inverseSector M θ β
  let V := inverseSector R₁ θ ω₁
  have hU : IsOpen U := isOpen_inverseSector (hR₁.le.trans hM.le) (hβ₁.trans h₁π)
  have hV : IsOpen V := isOpen_inverseSector hR₁.le h₁π
  have hfV : AnalyticOnNhd ℂ f V := hf.mono fun z hz =>
    ⟨hR.trans hz.1, hz.2.le.trans h₁.le⟩
  have hU0 {u : ℂ} (hu : u ∈ U) : 0 < ‖u‖ := (hR₁.trans hM).trans hu.1
  have hball {u : ℂ} (hu : u ∈ U) :
      closedBall u (2 * (δ * ‖u‖)) ⊆ V := by
    intro w hw
    have huM : M < ‖u‖ := hu.1
    have huw : ‖w - u‖ ≤ 2 * (δ * ‖u‖) := by simpa [dist_eq_norm] using hw
    have hw1 : R₁ < ‖w‖ := by
      have h := norm_sub_norm_le u w
      rw [norm_sub_rev] at h
      dsimp [M] at huM
      have hδnorm := mul_le_mul_of_nonneg_right hδsmall (norm_nonneg u)
      linarith
    have hwD : w ∈ closedBall u (d * ‖u‖) := by
      have hrad : 2 * (δ * ‖u‖) = d * ‖u‖ := by dsimp [δ]; ring
      rw [← hrad]
      exact hw
    exact ⟨hw1, hdarg u (norm_pos_iff.mp (hU0 hu)) hu.2.le w hwD⟩
  have hballE {u : ℂ} (hu : u ∈ U) {w : ℂ} (hw : w ∈ closedBall u (2 * (δ * ‖u‖))) :
      ‖f w - w‖ ≤ δ * ‖u‖ / 4 := by
    have hVw := hball hu hw
    have hwC : w ∈ closedSector θ ω := hVw.2.le.trans h₁.le
    have hDist : ‖w - u‖ ≤ 2 * (δ * ‖u‖) := by simpa [dist_eq_norm] using hw
    have hnorm : ‖w‖ ≤ 2 * ‖u‖ := by
      have hδnorm := mul_le_mul_of_nonneg_right hδsmall (norm_nonneg u)
      linarith [norm_sub_norm_le w u, norm_nonneg u]
    calc
      _ ≤ δ / 8 * ‖w‖ := hB w hwC (hBR.le.trans hVw.1.le)
      _ ≤ δ / 8 * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by ring
  have hpreimage {u : ℂ} (hu : u ∈ U) {z : ℂ}
      (hzR : R₁ < ‖z‖) (hzω : |(z * exp (-I * θ)).arg| ≤ ω₁) (hzu : f z = u) :
      z ∈ closedBall u (δ * ‖u‖) := by
    have hE := hB z (hzω.trans h₁.le) (hBR.le.trans hzR.le)
    rw [hzu, norm_sub_rev] at hE
    have hhalf : ‖z - u‖ ≤ ‖z‖ / 2 :=
      hE.trans (by nlinarith [mul_le_mul_of_nonneg_right hδsmall (norm_nonneg z)])
    have hnorm : ‖z‖ ≤ 2 * ‖u‖ := by linarith [norm_sub_norm_le z u]
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ δ / 8 * ‖z‖ := hE
      _ ≤ δ / 8 * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ _ := by nlinarith [mul_pos hδ (hU0 hu)]
  have hex (u : ℂ) (hu : u ∈ U) :
      ∃ x ∈ closedBall u (δ * ‖u‖), x ∈ V ∧ f x = u ∧ deriv f x ≠ 0 ∧
        ∀ z, R₁ < ‖z‖ → |(z * exp (-I * θ)).arg| ≤ ω₁ → f z = u → z = x := by
    have hr : 0 < δ * ‖u‖ := mul_pos hδ (hU0 hu)
    obtain ⟨x, hx, hfx, hx', huniq⟩ := existsUnique_preimage_of_ball_error hr
      (hfV.mono (hball hu)) (fun _ hw => hballE hu hw)
    have hxV : x ∈ V := hball hu ((closedBall_subset_closedBall (by linarith)) hx)
    exact ⟨x, hx, hxV, hfx, hx', fun z hzR hzω hzu => huniq z (hpreimage hu hzR hzω hzu) hzu⟩
  classical
  let g (u : ℂ) := if hu : u ∈ U then (hex u hu).choose else 0
  have hg (u : ℂ) (hu : u ∈ U) :
      g u ∈ closedBall u (δ * ‖u‖) ∧ g u ∈ V ∧ f (g u) = u ∧ deriv f (g u) ≠ 0 ∧
        ∀ z, R₁ < ‖z‖ → |(z * exp (-I * θ)).arg| ≤ ω₁ → f z = u → z = g u := by
    simpa only [g, dite_eq_left hu] using (hex u hu).choose_spec
  have hga := analyticOnNhd_of_unique_preimages hU hV hfV (fun u hu => (hg u hu).2.1)
    (fun u hu => (hg u hu).2.2.2.1) (fun u hu => (hg u hu).2.2.1)
    (fun u hu z hz => (hg u hu).2.2.2.2 z hz.1 hz.2.le)
  refine ⟨R₁, M, hR, hR₁, hM, g, hga.mono (fun u hu => ⟨hu.1, hu.2.trans_lt hβ⟩), ?_, ?_⟩
  · intro u hu ha
    have hgu := hg u ⟨hu, ha.trans_lt hβ⟩
    exact ⟨hgu.2.1.1, hgu.2.1.2.le, hgu.2.2.1, hgu.2.2.2.2⟩
  · change (g - id) =o[comap norm atTop ⊓ 𝓟 {u | |(u * exp (-I * θ)).arg| ≤ ω₂}] id
    refine IsLittleO.of_bound fun ε hε => ?_
    obtain ⟨Bε, hBε⟩ := eventually_sector_of_isEquivalent
      (θ := θ) (ω := ω) he (by positivity : 0 < ε / 2)
    rw [eventually_inf_principal]
    have hlarge : ∀ᶠ u : ℂ in comap norm atTop, max M (2 * Bε) < ‖u‖ := by
      apply eventually_comap.mpr
      filter_upwards [eventually_gt_atTop (max M (2 * Bε))] with v hv
      intro u hu
      rw [hu]
      exact hv
    filter_upwards [hlarge] with u hu ha
    have huU : u ∈ U := ⟨(le_max_left _ _).trans_lt hu, ha.trans_lt hβ⟩
    have hgu := hg u huU
    have hDist : ‖g u - u‖ ≤ δ * ‖u‖ := by simpa [dist_eq_norm] using hgu.1
    have hδnorm := mul_le_mul_of_nonneg_right hδsmall (norm_nonneg u)
    have hgUpper : ‖g u‖ ≤ 2 * ‖u‖ := by linarith [norm_sub_norm_le (g u) u, norm_nonneg u]
    have hgLower : Bε ≤ ‖g u‖ := by
      have hh := (le_max_right M (2 * Bε)).trans_lt hu
      have hnorm := norm_sub_norm_le u (g u)
      rw [norm_sub_rev] at hnorm
      linarith
    have hE := hBε (g u) (hgu.2.1.2.le.trans h₁.le) hgLower
    rw [hgu.2.2.1, norm_sub_rev] at hE
    change ‖g u - u‖ ≤ ε * ‖u‖
    calc
      _ ≤ ε / 2 * ‖g u‖ := hE
      _ ≤ ε / 2 * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hgUpper (by positivity)
      _ = _ := by ring

end Complex
