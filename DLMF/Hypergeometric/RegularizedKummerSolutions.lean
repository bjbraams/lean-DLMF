/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMFMathlib.Analysis.Complex.IteratedDeriv
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The regularized twenty-four Kummer solutions

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 4,
equations (4.26)–(4.37), specifies eight solutions on each real interval separated
by zero and one. The eight-function generator below spells out every prefactor and
parameter. Regularization retains all lower parameters, although some solutions may
vanish or become dependent at exceptional parameters.

## Main results

* `eightSolutions_def`: The explicit vector is the defining formula for the eight Kummer expressions
* `eightSolutions_ode`: Every one of the eight expressions solves Gauss's equation on the unit
  interval
* `eightSolutions_inversion_ode`: The eight infinity expressions obtained by inversion solve Gauss's
  equation on `x>1`
* `eightSolutions_pfaff_inversion_ode`: The eight Pfaff-inversion expressions solve Gauss's equation
  on `x<0`
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric.KummerSolutions

/-- The eight regularized Kummer expressions on `0<t<1`.
Duverney (4.26)–(4.37). Complex powers use the principal branch;
all bases of the prefactors are positive on the stated real interval. -/
@[expose]
def eightSolutions (A B C : ℂ) (t : ℝ) : Fin 8 → ℂ :=
  ![regularizedGaussHypergeometric A B C t,
    (t : ℂ) ^ (1 - C) * regularizedGaussHypergeometric
      (A - C + 1) (B - C + 1) (2 - C) t,
    (1 - (t : ℂ)) ^ (C - A - B) * regularizedGaussHypergeometric (C - A) (C - B) C t,
    (t : ℂ) ^ (1 - C) * (1 - (t : ℂ)) ^ (C - A - B) *
      regularizedGaussHypergeometric (1 - A) (1 - B) (2 - C) t,
    regularizedGaussHypergeometric A B (A + B - C + 1) (1 - t),
    (1 - (t : ℂ)) ^ (C - A - B) * regularizedGaussHypergeometric
      (C - A) (C - B) (C - A - B + 1) (1 - t),
    (t : ℂ) ^ (1 - C) * regularizedGaussHypergeometric
      (A - C + 1) (B - C + 1) (A + B - C + 1) (1 - t),
    (t : ℂ) ^ (1 - C) * (1 - (t : ℂ)) ^ (C - A - B) *
      regularizedGaussHypergeometric (1 - A) (1 - B) (C - A - B + 1) (1 - t)]

/-- The explicit vector is the defining formula for the eight Kummer expressions.
Duverney (4.26)–(4.37). -/
theorem eightSolutions_def (A B C : ℂ) (t : ℝ) :
    eightSolutions A B C t =
      ![regularizedGaussHypergeometric A B C t,
        (t : ℂ) ^ (1 - C) * regularizedGaussHypergeometric
          (A - C + 1) (B - C + 1) (2 - C) t,
        (1 - (t : ℂ)) ^ (C - A - B) * regularizedGaussHypergeometric (C - A) (C - B) C t,
        (t : ℂ) ^ (1 - C) * (1 - (t : ℂ)) ^ (C - A - B) *
          regularizedGaussHypergeometric (1 - A) (1 - B) (2 - C) t,
        regularizedGaussHypergeometric A B (A + B - C + 1) (1 - t),
        (1 - (t : ℂ)) ^ (C - A - B) * regularizedGaussHypergeometric
          (C - A) (C - B) (C - A - B + 1) (1 - t),
        (t : ℂ) ^ (1 - C) * regularizedGaussHypergeometric
          (A - C + 1) (B - C + 1) (A + B - C + 1) (1 - t),
        (t : ℂ) ^ (1 - C) * (1 - (t : ℂ)) ^ (C - A - B) *
          regularizedGaussHypergeometric (1 - A) (1 - B) (C - A - B + 1) (1 - t)] := rfl

/-- Multiplication by the power at zero transports the shifted Gauss equation. -/
private theorem gaussOperator_mul_cpow {a b c z : ℂ} {F : ℂ → ℂ}
    (hz : z ∈ slitPlane) (hF : AnalyticAt ℂ F z)
    (hode : gaussOperator (a - c + 1) (b - c + 1) (2 - c) F z = 0) :
    gaussOperator a b c (fun w => w ^ (1 - c) * F w) z = 0 := by
  let U := {w : ℂ | AnalyticAt ℂ F w} ∩ slitPlane
  have hU : IsOpen U := (isOpen_analyticAt ℂ F).inter isOpen_slitPlane
  obtain ⟨h₁, h₂⟩ := iteratedDeriv_two_cpow_mul (s := 1 - c) hU
    (show z ∈ U from ⟨hF, hz⟩) (fun _ hw => hw.1) inter_subset_right
  have hne := slitPlane_ne_zero hz
  have e₁ : z ^ (1 - c - 1) = z ^ (1 - c) / z := by rw [cpow_sub _ _ hne, cpow_one]
  have e₂ : z ^ (1 - c - 2) = z ^ (1 - c) / z ^ 2 := by
    rw [cpow_sub _ _ hne, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  rw [gaussOperator, h₁, h₂, e₁, e₂]
  rw [gaussOperator] at hode
  set P := z ^ (1 - c)
  field_simp [hne]
  linear_combination (z * P) * hode

/-- Multiplication by the infinity power after inversion transports the Gauss equation. -/
private theorem gaussOperator_inv_cpow_mul {a b c z : ℂ} {F : ℂ → ℂ}
    (hz : z ∈ slitPlane) (hF : AnalyticAt ℂ F z⁻¹)
    (hode : gaussOperator a (a - c + 1) (a - b + 1) F z⁻¹ = 0) :
    gaussOperator a b c (fun w => w ^ (-a) * F w⁻¹) z = 0 := by
  have hne := slitPlane_ne_zero hz
  have hA : ∀ᶠ w : ℂ in 𝓝 z, AnalyticAt ℂ F w⁻¹ :=
    (continuousAt_inv₀ hne).tendsto.eventually hF.eventually_analyticAt
  have hS : ∀ᶠ w : ℂ in 𝓝 z, w ∈ slitPlane := isOpen_slitPlane.mem_nhds hz
  obtain ⟨U, hUdata, hU, hzU⟩ := eventually_nhds_iff.mp (hA.and hS)
  obtain ⟨h₁, h₂⟩ := iteratedDeriv_two_cpow_mul_recip (s := -a) hU hzU
    (fun w hw => (hUdata w hw).1) (fun w hw => (hUdata w hw).2)
  have e₁ : z ^ (-a - 1) = z ^ (-a) / z := by rw [cpow_sub _ _ hne, cpow_one]
  have e₂ : z ^ (-a - 1 - 1) = z ^ (-a) / z ^ 2 := by
    rw [sub_sub, cpow_sub _ _ hne, show (1 + 1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  rw [gaussOperator, h₁, h₂, e₁, e₂]
  rw [gaussOperator] at hode
  set P := z ^ (-a)
  set u := z⁻¹ with hu_def
  have hu₀ : u ≠ 0 := inv_ne_zero hne
  have hz' : z = u⁻¹ := (inv_inv z).symm
  rw [hz']
  field_simp [hu₀]
  linear_combination (-(P * u)) * hode

/-- Real restrictions of holomorphic Gauss solutions satisfy the stated real-variable equation. -/
private theorem gaussODE_of_complex_extension {a b c : ℂ} {f : ℝ → ℂ} {F : ℂ → ℂ}
    {x : ℝ} (hF : AnalyticAt ℂ F x) (hode : gaussOperator a b c F x = 0)
    (hfg : f =ᶠ[𝓝 x] fun t : ℝ => F t) :
    (x : ℂ) * (1 - x) * iteratedDeriv 2 f x +
      (c - (a + b + 1) * x) * deriv f x - a * b * f x = 0 := by
  let U := {z : ℂ | AnalyticAt ℂ F z}
  have hU : IsOpen U := isOpen_analyticAt ℂ F
  have hD : DifferentiableOn ℂ F U := fun _ hz => hz.differentiableAt.differentiableWithinAt
  have h₁ := Complex.iteratedDeriv_comp_ofReal_of_differentiableOn hU hD 1 hF
  have h₂ := Complex.iteratedDeriv_comp_ofReal_of_differentiableOn hU hD 2 hF
  simp only [iteratedDeriv_one] at h₁
  rw [hfg.iteratedDeriv_eq 2, hfg.deriv_eq, hfg.eq_of_nhds, h₁, h₂]
  exact hode

/-- The regularized Gauss function satisfies the Gauss differential equation. -/
private theorem gaussOperator_regularized (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    gaussOperator a b c (regularizedGaussHypergeometric a b c) z = 0 := by
  rw [gaussOperator, iteratedDeriv_regularizedGaussHypergeometric a b c 2 hz,
    deriv_regularizedGaussHypergeometric a b c hz]
  exact regularizedGaussHypergeometric_ode a b c hz

/-- The open vertical strip between the lines of real parts zero and one. -/
private def kummerStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

/-- Real points strictly between zero and one lie in the vertical strip. -/
private theorem ofReal_mem_kummerStrip {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ kummerStrip := by
  simpa only [kummerStrip, mem_ofPred_eq, ofReal_re, mem_Ioo] using ht

/-- The vertical strip avoids the Gauss branch cut. -/
private theorem kummerStrip_mem_cutPlane {z : ℂ} (hz : z ∈ kummerStrip) :
    z ∈ cutPlane := by
  apply mem_cutPlane.mpr
  left
  simpa only [sub_re, one_re, sub_pos] using hz.2

/-- Reflection about one half preserves the vertical strip. -/
private theorem kummerStrip_one_sub {z : ℂ} (hz : z ∈ kummerStrip) : 1 - z ∈ kummerStrip := by
  change 0 < (1 - z).re ∧ (1 - z).re < 1
  simp only [sub_re, one_re]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- On the unit strip, Euler's identities reduce the eight expressions to four
holomorphic solutions of the complex Gauss equation. -/
private theorem exists_eightSolutions_extension (a b c : ℂ) (i : Fin 8) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F kummerStrip ∧
      (∀ z ∈ kummerStrip, gaussOperator a b c F z = 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, eightSolutions a b c t i = F t := by
  let c' := a + b - c + 1
  let F₀ := regularizedGaussHypergeometric a b c
  let G₁ := regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c)
  let F₁ : ℂ → ℂ := fun z => z ^ (1 - c) * G₁ z
  let G₂ := regularizedGaussHypergeometric a b c'
  let F₂ : ℂ → ℂ := fun z => G₂ (1 - z)
  let G₃ := regularizedGaussHypergeometric (a - c' + 1) (b - c' + 1) (2 - c')
  let H₃ : ℂ → ℂ := fun z => z ^ (1 - c') * G₃ z
  let F₃ : ℂ → ℂ := fun z => H₃ (1 - z)
  have hc : ∀ z ∈ kummerStrip, z ∈ cutPlane := fun _ hz => kummerStrip_mem_cutPlane hz
  have hs : ∀ z ∈ kummerStrip, z ∈ slitPlane := fun _ hz => Or.inl hz.1
  have h₀ : AnalyticOnNhd ℂ F₀ kummerStrip ∧ ∀ z ∈ kummerStrip, gaussOperator a b c F₀ z = 0 :=
    ⟨fun z hz => analyticAt_regularizedGaussHypergeometric a b c (hc z hz),
      fun z hz => gaussOperator_regularized a b c (hc z hz)⟩
  have h₁ : AnalyticOnNhd ℂ F₁ kummerStrip ∧ ∀ z ∈ kummerStrip, gaussOperator a b c F₁ z = 0 := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact (analyticAt_id.cpow analyticAt_const (hs z hz)).mul
        (analyticAt_regularizedGaussHypergeometric _ _ _ (hc z hz))
    · exact gaussOperator_mul_cpow (hs z hz)
        (analyticAt_regularizedGaussHypergeometric _ _ _ (hc z hz))
        (gaussOperator_regularized _ _ _ (hc z hz))
  have h₂ : AnalyticOnNhd ℂ F₂ kummerStrip ∧ ∀ z ∈ kummerStrip, gaussOperator a b c F₂ z = 0 := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact AnalyticAt.comp (g := G₂) (f := fun z => 1 - z)
        (analyticAt_regularizedGaussHypergeometric a b c' (hc (1 - z) (kummerStrip_one_sub hz)))
        (analyticAt_const.sub analyticAt_id)
    · change gaussOperator a b c (fun w => G₂ (1 - w)) z = 0
      rw [gaussOperator_comp_one_sub]
      exact gaussOperator_regularized _ _ _ (hc (1 - z) (kummerStrip_one_sub hz))
  have h₃ : AnalyticOnNhd ℂ F₃ kummerStrip ∧ ∀ z ∈ kummerStrip, gaussOperator a b c F₃ z = 0 := by
    have hG : AnalyticOnNhd ℂ G₃ kummerStrip := fun z hz =>
      analyticAt_regularizedGaussHypergeometric _ _ _ (hc z hz)
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hp : AnalyticAt ℂ H₃ (1 - z) :=
        (analyticAt_id.cpow analyticAt_const (hs _ (kummerStrip_one_sub hz))).mul
          (hG _ (kummerStrip_one_sub hz))
      exact AnalyticAt.comp (g := H₃) (f := fun w => 1 - w) hp (analyticAt_const.sub analyticAt_id)
    · change gaussOperator a b c (fun w => H₃ (1 - w)) z = 0
      rw [gaussOperator_comp_one_sub]
      exact gaussOperator_mul_cpow (hs _ (kummerStrip_one_sub hz))
        (hG _ (kummerStrip_one_sub hz)) (gaussOperator_regularized _ _ _
          (hc _ (kummerStrip_one_sub hz)))
  have htCut (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (t : ℂ) ∈ cutPlane :=
    hc t (ofReal_mem_kummerStrip ht)
  have htCut' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - (t : ℂ) ∈ cutPlane :=
    hc _ (kummerStrip_one_sub (ofReal_mem_kummerStrip ht))
  have h5 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      eightSolutions a b c t (5 : Fin 8) = F₃ t := by
    change (1 - (t : ℂ)) ^ (c - a - b) * regularizedGaussHypergeometric
      (c - a) (c - b) (c - a - b + 1) (1 - t) =
        (1 - (t : ℂ)) ^ (1 - c') * G₃ (1 - t)
    dsimp only [G₃, c']
    rw [show 1 - (a + b - c + 1) = c - a - b by ring,
      show a - (a + b - c + 1) + 1 = c - b by ring,
      show b - (a + b - c + 1) + 1 = c - a by ring,
      show 2 - (a + b - c + 1) = c - a - b + 1 by ring,
      regularizedGaussHypergeometric_symm (c - a) (c - b) _ (htCut' t ht)]
  have hcancel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (t : ℂ) ^ (1 - c) * (t : ℂ) ^ (c - 1) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
      show 1 - c + (c - 1) = 0 by ring, cpow_zero]
  fin_cases i
  · exact ⟨F₀, h₀.1, h₀.2, fun _ _ => rfl⟩
  · exact ⟨F₁, h₁.1, h₁.2, fun _ _ => rfl⟩
  · refine ⟨F₀, h₀.1, h₀.2, fun t ht => ?_⟩
    exact (regularizedGaussHypergeometric_euler a b c (htCut t ht)).symm
  · refine ⟨F₁, h₁.1, h₁.2, fun t ht => ?_⟩
    have h := regularizedGaussHypergeometric_euler
      (a - c + 1) (b - c + 1) (2 - c) (htCut t ht)
    rw [show 2 - c - (a - c + 1) - (b - c + 1) = c - a - b by ring,
      show 2 - c - (a - c + 1) = 1 - a by ring,
      show 2 - c - (b - c + 1) = 1 - b by ring] at h
    change (t : ℂ) ^ (1 - c) * (1 - (t : ℂ)) ^ (c - a - b) *
      regularizedGaussHypergeometric (1 - a) (1 - b) (2 - c) t =
      (t : ℂ) ^ (1 - c) * G₁ t
    rw [mul_assoc, ← h]
  · exact ⟨F₂, h₂.1, h₂.2, fun _ _ => rfl⟩
  · exact ⟨F₃, h₃.1, h₃.2, h5⟩
  · refine ⟨F₂, h₂.1, h₂.2, fun t ht => ?_⟩
    change (t : ℂ) ^ (1 - c) * regularizedGaussHypergeometric
      (a - c + 1) (b - c + 1) c' (1 - t) = G₂ (1 - t)
    have h := regularizedGaussHypergeometric_euler
      (a - c + 1) (b - c + 1) c' (htCut' t ht)
    rw [show 1 - (1 - (t : ℂ)) = t by ring,
      show c' - (a - c + 1) - (b - c + 1) = c - 1 by dsimp only [c']; ring,
      show c' - (a - c + 1) = b by dsimp only [c']; ring,
      show c' - (b - c + 1) = a by dsimp only [c']; ring] at h
    rw [h, ← mul_assoc, hcancel t ht, one_mul]
    exact regularizedGaussHypergeometric_symm b a c' (htCut' t ht)
  · refine ⟨F₃, h₃.1, h₃.2, fun t ht => ?_⟩
    rw [← h5 t ht]
    change (t : ℂ) ^ (1 - c) * (1 - (t : ℂ)) ^ (c - a - b) *
      regularizedGaussHypergeometric (1 - a) (1 - b) (c - a - b + 1) (1 - t) =
        (1 - (t : ℂ)) ^ (c - a - b) * regularizedGaussHypergeometric
          (c - a) (c - b) (c - a - b + 1) (1 - t)
    have h := regularizedGaussHypergeometric_euler (1 - a) (1 - b) (c - a - b + 1) (htCut' t ht)
    rw [show 1 - (1 - (t : ℂ)) = t by ring,
      show c - a - b + 1 - (1 - a) - (1 - b) = c - 1 by ring,
      show c - a - b + 1 - (1 - a) = c - b by ring,
      show c - a - b + 1 - (1 - b) = c - a by ring,
      regularizedGaussHypergeometric_symm (c - b) (c - a) _ (htCut' t ht)] at h
    rw [h, show (t : ℂ) ^ (1 - c) * (1 - (t : ℂ)) ^ (c - a - b) *
        ((t : ℂ) ^ (c - 1) * regularizedGaussHypergeometric
          (c - a) (c - b) (c - a - b + 1) (1 - t)) =
      ((t : ℂ) ^ (1 - c) * (t : ℂ) ^ (c - 1)) * ((1 - (t : ℂ)) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - t)) by ring,
      hcancel t ht, one_mul]

/-- Every one of the eight expressions solves Gauss's equation on the unit interval.
Duverney (4.26)–(4.37). -/
theorem eightSolutions_ode (a b c : ℂ) (i : Fin 8) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x : ℂ) * (1 - x) * iteratedDeriv 2 (fun t => eightSolutions a b c t i) x +
      (c - (a + b + 1) * x) * deriv (fun t => eightSolutions a b c t i) x -
        a * b * eightSolutions a b c x i = 0 := by
  obtain ⟨F, hF, hode, he⟩ := exists_eightSolutions_extension a b c i
  have hx' := ofReal_mem_kummerStrip hx
  refine gaussODE_of_complex_extension (hF x hx') (hode x hx') ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using he t ht

/-- The reciprocal of a real number greater than one lies strictly between zero and one. -/
private theorem inv_mem_unitInterval_of_one_lt {x : ℝ} (hx : 1 < x) :
    x⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩

/-- The eight infinity expressions obtained by inversion solve Gauss's equation on `x>1`.
Duverney (4.26)–(4.37). -/
theorem eightSolutions_inversion_ode (a b c : ℂ) (i : Fin 8) {x : ℝ} (hx : 1 < x) :
    let y : ℝ → ℂ := fun t => (t : ℂ) ^ (-a) *
      eightSolutions a (a - c + 1) (a - b + 1) t⁻¹ i
    (x : ℂ) * (1 - x) * iteratedDeriv 2 y x +
      (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0 := by
  obtain ⟨F, hF, hode, he⟩ := exists_eightSolutions_extension a (a - c + 1) (a - b + 1) i
  let G : ℂ → ℂ := fun w => w ^ (-a) * F w⁻¹
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx₀
  have hu : (x : ℂ)⁻¹ ∈ kummerStrip := by
    rw [← ofReal_inv]
    exact ofReal_mem_kummerStrip (inv_mem_unitInterval_of_one_lt hx)
  have han : AnalyticAt ℂ G x :=
    (analyticAt_id.cpow analyticAt_const hs).mul
      (AnalyticAt.comp (g := F) (f := fun w : ℂ => w⁻¹)
        (hF _ hu) (analyticAt_id.inv (slitPlane_ne_zero hs)))
  have hG := gaussOperator_inv_cpow_mul (a := a) (b := b) (c := c) hs (hF _ hu) (hode _ hu)
  dsimp only
  refine gaussODE_of_complex_extension han hG ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  change (t : ℂ) ^ (-a) * eightSolutions a (a - c + 1) (a - b + 1) t⁻¹ i =
    (t : ℂ) ^ (-a) * F (t : ℂ)⁻¹
  rw [← ofReal_inv, he _ (inv_mem_unitInterval_of_one_lt ht)]

/-- The eight Pfaff-inversion expressions solve Gauss's equation on `x<0`.
Duverney (4.26)–(4.37). -/
theorem eightSolutions_pfaff_inversion_ode (a b c : ℂ) (i : Fin 8) {x : ℝ} (hx : x < 0) :
    let y : ℝ → ℂ := fun t => (1 - (t : ℂ)) ^ (-a) *
      eightSolutions a (c - b) (a - b + 1) (1 - t)⁻¹ i
    (x : ℂ) * (1 - x) * iteratedDeriv 2 y x +
      (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0 := by
  obtain ⟨F, hF, hode, he⟩ := exists_eightSolutions_extension a (c - b) (a - b + 1) i
  let G : ℂ → ℂ := fun w => w ^ (-a) * F w⁻¹
  let H : ℂ → ℂ := fun w => G (1 - w)
  have hx₀ : 1 < 1 - x := by linarith
  have hs : 1 - (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hu : (1 - (x : ℂ))⁻¹ ∈ kummerStrip := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv]
    exact ofReal_mem_kummerStrip (inv_mem_unitInterval_of_one_lt hx₀)
  have han : AnalyticAt ℂ G (1 - (x : ℂ)) :=
    (analyticAt_id.cpow analyticAt_const hs).mul
      (AnalyticAt.comp (g := F) (f := fun w : ℂ => w⁻¹)
        (hF _ hu) (analyticAt_id.inv (slitPlane_ne_zero hs)))
  have hH : AnalyticAt ℂ H x :=
    AnalyticAt.comp (f := fun w : ℂ => 1 - w) (g := G) han (analyticAt_const.sub analyticAt_id)
  have hG : gaussOperator a b c H x = 0 := by
    change gaussOperator a b c (fun w => G (1 - w)) x = 0
    rw [gaussOperator_comp_one_sub]
    apply gaussOperator_inv_cpow_mul hs (hF _ hu)
    rw [show a - (a + b - c + 1) + 1 = c - b by ring]
    exact hode _ hu
  dsimp only
  refine gaussODE_of_complex_extension hH hG ?_
  filter_upwards [Iio_mem_nhds hx] with t ht
  change (1 - (t : ℂ)) ^ (-a) * eightSolutions a (c - b) (a - b + 1) (1 - t)⁻¹ i =
    (1 - (t : ℂ)) ^ (-a) * F (1 - (t : ℂ))⁻¹
  have hEq : (((1 - t)⁻¹ : ℝ) : ℂ) = (1 - (t : ℂ))⁻¹ := by push_cast; rfl
  rw [← hEq, he _ (inv_mem_unitInterval_of_one_lt (by linarith [show t < 0 from ht]))]

end DLMF.Hypergeometric.KummerSolutions
