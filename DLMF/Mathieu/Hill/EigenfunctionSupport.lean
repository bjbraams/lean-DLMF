/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.Floquet.EigenvalueData
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Real Hill eigenspaces and their inner products

The complex multiplier eigenspace has dimension at most two, by uniqueness for the
initial-value problem. Its solutions with real values supply an orthonormal family of
the same dimension. Green's identity gives orthogonality at distinct eigenvalues.
-/

noncomputable section

open Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology Real

namespace DLMF.Mathieu

/-- A real-valued Hill solution with the prescribed real multiplier. -/
private def IsRealHillMultiplierMode (Q : ℝ → ℝ) (lam s : ℝ) (w : ℝ → ℝ) : Prop :=
  (fun x => (w x : ℂ)) ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s

/-- A real multiplier mode solves the Hill equation. -/
private theorem IsRealHillMultiplierMode.solution {Q : ℝ → ℝ} {lam s : ℝ} {w : ℝ → ℝ}
    (hw : IsRealHillMultiplierMode Q lam s w) :
    IsHillSolution (fun x => (Q x : ℂ)) lam (fun x => (w x : ℂ)) := hw.1

/-- Translation by π multiplies the mode by its Floquet multiplier. -/
private theorem IsRealHillMultiplierMode.multiplier {Q : ℝ → ℝ} {lam s : ℝ} {w : ℝ → ℝ}
    (hw : IsRealHillMultiplierMode Q lam s w) (x : ℝ) : w (x + Real.pi) = s * w x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  exact hw.2 x

/-- Constant multiples preserve the real multiplier conditions. -/
private theorem IsRealHillMultiplierMode.const_smul {Q : ℝ → ℝ} {lam s c : ℝ} {w : ℝ → ℝ}
    (hw : IsRealHillMultiplierMode Q lam s w) : IsRealHillMultiplierMode Q lam s (c • w) := by
  unfold IsRealHillMultiplierMode at hw ⊢
  have he : (fun x => ((c • w) x : ℂ)) = (c : ℂ) • (fun x => (w x : ℂ)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [he]
  exact (hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s).smul_mem (c : ℂ) hw

/-- Subtracting modes with matching energy and multiplier preserves both conditions. -/
private theorem IsRealHillMultiplierMode.sub {Q : ℝ → ℝ} {lam s : ℝ} {u v : ℝ → ℝ}
    (hu : IsRealHillMultiplierMode Q lam s u) (hv : IsRealHillMultiplierMode Q lam s v) :
    IsRealHillMultiplierMode Q lam s (u - v) := by
  unfold IsRealHillMultiplierMode at hu hv ⊢
  have he : (fun x => ((u - v) x : ℂ)) = (fun x => (u x : ℂ)) - (fun x => (v x : ℂ)) := by
    funext x
    simp only [Pi.sub_apply, Complex.ofReal_sub]
  rw [he]
  exact (hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s).sub_mem hu hv

/-- Taking the real part of a complex solution commutes with real differentiation. -/
private theorem hasDerivAt_hillSolution_re {Q : ℝ → ℂ} {lam : ℂ} {w : ℝ → ℂ}
    (hw : IsHillSolution Q lam w) (x : ℝ) :
    HasDerivAt (fun x => (w x).re) (deriv w x).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hw.differentiable x).hasDerivAt

/-- Taking the real part preserves the equation at real potential and eigenvalue. -/
private theorem hasDerivAt_deriv_hillSolution_re {Q : ℝ → ℝ} {lam : ℝ} {w : ℝ → ℂ}
    (hw : IsHillSolution (fun x => (Q x : ℂ)) lam w) (x : ℝ) :
    HasDerivAt (deriv (fun x => (w x).re)) (-(lam + Q x) * (w x).re) x := by
  have hd : deriv (fun x => (w x).re) = fun x => (deriv w x).re :=
    funext fun x => (hasDerivAt_hillSolution_re hw x).deriv
  rw [hd]
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hw.hasDerivAt_deriv x)
  simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul] using h

/-- The real part of a multiplier solution is a real multiplier mode. -/
private theorem isRealHillMultiplierMode_re {Q : ℝ → ℝ} {lam s : ℝ} {w : ℝ → ℂ}
    (hw : w ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s) :
    IsRealHillMultiplierMode Q lam s (fun x => (w x).re) := by
  have hw' : IsHillSolution (fun x => (Q x : ℂ)) lam w := hw.1
  have h₁ (x : ℝ) : HasDerivAt (fun x => ((w x).re : ℂ))
      (((deriv w x).re : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_hillSolution_re hw' x)
  have hd : deriv (fun x => ((w x).re : ℂ)) = fun x => (((deriv w x).re : ℝ) : ℂ) :=
    funext fun x => (h₁ x).deriv
  refine ⟨⟨fun x => (h₁ x).differentiableAt, fun x => ?_⟩, fun x => ?_⟩
  · rw [hd]
    have he : deriv (fun x => (w x).re) = fun x => (deriv w x).re :=
      funext fun x => (hasDerivAt_hillSolution_re hw' x).deriv
    have hh := hasDerivAt_deriv_hillSolution_re hw' x
    rw [he] at hh
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_add] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hh
  · have hh := congrArg Complex.re (hw.2 x)
    change (((w (x + Real.pi)).re : ℝ) : ℂ) = (s : ℂ) * ((w x).re : ℂ)
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by simpa only [Complex.re_ofReal_mul] using hh)

/-- A nonzero complex eigenspace at real parameters contains a nonzero real mode. -/
private theorem exists_ne_zero_realHillMultiplierMode {Q : ℝ → ℝ} {lam s : ℝ}
    (h : hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s ≠ ⊥) :
    ∃ w : ℝ → ℝ, w ≠ 0 ∧ IsRealHillMultiplierMode Q lam s w := by
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_cases hre : (fun x => (w x).re) = 0
  · let v : ℝ → ℂ := (-I) • w
    have hv : v ∈ hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s :=
      Submodule.smul_mem _ _ hw
    refine ⟨fun x => (v x).re, ?_, isRealHillMultiplierMode_re hv⟩
    intro hz
    apply hne
    funext x
    apply Complex.ext
    · exact congrFun hre x
    · have h' := congrFun hz x
      simpa [v, Pi.smul_apply, smul_eq_mul, Complex.mul_re] using h'
  · exact ⟨_, hre, isRealHillMultiplierMode_re hw⟩

/-- A mode with multiplier ±1 is periodic with period 2π. -/
private theorem IsRealHillMultiplierMode.periodic {Q : ℝ → ℝ} {lam s : ℝ} {w : ℝ → ℝ}
    (hw : IsRealHillMultiplierMode Q lam s w) (hs : s = 1 ∨ s = -1) :
    Function.Periodic w (2 * Real.pi) := by
  intro x
  rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring, hw.multiplier, hw.multiplier]
  rcases hs with rfl | rfl <;> simp

/-- A real Hill solution is continuous. -/
private theorem continuous_of_realHillSolution {Q : ℝ → ℝ} {lam : ℝ} {w : ℝ → ℝ}
    (hw : IsHillSolution (fun x => (Q x : ℂ)) lam (fun x => (w x : ℂ))) :
    Continuous w := by
  simpa only [Function.comp_def, Complex.ofReal_re] using
    Complex.continuous_re.comp hw.differentiable.continuous

/-- The Hill equation gives the derivative of the first derivative. -/
private theorem hasDerivAt_deriv_realHillSolution {Q : ℝ → ℝ} {lam : ℝ} {w : ℝ → ℝ}
    (hw : IsHillSolution (fun x => (Q x : ℂ)) lam (fun x => (w x : ℂ))) (x : ℝ) :
    HasDerivAt (deriv w) (-(lam + Q x) * w x) x := by
  simpa only [Complex.ofReal_re] using hasDerivAt_deriv_hillSolution_re hw x

/-- The mean bilinear product of two real functions over a full period. -/
private def hillIntervalPairing (u v : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..2 * Real.pi, u x * v x

/-- The real interval pairing is symmetric. -/
private theorem hillIntervalPairing_comm (u v : ℝ → ℝ) :
    hillIntervalPairing u v = hillIntervalPairing v u := by
  simp only [hillIntervalPairing, mul_comm (u _)]

/-- Scaling the left mode scales the pairing. -/
private theorem hillIntervalPairing_smul_left (c : ℝ) (u v : ℝ → ℝ) :
    hillIntervalPairing (c • u) v = c * hillIntervalPairing u v := by
  simp only [hillIntervalPairing, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Scaling the right mode scales the pairing. -/
private theorem hillIntervalPairing_smul_right (c : ℝ) (u v : ℝ → ℝ) :
    hillIntervalPairing u (c • v) = c * hillIntervalPairing u v := by
  rw [hillIntervalPairing_comm, hillIntervalPairing_smul_left, hillIntervalPairing_comm v u]

/-- The pairing distributes over subtraction of integrable right modes. -/
private theorem hillIntervalPairing_sub_right {u v w : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    hillIntervalPairing u (v - w) = hillIntervalPairing u v - hillIntervalPairing u w := by
  have hvI : IntervalIntegrable (fun x => u x * v x) volume 0 (2 * Real.pi) :=
    (hu.mul hv).intervalIntegrable _ _
  have hwI : IntervalIntegrable (fun x => u x * w x) volume 0 (2 * Real.pi) :=
    (hu.mul hw).intervalIntegrable _ _
  simp only [hillIntervalPairing, Pi.sub_apply, mul_sub]
  rw [intervalIntegral.integral_sub hvI hwI, mul_sub]

/-- Every nonzero real Hill mode has a positive mean square. -/
private theorem hillIntervalPairing_pos_self {Q : ℝ → ℝ} {lam s : ℝ} {w : ℝ → ℝ}
    (hQc : Continuous (fun x => (Q x : ℂ))) (hw : IsRealHillMultiplierMode Q lam s w)
    (hne : w ≠ 0) : 0 < hillIntervalPairing w w := by
  have hneC : (fun x => (w x : ℂ)) ≠ 0 := by
    intro he
    apply hne
    funext x
    exact Complex.ofReal_injective (congrFun he x)
  have hp := integral_normSq_hillSolution_pos hQc hw.solution hneC
  simp only [Complex.normSq_ofReal, ← sq] at hp
  have hc : Continuous (fun x => w x ^ 2) := (continuous_of_realHillSolution hw.solution).pow 2
  have hRight : 0 ≤ ∫ x in Real.pi..2 * Real.pi, w x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 Real.pi)
    (hc.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hI : 0 < ∫ x in (0 : ℝ)..2 * Real.pi, w x ^ 2 := hsum ▸ (add_pos_of_pos_of_nonneg hp hRight)
  simp only [hillIntervalPairing, ← sq]
  exact mul_pos (by positivity) hI

/-- Normalize a real Hill mode in the mean bilinear product. -/
private def normalizedRealHillMode (w : ℝ → ℝ) : ℝ → ℝ :=
  (Real.sqrt (hillIntervalPairing w w))⁻¹ • w

/-- Normalization gives unit self-pairing for a nonzero real mode. -/
private theorem hillIntervalPairing_normalized_self {w : ℝ → ℝ}
    (h : 0 < hillIntervalPairing w w) :
    hillIntervalPairing (normalizedRealHillMode w) (normalizedRealHillMode w) = 1 := by
  rw [normalizedRealHillMode, hillIntervalPairing_smul_left, hillIntervalPairing_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The derivative of a periodic function is periodic, with the same period. -/
private theorem periodic_deriv_real {u : ℝ → ℝ} {p : ℝ} (hu : Function.Periodic u p) :
    Function.Periodic (deriv u) p := fun x => by
  have h := congrArg (fun f => deriv f x) (show (fun x => u (x + p)) = u from funext hu)
  rwa [deriv_comp_add_const] at h

/-- Distinct eigenvalues give orthogonal full-period modes. -/
private theorem hillIntervalPairing_eq_zero_of_ne {Q : ℝ → ℝ} {l₁ l₂ : ℝ} {u v : ℝ → ℝ}
    (hu : IsHillSolution (fun x => (Q x : ℂ)) l₁ (fun x => (u x : ℂ)))
    (hv : IsHillSolution (fun x => (Q x : ℂ)) l₂ (fun x => (v x : ℂ)))
    (pu : Function.Periodic u (2 * Real.pi)) (pv : Function.Periodic v (2 * Real.pi))
    (hne : l₁ ≠ l₂) : hillIntervalPairing u v = 0 := by
  let W (x : ℝ) := u x * deriv v x - deriv u x * v x
  have hdu (x : ℝ) : HasDerivAt u (deriv u x) x := by
    have h : HasDerivAt u (deriv (fun y => (u y : ℂ)) x).re x := by
      simpa only [Complex.ofReal_re] using hasDerivAt_hillSolution_re hu x
    exact h.congr_deriv h.deriv.symm
  have hdv (x : ℝ) : HasDerivAt v (deriv v x) x := by
    have h : HasDerivAt v (deriv (fun y => (v y : ℂ)) x).re x := by
      simpa only [Complex.ofReal_re] using hasDerivAt_hillSolution_re hv x
    exact h.congr_deriv h.deriv.symm
  have hW (x : ℝ) : HasDerivAt W ((l₁ - l₂) * (u x * v x)) x :=
    (((hdu x).mul (hasDerivAt_deriv_realHillSolution hv x)).sub
      ((hasDerivAt_deriv_realHillSolution hu x).mul (hdv x))).congr_deriv (by ring)
  have hI : IntervalIntegrable (fun x => (l₁ - l₂) * (u x * v x)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_of_realHillSolution hu).mul
      (continuous_of_realHillSolution hv))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x) hI
  have hWper : Function.Periodic W (2 * Real.pi) := fun x => by
    dsimp only [W]
    rw [pu x, pv x, periodic_deriv_real pu x, periodic_deriv_real pv x]
  have hEq : W (2 * Real.pi) = W 0 := by simpa only [zero_add] using hWper 0
  rw [intervalIntegral.integral_const_mul, hEq, sub_self] at hftc
  have hzero := (mul_eq_zero.mp hftc).resolve_left (sub_ne_zero.mpr hne)
  simp only [hillIntervalPairing, hzero, mul_zero]

/-- If the multiplier eigenspace has dimension two, all initial data occur. -/
private theorem exists_realHillModes_with_initialData {Q : ℝ → ℝ} {lam s : ℝ}
    (hQc : Continuous (fun x => (Q x : ℂ)))
    (h₂ : hillEigenMultiplicity Q s lam = 2) :
    ∃ u v : ℝ → ℝ, IsRealHillMultiplierMode Q lam s u ∧ IsRealHillMultiplierMode Q lam s v ∧
      u 0 = 1 ∧ v 0 = 0 ∧ deriv v 0 = 1 := by
  let M := hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s
  let J := hillMultiplierInitialData (fun x => (Q x : ℂ)) lam s
  let _ := finite_hillMultiplierSolutions hQc (lam : ℂ) (s : ℂ)
  have he : Module.finrank ℂ M = Module.finrank ℂ (ℂ × ℂ) := by
    rw [← show hillEigenMultiplicity Q (s : ℂ) lam = Module.finrank ℂ M from rfl]
    simpa using h₂
  have hsurj : Function.Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (injective_hillMultiplierInitialData hQc lam s)
  obtain ⟨U, hU⟩ := hsurj (1, 0)
  obtain ⟨V, hV⟩ := hsurj (0, 1)
  have hU₀ := congrArg Prod.fst hU
  have hV₀ := congrArg Prod.fst hV
  have hV₁ := congrArg Prod.snd hV
  change U.1 0 = 1 at hU₀
  change V.1 0 = 0 at hV₀
  change deriv V.1 0 = 1 at hV₁
  refine ⟨fun x => (U.1 x).re, fun x => (V.1 x).re, isRealHillMultiplierMode_re U.2,
    isRealHillMultiplierMode_re V.2, by simp only [hU₀, one_re], by simp only [hV₀, zero_re], ?_⟩
  rw [(hasDerivAt_hillSolution_re V.2.1 0).deriv, hV₁, one_re]

/-- Initial data in the two-dimensional multiplier space give an orthonormal pair. -/
private theorem exists_orthonormal_realHillMode_pair {Q : ℝ → ℝ} {lam s : ℝ}
    (hQc : Continuous (fun x => (Q x : ℂ))) (h₂ : hillEigenMultiplicity Q s lam = 2) :
    ∃ u v : ℝ → ℝ, IsRealHillMultiplierMode Q lam s u ∧ IsRealHillMultiplierMode Q lam s v ∧
      hillIntervalPairing u u = 1 ∧ hillIntervalPairing v v = 1 ∧ hillIntervalPairing u v = 0 := by
  obtain ⟨u, v, hu, hv, hu₀, hv₀, hv₁⟩ := exists_realHillModes_with_initialData hQc h₂
  have hune : u ≠ 0 := by intro h; simp [h] at hu₀
  have hvne : v ≠ 0 := by intro h; simp [h] at hv₁
  have huP := hillIntervalPairing_pos_self hQc hu hune
  let c := hillIntervalPairing u v / hillIntervalPairing u u
  let w := v - c • u
  have hw : IsRealHillMultiplierMode Q lam s w := hv.sub (hu.const_smul (c := c))
  have hwne : w ≠ 0 := by
    intro h
    have hc : c = 0 := by
      have hh := congrFun h 0
      simpa only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu₀, hv₀, mul_one, zero_sub,
        Pi.zero_apply, neg_eq_zero] using hh
    exact hvne (by simpa only [w, hc, zero_smul, sub_zero] using h)
  have hwP := hillIntervalPairing_pos_self hQc hw hwne
  have hcross : hillIntervalPairing u w = 0 := by
    have huC := continuous_of_realHillSolution hu.solution
    have hvC := continuous_of_realHillSolution hv.solution
    have hcuC : Continuous (c • u) := continuous_const.smul huC
    change hillIntervalPairing u (v - c • u) = 0
    rw [hillIntervalPairing_sub_right huC hvC hcuC, hillIntervalPairing_smul_right]
    dsimp only [c]
    rw [div_mul_cancel₀ _ huP.ne', sub_self]
  refine ⟨normalizedRealHillMode u, normalizedRealHillMode w, hu.const_smul, hw.const_smul,
    hillIntervalPairing_normalized_self huP, hillIntervalPairing_normalized_self hwP, ?_⟩
  rw [normalizedRealHillMode, normalizedRealHillMode, hillIntervalPairing_smul_left,
    hillIntervalPairing_smul_right, hcross, mul_zero, mul_zero]

/-- There are as many mutually orthonormal real modes as the complex multiplier dimension. -/
private theorem exists_orthonormal_realHillMultiplierModes {Q : ℝ → ℝ}
    (hQc : Continuous (fun x => (Q x : ℂ))) (lam s : ℝ) :
    ∃ w : Fin (hillEigenMultiplicity Q s lam) → ℝ → ℝ,
      (∀ i, IsRealHillMultiplierMode Q lam s (w i)) ∧
      ∀ i j, hillIntervalPairing (w i) (w j) = if i = j then 1 else 0 := by
  let d := hillEigenMultiplicity Q s lam
  have hdim : d ≤ 2 := finrank_hillMultiplierSolutions_le_two hQc lam s
  change ∃ w : Fin d → ℝ → ℝ, _
  by_cases h₀ : d = 0
  · exact ⟨fun _ => 0, fun i => False.elim (by have := i.isLt; omega),
      fun i _ => False.elim (by have := i.isLt; omega)⟩
  by_cases h₁ : d = 1
  · let _ := finite_hillMultiplierSolutions hQc (lam : ℂ) (s : ℂ)
    have hne : hillMultiplierSolutions (fun x => (Q x : ℂ)) lam s ≠ ⊥ := by
      intro h
      exact h₀ (Submodule.finrank_eq_zero.mpr h)
    obtain ⟨w, hwne, hw⟩ := exists_ne_zero_realHillMultiplierMode hne
    refine ⟨fun _ => normalizedRealHillMode w, fun _ => hw.const_smul, fun i j => ?_⟩
    have hi := i.isLt
    have hj := j.isLt
    have h : i = j := Fin.ext (by omega)
    rw [ite_eq_left h]
    exact hillIntervalPairing_normalized_self (hillIntervalPairing_pos_self hQc hw hwne)
  · have h₂ : d = 2 := by omega
    obtain ⟨u, v, hu, hv, huP, hvP, huv⟩ := exists_orthonormal_realHillMode_pair hQc h₂
    let W (i : Fin d) : ℝ → ℝ := if i.val = 0 then u else v
    refine ⟨W, fun i => ?_, fun i j => ?_⟩
    · by_cases hi : i.val = 0
      · simpa only [W, ite_eq_left hi] using hu
      · simpa only [W, ite_eq_right hi] using hv
    · have hi := i.isLt
      have hj := j.isLt
      by_cases hI : i.val = 0 <;> by_cases hJ : j.val = 0
      · have he : i = j := Fin.ext (hI.trans hJ.symm)
        simpa only [W, ite_eq_left hI, ite_eq_left hJ, ite_eq_left he] using huP
      · have hn : i ≠ j := by intro h; exact hJ (h ▸ hI)
        simpa only [W, ite_eq_left hI, ite_eq_right hJ, ite_eq_right hn] using huv
      · have hn : i ≠ j := by intro h; exact hI (h ▸ hJ)
        simpa only [W, ite_eq_right hI, ite_eq_left hJ, ite_eq_right hn,
          hillIntervalPairing_comm v u] using huv
      · have he : i = j := Fin.ext (by omega)
        simpa only [W, ite_eq_right hI, ite_eq_right hJ, ite_eq_left he] using hvP

/-- The periodic sign and the zero-based index of a term in the merged enumeration. -/
private def hillHatIndex (m : ℕ) : Bool × ℕ :=
  if m = 0 then (false, 0)
  else if (m - 1) % 4 < 2 then (true, 2 * ((m - 1) / 4) + (m - 1) % 4)
  else (false, 2 * ((m - 1) / 4) + (m - 1) % 4 - 1)

/-- The combined periodic and antiperiodic indexing distinguishes mode indices. -/
private theorem injective_hillHatIndex : Function.Injective hillHatIndex := by
  intro m n h
  unfold hillHatIndex at h
  split_ifs at h <;> simp at h <;> omega

/-- The multiplier selected by periodic or antiperiodic boundary conditions. -/
private def hillSign (antiperiodic : Bool) : ℝ := if antiperiodic then -1 else 1

/-- Every selected multiplier equals one or minus one. -/
private theorem hillSign_cases (b : Bool) : hillSign b = 1 ∨ hillSign b = -1 := by
  cases b <;> simp [hillSign]

/-- The complexified multiplier still equals one or minus one. -/
private theorem hillSign_cases_complex (b : Bool) :
    (hillSign b : ℂ) = 1 ∨ (hillSign b : ℂ) = -1 := by
  rcases hillSign_cases b with h | h <;> simp [h]

/-- The spectral threshold where the count first exceeds the index. -/
private def hillValue (Q : ℝ → ℝ) (p : Bool × ℕ) : ℝ :=
  sInf {t : ℝ | p.2 + 1 ≤ hillEigenCount Q (hillSign p.1) t}

/-- The combined eigenvalue sequence uses the corresponding signed counting threshold. -/
private theorem hillEigenvalueHat_eq_value (Q : ℝ → ℝ) (m : ℕ) :
    hillEigenvalueHat Q m = hillValue Q (hillHatIndex m) := by
  unfold hillEigenvalueHat hillHatIndex
  split_ifs <;> simp [hillValue, hillSign, hillPeriodicEigenvalue, hillAntiperiodicEigenvalue]

/-- The position of a spectral index inside its multiplicity block. -/
private def hillMultiplicityIndex {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p : Bool × ℕ} {t : ℝ}
    (ht : t = hillValue Q p) : Fin (hillEigenMultiplicity Q (hillSign p.1) t) := by
  have h := hillEigenCount_threshold_index_bounds hQ (hillSign_cases_complex p.1) p.2
  change (∑ᶠ x ∈ Iio (hillValue Q p), hillEigenMultiplicity Q (hillSign p.1) x) ≤ p.2 ∧
    p.2 < (∑ᶠ x ∈ Iio (hillValue Q p), hillEigenMultiplicity Q (hillSign p.1) x) +
      hillEigenMultiplicity Q (hillSign p.1) (hillValue Q p) at h
  rw [← ht] at h
  refine ⟨p.2 - (∑ᶠ x ∈ Iio t, hillEigenMultiplicity Q (hillSign p.1) x), ?_⟩
  have := h.1
  have := h.2
  omega

/-- The multiplicity index subtracts the number of preceding modes. -/
private theorem hillMultiplicityIndex_val {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p : Bool × ℕ} {t : ℝ}
    (ht : t = hillValue Q p) :
    (hillMultiplicityIndex hQ ht).val =
      p.2 - (∑ᶠ x ∈ Iio t, hillEigenMultiplicity Q (hillSign p.1) x) := rfl

/-- A chosen orthonormal family spanning the prescribed multiplier eigenspace. -/
private def hillOrthonormalModes {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t : ℝ) (b : Bool) :
    Fin (hillEigenMultiplicity Q (hillSign b) t) → ℝ → ℝ :=
  Classical.choose (exists_orthonormal_realHillMultiplierModes hQ.continuous t (hillSign b))

/-- The selected real modes satisfy the multiplier equation and orthonormality relations. -/
private theorem hillOrthonormalModes_spec {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) (t : ℝ) (b : Bool) :
    let W := hillOrthonormalModes hQ t b
    (∀ i, IsRealHillMultiplierMode Q t (hillSign b) (W i)) ∧
      ∀ i j, hillIntervalPairing (W i) (W j) = if i = j then 1 else 0 :=
  Classical.choose_spec (exists_orthonormal_realHillMultiplierModes hQ.continuous t (hillSign b))

/-- The orthonormal mode at a specified position in a multiplicity block. -/
private def hillSelectedMode {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p : Bool × ℕ} {t : ℝ}
    (ht : t = hillValue Q p) : ℝ → ℝ :=
  hillOrthonormalModes hQ t p.1 (hillMultiplicityIndex hQ ht)

/-- The selected mode solves the equation with the prescribed multiplier. -/
private theorem hillSelectedMode_solution {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p : Bool × ℕ} {t : ℝ}
    (ht : t = hillValue Q p) : IsRealHillMultiplierMode Q t (hillSign p.1)
      (hillSelectedMode hQ ht) :=
  (hillOrthonormalModes_spec hQ t p.1).1 _

/-- Coincident eigenvalues require matching periodicity flags. -/
private theorem hillSign_eq_of_value_eq {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p q : Bool × ℕ}
    (he : hillValue Q p = hillValue Q q) : p.1 = q.1 := by
  have hd (r : Bool × ℕ) :
      hillDiscriminant (fun x => (Q x : ℂ)) (hillValue Q r) = 2 * (hillSign r.1 : ℂ) :=
    (hillEigenCount_threshold_spec hQ (hillSign_cases_complex r.1)).2.1 r.2
  have hp := hd p
  rw [he, hd q] at hp
  have hs := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hp
  rcases p with ⟨b, i⟩
  rcases q with ⟨c, j⟩
  cases b <;> cases c <;> first | rfl | norm_num [hillSign] at hs

/-- Distinct indices in one eigenspace give distinct multiplicity positions. -/
private theorem hillMultiplicityIndex_ne {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {b : Bool} {i j : ℕ} {t : ℝ}
    (hi : t = hillValue Q (b, i)) (hj : t = hillValue Q (b, j)) (hne : i ≠ j) :
    hillMultiplicityIndex hQ hi ≠ hillMultiplicityIndex hQ hj := by
  intro h
  have hval := congrArg Fin.val h
  rw [hillMultiplicityIndex_val, hillMultiplicityIndex_val] at hval
  have hle (n : ℕ) (hn : t = hillValue Q (b, n)) :
      (∑ᶠ x ∈ Iio t, hillEigenMultiplicity Q (hillSign b) x) ≤ n := by
    rw [hn]
    exact (hillEigenCount_threshold_index_bounds hQ (hillSign_cases_complex b) n).1
  have := hle i hi
  have := hle j hj
  exact hne (by dsimp only at hval; omega)

/-- Selected modes at distinct spectral indices are orthogonal. -/
private theorem hillSelectedMode_pairing_zero {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) {p q : Bool × ℕ} {t u : ℝ}
    (ht : t = hillValue Q p) (hu : u = hillValue Q q) (hne : p ≠ q) :
    hillIntervalPairing (hillSelectedMode hQ ht) (hillSelectedMode hQ hu) = 0 := by
  by_cases he : t = u
  · cases he
    have hb := hillSign_eq_of_value_eq hQ (ht.symm.trans hu)
    rcases p with ⟨b, i⟩
    rcases q with ⟨c, j⟩
    change b = c at hb
    subst c
    have hij : i ≠ j := fun h => hne (congrArg (fun n => (b, n)) h)
    unfold hillSelectedMode
    rw [(hillOrthonormalModes_spec hQ t b).2,
      ite_eq_right (hillMultiplicityIndex_ne hQ ht hu hij)]
  · have hs := hillSelectedMode_solution hQ ht
    have hs' := hillSelectedMode_solution hQ hu
    exact hillIntervalPairing_eq_zero_of_ne hs.solution hs'.solution
      (hs.periodic (hillSign_cases p.1)) (hs'.periodic (hillSign_cases q.1)) he

/-- The counting thresholds admit an orthonormal family of real Hill eigenfunctions. -/
private theorem exists_orthonormal_hillEigenfunctionFamily {Q : ℝ → ℝ}
    (hQ : IsHillPotential (fun x => (Q x : ℂ))) :
    ∃ w : ℕ → ℝ → ℝ, IsHillEigenfunctionFamily Q w := by
  let w (m : ℕ) := hillSelectedMode hQ (hillEigenvalueHat_eq_value Q m)
  refine ⟨w, fun m => ?_, fun m n => ?_⟩
  · have hw := hillSelectedMode_solution hQ (hillEigenvalueHat_eq_value Q m)
    exact ⟨hw.solution, hw.periodic (hillSign_cases (hillHatIndex m).1)⟩
  · change hillIntervalPairing (w m) (w n) = if m = n then 1 else 0
    by_cases h : m = n
    · subst n
      simp only [w, hillSelectedMode, (hillOrthonormalModes_spec hQ _ _).2]
    · rw [ite_eq_right h]
      exact hillSelectedMode_pairing_zero hQ (hillEigenvalueHat_eq_value Q m)
        (hillEigenvalueHat_eq_value Q n) (fun he => h (injective_hillHatIndex he))

end DLMF.Mathieu
