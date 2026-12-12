/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Hill.EigenfunctionSupport
import all DLMF.Mathieu.Hill.Floquet.EigenvalueData
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Periodic and antiperiodic modes at zero Hill potential

The free discriminant is twice the cosine of the frequency times the period.
The even nonnegative frequencies give the periodic spectrum and the odd ones
give the antiperiodic spectrum. Each positive frequency supplies two independent
initial data, whereas the periodic frequency zero supplies only the constants.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- The zero function is a Hill potential. -/
private theorem isHillPotential_zero : IsHillPotential (fun _ : ℝ => (0 : ℂ)) :=
  ⟨continuous_const, fun _ => rfl, by simp⟩

/-- Cosine solution of the free Hill equation with frequency s. -/
private def hillFreeCos (s : ℂ) (x : ℝ) : ℂ := Complex.cos (s * x)

/-- Normalized free sine solution continued at frequency zero by the identity function. -/
private def hillFreeSin (s : ℂ) (x : ℝ) : ℂ := if s = 0 then x else Complex.sin (s * x) / s

/-- Differentiate the free cosine mode. -/
private theorem hasDerivAt_hillFreeCos (s : ℂ) (x : ℝ) :
    HasDerivAt (hillFreeCos s) (-Complex.sin (s * x) * s) x := by
  change HasDerivAt (fun y : ℝ => Complex.cos (s * y)) (-Complex.sin (s * x) * s) x
  simpa only [id, mul_one] using
    (((hasDerivAt_id (x : ℂ)).const_mul s).ccos).comp_ofReal

/-- Differentiate the unnormalized free sine mode. -/
private theorem hasDerivAt_hillFreeRawSin (s : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.sin (s * t)) (Complex.cos (s * x) * s) x := by
  simpa only [id, mul_one] using
    (((hasDerivAt_id (x : ℂ)).const_mul s).csin).comp_ofReal

/-- The normalized sine derivative is the free cosine. -/
private theorem hasDerivAt_hillFreeSin (s : ℂ) (x : ℝ) :
    HasDerivAt (hillFreeSin s) (Complex.cos (s * x)) x := by
  by_cases hs : s = 0
  · subst s
    have he : hillFreeSin (0 : ℂ) = fun t : ℝ => (t : ℂ) := by ext t; simp [hillFreeSin]
    rw [he, zero_mul, Complex.cos_zero]
    have hd := Complex.ofRealCLM.hasDerivAt (x := x)
    change HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x at hd
    exact hd
  · rw [show hillFreeSin s = fun t : ℝ => Complex.sin (s * t) / s by
      funext t; simp [hillFreeSin, hs]]
    simpa only [mul_div_assoc, div_self hs, mul_one] using
      (hasDerivAt_hillFreeRawSin s x).div_const s

/-- The free cosine solves Hill’s equation with spectral parameter s². -/
private theorem isHillSolution_hillFreeCos (s : ℂ) :
    IsHillSolution (fun _ : ℝ => 0) (s ^ 2) (hillFreeCos s) := by
  refine ⟨fun x => (hasDerivAt_hillFreeCos s x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (hasDerivAt_hillFreeCos s y).deriv]
  refine ((hasDerivAt_hillFreeRawSin s x).neg.mul_const s).congr_deriv ?_
  simp only [hillFreeCos, add_zero]
  ring

/-- The normalized sine solves Hill’s equation with spectral parameter s². -/
private theorem isHillSolution_hillFreeSin (s : ℂ) :
    IsHillSolution (fun _ : ℝ => 0) (s ^ 2) (hillFreeSin s) := by
  refine ⟨fun x => (hasDerivAt_hillFreeSin s x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (hasDerivAt_hillFreeSin s y).deriv]
  refine (hasDerivAt_hillFreeCos s x).congr_deriv ?_
  by_cases hs : s = 0
  · simp [hs]
  · simp only [hillFreeSin, ite_eq_right hs, add_zero]
    field_simp [hs]

/-- The free cosine equals one at the origin. -/
private theorem hillFreeCos_zero (s : ℂ) : hillFreeCos s 0 = 1 := by simp [hillFreeCos]

/-- The free cosine has zero initial derivative. -/
private theorem deriv_hillFreeCos_zero (s : ℂ) : deriv (hillFreeCos s) 0 = 0 := by
  rw [(hasDerivAt_hillFreeCos s 0).deriv]
  simp

/-- The normalized sine vanishes at the origin. -/
private theorem hillFreeSin_zero (s : ℂ) : hillFreeSin s 0 = 0 := by
  by_cases hs : s = 0 <;> simp [hillFreeSin, hs]

/-- The normalized sine has unit initial derivative. -/
private theorem deriv_hillFreeSin_zero (s : ℂ) : deriv (hillFreeSin s) 0 = 1 := by
  rw [(hasDerivAt_hillFreeSin s 0).deriv]
  simp

/-- The free Hill discriminant at s² equals twice the cosine of πs. -/
private theorem hillDiscriminant_zero_potential (s : ℂ) :
    hillDiscriminant (fun _ : ℝ => 0) (s ^ 2) = 2 * Complex.cos (s * π) := by
  obtain ⟨hI, hI₀, hI₁⟩ := hillWI_spec isHillPotential_zero.continuous (s ^ 2)
  obtain ⟨hII, hII₀, hII₁⟩ := hillWII_spec isHillPotential_zero.continuous (s ^ 2)
  have heI : (fun x => hillWI (fun _ : ℝ => 0) x (s ^ 2)) = hillFreeCos s :=
    IsHillSolution.eq_of_initial isHillPotential_zero.continuous hI
      (isHillSolution_hillFreeCos s) (hI₀.trans (hillFreeCos_zero s).symm)
      (hI₁.trans (deriv_hillFreeCos_zero s).symm)
  have heII : (fun x => hillWII (fun _ : ℝ => 0) x (s ^ 2)) = hillFreeSin s :=
    IsHillSolution.eq_of_initial isHillPotential_zero.continuous hII
      (isHillSolution_hillFreeSin s) (hII₀.trans (hillFreeSin_zero s).symm)
      (hII₁.trans (deriv_hillFreeSin_zero s).symm)
  rw [hillDiscriminant, show hillWI (fun _ : ℝ => 0) π (s ^ 2) = hillFreeCos s π from
    congrFun heI π, heII, (hasDerivAt_hillFreeSin s π).deriv, hillFreeCos, two_mul]

/-- Even or odd frequency selected by the Floquet sign. -/
private def hillFreeFrequency (b : Bool) (n : ℕ) : ℕ := 2 * n + b.toNat

/-- Free eigenvalue given by the square of the frequency. -/
private def hillFreeLevel (b : Bool) (n : ℕ) : ℝ := (hillFreeFrequency b n : ℝ) ^ 2

/-- Free levels increase strictly within a fixed multiplier class. -/
private theorem hillFreeLevel_strictMono (b : Bool) : StrictMono (hillFreeLevel b) := by
  intro m n hmn
  have h : hillFreeFrequency b m < hillFreeFrequency b n := by
    simp only [hillFreeFrequency]
    omega
  have h' : (hillFreeFrequency b m : ℝ) < (hillFreeFrequency b n : ℝ) := by exact_mod_cast h
  exact pow_lt_pow_left₀ h' (Nat.cast_nonneg _) two_ne_zero

/-- Translation by π multiplies free trigonometric modes by the Floquet sign. -/
private theorem hillFreePhase_add (b : Bool) (n : ℕ) (x : ℝ) :
    let s : ℂ := hillFreeFrequency b n
    Complex.cos (s * ((x + π : ℝ) : ℂ)) = (hillSign b : ℂ) * Complex.cos (s * x) ∧
    Complex.sin (s * ((x + π : ℝ) : ℂ)) = (hillSign b : ℂ) * Complex.sin (s * x) := by
  intro s
  have he : s * ((x + π : ℝ) : ℂ) = s * x + (b.toNat : ℂ) * π + (n : ℤ) * (2 * π) := by
    dsimp only [s, hillFreeFrequency]
    push_cast
    ring
  rw [he, Complex.cos_add_int_mul_two_pi, Complex.sin_add_int_mul_two_pi]
  cases b <;> simp [hillSign, Bool.toNat, Complex.cos_add_pi, Complex.sin_add_pi]

/-- The free cosine belongs to the prescribed multiplier space. -/
private theorem hillFreeCos_mem_multiplier (b : Bool) (n : ℕ) :
    hillFreeCos (hillFreeFrequency b n) ∈ hillMultiplierSolutions (fun _ : ℝ => 0)
      (hillFreeLevel b n) (hillSign b) := by
  refine ⟨?_, fun x => (hillFreePhase_add b n x).1⟩
  simpa only [hillFreeLevel, ofReal_pow, ofReal_natCast] using
    isHillSolution_hillFreeCos (hillFreeFrequency b n)

/-- The free sine belongs to the prescribed multiplier space at nonzero frequency. -/
private theorem hillFreeSin_mem_multiplier (b : Bool) (n : ℕ)
    (hs : hillFreeFrequency b n ≠ 0) :
    hillFreeSin (hillFreeFrequency b n) ∈ hillMultiplierSolutions (fun _ : ℝ => 0)
      (hillFreeLevel b n) (hillSign b) := by
  refine ⟨?_, fun x => ?_⟩
  · simpa only [hillFreeLevel, ofReal_pow, ofReal_natCast] using
      isHillSolution_hillFreeSin (hillFreeFrequency b n)
  · have hs' : (hillFreeFrequency b n : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [hillFreeSin, ite_eq_right hs', (hillFreePhase_add b n x).2, mul_div_assoc]

/-- A squared integer frequency of fixed parity gives a natural free level. -/
private theorem exists_nat_hillFreeLevel (b : Bool) (k : ℤ) :
    ∃ n : ℕ, (2 * (k : ℝ) + (b.toNat : ℝ)) ^ 2 = hillFreeLevel b n := by
  rcases le_or_gt 0 k with hk | hk
  · refine ⟨k.toNat, ?_⟩
    simp only [hillFreeLevel, hillFreeFrequency, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg (fun x : ℝ => (2 * x + b.toNat) ^ 2) (by exact_mod_cast
      (Int.toNat_of_nonneg hk).symm)
  · let k' := -k - (b.toNat : ℤ)
    have hk' : 0 ≤ k' := by cases b <;> simp [k'] <;> omega
    refine ⟨k'.toNat, ?_⟩
    have hc : (k'.toNat : ℝ) = -(k : ℝ) - (b.toNat : ℝ) := by
      rw [show (k'.toNat : ℝ) = (k' : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk']
      simp [k']
    simp only [hillFreeLevel, hillFreeFrequency, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc]
    ring

/-- The free multiplicity is supported exactly on the free levels. -/
private theorem support_hillFreeMultiplicity (b : Bool) :
    Function.support (hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign b)) =
      Set.range (hillFreeLevel b) := by
  ext t
  rw [support_hillEigenMultiplicity (Q := fun _ : ℝ => 0) (by simpa using isHillPotential_zero)
    (hillSign_cases_complex b)]
  constructor
  · intro ht
    let s := Complex.sqrt (t : ℂ)
    have he : s ^ 2 = (t : ℂ) := Complex.sq_sqrt _
    have hh : Complex.cos (s * π) = (hillSign b : ℂ) := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      rw [← hillDiscriminant_zero_potential, he]
      simpa only [mem_ofPred_eq, ofReal_zero] using ht
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : ∃ k : ℤ, s = 2 * k + b.toNat := by
      cases b
      · simp only [hillSign, Bool.false_eq_true, ite_false, ofReal_one, Bool.toNat_false,
          Nat.cast_zero, add_zero] at hh ⊢
        obtain ⟨k, hk⟩ := Complex.cos_eq_one_iff.mp hh
        exact ⟨k, mul_right_cancel₀ hp (by linear_combination -hk)⟩
      · simp only [hillSign, ite_true, ofReal_neg, ofReal_one, Bool.toNat_true,
          Nat.cast_one] at hh ⊢
        obtain ⟨k, hk⟩ := Complex.cos_eq_neg_one_iff.mp hh
        exact ⟨k, mul_right_cancel₀ hp (by linear_combination -hk)⟩
    obtain ⟨k, hk⟩ := hs
    have ht' : t = (2 * (k : ℝ) + (b.toNat : ℝ)) ^ 2 := by
      apply ofReal_injective
      rw [ofReal_pow, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_intCast,
        ofReal_natCast, ← hk, he]
    obtain ⟨n, hn⟩ := exists_nat_hillFreeLevel b k
    exact ⟨n, hn.symm.trans ht'.symm⟩
  · rintro ⟨n, rfl⟩
    apply (hillMultiplierSolutions_ne_bot_iff_discriminant isHillPotential_zero
      (hillSign_cases_complex b)).mp
    exact (Submodule.ne_bot_iff _).mpr ⟨_, hillFreeCos_mem_multiplier b n,
      fun h => one_ne_zero ((hillFreeCos_zero _).symm.trans (congrFun h 0))⟩

/-- Each nonzero free frequency gives multiplicity two. -/
private theorem hillFreeMultiplicity_of_frequency_ne_zero (b : Bool) (n : ℕ)
    (hn : hillFreeFrequency b n ≠ 0) :
    hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign b) (hillFreeLevel b n) = 2 := by
  let L := hillMultiplierInitialData (fun _ : ℝ => 0) (hillFreeLevel b n) (hillSign b)
  have hL : Function.Bijective L := by
    refine ⟨injective_hillMultiplierInitialData isHillPotential_zero.continuous _ _, ?_⟩
    rintro ⟨a, d⟩
    let C : hillMultiplierSolutions (fun _ : ℝ => 0) (hillFreeLevel b n) (hillSign b) :=
      ⟨hillFreeCos (hillFreeFrequency b n), hillFreeCos_mem_multiplier b n⟩
    let S : hillMultiplierSolutions (fun _ : ℝ => 0) (hillFreeLevel b n) (hillSign b) :=
      ⟨hillFreeSin (hillFreeFrequency b n), hillFreeSin_mem_multiplier b n hn⟩
    have hC : L C = (1, 0) := Prod.ext (hillFreeCos_zero _) (deriv_hillFreeCos_zero _)
    have hS : L S = (0, 1) := Prod.ext (hillFreeSin_zero _) (deriv_hillFreeSin_zero _)
    exact ⟨a • C + d • S, by rw [map_add, map_smul, map_smul, hC, hS]; ext <;> simp⟩
  simp only [hillEigenMultiplicity, ofReal_zero]
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Affine functions solve the free equation at zero energy. -/
private theorem isHillSolution_affine_zero (a d : ℂ) :
    IsHillSolution (fun _ : ℝ => 0) 0 (fun x : ℝ => a + d * x) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => a + d * x) d x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul d).const_add a
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (hd y).deriv]
  simpa using hasDerivAt_const x d

/-- A periodic free solution at zero energy has zero initial derivative. -/
private theorem deriv_zero_of_mem_freePeriodicZero {w : ℝ → ℂ}
    (hw : w ∈ hillMultiplierSolutions (fun _ : ℝ => 0) 0 1) : deriv w 0 = 0 := by
  let v (x : ℝ) := w 0 + deriv w 0 * x
  have hv := isHillSolution_affine_zero (w 0) (deriv w 0)
  have hd : HasDerivAt v (deriv w 0) 0 := by
    simpa only [v, Complex.ofRealCLM_apply, ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (deriv w 0)).const_add (w 0)
  have he : w = v := IsHillSolution.eq_of_initial isHillPotential_zero.continuous hw.1 hv
    (by simp [v]) hd.deriv.symm
  have hh := hw.2 0
  rw [he] at hh
  have h0 : deriv w 0 * (π : ℂ) = 0 := by
    simp only [zero_add, one_mul, v, ofReal_zero, mul_zero, add_zero] at hh
    linear_combination hh
  exact (mul_eq_zero.mp h0).resolve_right (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- The periodic zero eigenvalue has multiplicity one. -/
private theorem hillFreeMultiplicity_zero :
    hillEigenMultiplicity (fun _ : ℝ => 0) (hillSign false) (hillFreeLevel false 0) = 1 := by
  have hlev : hillFreeLevel false 0 = 0 := by norm_num [hillFreeLevel, hillFreeFrequency]
  have hsign : hillSign false = 1 := rfl
  rw [hlev, hsign, hillEigenMultiplicity, ofReal_zero, ofReal_one]
  let L := (LinearMap.fst ℂ ℂ ℂ).comp (hillMultiplierInitialData (fun _ : ℝ => 0) 0 1)
  have hL : Function.Bijective L := by
    constructor
    · intro u v huv
      apply injective_hillMultiplierInitialData isHillPotential_zero.continuous 0 1
      exact Prod.ext huv ((deriv_zero_of_mem_freePeriodicZero u.2).trans
        (deriv_zero_of_mem_freePeriodicZero v.2).symm)
    · intro a
      let U : hillMultiplierSolutions (fun _ : ℝ => 0) 0 1 := ⟨fun _ => a,
        ⟨by simpa using isHillSolution_affine_zero a 0, by simp⟩⟩
      exact ⟨U, rfl⟩
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_self]

end DLMF.Mathieu
