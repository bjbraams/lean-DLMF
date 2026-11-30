/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Trigonometric.InverseBranches
public import DLMF.Elementary.Trigonometric.DirectIdentities
public import DLMF.Elementary.Basic.Gudermannian
import DLMF.Elementary.Trigonometric.InverseIdentities
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import DLMF.Gamma.IntegralRepresentations.PrymAndOscillatory
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exact trigonometric tables

Quadrant signs, quarter-period tables and interrelations of the trigonometric functions, and
the exact-value table of the inverse trigonometric functions (DLMF §§4.16, 4.17, 4.23).

## Main definitions

* `trigRealVector`, `trigQuadrantSigns`, `trigInterrelationTable`, `trigTwelfthTable`,
  `inverseTrigRealVector`: the data of the exact-value tables.
* `TrigTwelfthPole`: the pole cells of Table 4.17.1.

## Main results

* `Trigonometric.quadrant_signs`, `Trigonometric.quarter_period_table`,
  `Trigonometric.interrelation_table`: Tables 4.16.1–4.16.3.
* `Trigonometric.twelfth_exact_values`, `Trigonometric.twelfth_poles`: Table 4.17.1.
* `inverse_trig_exact_table`, `inverse_reciprocal_limits`, `arccot_zero_bank_limits`:
  Table 4.23.1.
* `arcsec_arccot_interrelation`: the interrelation of DLMF §4.23(vii).

-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-! ## Exact trigonometric tables -/

/-- The six real trigonometric functions in the order used by the exact-value tables. -/
@[expose]
def trigRealVector (θ : ℝ) : Fin 6→ℝ :=
  ![Real.sin θ,Real.cos θ,Real.tan θ,(Real.sin θ)⁻¹,(Real.cos θ)⁻¹,Real.cot θ]

/-- The defining equation of `trigRealVector`. -/
theorem trigRealVector_def (θ : ℝ) :
    trigRealVector θ = ![Real.sin θ,Real.cos θ,Real.tan θ,(Real.sin θ)⁻¹,(Real.cos θ)⁻¹,Real.cot θ]
        := rfl

/-- Signs of the six functions in quadrants I, II, III and IV. -/
@[expose]
def trigQuadrantSigns : Fin 4→Fin 6→ℝ :=
  ![![1,1,1,1,1,1],![1,-1,-1,1,-1,-1],![-1,-1,1,-1,-1,1],![-1,1,-1,-1,1,-1]]

/-- The defining equation of `trigQuadrantSigns`. -/
theorem trigQuadrantSigns_def :
    trigQuadrantSigns = ![![1,1,1,1,1,1],![1,-1,-1,1,-1,-1],![-1,-1,1,-1,-1,1],![-1,1,-1,-1,1,-1]]
        := rfl

/-- Sign of a positive real. -/
private lemma trigRealSign_of_pos {x : ℝ} (h : 0 < x) : trigRealSign x = 1 := by
  simp [trigRealSign, h]

/-- Sign of a negative real. -/
private lemma trigRealSign_of_neg {x : ℝ} (h : x < 0) : trigRealSign x = -1 := by
  simp [trigRealSign, h, not_lt.mpr h.le]

/-- DLMF 4.16.T1: trig quadrant signs. -/
@[dlmf 4.16.T1]
theorem Trigonometric.quadrant_signs (q : Fin 4) {θ : ℝ}
    (hθ : θ∈Ioo ((q:ℝ)*π/2) (((q:ℝ)+1)*π/2)) (j : Fin 6) :
    trigRealSign (trigRealVector θ j)=trigQuadrantSigns q j := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := hθ
  fin_cases q
  · simp at h1 h2
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    fin_cases j <;> simp [trigRealVector, trigQuadrantSigns, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin, trigRealSign_of_pos, hs, hc]
  · simp at h1 h2
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    fin_cases j <;> simp [trigRealVector, trigQuadrantSigns, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin, trigRealSign_of_pos, trigRealSign_of_neg, hs, hc,
          div_neg_of_pos_of_neg,
      div_neg_of_neg_of_pos]
  · simp at h1 h2
    norm_num at h1 h2
    have hs : Real.sin θ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have hc : Real.cos θ < 0 := by
      have := Real.cos_pos_of_mem_Ioo (x := θ - π) ⟨by linarith, by linarith⟩
      rw [Real.cos_sub_pi] at this; linarith
    fin_cases j <;> simp [trigRealVector, trigQuadrantSigns, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin, trigRealSign_of_pos, trigRealSign_of_neg, hs, hc,
          div_pos_of_neg_of_neg]
  · simp at h1 h2
    norm_num at h1 h2
    have hs : Real.sin θ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have hc : 0 < Real.cos θ := by
      have := Real.cos_pos_of_mem_Ioo (x := θ - 2*π) ⟨by linarith, by linarith⟩
      rwa [Real.cos_sub_two_pi] at this
    fin_cases j <;> simp [trigRealVector, trigQuadrantSigns, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin, trigRealSign_of_pos, trigRealSign_of_neg, hs, hc,
          div_neg_of_pos_of_neg,
      div_neg_of_neg_of_pos]

/-- All quarter-period identities; reflection and the full period supply both signs in Table 4.16.2.
-/
@[dlmf 4.16.T2]
theorem Trigonometric.quarter_period_table (θ : ℝ) (q : Fin 4) :
    trigRealVector (θ+(q:ℝ)*π/2)=
    (![trigRealVector θ,
      ![Real.cos θ,-Real.sin θ,-Real.cot θ,(Real.cos θ)⁻¹,-(Real.sin θ)⁻¹,-Real.tan θ],
      ![-Real.sin θ,-Real.cos θ,Real.tan θ,-(Real.sin θ)⁻¹,-(Real.cos θ)⁻¹,Real.cot θ],
      ![-Real.cos θ, Real.sin θ, -Real.cot θ, -(Real.cos θ)⁻¹, (Real.sin θ)⁻¹, -Real.tan θ]] : Fin
          4→Fin 6→ℝ) q := by
  have hs3 : Real.sin (3*Real.pi/2)= -1 := by
    rw [show (3:ℝ)*Real.pi/2=Real.pi+Real.pi/2 by ring,Real.sin_add]
    norm_num
  have hc3 : Real.cos (3*Real.pi/2)=0 := by
    rw [show (3:ℝ)*Real.pi/2=Real.pi+Real.pi/2 by ring,Real.cos_add]
    norm_num
  fin_cases q <;> ext j <;> fin_cases j <;>
    norm_num [trigRealVector,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin,
      Real.sin_add,Real.cos_add,hs3,hc3,neg_div,div_neg]

/-- Algebraic interrelations; rows are output functions, columns are the known function. -/
@[expose]
def trigInterrelationTable (a : ℝ) : Fin 6→Fin 6→ℝ :=
  ![![a,Real.sqrt (1-a^2),a/Real.sqrt (1+a^2),a⁻¹,Real.sqrt (a^2-1)/a,(Real.sqrt (1+a^2))⁻¹],
    ![Real.sqrt (1-a^2),a,(Real.sqrt (1+a^2))⁻¹,Real.sqrt (a^2-1)/a,a⁻¹,a/Real.sqrt (1+a^2)],
    ![a/Real.sqrt (1-a^2),Real.sqrt (1-a^2)/a,a,(Real.sqrt (a^2-1))⁻¹,Real.sqrt (a^2-1),a⁻¹],
    ![a⁻¹,(Real.sqrt (1-a^2))⁻¹,Real.sqrt (1+a^2)/a,a,a/Real.sqrt (a^2-1),Real.sqrt (1+a^2)],
    ![(Real.sqrt (1-a^2))⁻¹,a⁻¹,Real.sqrt (1+a^2),a/Real.sqrt (a^2-1),a,Real.sqrt (1+a^2)/a],
    ![Real.sqrt (1-a^2)/a,a/Real.sqrt (1-a^2),a⁻¹,Real.sqrt (a^2-1),(Real.sqrt (a^2-1))⁻¹,a]]

/-- The defining equation of `trigInterrelationTable`. -/
theorem trigInterrelationTable_def (a : ℝ) :
    trigInterrelationTable a = ![![a,Real.sqrt (1-a^2),a/Real.sqrt (1+a^2),a⁻¹,Real.sqrt
        (a^2-1)/a,(Real.sqrt (1+a^2))⁻¹], ![Real.sqrt (1-a^2),a,(Real.sqrt (1+a^2))⁻¹,Real.sqrt
            (a^2-1)/a,a⁻¹,a/Real.sqrt (1+a^2)], ![a/Real.sqrt (1-a^2),Real.sqrt
                (1-a^2)/a,a,(Real.sqrt (a^2-1))⁻¹,Real.sqrt (a^2-1),a⁻¹], ![a⁻¹,(Real.sqrt
                    (1-a^2))⁻¹,Real.sqrt (1+a^2)/a,a,a/Real.sqrt (a^2-1),Real.sqrt (1+a^2)],
                        ![(Real.sqrt (1-a^2))⁻¹,a⁻¹,Real.sqrt (1+a^2),a/Real.sqrt
                            (a^2-1),a,Real.sqrt (1+a^2)/a], ![Real.sqrt (1-a^2)/a,a/Real.sqrt
                                (1-a^2),a⁻¹,Real.sqrt (a^2-1),(Real.sqrt (a^2-1))⁻¹,a]] := rfl

/-- Every cell of the interrelation table, with its nonnegative finite principal-root convention. -/
@[dlmf 4.16.T3]
theorem Trigonometric.interrelation_table {θ : ℝ} (hs : 0<Real.sin θ) (hc : 0<Real.cos θ)
    (i j : Fin 6) :
    trigRealVector θ i=trigInterrelationTable (trigRealVector θ j) i j := by
  have key : trigRealVector θ = ![Real.sin θ, Real.cos θ, Real.sin θ / Real.cos θ,
      (Real.sin θ)⁻¹, (Real.cos θ)⁻¹, Real.cos θ / Real.sin θ] := by
    ext k; fin_cases k <;> simp [trigRealVector, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [key]
  generalize Real.sin θ = s at hs hsc ⊢
  generalize Real.cos θ = c at hc hsc ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have f1 : Real.sqrt (1 - s^2) = c := by
    rw [show 1 - s^2 = c^2 by linarith, Real.sqrt_sq hc.le]
  have f2 : Real.sqrt (1 - c^2) = s := by
    rw [show 1 - c^2 = s^2 by linarith, Real.sqrt_sq hs.le]
  have f3 : Real.sqrt (1 + (s/c)^2) = c⁻¹ := by
    rw [show 1 + (s/c)^2 = (c⁻¹)^2 by field_simp; linarith, Real.sqrt_sq (inv_pos.mpr hc).le]
  have f4 : Real.sqrt (1 + (c/s)^2) = s⁻¹ := by
    rw [show 1 + (c/s)^2 = (s⁻¹)^2 by field_simp; linarith, Real.sqrt_sq (inv_pos.mpr hs).le]
  have f5 : Real.sqrt ((s⁻¹)^2 - 1) = c/s := by
    rw [show (s⁻¹)^2 - 1 = (c/s)^2 by field_simp; linarith, Real.sqrt_sq (div_pos hc hs).le]
  have f6 : Real.sqrt ((c⁻¹)^2 - 1) = s/c := by
    rw [show (c⁻¹)^2 - 1 = (s/c)^2 by field_simp; linarith, Real.sqrt_sq (div_pos hs hc).le]
  fin_cases i <;> fin_cases j <;> simp [trigInterrelationTable, f1, f2, f3, f4] <;>
    field_simp <;> grind

/-- Exact values at all multiples of pi/12 from zero to pi; pole cells contain placeholders. -/
@[expose]
def trigTwelfthTable : Fin 13→Fin 6→ℝ :=
  let r := Real.sqrt 2
  let t := Real.sqrt 3
  ![![0,1,0,0,1,0],
    ![r*(t-1)/4,r*(t+1)/4,2-t,r*(t+1),r*(t-1),2+t],
    ![1/2,t/2,t/3,2,2*t/3,t],
    ![r/2,r/2,1,r,r,1],
    ![t/2,1/2,t,2*t/3,2,t/3],
    ![r*(t+1)/4,r*(t-1)/4,2+t,r*(t-1),r*(t+1),2-t],
    ![1,0,0,1,0,0],
    ![r*(t+1)/4,-r*(t-1)/4,-(2+t),r*(t-1),-r*(t+1),-(2-t)],
    ![t/2,-1/2,-t,2*t/3,-2,-t/3],
    ![r/2,-r/2,-1,r,-r,-1],
    ![1/2,-t/2,-t/3,2,-2*t/3,-t],
    ![r*(t-1)/4,-r*(t+1)/4,-(2-t),r*(t+1),-r*(t-1),-(2+t)],
    ![0,-1,0,0,-1,0]]

/-- Pole cells of the exact trigonometric value table; they are not finite values. -/
@[expose]
def TrigTwelfthPole (q : Fin 13) (j : Fin 6) : Prop :=
  ((q=0 ∨ q=12) ∧ (j=3 ∨ j=5)) ∨ (q=6 ∧ (j=2 ∨ j=4))

/-- The defining condition of `TrigTwelfthPole`. -/
theorem trigTwelfthPole_iff (q : Fin 13) (j : Fin 6) :
    TrigTwelfthPole q j ↔ ((q=0 ∨ q=12) ∧ (j=3 ∨ j=5)) ∨ (q=6 ∧ (j=2 ∨ j=4)) := Iff.rfl

/-- Exact sine and cosine at `π/12`. -/
private lemma sin_cos_pi_div_twelve :
    Real.sin (π/12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 ∧
    Real.cos (π/12) = Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by
  have h : π/12 = π/3 - π/4 := by ring
  rw [h, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor <;> ring

/-- DLMF 4.17.T1: trig twelfth exact values. -/
@[dlmf 4.17.T1]
theorem Trigonometric.twelfth_exact_values (q : Fin 13) (j : Fin 6) (h : ¬TrigTwelfthPole q j) :
    trigRealVector ((q:ℝ)*π/12) j=trigTwelfthTable q j := by
  obtain ⟨s1, c1⟩ := sin_cos_pi_div_twelve
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  have ht1 : 1 < Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have key : ∀ θ s c : ℝ, Real.sin θ = s → Real.cos θ = c →
      trigRealVector θ = ![s, c, s/c, s⁻¹, c⁻¹, c/s] := by
    intro θ s c hs hc
    ext k; fin_cases k <;>
        simp [trigRealVector, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, hs, hc]
  fin_cases q
  · rw [key _ 0 1 (by simp) (by simp)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢
  · rw [key _ _ _ (by simpa using s1) (by simpa using c1)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (2*π/12) = 1/2 := by rw [show (2:ℝ)*π/12 = π/6 by ring, Real.sin_pi_div_six]
    have hc : Real.cos (2*π/12) = Real.sqrt 3/2 := by
                                                     rw [show (2:ℝ)*π/12 =
                                                       π/6 by ring, Real.cos_pi_div_six]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (3*π/12) = Real.sqrt 2/2 := by
                                                     rw [show (3:ℝ)*π/12 =
                                                       π/4 by ring, Real.sin_pi_div_four]
    have hc : Real.cos (3*π/12) = Real.sqrt 2/2 := by
                                                     rw [show (3:ℝ)*π/12 =
                                                       π/4 by ring, Real.cos_pi_div_four]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢
  · have hs : Real.sin (4*π/12) = Real.sqrt 3/2 := by
                                                     rw [show (4:ℝ)*π/12 =
                                                       π/3 by ring, Real.sin_pi_div_three]
    have hc : Real.cos (4*π/12) = 1/2 := by
                                           rw [show (4:ℝ)*π/12 = π/3 by ring, Real.cos_pi_div_three]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (5*π/12) = Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by
      rw [show (5:ℝ)*π/12 = π/2 - π/12 by ring, Real.sin_pi_div_two_sub, c1]
    have hc : Real.cos (5*π/12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
      rw [show (5:ℝ)*π/12 = π/2 - π/12 by ring, Real.cos_pi_div_two_sub, s1]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (6*π/12) = 1 := by rw [show (6:ℝ)*π/12 = π/2 by ring, Real.sin_pi_div_two]
    have hc : Real.cos (6*π/12) = 0 := by rw [show (6:ℝ)*π/12 = π/2 by ring, Real.cos_pi_div_two]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢
  · have hs : Real.sin (7*π/12) = Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by
      rw [show (7:ℝ)*π/12 = π - (π/2 - π/12) by ring, Real.sin_pi_sub, Real.sin_pi_div_two_sub, c1]
    have hc : Real.cos (7*π/12) = -(Real.sqrt 2 * (Real.sqrt 3 - 1) / 4) := by
      rw [show (7:ℝ)*π/12 = π - (π/2 - π/12) by ring, Real.cos_pi_sub, Real.cos_pi_div_two_sub, s1]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (8*π/12) = Real.sqrt 3/2 := by
      rw [show (8:ℝ)*π/12 = π - (π/3) by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hc : Real.cos (8*π/12) = -(1/2) := by
      rw [show (8:ℝ)*π/12 = π - (π/3) by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (9*π/12) = Real.sqrt 2/2 := by
      rw [show (9:ℝ)*π/12 = π - (π/4) by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
    have hc : Real.cos (9*π/12) = -(Real.sqrt 2/2) := by
      rw [show (9:ℝ)*π/12 = π - (π/4) by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢; grind
  · have hs : Real.sin (10*π/12) = 1/2 := by
      rw [show (10:ℝ)*π/12 = π - (π/6) by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    have hc : Real.cos (10*π/12) = -(Real.sqrt 3/2) := by
      rw [show (10:ℝ)*π/12 = π - (π/6) by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · have hs : Real.sin (11*π/12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
      rw [show (11:ℝ)*π/12 = π - (π/12) by ring, Real.sin_pi_sub, s1]
    have hc : Real.cos (11*π/12) = -(Real.sqrt 2 * (Real.sqrt 3 + 1) / 4) := by
      rw [show (11:ℝ)*π/12 = π - (π/12) by ring, Real.cos_pi_sub, c1]
    rw [key _ _ _ (by simpa using hs) (by simpa using hc)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢ <;> grind
  · rw [key _ 0 (-1) (by simp) (by simp)]
    fin_cases j <;> simp [trigTwelfthTable, TrigTwelfthPole] at h ⊢

/-- Real reciprocal blow-up at a simple zero. -/
private lemma tendsto_abs_mul_inv_atTop_of_simple_zero {g h : ℝ → ℝ} {a : ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' a) (hg' : g' ≠ 0)
    (hga : g a = 0) (hh : ContinuousAt h a) (hha : h a ≠ 0) :
    Tendsto (fun θ => |h θ * (g θ)⁻¹|) (𝓝[≠] a) atTop := by
  have hne : ∀ᶠ θ in 𝓝[≠] a, g θ ≠ 0 := by simpa [hga] using hg.eventually_ne hg'
  have h0 : Tendsto (fun θ => |g θ|) (𝓝[≠] a) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (hg.continuousAt.abs).tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
      simpa [hga] using this
    · filter_upwards [hne] with θ hθ using abs_pos.mpr hθ
  have hinv := tendsto_inv_nhdsGT_zero.comp h0
  have hn : Tendsto (fun θ => |h θ|) (𝓝[≠] a) (𝓝 |h a|) :=
    (hh.abs).tendsto.mono_left nhdsWithin_le_nhds
  have := hn.pos_mul_atTop (abs_pos.mpr hha) hinv
  refine this.congr' (Eventually.of_forall fun θ => ?_)
  simp [abs_mul, abs_inv]

/-- DLMF 4.17.T1: trig twelfth poles. -/
@[dlmf 4.17.T1]
theorem Trigonometric.twelfth_poles (q : Fin 13) (j : Fin 6) (h : TrigTwelfthPole q j) :
    Tendsto (fun θ : ℝ => |trigRealVector θ j|) (𝓝[≠] ((q:ℝ)*π/12)) atTop := by
  have hsin : ∀ a : ℝ, Real.sin a = 0 → Real.cos a ≠ 0 →
      Tendsto (fun θ : ℝ => |1 * (Real.sin θ)⁻¹|) (𝓝[≠] a) atTop ∧
      Tendsto (fun θ : ℝ => |Real.cos θ * (Real.sin θ)⁻¹|) (𝓝[≠] a) atTop := fun a h0 hc =>
    ⟨tendsto_abs_mul_inv_atTop_of_simple_zero (Real.hasDerivAt_sin a) hc h0
        continuousAt_const one_ne_zero,
     tendsto_abs_mul_inv_atTop_of_simple_zero (Real.hasDerivAt_sin a) hc h0
         Real.continuous_cos.continuousAt hc⟩
  have hcos : ∀ a : ℝ, Real.cos a = 0 → Real.sin a ≠ 0 →
      Tendsto (fun θ : ℝ => |1 * (Real.cos θ)⁻¹|) (𝓝[≠] a) atTop ∧
      Tendsto (fun θ : ℝ => |Real.sin θ * (Real.cos θ)⁻¹|) (𝓝[≠] a) atTop := fun a h0 hs =>
    ⟨tendsto_abs_mul_inv_atTop_of_simple_zero (Real.hasDerivAt_cos a) (neg_ne_zero.mpr hs) h0
        continuousAt_const one_ne_zero,
     tendsto_abs_mul_inv_atTop_of_simple_zero (Real.hasDerivAt_cos a) (neg_ne_zero.mpr hs) h0
         Real.continuous_sin.continuousAt hs⟩
  simp only [TrigTwelfthPole] at h
  rcases h with ⟨hq | hq, hj | hj⟩ | ⟨hq, hj | hj⟩ <;> subst hq <;> subst hj
  · simpa [trigRealVector] using (hsin 0 (by simp) (by simp)).1
  · simpa [trigRealVector, Real.cot_eq_cos_div_sin, div_eq_mul_inv] using
        (hsin 0 (by simp) (by simp)).2
  · simpa [trigRealVector] using (hsin π (by simp) (by simp)).1
  · have e : ((12:Fin 13):ℝ)*π/12 = π := by norm_num
    rw [e]
    simpa [trigRealVector, Real.cot_eq_cos_div_sin, div_eq_mul_inv] using
        (hsin π (by simp) (by simp)).2
  · have e : ((6:Fin 13):ℝ)*π/12 = π/2 := by norm_num; ring
    rw [e]
    simpa [trigRealVector, Real.tan_eq_sin_div_cos, div_eq_mul_inv] using
        (hcos (π/2) (by simp) (by simp)).2
  · have e : ((6:Fin 13):ℝ)*π/12 = π/2 := by norm_num; ring
    rw [e]
    simpa [trigRealVector] using (hcos (π/2) (by simp) (by simp)).1

/-- Real inverse functions where the table specifies finite real values. -/
@[expose]
def inverseTrigRealVector (x : ℝ) : Fin 6→ℝ :=
  ![Real.arcsin x,Real.arccos x,Real.arctan x,Real.arcsin x⁻¹,Real.arccos x⁻¹,Real.arctan x⁻¹]

/-- The defining equation of `inverseTrigRealVector`. -/
theorem inverseTrigRealVector_def (x : ℝ) :
    inverseTrigRealVector x = ![Real.arcsin x,Real.arccos x,Real.arctan x,Real.arcsin
        x⁻¹,Real.arccos x⁻¹,Real.arctan x⁻¹] := rfl

/-- DLMF 4.23.T1: inverse trig exact table. -/
@[dlmf 4.23.T1]
theorem inverse_trig_exact_table (q : Fin 3) (j : Fin 6) (h : q≠1 ∨ (j:ℕ)<3) :
    inverseTrigRealVector ((q:ℝ)-1) j=
      (![![-π/2, π, -π/4, -π/2, π, -π/4], ![0, π/2, 0, 0, 0, 0], ![π/2, 0, π/4, π/2, 0, π/4]] : Fin
          3→Fin 6→ℝ) q j := by
  fin_cases q <;> fin_cases j <;>
    norm_num [inverseTrigRealVector,Real.arcsin_neg,Real.arccos_neg,Real.arctan_neg,neg_div] at *

/-- DLMF 4.23.T1: inverse reciprocal limits. -/
@[dlmf 4.23.T1]
theorem inverse_reciprocal_limits (positive : Bool) :
    Tendsto (fun x : ℝ => Real.arcsin x⁻¹) (if positive then atTop else atBot) (𝓝 0) ∧
    Tendsto (fun x : ℝ => Real.arccos x⁻¹) (if positive then atTop else atBot) (𝓝 (π/2)) ∧
    Tendsto (fun x : ℝ => Real.arctan x⁻¹) (if positive then atTop else atBot) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) (if positive then atTop else atBot) (𝓝 0) := by
    cases positive
    · exact tendsto_inv_atBot_zero
    · exact tendsto_inv_atTop_zero
  exact ⟨by simpa [Function.comp_def] using (Real.continuous_arcsin.tendsto 0).comp hi,
    by simpa [Function.comp_def] using (Real.continuous_arccos.tendsto 0).comp hi,
    by simpa [Function.comp_def] using (Real.continuous_arctan.tendsto 0).comp hi⟩

/-- DLMF 4.23.T1: arccot zero bank limits. -/
@[dlmf 4.23.T1]
theorem arccot_zero_bank_limits :
    Tendsto (fun x : ℝ => Real.arctan x⁻¹) (𝓝[>] 0) (𝓝 (π/2)) ∧
    Tendsto (fun x : ℝ => Real.arctan x⁻¹) (𝓝[<] 0) (𝓝 (-π/2)) := by
  constructor
  · have h := (Real.continuous_arctan.continuousAt (x:=0)).const_sub (Real.pi/2)
    have heq : (fun x : ℝ => Real.arctan x⁻¹)=ᶠ[𝓝[>] 0]
        (fun x => Real.pi/2-Real.arctan x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.arctan_inv_of_pos hx
    simpa using (h.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · have h := (Real.continuous_arctan.continuousAt (x:=0)).const_sub (-Real.pi/2)
    have heq : (fun x : ℝ => Real.arctan x⁻¹)=ᶠ[𝓝[<] 0]
        (fun x => -Real.pi/2-Real.arctan x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa only [neg_div] using Real.arctan_inv_of_neg hx
    simpa using (h.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- The prose inverse secant/cotangent interrelation, with positive real finite principal roots. -/
@[dlmf 4.23.vii]
theorem arcsec_arccot_interrelation {a : ℝ} (ha : 1<a) :
    Real.arccos a⁻¹=Real.arctan (Real.sqrt (a^2-1)) := by
  rw [Real.arccos_eq_arctan (inv_pos.mpr (lt_trans zero_lt_one ha)),Trigonometric.sqrt_inverse ha]
  congr 1
  field_simp

end DLMF.Elementary

end
