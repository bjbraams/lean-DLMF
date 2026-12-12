/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.IntegralTools
import DLMF.ParabolicCylinder.Integrals.Representations
import DLMF.ParabolicCylinder.ContourTools
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMF.ParabolicCylinder.WronskiansAndConnections
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.Gamma.VerticalBounds
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import DLMF.ParabolicCylinder.BarnesResidues

/-!
# Barnes integrals of parabolic cylinder functions with crossed-pole corrections

DLMF 12.5.8–12.5.9 represent `U(a,z)` and `V(a,z)` by Barnes integrals over a contour
separating the poles of `Γ(t)` from those of `Γ(a + 1/2 - 2t)`. This file states them for all
regular parameters on a straight vertical line `Re t = c`, adding the residues of the poles
`t = (A + n)/2` that lie to the left of the line.

## Main definitions

* `CylinderBarnesContinuation.correctedIntegral`: the line integral minus the crossed residues,
  which is independent of the line.

## Main results

* `CylinderBarnesContinuation.shift`: moving the line from `c₁` to `c₂` picks up the residues of the
  crossed poles.
* `CylinderBarnesContinuation.U_integral`: DLMF 12.5.8 for all regular parameters, in terms of
  `CylinderBarnesContinuation.integrand`.
* `parabolicCylinderU_barnes_continued`, `parabolicCylinderV_barnes_continued`: DLMF 12.5.8–12.5.9
  with crossed-residue corrections.

## Implementation notes

For `Re A > 0` (`A = 1/2 ± a`) one starts from the straight-line integrals 12.5.8–12.5.9 on a
line `0 < 2c < Re A` and shifts the line to the right across the poles `t = (A + n)/2` of
`Γ(A - 2t)` with `Complex.BarnesResidue.vertical_shift` (removable form
`Γ(A - 2t + n + 1)/∏_{j<n}(A - 2t + j)`). The general case follows by analytic continuation in
`a`, since the line integral minus the crossed residues is independent of the line and
holomorphic in `a` off the poles of `Γ(A)`. The 12.5.9 case follows from 12.5.8 at
`(-a, ±iz)`. The crossed residues encode the deformation of the separating contour.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- Moving the Barnes line from `c₁` to `c₂` picks up the residues of the crossed poles. -/
theorem CylinderBarnesContinuation.shift {A z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3*π/4) {c₁ c₂ : ℝ}
    (hc : 0 < c₁) (h12 : c₁ ≤ c₂) (hav₁ : ∀ n : ℕ, 2*c₁ ≠ A.re + n)
    (hav₂ : ∀ n : ℕ, 2*c₂ ≠ A.re + n) :
    (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₂ + y*I)) - 2*π*∑ n ∈
        Finset.range (CylinderBarnesContinuation.poleCount A c₂),
        CylinderBarnesContinuation.residue A z n =
      (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₁ + y*I)) -
        2*π*∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount A c₁),
            CylinderBarnesContinuation.residue A z n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (CylinderBarnesContinuation.poleCount_mono (A := A) h12)
  induction k generalizing c₁ with
  | zero =>
    rcases eq_or_lt_of_le h12 with h | h
    · subst h; rfl
    rw [add_zero] at hk
    rw [hk, CylinderBarnesContinuation.shift_none hz0 hz hc h (fun n hn => ?_)]
    have h1 : (A.re + n)/2 ≠ c₁ := fun h' => hav₁ n (by linarith)
    have h2 : (A.re + n)/2 ≠ c₂ := fun h' => hav₂ n (by linarith)
    have hlt2 : n < CylinderBarnesContinuation.poleCount A c₂ :=
        CylinderBarnesContinuation.lt_poleCount.mpr (lt_of_le_of_ne hn.2 h2)
    have hlt1 : ¬ n < CylinderBarnesContinuation.poleCount A c₁ := fun h' => by
      have := CylinderBarnesContinuation.lt_poleCount.mp h'; linarith [hn.1]
    rw [hk] at hlt2; exact hlt1 hlt2
  | succ k ih =>
    set n₀ := CylinderBarnesContinuation.poleCount A c₁ with hn₀
    have hp1 : c₁ < (A.re + n₀)/2 := by
      have h1 : ¬ n₀ < CylinderBarnesContinuation.poleCount A c₁ := lt_irrefl _
      rw [CylinderBarnesContinuation.lt_poleCount] at h1
      exact lt_of_le_of_ne (not_lt.mp h1) (fun h' => hav₁ n₀ (by linarith))
    have hp2 : (A.re + n₀)/2 < c₂ := CylinderBarnesContinuation.lt_poleCount.mp (by omega)
    -- poles of index `< n₀` are left of `c₁`
    have hleft : ∀ m : ℕ, m < n₀ → (A.re + m)/2 < c₁ := fun m hm =>
        CylinderBarnesContinuation.lt_poleCount.mp hm
    by_cases hk0 : k = 0
    · subst hk0
      have hsh := CylinderBarnesContinuation.shift_one hz0 hz hc hp1 hp2 (n := n₀)
          (fun m hm hmI => by
        have h1 : (A.re + m)/2 ≠ c₂ := fun h' => hav₂ m (by linarith)
        have hlt2 : m < CylinderBarnesContinuation.poleCount A c₂ :=
            CylinderBarnesContinuation.lt_poleCount.mpr (lt_of_le_of_ne hmI.2 h1)
        rcases lt_or_gt_of_ne hm with h' | h'
        · linarith [hleft m h', hmI.1]
        · omega)
      rw [hk, Finset.sum_range_succ]
      linear_combination hsh
    · set c' : ℝ := (A.re + n₀)/2 + 1/4 with hc'
      have hNc' : CylinderBarnesContinuation.poleCount A c' = n₀ + 1 := by
        apply le_antisymm
        · by_contra h'
          have := CylinderBarnesContinuation.lt_poleCount.mp
              (show n₀ + 1 < CylinderBarnesContinuation.poleCount A c' by omega)
          push_cast at this; linarith
        · exact CylinderBarnesContinuation.lt_poleCount.mpr (by linarith)
      have hc'2 : c' ≤ c₂ := by
        have := CylinderBarnesContinuation.lt_poleCount.mp
            (show n₀ + 1 < CylinderBarnesContinuation.poleCount A c₂ by omega)
        push_cast at this; linarith
      have hav' : ∀ n : ℕ, 2*c' ≠ A.re + n := by
        intro n h'
        have h2 : (n:ℝ) = n₀ + 1/2 := by linarith
        have h3 : (n:ℝ) ≤ n₀ ∨ (n₀:ℝ) + 1 ≤ n := by
          rcases le_or_gt n n₀ with h4 | h4
          · left; exact_mod_cast h4
          · right; exact_mod_cast h4
        rcases h3 with h3 | h3 <;> linarith
      have hsh := CylinderBarnesContinuation.shift_one hz0 hz hc hp1
          (show (A.re + n₀)/2 < c' by linarith)
        (n := n₀) (fun m hm hmI => by
          rcases lt_or_gt_of_ne hm with h' | h'
          · linarith [hleft m h', hmI.1]
          · have : (n₀:ℝ) + 1 ≤ m := by exact_mod_cast h'
            linarith [hmI.2])
      have hih := ih (c₁ := c') (by linarith) hc'2 hav' (by rw [hNc']; omega)
      rw [hih, hNc', Finset.sum_range_succ]
      linear_combination hsh

/-- DLMF 12.5.8 with crossed residues, in the regime `Re A > 0` (shift from a small line). -/
theorem CylinderBarnesContinuation.U_pos {a z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 3*π/4)
    {c : ℝ} (hc : 0 < c)
    (hav : ∀ n : ℕ, 2*c ≠ (1/2+1*a).re + n) (hA : 0 < (1/2+1*a).re) :
    (∫ y : ℝ, CylinderBarnesContinuation.integrand (1/2+1*a) z (c + y*I)) =
      2*π*(Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a z +
        ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*a) c),
            CylinderBarnesContinuation.residue (1/2+1*a) z n) := by
  set A : ℂ := 1/2+1*a with hAdef
  set c₀ : ℝ := min c (A.re/2) / 2 with hc₀
  have hm1 := min_le_left c (A.re/2)
  have hm2 := min_le_right c (A.re/2)
  have hm0 : 0 < min c (A.re/2) := lt_min hc (by linarith)
  have hc₀0 : 0 < c₀ := by simp only [hc₀]; linarith
  have hc₀c : c₀ ≤ c := by simp only [hc₀]; linarith
  have hc₀A : 2*c₀ < A.re := by simp only [hc₀]; linarith
  have hav₀ : ∀ n : ℕ, 2*c₀ ≠ A.re + n := fun n h => by
    linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hN₀ : CylinderBarnesContinuation.poleCount A c₀ = 0 := by
    by_contra h
    have := CylinderBarnesContinuation.lt_poleCount.mp
        (show 0 < CylinderBarnesContinuation.poleCount A c₀ by omega)
    push_cast at this; linarith
  have hsh := CylinderBarnesContinuation.shift hz0 hz hc₀0 hc₀c hav₀ hav
  rw [hN₀, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hsh
  have hB : (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c₀ + y*I)) = ∫ y,
      CylinderIntegrals.barnesIntegrand a z c₀ y := by
    simp only [hAdef, CylinderBarnesContinuation.integrand_eq_barnesIntegrand]
  have hca : 2*c₀ < 1/2 + a.re := by simpa [hAdef] using hc₀A
  rw [hB, CylinderIntegrals.barnesIntegrand_integral a hz0 hz hc₀0 hca] at hsh
  linear_combination hsh

/-- The line integral minus the crossed residues; independent of the line. -/
@[expose]
def CylinderBarnesContinuation.correctedIntegral (A z : ℂ) (c : ℝ) : ℂ :=
  (∫ y : ℝ, CylinderBarnesContinuation.integrand A z (c + y*I)) - 2*π*∑ n ∈
      Finset.range (CylinderBarnesContinuation.poleCount A c),
      CylinderBarnesContinuation.residue A z n

/-- For `z ≠ 0` with `|ph z| < 3π/4`, the residue-corrected Barnes integral does not depend on the
line `ℜt = c > 0`, provided the line avoids the poles `(ℜA + n)/2`. -/
theorem CylinderBarnesContinuation.correctedIntegral_eq {A z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hav₁ : ∀ n : ℕ, 2*c₁ ≠ A.re + n)
    (hav₂ : ∀ n : ℕ, 2*c₂ ≠ A.re + n) : CylinderBarnesContinuation.correctedIntegral A z c₁ =
        CylinderBarnesContinuation.correctedIntegral A z c₂ := by
  rcases le_total c₁ c₂ with h | h
  · exact (CylinderBarnesContinuation.shift hz0 hz hc₁ h hav₁ hav₂).symm
  · exact CylinderBarnesContinuation.shift hz0 hz hc₂ h hav₂ hav₁

/-- A canonical admissible line, at distance `1/4` from the poles (in `2 Re t`). -/
@[expose]
def CylinderBarnesContinuation.canonicalLine (A : ℂ) : ℝ := (Int.fract A.re + 1/2)/2

/-- The canonical line `(frac(ℜA) + 1/2)/2` is positive. -/
theorem CylinderBarnesContinuation.canonicalLine_pos (A : ℂ) : 0 <
    CylinderBarnesContinuation.canonicalLine A := by
  unfold CylinderBarnesContinuation.canonicalLine; linarith [Int.fract_nonneg A.re]

/-- `2c - ℜA = 1/2 - ⌊ℜA⌋` for the canonical line `c` of `A`. -/
theorem CylinderBarnesContinuation.two_canonicalLine (A : ℂ) :
    2*CylinderBarnesContinuation.canonicalLine A - A.re = 1/2 - ⌊A.re⌋ := by
  unfold CylinderBarnesContinuation.canonicalLine; rw [← Int.self_sub_floor]; ring

/-- No integer lies within `1/4` of `1/2 - m`. -/
theorem CylinderBarnesContinuation.not_int {m : ℤ} {h : ℝ} (h1 : 1/4 - (m:ℝ) < h)
    (h2 : h < 3/4 - m) (n : ℤ) :
    h ≠ n := by
  intro he
  rw [he] at h1 h2
  rcases le_or_gt (n + m) 0 with h3 | h3
  · have : ((n + m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h3
    push_cast at this; linarith
  · have : (1:ℝ) ≤ ((n + m : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith

/-- If `|ℜA - ℜA₀| < 1/4`, the canonical line of `A₀` avoids the poles of `Γ(A - 2t)`. -/
theorem CylinderBarnesContinuation.avoid_near {A₀ A : ℂ} (hA : |A.re - A₀.re| < 1/4) (n : ℕ) :
    2*CylinderBarnesContinuation.canonicalLine A₀ ≠ A.re + n := by
  have h0 := CylinderBarnesContinuation.two_canonicalLine A₀
  have habs := abs_lt.mp hA
  intro h
  exact CylinderBarnesContinuation.not_int (m := ⌊A₀.re⌋)
      (h := 2*CylinderBarnesContinuation.canonicalLine A₀ - A.re) (by linarith) (by linarith) n
    (by push_cast; linarith)

/-- If `|ℜA - ℜA₀| < 1/4`, `A` and `A₀` have the same number of poles to the left of the canonical
line of `A₀`. -/
theorem CylinderBarnesContinuation.poleCount_near {A₀ A : ℂ} (hA : |A.re - A₀.re| < 1/4) :
    CylinderBarnesContinuation.poleCount A (CylinderBarnesContinuation.canonicalLine A₀) =
        CylinderBarnesContinuation.poleCount A₀ (CylinderBarnesContinuation.canonicalLine A₀) := by
  have h0 := CylinderBarnesContinuation.two_canonicalLine A₀
  have habs := abs_lt.mp hA
  unfold CylinderBarnesContinuation.poleCount
  have e1 : ⌈2*CylinderBarnesContinuation.canonicalLine A₀ - A.re⌉ = 1 - ⌊A₀.re⌋ := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  have e2 : ⌈2*CylinderBarnesContinuation.canonicalLine A₀ - A₀.re⌉ = 1 - ⌊A₀.re⌋ := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [e1, e2]

/-- A uniform lower bound for `|sin(π x)|` within `1/4` of a half-integer. -/
theorem CylinderBarnesContinuation.sin_lower (m : ℤ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Icc ((m:ℝ) - 3/4) (m - 1/4), δ ≤ |Real.sin (π*x)| := by
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_Icc (a := (m:ℝ) - 3/4) (b := m - 1/4)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) ((Real.continuous_sin.comp (continuous_const.mul
      continuous_id)).abs.continuousOn)
  refine ⟨|Real.sin (π*x₁)|, abs_pos.mpr fun h => ?_, fun x hx => hmin hx⟩
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hxk : x₁ = k := by
    have := Real.pi_pos
    have h2 : ((k:ℝ) - x₁) * π = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  rw [hxk] at hx₁
  rcases le_or_gt (k - m) (-1) with h3 | h3
  · have : ((k - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h3
    push_cast at this; linarith [hx₁.1]
  · have : (0:ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast (show (0:ℤ) ≤ k - m by omega)
    push_cast at this; linarith [hx₁.2]

/-- On a fixed admissible line the Barnes integral is holomorphic in `A` near `A₀`. -/
theorem CylinderBarnesContinuation.differentiableOn_integral {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) (A₀ : ℂ) :
    DifferentiableOn ℂ (fun A => ∫ y : ℝ,
        CylinderBarnesContinuation.integrand A z
        (CylinderBarnesContinuation.canonicalLine A₀ + y*I))
      (Metric.ball A₀ (1/4)) := by
  set c₀ := CylinderBarnesContinuation.canonicalLine A₀ with hc₀
  have hc0 : 0 < c₀ := CylinderBarnesContinuation.canonicalLine_pos A₀
  have h0 := CylinderBarnesContinuation.two_canonicalLine A₀
  set m : ℤ := ⌊A₀.re⌋
  have hre : ∀ A ∈ Metric.ball A₀ (1/4), |A.re - A₀.re| < 1/4 := fun A hA => by
    have := abs_re_le_norm (A - A₀)
    rw [Metric.mem_ball, dist_eq_norm] at hA
    simp only [sub_re] at this; linarith
  have him : ∀ A ∈ Metric.ball A₀ (1/4), |A.im| ≤ |A₀.im| + 1/4 := fun A hA => by
    have := abs_im_le_norm (A - A₀)
    rw [Metric.mem_ball, dist_eq_norm] at hA
    simp only [sub_im] at this
    have := abs_sub_abs_le_abs_sub A.im A₀.im; linarith
  have hav : ∀ A ∈ Metric.ball A₀ (1/4), ∀ n : ℕ, 2*c₀ ≠ A.re + n := fun A hA =>
    CylinderBarnesContinuation.avoid_near (hre A hA)
  obtain ⟨C1, K1, g1⟩ := DLMF.Gamma.exists_norm_Gamma_le hc0
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (by simpa using g1 0)
  obtain ⟨C2, K2, hC2, g2⟩ := CylinderBarnesContinuation.Gamma_bound (|(m:ℝ)| + 1)
  obtain ⟨δ, hδ, hδx⟩ := CylinderBarnesContinuation.sin_lower m
  set M : ℝ := |A₀.im| + 1/4
  set b : ℝ := 3*π/2 - 2*|arg z|
  have hb : 0 < b := by simp only [b]; linarith
  set K0 : ℝ := C1 * (C2/δ) * (2*(1+M))^K2 * Real.exp (π*M/2) * (2:ℝ)^c₀ * ‖z‖^(2*c₀)
  have hbound : ∀ A ∈ Metric.ball A₀ (1/4), ∀ y : ℝ,
      ‖CylinderBarnesContinuation.integrand A z (c₀ + y*I)‖ ≤ K0 *
          ((1+|y|)^(K1+K2) * Real.exp (-(b*|y|))) := by
    intro A hA y
    have hr := abs_lt.mp (hre A hA)
    have hxI : A.re - 2*c₀ ∈ Icc ((m:ℝ) - 3/4) (m - 1/4) := by
      constructor <;> linarith
    have hxX : A.re - 2*c₀ ∈ Icc (-(|(m:ℝ)| + 1)) (|(m:ℝ)| + 1) := by
      have := le_abs_self (m:ℝ); have := neg_abs_le (m:ℝ)
      constructor <;> linarith [hxI.1, hxI.2]
    have hs := hδx _ hxI
    have hG2 : ‖Gamma ((A.re - 2*c₀ : ℝ) + I*(A.im - 2*y : ℝ))‖ ≤
        C2/δ * (1+|A.im - 2*y|)^K2 * Real.exp (-(π*|A.im - 2*y|)/2) := by
      have h := (g2 _ hxX (A.im - 2*y)).1
      have h' : ‖Gamma ((A.re - 2*c₀ : ℝ) + I*(A.im - 2*y : ℝ))‖ * δ ≤
          C2 * (1+|A.im - 2*y|)^K2 * Real.exp (-(π*|A.im - 2*y|)/2) :=
        le_trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) h
      rw [← le_div_iff₀ hδ] at h'
      exact h'.trans (le_of_eq (by ring))
    refine (CylinderBarnesContinuation.norm_integrand_le hz0 c₀ y hC1 (by positivity)
        (g1 y) hG2).trans ?_
    have hAim := him A hA
    simp only [K0, b]
    gcongr
  have hdiff : ∀ y : ℝ,
      DifferentiableOn ℂ (fun A => CylinderBarnesContinuation.integrand A z (c₀ + y*I))
      (Metric.ball A₀ (1/4)) := fun y A hA =>
    (CylinderBarnesContinuation.integrand_differentiableAt_param
        (CylinderBarnesContinuation.ne_pole (hav A hA) y)).differentiableWithinAt
  refine Complex.differentiableOn_integral_of_locally_dominated Metric.isOpen_ball
    (fun A hA => (CylinderBarnesContinuation.continuous_integrand hz0 hc0
        (hav A hA)).aestronglyMeasurable)
    (Eventually.of_forall hdiff) (fun A hA => ⟨_, Metric.isOpen_ball.mem_nhds hA,
      fun y => K0 * ((1+|y|)^(K1+K2) * Real.exp (-(b*|y|))),
      (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hb _).const_mul _,
      Eventually.of_forall fun y A' hA' => hbound A' hA' y⟩)

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (fun a => CylinderBarnesContinuation.residue (1/2+1*a) z n) a₀`. -/
theorem CylinderBarnesContinuation.residue_differentiableAt {z : ℂ} (hz0 : z ≠ 0) {a₀ : ℂ}
    (ha : ∀ n : ℕ, a₀ ≠ -1/2 - n) (n : ℕ) :
    DifferentiableAt ℂ (fun a => CylinderBarnesContinuation.residue (1/2+1*a) z n) a₀ := by
  have hG : ∀ m : ℕ, (1/2+1*a₀+n)/2 ≠ -m := fun m h =>
    ha (n + 2*m) (by push_cast; linear_combination 2*h)
  unfold CylinderBarnesContinuation.residue
  refine (((differentiableAt_const _).mul ((differentiableAt_Gamma _ hG).comp a₀
    (by fun_prop))).mul ?_).mul ?_
  · exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero))
  · exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hz0))

/-- The canonical-line value `G(a)` of the residue-corrected Barnes integral. -/
@[expose]
def CylinderBarnesContinuation.canonicalValue (z a : ℂ) : ℂ :=
    CylinderBarnesContinuation.correctedIntegral (1/2+1*a) z
    (CylinderBarnesContinuation.canonicalLine (1/2+1*a))

/-- On any admissible line `ℜt = c > 0` the residue-corrected Barnes integral with `A = 1/2 + a`
equals its value on the canonical line. -/
theorem CylinderBarnesContinuation.canonicalValue_eq_correctedIntegral {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) (a : ℂ) {c : ℝ} (hc : 0 < c)
    (hav : ∀ n : ℕ, 2*c ≠ (1/2+1*a).re + n) : CylinderBarnesContinuation.correctedIntegral (1/2+1*a)
        z c = CylinderBarnesContinuation.canonicalValue z a :=
  CylinderBarnesContinuation.correctedIntegral_eq hz0 hz hc
      (CylinderBarnesContinuation.canonicalLine_pos _) hav
      (CylinderBarnesContinuation.avoid_near (by simp))

/-- Differentiability at the specified argument:
`DifferentiableAt ℂ (CylinderBarnesContinuation.canonicalValue z) a₀`. -/
theorem CylinderBarnesContinuation.canonicalValue_differentiableAt {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {a₀ : ℂ}
    (ha : ∀ n : ℕ, a₀ ≠ -1/2 - n) : DifferentiableAt ℂ
        (CylinderBarnesContinuation.canonicalValue z) a₀ := by
  set A₀ : ℂ := 1/2+1*a₀
  set c₀ := CylinderBarnesContinuation.canonicalLine A₀
  set H : ℂ → ℂ := fun a => (∫ y : ℝ, CylinderBarnesContinuation.integrand (1/2+1*a) z (c₀ + y*I)) -
    2*π*∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount A₀ c₀),
        CylinderBarnesContinuation.residue (1/2+1*a) z n
  have hball : ∀ a ∈ Metric.ball a₀ (1/4), (1/2+1*a) ∈ Metric.ball A₀ (1/4) := fun a ha' => by
    rw [Metric.mem_ball, dist_eq_norm] at ha' ⊢
    simpa [A₀, show 1/2+1*a-(1/2+1*a₀) = a - a₀ by ring] using ha'
  have hre : ∀ a ∈ Metric.ball a₀ (1/4), |(1/2+1*a).re - A₀.re| < 1/4 := fun a ha' => by
    have h := hball a ha'
    rw [Metric.mem_ball, dist_eq_norm] at h
    have := abs_re_le_norm ((1/2+1*a) - A₀)
    simp only [sub_re] at this; linarith
  have heq : CylinderBarnesContinuation.canonicalValue z =ᶠ[𝓝 a₀] H := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/4))]
      with a ha'
    rw [← CylinderBarnesContinuation.canonicalValue_eq_correctedIntegral hz0 hz a
        (CylinderBarnesContinuation.canonicalLine_pos A₀)
        (CylinderBarnesContinuation.avoid_near (hre a ha'))]
    simp only [CylinderBarnesContinuation.correctedIntegral, H, c₀,
        CylinderBarnesContinuation.poleCount_near (hre a ha')]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.sub ?_ ((DifferentiableAt.fun_sum fun n _ =>
    CylinderBarnesContinuation.residue_differentiableAt hz0 ha n).const_mul _)
  have hI := (CylinderBarnesContinuation.differentiableOn_integral hz0 hz A₀).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  exact hI.comp (f := fun a : ℂ => 1/2+1*a) a₀ (by fun_prop)

/-- **DLMF 12.5.8 for all regular parameters**: line integral = 2π (value + crossed residues). -/
theorem CylinderBarnesContinuation.U_integral {a z : ℂ} (ha : ∀ n : ℕ, a ≠ -1/2 - n) (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c : ℝ} (hc : 0 < c) (hav : ∀ n : ℕ, 2*c ≠ (1/2+1*a).re + n) :
    (∫ y : ℝ, CylinderBarnesContinuation.integrand (1/2+1*a) z (c + y*I)) =
      2*π*(Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a z +
        ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*a) c),
            CylinderBarnesContinuation.residue (1/2+1*a) z n) := by
  set D : Set ℂ := {a : ℂ | ∀ n : ℕ, a ≠ -1/2 - n}
  have hD : IsOpen D := Complex.BarnesResidue.isOpen_ne_sub_nat (-1/2)
  set W : ℂ → ℂ := fun a => 2*π*(Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a z)
  have hGa : AnalyticOnNhd ℂ (CylinderBarnesContinuation.canonicalValue z) D :=
      DifferentiableOn.analyticOnNhd
    (fun a ha' => (CylinderBarnesContinuation.canonicalValue_differentiableAt hz0 hz
        ha').differentiableWithinAt) hD
  have hWa : AnalyticOnNhd ℂ W D := by
    refine DifferentiableOn.analyticOnNhd (fun a ha' => ?_) hD
    have hG : ∀ m : ℕ, 1/2+1*a ≠ -m := fun m h => ha' m (by linear_combination h)
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).mul ((((differentiableAt_Gamma _ hG).comp a
      (by fun_prop)).mul ((differentiableAt_const _).mul (DifferentiableAt.const_cpow
        (by fun_prop) (Or.inl hz0)))).mul (differentiable_parabolicCylinderU_order z a))
  have hpos : ∀ a : ℂ, 0 < (1/2+1*a).re → CylinderBarnesContinuation.canonicalValue z a = W a := by
    intro a hA
    have := CylinderBarnesContinuation.U_pos (a := a) hz0 hz
        (CylinderBarnesContinuation.canonicalLine_pos _)
      (CylinderBarnesContinuation.avoid_near (A₀ := 1/2+1*a) (by simp)) hA
    simp only [CylinderBarnesContinuation.canonicalValue,
        CylinderBarnesContinuation.correctedIntegral, W]
    rw [this]; ring
  have hhalf : (1/2 : ℂ) ∈ D := fun n h => by
    have := congrArg re h; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hev : CylinderBarnesContinuation.canonicalValue z =ᶠ[𝓝 (1/2)] W := by
    have ho : IsOpen {a : ℂ | 0 < (1/2+1*a).re} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds (by norm_num)] with a ha'
    exact hpos a ha'
  have hEq := hGa.eqOn_of_preconnected_of_eventuallyEq hWa
    (Complex.BarnesResidue.isPreconnected_ne_sub_nat (-1/2)) hhalf hev ha
  have hJ := CylinderBarnesContinuation.canonicalValue_eq_correctedIntegral hz0 hz a hc hav
  simp only [CylinderBarnesContinuation.correctedIntegral] at hJ
  rw [hEq] at hJ
  simp only [W] at hJ
  linear_combination hJ

/-- The residue sum of the continued Barnes integral for `U` is the sum of the residues at the poles
to the left of the line. -/
theorem CylinderBarnesContinuation.sum_false (a z : ℂ) (c : ℝ) : parabolicCylinderBarnesResidueSum
    false a z c =
    ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*a) c),
        CylinderBarnesContinuation.residue (1/2+1*a) z n := by
  simp only [parabolicCylinderBarnesResidueSum, parabolicCylinderBarnesResidue,
      CylinderBarnesContinuation.poleCount,
      CylinderBarnesContinuation.residue, Bool.false_eq_true,
    ite_false, mul_one]
  rw [show (1/2:ℂ)+1*a = a+1/2 by ring]

/-- The residue sum of the continued Barnes integral for `V` is the sum of the residues at the poles
to the left of the line. -/
theorem CylinderBarnesContinuation.sum_true (a z : ℂ) (c : ℝ) : parabolicCylinderBarnesResidueSum
    true a z c =
    ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*(-a)) c),
        parabolicCylinderBarnesResidue true a z n := by
  simp only [parabolicCylinderBarnesResidueSum, CylinderBarnesContinuation.poleCount, ite_true]
  rw [show (1/2:ℂ)+1*(-a) = 1/2-a by ring]

/-- For `z ≠ 0` with `|ph z| < π/2`, the residues at `iz` and `-iz` with `A = 1/2 - a` add up to
twice the residue of the `V` integral. -/
theorem CylinderBarnesContinuation.residue_true {a z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| < π/2) (n : ℕ) :
    CylinderBarnesContinuation.residue (1/2+1*(-a)) (I*z) n +
        CylinderBarnesContinuation.residue (1/2+1*(-a)) (-I*z) n =
      2 * parabolicCylinderBarnesResidue true a z n := by
  obtain ⟨e1, e2⟩ := CylinderContour.I_mul_cpow
      ((Complex.abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hz0) ((1/2+1*(-a)) + n)
  simp only [CylinderBarnesContinuation.residue, parabolicCylinderBarnesResidue, ite_true]
  rw [e1, e2, show (1/2:ℂ)+1*(-a) = 1/2-a by ring, Complex.cos]
  have q1 : exp (π/2*I*((1/2-a)+n)) = exp (π*((1/2-a+n)/2)*I) := by congr 1; ring
  have q2 : exp (-(π/2)*I*((1/2-a)+n)) = exp (-(π*((1/2-a+n)/2))*I) := by congr 1; ring
  rw [q1, q2]; ring

/-- All regular parameters: crossed residues encode the deformed separating contour instead of
strengthening the real-part hypothesis. -/
@[dlmf 12.5.E8]
theorem parabolicCylinderU_barnes_continued {a z : ℂ} (ha : ∀ n : ℕ, 1*a ≠ -n-1/2) (hz0 : z ≠ 0)
    (hz : |arg z| < 3*π/4) {c : ℝ} (hc : 0 < c) (havoid : ∀ n : ℕ, 2*c ≠ 1/2+1*a.re+n) :
    HasIntegralWholeLine
        (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+1*a-2*t)*2^t*z^(2*t)*1)
        (2*π*(Gamma (1/2+1*a)*(exp (z^2/4)*z^(a+1/2))*parabolicCylinderU a
            z+parabolicCylinderBarnesResidueSum
        false a z c)) := by
  have ha' : ∀ n : ℕ, a ≠ -1/2 - n := fun n h => ha n (by rw [h]; ring)
  have hav : ∀ n : ℕ, 2*c ≠ (1/2+1*a).re + n := fun n h => havoid n (by simp at h ⊢; linarith)
  have hfun : (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+1*a-2*t)*2^t*z^(2*t)*1) =
      fun y : ℝ => CylinderBarnesContinuation.integrand (1/2+1*a) z (c + y*I) := by
    funext y; simp only [CylinderBarnesContinuation.integrand, mul_one]
  rw [hfun, CylinderBarnesContinuation.sum_false,
      ← CylinderBarnesContinuation.U_integral ha' hz0 hz hc hav]
  exact CylinderIntegrals.hasIntegralWholeLine
      (CylinderBarnesContinuation.integrable_integrand hz0 hz hc hav)

/-- All regular parameters: crossed residues encode the deformed separating contour instead of
strengthening the real-part hypothesis. -/
@[dlmf 12.5.E9]
theorem parabolicCylinderV_barnes_continued {a z : ℂ} (ha : ∀ n : ℕ, -1*a ≠ -n-1/2) (hz0 : z ≠ 0)
    (hz : |arg z| < π/4) {c : ℝ} (hc : 0 < c) (havoid : ∀ n : ℕ, 2*c ≠ 1/2+-1*a.re+n) :
    HasIntegralWholeLine
        (fun y : ℝ => let t : ℂ := c+y*I; Gamma t*Gamma (1/2+-1*a-2*t)*2^t*z^(2*t)*cos (π*t))
        (2*π*(Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a
        z+parabolicCylinderBarnesResidueSum true a z c)) := by
  have ha' : ∀ n : ℕ, -a ≠ -1/2 - n := fun n h => ha n (by rw [neg_one_mul, h]; ring)
  have hav : ∀ n : ℕ, 2*c ≠ (1/2+1*(-a)).re + n := fun n h => havoid n (by simp at h ⊢; linarith)
  have hz2 : |arg z| < π/2 := by linarith [Real.pi_pos]
  obtain ⟨ha1, ha2⟩ := CylinderIntegrals.arg_I_mul hz0 hz2
  have hp0 : I*z ≠ 0 := mul_ne_zero I_ne_zero hz0
  have hm0 : -I*z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz0
  have hpa : |arg (I*z)| < 3*π/4 := by
    rw [ha1]; obtain ⟨h1, h2⟩ := abs_lt.mp hz; rw [abs_lt]; constructor <;> linarith
  have hma : |arg (-I*z)| < 3*π/4 := by
    rw [ha2]; obtain ⟨h1, h2⟩ := abs_lt.mp hz; rw [abs_lt]; constructor <;> linarith
  have hfun : (fun y : ℝ => let t : ℂ := c+y*I;
      Gamma t*Gamma (1/2+-1*a-2*t)*2^t*z^(2*t)*cos (π*t)) =
      fun y : ℝ => (CylinderBarnesContinuation.integrand (1/2+1*(-a)) (I*z) (c + y*I) +
          CylinderBarnesContinuation.integrand (1/2+1*(-a)) (-I*z) (c + y*I))/2 := by
    funext y
    rw [CylinderBarnesContinuation.integrand_eq_barnesIntegrand,
        CylinderBarnesContinuation.integrand_eq_barnesIntegrand]
    simp only [CylinderIntegrals.barnesIntegrand]
    obtain ⟨e1, e2⟩ := CylinderContour.I_mul_cpow
        ((Complex.abs_arg_lt_pi_div_two_iff.mp hz2).resolve_right hz0) (2*((c:ℂ)+y*I))
    rw [e1, e2, show (1/2:ℂ)+1*(-a) = 1/2+-1*a by ring, Complex.cos]
    have q1 : exp (π/2*I*(2*((c:ℂ)+y*I))) = exp (π*((c:ℂ)+y*I)*I) := by congr 1; ring
    have q2 : exp (-(π/2)*I*(2*((c:ℂ)+y*I))) = exp (-(π*((c:ℂ)+y*I))*I) := by congr 1; ring
    rw [q1, q2]; ring
  have i1 := CylinderBarnesContinuation.integrable_integrand hp0 hpa hc hav
  have i2 := CylinderBarnesContinuation.integrable_integrand hm0 hma hc hav
  rw [hfun]
  suffices hI : ∫ y : ℝ,
      (CylinderBarnesContinuation.integrand (1/2+1*(-a)) (I*z) (c + y*I) +
          CylinderBarnesContinuation.integrand (1/2+1*(-a)) (-I*z) (c + y*I))/2 =
      2*π*(Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a
          z+parabolicCylinderBarnesResidueSum true a z c) by
    rw [← hI]; exact CylinderIntegrals.hasIntegralWholeLine ((i1.add i2).div_const 2)
  rw [integral_div, integral_add i1 i2, CylinderBarnesContinuation.U_integral ha' hp0 hpa hc hav,
    CylinderBarnesContinuation.U_integral ha' hm0 hma hc hav, CylinderBarnesContinuation.sum_true]
  have hR : ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*(-a)) c),
      CylinderBarnesContinuation.residue (1/2+1*(-a)) (I*z) n +
      ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*(-a)) c),
          CylinderBarnesContinuation.residue (1/2+1*(-a)) (-I*z) n =
      2 * ∑ n ∈ Finset.range (CylinderBarnesContinuation.poleCount (1/2+1*(-a)) c),
          parabolicCylinderBarnesResidue true a z n := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => CylinderBarnesContinuation.residue_true hz0 hz2 n
  have hM : Gamma (1/2+1*(-a))*(exp ((I*z)^2/4)*(I*z)^(-a+1/2))*parabolicCylinderU (-a) (I*z) +
      Gamma (1/2+1*(-a))*(exp ((-I*z)^2/4)*(-I*z)^(-a+1/2))*parabolicCylinderU (-a) (-I*z) =
      2*(Gamma (1/2+-1*a)*((Real.sqrt (π/2):ℂ)*exp
          (-z^2/4)*z^(-a+1/2))*parabolicCylinderV a z) := by
    have hV1 := parabolicCylinderV_eq_mul_I a z
    have hV2 := parabolicCylinderV_eq_mul_neg_I a z
    obtain ⟨f1, f2⟩ := CylinderContour.I_mul_cpow
        ((Complex.abs_arg_lt_pi_div_two_iff.mp hz2).resolve_right hz0) (-a+1/2)
    rw [f1, f2, show (I*z)^2 = -z^2 by rw [mul_pow, I_sq]; ring,
      show (-I*z)^2 = -z^2 by rw [mul_pow, neg_sq, I_sq]; ring,
      show (1/2:ℂ)+1*(-a) = 1/2+-1*a by ring]
    have hs : (Real.sqrt (π/2):ℂ) * (Real.sqrt (2/π):ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show π/2*(2/π) = 1 by field_simp]; simp
    have hq1 : exp (π/2*I*(-a+1/2)) = exp (-I*π*(a/2-1/4)) := by congr 1; ring
    have hq2 : exp (-(π/2)*I*(-a+1/2)) = exp (I*π*(a/2-1/4)) := by congr 1; ring
    rw [hq1, hq2]
    have hsum : 2 * parabolicCylinderV a z = (Real.sqrt (2/π):ℂ) *
        (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) +
        exp (I*π*(a/2-1/4)) * parabolicCylinderU (-a) (-I*z)) := by
      linear_combination hV1 + hV2
    linear_combination (-(Gamma (1/2+-1*a) * exp (-z^2/4) * z^(-a+1/2) *
        (Real.sqrt (π/2):ℂ))) * hsum -
      (Gamma (1/2+-1*a) * exp (-z^2/4) * z^(-a+1/2) *
          (exp (-I*π*(a/2-1/4)) * parabolicCylinderU (-a) (I*z) +
        exp (I*π*(a/2-1/4)) * parabolicCylinderU (-a) (-I*z))) * hs
  linear_combination π * hM + π * hR

end DLMF.Confluent
