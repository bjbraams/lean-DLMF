/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Algebra

/-!
# Coefficients of the Bessel comparison equation at a simple pole

The differential recurrences retain the removable value at zero. The weighted
radial primitive fixes every `B` coefficient, leaving exactly one arbitrary
integration constant for each subsequent `A` coefficient. Real smooth and complex
analytic data use the same equations. Source: Olver, *Asymptotics and Special
Functions*, Chapter 12, §2, (2.05)–(2.10), pp. 439–440.
The weighted Euler converse fixes the lower coefficients, real analytic weighted
primitives construct the real sequence, and the consecutive-order comparison
derivatives telescope the finite residual.
-/

@[expose] public noncomputable section

open Set Finset
open scoped Topology

namespace ODE

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The simple-pole coefficient differential equations, including the removable
value at zero. The parameter `nu` may be complex for the formal construction.
Olver, Chapter 12, (2.07)–(2.10), pp. 439–440. -/
def IsSimplePoleCoefficientSequence (ψ : 𝕜 → ℂ) (ν : ℂ)
    (A B : ℕ → 𝕜 → ℂ) (D : Set 𝕜) : Prop :=
  ContDiffOn 𝕜 ⊤ ψ D ∧ (∀ n, ContDiffOn 𝕜 ⊤ (A n) D) ∧
    (∀ n, ContDiffOn 𝕜 ⊤ (B n) D) ∧ (∀ z ∈ D, A 0 z = 1) ∧
    (∀ n z, z ∈ D →
      (algebraMap 𝕜 ℂ z) * deriv (deriv (A n)) z + (ν + 1) * deriv (A n) z -
        ψ z * A n z + (algebraMap 𝕜 ℂ z) * deriv (B n) z + B n z / 2 = 0) ∧
    ∀ n z, z ∈ D →
      deriv (A (n + 1)) z + (algebraMap 𝕜 ℂ z) * deriv (deriv (B n)) z +
        (1 - ν) * deriv (B n) z - ψ z * B n z = 0

/-- The smoothness, leading normalization, and two differential recurrences. -/
theorem isSimplePoleCoefficientSequence_iff (ψ : 𝕜 → ℂ) (ν : ℂ)
    (A B : ℕ → 𝕜 → ℂ) (D : Set 𝕜) :
    IsSimplePoleCoefficientSequence ψ ν A B D ↔
      ContDiffOn 𝕜 ⊤ ψ D ∧ (∀ n, ContDiffOn 𝕜 ⊤ (A n) D) ∧
        (∀ n, ContDiffOn 𝕜 ⊤ (B n) D) ∧ (∀ z ∈ D, A 0 z = 1) ∧
        (∀ n z, z ∈ D →
          (algebraMap 𝕜 ℂ z) * deriv (deriv (A n)) z + (ν + 1) * deriv (A n) z -
            ψ z * A n z + (algebraMap 𝕜 ℂ z) * deriv (B n) z + B n z / 2 = 0) ∧
        ∀ n z, z ∈ D →
          deriv (A (n + 1)) z + (algebraMap 𝕜 ℂ z) * deriv (deriv (B n)) z +
            (1 - ν) * deriv (B n) z - ψ z * B n z = 0 := Iff.rfl

/-- Constructor for the simple-pole coefficient sequence. -/
theorem IsSimplePoleCoefficientSequence.mk
    {ψ : 𝕜 → ℂ} {ν : ℂ} {A B : ℕ → 𝕜 → ℂ} {D : Set 𝕜}
    (hψ : ContDiffOn 𝕜 ⊤ ψ D) (hA : ∀ n, ContDiffOn 𝕜 ⊤ (A n) D)
    (hB : ∀ n, ContDiffOn 𝕜 ⊤ (B n) D) (hzero : ∀ z ∈ D, A 0 z = 1)
    (hfirst : ∀ n z, z ∈ D →
      (algebraMap 𝕜 ℂ z) * deriv (deriv (A n)) z + (ν + 1) * deriv (A n) z -
        ψ z * A n z + (algebraMap 𝕜 ℂ z) * deriv (B n) z + B n z / 2 = 0)
    (hsecond : ∀ n z, z ∈ D →
      deriv (A (n + 1)) z + (algebraMap 𝕜 ℂ z) * deriv (deriv (B n)) z +
        (1 - ν) * deriv (B n) z - ψ z * B n z = 0) :
    IsSimplePoleCoefficientSequence ψ ν A B D := ⟨hψ, hA, hB, hzero, hfirst, hsecond⟩

/-- The first recurrence determines the value of every `B_n` at zero without
any division by the independent variable. Olver, Chapter 12, §2, p. 440. -/
theorem IsSimplePoleCoefficientSequence.B_zero
    {ψ : 𝕜 → ℂ} {ν : ℂ} {A B : ℕ → 𝕜 → ℂ} {D : Set 𝕜}
    (h : IsSimplePoleCoefficientSequence ψ ν A B D) (hzero : 0 ∈ D) (n : ℕ) :
    B n 0 = 2 * (ψ 0 * A n 0 - (ν + 1) * deriv (A n) 0) := by
  have heq := h.2.2.2.2.1 n 0 hzero
  simp only [map_zero, zero_mul, zero_add, add_zero] at heq
  linear_combination 2 * heq

variable [IsScalarTower ℝ 𝕜 ℂ]

-- Retain the original base-point membership hypothesis in the public API.
set_option linter.unusedVariables false in
/-- The weighted primitive specifies `B_n` completely, with no free integration
constant. Olver, Chapter 12, (2.07), p. 440. -/
theorem IsSimplePoleCoefficientSequence.B_eq_weightedRayPrimitive
    {ψ : 𝕜 → ℂ} {ν : ℂ} {A B : ℕ → 𝕜 → ℂ} {D : Set 𝕜}
    (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    (h : IsSimplePoleCoefficientSequence ψ ν A B D) (n : ℕ) {z : 𝕜} (hz : z ∈ D) :
    B n z = -deriv (A n) z + MeasureTheory.weightedRayPrimitive (-1 / 2)
      (fun w => ψ w * A n w - (ν + 1 / 2) * deriv (A n) w) z := by
  let C := fun w => B n w + deriv (A n) w
  let H := fun w => ψ w * A n w - (ν + 1 / 2) * deriv (A n) w
  have ha := h.2.1 n
  have hb := h.2.2.1 n
  have ha1 : ContDiffOn 𝕜 ⊤ (deriv (A n)) D := ha.deriv_of_isOpen hD (by simp)
  have hc : ContDiffOn 𝕜 ⊤ C D := hb.add ha1
  have hH : ContinuousOn H D := ((h.1.mul ha).sub (contDiffOn_const.mul ha1)).continuousOn
  have heuler (w : 𝕜) (hw : w ∈ D) :
      w • deriv C w + ((-1 / 2 : ℝ) + 1) • C w = H w := by
    have hbd := ((hb w hw).contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp)
    have had := ((ha1 w hw).contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp)
    have hd : deriv C w = deriv (B n) w + deriv (deriv (A n)) w :=
      (hbd.hasDerivAt.add had.hasDerivAt).deriv
    rw [hd]
    simp only [Algebra.smul_def, C, H]
    push_cast
    linear_combination h.2.2.2.2.1 n w hw
  have he := MeasureTheory.eq_weightedRayPrimitive_of_euler_equation
    (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar (hc.differentiableOn (by simp)) hH heuler hz
  dsimp only [C] at he
  linear_combination he

-- Retain the original base-point membership hypothesis in the public API.
set_option linter.unusedVariables false in
/-- Smooth real perturbations have smooth coefficient sequences with arbitrary
prescribed constants in `A_{n+1}`. Olver, Chapter 12, §2, pp. 439–440. -/
theorem exists_simplePoleCoefficientSequence_real {D : Set ℝ}
    (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ⊤ ψ D) (ν : ℂ)
    (c : ℕ → ℂ) (hc : c 0 = 1) :
    ∃ A B : ℕ → ℝ → ℂ, IsSimplePoleCoefficientSequence ψ ν A B D ∧
      ∀ n, A n 0 = c n := by
  have hweighted {H : ℝ → ℂ} {α : ℝ} (hα : -1 < α)
      (hH : ContDiffOn ℝ ⊤ H D) :
      ContDiffOn ℝ ⊤ (MeasureTheory.weightedRayPrimitive α H) D := by
    have ha : AnalyticOnNhd ℝ H D := fun z hz =>
      (hH.contDiffAt (hD.mem_nhds hz)).analyticAt
    exact fun z hz => (MeasureTheory.analyticOnNhd_weightedRayPrimitive_real
      hα hD hstar ha z hz).contDiffAt.contDiffWithinAt
  let Bfun := fun a : ℝ → ℂ => fun z : ℝ => -deriv a z +
    MeasureTheory.weightedRayPrimitive (-1 / 2)
      (fun w => ψ w * a w - (ν + 1 / 2) * deriv a w) z
  let T := fun s : ℕ => fun a : ℝ → ℂ => fun z : ℝ => c (s + 1) + (z : ℂ) *
    MeasureTheory.weightedRayPrimitive 0 (fun w => ψ w * Bfun a w -
      (w : ℂ) * deriv (deriv (Bfun a)) w - (1 - ν) * deriv (Bfun a) w) z
  have hderiv {a : ℝ → ℂ} (ha : ContDiffOn ℝ ⊤ a D) :
      ContDiffOn ℝ ⊤ (deriv a) D := ha.deriv_of_isOpen hD (by simp)
  have hdiff {a : ℝ → ℂ} (ha : ContDiffOn ℝ ⊤ a D) {z : ℝ} (hz : z ∈ D) :
      DifferentiableAt ℝ a z :=
    ((ha z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hB (a : ℝ → ℂ) (ha : ContDiffOn ℝ ⊤ a D) :
      ContDiffOn ℝ ⊤ (Bfun a) D := by
    have hH : ContDiffOn ℝ ⊤ (fun w => ψ w * a w - (ν + 1 / 2) * deriv a w) D :=
      (hψ.mul ha).sub (contDiffOn_const.mul (hderiv ha))
    exact (hderiv ha).neg.add (hweighted
      (by norm_num : -1 < (-1 / 2 : ℝ)) hH)
  have hT (s : ℕ) (a : ℝ → ℂ) (ha : ContDiffOn ℝ ⊤ a D) :
      ContDiffOn ℝ ⊤ (T s a) D := by
    have hb := hB a ha
    have hH : ContDiffOn ℝ ⊤ (fun w => ψ w * Bfun a w -
        (w : ℂ) * deriv (deriv (Bfun a)) w - (1 - ν) * deriv (Bfun a) w) D :=
      ((hψ.mul hb).sub (Complex.ofRealCLM.contDiff.contDiffOn.mul
        (hderiv (hderiv hb)))).sub (contDiffOn_const.mul (hderiv hb))
    have hI := hweighted
      (by norm_num : -1 < (0 : ℝ)) hH
    exact contDiffOn_const.add (Complex.ofRealCLM.contDiff.contDiffOn.mul hI)
  have hBEuler (a : ℝ → ℂ) (ha : ContDiffOn ℝ ⊤ a D) (z : ℝ) (hz : z ∈ D) :
      (z : ℂ) * deriv (deriv a) z + (ν + 1) * deriv a z - ψ z * a z +
        (z : ℂ) * deriv (Bfun a) z + Bfun a z / 2 = 0 := by
    let H := fun w => ψ w * a w - (ν + 1 / 2) * deriv a w
    let I := MeasureTheory.weightedRayPrimitive (-1 / 2) H
    have hH : ContDiffOn ℝ ⊤ H D :=
      (hψ.mul ha).sub (contDiffOn_const.mul (hderiv ha))
    have hI := hweighted
      (by norm_num : -1 < (-1 / 2 : ℝ)) hH
    have hBd : deriv (Bfun a) z = -deriv (deriv a) z + deriv I z :=
      ((hdiff (hderiv ha) hz).hasDerivAt.neg.add (hdiff hI hz).hasDerivAt).deriv
    have he : (z : ℂ) * deriv I z + (1 / 2 : ℂ) * I z = H z := by
      by_cases hz0 : z = 0
      · subst z
        dsimp only [I]
        rw [MeasureTheory.weightedRayPrimitive_zero (by norm_num : -1 < (-1 / 2 : ℝ))]
        simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul]
        norm_num
        ring
      · have he := MeasureTheory.weightedRayPrimitive_differential_equation
          (by norm_num : -1 < (-1 / 2 : ℝ)) hD hstar hH.continuousOn hz hz0
        rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at he
        simp only [Complex.real_smul] at he
        push_cast at he
        exact he
    rw [hBd]
    dsimp only [Bfun, I, H] at he ⊢
    linear_combination he
  have hTEuler (s : ℕ) (a : ℝ → ℂ) (ha : ContDiffOn ℝ ⊤ a D)
      (z : ℝ) (hz : z ∈ D) :
      deriv (T s a) z + (z : ℂ) * deriv (deriv (Bfun a)) z +
        (1 - ν) * deriv (Bfun a) z - ψ z * Bfun a z = 0 := by
    let H := fun w => ψ w * Bfun a w - (w : ℂ) * deriv (deriv (Bfun a)) w -
      (1 - ν) * deriv (Bfun a) w
    let I := MeasureTheory.weightedRayPrimitive 0 H
    have hb := hB a ha
    have hH : ContDiffOn ℝ ⊤ H D :=
      ((hψ.mul hb).sub (Complex.ofRealCLM.contDiff.contDiffOn.mul
        (hderiv (hderiv hb)))).sub (contDiffOn_const.mul (hderiv hb))
    have hI := hweighted
      (by norm_num : -1 < (0 : ℝ)) hH
    have hTd : deriv (T s a) z = I z + (z : ℂ) * deriv I z := by
      simpa only [Pi.mul_def, id_eq, Complex.ofReal_one, one_mul] using
        ((((hasDerivAt_id z).ofReal_comp).mul
          (hdiff hI hz).hasDerivAt).const_add (c (s + 1))).deriv
    have he : (z : ℂ) * deriv I z + I z = H z := by
      by_cases hz0 : z = 0
      · subst z
        dsimp only [I]
        rw [MeasureTheory.weightedRayPrimitive_zero (by norm_num : -1 < (0 : ℝ))]
        norm_num
      · have he := MeasureTheory.weightedRayPrimitive_differential_equation
          (by norm_num : -1 < (0 : ℝ)) hD hstar hH.continuousOn hz hz0
        simpa only [zero_add, one_smul, Complex.real_smul] using he
    rw [hTd]
    dsimp only [H] at he
    linear_combination he
  let A : ℕ → ℝ → ℂ := Nat.rec (fun _ => 1) (fun s a => T s a)
  let B := fun s => Bfun (A s)
  have hAsucc (s : ℕ) : A (s + 1) = T s (A s) := rfl
  have hAa : ∀ s, ContDiffOn ℝ ⊤ (A s) D := by
    intro s
    induction s with
    | zero => exact contDiffOn_const
    | succ s hs => exact hT s (A s) hs
  have hBa (s : ℕ) : ContDiffOn ℝ ⊤ (B s) D := hB (A s) (hAa s)
  refine ⟨A, B, ⟨hψ, hAa, hBa, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro s z hz
    exact hBEuler (A s) (hAa s) z hz
  · intro s z hz
    rw [hAsucc]
    exact hTEuler s (A s) (hAa s) z hz
  · intro s
    cases s with
    | zero => exact hc.symm
    | succ s => rw [hAsucc]; simp only [T, Complex.ofReal_zero, zero_mul, add_zero]

/-- Analytic perturbations on a simply connected domain containing zero have
analytic coefficient sequences with all `A_n(0)` prescribed. The `B` equation
has a removable regular singularity at zero. Olver, Chapter 12, §2, p. 440. -/
theorem exists_simplePoleCoefficientSequence_complex {D : Set ℂ}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hzero : 0 ∈ D)
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ D) (ν : ℂ)
    (c : ℕ → ℂ) (hc : c 0 = 1) :
    ∃ A B : ℕ → ℂ → ℂ, IsSimplePoleCoefficientSequence ψ ν A B D ∧
      (∀ n, AnalyticOnNhd ℂ (A n) D ∧ AnalyticOnNhd ℂ (B n) D) ∧
      ∀ n, A n 0 = c n := by
  sorry

omit [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- The actual finite compound Bessel sum. Its comparison pair is
`P=sqrt(z)*I_nu(u*sqrt(z))`, `Q=z*I_(nu+1)(u*sqrt(z))/u`, or the
corresponding pair with `K_nu,-K_(nu+1)`. Olver, Chapter 12, §2, p. 440. -/
def simplePolePartialSum (A B : ℕ → 𝕜 → ℂ) (P Q : 𝕜 → ℂ)
    (u : ℂ) (n : ℕ) (z : 𝕜) : ℂ :=
  P z * ∑ s ∈ range (n + 1), A s z / u ^ (2 * s) +
    Q z * ∑ s ∈ range n, B s z / u ^ (2 * s)

/-- The defining compound finite sum. -/
theorem simplePolePartialSum_def (A B : ℕ → 𝕜 → ℂ) (P Q : 𝕜 → ℂ)
    (u : ℂ) (n : ℕ) (z : 𝕜) : simplePolePartialSum A B P Q u n z =
    P z * ∑ s ∈ range (n + 1), A s z / u ^ (2 * s) +
      Q z * ∑ s ∈ range n, B s z / u ^ (2 * s) := rfl

/-- The leading compound sum is its leading `A` term. -/
@[simp] theorem simplePolePartialSum_zero (A B : ℕ → 𝕜 → ℂ) (P Q : 𝕜 → ℂ)
    (u : ℂ) (z : 𝕜) : simplePolePartialSum A B P Q u 0 z = P z * A 0 z := by
  simp [simplePolePartialSum]

/-- The exact finite residual of the compound Bessel expansion. The identities
for `P,Q` are the two consecutive-order Bessel derivative identities in the
simple-pole variable. Olver, Chapter 12, §2 and Theorem 3.1, pp. 440–442. -/
theorem simplePolePartialSum_residual {D : Set ℂ} (hD : IsOpen D)
    {ψ : ℂ → ℂ} {ν u : ℂ} {A B : ℕ → ℂ → ℂ} {P Q : ℂ → ℂ}
    (hseq : IsSimplePoleCoefficientSequence ψ ν A B D)
    (hP : AnalyticOnNhd ℂ P D) (hQ : AnalyticOnNhd ℂ Q D)
    (hPderiv : ∀ z ∈ D, deriv P z = (ν + 1) / (2 * z) * P z + u ^ 2 / (2 * z) * Q z)
    (hQderiv : ∀ z ∈ D, deriv Q z = P z / 2 - (ν - 1) / (2 * z) * Q z)
    (hu : u ≠ 0) {z : ℂ} (hz : z ∈ D) (hz_ne : z ≠ 0) (n : ℕ) :
    deriv (deriv (simplePolePartialSum A B P Q u n)) z -
      (u ^ 2 / (4 * z) + (ν ^ 2 - 1) / (4 * z ^ 2) + ψ z / z) *
        simplePolePartialSum A B P Q u n z =
      -P z * (2 * z * deriv (B n) z + B n z) / (2 * z * u ^ (2 * n)) := by
  have hPa := hP z hz
  have hQa := hQ z hz
  have hfrac (k : ℂ) : HasDerivAt (fun w : ℂ => k / (2 * w))
      (-k / (2 * z ^ 2)) z := by
    apply ((hasDerivAt_const z k).div ((hasDerivAt_id z).const_mul 2)
      (mul_ne_zero (by norm_num) hz_ne)).congr_deriv
    simp only [id_eq]
    field_simp
    ring
  let V := u ^ 2 / (4 * z) + (ν ^ 2 - 1) / (4 * z ^ 2)
  have hPsecond : deriv (deriv P) z = V * P z := by
    have he : deriv P =ᶠ[𝓝 z] fun w => (ν + 1) / (2 * w) * P w + u ^ 2 / (2 * w) * Q w :=
      Filter.eventually_of_mem (hD.mem_nhds hz) hPderiv
    rw [he.deriv_eq]
    have hd := ((hfrac (ν + 1)).mul hPa.differentiableAt.hasDerivAt).add
      ((hfrac (u ^ 2)).mul hQa.differentiableAt.hasDerivAt)
    simp only [Pi.mul_def, Pi.add_def] at hd
    rw [hd.deriv, hPderiv z hz, hQderiv z hz]
    dsimp only [V]
    field_simp
    ring
  have hQsecond : deriv (deriv Q) z = V * Q z + P z / (2 * z) := by
    have he : deriv Q =ᶠ[𝓝 z] fun w => P w / 2 - (ν - 1) / (2 * w) * Q w :=
      Filter.eventually_of_mem (hD.mem_nhds hz) hQderiv
    rw [he.deriv_eq]
    have hd := (hPa.differentiableAt.hasDerivAt.div_const 2).sub
      ((hfrac (ν - 1)).mul hQa.differentiableAt.hasDerivAt)
    simp only [Pi.mul_def, Pi.sub_def] at hd
    rw [hd.deriv, hPderiv z hz, hQderiv z hz]
    dsimp only [V]
    field_simp
    ring
  have hjets (a b : ℂ → ℂ) (ha : ContDiffAt ℂ 2 a z) (hb : ContDiffAt ℂ 2 b z) :
      deriv (deriv (fun t => P t * a t + Q t * b t)) z -
        (V + ψ z / z) * (P z * a z + Q z * b z) =
      P z / z * (z * deriv (deriv a) z + (ν + 1) * deriv a z - ψ z * a z +
        z * deriv b z + b z / 2) +
      Q z / z * (z * deriv (deriv b) z + (1 - ν) * deriv b z - ψ z * b z +
        u ^ 2 * deriv a z) := by
    have hP2 : ContDiffAt ℂ 2 P z := hPa.contDiffAt
    have hQ2 : ContDiffAt ℂ 2 Q z := hQa.contDiffAt
    have hsum := iteratedDeriv_fun_add (n := 2) (hP2.mul ha) (hQ2.mul hb)
    have hFA := iteratedDeriv_fun_mul (n := 2) hP2 ha
    have hGB := iteratedDeriv_fun_mul (n := 2) hQ2 hb
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
      iteratedDeriv_succ] at hsum hFA hGB
    rw [hsum, hFA, hGB, hPsecond, hQsecond, hPderiv z hz, hQderiv z hz]
    field_simp
    ring
  let a := fun z => ∑ s ∈ Finset.range (n + 1), A s z / u ^ (2 * s)
  let b := fun z => ∑ s ∈ Finset.range n, B s z / u ^ (2 * s)
  have hA (s : ℕ) : ContDiffAt ℂ 2 (A s) z :=
    ((hseq.2.1 s).contDiffAt (hD.mem_nhds hz)).of_le (by norm_num)
  have hB (s : ℕ) : ContDiffAt ℂ 2 (B s) z :=
    ((hseq.2.2.1 s).contDiffAt (hD.mem_nhds hz)).of_le (by norm_num)
  have ha : ContDiffAt ℂ 2 a z := ContDiffAt.sum fun s _ => (hA s).div_const _
  have hb : ContDiffAt ℂ 2 b z := ContDiffAt.sum fun s _ => (hB s).div_const _
  have hsum (Y : ℕ → ℂ → ℂ) (hY : ∀ s, ContDiffAt ℂ 2 (Y s) z)
      (r k : ℕ) (hk : k ≤ 2) :
      iteratedDeriv k (fun z => ∑ s ∈ Finset.range r, Y s z / u ^ (2 * s)) z =
        ∑ s ∈ Finset.range r, iteratedDeriv k (Y s) z / u ^ (2 * s) := by
    rw [iteratedDeriv_fun_sum (fun s _ => ((hY s).of_le (by exact_mod_cast hk)).div_const _)]
    simp only [iteratedDeriv_div_const]
  have ha1 : deriv a z = ∑ s ∈ Finset.range (n + 1), deriv (A s) z / u ^ (2 * s) := by
    simpa only [iteratedDeriv_one] using hsum A hA (n + 1) 1 (by omega)
  have ha2 : deriv (deriv a) z =
      ∑ s ∈ Finset.range (n + 1), deriv (deriv (A s)) z / u ^ (2 * s) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum A hA (n + 1) 2 le_rfl
  have hb1 : deriv b z = ∑ s ∈ Finset.range n, deriv (B s) z / u ^ (2 * s) := by
    simpa only [iteratedDeriv_one] using hsum B hB n 1 (by omega)
  have hb2 : deriv (deriv b) z =
      ∑ s ∈ Finset.range n, deriv (deriv (B s)) z / u ^ (2 * s) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsum B hB n 2 le_rfl
  let H := fun s => z * deriv (B s) z + B s z / 2
  let K := fun s => deriv (A (s + 1)) z
  have hAc (s : ℕ) : z * deriv (deriv (A s)) z + (ν + 1) * deriv (A s) z -
      ψ z * A s z = -H s := by
    dsimp only [H]
    have he := hseq.2.2.2.2.1 s z hz
    simp only [Algebra.algebraMap_self] at he
    linear_combination he
  have hBc (s : ℕ) : z * deriv (deriv (B s)) z + (1 - ν) * deriv (B s) z -
      ψ z * B s z = -K s := by
    dsimp only [K]
    have he := hseq.2.2.2.2.2 s z hz
    simp only [Algebra.algebraMap_self] at he
    linear_combination he
  have hAr : z * deriv (deriv a) z + (ν + 1) * deriv a z - ψ z * a z =
      -(∑ s ∈ Finset.range (n + 1), H s / u ^ (2 * s)) := by
    rw [ha2, ha1]
    dsimp only [a]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = (z * deriv (deriv (A s)) z + (ν + 1) * deriv (A s) z - ψ z * A s z) /
          u ^ (2 * s) := by ring
      _ = _ := by rw [hAc]; ring
  have hBr : z * deriv b z + b z / 2 =
      ∑ s ∈ Finset.range n, H s / u ^ (2 * s) := by
    rw [hb1]
    dsimp only [b]
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [H]
    ring
  have hBs : z * deriv (deriv b) z + (1 - ν) * deriv b z - ψ z * b z =
      -(∑ s ∈ Finset.range n, K s / u ^ (2 * s)) := by
    rw [hb2, hb1]
    dsimp only [b]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    calc
      _ = (z * deriv (deriv (B s)) z + (1 - ν) * deriv (B s) z - ψ z * B s z) /
          u ^ (2 * s) := by ring
      _ = _ := by rw [hBc]; ring
  have ha0 : deriv (A 0) z = 0 := by
    have he : A 0 =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem (hD.mem_nhds hz) fun w hw => hseq.2.2.2.1 w hw
    rw [he.deriv_eq, deriv_const]
  have hAs : u ^ 2 * deriv a z = ∑ s ∈ Finset.range n, K s / u ^ (2 * s) := by
    rw [ha1, Finset.sum_range_succ']
    norm_num only [ha0, zero_div, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [K]
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
    field_simp [hu]
  have hRa : z * deriv (deriv a) z + (ν + 1) * deriv a z - ψ z * a z +
      z * deriv b z + b z / 2 = -H n / u ^ (2 * n) := by
    calc
      _ = (z * deriv (deriv a) z + (ν + 1) * deriv a z - ψ z * a z) +
          (z * deriv b z + b z / 2) := by ring
      _ = _ := by rw [hAr, hBr, Finset.sum_range_succ]; ring
  have hRb : z * deriv (deriv b) z + (1 - ν) * deriv b z - ψ z * b z +
      u ^ 2 * deriv a z = 0 := by rw [hBs, hAs]; ring
  have hp := hjets a b ha hb
  rw [hRa, hRb, mul_zero, add_zero] at hp
  convert hp using 1
  · dsimp only [simplePolePartialSum, a, b, V]
    congr 1
  · dsimp only [H]
    ring

end ODE
