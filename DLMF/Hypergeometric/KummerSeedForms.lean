/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Hypergeometric.ArgumentContinuation
public import DLMF.Hypergeometric.KummerPermutations
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Solutions.LogarithmicOperator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The literal six-seed Kummer generator

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), table 3.1,
(3.4), (3.12)–(3.13), pp. 3-2–3-6. The ordinary normalization
requires a regular lower parameter. At exceptional lower parameters this auxiliary
family is the whole regularized continuation times Gamma, not independently truncated
finite expressions. The infinity seeds use `(-z)^(-a)`, normalized on negative real z.

## Main results

* `parameters_def`: The defining six parameter triples
* `argument_def`: The defining seed argument
* `prefactor_def`: The defining six prefactors with their specified principal branches
* `fourForms_def`: The defining four regularized transformation forms
* `expression_def`: The defining Gamma-normalized literal seed expression
* `mem_domain_iff`: The defining branch-domain conditions
* `fourForms_eq_first`: The four regularized transformation forms agree on their common principal
  domain
* `expression_eq_first`: The four members of each literal source seed are equal, with the same
  chosen continuation
* `card_indices`: There are exactly twenty-four specified expressions, regardless of coincidences or
  vanishing at exceptional parameters
* `analyticOnNhd_and_gaussOperator_expression`
* `expression_eq_const_mul_permutation_solution`
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric.KummerSeedForms

/-- The six source upper/lower parameter triples, in their printed seed order.
Rao–Lakshminarayanan table 3.1. -/
@[expose]
def parameters (a b c : ℂ) : Fin 6 → ℂ × ℂ × ℂ :=
  ![(a, b, c), (a - c + 1, b - c + 1, 2 - c),
    (a, b, a + b - c + 1), (c - a, c - b, c - a - b + 1),
    (a, a - c + 1, a - b + 1), (b, b - c + 1, b - a + 1)]

/-- The literal argument of each seed.
Rao–Lakshminarayanan table 3.1. -/
@[expose]
def argument (i : Fin 6) (z : ℂ) : ℂ :=
  if i.val < 2 then z else if i.val < 4 then 1 - z else 1 / z

/-- The literal source prefactors, including the negative-axis infinity normalization.
Rao–Lakshminarayanan table 3.1. -/
@[expose]
def prefactor (a b c z : ℂ) : Fin 6 → ℂ :=
  ![1, z ^ (1 - c), 1, (1 - z) ^ (c - a - b), (-z) ^ (-a), (-z) ^ (-b)]

/-- The four Euler/Pfaff forms of a regularized Gauss function.
Rao–Lakshminarayanan (3.4). -/
@[expose]
def fourForms (A B C u : ℂ) : Fin 4 → ℂ :=
  ![regularizedGaussHypergeometric A B C u,
    (1 - u) ^ (-A) * regularizedGaussHypergeometric A (C - B) C (u / (u - 1)),
    (1 - u) ^ (-B) * regularizedGaussHypergeometric (C - A) B C (u / (u - 1)),
    (1 - u) ^ (C - A - B) * regularizedGaussHypergeometric (C - A) (C - B) C u]

/-- The twenty-four literal seed expressions, with ordinary Gamma normalization at
regular lower parameters. Rao–Lakshminarayanan table 3.1. -/
@[expose]
def expression (a b c : ℂ) (i : Fin 6) (j : Fin 4) (z : ℂ) : ℂ :=
  let p := parameters a b c i
  prefactor a b c z i * Gamma p.2.2 * fourForms p.1 p.2.1 p.2.2 (argument i z) j

/-- The explicit common principal domain of the source seed and its four forms.
The infinity domain contains the negative real axis. Rao–Lakshminarayanan table 3.1. -/
@[expose]
def domain (i : Fin 6) : Set ℂ :=
  {z | z ≠ 0 ∧ z ≠ 1 ∧ argument i z ∈ cutPlane ∧
    (i = 1 → z ∈ slitPlane) ∧ (i = 3 → 1 - z ∈ slitPlane) ∧
      (4 ≤ i.val → -z ∈ slitPlane)}

/-- The defining six parameter triples. -/
theorem parameters_def (a b c : ℂ) : parameters a b c =
    ![(a, b, c), (a - c + 1, b - c + 1, 2 - c),
      (a, b, a + b - c + 1), (c - a, c - b, c - a - b + 1),
      (a, a - c + 1, a - b + 1), (b, b - c + 1, b - a + 1)] := rfl

/-- The defining seed argument. -/
theorem argument_def (i : Fin 6) (z : ℂ) :
    argument i z = if i.val < 2 then z else if i.val < 4 then 1 - z else 1 / z := rfl

/-- The defining six prefactors with their specified principal branches. -/
theorem prefactor_def (a b c z : ℂ) : prefactor a b c z =
    ![1, z ^ (1 - c), 1, (1 - z) ^ (c - a - b), (-z) ^ (-a), (-z) ^ (-b)] := rfl

/-- The defining four regularized transformation forms. -/
theorem fourForms_def (A B C u : ℂ) : fourForms A B C u =
    ![regularizedGaussHypergeometric A B C u,
      (1 - u) ^ (-A) * regularizedGaussHypergeometric A (C - B) C (u / (u - 1)),
      (1 - u) ^ (-B) * regularizedGaussHypergeometric (C - A) B C (u / (u - 1)),
      (1 - u) ^ (C - A - B) * regularizedGaussHypergeometric (C - A) (C - B) C u] := rfl

/-- The defining Gamma-normalized literal seed expression. -/
theorem expression_def (a b c : ℂ) (i : Fin 6) (j : Fin 4) (z : ℂ) :
    expression a b c i j z =
      let p := parameters a b c i
      prefactor a b c z i * Gamma p.2.2 *
        fourForms p.1 p.2.1 p.2.2 (argument i z) j := rfl

/-- The defining branch-domain conditions. -/
theorem mem_domain_iff (i : Fin 6) (z : ℂ) : z ∈ domain i ↔
    z ≠ 0 ∧ z ≠ 1 ∧ argument i z ∈ cutPlane ∧
      (i = 1 → z ∈ slitPlane) ∧ (i = 3 → 1 - z ∈ slitPlane) ∧
        (4 ≤ i.val → -z ∈ slitPlane) := Iff.rfl

/-- The four regularized transformation forms agree on their common principal domain.
Rao–Lakshminarayanan (3.4). This identity does not assign independent
first-termination polynomial values at exceptional lower parameters. -/
theorem fourForms_eq_first (A B C : ℂ) (j : Fin 4) {u : ℂ} (hu : u ∈ cutPlane) :
    fourForms A B C u j = regularizedGaussHypergeometric A B C u := by
  fin_cases j
  · rfl
  · exact (regularizedGaussHypergeometric_pfaff A B C hu).symm
  · change (1 - u) ^ (-B) *
        regularizedGaussHypergeometric (C - A) B C (u / (u - 1)) = _
    rw [regularizedGaussHypergeometric_symm (C - A) B C (div_sub_one_mem_cutPlane hu)]
    rw [← regularizedGaussHypergeometric_pfaff B A C hu]
    exact regularizedGaussHypergeometric_symm B A C hu
  · exact (regularizedGaussHypergeometric_euler A B C hu).symm

/-- The four members of each literal source seed are equal, with the same chosen
continuation. Rao–Lakshminarayanan table 3.1. -/
theorem expression_eq_first (a b c : ℂ) (i : Fin 6) (j : Fin 4) {z : ℂ}
    (hz : z ∈ domain i) : expression a b c i j z = expression a b c i 0 z := by
  unfold expression
  dsimp only
  rw [fourForms_eq_first _ _ _ j hz.2.2.1, fourForms_eq_first _ _ _ 0 hz.2.2.1]

/-- There are exactly twenty-four specified expressions, regardless of coincidences or
vanishing at exceptional parameters. Rao–Lakshminarayanan table 3.1. -/
theorem card_indices : Fintype.card (Fin 6 × Fin 4) = 24 := by decide

/-- The permutation of singular points corresponding to each of the six Kummer seeds. -/
private def seedPermutation : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 2]

/-- The exponent choice alternates between the two seeds at each singularity. -/
private def seedExponent : Fin 6 → Bool := ![false, true, false, true, false, true]

/-- The permuted coordinate equals the corresponding seed argument. -/
private theorem coordinate_seedPermutation (i : Fin 6) (z : ℂ) :
    KummerPermutations.coordinate (seedPermutation i) z = argument i z := by
  fin_cases i <;>
    simp [seedPermutation, KummerPermutations.coordinate, argument, Equiv.swap_apply_def]

/-- The permutation and exponent choice give the seed parameters. -/
private theorem parameters_seedPermutation (a b c : ℂ) (i : Fin 6) :
    let p := parameters a b c i
    let P := KummerPermutations.parameters a b c (seedPermutation i) (seedExponent i) false
    p.2.2 = P.2.2 ∧ ((p.1 = P.1 ∧ p.2.1 = P.2.1) ∨ (p.1 = P.2.1 ∧ p.2.1 = P.1)) := by
  fin_cases i <;> simp [parameters, KummerPermutations.parameters, KummerPermutations.exponents,
    seedPermutation, seedExponent, Equiv.swap_apply_def, KummerPermutations.selectedExponent]
  all_goals ring_nf
  all_goals simp

/-- The open upper or lower half-plane selected by the Boolean flag. -/
private def halfPlane (upper : Bool) : Set ℂ :=
  {z | if upper then 0 < z.im else z.im < 0}

/-- A point in either open half-plane has nonzero imaginary part. -/
private theorem im_ne_zero_of_mem_halfPlane {upper : Bool} {z : ℂ} (hz : z ∈ halfPlane upper) :
    z.im ≠ 0 := by
  cases upper
  · exact (show z.im < 0 from hz).ne
  · exact (show 0 < z.im from hz).ne'

/-- Both choices of half-plane give open sets. -/
private theorem isOpen_halfPlane (upper : Bool) : IsOpen (halfPlane upper) := by
  cases upper
  · exact isOpen_lt Complex.continuous_im continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_im

/-- The phase `exp(±iπa)` for the two determinations at infinity. -/
private def infinityPhase (upper : Bool) (a : ℂ) : ℂ :=
  cexp ((if upper then 1 else -1) * (Real.pi : ℂ) * I * a)

/-- Express the principal power of the negative argument through the reciprocal and its phase. -/
private theorem neg_cpow_eq_phase_mul {upper : Bool} {z : ℂ} (hz : z ∈ halfPlane upper) (a : ℂ) :
    (-z) ^ (-a) = infinityPhase upper a * (1 / z) ^ a := by
  have him := im_ne_zero_of_mem_halfPlane hz
  have hslit : z ∈ slitPlane := Or.inr him
  have hzero := slitPlane_ne_zero hslit
  have hlog : log (-z) = log z - (if upper then (1 : ℂ) else -1) * (Real.pi : ℂ) * I := by
    cases upper
    · have h : z.im < 0 := hz
      apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]
    · have h : 0 < z.im := hz
      apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hzero), one_div,
    cpow_def_of_ne_zero (inv_ne_zero hzero), log_inv _ (slitPlane_arg_ne_pi hslit), hlog,
    infinityPhase, ← exp_add]
  congr 1
  ring

/-- The phase correction for seeds based at infinity, equal to one for the other seeds. -/
private def seedPhase (a b c : ℂ) (i : Fin 6) (upper : Bool) : ℂ :=
  if 4 ≤ i.val then infinityPhase upper (parameters a b c i).1 else 1

/-- The phase correction is nonzero for every seed. -/
private theorem seedPhase_ne_zero (a b c : ℂ) (i : Fin 6) (upper : Bool) :
    seedPhase a b c i upper ≠ 0 := by
  unfold seedPhase
  split_ifs
  · exact exp_ne_zero _
  · exact one_ne_zero

/-- Separate the half-plane phase from the transformed Kummer prefactor. -/
private theorem prefactor_eq_seedPhase_mul (a b c : ℂ) (i : Fin 6) {upper : Bool} {z : ℂ}
    (hz : z ∈ halfPlane upper) :
    prefactor a b c z i = seedPhase a b c i upper *
      KummerPermutations.gauge a b c (seedPermutation i) (seedExponent i) false z := by
  fin_cases i <;> simp [prefactor, seedPhase, parameters, KummerPermutations.gauge, seedPermutation,
    seedExponent, KummerPermutations.exponents, KummerPermutations.coordinate, Equiv.swap_apply_def,
    KummerPermutations.selectedExponent, neg_cpow_eq_phase_mul hz]

/-- The seed transformations take nonreal points to nonreal points. -/
private theorem argument_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (i : Fin 6) :
    (argument i z).im ≠ 0 := by
  have h : z ≠ 0 := slitPlane_ne_zero (Or.inr hz)
  unfold argument
  split_ifs
  · exact hz
  · simpa only [sub_im, one_im, zero_sub, neg_ne_zero] using hz
  · rw [one_div, inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) (by simpa only [Ne, normSq_eq_zero] using h)

/-- Every nonreal point lies in the domain of each seed. -/
private theorem mem_domain_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (i : Fin 6) :
    z ∈ domain i := by
  refine ⟨slitPlane_ne_zero (Or.inr hz), ?_, Or.inr ?_, fun _ => Or.inr hz,
    fun _ => Or.inr ?_, fun _ => Or.inr ?_⟩
  · exact fun he => hz (he ▸ one_im)
  · simpa only [sub_im, one_im, zero_sub, neg_ne_zero] using argument_im_ne_zero hz i
  · simpa only [sub_im, one_im, zero_sub, neg_ne_zero] using hz
  · simpa only [neg_im, neg_ne_zero] using hz

/-- The seed argument is analytic on its domain. -/
private theorem analyticAt_argument (i : Fin 6) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (argument i) z := by
  unfold argument
  by_cases h : i.val < 2
  · simp only [ite_eq_left h]
    exact analyticAt_id
  · by_cases h' : i.val < 4
    · simp only [ite_eq_right h, ite_eq_left h']
      exact analyticAt_const.sub analyticAt_id
    · simp only [ite_eq_right h, ite_eq_right h']
      exact analyticAt_const.div analyticAt_id hz

/-- The common conditions on a seed argument define an open domain. -/
private theorem isOpen_domain (i : Fin 6) : IsOpen (domain i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have harg := (analyticAt_argument i hz.1).continuousAt.tendsto.eventually
    (isOpen_cutPlane.mem_nhds hz.2.2.1)
  have h₀ : ∀ᶠ u in 𝓝 z, i = 1 → u ∈ slitPlane := by
    by_cases h : i = 1
    · have h' : ∀ᶠ u in 𝓝 z, u ∈ slitPlane := isOpen_slitPlane.mem_nhds (hz.2.2.2.1 h)
      exact h'.mono fun _ hw _ => hw
    · simp [h]
  have h₁ : ∀ᶠ u in 𝓝 z, i = 3 → 1 - u ∈ slitPlane := by
    by_cases h : i = 3
    · have h' : ∀ᶠ u in 𝓝 z, 1 - u ∈ slitPlane :=
        (isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds
          (hz.2.2.2.2.1 h)
      exact h'.mono fun _ hw _ => hw
    · simp [h]
  have hinf : ∀ᶠ u in 𝓝 z, 4 ≤ i.val → -u ∈ slitPlane := by
    by_cases h : 4 ≤ i.val
    · have h' : ∀ᶠ u in 𝓝 z, -u ∈ slitPlane :=
        (isOpen_slitPlane.preimage continuous_neg).mem_nhds (hz.2.2.2.2.2 h)
      exact h'.mono fun _ hw _ => hw
    · simp [h]
  filter_upwards [eventually_ne_nhds hz.1, eventually_ne_nhds hz.2.1, harg, h₀, h₁, hinf]
    with u hu₀ hu₁ hu hc₀ hc₁ hcInf
  exact ⟨hu₀, hu₁, hu, hc₀, hc₁, hcInf⟩

/-- The seed prefactor is analytic on the branch domain. -/
private theorem analyticAt_prefactor (a b c : ℂ) (i : Fin 6) {z : ℂ} (hz : z ∈ domain i) :
    AnalyticAt ℂ (fun u => prefactor a b c u i) z := by
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_id.cpow analyticAt_const (hz.2.2.2.1 rfl)
  · exact analyticAt_const
  · exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hz.2.2.2.2.1 rfl)
  · exact analyticAt_id.neg.cpow analyticAt_const (hz.2.2.2.2.2 (by decide))
  · exact analyticAt_id.neg.cpow analyticAt_const (hz.2.2.2.2.2 (by decide))


/-- Identify the indexed expression with the corresponding regularized seed and Gamma factors. -/
private theorem expression_eq_seed_representation (a b c : ℂ) (i : Fin 6) (j : Fin 4)
    {upper : Bool} {z : ℂ} (hz : z ∈ halfPlane upper) :
    expression a b c i j z =
      (Gamma (parameters a b c i).2.2 * seedPhase a b c i upper) *
        KummerPermutations.solution a b c (seedPermutation i) (seedExponent i) false z := by
  have hd := mem_domain_of_im_ne_zero (im_ne_zero_of_mem_halfPlane hz) i
  rw [expression_eq_first a b c i j hd]
  let p := parameters a b c i
  let P := KummerPermutations.parameters a b c (seedPermutation i) (seedExponent i) false
  let w := argument i z
  have hc : w ∈ cutPlane := hd.2.2.1
  obtain ⟨hC, hAB⟩ := parameters_seedPermutation a b c i
  have hC' : p.2.2 = P.2.2 := hC
  have hPQ : regularizedGaussHypergeometric p.1 p.2.1 p.2.2 w =
      regularizedGaussHypergeometric P.1 P.2.1 P.2.2 w := by
    change (p.1 = P.1 ∧ p.2.1 = P.2.1) ∨ (p.1 = P.2.1 ∧ p.2.1 = P.1) at hAB
    rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hC', hA, hB]
    · rw [hC', hA, hB]
      exact regularizedGaussHypergeometric_symm _ _ _ hc
  change prefactor a b c z i * Gamma p.2.2 * regularizedGaussHypergeometric p.1 p.2.1 p.2.2 w =
    (Gamma p.2.2 * seedPhase a b c i upper) *
      (KummerPermutations.gauge a b c (seedPermutation i) (seedExponent i) false z *
        regularizedGaussHypergeometric P.1 P.2.1 P.2.2
          (KummerPermutations.coordinate (seedPermutation i) z))
  rw [prefactor_eq_seedPhase_mul a b c i hz, hPQ, coordinate_seedPermutation]
  dsimp only [w]
  ring

/-- The indexed Kummer expression is analytic on the seed domain. -/
private theorem analyticOnNhd_expression (a b c : ℂ) (i : Fin 6) (j : Fin 4) :
    AnalyticOnNhd ℂ (expression a b c i j) (domain i) := by
  intro z hz
  let p := parameters a b c i
  have hF : AnalyticAt ℂ (expression a b c i 0) z := by
    change AnalyticAt ℂ (fun u => prefactor a b c u i * Gamma p.2.2 *
      regularizedGaussHypergeometric p.1 p.2.1 p.2.2 (argument i u)) z
    exact ((analyticAt_prefactor a b c i hz).mul analyticAt_const).mul
      ((analyticOnNhd_regularizedGaussHypergeometric p.1 p.2.1 p.2.2 _ hz.2.2.1).comp
        (analyticAt_argument i hz.1))
  refine hF.congr ?_
  filter_upwards [(isOpen_domain i).mem_nhds hz] with u hu
  exact (expression_eq_first a b c i j hu).symm

/-- At a nonreal point the Kummer expression solves the Gauss equation. -/
private theorem gaussOperator_expression_of_im_ne_zero (a b c : ℂ) (i : Fin 6) (j : Fin 4)
    {z : ℂ} (hz : z.im ≠ 0) :
    gaussOperator a b c (expression a b c i j) z = 0 := by
  obtain ⟨upper, hu⟩ : ∃ upper : Bool, z ∈ halfPlane upper := by
    rcases lt_or_gt_of_ne hz with hm | hp
    · exact ⟨false, hm⟩
    · exact ⟨true, hp⟩
  let F := KummerPermutations.solution a b c (seedPermutation i) (seedExponent i) false
  let d := Gamma (parameters a b c i).2.2 * seedPhase a b c i upper
  have he : expression a b c i j =ᶠ[𝓝 z] fun u => d * F u := by
    filter_upwards [(isOpen_halfPlane upper).mem_nhds hu] with u h
    exact expression_eq_seed_representation a b c i j h
  have hd := mem_domain_of_im_ne_zero hz i
  have harg := argument_im_ne_zero hz i
  have harg₀ : KummerPermutations.coordinate (seedPermutation i) z ∈ slitPlane := by
    rw [coordinate_seedPermutation]
    exact Or.inr harg
  have harg₁ : 1 - KummerPermutations.coordinate (seedPermutation i) z ∈ slitPlane := by
    rw [coordinate_seedPermutation]
    exact hd.2.2.1
  have h := KummerPermutations.gaussOperator_solution a b c (seedPermutation i)
    (seedExponent i) false hd.1 hd.2.1 harg₀ harg₁
  rw [gaussOperator_congr he]
  suffices hh : gaussOperator a b c (fun u => d * F u) z = d * gaussOperator a b c F z by
    rw [hh, show gaussOperator a b c F z = 0 from h, mul_zero]
  unfold gaussOperator
  rw [iteratedDeriv_const_mul_field d F, deriv_const_mul_field]
  ring

/-- Every literal seed form is an analytic solution of the original complex Gauss
ODE on its actual branch domain, including the negative-axis infinity germs.
The totalized expression also satisfies the equation at exceptional lower parameters.
Rao–Lakshminarayanan table 3.1, (3.12)–(3.13). -/
theorem analyticOnNhd_and_gaussOperator_expression (a b c : ℂ) (i : Fin 6) (j : Fin 4) :
    AnalyticOnNhd ℂ (expression a b c i j) (domain i) ∧
      ∀ z ∈ domain i, gaussOperator a b c (expression a b c i j) z = 0 := by
  refine ⟨analyticOnNhd_expression a b c i j, ?_⟩
  intro z hz
  by_cases h : z.im = 0
  swap
  · exact gaussOperator_expression_of_im_ne_zero a b c i j h
  let F := expression a b c i j
  have ha := analyticOnNhd_expression a b c i j z hz
  have hd : AnalyticAt ℂ (deriv F) z := ha.deriv
  have hdd : AnalyticAt ℂ (iteratedDeriv 2 F) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact ha.deriv.deriv
  have hG : AnalyticAt ℂ (gaussOperator a b c F) z := by
    unfold gaussOperator
    fun_prop
  let μ (t : ℝ) : ℂ := z + (t : ℂ) * I
  have hμ : Tendsto μ (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous μ := continuous_const.add (continuous_ofReal.mul continuous_const)
    have ht : Tendsto μ (𝓝 0) (𝓝 (μ 0)) := hc.continuousAt.tendsto
    have he : μ 0 = z := by simp [μ]
    rw [he] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  change gaussOperator a b c F z = 0
  refine tendsto_nhds_unique (hG.continuousAt.tendsto.comp hμ) ?_
  refine (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have him : (μ t).im ≠ 0 := by
    simpa [μ, mul_im, h] using ht'.ne'
  exact (gaussOperator_expression_of_im_ne_zero a b c i j him).symm

/-- On either half-plane the literal source normalization agrees with one expression of
the permutation algorithm up to a nonzero constant phase and Gamma normalization.
The factor is constant on the whole half-plane, not chosen separately at each point.
Rao–Lakshminarayanan table 3.1, (3.12)–(3.13). -/
theorem expression_eq_const_mul_permutation_solution (a b c : ℂ) (i : Fin 6) (j : Fin 4)
    (hC : ∀ n : ℕ, (parameters a b c i).2.2 ≠ -(n : ℂ)) (upper : Bool) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ first second : Bool, ∃ d : ℂ, d ≠ 0 ∧
      ∀ z : ℂ, (if upper then 0 < z.im else z.im < 0) →
        expression a b c i j z = d * KummerPermutations.solution a b c σ first second z := by
  refine ⟨seedPermutation i, seedExponent i, false,
    Gamma (parameters a b c i).2.2 * seedPhase a b c i upper,
    mul_ne_zero (Gamma_ne_zero hC) (seedPhase_ne_zero a b c i upper), ?_⟩
  exact fun z hz => expression_eq_seed_representation a b c i j hz

end DLMF.Hypergeometric.KummerSeedForms
