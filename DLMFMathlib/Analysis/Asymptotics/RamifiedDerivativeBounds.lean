/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Asymptotics.CoefficientLimits
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.ExtendFrom
import TauCeti.Topology.Separation.InvFunOn
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Derivative bounds under a change of phase

Big-O estimates by endpoint powers propagate through products, reciprocals
and differentiation. An increasing phase whose leading term is a positive power
of the endpoint distance changes the exponent by dividing by the phase exponent.
This gives derivative bounds for the amplitude in stationary-phase coordinates.
-/

public noncomputable section

open Set Filter Function Finset
open scoped Topology Real ContDiff

namespace Asymptotics

/-- Power bounds for all derivatives with one exponent lost per differentiation. -/
@[expose] def HasRpowDerivativeBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a c : ℝ) : Prop :=
  ∀ j : ℕ, iteratedDeriv j f =O[𝓝[>] a] fun t => (t - a) ^ (c - j)

/-- Differentiating loses one power in each derivative estimate. -/
theorem HasRpowDerivativeBounds.deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a c : ℝ} (h : HasRpowDerivativeBounds f a c) :
    HasRpowDerivativeBounds (deriv f) a (c - 1) := by
  intro j
  rw [← iteratedDeriv_succ']
  refine (h (j + 1)).congr' EventuallyEq.rfl (Eventually.of_forall fun t => ?_)
  push_cast
  congr 1
  ring

/-- Multiplication of two power bounds adds their exponents. -/
private lemma isBigO_rpow_mul_at_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {a c d : ℝ}
    (hf : f =O[𝓝[>] a] fun t => (t - a) ^ c)
    (hg : g =O[𝓝[>] a] fun t => (t - a) ^ d) :
    (fun t => f t • g t) =O[𝓝[>] a] fun t => (t - a) ^ (c + d) := by
  obtain ⟨A, hApos, hA⟩ := hf.exists_pos
  obtain ⟨B, _, hB⟩ := hg.exists_pos
  refine IsBigO.of_bound (A * B) ?_
  filter_upwards [hA.bound, hB.bound, self_mem_nhdsWithin] with t ht ht' hta
  have hp := sub_pos.mpr (show a < t from hta)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at ht ht' ⊢
  rw [norm_smul, Real.rpow_add hp]
  exact (mul_le_mul ht ht' (norm_nonneg _)
    (mul_nonneg hApos.le (Real.rpow_nonneg hp.le _))).trans_eq (by ring)

/-- The bounds for a pointwise scalar product follow from Leibniz's rule. -/
theorem HasRpowDerivativeBounds.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {a b c d : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Ioo a b)) (hg : ContDiffOn ℝ ∞ g (Ioo a b))
    (hf' : HasRpowDerivativeBounds f a c) (hg' : HasRpowDerivativeBounds g a d) :
    HasRpowDerivativeBounds (f • g) a (c + d) := by
  intro j
  have hterm (i : ℕ) (hi : i ∈ range (j + 1)) :
      (fun t => j.choose i • (iteratedDeriv i f t • iteratedDeriv (j - i) g t)) =O[𝓝[>] a]
       fun t => (t - a) ^ (c + d - j) := by
    have H := isBigO_rpow_mul_at_nhdsGT (hf' i) (hg' (j - i))
    have hj : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    refine (H.const_smul_left (j.choose i : ℝ)).congr'
      (Eventually.of_forall fun t => Nat.cast_smul_eq_nsmul ℝ _ _)
      (Eventually.of_forall fun t => ?_)
    rw [Nat.cast_sub hj]
    ring_nf
  refine (IsBigO.fun_sum hterm).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  symm
  simpa only [iteratedDerivWithin_univ] using
    (iteratedDerivWithin_smul (s := (univ : Set ℝ)) (x := t) (n := j)
      (mem_univ t) uniqueDiffOn_univ
      (((hf.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (by simp)).contDiffWithinAt)
      (((hg.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (by simp)).contDiffWithinAt))

/-- A reciprocal power bound gives corresponding bounds for every derivative. -/
theorem HasRpowDerivativeBounds.inv {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Ioo a b)) (hfn : ∀ t ∈ Ioo a b, f t ≠ 0)
    (hf' : HasRpowDerivativeBounds f a c)
    (hinv : (fun t => (f t)⁻¹) =O[𝓝[>] a] fun t => (t - a) ^ (-c)) :
    HasRpowDerivativeBounds (fun t => (f t)⁻¹) a (-c) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj
    · simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hinv
    let g : ℝ → ℝ := fun t => (f t)⁻¹
    have hg : ContDiffOn ℝ ∞ g (Ioo a b) := hf.inv hfn
    have hterm (i : ℕ) (hi : i ∈ Finset.Ico 1 (j + 1)) :
        (fun t => j.choose i * iteratedDeriv i f t * iteratedDeriv (j - i) g t) =O[𝓝[>] a]
          fun t => (t - a) ^ (-(j : ℝ)) := by
      have hi' := Finset.mem_Ico.mp hi
      have hij := Nat.le_of_lt_succ hi'.2
      have H := isBigO_rpow_mul_at_nhdsGT (hf' i) (ih (j - i) (by omega))
      refine (H.const_mul_left (j.choose i : ℝ)).congr'
        (Eventually.of_forall fun t => by simp only [smul_eq_mul, mul_assoc, g])
        (Eventually.of_forall fun t => ?_)
      rw [Nat.cast_sub hij]
      ring_nf
    let S : ℝ → ℝ := fun t => ∑ i ∈ Finset.Ico 1 (j + 1),
      j.choose i * iteratedDeriv i f t * iteratedDeriv (j - i) g t
    have hS : S =O[𝓝[>] a] fun t => (t - a) ^ (-(j : ℝ)) := IsBigO.fun_sum hterm
    refine (isBigO_rpow_mul_at_nhdsGT hinv hS.neg_left).congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have he : iteratedDeriv j (f * g) t = 0 := by
        have hprod : f * g =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
          exact mul_inv_cancel₀ (hfn u hu)
        rw [hprod.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hj]
      rw [iteratedDeriv_mul (g := g)
          ((hf.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (by simp))
          ((hg.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (by simp)),
        ← sum_range_add_sum_Ico _ (by omega : 1 ≤ j + 1)] at he
      simp only [Finset.range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
        iteratedDeriv_zero, Nat.sub_zero] at he
      change (f t)⁻¹ * (- S t) = iteratedDeriv j g t
      have hSt : - S t = f t * iteratedDeriv j g t := by
        dsimp only [S]
        linarith
      rw [hSt, inv_mul_cancel_left₀ (hfn t ht)]
    · exact Eventually.of_forall fun t => by simp only [sub_eq_add_neg]

/-- A constant phase offset disappears in positive derivative orders. -/
private lemma iteratedDeriv_phase_sub_const {p : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (j : ℕ) :
    iteratedDeriv (j + 1) (fun t => p t - p a) =ᶠ[𝓝[>] a] iteratedDeriv j (deriv p) := by
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [← iteratedDeriv_succ']
  have hpt := hp.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  rw [iteratedDeriv_fun_sub (hpt.of_le (by simp)) contDiffAt_const, iteratedDeriv_const]
  simp

/-- One extra power of the endpoint distance gives a little-o bound. -/
private lemma isLittleO_rpow_succ_nhdsGT (a ν : ℝ) :
    (fun t : ℝ => (t - a) ^ (ν + 1)) =o[𝓝[>] a] fun t => (t - a) ^ ν := by
  have ht : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t - a) := by fun_prop
    simpa only [sub_self] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  refine (((isLittleO_one_iff ℝ).mpr ht).mul_isBigO (isBigO_refl (fun t => (t - a) ^ ν) _)).congr'
    ?_ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_add (sub_pos.mpr ht), Real.rpow_one, mul_comm]

/-- The leading phase coefficient is the normalized endpoint limit. -/
private lemma tendsto_normalized_phase_of_expansion {p : ℝ → ℝ} {pc : ℕ → ℝ} {a mu : ℝ}
    (hpexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun s : ℕ => fun t : ℝ => (t - a) ^ ((s : ℝ) + mu)) pc (fun t => p t - p a)) :
    Tendsto (fun t => (p t - p a) / (t - a) ^ mu) (𝓝[>] a) (𝓝 (pc 0)) := by
  have hs : (fun t : ℝ => (t - a) ^ ((1 : ℝ) + mu)) =o[𝓝[>] a] fun t => (t - a) ^ mu := by
    simpa only [add_comm 1 mu] using isLittleO_rpow_succ_nhdsGT a mu
  have H := hpexp.tendsto_inv_smul_sub_sum 0
    (by simpa only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_add] using hs)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).ne')
  simpa only [Finset.range_zero, sum_empty, sub_zero, Nat.cast_zero, zero_add, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using H

/-- A leading phase power converts endpoint power estimates to phase coordinates. -/
theorem isBigO_rpow_phase_change {p : ℝ → ℝ} {pc : ℕ → ℝ} {a mu : ℝ} (hmu : 0 < mu)
    (hp0 : 0 < pc 0)
    (hpexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun s : ℕ => fun t : ℝ => (t - a) ^ ((s : ℝ) + mu)) pc (fun t => p t - p a)) (r : ℝ) :
    (fun t : ℝ => (t - a) ^ r) =O[𝓝[>] a] fun t => (p t - p a) ^ (r / mu) := by
  let G := fun t => (p t - p a) / (t - a) ^ mu
  have hG : Tendsto G (𝓝[>] a) (𝓝 (pc 0)) := tendsto_normalized_phase_of_expansion hpexp
  have hR : Tendsto (fun t => (G t) ^ (-r / mu)) (𝓝[>] a) (𝓝 ((pc 0) ^ (-r / mu))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hp0.ne')).tendsto.comp hG
  have hRbound := hR.norm.eventually_le_const
    (show ‖(pc 0) ^ (-r / mu)‖ < ‖(pc 0) ^ (-r / mu)‖ + 1 by linarith)
  refine IsBigO.of_bound (‖(pc 0) ^ (-r / mu)‖ + 1) ?_
  filter_upwards [hRbound, hG.eventually (eventually_gt_nhds hp0), self_mem_nhdsWithin]
    with t ht hGt hta
  have hta' : 0 < t - a := sub_pos.mpr hta
  have hp : 0 < p t - p a :=
    (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hta' _)).mp hGt
  have he : (G t) ^ (-r / mu) * (p t - p a) ^ (r / mu) = (t - a) ^ r := by
    dsimp only [G]
    rw [Real.div_rpow hp.le (Real.rpow_nonneg hta'.le _), ← Real.rpow_mul hta'.le,
      show mu * (-r / mu) = -r by field_simp, Real.rpow_neg hta'.le, div_inv_eq_mul,
      mul_right_comm, ← Real.rpow_add hp, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← he, norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- The first differentiated phase expansion has the first derivative of the phase
as its amplitude, because the endpoint phase value is constant. -/
theorem hasAsymptoticExpansion_deriv_of_phase {p : ℝ → ℝ} {a b mu : ℝ} {pc : ℕ → ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ ∞ p (Ioo a b))
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - (1 : ℝ)))
      (fun s => (descPochhammer ℝ 1).eval ((s : ℝ) + mu) * pc s)
      (iteratedDeriv 1 fun t => p t - p a)) :
    HasAsymptoticExpansion (𝓝[>] a) (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - 1))
      (fun s => ((s : ℝ) + mu) * pc s) (deriv p) := by
  simp only [descPochhammer_one, Polynomial.eval_X] at hexp
  exact hexp.congr' (by
    simpa only [Nat.zero_add, iteratedDeriv_zero] using iteratedDeriv_phase_sub_const hab hp 0)

/-- The inverse phase derivative has the reciprocal power bounds at all orders. -/
theorem hasRpowDerivativeBounds_inv_deriv_of_phase_expansion {p : ℝ → ℝ} {pc : ℕ → ℝ}
    {a b mu : ℝ} (hab : a < b) (hmu : 0 < mu) (hp0 : 0 < pc 0)
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (hexp : ∀ k : ℕ, HasAsymptoticExpansion (𝓝[>] a)
      (fun (s : ℕ) t => (t - a) ^ ((s : ℝ) + mu - k))
      (fun s => (descPochhammer ℝ k).eval ((s : ℝ) + mu) * pc s)
      (iteratedDeriv k fun t => p t - p a)) :
    HasRpowDerivativeBounds (fun t => (deriv p t)⁻¹) a (-(mu - 1)) := by
  have hdk : HasRpowDerivativeBounds (deriv p) a (mu - 1) := by
    intro j
    have H := (hexp (j + 1)).isBigO 0
    simp only [Finset.range_zero, sum_empty, sub_zero, Nat.cast_zero, zero_add, Nat.cast_add,
      Nat.cast_one, ← sub_sub, add_comm (j : ℝ) 1] at H
    exact H.congr' (iteratedDeriv_phase_sub_const hab hp j) EventuallyEq.rfl
  have hdexp := hasAsymptoticExpansion_deriv_of_phase hab hp (by simpa using hexp 1)
  have hs : (fun t : ℝ => (t - a) ^ ((1 : ℝ) + mu - 1)) =o[𝓝[>] a]
       fun t => (t - a) ^ (mu - 1) := by
    simpa only [add_comm (1 : ℝ) mu, add_sub_cancel_right, sub_add_cancel] using
      isLittleO_rpow_succ_nhdsGT a (mu - 1)
  have he : deriv p ~[𝓝[>] a] fun t => (t - a) ^ (mu - 1) * (mu * pc 0) := by
    simpa only [Nat.cast_zero, zero_add, smul_eq_mul] using hdexp.isEquivalent_leading
      (by simpa only [Nat.cast_one, Nat.cast_zero, zero_add] using hs)
      (by simp only [Nat.cast_zero, zero_add]; positivity)
  have hinv : (fun t => (deriv p t)⁻¹) =O[𝓝[>] a] fun t => (t - a) ^ (-(mu - 1)) := by
    refine he.inv.isBigO.trans (IsBigO.of_bound ‖(mu * pc 0)⁻¹‖ ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ‖((t - a) ^ (mu - 1) * (mu * pc 0))⁻¹‖ ≤ _
    rw [mul_inv_rev, norm_mul, Real.rpow_neg (sub_nonneg.mpr (le_of_lt ht))]
  exact HasRpowDerivativeBounds.inv hab (hp.deriv_of_isOpen isOpen_Ioo (by simp))
    (fun t ht => (hd t ht).ne') hdk hinv

/-- The nonzero leading phase power implies the phase has its prescribed left limit. -/
theorem tendsto_phase_of_expansion {p : ℝ → ℝ} {a mu : ℝ} {pc : ℕ → ℝ} (hmu : 0 < mu)
    (hexp : HasAsymptoticExpansion (𝓝[>] a)
      (fun s : ℕ => fun t : ℝ => (t - a) ^ ((s : ℝ) + mu)) pc (fun t => p t - p a)) :
    Tendsto p (𝓝[>] a) (𝓝 (p a)) := by
  have hc : Continuous (fun t : ℝ => t - a) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t - a) (𝓝[>] a) (𝓝 0) := by
    simpa only [sub_self] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have hp0 : Tendsto (fun t : ℝ => (t - a) ^ mu) (𝓝[>] a) (𝓝 0) := by
    simpa only [Real.zero_rpow hmu.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 mu (Or.inr hmu.le)).tendsto.comp ht
  have h := (hexp.isBigO 0).trans_tendsto
    (by simpa only [Nat.cast_zero, zero_add] using hp0)
  simpa only [Finset.range_zero, sum_empty, sub_zero, sub_add_cancel, zero_add] using
    h.add_const (p a)

/-- The increasing phase with its one-sided limits extends continuously and strictly
monotonically to the closed interval. -/
private lemma exists_continuousOn_strictMonoOn_phase_extension {p : ℝ → ℝ} {a b pb : ℝ}
    (hab : a < b)
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (ha : Tendsto p (𝓝[>] a) (𝓝 (p a))) (hb : Tendsto p (𝓝[<] b) (𝓝 pb)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b) ∧
      g a = 0 ∧ g b = pb - p a ∧ EqOn g (fun t => p t - p a) (Ioo a b) := by
  let f : ℝ → ℝ := fun t => p t - p a
  let g := extendFrom (Ioo a b) f
  have hf : ContinuousOn f (Ioo a b) := hp.continuousOn.sub continuousOn_const
  have ha' : Tendsto f (𝓝[>] a) (𝓝 0) := by
    simpa only [sub_self] using ha.sub_const (p a)
  have hc : ContinuousOn g (Icc a b) := continuousOn_Icc_extendFrom_Ioo hf ha' (hb.sub_const _)
  have hga : g a = 0 := by
    refine extendFrom_eq ?_ ?_
    · rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le
    · rwa [nhdsWithin_Ioo_eq_nhdsGT hab]
  have hgb : g b = pb - p a := by
    refine extendFrom_eq ?_ ?_
    · rw [closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le
    · rw [nhdsWithin_Ioo_eq_nhdsLT hab]; exact hb.sub_const _
  have heg : EqOn g f (Ioo a b) := fun t ht => extendFrom_extends hf t ht
  have hmono : StrictMonoOn g (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    rw [interior_Icc]
    intro t ht
    have hg : g =ᶠ[𝓝 t] f := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heg hs
    rw [hg.deriv_eq]
    exact ((hp.differentiableOn (by simp)).differentiableAt
      (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.sub_const (p a) |>.deriv.symm ▸ hd t ht
  exact ⟨g, hc, hmono, hga, hgb, heg⟩

/-- A smooth increasing phase with nonzero derivative and finite endpoint limits gives an open
change of variable. Its inverse has the corresponding one-sided endpoint limits. -/
theorem exists_openPartialHomeomorph_phase_change {p : ℝ → ℝ} {a b pb : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ ∞ p (Ioo a b)) (hd : ∀ t ∈ Ioo a b, 0 < deriv p t)
    (ha : Tendsto p (𝓝[>] a) (𝓝 (p a))) (hb : Tendsto p (𝓝[<] b) (𝓝 pb)) :
    0 < pb - p a ∧ ∃ e : OpenPartialHomeomorph ℝ ℝ,
      e.source = Ioo a b ∧ e.target = Ioo 0 (pb - p a) ∧
      EqOn (⇑e) (fun t => p t - p a) (Ioo a b) ∧
      Tendsto e.symm (𝓝[>] 0) (𝓝[>] a) ∧
      Tendsto e.symm (𝓝[<] (pb - p a)) (𝓝[<] b) := by
  let V := pb - p a
  obtain ⟨g, hc, hmono, hga, hgb, heg⟩ :=
    exists_continuousOn_strictMonoOn_phase_extension hab hp hd ha hb
  change g b = V at hgb
  have hV : 0 < V := by
    rw [← hga, ← hgb]
    exact hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have himg := hc.image_Ioo_of_strictMonoOn hab.le hmono
  have himg' : g '' Icc a b = Icc 0 V := by
    rw [← hga, ← hgb]
    refine Subset.antisymm ?_ (intermediate_value_Icc hab.le hc)
    exact image_subset_iff.mpr fun t ht =>
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hab.le) ht ht.1,
        hmono.monotoneOn ht (right_mem_Icc.mpr hab.le) ht.2⟩
  rw [hga, hgb] at himg
  let ι := invFunOn g (Icc a b)
  have hιc : ContinuousOn ι (Icc 0 V) := himg' ▸ hc.continuousOn_invFunOn_image_of_isCompact
    isCompact_Icc subset_rfl hmono.injOn (by simp)
  have hιg : LeftInvOn ι g (Icc a b) := hmono.injOn.leftInvOn_invFunOn
  have hιmem (v : ℝ) (hv : v ∈ Ioo 0 V) : ι v ∈ Ioo a b := by
    obtain ⟨t, ht, rfl⟩ := himg.symm ▸ hv
    simpa only [hιg (Ioo_subset_Icc_self ht)] using ht
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := g
      invFun := ι
      source := Ioo a b
      target := Ioo 0 V
      map_source' := fun t ht => himg ▸ mem_image_of_mem _ ht
      map_target' := hιmem
      left_inv' := fun t ht => hιg (Ioo_subset_Icc_self ht)
      right_inv' := fun v hv => invFunOn_eq (show v ∈ g '' Icc a b by
        rw [himg']; exact Ioo_subset_Icc_self hv)
      continuousOn_toFun := hc.mono Ioo_subset_Icc_self
      continuousOn_invFun := hιc.mono Ioo_subset_Icc_self
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo }
  have hι0 : ι 0 = a := hga ▸ hιg (left_mem_Icc.mpr hab.le)
  have hιV : ι V = b := hgb ▸ hιg (right_mem_Icc.mpr hab.le)
  refine ⟨hV, e, rfl, rfl, heg, ?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hι0]
      exact (hιc 0 (left_mem_Icc.mpr hV.le)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hV)))
    · filter_upwards [Ioo_mem_nhdsGT hV] with v hv
      exact (hιmem v hv).1
  · apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hιV]
      exact (hιc V (right_mem_Icc.mpr hV.le)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hV)))
    · filter_upwards [Ioo_mem_nhdsLT hV] with v hv
      exact (hιmem v hv).2

end Asymptotics
