/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.EulerMaclaurin
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Euler–Maclaurin on arbitrary integer intervals

Andrews, Askey and Roy, *Special Functions*, Theorem D.2.1, pp. 617–620
(synopsis AAR-D.2.1–D.3.2). Differentiability is required only on the closed
integration interval. Within derivatives give the appropriate one-sided values
at its endpoints, without assumptions on the function outside the interval.

The unit-interval integration-by-parts lemma and finite-grid summation formula
are first proved for a continuous derivative chain with derivatives within the
closed interval. Mathlib's within-derivative calculus then supplies that chain
from `ContDiffOn`; bounded measurable periodic Bernoulli factors control the
Bochner-integral remainder in any complete real normed space.
-/

public noncomputable section

open MeasureTheory Finset Set
open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A Bernoulli integration-by-parts step needs derivatives only within its unit interval. -/
theorem intervalIntegral.integral_bernoulliFun_sub_smul_of_hasDerivWithinAt
    {g g' : ℝ → E} (a : ℝ) (p : ℕ)
    (hg : ∀ x ∈ Icc a (a + 1), HasDerivWithinAt g (g' x) (Icc a (a + 1)) x)
    (hg' : ContinuousOn g' (Icc a (a + 1))) :
    ∫ x in a..a + 1, bernoulliFun p (x - a) • g x =
      ((p : ℝ) + 1)⁻¹ • (bernoulliFun (p + 1) 1 • g (a + 1) -
        bernoulliFun (p + 1) 0 • g a -
        ∫ x in a..a + 1, bernoulliFun (p + 1) (x - a) • g' x) := by
  have hab : a ≤ a + 1 := by linarith
  have hg0 : ∀ x ∈ uIcc a (a + 1), HasDerivWithinAt g (g' x) (uIcc a (a + 1)) x := by
    simpa only [Set.uIcc_of_le hab] using hg
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (a := a) (b := a + 1)
    (fun x _ => (hasDerivAt_bernoulliFun_sub p a x).hasDerivWithinAt) hg0
    ((continuous_const.mul ((continuous_bernoulliFun p).comp
      (continuous_id.sub continuous_const))).intervalIntegrable _ _)
    ((by simpa only [Set.uIcc_of_le hab] using hg' :
      ContinuousOn g' (uIcc a (a + 1))).intervalIntegrable)
  have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
  simp only [add_sub_cancel_left, sub_self] at h
  have hmul : ∫ x in a..a + 1, (((p : ℝ) + 1) * bernoulliFun p (x - a)) • g x =
      ((p : ℝ) + 1) • ∫ x in a..a + 1, bernoulliFun p (x - a) • g x := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [smul_smul]
  rw [hmul] at h
  rw [eq_inv_smul_iff₀ hp, h]
  abel

/-- Euler–Maclaurin on one unit interval for a continuous derivative chain. -/
theorem intervalIntegral.integral_eq_sum_bernoulliFun_add_of_derivative_chain
    (a : ℝ) (p : ℕ) (F : ℕ → ℝ → E)
    (hF : ∀ j : ℕ, j ≤ p → ContinuousOn (F j) (Icc a (a + 1)))
    (hD : ∀ j : ℕ, j < p → ∀ x ∈ Icc a (a + 1),
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc a (a + 1)) x) :
    ∫ x in a..a + 1, F 0 x =
      ∑ j ∈ range p, ((-1 : ℝ) ^ j / (j + 1)!) •
        (bernoulliFun (j + 1) 1 • F j (a + 1) - bernoulliFun (j + 1) 0 • F j a) +
      ((-1 : ℝ) ^ p / p !) • ∫ x in a..a + 1, bernoulliFun p (x - a) • F p x := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hfp : ∀ j : ℕ, j ≤ p → ContinuousOn (F j) (Icc a (a + 1)) :=
      fun j hj => hF j (by omega)
    have hdp : ∀ j : ℕ, j < p → ∀ x ∈ Icc a (a + 1),
        HasDerivWithinAt (F j) (F (j + 1) x) (Icc a (a + 1)) x :=
      fun j hj => hD j (by omega)
    rw [ih hfp hdp, intervalIntegral.integral_bernoulliFun_sub_smul_of_hasDerivWithinAt
      a p (hD p (Nat.lt_succ_self p)) (hF (p + 1) le_rfl),
      sum_range_succ, smul_smul, add_assoc]
    congr 1
    have hfac : ((p + 1)! : ℝ) = ((p : ℝ) + 1) * p ! := by
      push_cast [Nat.factorial_succ]
      ring
    have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
    have hpf : (p ! : ℝ) ≠ 0 := by positivity
    rw [smul_sub, sub_eq_add_neg, ← neg_smul]
    congr 1
    · congr 1
      rw [hfac]
      field_simp
    · congr 1
      rw [hfac, pow_succ]
      field_simp

/-- Euler–Maclaurin over a finite translated integer grid for a closed-interval jet. -/
theorem sum_range_eq_integral_add_bernoulli_of_derivative_chain
    (m : ℤ) (N p : ℕ) (hp : 1 ≤ p) (F : ℕ → ℝ → E)
    (hF : ∀ j : ℕ, j ≤ p → ContinuousOn (F j) (Icc (m : ℝ) ((m : ℝ) + N)))
    (hD : ∀ j : ℕ, j < p → ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + N),
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc (m : ℝ) ((m : ℝ) + N)) x) :
    (∑ k ∈ range N, F 0 ((m : ℝ) + (k + 1 : ℕ))) =
      (∫ x in (m : ℝ)..((m : ℝ) + N), F 0 x) +
      (∑ j ∈ Finset.Icc 1 p, ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j !) •
        (F (j - 1) ((m : ℝ) + N) - F (j - 1) m)) +
      ((-1 : ℝ) ^ (p + 1) / p !) •
        ∫ x in (m : ℝ)..((m : ℝ) + N), periodicBernoulli p x • F p x := by
  let a : ℕ → ℝ := fun k => (m : ℝ) + k
  have ha (k : ℕ) : a (k + 1) = a k + 1 := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hasub {k : ℕ} (hk : k < N) : Icc (a k) (a (k + 1)) ⊆ Icc (m : ℝ) ((m : ℝ) + N) := by
    intro x hx
    have hkR : (k + 1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hk)
    dsimp only [a] at hx
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  have hint {k : ℕ} (hk : k < N) :
      ∫ x in a k..a (k + 1), F 0 x =
        ∑ j ∈ range p, ((-1 : ℝ) ^ j / (j + 1)!) •
          (bernoulliFun (j + 1) 1 • F j (a (k + 1)) -
            bernoulliFun (j + 1) 0 • F j (a k)) +
        ((-1 : ℝ) ^ p / p !) •
          ∫ x in a k..a (k + 1), periodicBernoulli p x • F p x := by
    have hs : Icc (a k) (a k + 1) ⊆ Icc (m : ℝ) ((m : ℝ) + N) := by
      rw [← ha k]
      exact hasub hk
    have H := intervalIntegral.integral_eq_sum_bernoulliFun_add_of_derivative_chain
      (a k) p F (fun j hj => (hF j hj).mono hs)
      (fun j hj x hx => (hD j hj x (hs hx)).mono hs)
    rw [← ha k] at H
    rw [H]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (a (k + 1))] with x hx hxI
    rw [uIoc_of_le (by rw [ha]; linarith)] at hxI
    have hmk : ((m + (k : ℤ) : ℤ) : ℝ) = a k := by simp [a]
    have hxco : x ∈ Ico ((m + (k : ℤ) : ℤ) : ℝ) (((m + (k : ℤ) : ℤ) : ℝ) + 1) := by
      rw [hmk, ← ha k]
      exact ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩
    rw [periodicBernoulli_eq_of_mem_Ico hxco, hmk]
  have hFint {k : ℕ} (hk : k < N) : IntervalIntegrable (F 0) volume (a k) (a (k + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by rw [ha]; linarith)]
    exact (hF 0 (by omega)).mono (hasub hk)
  have hRint {k : ℕ} (hk : k < N) :
      IntervalIntegrable (fun x => periodicBernoulli p x • F p x) volume (a k) (a (k + 1)) := by
    have hfp : IntervalIntegrable (F p) volume (a k) (a (k + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by rw [ha]; linarith)]
      exact (hF p le_rfl).mono (hasub hk)
    obtain ⟨M, hM⟩ := exists_norm_periodicBernoulli_le p
    exact ⟨hfp.1.bdd_smul M (measurable_periodicBernoulli p).aestronglyMeasurable
        (ae_of_all _ hM),
      hfp.2.bdd_smul M (measurable_periodicBernoulli p).aestronglyMeasurable
        (ae_of_all _ hM)⟩
  have hsplit_f := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := F 0) (a := a) (n := N) fun k hk => hFint hk
  have hsplit_R := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x => periodicBernoulli p x • F p x) (a := a) (n := N) fun k hk => hRint hk
  let T := fun j k : ℕ => ((-1 : ℝ) ^ j / (j + 1)!) •
    (bernoulliFun (j + 1) 1 • F j (a (k + 1)) - bernoulliFun (j + 1) 0 • F j (a k))
  let U := fun j : ℕ => ((-1 : ℝ) ^ (j + 1) * (bernoulli (j + 1) : ℝ) / (j + 1)!) •
    (F j (a N) - F j (a 0))
  let S := ∑ k ∈ range N, F 0 (a (k + 1))
  have hmain : ∫ x in a 0..a N, F 0 x =
      (∑ j ∈ range p, ∑ k ∈ range N, T j k) +
        ((-1 : ℝ) ^ p / p !) • ∫ x in a 0..a N, periodicBernoulli p x • F p x := by
    rw [← hsplit_f, ← hsplit_R, sum_congr rfl (fun k hk => hint (Finset.mem_range.mp hk)),
      sum_add_distrib, ← smul_sum, sum_comm]
  have hT (j : ℕ) : ∑ k ∈ range N, T j k = (if j = 0 then S else 0) - U j := by
    by_cases hj : j = 0
    · subst j
      have hpt (k : ℕ) : T 0 k = F 0 (a (k + 1)) -
          (2 : ℝ)⁻¹ • (F 0 (a (k + 1)) - F 0 (a k)) := by
        dsimp only [T]
        simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one,
          one_smul, bernoulliFun_one]
        module
      simp_rw [hpt]
      rw [sum_sub_distrib, ← smul_sum, sum_range_sub (fun k => F 0 (a k)) N]
      simp only [ite_true]
      dsimp only [S, U]
      norm_num only [zero_add, pow_one, bernoulli_one, Nat.factorial_one, Nat.cast_one, div_one]
    · have hj1 : j + 1 ≠ 1 := by omega
      have hpt (k : ℕ) : T j k =
          ((-1 : ℝ) ^ j * (bernoulli (j + 1) : ℝ) / (j + 1)!) •
            (F j (a (k + 1)) - F j (a k)) := by
        simp only [T, bernoulliFun_endpoints_eq_of_ne_one hj1, bernoulliFun_eval_zero,
          ← smul_sub, smul_smul]
        congr 1
        ring
      simp_rw [hpt]
      rw [← smul_sum, sum_range_sub (fun k => F j (a k)) N, ite_eq_right hj]
      dsimp only [U]
      rw [pow_succ]
      module
  have hsumT : (∑ j ∈ range p, ∑ k ∈ range N, T j k) = S - ∑ j ∈ range p, U j := by
    simp_rw [hT]
    rw [sum_sub_distrib]
    have hp0 : 0 < p := by omega
    simp only [sum_ite_eq', Finset.mem_range, hp0, ite_true]
  have hU : (∑ j ∈ Finset.Icc 1 p, ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j !) •
      (F (j - 1) ((m : ℝ) + N) - F (j - 1) m)) = ∑ j ∈ range p, U j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    apply sum_congr rfl
    intro j _
    simp [U, a, Nat.add_comm]
  have hsign : (-1 : ℝ) ^ (p + 1) / p ! = -((-1 : ℝ) ^ p / p !) := by
    rw [pow_succ]
    ring
  rw [hsumT] at hmain
  rw [hU, hsign, neg_smul]
  have hs : S = ∑ k ∈ range N, F 0 ((m : ℝ) + (k + 1 : ℕ)) := rfl
  have hstart : a 0 = (m : ℝ) := by simp [a]
  have hend : a N = (m : ℝ) + N := rfl
  rw [hstart, hend] at hmain
  rw [← hs, hmain]
  abel

/-- At an odd truncation, only the first and the even Bernoulli terms survive. -/
theorem sum_bernoulli_boundary_odd_eq {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ} (hm : 1 ≤ m) (d : ℕ → V) :
    (∑ j ∈ Finset.Icc 1 (2 * m - 1),
      ((-1 : 𝕜) ^ j * (bernoulli j : 𝕜) / j !) • d (j - 1)) =
      (2 : 𝕜)⁻¹ • d 0 + ∑ j ∈ Finset.Ico 1 m,
        ((bernoulli (2 * j) : 𝕜) / (2 * j)!) • d (2 * j - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : -((-1 / 2 : 𝕜) • d 0) = (2 : 𝕜)⁻¹ • d 0 := by module
    simpa [bernoulli_one] using he
  | succ m hm ih =>
    have hcut : 2 * (m + 1) - 1 = (2 * m - 1 + 1) + 1 := by omega
    have hcut2 : 2 * m - 1 + 1 = 2 * m := by omega
    have hb : bernoulli (2 * m + 1) = 0 :=
      bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
    rw [hcut, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm, hcut2, hb]
    simp only [Rat.cast_zero, mul_zero, zero_div, add_zero, pow_mul,
      neg_one_sq, one_pow, one_mul, zero_smul]
    module

/-- Euler–Maclaurin summation over the integer interval `(m,n]`, with the exact
periodic-Bernoulli remainder. Andrews–Askey–Roy, *Special Functions*,
Theorem D.2.1, pp. 617–620 (synopsis AAR-D.2.1–D.3.2). The convention is `B₁=-1/2`. -/
theorem sum_Ioc_eq_integral_add_bernoulli {m n : ℤ} (hmn : m < n)
    {s : ℕ} (hs : 1 ≤ s) {f : ℝ → E}
    (hf : ContDiffOn ℝ s f (Set.Icc (m : ℝ) (n : ℝ))) :
    let I := Set.Icc (m : ℝ) (n : ℝ)
    (∑ k ∈ Ioc m n, f k) = (∫ t : ℝ in (m : ℝ)..(n : ℝ), f t) +
      (∑ j ∈ Icc 1 s, ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j.factorial) •
        (iteratedDerivWithin (j - 1) f I n - iteratedDerivWithin (j - 1) f I m)) +
      ((-1 : ℝ) ^ (s + 1) / s.factorial) •
        ∫ t : ℝ in (m : ℝ)..(n : ℝ),
          periodicBernoulli s t • iteratedDerivWithin s f I t := by
  dsimp only
  let N := (n - m).toNat
  let F := fun j : ℕ => iteratedDerivWithin j f (Icc (m : ℝ) (n : ℝ))
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hNint : (N : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmn.le)
  have hNreal : (m : ℝ) + (N : ℝ) = n := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hNint
    push_cast at h
    linarith
  have hF : ∀ j : ℕ, j ≤ s → ContinuousOn (F j) (Icc (m : ℝ) ((m : ℝ) + N)) := by
    intro j hj
    rw [hNreal]
    exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hmnR)
  have hD : ∀ j : ℕ, j < s → ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + N),
      HasDerivWithinAt (F j) (F (j + 1) x) (Icc (m : ℝ) ((m : ℝ) + N)) x := by
    intro j hj x hx
    rw [hNreal] at hx ⊢
    have hd := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
      (uniqueDiffOn_Icc hmnR) x hx).hasDerivWithinAt
    simpa only [F, iteratedDerivWithin_succ] using hd
  have H := sum_range_eq_integral_add_bernoulli_of_derivative_chain m N s hs F hF hD
  rw [hNreal] at H
  have hsum : (∑ k ∈ Finset.Ioc m n, f (k : ℝ)) =
      ∑ k ∈ range N, F 0 ((m : ℝ) + (k + 1 : ℕ)) := by
    rw [Int.Ioc_eq_finset_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      F, iteratedDerivWithin_zero]
    push_cast
    congr 1
    ring
  rw [hsum]
  simpa only [F, iteratedDerivWithin_zero] using H

/-- The Euler–Maclaurin remainder is bounded by the periodic Bernoulli supremum times
the `L¹` norm of the highest derivative, divided by `s!`. Andrews–Askey–Roy,
*Special Functions*, Theorem D.2.1, pp. 617–620
(synopsis AAR-D.2.1–D.3.2). The periodic function is bounded, so its real supremum
is the ordinary finite supremum. -/
theorem norm_sum_Ioc_sub_integral_sub_bernoulli_le {m n : ℤ} (hmn : m < n)
    {s : ℕ} (hs : 1 ≤ s) {f : ℝ → E}
    (hf : ContDiffOn ℝ s f (Set.Icc (m : ℝ) (n : ℝ))) :
    let I := Set.Icc (m : ℝ) (n : ℝ)
    ‖(∑ k ∈ Ioc m n, f k) - (∫ t : ℝ in (m : ℝ)..(n : ℝ), f t) -
      ∑ j ∈ Icc 1 s, ((-1 : ℝ) ^ j * (bernoulli j : ℝ) / j.factorial) •
        (iteratedDerivWithin (j - 1) f I n - iteratedDerivWithin (j - 1) f I m)‖ ≤
      sSup (Set.range fun t : ℝ => |periodicBernoulli s t|) / s.factorial *
        ∫ t : ℝ in (m : ℝ)..(n : ℝ), ‖iteratedDerivWithin s f I t‖ := by
  let I := Set.Icc (m : ℝ) (n : ℝ)
  let g := iteratedDerivWithin s f I
  let M := sSup (Set.range fun t : ℝ => |periodicBernoulli s t|)
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hg : IntervalIntegrable g volume (m : ℝ) n :=
    (hf.continuousOn_iteratedDerivWithin le_rfl
      (uniqueDiffOn_Icc hmn')).intervalIntegrable_of_Icc hmn'.le
  obtain ⟨C, hC⟩ := exists_norm_periodicBernoulli_le s
  have hbdd : BddAbove (Set.range fun t : ℝ => |periodicBernoulli s t|) :=
    ⟨C, by rintro _ ⟨t, rfl⟩; simpa only [Real.norm_eq_abs] using hC t⟩
  have hbound (t : ℝ) : |periodicBernoulli s t| ≤ M :=
    le_csSup hbdd ⟨t, rfl⟩
  have hint : IntervalIntegrable (fun t => periodicBernoulli s t • g t) volume (m : ℝ) n :=
    ⟨hg.1.bdd_smul M (measurable_periodicBernoulli s).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hbound t),
     hg.2.bdd_smul M (measurable_periodicBernoulli s).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hbound t)⟩
  have hid := sum_Ioc_eq_integral_add_bernoulli hmn hs hf
  dsimp only at hid ⊢
  have hcancel (A B C : E) : A + B + C - A - B = C := by abel
  rw [hid, hcancel, norm_smul, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast, one_div]
  have hnorm : ‖∫ t : ℝ in (m : ℝ)..(n : ℝ), periodicBernoulli s t • g t‖ ≤
      M * ∫ t : ℝ in (m : ℝ)..(n : ℝ), ‖g t‖ := by
    calc
      _ ≤ ∫ t : ℝ in (m : ℝ)..(n : ℝ), ‖periodicBernoulli s t • g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hmn'.le
      _ ≤ ∫ t : ℝ in (m : ℝ)..(n : ℝ), M * ‖g t‖ :=
        intervalIntegral.integral_mono hmn'.le hint.norm (hg.norm.const_mul M)
          (fun t => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _))
      _ = _ := intervalIntegral.integral_const_mul _ _
  dsimp only [g, I] at hnorm
  calc
    _ ≤ (s.factorial : ℝ)⁻¹ * (M * ∫ t : ℝ in (m : ℝ)..(n : ℝ), ‖g t‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by dsimp only [M, g, I]; ring
