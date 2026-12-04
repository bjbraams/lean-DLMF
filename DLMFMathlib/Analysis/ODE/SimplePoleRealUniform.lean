/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficients
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Real simple-pole coefficient dependence and convergent tails

Continuous order dependence gives local uniformity on compact order intervals.
Differentiated decay at either real infinity gives the finite coefficient limits
and weighted variations needed by the endpoint error theorem.
Source: Olver, *Asymptotics and Special Functions*, Chapter 12,
§5, pp. 447–448, together with the differentiated-tail criterion of Chapter 11 §7.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology Asymptotics ContDiff

namespace ODE

/-- The first derivative-series coefficient after removing the known Frobenius
power: `C_0=A_0`, `C_(s+1)=A_(s+1)+2*z*B_s'-2*nu*B_s`.
Olver, Chapter 12, §5, p. 448, by differentiation of (2.09). -/
def simplePoleDerivativeCoefficient (ν : ℂ) (A B : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => A 0
  | n + 1 => fun x => A (n + 1) x + 2 * x * deriv (B n) x - 2 * ν * B n x

/-- The defining two cases of the derivative-series coefficient. -/
theorem simplePoleDerivativeCoefficient_def (ν : ℂ) (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    simplePoleDerivativeCoefficient ν A B n x = match n with
    | 0 => A 0 x
    | s + 1 => A (s + 1) x + 2 * x * deriv (B s) x - 2 * ν * B s x := by
  cases n <;> rfl

/-- The other derivative coefficient is `2*A_s'+B_s`.
Olver, Chapter 12, §5, p. 448, by differentiation of (2.09). -/
def simplePoleDerivativeCompanion (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  2 * deriv (A n) x + B n x

/-- The defining derivative companion. -/
theorem simplePoleDerivativeCompanion_def (A B : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) :
    simplePoleDerivativeCompanion A B n x = 2 * deriv (A n) x + B n x := rfl

/-- Multiplying a polynomial-type sum by the variable shifts its coefficients. -/
theorem mul_sum_range_eq_sum_shift (ν : ℂ) (g : ℕ → ℂ) (M : ℕ) (hg : g M = 0) :
    ν * ∑ k ∈ Finset.range (M + 1), ν ^ k * g k =
      ∑ k ∈ Finset.range (M + 1), ν ^ k * (if k = 0 then 0 else g (k - 1)) := by
  conv_rhs => rw [Finset.sum_range_succ']
  conv_lhs => rw [Finset.sum_range_succ, hg, mul_zero, add_zero, Finset.mul_sum]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A finite sum is unchanged by extending its range over vanishing terms. -/
theorem sum_range_eq_of_forall_le {f : ℕ → ℂ} {m m' : ℕ} (hm : m ≤ m')
    (hf : ∀ k, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range m', f k = ∑ k ∈ Finset.range m, f k := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hm) fun k _ hk => ?_).symm
  exact hf k (by simpa using hk)

/-- Iterated derivatives of a finite linear combination of real-analytic functions on an
open set. -/
theorem iteratedDeriv_sum_mul_eq {D : Set ℝ} (hD : IsOpen D) {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ) :
    ∀ s, ∀ x ∈ D, iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, c k * f k z) x =
      ∑ k ∈ Finset.range M, c k * iteratedDeriv s (f k) x := by
  intro s
  induction s with
  | zero => intro x _; simp only [iteratedDeriv_zero]
  | succ s ih =>
    intro x hx
    have hev : iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, c k * f k z) =ᶠ[𝓝 x]
        fun y => ∑ k ∈ Finset.range M, c k * iteratedDeriv s (f k) y :=
      Filter.eventually_of_mem (hD.mem_nhds hx) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : ∀ k ∈ Finset.range M, DifferentiableAt ℝ (fun y => c k * iteratedDeriv s (f k) y) x :=
      fun k _ => by
        rw [iteratedDeriv_eq_iterate]
        exact ((((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv
          s).differentiableAt).const_mul _
    rw [deriv_fun_sum hd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_const_mul _ _, iteratedDeriv_succ]
    rw [iteratedDeriv_eq_iterate]
    exact (((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv s).differentiableAt

/-- For a real-analytic `ψ` (`ContDiffOn ℝ ω`), the coefficient construction is
continuous in the real order, jointly with the variable and with each variable
derivative. Its constants are fixed by
`A_0(0)=1,A_s(0)=0` for positive `s`. Olver, Chapter 12, §5.2, p. 448. -/
theorem exists_jointly_continuous_simplePole_coefficients {D : Set ℝ}
    (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ ω ψ D) :
    ∃ A B : ℝ → ℕ → ℝ → ℂ,
      (∀ ν : ℝ, IsSimplePoleCoefficientSequence ψ ν (A ν) (B ν) D ∧
        ∀ n, A ν n 0 = if n = 0 then 1 else 0) ∧
      ∀ n s : ℕ,
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv s (A p.1 n) p.2) (univ ×ˢ D) ∧
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv s (B p.1 n) p.2) (univ ×ˢ D) := by
  have hweighted {H : ℝ → ℂ} {α : ℝ} (hα : -1 < α)
      (hH : ContDiffOn ℝ ω H D) :
      ContDiffOn ℝ ω (MeasureTheory.weightedRayPrimitive α H) D := by
    have ha : AnalyticOnNhd ℝ H D := fun z hz =>
      (hH.contDiffAt (hD.mem_nhds hz)).analyticAt
    exact fun z hz => (MeasureTheory.analyticOnNhd_weightedRayPrimitive_real
      hα hD hstar ha z hz).contDiffAt.contDiffWithinAt
  have hderiv {a : ℝ → ℂ} (ha : ContDiffOn ℝ ω a D) :
      ContDiffOn ℝ ω (deriv a) D := ha.deriv_of_isOpen hD (by simp)
  have hdiff {a : ℝ → ℂ} (ha : ContDiffOn ℝ ω a D) {z : ℝ} (hz : z ∈ D) :
      DifferentiableAt ℝ a z :=
    ((ha z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  let sh : (ℕ → ℝ → ℂ) → ℕ → ℝ → ℂ := fun a k => if k = 0 then 0 else a (k - 1)
  have hsh {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) :
      ContDiffOn ℝ ω (sh a k) D := by
    simp only [sh]
    split_ifs
    · exact contDiffOn_const
    · exact ha _
  have hshd (a : ℕ → ℝ → ℂ) (k : ℕ) (z : ℝ) :
      deriv (sh a k) z = if k = 0 then 0 else deriv (a (k - 1)) z := by
    simp only [sh]
    split_ifs
    · exact deriv_const z 0
    · rfl
  let Bc : (ℕ → ℝ → ℂ) → ℕ → ℝ → ℂ := fun a k z => -deriv (a k) z +
    MeasureTheory.weightedRayPrimitive (-1 / 2)
      (fun w => ψ w * a k w - (1 / 2) * deriv (a k) w - deriv (sh a k) w) z
  let Tc : (ℕ → ℝ → ℂ) → ℕ → ℝ → ℂ := fun a k z => (z : ℂ) *
    MeasureTheory.weightedRayPrimitive 0 (fun w => ψ w * Bc a k w -
      (w : ℂ) * deriv (deriv (Bc a k)) w - deriv (Bc a k) w + deriv (sh (Bc a) k) w) z
  have hB {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) :
      ContDiffOn ℝ ω (Bc a k) D := by
    have hH : ContDiffOn ℝ ω (fun w => ψ w * a k w - (1 / 2) * deriv (a k) w -
        deriv (sh a k) w) D :=
      ((hψ.mul (ha k)).sub (contDiffOn_const.mul (hderiv (ha k)))).sub (hderiv (hsh ha k))
    exact (hderiv (ha k)).neg.add (hweighted (by norm_num : -1 < (-1 / 2 : ℝ)) hH)
  have hT {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) :
      ContDiffOn ℝ ω (Tc a k) D := by
    have hb := hB ha
    have hH : ContDiffOn ℝ ω (fun w => ψ w * Bc a k w -
        (w : ℂ) * deriv (deriv (Bc a k)) w - deriv (Bc a k) w + deriv (sh (Bc a) k) w) D :=
      (((hψ.mul (hb k)).sub (Complex.ofRealCLM.contDiff.contDiffOn.mul
        (hderiv (hderiv (hb k))))).sub (hderiv (hb k))).add (hderiv (hsh hb k))
    exact Complex.ofRealCLM.contDiff.contDiffOn.mul
      (hweighted (by norm_num : -1 < (0 : ℝ)) hH)
  have hBE {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) (z : ℝ) (hz : z ∈ D) :
      (z : ℂ) * deriv (deriv (a k)) z + deriv (a k) z + deriv (sh a k) z - ψ z * a k z +
        (z : ℂ) * deriv (Bc a k) z + Bc a k z / 2 = 0 := by
    let H := fun w => ψ w * a k w - (1 / 2) * deriv (a k) w - deriv (sh a k) w
    let I := MeasureTheory.weightedRayPrimitive (-1 / 2) H
    have hH : ContDiffOn ℝ ω H D :=
      ((hψ.mul (ha k)).sub (contDiffOn_const.mul (hderiv (ha k)))).sub (hderiv (hsh ha k))
    have hI := hweighted (by norm_num : -1 < (-1 / 2 : ℝ)) hH
    have hBd : deriv (Bc a k) z = -deriv (deriv (a k)) z + deriv I z :=
      ((hdiff (hderiv (ha k)) hz).hasDerivAt.neg.add (hdiff hI hz).hasDerivAt).deriv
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
    dsimp only [Bc, I, H] at he ⊢
    linear_combination he
  have hTE {a : ℕ → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ω (a k) D) (k : ℕ) (z : ℝ) (hz : z ∈ D) :
      deriv (Tc a k) z + (z : ℂ) * deriv (deriv (Bc a k)) z + deriv (Bc a k) z -
        deriv (sh (Bc a) k) z - ψ z * Bc a k z = 0 := by
    let H := fun w => ψ w * Bc a k w - (w : ℂ) * deriv (deriv (Bc a k)) w -
      deriv (Bc a k) w + deriv (sh (Bc a) k) w
    let I := MeasureTheory.weightedRayPrimitive 0 H
    have hb := hB ha
    have hH : ContDiffOn ℝ ω H D :=
      (((hψ.mul (hb k)).sub (Complex.ofRealCLM.contDiff.contDiffOn.mul
        (hderiv (hderiv (hb k))))).sub (hderiv (hb k))).add (hderiv (hsh hb k))
    have hI := hweighted (by norm_num : -1 < (0 : ℝ)) hH
    have hTd : deriv (Tc a k) z = I z + (z : ℂ) * deriv I z := by
      simpa only [Pi.mul_def, id_eq, Complex.ofReal_one, one_mul] using
        (((hasDerivAt_id z).ofReal_comp).mul (hdiff hI hz).hasDerivAt).deriv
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
  have hW0 (α : ℝ) : MeasureTheory.weightedRayPrimitive α (fun _ : ℝ => (0 : ℂ)) = 0 := by
    funext z
    simp [MeasureTheory.weightedRayPrimitive]
  have hd0 : deriv (0 : ℝ → ℂ) = 0 := funext fun z => deriv_const z (0 : ℂ)
  have hBc0 (a : ℕ → ℝ → ℂ) (k : ℕ) (h1 : a k = 0) (h2 : sh a k = 0) : Bc a k = 0 := by
    funext z
    simp only [Bc, h1, h2, hd0, Pi.zero_apply, mul_zero, sub_zero, hW0, neg_zero, add_zero]
  have hTc0 (a : ℕ → ℝ → ℂ) (k : ℕ) (h1 : Bc a k = 0) (h2 : sh (Bc a) k = 0) : Tc a k = 0 := by
    funext z
    simp only [Tc, h1, h2, hd0, Pi.zero_apply, mul_zero, sub_zero, hW0, add_zero]
  have hsh0 (a : ℕ → ℝ → ℂ) (k : ℕ) (h : 1 ≤ k → a (k - 1) = 0) : sh a k = 0 := by
    simp only [sh]
    split_ifs with hk
    · rfl
    · exact h (by omega)
  let Ac : ℕ → ℕ → ℝ → ℂ := fun n => Nat.rec (fun k (_ : ℝ) => if k = 0 then (1 : ℂ) else 0)
    (fun _ a => Tc a) n
  have hAcsucc (n : ℕ) : Ac (n + 1) = Tc (Ac n) := rfl
  have hAca : ∀ n k, ContDiffOn ℝ ω (Ac n k) D := by
    intro n
    induction n with
    | zero =>
      intro k
      show ContDiffOn ℝ ω (fun _ => if k = 0 then (1 : ℂ) else 0) D
      exact contDiffOn_const
    | succ n ih => exact hT ih
  have hV : ∀ n k, 2 * n + 1 ≤ k → Ac n k = 0 ∧ Bc (Ac n) (k + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : ∀ k, 1 ≤ k → Ac 0 k = 0 := fun k hk => by
        funext z
        show (if k = 0 then (1 : ℂ) else 0) = 0
        simp [show k ≠ 0 by omega]
      intro k hk
      exact ⟨h0 k (by omega), hBc0 _ _ (h0 (k + 1) (by omega))
        (hsh0 _ _ fun _ => h0 _ (by omega))⟩
    | succ n ih =>
      have hA : ∀ k, 2 * n + 3 ≤ k → Ac (n + 1) k = 0 := fun k hk => by
        rw [hAcsucc]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact hTc0 _ _ (ih k' (by omega)).2
          (hsh0 _ _ fun _ => by
            obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
            simpa using (ih k'' (by omega)).2)
      intro k hk
      exact ⟨hA k (by omega), hBc0 _ _ (hA (k + 1) (by omega))
        (hsh0 _ _ fun _ => hA _ (by omega))⟩
  have hBca (n : ℕ) : ∀ k, ContDiffOn ℝ ω (Bc (Ac n) k) D := hB (hAca n)
  have hsum {f : ℕ → ℝ → ℂ} (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ) :
      ContDiffOn ℝ ω (fun z => ∑ k ∈ Finset.range M, c k * f k z) D :=
    ContDiffOn.sum fun k _ => contDiffOn_const.mul (hf k)
  have hd1 {f : ℕ → ℝ → ℂ} (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ)
      {x : ℝ} (hx : x ∈ D) : deriv (fun z => ∑ k ∈ Finset.range M, c k * f k z) x =
        ∑ k ∈ Finset.range M, c k * deriv (f k) x := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_sum_mul_eq hD hf c M 1 x hx
  have hd2 {f : ℕ → ℝ → ℂ} (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (c : ℕ → ℂ) (M : ℕ)
      {x : ℝ} (hx : x ∈ D) :
      deriv (deriv (fun z => ∑ k ∈ Finset.range M, c k * f k z)) x =
        ∑ k ∈ Finset.range M, c k * deriv (deriv (f k)) x := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      iteratedDeriv_sum_mul_eq hD hf c M 2 x hx
  have hcont {f : ℕ → ℝ → ℂ} (hf : ∀ k, ContDiffOn ℝ ω (f k) D) (M s : ℕ) :
      ContinuousOn (fun p : ℝ × ℝ =>
        iteratedDeriv s (fun z => ∑ k ∈ Finset.range M, (p.1 : ℂ) ^ k * f k z) p.2)
        (univ ×ˢ D) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ =>
        ∑ k ∈ Finset.range M, (p.1 : ℂ) ^ k * iteratedDeriv s (f k) p.2) (univ ×ˢ D) := by
      refine continuousOn_finsetSum _ fun k _ => ?_
      refine ((Complex.continuous_ofReal.comp continuous_fst).pow k).continuousOn.mul ?_
      intro p hp
      have hx : p.2 ∈ D := hp.2
      have ha := ((hf k).contDiffAt (hD.mem_nhds hx)).analyticAt.iterated_deriv s
      rw [← iteratedDeriv_eq_iterate] at ha
      exact (ha.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
    refine hc.congr fun p hp => ?_
    exact iteratedDeriv_sum_mul_eq hD hf (fun k => (p.1 : ℂ) ^ k) M s p.2 hp.2
  let A : ℝ → ℕ → ℝ → ℂ := fun ν n z =>
    ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k * Ac n k z
  let B : ℝ → ℕ → ℝ → ℂ := fun ν n z =>
    ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k * Bc (Ac n) k z
  refine ⟨A, B, fun ν => ⟨⟨hψ, fun n => hsum (hAca n) _ _, fun n => hsum (hBca n) _ _,
    fun z _ => ?_, fun n z hz => ?_, fun n z hz => ?_⟩, fun n => ?_⟩,
    fun n s => ⟨hcont (hAca n) _ s, hcont (hBca n) _ s⟩⟩
  · simp [A, Ac, Finset.sum_range_succ]
  · have ha := hAca n
    have hb := hBca n
    simp only [A, B, Complex.coe_algebraMap]
    rw [hd2 ha (fun k => (ν : ℂ) ^ k) _ hz, hd1 ha (fun k => (ν : ℂ) ^ k) _ hz,
      hd1 hb (fun k => (ν : ℂ) ^ k) _ hz]
    have hE : ∑ k ∈ Finset.range (2 * n + 3), (ν : ℂ) ^ k * ((z : ℂ) * deriv (deriv (Ac n k)) z +
        deriv (Ac n k) z + deriv (sh (Ac n) k) z - ψ z * Ac n k z +
        (z : ℂ) * deriv (Bc (Ac n) k) z + Bc (Ac n) k z / 2) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hBE ha k z hz, mul_zero]
    have hS : ∑ k ∈ Finset.range (2 * n + 3), ((ν : ℂ) * ((ν : ℂ) ^ k * deriv (Ac n k) z) -
        (ν : ℂ) ^ k * deriv (sh (Ac n) k) z) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero]
      simp only [hshd]
      exact mul_sum_range_eq_sum_shift _ (fun k => deriv (Ac n k) z) (2 * n + 2)
        (by simp only [(hV n (2 * n + 2) (by omega)).1, hd0, Pi.zero_apply])
    calc _ = ∑ k ∈ Finset.range (2 * n + 3), ((ν : ℂ) ^ k * ((z : ℂ) * deriv (deriv (Ac n k)) z +
        deriv (Ac n k) z + deriv (sh (Ac n) k) z - ψ z * Ac n k z +
        (z : ℂ) * deriv (Bc (Ac n) k) z + Bc (Ac n) k z / 2) +
        ((ν : ℂ) * ((ν : ℂ) ^ k * deriv (Ac n k) z) -
          (ν : ℂ) ^ k * deriv (sh (Ac n) k) z)) := by
          simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [Finset.sum_add_distrib, hE, hS, add_zero]
  · have ha := hAca n
    have hb := hBca n
    have hbz : ∀ k, 2 * n + 2 ≤ k → Bc (Ac n) k = 0 := fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (hV n k' (by omega)).2
    have hle : 2 * n + 3 ≤ 2 * (n + 1) + 3 := by omega
    simp only [A, B, Complex.coe_algebraMap]
    rw [hd1 (hAca (n + 1)) (fun k => (ν : ℂ) ^ k) _ hz, hd2 hb (fun k => (ν : ℂ) ^ k) _ hz,
      hd1 hb (fun k => (ν : ℂ) ^ k) _ hz]
    have e1 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
      deriv (deriv (Bc (Ac n) k)) z) fun k hk => by simp [hbz k (by omega), hd0]
    have e2 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
      deriv (Bc (Ac n) k) z) fun k hk => by simp [hbz k (by omega), hd0]
    have e3 := sum_range_eq_of_forall_le hle (f := fun k => (ν : ℂ) ^ k *
      Bc (Ac n) k z) fun k hk => by simp [hbz k (by omega)]
    rw [← e1, ← e2, ← e3]
    have hE : ∑ k ∈ Finset.range (2 * (n + 1) + 3), (ν : ℂ) ^ k * (deriv (Tc (Ac n) k) z +
        (z : ℂ) * deriv (deriv (Bc (Ac n) k)) z + deriv (Bc (Ac n) k) z -
        deriv (sh (Bc (Ac n)) k) z - ψ z * Bc (Ac n) k z) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hTE ha k z hz, mul_zero]
    have hS : ∑ k ∈ Finset.range (2 * (n + 1) + 3), ((ν : ℂ) ^ k * deriv (sh (Bc (Ac n)) k) z -
        (ν : ℂ) * ((ν : ℂ) ^ k * deriv (Bc (Ac n) k) z)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero]
      simp only [hshd]
      exact (mul_sum_range_eq_sum_shift _ (fun k => deriv (Bc (Ac n) k) z) (2 * n + 4)
        (by simp only [hbz (2 * n + 4) (by omega), hd0, Pi.zero_apply])).symm
    calc _ = ∑ k ∈ Finset.range (2 * (n + 1) + 3), ((ν : ℂ) ^ k * (deriv (Tc (Ac n) k) z +
        (z : ℂ) * deriv (deriv (Bc (Ac n) k)) z + deriv (Bc (Ac n) k) z -
        deriv (sh (Bc (Ac n)) k) z - ψ z * Bc (Ac n) k z) +
        ((ν : ℂ) ^ k * deriv (sh (Bc (Ac n)) k) z -
          (ν : ℂ) * ((ν : ℂ) ^ k * deriv (Bc (Ac n) k) z))) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by rw [hAcsucc]; ring
      _ = 0 := by rw [Finset.sum_add_distrib, hE, hS, add_zero]
  · cases n with
    | zero => simp [A, Ac, Finset.sum_range_succ]
    | succ n => simp [A, hAcsucc, Tc]

/-- The differentiated tail condition yields limits of both function and
actual derivative-series coefficients, as well as finite weighted B variation.
Both real infinities are covered by the sign. Olver, Chapter 12,
§5, pp. 447–448, and Chapter 11 §7, pp. 411–412. -/
theorem exists_simplePole_coefficient_tail_limits
    {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ} {ν : ℂ}
    (hcoeff : IsSimplePoleCoefficientSequence ψ ν A B D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    (hdecay : ∀ s : ℕ, iteratedDeriv s ψ =O[comap (fun x : ℝ => σ * x) atTop]
      (fun x : ℝ => |x| ^ (-(s : ℝ) - 1 / 2 - δ))) (n : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ {x : ℝ | R ≤ σ * x} ⊆ D ∧
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
        {x : ℝ | R ≤ σ * x} ∧
      ∃ a b : ℂ,
        Tendsto (A n) (comap (fun x : ℝ => σ * x) atTop) (𝓝 a) ∧
        Tendsto (simplePoleDerivativeCoefficient ν A B n)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 a) ∧
        Tendsto (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 b) ∧
        Tendsto (fun x : ℝ => (Real.sqrt |x| : ℂ) * simplePoleDerivativeCompanion A B n x)
          (comap (fun x : ℝ => σ * x) atTop) (𝓝 b) := by
  sorry

end ODE
