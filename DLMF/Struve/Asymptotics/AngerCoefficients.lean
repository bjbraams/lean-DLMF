/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.LargeOrderTools
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Scaled Anger expansion coefficients (DLMF 11.11.8–11.11.10)

The coefficients `A_k(λ)` are defined by the recurrence of DLMF §11.11(iii).
Their circle-integral formula shows holomorphy off `λ = -1` and gives the weighted
recurrence across the removable singularity at `λ = 1`.

## Main results

* `LargeOrder.angerScaledA_eq`: the circle-integral formula on a disc.
* `angerScaledA_removable`: convergence of the defining recurrence.
* `analyticAt_angerScaledA`, `angerScaledA_weighted_succ`: holomorphy and the weighted recurrence.
-/

public noncomputable section

open Complex Filter Set Asymptotics
open scoped Topology Real Nat

namespace DLMF.Struve

/-- Coefficients in the scaled Anger–Weber expansion. -/
@[expose]
def angerScaledA : ℕ → ℂ → ℂ
  | 0 => fun lam => 1 / (1 + lam)
  | k+1 => fun lam => limUnder (𝓝[≠] lam)
             (fun l : ℂ => l/(1-l^2)*(l*iteratedDeriv 2 (angerScaledA k) l+deriv (angerScaledA k)
             l) / ((2 * k + 1:ℂ) * (2 * k + 2)))

/-- The recurrence quotient of DLMF 11.11(iii) evaluated on the circle-integral form:
if `A_k = c I_n` on the disc `|λ - λ₀| < ε` (`n = 2k+1`), the quotient defining `A_{k+1}` equals
`c I_{n+2}` at every point of the disc other than `λ = 1`. -/
theorem LargeOrder.quotient_eq {r ε : ℝ} {lam₀ : ℂ} (hr : 0 < r)
    (hG : LargeOrderFactorNonvanishing r ε lam₀)
    (k : ℕ) (c : ℂ)
    (hA : ∀ l ∈ Metric.ball lam₀ ε, angerScaledA k l = c *
        LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * k + 1) l)
    {lam : ℂ} (hlam : lam ∈ Metric.ball lam₀ ε) (h1 : lam ≠ 1) :
    lam / (1 - lam ^ 2) * (lam * iteratedDeriv 2 (angerScaledA k) lam + deriv (angerScaledA k) lam)/
      ((2 * k + 1:ℂ) * (2 * k + 2)) = c *
          LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * (k + 1) + 1) lam := by
  set n := 2 * k + 1 with hn
  have hU : IsOpen (Metric.ball lam₀ ε) := Metric.isOpen_ball
  have hd1 : ∀ l ∈ Metric.ball lam₀ ε, HasDerivAt (angerScaledA k)
      (c * (-(n : ℂ) * LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t) (n + 1) l)) l := by
    intro l hl
    refine ((LargeOrder.hasDerivAt_lagrangeIntegral hr hG continuous_const n hl).const_mul
        c).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hl] with x hx using hA x hx
  have hd2 : HasDerivAt
      (fun l => c * (-(n : ℂ) * LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t) (n + 1) l))
      (c * (-(n : ℂ) * (-((n + 1 : ℕ) : ℂ) *
        LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t * sinh t) (n + 1 + 1) lam))) lam :=
    (((LargeOrder.hasDerivAt_lagrangeIntegral hr hG (g := fun t => 1 * sinh t) (by fun_prop) (n + 1)
      hlam).const_mul _).const_mul c)
  have hD : deriv (angerScaledA k) lam =
      c * (-(n : ℂ) * LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t) (n + 1) lam) :=
          (hd1 lam hlam).deriv
  have hD2 : iteratedDeriv 2 (angerScaledA k) lam = c * (-(n : ℂ) * (-((n + 1 : ℕ) : ℂ) *
        LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t * sinh t) (n + 1 + 1) lam)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine (hd2.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hU.mem_nhds hlam] with x hx using (hd1 x hx).deriv
  have hrec := LargeOrder.recurrence hr hG n (Metric.ball_subset_closedBall hlam)
  have hl1 : 1 + lam ≠ 0 := by
    have := hG lam (Metric.ball_subset_closedBall hlam) 0 (Metric.mem_closedBall_self hr.le)
    rwa [LargeOrder.dslope_zero, mul_one] at this
  have hsq : 1 - lam ^ 2 ≠ 0 := by
    rw [show 1 - lam ^ 2 = (1 - lam) * (1 + lam) by ring]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) hl1
  have hk : ((2 * k + 1 : ℂ) * (2 * k + 2)) ≠ 0 := by
    have : ((2 * k + 1 : ℕ) : ℂ) * ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * k + 1) * (2 * k + 2) ≠ 0)
    exact_mod_cast this
  rw [show 2 * (k + 1) + 1 = n + 2 by omega, hD, hD2]
  set X2 := LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t * sinh t) (n + 1 + 1) lam
  set X1 := LargeOrder.lagrangeIntegral r (fun t => 1 * sinh t) (n + 1) lam
  set X0 := LargeOrder.lagrangeIntegral r (fun _ => 1) (n + 2) lam
  have hnc : (n : ℂ) = 2 * k + 1 := by rw [hn]; push_cast; ring
  push_cast
  rw [hnc] at hrec ⊢
  rw [div_eq_iff hk, div_mul_eq_mul_div, div_eq_iff hsq]
  linear_combination c * hrec

/-- Under the hypothesis of `LargeOrder.quotient_eq`, the recurrence quotient tends to
`c I_{2k+3}(λ)` along the punctured neighbourhood of every point `λ` of the disc. -/
theorem LargeOrder.tendsto_quotient {r ε : ℝ} {lam₀ : ℂ} (hr : 0 < r)
    (hG : LargeOrderFactorNonvanishing r ε lam₀)
    (k : ℕ) (c : ℂ)
    (hA : ∀ l ∈ Metric.ball lam₀ ε, angerScaledA k l = c *
        LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * k + 1) l)
    {lam : ℂ} (hlam : lam ∈ Metric.ball lam₀ ε) :
    Tendsto (fun l : ℂ => l/(1-l^2)*(l*iteratedDeriv 2 (angerScaledA k) l+deriv (angerScaledA k) l)/
      ((2 * k + 1:ℂ) * (2 * k + 2))) (𝓝[≠] lam)
      (𝓝 (c * LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * (k + 1) + 1) lam)) := by
  have hc : ContinuousAt
      (fun l => c * LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * (k + 1) + 1) l) lam :=
    ((LargeOrder.hasDerivAt_lagrangeIntegral hr hG continuous_const _
        hlam).continuousAt).const_mul c
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev : ∀ᶠ l in 𝓝[≠] lam, l ∈ Metric.ball lam₀ ε ∧ l ≠ 1 := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hlam)) ?_
    by_cases h1 : lam = 1
    · subst h1; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h1)
  filter_upwards [hev] with l hl
  exact (LargeOrder.quotient_eq hr hG k c hA hl.1 hl.2).symm

/-- On a good disc, `A_k(λ) = (2πi)⁻¹ ∮ (t + λ sinh t)^{-(2k+1)} dt` (Lagrange inversion form of
the coefficients of DLMF 11.11.8). -/
theorem LargeOrder.angerScaledA_eq {r ε : ℝ} {lam₀ : ℂ} (hr : 0 < r)
    (hG : LargeOrderFactorNonvanishing r ε lam₀)
    (k : ℕ) : ∀ l ∈ Metric.ball lam₀ ε,
      angerScaledA k l = (2 * π * I)⁻¹ *
          LargeOrder.lagrangeIntegral r (fun _ => 1) (2 * k + 1) l := by
  induction k with
  | zero =>
    intro l hl
    have hl1 : 1 + l ≠ 0 := by
      have := hG l (Metric.ball_subset_closedBall hl) 0 (Metric.mem_closedBall_self hr.le)
      rwa [LargeOrder.dslope_zero, mul_one] at this
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [LargeOrder.lagrangeIntegral_one hr hG (Metric.ball_subset_closedBall hl)]
    simp only [angerScaledA]
    field_simp
  | succ k ih =>
    intro l hl
    exact (LargeOrder.tendsto_quotient hr hG k _ ih hl).limUnder_eq

/-- The recurrence in DLMF 11.11(iii) has a removable singularity at lambda=1.
Proof: `A_k(λ) = (2πi)⁻¹ ∮ (t + λ sinh t)^{-(2k+1)} dt` near every `λ ≠ -1`
(`LargeOrder.angerScaledA_eq`), and the circle integrals are holomorphic in `λ`. -/
theorem angerScaledA_removable (k : ℕ) {lam : ℂ} (hlam : lam ≠ -1) :
    Tendsto (fun l : ℂ =>
        l / (1 - l ^ 2) * (l * iteratedDeriv 2 (angerScaledA k) l + deriv (angerScaledA k)
        l) / ((2 * k + 1:ℂ) * (2 * k + 2)))
      (𝓝[≠] lam) (𝓝 (angerScaledA (k + 1) lam)) := by
  have h1 : 1 + lam ≠ 0 := fun h => hlam (by linear_combination h)
  obtain ⟨r, hr, ε, hε, hG⟩ := LargeOrder.exists_factorNonvanishing h1
  have hm : lam ∈ Metric.ball lam ε := Metric.mem_ball_self hε
  rw [LargeOrder.angerScaledA_eq hr hG (k + 1) lam hm]
  exact LargeOrder.tendsto_quotient hr hG k _ (LargeOrder.angerScaledA_eq hr hG k) hm

/-- The scaled Anger coefficients are holomorphic off `−1`, including at `1`. -/
theorem analyticAt_angerScaledA (n : ℕ) {w : ℂ} (hw : w ≠ -1) :
    AnalyticAt ℂ (angerScaledA n) w := by
  have hw' : 1 + w ≠ 0 := fun h => hw (by linear_combination h)
  obtain ⟨r, hr, ε, hε, hG⟩ := LargeOrder.exists_factorNonvanishing hw'
  have hD : DifferentiableOn ℂ (fun u => LargeOrder.lagrangeIntegral r (fun _ => 1)
      (2 * n + 1) u) (Metric.ball w ε) := by
    intro u hu
    have h := LargeOrder.hasDerivAt_lagrangeIntegral hr hG (g := fun _ => 1)
      continuous_const (2 * n + 1) hu
    exact h.differentiableAt.differentiableWithinAt
  have hA := (analyticAt_const (v := ((2 * π * I : ℂ)⁻¹))).mul
    (hD.analyticOnNhd Metric.isOpen_ball w (Metric.mem_ball_self hε))
  refine hA.congr ?_
  filter_upwards [Metric.ball_mem_nhds w hε] with u hu
  exact (LargeOrder.angerScaledA_eq hr hG n u hu).symm

open scoped ContDiff in
/-- The scaled Anger coefficient recurrence after multiplication by `1 - w²`. -/
theorem angerScaledA_weighted_succ (n : ℕ) {w : ℂ} (hw : w ≠ -1) :
    (1 - w ^ 2) * angerScaledA (n + 1) w =
      (w ^ 2 * iteratedDeriv 2 (angerScaledA n) w + w * deriv (angerScaledA n) w) /
        ((2 * n + 1 : ℂ) * (2 * n + 2)) := by
  have hB : Tendsto (fun u : ℂ => 1 - u ^ 2) (𝓝[≠] w) (𝓝 (1 - w ^ 2)) :=
    ((by fun_prop : Continuous fun u : ℂ => 1 - u ^ 2).tendsto w).mono_left nhdsWithin_le_nhds
  have h₁ := hB.mul (angerScaledA_removable n hw)
  have hA := analyticAt_angerScaledA n hw
  have hA₂ : AnalyticAt ℂ (iteratedDeriv 2 (angerScaledA n)) w := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hA.deriv.deriv
  have h₂ := ((((analyticAt_id.pow 2).mul hA₂).add (analyticAt_id.mul hA.deriv)).div_const
    (c := (2 * n + 1 : ℂ) * (2 * n + 2))).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {w}ᶜ))
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  have hev (v : ℂ) : ∀ᶠ u in 𝓝[≠] w, u ≠ v := by
    by_cases h : w = v
    · subst v; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
  filter_upwards [hev 1, hev (-1)] with u huOne huNegOne
  have hu : 1 - u ^ 2 ≠ 0 := by
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
    refine mul_ne_zero (sub_ne_zero.mpr huOne.symm) ?_
    intro h
    exact huNegOne (by linear_combination h)
  change (u ^ 2 * iteratedDeriv 2 (angerScaledA n) u + u * deriv (angerScaledA n) u) /
      ((2 * n + 1 : ℂ) * (2 * n + 2)) =
    (1 - u ^ 2) * (u / (1 - u ^ 2) *
      (u * iteratedDeriv 2 (angerScaledA n) u + deriv (angerScaledA n) u) /
        ((2 * n + 1 : ℂ) * (2 * n + 2)))
  symm
  rw [← mul_div_assoc, show (1 - u ^ 2) * (u / (1 - u ^ 2) *
      (u * iteratedDeriv 2 (angerScaledA n) u + deriv (angerScaledA n) u)) =
        u ^ 2 * iteratedDeriv 2 (angerScaledA n) u + u * deriv (angerScaledA n) u by
          field_simp [hu] ]


end DLMF.Struve
