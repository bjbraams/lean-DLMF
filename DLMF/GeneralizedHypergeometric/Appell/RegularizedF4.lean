/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.Simplex.GammaPochhammer
import DLMF.GeneralizedHypergeometric.GHATools
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Appell's F₄ regularized in both lower parameters

The regularized double series is jointly holomorphic in its parameters and arguments on its
usual argument domain. A nonpositive integral lower parameter deletes the initial rows or columns,
leaving a shifted regularized series.
-/

public noncomputable section

open Complex Set Filter
open scoped Nat Topology

namespace DLMF.Hypergeometric

private def regularizedF4Coeff (a b c d : ℂ) (m n : ℕ) : ℂ :=
  pochhammer a (m + n) * pochhammer b (m + n) *
    ((Gamma (c + m))⁻¹ / m !) * ((Gamma (d + n))⁻¹ / n !)

/-- Appell's `F₄` double series with inverse Gamma factors in both lower parameters. -/
def regularizedAppellF4 (a b c d x y : ℂ) : ℂ :=
  ∑' q : ℕ × ℕ, regularizedF4Coeff a b c d q.1 q.2 * x ^ q.1 * y ^ q.2

/-- At regular lower parameters, multiplying by the two Gamma factors recovers `F₄`. -/
theorem appellF4_eq_mul_regularizedAppellF4 {a b c d x y : ℂ}
    (hc : AppellRegular c) (hd : AppellRegular d) :
    appellF4 a b c d x y = Gamma c * Gamma d * regularizedAppellF4 a b c d x y := by
  rw [appellF4, regularizedAppellF4, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  obtain ⟨m, n⟩ := q
  have hm := pochhammer_ne_zero_of_not_neg_nat hc m
  have hn := pochhammer_ne_zero_of_not_neg_nat hd n
  have h₁ := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat c m
  have h₂ := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat d n
  rw [mul_comm, ← eq_div_iff_mul_eq hm] at h₁
  rw [mul_comm, ← eq_div_iff_mul_eq hn] at h₂
  simp only [appellF4Coeff, regularizedF4Coeff, h₁, h₂]
  field_simp [Gamma_ne_zero hc, Gamma_ne_zero hd, hm, hn]

private theorem uniform_gamma_pochhammer_bounds {M τ : ℝ} (hτ : 1 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ a : ℂ, ‖a‖ ≤ M → ∀ n : ℕ, ‖pochhammer a n‖ ≤ C * τ ^ n * n !) ∧
      (∀ d : ℂ, ‖d‖ ≤ M → ∀ n : ℕ,
        (n ! : ℝ) * ‖(Gamma (d + n))⁻¹‖ ≤ C * τ ^ n) := by
  obtain ⟨P, hP, hp⟩ := norm_pochhammer_le_mul_factorial (M : ℂ) hτ
  obtain ⟨G, _, hg⟩ := exists_uniform_norm_factorial_mul_inv_Gamma_mul_pow
    (isCompact_closedBall (0 : ℂ) M) (by positivity : 0 ≤ τ⁻¹) (inv_lt_one_of_one_lt₀ hτ)
  refine ⟨max P G, hP.trans (le_max_left _ _), ?_, ?_⟩
  · intro a ha n
    calc ‖pochhammer a n‖ ≤ ‖pochhammer (M : ℂ) n‖ := norm_ascPochhammer_eval_le ha n
      _ ≤ P * τ ^ n * n ! := hp n
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · intro d hd n
    have hb : d ∈ Metric.closedBall (0 : ℂ) M := by simpa [Metric.mem_closedBall, dist_zero_right]
    have he := hg d hb n
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by linarith : 0 < τ) n)] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem uniform_norm_regularizedF4Coeff {M σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ‖d‖ ≤ M →
      ∀ m n : ℕ, ‖regularizedF4Coeff a b c d m n‖ ≤
        C * σ ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 3
  obtain ⟨C, hC, hP, hG⟩ := uniform_gamma_pochhammer_bounds (M := M) hτ
  refine ⟨C ^ 4, by positivity, fun a b c d ha hb hc hd m n => ?_⟩
  have hp (s : ℂ) (hs : ‖s‖ ≤ M) (k : ℕ) :
      ‖(Gamma (s + k))⁻¹ / (k ! : ℂ)‖ ≤ C * τ ^ k / (k ! : ℝ) ^ 2 := by
    have hk : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
    rw [norm_div, norm_natCast, div_le_div_iff₀ hk (sq_pos_of_pos hk)]
    nlinarith [mul_le_mul_of_nonneg_right (hG s hs k) hk.le]
  have hmn : ((m + n)! : ℝ) = ((m + n).choose m : ℝ) * m ! * n ! := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m n
    rw [← Nat.choose_symm_add] at h
    exact_mod_cast h.symm
  calc
    ‖regularizedF4Coeff a b c d m n‖ ≤
        (C * τ ^ (m + n) * (m + n)!) * (C * τ ^ (m + n) * (m + n)!) *
          (C * τ ^ m / (m ! : ℝ) ^ 2) * (C * τ ^ n / (n ! : ℝ) ^ 2) := by
      simp only [regularizedF4Coeff, norm_mul]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (hP a ha _) (hP b hb _) (by positivity) (by positivity))
          (hp c hc _) (by positivity) (by positivity)) (hp d hd _) (by positivity) (by positivity)
    _ = C ^ 4 * (τ ^ 3) ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 := by
      have he : (τ ^ 3) ^ (m + n) = (τ ^ (m + n)) ^ 3 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
      simp only [hmn, he, pow_add]
      field_simp
    _ ≤ _ := by gcongr

private theorem exists_F4_geometric_majorant {x y : ℂ} (hxy : (x,y) ∈ appellF4Domain) :
    ∃ A B σ : ℝ, ‖x‖ < A ∧ ‖y‖ < B ∧ 1 < σ ∧
      Summable (fun q : ℕ × ℕ => σ ^ (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℝ) ^ 2 *
        A ^ q.1 * B ^ q.2) := by
  change Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 at hxy
  let ε := (1 - Real.sqrt ‖x‖ - Real.sqrt ‖y‖) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let α := Real.sqrt ‖x‖ + ε
  let β := Real.sqrt ‖y‖ + ε
  let t := (α + β) ^ 2
  have hα : 0 < α := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    have h : α + β < 1 := by dsimp [α, β, ε]; linarith
    simpa only [one_pow] using pow_lt_pow_left₀ h (add_nonneg hα.le hβ.le) (by decide : 2 ≠ 0)
  let σ := (t + 1) / (2 * t)
  have hσ : 1 < σ := by dsimp [σ]; rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨α ^ 2, β ^ 2, σ, ?_, ?_, hσ, ?_⟩
  · dsimp [α]; nlinarith [Real.sq_sqrt (norm_nonneg x), Real.sqrt_nonneg ‖x‖]
  · dsimp [β]; nlinarith [Real.sq_sqrt (norm_nonneg y), Real.sqrt_nonneg ‖y‖]
  have hst : σ * t = (t + 1) / 2 := by dsimp [σ]; field_simp
  have hs₀ : 0 ≤ σ * t := by rw [hst]; positivity
  have hs₁ : σ * t < 1 := by rw [hst]; linarith
  have hs := summable_geometric_of_lt_one hs₀ hs₁
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_)
    (hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity))
  obtain ⟨m, n⟩ := q
  have hb := choose_mul_pow_mul_pow_le hα.le hβ.le m n
  have hB := pow_le_pow_left₀ (by positivity) hb 2
  calc σ ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 * (α ^ 2) ^ m * (β ^ 2) ^ n =
      σ ^ (m + n) * (((m + n).choose m : ℝ) * α ^ m * β ^ n) ^ 2 := by
        simp only [mul_pow, ← pow_mul, mul_comm 2 m, mul_comm 2 n]
        ring
    _ ≤ σ ^ (m + n) * t ^ (m + n) := by
      rw [show t ^ (m + n) = ((α + β) ^ (m + n)) ^ 2 by simp [t, ← pow_mul, mul_comm 2]]
      gcongr
    _ = (σ * t) ^ m * (σ * t) ^ n := by rw [← mul_pow, pow_add]

private theorem differentiable_regularizedF4Coeff (m n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      regularizedF4Coeff q.1 q.2.1 q.2.2.1 q.2.2.2 m n) := by
  let a := fun q : ℂ × ℂ × ℂ × ℂ => q.1
  let b := fun q : ℂ × ℂ × ℂ × ℂ => q.2.1
  let c := fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.1 + (m : ℂ)
  let d := fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 + (n : ℂ)
  have ha : Differentiable ℂ a := by dsimp [a]; fun_prop
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have hc : Differentiable ℂ c := by dsimp [c]; fun_prop
  have hd : Differentiable ℂ d := by dsimp [d]; fun_prop
  have hP : Differentiable ℂ (fun z : ℂ => pochhammer z (m + n)) :=
    (ascPochhammer ℂ (m + n)).differentiable
  have hΓc : Differentiable ℂ (fun q => (Gamma (c q))⁻¹) :=
    differentiable_one_div_Gamma.comp hc
  have hΓd : Differentiable ℂ (fun q => (Gamma (d q))⁻¹) :=
    differentiable_one_div_Gamma.comp hd
  have hc' : Differentiable ℂ (fun q => (Gamma (c q))⁻¹ / (m ! : ℂ)) := by
    simpa only [div_eq_mul_inv] using hΓc.mul_const ((m ! : ℂ)⁻¹)
  have hd' : Differentiable ℂ (fun q => (Gamma (d q))⁻¹ / (n ! : ℂ)) := by
    simpa only [div_eq_mul_inv] using hΓd.mul_const ((n ! : ℂ)⁻¹)
  have h := (((hP.comp ha).mul (hP.comp hb)).mul hc').mul hd'
  exact h

/-- The regularized `F₄` is analytic in the four parameters and the two arguments jointly. -/
theorem analyticAt_regularizedAppellF4 {a b c d x y : ℂ} (hxy : (x,y) ∈ appellF4Domain) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      regularizedAppellF4 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2)
      ((a,b,c,d),(x,y)) := by
  obtain ⟨A, B, σ, hx, hy, hσ, hS⟩ := exists_F4_geometric_majorant hxy
  let M := ‖(a,b,c,d)‖ + 1
  obtain ⟨C, hC, hCB⟩ := uniform_norm_regularizedF4Coeff (M := M) hσ
  let V : Set ((ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) :=
    {q | ‖q.1‖ < M ∧ ‖q.2.1‖ < A ∧ ‖q.2.2‖ < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hp : ((a,b,c,d),(x,y)) ∈ V := ⟨by dsimp [M]; linarith, hx, hy⟩
  let f (k : ℕ × ℕ) (q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
    regularizedF4Coeff q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 k.1 k.2 * q.2.1 ^ k.1 * q.2.2 ^ k.2
  have hf (k : ℕ × ℕ) : Differentiable ℂ (f k) := by
    have h₁ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.1) := by fun_prop
    have h₂ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.2.1) := by fun_prop
    have h₃ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.2.2) := by fun_prop
    exact (((differentiable_regularizedF4Coeff k.1 k.2).comp h₁).mul
      (h₂.pow k.1)).mul (h₃.pow k.2)
  apply (differentiableOn_tsum_of_locally_dominated hV (fun k => (hf k).differentiableOn)
    (fun q hq => ⟨V, hV.mem_nhds hq, _, hS.mul_left C, ?_⟩)).analyticAt_of_finiteDimensional
      (hV.mem_nhds hp)
  intro k q hq
  obtain ⟨hq, hq₁, hq₂⟩ : ‖q.1‖ < M ∧ ‖q.2.1‖ < A ∧ ‖q.2.2‖ < B := hq
  have h₁ := (norm_fst_le q.1).trans hq.le
  have h₂ := (norm_snd_le q.1).trans hq.le
  have h₃ := (norm_snd_le q.1.2).trans h₂
  simp only [f, norm_mul, norm_pow]
  rw [show C * (σ ^ (k.1 + k.2) * ((k.1 + k.2).choose k.1 : ℝ) ^ 2 *
      A ^ k.1 * B ^ k.2) = C * σ ^ (k.1 + k.2) * ((k.1 + k.2).choose k.1 : ℝ) ^ 2 *
      A ^ k.1 * B ^ k.2 by ring]
  have h := hCB _ _ _ _ h₁ ((norm_fst_le _).trans h₂) ((norm_fst_le _).trans h₃)
    ((norm_snd_le _).trans h₃) k.1 k.2
  have ha₀ : 0 ≤ A := (norm_nonneg _).trans hx.le
  exact mul_le_mul
    (mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hq₁.le _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hq₂.le _) (by positivity) (by positivity)

/-- A nonpositive integral second lower parameter shifts the second summation index. -/
theorem regularizedAppellF4_one_sub_nat (a b c x y : ℂ) (N : ℕ) :
    regularizedAppellF4 a b c (1 - N) x y =
      (pochhammer a N * pochhammer b N * y ^ N) *
        regularizedAppellF4 (a + N) (b + N) c (1 + N) x y := by
  let f (q : ℕ × ℕ) := regularizedF4Coeff a b c (1 - N) q.1 q.2 * x ^ q.1 * y ^ q.2
  let j (q : ℕ × ℕ) : ℕ × ℕ := (q.1, q.2 + N)
  have hj : Function.Injective j := by
    rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [j] at h₁ h₂
    congr
    omega
  have hf : Function.support f ⊆ Set.range j := by
    rintro ⟨m, n⟩ h
    have hn : N ≤ n := by
      by_contra! hlt
      have he : (1 - (N : ℂ) + n) = -((N - (n + 1) : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_succ]; ring
      have hf₀ : f (m,n) = 0 := by
        simp [f, regularizedF4Coeff, he, Gamma_neg_nat_eq_zero]
      exact h hf₀
    exact ⟨(m, n - N), by simp [j, Nat.sub_add_cancel hn]⟩
  unfold regularizedAppellF4
  rw [← tsum_mul_left]
  change (∑' q, f q) = _
  rw [← tsum_subtype_eq_of_support_subset hf, tsum_range f hj]
  refine tsum_congr fun ⟨m, n⟩ => ?_
  have h₁ : 1 - (N : ℂ) + ((n + N : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  have h₂ : 1 + (N : ℂ) + n = ((n + N : ℕ) : ℂ) + 1 := by push_cast; ring
  simp only [f, j, regularizedF4Coeff, h₁, h₂, Gamma_nat_eq_factorial,
    show m + (n + N) = N + (m + n) by omega, pochhammer_add a N, pochhammer_add b N, pow_add]
  ring

end DLMF.Hypergeometric
