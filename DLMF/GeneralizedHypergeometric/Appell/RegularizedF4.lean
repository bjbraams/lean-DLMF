/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Gamma.RecipGammaDeriv
import DLMF.Gamma.Simplex.GammaPochhammer
import DLMF.GeneralizedHypergeometric.GHATools
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.PrincipalConnections
import DLMF.Hypergeometric.Saalschutz
import DLMF.GeneralizedHypergeometric.MeijerGResidues
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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

open Complex Set Filter Polynomial Finset
open scoped Nat Topology Real

namespace DLMF.Hypergeometric

/-- The double coefficient of Appell F₄ regularized in both lower parameters. -/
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

/-- Local uniform estimates for reciprocal Gamma and rising factorial factors. -/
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

/-- A parameter-uniform bound for the regularized F₄ coefficients. -/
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

/-- A geometric majorant inside the F₄ convergence domain. -/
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

/-- Each regularized double coefficient is differentiable in the parameters. -/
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

/-- The regularized double series is analytic in the convergence domain. -/
private theorem analyticAt_F4_series
    (coeff : ℂ → ℂ → ℂ → ℂ → ℕ → ℕ → ℂ)
    (differentiableCoeff : ∀ m n : ℕ, Differentiable ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      coeff q.1 q.2.1 q.2.2.1 q.2.2.2 m n))
    (uniform : ∀ {M σ : ℝ}, 1 < σ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ‖d‖ ≤ M →
        ∀ m n : ℕ, ‖coeff a b c d m n‖ ≤ C * σ ^ (m+n) * ((m+n).choose m : ℝ) ^ 2)
    {a b c d x y : ℂ} (hxy : (x,y) ∈ appellF4Domain) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      ∑' k : ℕ × ℕ, coeff q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 k.1 k.2 *
        q.2.1 ^ k.1 * q.2.2 ^ k.2) ((a,b,c,d),(x,y)) := by
  obtain ⟨A, B, σ, hx, hy, hσ, hS⟩ := exists_F4_geometric_majorant hxy
  let M := ‖(a,b,c,d)‖ + 1
  obtain ⟨C, hC, hCB⟩ := uniform (M := M) hσ
  let V : Set ((ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) :=
    {q | ‖q.1‖ < M ∧ ‖q.2.1‖ < A ∧ ‖q.2.2‖ < B}
  have hV : IsOpen V :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hp : ((a,b,c,d),(x,y)) ∈ V := ⟨by dsimp [M]; linarith, hx, hy⟩
  let f (k : ℕ × ℕ) (q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
    coeff q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 k.1 k.2 * q.2.1 ^ k.1 * q.2.2 ^ k.2
  have hf (k : ℕ × ℕ) : Differentiable ℂ (f k) := by
    have h₁ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.1) := by fun_prop
    have h₂ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.2.1) := by fun_prop
    have h₃ : Differentiable ℂ (fun z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => z.2.2) := by fun_prop
    exact (((differentiableCoeff k.1 k.2).comp h₁).mul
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

/-- The regularized `F₄` is analytic in the four parameters and the two arguments jointly. -/
theorem analyticAt_regularizedAppellF4 {a b c d x y : ℂ} (hxy : (x,y) ∈ appellF4Domain) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      regularizedAppellF4 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2)
      ((a,b,c,d),(x,y)) :=
  analyticAt_F4_series regularizedF4Coeff differentiable_regularizedF4Coeff
    uniform_norm_regularizedF4Coeff hxy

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

/-! ## The Pfaff chart and its overlap with the reciprocal chart -/

/-- The transformed coefficient incorporating the shifted Pfaff numerator. -/
private def pfaffF4Coeff (a b c d : ℂ) (m n : ℕ) : ℂ :=
  pochhammer a (m+n) * (pochhammer b m * pochhammer (d-b-m) n) *
    ((Gamma (c+m))⁻¹ / (m ! : ℂ)) * ((Gamma (d+n))⁻¹ / (n ! : ℂ))

/-- The double power series obtained by applying Pfaff’s transformation to each row. -/
private def pfaffF4Series (a b c d x u : ℂ) : ℂ :=
  ∑' k : ℕ × ℕ, pfaffF4Coeff a b c d k.1 k.2 * x ^ k.1 * u ^ k.2

/-- A bound for paired rising factorials with opposite integer shifts. -/
private theorem norm_pochhammer_mul_pochhammer_sub_nat_le {b d : ℂ} {M : ℝ}
    (hb : ‖b‖ ≤ M) (hd : ‖d‖ ≤ M) (m n : ℕ) :
    ‖pochhammer b m * pochhammer (d-b-m) n‖ ≤ ‖pochhammer (2*M : ℝ) (m+n)‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hb
  have hb' : ‖b‖ ≤ 2*M := by linarith
  have hd' : ‖d-b-m‖ ≤ 2*M + m := by
    calc ‖d - b - (m : ℂ)‖ ≤ ‖d-b‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖d‖ + ‖b‖ + ‖(m : ℂ)‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ _ := by rw [norm_natCast]; linarith
  simpa only [← norm_mul, ← pochhammer_add, ofReal_add, ofReal_natCast, ofReal_mul,
    ofReal_ofNat] using
    (mul_le_mul (norm_ascPochhammer_eval_le hb' m) (norm_ascPochhammer_eval_le hd' n)
      (norm_nonneg _) (norm_nonneg _))

/-- A norm bound for the transformed F₄ coefficient. -/
private theorem norm_pfaffF4Coeff_le {a b c d : ℂ} {M : ℝ}
    (hb : ‖b‖ ≤ M) (hd : ‖d‖ ≤ M) (m n : ℕ) :
    ‖pfaffF4Coeff a b c d m n‖ ≤ ‖regularizedF4Coeff a (2*M : ℝ) c d m n‖ := by
  simp only [pfaffF4Coeff, regularizedF4Coeff, norm_mul]
  have h := norm_pochhammer_mul_pochhammer_sub_nat_le hb hd m n
  rw [norm_mul] at h
  gcongr

/-- The Pfaff coefficient estimate holds uniformly for nearby parameters. -/
private theorem uniform_norm_pfaffF4Coeff {M σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ‖d‖ ≤ M →
      ∀ m n : ℕ, ‖pfaffF4Coeff a b c d m n‖ ≤
        C * σ ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := uniform_norm_regularizedF4Coeff (M := 2*M) hσ
  refine ⟨C, hC, fun a b c d ha hb hc hd m n => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have h₂ : ‖((2*M : ℝ) : ℂ)‖ ≤ 2*M := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (norm_pfaffF4Coeff_le hb hd m n).trans
    (h _ _ _ _ (ha.trans (by linarith)) h₂ (hc.trans (by linarith)) (hd.trans (by linarith)) m n)

/-- Each transformed coefficient is differentiable in the parameters. -/
private theorem differentiable_pfaffF4Coeff (m n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      pfaffF4Coeff q.1 q.2.1 q.2.2.1 q.2.2.2 m n) := by
  let a := fun q : ℂ × ℂ × ℂ × ℂ => q.1
  let b := fun q : ℂ × ℂ × ℂ × ℂ => q.2.1
  let c := fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.1 + (m : ℂ)
  let d := fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 + (n : ℂ)
  let B := fun q : ℂ × ℂ × ℂ × ℂ => q.2.2.2 - q.2.1 - (m : ℂ)
  have ha : Differentiable ℂ a := by dsimp [a]; fun_prop
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have hc : Differentiable ℂ c := by dsimp [c]; fun_prop
  have hd : Differentiable ℂ d := by dsimp [d]; fun_prop
  have hB : Differentiable ℂ B := by dsimp [B]; fun_prop
  have hP (k : ℕ) : Differentiable ℂ (fun z : ℂ => pochhammer z k) :=
    (ascPochhammer ℂ k).differentiable
  have hΓc : Differentiable ℂ (fun q => (Gamma (c q))⁻¹) :=
    differentiable_one_div_Gamma.comp hc
  have hΓd : Differentiable ℂ (fun q => (Gamma (d q))⁻¹) :=
    differentiable_one_div_Gamma.comp hd
  have hc' : Differentiable ℂ (fun q => (Gamma (c q))⁻¹ / (m ! : ℂ)) := by
    simpa only [div_eq_mul_inv] using hΓc.mul_const ((m ! : ℂ)⁻¹)
  have hd' : Differentiable ℂ (fun q => (Gamma (d q))⁻¹ / (n ! : ℂ)) := by
    simpa only [div_eq_mul_inv] using hΓd.mul_const ((n ! : ℂ)⁻¹)
  exact ((((hP (m+n)).comp ha).mul (((hP m).comp hb).mul ((hP n).comp hB))).mul hc').mul hd'

/-- The Pfaff series is analytic inside its convergence domain. -/
private theorem analyticAt_pfaffF4Series {a b c d x u : ℂ} (hxu : (x,u) ∈ appellF4Domain) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      pfaffF4Series q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2)
      ((a,b,c,d),(x,u)) :=
  analyticAt_F4_series pfaffF4Coeff differentiable_pfaffF4Coeff uniform_norm_pfaffF4Coeff hxu

/-- The F₄ coefficient majorant ensures absolute double summability. -/
private theorem summable_of_F4_coefficient_bound {f : ℕ × ℕ → ℂ} {x y : ℂ}
    (hxy : (x,y) ∈ appellF4Domain)
    (h : ∀ σ > 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, ‖f (m,n)‖ ≤
      C * σ ^ (m+n) * ((m+n).choose m : ℝ) ^ 2) :
    Summable (fun k : ℕ × ℕ => f k * x ^ k.1 * y ^ k.2) := by
  obtain ⟨A, B, σ, hx, hy, hσ, hS⟩ := exists_F4_geometric_majorant hxy
  obtain ⟨C, hC, hcb⟩ := h σ hσ
  refine Summable.of_norm_bounded (hS.mul_left C) fun k => ?_
  simp only [norm_mul, norm_pow]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hA : 0 ≤ A := (norm_nonneg x).trans hx.le
  have hB : 0 ≤ B := (norm_nonneg y).trans hy.le
  have hσ' : 0 ≤ σ := by linarith
  exact mul_le_mul
    (mul_le_mul (hcb k.1 k.2) (pow_le_pow_left₀ (norm_nonneg x) hx.le _) (by positivity)
      (by positivity))
    (pow_le_pow_left₀ (norm_nonneg y) hy.le _) (by positivity) (by positivity)

/-- The regularized double series is summable in the F₄ domain. -/
private theorem summable_regularizedF4Double (a b c d : ℂ) {x y : ℂ}
    (hxy : (x,y) ∈ appellF4Domain) :
    Summable (fun k : ℕ × ℕ => regularizedF4Coeff a b c d k.1 k.2 * x ^ k.1 * y ^ k.2) := by
  let M := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖)
  refine summable_of_F4_coefficient_bound hxy fun σ hσ => ?_
  obtain ⟨C, hC, h⟩ := uniform_norm_regularizedF4Coeff (M := M) hσ
  exact ⟨C, hC, h a b c d ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The transformed double series is summable in the Pfaff domain. -/
private theorem summable_pfaffF4Double (a b c d : ℂ) {x u : ℂ}
    (hxu : (x,u) ∈ appellF4Domain) :
    Summable (fun k : ℕ × ℕ => pfaffF4Coeff a b c d k.1 k.2 * x ^ k.1 * u ^ k.2) := by
  let M := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖)
  refine summable_of_F4_coefficient_bound hxu fun σ hσ => ?_
  obtain ⟨C, hC, h⟩ := uniform_norm_pfaffF4Coeff (M := M) hσ
  exact ⟨C, hC, h a b c d ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The second coordinate of the Appell `F₄` convergence domain has norm below one. -/
theorem norm_snd_lt_one_of_mem_appellF4Domain {x y : ℂ}
    (hxy : (x,y) ∈ appellF4Domain) : ‖y‖ < 1 := by
  have hp := Real.sqrt_nonneg ‖x‖
  have h : Real.sqrt ‖y‖ < 1 := by
    change Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1 at hxy
    linarith
  nlinarith only [Real.sq_sqrt (norm_nonneg y), Real.sqrt_nonneg ‖y‖,
    mul_pos (sub_pos.mpr h) (by linarith [Real.sqrt_nonneg ‖y‖] :
      0 < 1 + Real.sqrt ‖y‖)]

/-- The outer weight multiplying the regularized Gauss function in row m. -/
private def appellF4RowWeight (a b c : ℂ) (m : ℕ) : ℂ :=
  pochhammer a m * pochhammer b m * ((Gamma (c + m))⁻¹ / (m ! : ℂ))

/-- Each regularized row sums to its weighted Gauss function. -/
private theorem hasSum_regularizedGauss_row (a b d : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n => pochhammer a n * pochhammer b n *
      ((Gamma (d + n))⁻¹ / (n ! : ℂ)) * u^n) (regularizedGaussHypergeometric a b d u) := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun a b d hu]
  refine (hasSum_regularizedGaussHypergeometricFun_coeff a b d hu).congr_fun fun n => ?_
  simp only [div_eq_mul_inv, mul_inv_rev]

/-- The Gauss rows sum to the regularized Appell function. -/
private theorem hasSum_regularizedAppellF4_rows (a b c d : ℂ) {x y : ℂ}
    (hxy : (x,y) ∈ appellF4Domain) :
    HasSum (fun m : ℕ => appellF4RowWeight a b c m * x^m *
      regularizedGaussHypergeometric (a+m) (b+m) d y) (regularizedAppellF4 a b c d x y) := by
  change HasSum _ (∑' k : ℕ × ℕ, regularizedF4Coeff a b c d k.1 k.2 * x^k.1 * y^k.2)
  refine (summable_regularizedF4Double a b c d hxy).hasSum.prod_fiberwise fun m => ?_
  refine ((hasSum_regularizedGauss_row (a+m) (b+m) d
    (norm_snd_lt_one_of_mem_appellF4Domain hxy)).mul_left
      (appellF4RowWeight a b c m * x^m)).congr_fun fun n => ?_
  rw [regularizedF4Coeff, appellF4RowWeight, pochhammer_add, pochhammer_add]
  ring

/-- The Pfaff series can be summed by rows. -/
private theorem pfaffF4Series_eq_tsum_rows (a b c d : ℂ) {x u : ℂ}
    (hxu : (x,u) ∈ appellF4Domain) :
    pfaffF4Series a b c d x u = ∑' m : ℕ, appellF4RowWeight a b c m * x^m *
      regularizedGaussHypergeometric (a+m) (d-b-m) d u := by
  rw [pfaffF4Series, (summable_pfaffF4Double a b c d hxu).tsum_prod]
  refine tsum_congr fun m => ?_
  rw [← (hasSum_regularizedGauss_row (a+m) (d-b-m) d
    (norm_snd_lt_one_of_mem_appellF4Domain hxu)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pfaffF4Coeff, appellF4RowWeight, pochhammer_add]
  ring

/-- The continuation domain obtained by applying Pfaff’s transformation to the Gauss rows. -/
@[expose]
def appellF4PfaffDomain : Set (ℂ × ℂ) :=
  {p | (p.1 / (1 - p.2), p.2 / (p.2 - 1)) ∈ appellF4Domain ∧ p.2 ∈ cutPlane}

/-- The regularized Appell function on the chart obtained from the Pfaff transformation. -/
def regularizedF4PfaffChart (a b c d : ℂ) (p : ℂ × ℂ) : ℂ :=
  (1-p.2)^(-a) * pfaffF4Series a b c d (p.1/(1-p.2)) (p.2/(p.2-1))

/-- The Pfaff chart is the series of transformed Gauss rows. -/
private theorem regularizedF4PfaffChart_eq_tsum_rows (a b c d : ℂ) {p : ℂ × ℂ}
    (hφ : p ∈ appellF4PfaffDomain) :
    (∑' m : ℕ, appellF4RowWeight a b c m * p.1^m *
      regularizedGaussHypergeometric (a+m) (b+m) d p.2) = regularizedF4PfaffChart a b c d p := by
  rw [regularizedF4PfaffChart, pfaffF4Series_eq_tsum_rows a b c d hφ.1, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [regularizedGaussHypergeometric_pfaff _ _ _ hφ.2]
  have hne := one_sub_ne_zero_of_mem_cutPlane hφ.2
  rw [show -(a + (m : ℂ)) = -a + -(m : ℂ) by ring, cpow_add _ _ hne, cpow_neg _ (m : ℂ)]
  simp only [cpow_natCast, div_eq_mul_inv]
  ring

/-- The original and transformed F₄ series agree in their common domain. -/
private theorem regularizedAppellF4_eq_regularizedF4PfaffChart (a b c d : ℂ) {p : ℂ × ℂ}
    (hp : p ∈ appellF4Domain) (hφ : p ∈ appellF4PfaffDomain) :
    regularizedAppellF4 a b c d p.1 p.2 = regularizedF4PfaffChart a b c d p :=
  (hasSum_regularizedAppellF4_rows a b c d hp).tsum_eq.symm.trans
    (regularizedF4PfaffChart_eq_tsum_rows a b c d hφ)

/-- The strict convergence inequality defines an open F₄ domain. -/
private theorem isOpen_appellF4Domain : IsOpen appellF4Domain :=
  isOpen_lt ((Real.continuous_sqrt.comp continuous_fst.norm).add
      (Real.continuous_sqrt.comp continuous_snd.norm)) continuous_const

set_option maxHeartbeats 850000 in
/-- The Pfaff chart is an open subset of the two-variable domain. -/
theorem isOpen_appellF4PfaffDomain : IsOpen appellF4PfaffDomain := by
  let U : Set (ℂ × ℂ) := {p | p.2 ∈ cutPlane}
  have hU : IsOpen U := isOpen_cutPlane.preimage continuous_snd
  have hy (p : ℂ × ℂ) (hp : p ∈ U) : 1 - p.2 ≠ 0 :=
    one_sub_ne_zero_of_mem_cutPlane hp
  have hy' (p : ℂ × ℂ) (hp : p ∈ U) : p.2 - 1 ≠ 0 := fun h =>
    hy p hp (by linear_combination -h)
  let v (p : ℂ × ℂ) := (p.1 / (1 - p.2), p.2 / (p.2 - 1))
  have hc : ContinuousOn v U := by
    intro p hp
    have H₁ := hy p hp
    have H₂ := hy' p hp
    have H : ContinuousAt v p := by
      unfold v
      fun_prop (disch := assumption)
    exact H.continuousWithinAt
  change IsOpen (v ⁻¹' appellF4Domain ∩ U)
  rw [inter_comm]
  exact hc.isOpen_inter_preimage hU isOpen_appellF4Domain

/-- The regularized Pfaff chart is jointly analytic in parameters and arguments. -/
private theorem analyticAt_regularizedF4PfaffChart {a b c d : ℂ} {p : ℂ × ℂ}
    (hp : p ∈ appellF4PfaffDomain) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      regularizedF4PfaffChart q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ((a,b,c,d),p) := by
  let P := (a,b,c,d)
  let Z : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) := (P,p)
  have h₁ := one_sub_ne_zero_of_mem_cutPlane hp.2
  have h₂ : p.2 - 1 ≠ 0 := fun he => h₁ (by linear_combination -he)
  let v (q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ)) :=
    (q.1, q.2.1 / (1 - q.2.2), q.2.2 / (q.2.2 - 1))
  have hX : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => q.2.1) Z :=
    analyticAt_fst.comp analyticAt_snd
  have hY : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => q.2.2) Z :=
    analyticAt_snd.comp analyticAt_snd
  have hV : AnalyticAt ℂ v Z := analyticAt_fst.prod
    ((hX.div (analyticAt_const.sub hY) h₁).prod (hY.div (hY.sub analyticAt_const) h₂))
  have h₃ : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => -q.1.1) Z :=
    (analyticAt_fst.comp analyticAt_fst).neg
  have hGauss := analyticAt_pfaffF4Series (a := a) (b := b) (c := c) (d := d) hp.1
  have hGauss' : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) =>
      pfaffF4Series q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (q.2.1 / (1 - q.2.2))
        (q.2.2 / (q.2.2 - 1))) Z :=
    hGauss.comp_of_eq (f := v) hV rfl
  have hPow : AnalyticAt ℂ
      (fun q : (ℂ × ℂ × ℂ × ℂ) × (ℂ × ℂ) => (1 - q.2.2)^(-q.1.1)) Z :=
    (analyticAt_const.sub hY).cpow h₃ hp.2
  unfold regularizedF4PfaffChart
  exact hPow.mul hGauss'

/-- The regularized series defines an analytic function on the Pfaff chart. -/
theorem analyticOnNhd_regularizedF4PfaffChart (a b c d : ℂ) :
    AnalyticOnNhd ℂ (regularizedF4PfaffChart a b c d) appellF4PfaffDomain := by
  intro p hp
  have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => ((a,b,c,d),q)) p := analyticAt_const.prod analyticAt_id
  exact (analyticAt_regularizedF4PfaffChart hp).comp (f := fun q : ℂ × ℂ => ((a,b,c,d),q)) hg

/-- The Pfaff continuation depends continuously on the first upper parameter. -/
theorem continuousAt_regularizedF4PfaffChart_param
    (a b c d : ℂ) {p : ℂ × ℂ} (hp : p ∈ appellF4PfaffDomain) :
    ContinuousAt (fun a' => regularizedF4PfaffChart a' b c d p) a := by
  have h : AnalyticAt ℂ (fun u : ℂ => ((u,b,c,d),p)) a :=
    (analyticAt_id.prod analyticAt_const).prod analyticAt_const
  have H := (analyticAt_regularizedF4PfaffChart hp).comp (f := fun u : ℂ => ((u,b,c,d),p)) h
  exact H.continuousAt

/-- The Pfaff chart contains the nonpositive second coordinate
when the first coordinate is zero. -/
theorem mem_appellF4PfaffDomain_nonpos (s : ℝ) (hs : 0 ≤ s) :
    ((0,-(s : ℂ)) : ℂ × ℂ) ∈ appellF4PfaffDomain := by
  constructor
  · have hs' : 0 < s + 1 := by linarith
    have H : -(s : ℂ) / (-(s : ℂ) - 1) = ((s/(s+1) : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_add, ofReal_one, ← neg_add', neg_div_neg_eq]
    change Real.sqrt ‖(0 : ℂ)/(1 - -(s : ℂ))‖ +
      Real.sqrt ‖-(s : ℂ) / (-(s : ℂ) - 1)‖ < 1
    rw [zero_div, norm_zero, Real.sqrt_zero, zero_add, H, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs hs'.le)]
    have ht : s/(s+1) < 1 := (div_lt_one hs').mpr (lt_add_one _)
    have ht₀ := div_nonneg hs hs'.le
    nlinarith only [Real.sq_sqrt ht₀, Real.sqrt_nonneg (s/(s+1)), ht]
  · apply mem_cutPlane.mpr
    apply mem_slitPlane_iff.mpr
    left
    simp only [sub_re, one_re, neg_re, ofReal_re]
    linarith

/-- The Pfaff continuation agrees with the original Appell germ
after multiplying by the Gamma factors. -/
theorem eventuallyEq_appellF4_Pfaff_chart (a b c d : ℂ) (hc : AppellRegular c)
    (hd : AppellRegular d) :
    (fun p : ℂ × ℂ => appellF4 a b c d p.1 p.2) =ᶠ[𝓝 (0,0)]
      (fun p => Gamma c * Gamma d * regularizedF4PfaffChart a b c d p) := by
  have h0 : ((0,0) : ℂ × ℂ) ∈ appellF4PfaffDomain := by
    simpa using mem_appellF4PfaffDomain_nonpos 0 le_rfl
  have h1 : ((0,0) : ℂ × ℂ) ∈ appellF4Domain := by simp [appellF4Domain]
  filter_upwards [isOpen_appellF4PfaffDomain.mem_nhds h0, isOpen_appellF4Domain.mem_nhds h1]
    with p hφ hp
  rw [appellF4_eq_mul_regularizedAppellF4 hc hd,
    regularizedAppellF4_eq_regularizedF4PfaffChart a b c d hp hφ]

/-- The transformed Gauss row at the reflected arguments near infinity. -/
private def appellReflectedRowWeight (a b c d : ℂ) (p : ℂ × ℂ) (m : ℕ) : ℂ :=
  appellF4RowWeight a (1+a-d) c m * (p.1/p.2)^m *
    regularizedGaussHypergeometric (a+m) (1+a-d+m) (1+a-b) p.2⁻¹

/-- The power and Gamma prefactor for the reflected upper parameter. -/
private def appellReflectedFactor (a b d y : ℂ) : ℂ :=
  (-y)^(-a) / (Gamma b * Gamma (d-a))

/-- The Gauss connection formula expressed in reflected row weights. -/
private theorem gaussConnection_weighted_reflectedRow (a b c d x y : ℂ)
    (hy : y ≠ 0) (m : ℕ) :
    appellF4RowWeight a b c m * x^m *
      ((-y)^(-(a + (m : ℂ))) *
        regularizedGaussHypergeometric (a+m) (1+(a+m)-d) (1+(a+m)-(b+m)) y⁻¹ /
          (Gamma (b+m) * Gamma (d-(a+m)))) =
      appellReflectedFactor a b d y * appellReflectedRowWeight a b c d (x,y) m := by
  have hb := DLMF.Gamma.pochhammer_mul_recip_Gamma_add_nat b m
  have hD : ((Gamma (d - (a+m)))⁻¹ : ℂ) =
      (-1 : ℂ)^m * pochhammer (1+a-d) m * (Gamma (d-a))⁻¹ := by
    rw [show d - (a+(m : ℂ)) = d-a-m by ring, inv_Gamma_sub_nat,
      show 1 - (d-a) = 1+a-d by ring]
  have hpow : (-y)^(-(a+(m : ℂ))) = (-y)^(-a) * ((-1 : ℂ)^m * y⁻¹ ^ m) := by
    rw [neg_add, cpow_add _ _ (neg_ne_zero.mpr hy), cpow_neg _ (m : ℂ), cpow_natCast,
      ← inv_pow, inv_neg, neg_pow]
  have hSign : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_pow]; simp
  simp only [appellF4RowWeight, appellReflectedFactor, appellReflectedRowWeight,
     show (1 : ℂ) + (a+m) - d = 1+a-d+m by ring,
    show (1 : ℂ) + (a+m) - (b+m) = 1+a-b by ring, hpow, div_eq_mul_inv, mul_pow, mul_inv_rev, hD]
  have hBoth : pochhammer b m * (Gamma (b+m))⁻¹ * ((-1 : ℂ)^m * (-1 : ℂ)^m) =
      (Gamma b)⁻¹ := by rw [hSign, mul_one, hb]
  linear_combination
    (pochhammer a m * (Gamma (c+m))⁻¹ * (m.factorial : ℂ)⁻¹ * x^m *
      (-y)^(-a) * y⁻¹^m *
      regularizedGaussHypergeometric (a+m) (1+a-d+m) (1+a-b) y⁻¹ *
      pochhammer (1+a-d) m * (Gamma (d-a))⁻¹) * hBoth

/-- The weighted connection preserves each original Gauss row. -/
private theorem gaussConnection_weighted_preserves_row (a b c d x y : ℂ)
    (hy : -y ∈ slitPlane) (hab : ∀ k : ℤ, b-a ≠ k) (m : ℕ) :
    appellF4RowWeight a b c m * x^m *
      regularizedGaussHypergeometric (a+m) (b+m) d y =
      (π / sin (π*(b-a))) *
        (appellReflectedFactor a b d y * appellReflectedRowWeight a b c d (x,y) m -
         appellReflectedFactor b a d y * appellReflectedRowWeight b a c d (x,y) m) := by
  have ha'b' : ∀ k : ℤ, (b+(m : ℂ)) - (a+m) ≠ k := by simpa only [add_sub_add_right_eq_sub]
    using hab
  rw [regularizedGaussHypergeometric_eq_connection_inv (a+m) (b+m) d ha'b' hy,
    GaussConnection.atInfinity, add_sub_add_right_eq_sub]
  rw [show ∀ A B Z K : ℂ, Z * (K * (A-B)) = K * (Z*A - Z*B) by intros; ring]
  have hSym : appellF4RowWeight a b c m = appellF4RowWeight b a c m := by
    simp only [appellF4RowWeight]; ring
  have H := gaussConnection_weighted_reflectedRow a b c d x y
    (neg_ne_zero.mp (slitPlane_ne_zero hy)) m
  have H' := gaussConnection_weighted_reflectedRow b a c d x y
    (neg_ne_zero.mp (slitPlane_ne_zero hy)) m
  rw [H, hSym, H']

/-- Where the Pfaff and reciprocal charts overlap, the Pfaff series is the sum of the two
regularized reciprocal series with their connection factors. -/
theorem regularizedF4PfaffChart_eq_reflection (a b c d : ℂ) (hba : ∀ k : ℤ, b-a ≠ k)
    {p : ℂ × ℂ} (hφ : p ∈ appellF4PfaffDomain) (hy : -p.2 ∈ slitPlane)
    (hR : (p.1 / p.2, p.2⁻¹) ∈ appellF4Domain) :
    regularizedF4PfaffChart a b c d p = (π / sin (π*(b-a))) *
      (((-p.2)^(-a) / (Gamma b * Gamma (d-a))) *
        regularizedAppellF4 a (1+a-d) c (1+a-b) (p.1/p.2) p.2⁻¹ -
       ((-p.2)^(-b) / (Gamma a * Gamma (d-b))) *
        regularizedAppellF4 b (1+b-d) c (1+b-a) (p.1/p.2) p.2⁻¹) := by
  have hA := hasSum_regularizedAppellF4_rows a (1+a-d) c (1+a-b) hR
  have hB := hasSum_regularizedAppellF4_rows b (1+b-d) c (1+b-a) hR
  have hA' : HasSum (appellReflectedRowWeight a b c d p)
      (regularizedAppellF4 a (1+a-d) c (1+a-b) (p.1/p.2) p.2⁻¹) := by
    exact hA
  have hB' : HasSum (appellReflectedRowWeight b a c d p)
      (regularizedAppellF4 b (1+b-d) c (1+b-a) (p.1/p.2) p.2⁻¹) := by
    exact hB
  have H := ((hA'.mul_left (appellReflectedFactor a b d p.2)).sub
    (hB'.mul_left (appellReflectedFactor b a d p.2))).mul_left
      ((π : ℂ) / sin (π*(b-a)))
  have he : HasSum (fun m => appellF4RowWeight a b c m * p.1^m *
        regularizedGaussHypergeometric (a+m) (b+m) d p.2) _ :=
    H.congr_fun (gaussConnection_weighted_preserves_row a b c d p.1 p.2 hy hba)
  exact (regularizedF4PfaffChart_eq_tsum_rows a b c d hφ).symm.trans he.tsum_eq

end DLMF.Hypergeometric
