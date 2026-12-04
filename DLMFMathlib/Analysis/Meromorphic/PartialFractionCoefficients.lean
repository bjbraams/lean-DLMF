/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Analytic coefficients of rational partial fractions

A factored denominator supplies explicit polynomial cofactors. Taylor derivatives
of the cancelled rational function give every principal-part coefficient, with
polynomial division fixing the entire polynomial part. Source: Kristensson,
*Second Order Differential Equations*, Appendix C, pp. 201–202.
-/

public noncomputable section

open Complex Filter
open scoped BigOperators Topology Nat

namespace Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The denominator with the entire root factor at `i` removed, including the
leading constant. Kristensson, Appendix C, pp. 201–202. -/
@[expose] def partialFractionCofactor (c : ℂ) (a : ι → ℂ) (m : ι → ℕ) (i : ι) : Polynomial ℂ :=
  C c * ∏ j ∈ Finset.univ.erase i, (X - C (a j)) ^ m j

/-- The defining finite product of the cofactor polynomial. -/
theorem partialFractionCofactor_def (c : ℂ) (a : ι → ℂ) (m : ι → ℕ) (i : ι) :
    partialFractionCofactor c a m i =
      C c * ∏ j ∈ Finset.univ.erase i, (X - C (a j)) ^ m j := rfl

/-- Evaluation of the polynomial cofactor as a finite root product. -/
theorem eval_partialFractionCofactor (c : ℂ) (a : ι → ℂ) (m : ι → ℕ) (i : ι) (z : ℂ) :
    (partialFractionCofactor c a m i).eval z =
      c * ∏ j ∈ Finset.univ.erase i, (z - a j) ^ m j := by
  simp [partialFractionCofactor, eval_prod]

/-- The coefficient of `(z-a_i)^(-j-1)` from the Taylor derivatives of the
cancelled rational function. The mathematical principal-part range is `j<m_i`.
Kristensson, Appendix C, p. 202. -/
@[expose] def partialFractionCoefficient (p : Polynomial ℂ) (c : ℂ) (a : ι → ℂ) (m : ι → ℕ)
    (i : ι) (j : ℕ) : ℂ :=
  iteratedDeriv (m i - 1 - j)
    (fun z => p.eval z / (partialFractionCofactor c a m i).eval z) (a i) /
      (m i - 1 - j).factorial

/-- The defining derivative/factorial expression for a principal-part coefficient. -/
theorem partialFractionCoefficient_def (p : Polynomial ℂ) (c : ℂ)
    (a : ι → ℂ) (m : ι → ℕ) (i : ι) (j : ℕ) :
    partialFractionCoefficient p c a m i j = iteratedDeriv (m i - 1 - j)
      (fun z => p.eval z / (partialFractionCofactor c a m i).eval z) (a i) /
        (m i - 1 - j).factorial := rfl

/-- The highest-pole coefficient is the value of the cancelled rational function. -/
theorem partialFractionCoefficient_top (p : Polynomial ℂ) (c : ℂ)
    (a : ι → ℂ) (m : ι → ℕ) (i : ι) :
    partialFractionCoefficient p c a m i (m i - 1) =
      p.eval (a i) / (partialFractionCofactor c a m i).eval (a i) := by
  simp [partialFractionCoefficient]

/-- The cancelled rational function is analytic at the selected root because all
other root factors are nonzero there. Kristensson, Appendix C, p. 202. -/
theorem analyticAt_div_partialFractionCofactor (p : Polynomial ℂ) {c : ℂ} (hc : c ≠ 0)
    {a : ι → ℂ} (ha : Function.Injective a) (m : ι → ℕ) (i : ι) :
    AnalyticAt ℂ (fun z => p.eval z / (partialFractionCofactor c a m i).eval z) (a i) := by
  refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _)).div
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _)) ?_
  rw [eval_partialFractionCofactor]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ ?_)
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (ha h).symm

/-- The iterated derivative of a complex polynomial function is the iterated formal
derivative. -/
theorem iteratedDeriv_eval_eq (P : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => P.eval z) = fun z => (derivative^[k] P).eval z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

/-- A complex polynomial whose first `m` derivatives vanish at `a` is divisible by
`(X - a) ^ m`. -/
theorem X_sub_C_pow_dvd_of_iteratedDeriv_eq_zero {N : ℂ[X]} {a : ℂ} {m : ℕ}
    (h : ∀ k < m, iteratedDeriv k (fun z => N.eval z) a = 0) : (X - C a) ^ m ∣ N := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact dvd_zero _
  rw [← le_rootMultiplicity_iff hN]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  have := (lt_rootMultiplicity_iff_isRoot_iterate_derivative (t := a) (n := m - 1) hN).2
    fun k hk => by
      have := h k (by omega)
      rwa [iteratedDeriv_eval_eq] at this
  omega

/-- The `k`-th derivative at `a` of a polynomial written in powers of `X - a` is `k!` times
its `k`-th coefficient. -/
theorem iteratedDeriv_eval_taylorSum (a : ℂ) (m : ℕ) (b : ℕ → ℂ) {k : ℕ} (hk : k < m) :
    iteratedDeriv k (fun z => (∑ j ∈ Finset.range m, C (b j) * (X - C a) ^ j).eval z) a =
      k ! * b k := by
  rw [iteratedDeriv_eval_eq, ← factorial_smul_hasseDeriv, LinearMap.smul_apply]
  simp only [nsmul_eq_mul]
  rw [← C_eq_natCast, eval_C_mul, ← taylor_coeff]
  congr 1
  simp only [map_sum, taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C, finsetSum_coeff,
    coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd
    (Finset.mem_range.2 hk) h)]
  simp

/-- Taylor's theorem for a cancelled rational function: if `cof (a) ≠ 0`, then `p` agrees with
`cof` times the degree-`m - 1` Taylor polynomial of `p / cof` at `a` up to `(X - a) ^ m`. -/
theorem X_sub_C_pow_dvd_sub_mul_taylor (p cof : ℂ[X]) {a : ℂ} (ha : cof.eval a ≠ 0) (m : ℕ) :
    (X - C a) ^ m ∣ p - cof * ∑ k ∈ Finset.range m,
      C (iteratedDeriv k (fun z => p.eval z / cof.eval z) a / k !) * (X - C a) ^ k := by
  set g : ℂ → ℂ := fun z => p.eval z / cof.eval z
  set T : ℂ[X] := ∑ k ∈ Finset.range m, C (iteratedDeriv k g a / k !) * (X - C a) ^ k
  have hpol : ∀ P : ℂ[X], AnalyticAt ℂ (fun z => P.eval z) a := fun P =>
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _)
  have hg : AnalyticAt ℂ g a := (hpol p).div (hpol cof) ha
  have hgT : AnalyticAt ℂ (fun z => g z - T.eval z) a := hg.sub (hpol T)
  have hord : (m : ℕ∞) ≤ analyticOrderAt (fun z => g z - T.eval z) a := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hgT]
    intro k hk
    rw [iteratedDeriv_fun_sub hg.contDiffAt (hpol T).contDiffAt, iteratedDeriv_eval_taylorSum a m
      (fun k => iteratedDeriv k g a / k !) hk]
    have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
    ring
  have hprod : AnalyticAt ℂ (fun z => cof.eval z * (g z - T.eval z)) a := (hpol cof).mul hgT
  have hord2 : (m : ℕ∞) ≤ analyticOrderAt (fun z => cof.eval z * (g z - T.eval z)) a := by
    have := analyticOrderAt_mul (hpol cof) hgT
    simp only [Pi.mul_def] at this
    rw [this]
    exact hord.trans le_add_self
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hprod] at hord2
  refine X_sub_C_pow_dvd_of_iteratedDeriv_eq_zero fun k hk => ?_
  have hev : (fun z => (p - cof * T).eval z) =ᶠ[𝓝 a]
      fun z => cof.eval z * (g z - T.eval z) := by
    filter_upwards [(hpol cof).continuousAt.eventually_ne ha] with z hz
    simp only [g, eval_sub, eval_mul]
    field_simp
  rw [hev.iteratedDeriv_eq k]
  exact hord2 k hk

/-- Rational partial fractions with all coefficients given explicitly by Taylor
derivatives. The polynomial quotient fixes the polynomial part uniquely. A root with
multiplicity `m i = 0` contributes an empty principal part. Kristensson, Appendix C, pp. 201–202. -/
theorem eval_div_eval_eq_quotient_add_partialFractions (p q : Polynomial ℂ)
    {c : ℂ} (hc : c ≠ 0) {a : ι → ℂ} (ha : Function.Injective a)
    (m : ι → ℕ) (hq : q = C c * ∏ i, (X - C (a i)) ^ m i) {z : ℂ} (hz : q.eval z ≠ 0) :
    p.eval z / q.eval z = (p / q).eval z +
      ∑ i, ∑ j ∈ Finset.range (m i),
        partialFractionCoefficient p c a m i j / (z - a i) ^ (j + 1) := by
  set cof : ι → ℂ[X] := fun i => partialFractionCofactor c a m i
  set T : ι → ℂ[X] := fun i => ∑ k ∈ Finset.range (m i), C (iteratedDeriv k
    (fun z => p.eval z / (cof i).eval z) (a i) / k !) * (X - C (a i)) ^ k
  set N : ℂ[X] := p - (p / q) * q - ∑ i, cof i * T i
  have hcofa : ∀ i, (cof i).eval (a i) ≠ 0 := by
    intro i
    simp only [cof, eval_partialFractionCofactor]
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ ?_)
    exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (ha h).symm
  have hqcof : ∀ i, q = cof i * (X - C (a i)) ^ m i := by
    intro i
    rw [hq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [cof, partialFractionCofactor]
    ring
  have hdvd_cof : ∀ i k, k ≠ i → (X - C (a i)) ^ m i ∣ cof k := by
    intro i k hki
    simp only [cof, partialFractionCofactor]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨Ne.symm hki,
      Finset.mem_univ i⟩)) _
  have hdvd : ∀ i, (X - C (a i)) ^ m i ∣ N := by
    intro i
    have hN : N = (p - cof i * T i) - ((p / q) * q + ∑ k ∈ Finset.univ.erase i, cof k * T k) := by
      simp only [N]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    rw [hN]
    refine dvd_sub (X_sub_C_pow_dvd_sub_mul_taylor p (cof i) (hcofa i) (m i))
      (dvd_add ((hqcof i).symm ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        (Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left (hdvd_cof i k
          (Finset.ne_of_mem_erase hk)) _))
  have hprod : ∏ i, (X - C (a i)) ^ m i ∣ N :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij =>
      ((pairwise_coprime_X_sub_C ha hij).pow)) fun i _ => hdvd i
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (C_ne_zero.2 hc) (Monic.ne_zero (monic_prod_of_monic _ _ fun i _ =>
      (monic_X_sub_C (a i)).pow (m i)))
  have hcof0 : ∀ i, cof i ≠ 0 := fun i h => hq0 (by rw [hqcof i, h, zero_mul])
  have hT : ∀ i, (T i).degree < ((X - C (a i)) ^ m i).degree := by
    intro i
    rw [degree_pow, degree_X_sub_C, nsmul_one, ← mem_degreeLT]
    refine Submodule.sum_mem _ fun k hk => mem_degreeLT.2 ?_
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_pow, degree_X_sub_C, nsmul_one]
    calc (C (iteratedDeriv k (fun z => p.eval z / (cof i).eval z) (a i) / k !)).degree + k
        ≤ 0 + k := by gcongr; exact degree_C_le
      _ < m i := by rw [zero_add]; exact_mod_cast Finset.mem_range.1 hk
  have hNdeg : N.degree < q.degree := by
    have hNe : N = p % q - ∑ i, cof i * T i := by
      simp only [N]
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm]
    rw [degree_eq_natDegree hq0, ← mem_degreeLT, hNe]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · rw [mem_degreeLT, ← degree_eq_natDegree hq0]
      exact EuclideanDomain.mod_lt p hq0
    · rw [mem_degreeLT, ← degree_eq_natDegree hq0, hqcof i, degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.2 (hcof0 i)) (hT i)
  have hN0 : N = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ?_ hNdeg
    rw [hq]
    exact (C_mul_dvd hc).2 hprod
  have hpz : p.eval z = (p / q).eval z * q.eval z + ∑ i, (cof i).eval z * (T i).eval z := by
    have h := congrArg (eval z) (sub_eq_zero.1 hN0)
    simpa [N, eval_finsetSum, sub_eq_iff_eq_add, add_comm] using h
  have hterm : ∀ i, (cof i).eval z * (T i).eval z / q.eval z =
      ∑ j ∈ Finset.range (m i), partialFractionCoefficient p c a m i j / (z - a i) ^ (j + 1) := by
    intro i
    have hqz : q.eval z = (cof i).eval z * (z - a i) ^ m i := by
      rw [hqcof i]; simp
    have hc0 : (cof i).eval z ≠ 0 := fun h => hz (by rw [hqz, h, zero_mul])
    have hw0 : (z - a i) ^ m i ≠ 0 := fun h => hz (by rw [hqz, h, mul_zero])
    rw [hqz, mul_div_mul_left _ _ hc0]
    simp only [T, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      Finset.sum_div]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [partialFractionCoefficient_def]
    have hsplit : (z - a i) ^ m i = (z - a i) ^ (m i - 1 - j) * (z - a i) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hne : (z - a i) ^ (m i - 1 - j) ≠ 0 := by
      rw [hsplit] at hw0; exact left_ne_zero_of_mul hw0
    rw [hsplit, mul_comm ((z - a i) ^ (m i - 1 - j)), mul_div_mul_right _ _ hne]
  rw [hpz, add_div, mul_div_assoc, div_self hz, mul_one, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- Once the polynomial quotient is fixed, the principal-part coefficients are
unique at all the distinct poles. Kristensson, Appendix C, p. 201. -/
theorem existsUnique_partialFractionCoefficients (p q : Polynomial ℂ)
    {c : ℂ} (hc : c ≠ 0) {a : ι → ℂ} (ha : Function.Injective a)
    (m : ι → ℕ) (hq : q = C c * ∏ i, (X - C (a i)) ^ m i) :
    ∃! b : (i : ι) → Fin (m i) → ℂ, ∀ z : ℂ, q.eval z ≠ 0 →
      p.eval z / q.eval z = (p / q).eval z +
        ∑ i, ∑ j : Fin (m i), b i j / (z - a i) ^ (j.val + 1) := by
  set b₀ : (i : ι) → Fin (m i) → ℂ := fun i j => partialFractionCoefficient p c a m i j
  have hb₀ : ∀ z : ℂ, q.eval z ≠ 0 → p.eval z / q.eval z = (p / q).eval z +
      ∑ i, ∑ j : Fin (m i), b₀ i j / (z - a i) ^ (j.val + 1) := by
    intro z hz
    rw [eval_div_eval_eq_quotient_add_partialFractions p q hc ha m hq hz]
    simp only [b₀, Finset.sum_range (fun j => partialFractionCoefficient p c a m _ j /
      (z - a _) ^ (j + 1))]
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  -- the polynomial numerator attached to a coefficient family
  set P : ((i : ι) → Fin (m i) → ℂ) → ℂ[X] := fun b => ∑ i, ∑ j : Fin (m i),
    C (b i (Fin.rev j)) * (X - C (a i)) ^ j.1 * ∏ k ∈ Finset.univ.erase i, (X - C (a k)) ^ m k
  have hPeval : ∀ (b : (i : ι) → Fin (m i) → ℂ) (z : ℂ), q.eval z ≠ 0 →
      c * (P b).eval z = q.eval z * ∑ i, ∑ j : Fin (m i), b i j / (z - a i) ^ (j.val + 1) := by
    intro b z hz
    rw [hq, Finset.mul_sum]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_prod,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Fintype.sum_congr _ _ fun j => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    have hzi : z - a i ≠ 0 := by
      intro h
      apply hz
      rw [hq, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [eval_pow, eval_sub, eval_X, eval_C, h, zero_pow (Fin.pos j).ne']), mul_zero]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hsplit : (z - a i) ^ m i = (z - a i) ^ (m i - (j.1 + 1)) * (z - a i) ^ (j.1 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    field_simp
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (C_ne_zero.2 hc) (Monic.ne_zero (monic_prod_of_monic _ _ fun i _ =>
      (monic_X_sub_C (a i)).pow (m i)))
  have hPP : P b = P b₀ := by
    refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun z hz => ?_)
      (finite_setOfPred_isRoot hq0).infinite_compl)
    have hz' : q.eval z ≠ 0 := hz
    have h1 := hPeval b z hz'
    have h2 := hPeval b₀ z hz'
    have hs := add_left_cancel ((hb z hz').symm.trans (hb₀ z hz'))
    have : c * (P b).eval z = c * (P b₀).eval z := by rw [h1, h2, hs]
    exact mul_left_cancel₀ hc this
  have hdeg : ∀ (b : (i : ι) → Fin (m i) → ℂ), ∀ i ∈ Finset.univ, ∀ j,
      (C (b i (Fin.rev j))).degree < (X - C (a i)).degree := by
    intro b i _ j
    rw [degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  obtain ⟨-, hr⟩ := quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique (s := Finset.univ)
    (g := fun i => X - C (a i)) (n := m) (q₁ := 0) (q₂ := 0)
    (fun i _ => monic_X_sub_C (a i)) (fun i _ j _ hij => pairwise_coprime_X_sub_C ha hij)
    (hdeg b) (hdeg b₀) (by simp only [zero_mul, zero_add]; exact hPP)
  funext i j
  have := congrFun (hr i (Finset.mem_univ i)) (Fin.rev j)
  simp only [Fin.rev_rev] at this
  exact C_inj.1 this


/-- The proper rational remainder tends to zero at infinity in every complex
direction, including constant denominators. Kristensson, Appendix C, p. 201. -/
theorem tendsto_eval_mod_div_eval_cobounded (p : Polynomial ℂ) {q : Polynomial ℂ}
    (hq : q ≠ 0) :
    Tendsto (fun z : ℂ => (p % q).eval z / q.eval z) (Bornology.cobounded ℂ) (𝓝 0) :=
  (isLittleO_cobounded_of_degree_lt (EuclideanDomain.mod_lt p hq)).tendsto_div_nhds_zero

end Polynomial
