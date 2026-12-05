/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.GeneratingFunctions
import DLMF.NumberTheory.Additive
import DLMF.NumberTheory.ThetaFourthPowerLambert
import DLMFMathlib.Analysis.Complex.ScalarSeries
import DLMF.NumberTheory.ThetaSquareLambert
import DLMF.QSeries.RamanujanPsi
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Representations by the form x²+2y²

The additional binary quadratic representation formula in Andrews, Askey and Roy,
*Special Functions*, Theorem 10.6.1. Signs are counted and coordinates are ordered.
The four-square formula follows by extracting coefficients from the fourth power
of the theta series and removing the divisors divisible by four.

## Main definitions

* `sumSquareTwiceSquareCount`: the number of signed ordered integer representations by x²+2y².

## Main results

* `finite_sumSquareTwiceSquare_representations`: the representation type of a fixed nonnegative
  integer is finite.
* `sumSquareTwiceSquareCount_zero`: zero has one signed ordered representation.
* `sumSquareTwiceSquareCount_eq_divisor_classes`: the divisor-class formula for x²+2y².
* `sumSquaresCount_four_eq_sum_divisors_not_dvd_four`: Jacobi's four-square divisor formula with all
  multiples of four excluded.
-/

public section

open scoped Classical
open Finset ArithmeticFunction DLMF.QSeries

noncomputable section

namespace DLMF.NumberTheory

/-- The number of signed ordered integer representations by x²+2y².
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
@[expose]
def sumSquareTwiceSquareCount (n : ℕ) : ℕ :=
  Nat.card {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n}

/-- The representation-type cardinal defining the count. -/
theorem sumSquareTwiceSquareCount_def (n : ℕ) :
    sumSquareTwiceSquareCount n =
      Nat.card {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n} := rfl

/-- The representation type of a fixed nonnegative integer is finite.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
theorem finite_sumSquareTwiceSquare_representations (n : ℕ) :
    Finite {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n} := by
  let I := Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  have : Finite I := (Set.finite_Icc _ _).to_subtype
  have bound {x : ℤ} (hx : x ^ 2 ≤ (n : ℤ)) : x ∈ I := by
    refine ⟨?_, ?_⟩
    · by_contra! h
      have hn : 0 ≤ (n : ℤ) := by positivity
      nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x - 1 by omega)]
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x - 1 by omega)]
  let embed (v : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n}) : I × I :=
    (⟨v.1.1, bound (by nlinarith [v.2, sq_nonneg v.1.2])⟩,
      ⟨v.1.2, bound (by nlinarith [v.2, sq_nonneg v.1.1, sq_nonneg v.1.2])⟩)
  refine Finite.of_injective embed fun a b h => Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun p : I × I => p.1.val) h
  · exact congrArg (fun p : I × I => p.2.val) h

/-- Zero has one signed ordered representation. Andrews–Askey–Roy,
*Special Functions*, §10.6. -/
theorem sumSquareTwiceSquareCount_zero : sumSquareTwiceSquareCount 0 = 1 := by
  rw [sumSquareTwiceSquareCount_def, Nat.card_eq_one_iff_unique]
  let origin : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (0 : ℕ)} := ⟨(0, 0), by norm_num⟩
  have eq_origin (v : {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (0 : ℕ)}) : v = origin := by
    have hv : v.val.1 ^ 2 + 2 * v.val.2 ^ 2 = 0 := by
      simpa only [Int.natCast_zero] using v.property
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have h : v.val.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.val.1, sq_nonneg v.val.2]
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    · have h : v.val.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.val.1, sq_nonneg v.val.2]
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
  exact ⟨⟨fun a b => (eq_origin a).trans (eq_origin b).symm⟩, ⟨origin⟩⟩

/-! ### The generating function `ϑ(x) ϑ(x²)` and its Lambert series -/

namespace TwiceSquare

/-- `∑_{a ∈ ℤ} r^{|a|²}` converges for `0 ≤ r < 1`. -/
private lemma summable_int_pow_natAbs_sq {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun a : ℤ => r ^ (a.natAbs ^ 2) := by
  have hg := summable_geometric_of_lt_one hr0 hr
  have hb : ∀ n : ℕ, r ^ (n ^ 2) ≤ r ^ n := fun n =>
    pow_le_pow_of_le_one hr0 hr.le (by nlinarith)
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine hg.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    simpa using hb n
  · refine (summable_nat_add_iff 1 |>.mpr hg).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]; exact hb (n + 1)

/-- `ϑ(y) = ∑_{a ∈ ℤ} y^{a²}` for `|y| < 1`. -/
private lemma hasSum_int_jacobiThetaSeries {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun a : ℤ => y ^ (a.natAbs ^ 2)) (jacobiThetaSeries y) := by
  have hs : Summable fun m : ℕ => y ^ ((m + 1) ^ 2) := by
    refine (summable_geometric_of_lt_one (norm_nonneg y) hy).of_norm_bounded fun m => ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg y) hy.le (by nlinarith)
  have h1 : HasSum (fun n : ℕ => y ^ ((n : ℤ).natAbs ^ 2))
      (1 + ∑' m : ℕ, y ^ ((m + 1) ^ 2)) := by
    simpa using hs.hasSum.zero_add (f := fun n : ℕ => y ^ (n ^ 2))
  have h2 : HasSum (fun n : ℕ => y ^ ((-((n : ℤ) + 1)).natAbs ^ 2))
      (∑' m : ℕ, y ^ ((m + 1) ^ 2)) := by
    refine hs.hasSum.congr_fun fun n => ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun a : ℤ => y ^ (a.natAbs ^ 2)) h1 h2
  rw [jacobiThetaSeries, two_mul, ← add_assoc]
  exact h3

/-- The fibre of `(a, b) ↦ |a|² + 2|b|²` over `n` is the representation type of `n`. -/
private def fiberEquiv (n : ℕ) :
    {p : ℤ × ℤ // p.1.natAbs ^ 2 + 2 * p.2.natAbs ^ 2 = n} ≃
      {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = n} :=
  Equiv.subtypeEquivRight fun p => by
    rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]
    exact_mod_cast Iff.rfl

/-- `ϑ(x) ϑ(x²) = ∑ R(n) xⁿ`, with `R(n)` the number of representations by `a² + 2b²`. -/
private theorem hasSum_sumSquareTwiceSquareCount {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (sumSquareTwiceSquareCount n : ℂ) * x ^ n)
      (jacobiThetaSeries x * jacobiThetaSeries (x ^ 2)) := by
  have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg x]
  have hn : ∀ {y : ℂ}, ‖y‖ < 1 → Summable fun a : ℤ => ‖y ^ (a.natAbs ^ 2)‖ := fun hy => by
    simpa only [norm_pow] using summable_int_pow_natAbs_sq (norm_nonneg _) hy
  set N : ℤ × ℤ → ℕ := fun p => p.1.natAbs ^ 2 + 2 * p.2.natAbs ^ 2 with hN
  have hs1 := summable_mul_of_summable_norm (hn hx) (hn hx2)
  have hprod := (hasSum_int_jacobiThetaSeries hx).mul (hasSum_int_jacobiThetaSeries hx2) hs1
  have hprod' : HasSum (fun p : ℤ × ℤ => x ^ N p)
      (jacobiThetaSeries x * jacobiThetaSeries (x ^ 2)) := by
    refine hprod.congr_fun fun p => ?_
    simp only [hN, ← pow_mul, ← pow_add]
  have hsig := (Equiv.sigmaFiberEquiv N).hasSum_iff.mpr hprod'
  refine hsig.sigma fun n => ?_
  have := finite_sumSquareTwiceSquare_representations n
  have : Finite {p : ℤ × ℤ // N p = n} := Finite.of_equiv _ (fiberEquiv n).symm
  let := Fintype.ofFinite {p : ℤ × ℤ // N p = n}
  have hc : ((fun p => x ^ N p) ∘ ⇑(Equiv.sigmaFiberEquiv N)) ∘ (Sigma.mk n) =
      fun _ => x ^ n := by
    funext p; simp [p.2]
  rw [show (fun c => ((fun p => x ^ N p) ∘ ⇑(Equiv.sigmaFiberEquiv N)) ⟨n, c⟩) =
    fun _ => x ^ n from hc]
  convert hasSum_fintype (fun _ : {p : ℤ × ℤ // N p = n} => x ^ n) using 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sumSquareTwiceSquareCount_def,
    ← Nat.card_congr (fiberEquiv n), Nat.card_eq_fintype_card]

/-- `(w;q)_∞` as an unconditional product. -/
private lemma hasProd_qPochhammerInf' (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ => 1 - w * q ^ k) (qPochhammerInf w q) :=
  (multipliable_one_sub_mul_pow hq).hasProd

/-- `|x²| < 1` for `|x| < 1`. -/
private lemma norm_sq_lt_one {x : ℂ} (hx : ‖x‖ < 1) : ‖x ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg x]

/-- Even/odd splitting `(w;q)_∞ = (w;q²)_∞ (wq;q²)_∞`. -/
private lemma qPochhammerInf_eq_mul_sq (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf w q = qPochhammerInf w (q ^ 2) * qPochhammerInf (w * q) (q ^ 2) := by
  have h2 := norm_sq_lt_one hq
  refine (hasProd_qPochhammerInf' w hq).unique ?_
  refine HasProd.even_mul_odd ?_ ?_
  · convert hasProd_qPochhammerInf' w h2 using 2 with k; rw [pow_mul]
  · convert hasProd_qPochhammerInf' (w * q) h2 using 2 with k; rw [pow_succ, pow_mul]; ring

/-- `(w;q)_∞ (-w;q)_∞ = (w²;q²)_∞`. -/
private lemma qPochhammerInf_mul_neg (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf w q * qPochhammerInf (-w) q = qPochhammerInf (w ^ 2) (q ^ 2) := by
  refine ((hasProd_qPochhammerInf' w hq).mul (hasProd_qPochhammerInf' (-w) hq)).unique ?_
  convert hasProd_qPochhammerInf' (w ^ 2) (norm_sq_lt_one hq) using 2 with k
  rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

/-- `1 + Qᵏ ≠ 0` for `|Q| < 1` and every integer `k`. -/
private lemma one_add_zpow_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℤ) :
    1 + Q ^ k ≠ 0 := by
  intro h
  have h1 : Q ^ k = -1 := by linear_combination h
  have h2 : ‖Q‖ ^ k = 1 := by rw [← norm_zpow, h1, norm_neg, norm_one]
  have hk : k = 0 := by
    rcases (zpow_eq_one_iff_right₀ (norm_nonneg Q) hQ.ne).mp h2 with hk
    exact hk
  rw [hk, zpow_zero] at h1
  norm_num at h1

/-- `(c;Q)_k (1 - cQᵏ) = (1 - c) (cQ;Q)_k`. -/
private lemma qPochhammer_mul_one_sub (c Q : ℂ) (k : ℕ) :
    qPochhammer c Q k * (1 - c * Q ^ k) = (1 - c) * qPochhammer (c * Q) Q k := by
  induction k with
  | zero => simp [qPochhammer_zero]
  | succ k ih =>
    rw [qPochhammer_succ, qPochhammer_succ, ← mul_assoc, ← ih]
    ring

/-- `(-Qᵉ;Q)_k ≠ 0` for `0 < |Q| < 1`. -/
private lemma qPochhammer_neg_ne_zero {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (e : ℤ)
    (k : ℕ) :
    qPochhammer (-Q ^ e) Q k ≠ 0 := by
  rw [qPochhammer_eq_prod, prod_ne_zero_iff]
  intro j _
  rw [show 1 - -Q ^ e * Q ^ j = 1 + Q ^ (e + j) by rw [zpow_add₀ hQ0]; simp]
  exact one_add_zpow_ne_zero hQ _

/-- `(-1;Q)_n / (-Q;Q)_n = 2/(1 + Qⁿ)` for every integer `n`. -/
private lemma qPochhammerInt_ratio {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (n : ℤ) :
    qPochhammerInt (-1) Q n / qPochhammerInt (-Q) Q n = 2 / (1 + Q ^ n) := by
  have hn := one_add_zpow_ne_zero hQ n
  rcases n with m | m
  · have h := qPochhammer_mul_one_sub (-1) Q m
    have hne : qPochhammer (-Q) Q m ≠ 0 := by
      simpa using qPochhammer_neg_ne_zero hQ0 hQ 1 m
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at hn ⊢
    simp only [qPochhammerInt]
    rw [div_eq_div_iff hne hn]
    rw [show -1 * Q = -Q by ring] at h
    linear_combination h
  · set c : ℂ := -Q ^ (-(m + 1 : ℤ)) with hc
    have h := qPochhammer_mul_one_sub c Q (m + 1)
    have hne : qPochhammer c Q (m + 1) ≠ 0 := qPochhammer_neg_ne_zero hQ0 hQ _ _
    have hne' : qPochhammer (c * Q) Q (m + 1) ≠ 0 := by
      rw [hc, show -Q ^ (-(m + 1 : ℤ)) * Q = -Q ^ (-(m + 1 : ℤ) + 1) by
        rw [zpow_add_one₀ hQ0]; ring]
      exact qPochhammer_neg_ne_zero hQ0 hQ _ _
    have hcQ : c * Q ^ (m + 1) = -1 := by
      rw [hc, ← zpow_natCast, neg_mul, ← zpow_add₀ hQ0]; push_cast; simp
    rw [hcQ] at h
    have hneg : Int.negSucc m = -(m + 1 : ℤ) := rfl
    simp only [qPochhammerInt]
    rw [hneg] at hn ⊢
    rw [show -1 * Q ^ (-(m + 1 : ℤ)) = c by rw [hc]; ring,
      show -Q * Q ^ (-(m + 1 : ℤ)) = c * Q by rw [hc]; ring]
    rw [inv_div_inv, div_eq_div_iff hne hn]
    rw [show 1 + Q ^ (-(m + 1 : ℤ)) = 1 - c by rw [hc]; ring]
    linear_combination -h

/-- The product side: `ϑ(x) ϑ(x²)` as the `₁ψ₁` product quotient with base `x⁴`. -/
private lemma jacobiThetaSeries_mul_eq_quotient {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    jacobiThetaSeries x * jacobiThetaSeries (x ^ 2) =
      qPochhammerInf (x ^ 4) (x ^ 4) * qPochhammerInf (x ^ 4) (x ^ 4) *
          qPochhammerInf (-x) (x ^ 4) * qPochhammerInf (-x ^ 3) (x ^ 4) /
        (qPochhammerInf (-x ^ 4) (x ^ 4) * qPochhammerInf (-x ^ 4) (x ^ 4) *
          qPochhammerInf x (x ^ 4) * qPochhammerInf (x ^ 3) (x ^ 4)) := by
  have hx2 := norm_sq_lt_one hx
  have hx4 : ‖x ^ 4‖ < 1 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact norm_sq_lt_one hx2
  rw [jacobiThetaSeries_eq_qPochhammerInf hx0 hx,
    jacobiThetaSeries_eq_qPochhammerInf (pow_ne_zero 2 hx0) hx2]
  have e4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [e4]
  -- relations
  have sA := qPochhammerInf_eq_mul_sq (-x) hx2
  have sC := qPochhammerInf_eq_mul_sq x hx2
  have sH := qPochhammerInf_eq_mul_sq (-x ^ 2) hx2
  rw [e4, show -x * x ^ 2 = -x ^ 3 by ring] at sA
  rw [e4, show x * x ^ 2 = x ^ 3 by ring] at sC
  rw [e4, show -x ^ 2 * x ^ 2 = -x ^ 4 by ring] at sH
  have mGH := qPochhammerInf_mul_neg (x ^ 2) hx2
  rw [e4] at mGH
  have mCA := qPochhammerInf_mul_neg x hx2
  rw [e4] at mCA
  have hE := euler_qPochhammerInf_odd hx2
  rw [e4] at hE
  have nM := qPochhammerInf_ne_zero_of_norm_lt_one (w := -x ^ 4) (by rwa [norm_neg]) hx4
  have nC := qPochhammerInf_ne_zero_of_norm_lt_one hx hx4
  have nD := qPochhammerInf_ne_zero_of_norm_lt_one (w := x ^ 3)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)) hx4
  rw [eq_div_iff (by simp [nM, nC, nD])]
  set G := qPochhammerInf (x ^ 2) (x ^ 2)
  set A2 := qPochhammerInf (-x) (x ^ 2)
  set P := qPochhammerInf (x ^ 4) (x ^ 4)
  set E := qPochhammerInf (-x ^ 2) (x ^ 4)
  set M := qPochhammerInf (-x ^ 4) (x ^ 4)
  linear_combination -G * A2 ^ 2 * P * E ^ 2 * M ^ 2 * sC + G * A2 * P * E ^ 2 * M ^ 2 * mCA +
    G * A2 * P * E * M * hE - G * A2 * P * sH + A2 * P * mGH + P * P * sA

/-- `1 + x^{4k} ≠ 0` for `|x| < 1`. -/
private lemma one_add_pow_four_ne_zero {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) : 1 + x ^ (4 * k) ≠ 0 := by
  have hx4 : ‖x ^ 4‖ < 1 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact norm_sq_lt_one (norm_sq_lt_one hx)
  have := one_add_zpow_ne_zero hx4 (k : ℤ)
  rwa [zpow_natCast, ← pow_mul] at this

/-- `∑_{k≥0} 2x^{jk}/(1 + x^{4k})` converges for `|x| < 1`, `j ≥ 1`. -/
private lemma summable_two_pow_div_four {x : ℂ} (hx : ‖x‖ < 1) {j : ℕ} (hj : 1 ≤ j) :
    Summable fun k : ℕ => 2 * x ^ (j * k) / (1 + x ^ (4 * k)) := by
  rw [← summable_nat_add_iff 1]
  have hpos : 0 < 1 - ‖x‖ ^ 4 := by
    have := pow_lt_one₀ (norm_nonneg x) hx (by norm_num : (4 : ℕ) ≠ 0); linarith
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (2 / (1 - ‖x‖ ^ 4))) fun n => ?_
  have h1 : ‖x‖ ^ (4 * (n + 1)) ≤ ‖x‖ ^ 4 :=
    pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega)
  have h2 := norm_sub_norm_le (1 : ℂ) (-x ^ (4 * (n + 1)))
  rw [sub_neg_eq_add, norm_neg, norm_one, norm_pow] at h2
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  calc 2 * ‖x‖ ^ (j * (n + 1)) ≤ 2 * ‖x‖ ^ n := by
        have : ‖x‖ ^ (j * (n + 1)) ≤ ‖x‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg x) hx.le (by nlinarith)
        linarith
    _ = 2 / (1 - ‖x‖ ^ 4) * ‖x‖ ^ n * (1 - ‖x‖ ^ 4) := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- The bilateral terms at nonnegative indices. -/
private lemma two_div_zpow_natCast {x : ℂ} (n : ℕ) :
    2 / (1 + (x ^ 4) ^ (n : ℤ)) * x ^ (n : ℤ) = 2 * x ^ (1 * n) / (1 + x ^ (4 * n)) := by
  rw [zpow_natCast, zpow_natCast, ← pow_mul, one_mul]; ring

/-- The bilateral terms at negative indices. -/
private lemma two_div_zpow_neg {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) (n : ℕ) :
    2 / (1 + (x ^ 4) ^ (-(n : ℤ))) * x ^ (-(n : ℤ)) = 2 * x ^ (3 * n) / (1 + x ^ (4 * n)) := by
  have h1 := one_add_pow_four_ne_zero hx n
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← pow_mul]
  have hxn : x ^ n ≠ 0 := pow_ne_zero _ hx0
  rw [show 4 * n = n + 3 * n by ring, pow_add] at h1 ⊢
  have hx3 : x ^ (3 * n) ≠ 0 := pow_ne_zero _ hx0
  have e : 1 + (x ^ n * x ^ (3 * n))⁻¹ = (1 + x ^ n * x ^ (3 * n)) / (x ^ n * x ^ (3 * n)) := by
    field_simp; ring
  rw [e, div_div_eq_mul_div]
  field_simp

/-- `∑_{n∈ℤ} 2xⁿ/(1 + x^{4n}) = ϑ(x) ϑ(x²)` (from `₁ψ₁` with base `x⁴`). -/
private lemma hasSum_int_two_pow_div_four {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℤ => 2 / (1 + (x ^ 4) ^ n) * x ^ n)
      (jacobiThetaSeries x * jacobiThetaSeries (x ^ 2)) := by
  have hQ : ‖x ^ 4‖ < 1 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact norm_sq_lt_one (norm_sq_lt_one hx)
  have hQ0 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx0
  have hsum : Summable (fun n : ℤ => 2 / (1 + (x ^ 4) ^ n) * x ^ n) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [two_div_zpow_natCast] using summable_two_pow_div_four hx le_rfl,
      by simpa only [two_div_zpow_neg hx0 hx] using
        summable_two_pow_div_four hx (by norm_num : 1 ≤ 3)⟩
  convert hsum.hasSum using 1
  have h := ramanujan_1psi1_of_regular (a := -1) (b := -x ^ 4) (z := x) hQ0 hQ
    (by norm_num) (fun n h => by
      have := congrArg norm h
      rw [norm_neg, norm_one, norm_pow] at this
      exact absurd this.symm (pow_lt_one₀ (norm_nonneg _) hQ (Nat.succ_ne_zero n)).ne)
    (fun n h => by
      have := norm_mul_pow_lt_one (w := -x ^ 4) (by rwa [norm_neg]) hQ n
      rw [h, norm_one] at this
      exact lt_irrefl _ this)
    ⟨by
      rw [neg_div_neg_eq, div_one, norm_pow]
      have h0 := norm_pos_iff.mpr hx0
      have : ‖x‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
      nlinarith, hx⟩
  have hratio : ∀ n : ℤ, qPochhammerInt (-1) (x ^ 4) n / qPochhammerInt (-x ^ 4) (x ^ 4) n *
      x ^ n = 2 / (1 + (x ^ 4) ^ n) * x ^ n := fun n => by
    rw [qPochhammerInt_ratio hQ0 hQ n]
  simp only [hratio] at h
  rw [h, jacobiThetaSeries_mul_eq_quotient hx0 hx]
  have e1 : -x ^ 4 / -1 = x ^ 4 := by ring
  have e2 : -1 * x = -x := by ring
  have e3 : x ^ 4 / -x = -x ^ 3 := by field_simp
  have e4 : x ^ 4 / -1 = -x ^ 4 := by ring
  have e5 : -x ^ 4 / -x = x ^ 3 := by field_simp
  rw [e1, e2, e3, e4, e5]

/-- `ϑ(x) ϑ(x²) - 1 = 2 ∑_{m≥1} (x^m + x^{3m})/(1 + x^{4m})` for `0 < |x| < 1`. -/
private lemma hasSum_theta_mul_lambert {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ => 2 * ((x ^ (m + 1) + x ^ (3 * (m + 1))) / (1 + x ^ (4 * (m + 1)))))
      (jacobiThetaSeries x * jacobiThetaSeries (x ^ 2) - 1) := by
  have h := (hasSum_int_two_pow_div_four hx0 hx).nat_add_neg
  have h0 : (2 : ℂ) / (1 + (x ^ 4) ^ (0 : ℤ)) * x ^ (0 : ℤ) = 1 := by norm_num
  simp only [two_div_zpow_neg hx0 hx, two_div_zpow_natCast, h0] at h
  have h' := (hasSum_nat_add_iff' 1).mpr (h.congr_fun fun n => by ring :
    HasSum (fun n : ℕ => 2 * (x ^ n + x ^ (3 * n)) / (1 + x ^ (4 * n))) _)
  convert h' using 1
  · funext m; ring
  · simp; ring

/-- The part `[d ≡ r] - [d ≡ r + 4] (mod 8)` of the character `χ₋₈`. -/
private def chiPart (r d : ℕ) : ℂ := (if d % 8 = r then 1 else 0) - (if d % 8 = r + 4 then 1 else 0)

/-- `chiPart r (4k + r) = (-1)ᵏ` for `r < 4`. -/
private lemma chiPart_four_mul_add {r : ℕ} (hr : r < 4) (k : ℕ) :
    chiPart r (4 * k + r) = (-1) ^ k := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, pow_mul]
    have h1 : (4 * (2 * j) + r) % 8 = r := by omega
    simp [chiPart, h1]
  · have h1 : (4 * (2 * j + 1) + r) % 8 = r + 4 := by omega
    rw [pow_succ, pow_mul]
    simp [chiPart, h1]

/-- `∑_{d≥0} chiPart r d · y^d = y^r/(1 + y⁴)` for `r < 4`, `|y| < 1`. -/
private lemma hasSum_chiPart_mul_pow {r : ℕ} (hr : r < 4) {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun d : ℕ => chiPart r d * y ^ d) (y ^ r / (1 + y ^ 4)) := by
  have hy4 : ‖-y ^ 4‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
  have hg := (hasSum_geometric_of_norm_lt_one hy4).mul_left (y ^ r)
  have hinj : Function.Injective fun k : ℕ => 4 * k + r := fun a b h => by simp at h; omega
  rw [← hinj.hasSum_iff]
  · convert hg using 1
    · funext k
      simp only [Function.comp_apply, chiPart_four_mul_add hr]
      rw [neg_pow, pow_add, pow_mul]; ring
    · rw [sub_neg_eq_add, div_eq_mul_inv]
  · intro d hd
    have h1 : d % 8 ≠ r := fun h => hd ⟨d / 4, by simp only; omega⟩
    have h2 : d % 8 ≠ r + 4 := fun h => hd ⟨d / 4, by simp only; omega⟩
    simp [chiPart, h1, h2]

/-- The character `χ₋₈`: `+1` on `d ≡ 1, 3`, `-1` on `d ≡ 5, 7 (mod 8)`, else `0`. -/
private def chiEight (d : ℕ) : ℂ := chiPart 1 d + chiPart 3 d

/-- `∑_{d≥0} χ₋₈(d) y^d = (y + y³)/(1 + y⁴)` for `|y| < 1`. -/
private lemma hasSum_chiEight_mul_pow {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun d : ℕ => chiEight d * y ^ d) ((y + y ^ 3) / (1 + y ^ 4)) := by
  have := (hasSum_chiPart_mul_pow (by norm_num : 1 < 4) hy).add
    (hasSum_chiPart_mul_pow (by norm_num : 3 < 4) hy)
  convert this using 1
  · funext d; simp only [chiEight]; ring
  · ring

/-- `∑_{d ∣ n} χ₋₈(d)` as the divisor-class count of the statement. -/
private lemma sum_divisors_chiEight (n : ℕ) :
    ∑ d ∈ n.divisors, chiEight d =
      ((n.divisors.filter fun d => d % 8 = 1).card : ℂ) +
        (n.divisors.filter fun d => d % 8 = 3).card -
        (n.divisors.filter fun d => d % 8 = 5).card -
        (n.divisors.filter fun d => d % 8 = 7).card := by
  simp only [chiEight, chiPart, sum_add_distrib, sum_sub_distrib, sum_boole]
  norm_num
  ring

/-- The Lambert series `∑_{m≥1} (x^m + x^{3m})/(1 + x^{4m})` regrouped by divisors. -/
private lemma exists_hasSum_lambert_chiEight {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ A : ℂ, HasSum (fun m : ℕ => (x ^ (m + 1) + x ^ (3 * (m + 1))) /
        (1 + x ^ (4 * (m + 1)))) A ∧
      HasSum (fun n : ℕ => (∑ d ∈ (n + 1).divisors, chiEight d) * x ^ (n + 1)) A := by
  set F : ℕ+ × ℕ+ → ℂ := fun c => chiEight c.2 * x ^ ((c.1 : ℕ) * c.2) with hF
  have hsF : Summable F := by
    have hr : ‖(‖x‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg x)]
    refine Summable.of_norm_bounded (by simpa using summable_prod_mul_pow 0 hr) fun c => ?_
    simp only [hF, norm_mul, norm_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    simp only [chiEight, chiPart]
    split_ifs <;> norm_num <;> omega
  obtain ⟨A, hA⟩ := hsF
  refine ⟨A, ?_, ?_⟩
  · have hfib : ∀ m : ℕ+, HasSum (fun d : ℕ+ => F (m, d))
        ((x ^ (m : ℕ) + x ^ (3 * (m : ℕ))) / (1 + x ^ (4 * (m : ℕ)))) := by
      intro m
      have hy : ‖x ^ (m : ℕ)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx m.ne_zero
      have h := hasSum_chiEight_mul_pow hy
      rw [← pow_mul, ← pow_mul, mul_comm (m : ℕ) 3, mul_comm (m : ℕ) 4] at h
      have h' := (hasSum_pnat_iff (f := fun d : ℕ => chiEight d * (x ^ (m : ℕ)) ^ d)).mpr
        (by simpa [chiEight, chiPart] using h)
      simpa [hF, pow_mul] using h'
    have := hA.prod_fiberwise hfib
    exact (hasSum_pnat_iff_hasSum_succ (f := fun m : ℕ =>
      (x ^ m + x ^ (3 * m)) / (1 + x ^ (4 * m)))).mp this
  · have hS := (sigmaAntidiagonalEquivProd.hasSum_iff (f := F)).mpr hA
    have hfib : ∀ n : ℕ+, HasSum (fun p : Nat.divisorsAntidiagonal n =>
        (F ∘ sigmaAntidiagonalEquivProd) ⟨n, p⟩)
        ((∑ d ∈ (n : ℕ).divisors, chiEight d) * x ^ (n : ℕ)) := by
      intro n
      convert hasSum_fintype _ using 1
      rw [sum_mul]
      simp only [Function.comp_apply, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
        Equiv.coe_fn_mk, hF, PNat.mk_coe]
      rw [Finset.univ_eq_attach]
      rw [(n : ℕ).divisorsAntidiagonal.sum_attach
        (fun p : ℕ × ℕ => chiEight p.2 * x ^ (p.1 * p.2)),
        Nat.sum_divisorsAntidiagonal' (fun a b => chiEight b * x ^ (a * b))]
      refine sum_congr rfl fun d hd => ?_
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    have := hS.sigma hfib
    exact (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ =>
      (∑ d ∈ n.divisors, chiEight d) * x ^ n)).mp this

/-- `ϑ(z) ϑ(z²) - 1 = 2 ∑_{n≥1} (∑_{d∣n} χ₋₈(d)) zⁿ` for `|z| < 1`. -/
private lemma hasSum_theta_mul_divisors {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (if n = 0 then 0 else 2 * ∑ d ∈ n.divisors, chiEight d) * z ^ n)
      (jacobiThetaSeries z * jacobiThetaSeries (z ^ 2) - 1) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have h0 : jacobiThetaSeries 0 = 1 := by simp [jacobiThetaSeries]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, h0, mul_one, sub_self]
    convert hasSum_zero with n
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  obtain ⟨A, hA1, hA2⟩ := exists_hasSum_lambert_chiEight hz
  rw [(hasSum_theta_mul_lambert hz0 hz).unique (hA1.mul_left 2)]
  have h : HasSum (fun n : ℕ => (if n + 1 = 0 then 0 else
      2 * ∑ d ∈ (n + 1).divisors, chiEight d) * z ^ (n + 1)) (2 * A) :=
    (hA2.mul_left 2).congr_fun fun n => by simp [mul_assoc]
  have h' := HasSum.zero_add
    (f := fun n : ℕ => (if n = 0 then 0 else 2 * ∑ d ∈ n.divisors, chiEight d) * z ^ n) h
  simpa only [↓reduceIte, zero_mul, zero_add] using h'

end TwiceSquare

open TwiceSquare in
/-- The divisor-class formula for x²+2y².
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1. -/
theorem sumSquareTwiceSquareCount_eq_divisor_classes {n : ℕ} (hn : 1 ≤ n) :
    (sumSquareTwiceSquareCount n : ℤ) =
      2 * (((n.divisors.filter fun d => d % 8 = 1).card : ℤ) +
        (n.divisors.filter fun d => d % 8 = 3).card -
        (n.divisors.filter fun d => d % 8 = 5).card -
        (n.divisors.filter fun d => d % 8 = 7).card) := by
  have hcd := Complex.powerSeries_coefficients_unique
    (c := fun m => if m = 0 then 0 else (sumSquareTwiceSquareCount m : ℂ))
    (d := fun m => if m = 0 then 0 else 2 * ∑ d ∈ m.divisors, chiEight d)
    (f := fun z => jacobiThetaSeries z * jacobiThetaSeries (z ^ 2) - 1)
    (fun z hz => by
      have h := (hasSum_sumSquareTwiceSquareCount hz).sub (hasSum_ite_eq 0 (1 : ℂ))
      refine h.congr_fun fun m => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp [sumSquareTwiceSquareCount_zero]
      · simp [hm])
    (fun z hz => hasSum_theta_mul_divisors hz)
  have h := congrFun hcd n
  simp only [show n ≠ 0 by omega, ↓reduceIte, sum_divisors_chiEight] at h
  exact_mod_cast h

/-- Jacobi's four-square divisor formula with all multiples of four excluded.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.6.1.
Signs and coordinate order are both counted by the canonical `sumSquaresCount`. -/
theorem sumSquaresCount_four_eq_sum_divisors_not_dvd_four {n : ℕ} (hn : 1 ≤ n) :
    sumSquaresCount 4 n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬4 ∣ d), d := by
  have hcoeff := Complex.powerSeries_coefficients_unique
    (c := fun N => (sumSquaresCount 4 N : ℂ))
    (d := fun N => (if N = 0 then 1 else 0) + 8 * (sigma 1 N : ℂ) -
        32 * (if 4 ∣ N then (sigma 1 (N / 4) : ℂ) else 0))
    (f := fun z => jacobiThetaSeries z ^ 4)
    (fun z hz => jacobiThetaSeries_pow 4 hz) (fun z hz => hasSum_jacobiThetaSeries_pow_four hz)
  have hfour : (∑ d ∈ n.divisors.filter (4 ∣ ·), d) =
      if 4 ∣ n then 4 * sigma 1 (n / 4) else 0 := by
    by_cases h : 4 ∣ n
    · rw [ite_eq_left h, sigma_one_apply, mul_sum]
      refine sum_bij (fun d _ => d / 4) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd
        refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_, ?_⟩
        · simpa only [Nat.mul_div_cancel' hd.2] using hd.1.1
        · obtain ⟨k, hk⟩ := h
          rw [hk, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
          omega
      · intro d hd e he hde
        rw [mem_filter] at hd he
        calc
          d = 4 * (d / 4) := (Nat.mul_div_cancel' hd.2).symm
          _ = 4 * (e / 4) := congrArg (4 * ·) hde
          _ = e := Nat.mul_div_cancel' he.2
      · intro d hd
        refine ⟨4 * d, mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(Nat.dvd_div_iff_mul_dvd h).mp (Nat.dvd_of_mem_divisors hd), by omega⟩,
          dvd_mul_right 4 d⟩, Nat.mul_div_cancel_left _ (by decide : 0 < 4)⟩
      · intro d hd
        exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
    · rw [ite_eq_right h, filter_false_of_mem]
      · exact sum_empty
      · intro d hd hd4
        exact h (hd4.trans (Nat.dvd_of_mem_divisors hd))
  have htotal := sum_filter_add_sum_filter_not n.divisors (4 ∣ ·) (fun d => d)
  have hc := congrFun hcoeff n
  simp only [show n ≠ 0 by omega, ↓reduceIte, zero_add, sigma_one_apply, Nat.cast_sum] at hc
  have hsplit := congrArg (fun a : ℕ => (a : ℂ)) htotal
  simp only [Nat.cast_add, Nat.cast_sum] at hsplit
  have hpart := congrArg (fun a : ℕ => (a : ℂ)) hfour
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  by_cases h : 4 ∣ n
  · simp only [h, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
      sigma_one_apply, Nat.cast_sum] at hc hpart
    linear_combination hc - 8 * hsplit + 8 * hpart
  · simp only [h, ↓reduceIte, Nat.cast_zero, Nat.cast_sum, mul_zero, sub_zero] at hc hpart
    linear_combination hc - 8 * hsplit + 8 * hpart

end DLMF.NumberTheory
