/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Polygamma
public import DLMF.Zeta.Basic.Hurwitz
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMF.Zeta.Basic.HurwitzProperties
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Hurwitz zeta special values

Special values of the Hurwitz zeta function (DLMF §25.11(v), DLMF 25.11.11–25.11.16), together
with the sums of Hurwitz zeta functions over rational parameters that they use.

## Main results

* `hurwitzZeta_one_half`: DLMF 25.11.11, `ζ(s, 1/2) = (2^s - 1) ζ(s)`.
* `hurwitzZetaComplex_nat_eq_polygamma`: polygamma values, DLMF 25.11.12.
* `hurwitzZetaComplex_zero`, `hurwitzZetaComplex_zero'`, `hurwitzZeta_zero_eq_one_half_sub`: DLMF
  25.11.13.
* `hurwitzZetaComplex_neg_nat`, `hurwitzZetaComplex_neg_nat'`: values at negative integers, DLMF
  25.11.14.
* `hurwitzZetaComplex_mul`: the multiplication formula DLMF 25.11.15.
* `hurwitzZeta_one_sub_rat`: rational parameters, DLMF 25.11.16.
* `not_hasSum_hurwitzZetaComplex_taylor_zero`: the Taylor series 25.11.10 fails at `s = 0`.

## Implementation notes

The conventions for the two Hurwitz zeta functions are described in `DLMF.Zeta.Hurwitz`.
-/

public section

open Complex Filter Set MeasureTheory HurwitzZeta

open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta


open DLMF.Hypergeometric (pochhammer)

/-! ### Sums of Hurwitz zeta functions over rational parameters -/

/-- Reindexing a sum over `ZMod k` as a sum over `0 ≤ r < k`. -/
lemma sum_zmod_eq_sum_range_natCast {k : ℕ} [NeZero k] {M : Type*} [AddCommMonoid M]
    (f : ZMod k → M) : ∑ j : ZMod k, f j = ∑ r ∈ Finset.range k, f (r : ZMod k) := by
  refine Finset.sum_bij' (fun j _ => j.val) (fun r _ => (r : ZMod k)) ?_ ?_ ?_ ?_ ?_
  · intro j _; simpa using ZMod.val_lt j
  · intro r _; simp
  · intro j _; simp
  · intro r hr; simpa using ZMod.val_cast_of_lt (Finset.mem_range.mp hr)
  · intro j _; simp

/-- The `L`-function of the constant function `1` on `ZMod k` is Riemann's zeta function, for
`s ≠ 1` (analytic continuation from `Re s > 1`). -/
private lemma LFunction_const_one_eq_riemannZeta {k : ℕ} [NeZero k] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun _ : ZMod k => (1 : ℂ)) s = riemannZeta s := by
  set U : Set ℂ := {1}ᶜ
  have hUo : IsOpen U := isOpen_compl_singleton
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction (fun _ : ZMod k => (1 : ℂ))) U :=
    DifferentiableOn.analyticOnNhd (fun u hu =>
      (ZMod.differentiableAt_LFunction _ u (Or.inl hu)).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd (fun u hu =>
      (differentiableAt_riemannZeta hu).differentiableWithinAt) hUo
  have hUc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hUc (z₀ := 2) (by norm_num [U]) ?_ hs
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hV] with z hz
  rw [ZMod.LFunction_eq_LSeries _ hz, ← LSeries_one_eq_riemannZeta hz]
  rfl

/-- **Distribution relation**: `∑_{r=1}^{k-1} ζ(s, r/k) = (k^s - 1) ζ(s)` for `s ≠ 1`, `k ≥ 1`
(Mathlib's Hurwitz zeta). -/
lemma sum_hurwitzZeta_div_eq {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s ≠ 1) :
    ∑ r ∈ Finset.Ico 1 k, hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s =
      ((k : ℂ) ^ s - 1) * riemannZeta s := by
  have : NeZero k := ⟨by omega⟩
  have h := LFunction_const_one_eq_riemannZeta (k := k) hs
  simp only [ZMod.LFunction, one_mul] at h
  rw [sum_zmod_eq_sum_range_natCast (fun j => hurwitzZeta (ZMod.toAddCircle j) s),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [Nat.cast_zero, map_zero, hurwitzZeta_zero, ZMod.toAddCircle_natCast] at h
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hks : (k : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hk0)
  rw [cpow_neg] at h
  field_simp at h
  linear_combination h

/-- The `s`-derivative of the distribution relation (DLMF 25.11.24). -/
lemma sum_deriv_hurwitzZeta_div_eq {s : ℂ} (hs : s ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Ico 1 k, deriv (hurwitzZeta ((r / k : ℝ) : UnitAddCircle)) s =
      ((k : ℂ) ^ s - 1) * deriv riemannZeta s + (k : ℂ) ^ s * riemannZeta s * Real.log k := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev : (fun t => ∑ r ∈ Finset.Ico 1 k, hurwitzZeta ((r / k : ℝ) : UnitAddCircle) t) =ᶠ[𝓝 s]
      fun t => ((k : ℂ) ^ t - 1) * riemannZeta t := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with t ht
    exact sum_hurwitzZeta_div_eq hk ht
  have hD : HasDerivAt (fun t => ((k : ℂ) ^ t - 1) * riemannZeta t)
      ((k : ℂ) ^ s * Complex.log k * riemannZeta s + ((k : ℂ) ^ s - 1) * deriv riemannZeta s) s :=
    (((hasStrictDerivAt_const_cpow (Or.inl hk0)).hasDerivAt).sub_const 1).mul
      (differentiableAt_riemannZeta hs).hasDerivAt
  rw [← deriv_fun_sum (fun r _ => differentiableAt_hurwitzZeta _ hs), hev.deriv_eq, hD.deriv,
    ofReal_log (Nat.cast_nonneg k), ofReal_natCast]
  ring

/-! ### §25.11(v) Special values (throughout `Re a > 0`) -/

/-- **`ζ(s, 1/2) = (2^s - 1) ζ(s)`** (DLMF 25.11.11) for every `s ≠ 1`. (The natural-number case is
`DLMF.Gamma.hurwitzZeta_one_half_nat`.) -/
@[dlmf 25.11.E11]
theorem hurwitzZeta_one_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s = (2 ^ s - 1) * riemannZeta s := by
  have h := sum_hurwitzZeta_div_eq (k := 2) (by norm_num) hs
  simpa using h

/-- **Polygamma values** (DLMF 25.11.12): `ζ(n+1, a) = (-1)^{n+1} ψ⁽ⁿ⁾(a)/n!` for `n ≥ 1` and
complex `Re a > 0`. (The real case `0 < a ≤ 1` for Mathlib's function is
`DLMF.Gamma.polygamma_eq_hurwitzZeta`.) -/
@[dlmf 25.11.E12]
theorem hurwitzZetaComplex_nat_eq_polygamma {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : 0 < a.re) :
    hurwitzZetaComplex (n + 1) a = (-1) ^ (n + 1) * DLMF.Gamma.polygamma n a / n ! := by
  have hmem : a ∈ DLMF.Gamma.notNegNat := fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hH := hasSum_hurwitzZetaComplex (s := ((n + 1 : ℕ) : ℂ)) (by simp; omega)
    (fun m h => hmem m h)
  rw [DLMF.Gamma.polygamma_eq_tsum (by omega) hmem, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by
    push_cast; ring, ← hH.tsum_eq]
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hsum :
      ∑' k : ℕ, (a + k) ^ (-1 - n : ℤ) = ∑' k : ℕ, 1 / ((k : ℂ) + a) ^ ((n + 1 : ℕ) : ℂ) := by
    congr 1; funext k
    rw [DLMF.Gamma.zpow_neg_one_sub_nat_eq, cpow_natCast, add_comm]
  rw [hsum]
  field_simp
  rw [show ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; simp, mul_one]

/-- The difference equation of the Bernoulli polynomials over `ℂ`:
`Bₙ(x + 1) = Bₙ(x) + n x^{n-1}`. -/
private lemma eval_add_one_map_bernoulli (n : ℕ) (x : ℂ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (x + 1) =
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval x + n * x ^ (n - 1) := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n)
  simp only [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X, nsmul_eq_mul] at h
  simp only [Polynomial.eval_map_algebraMap]
  rw [add_comm x 1, h]
  simp

/-- The rising factorial at a negative integer: `(-n)_j = (-1)^j n (n-1) ⋯ (n-j+1)`. -/
private lemma pochhammer_neg_natCast (n j : ℕ) : pochhammer (-(n : ℂ)) j = (-1) ^ j *
    (n.descFactorial j : ℂ) :=
    by
  rw [pochhammer, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

/-- Sum over `range (2 (M+1))` as a sum over pairs. -/
private lemma sum_range_two_mul_eq_sum_pairs {M : Type*} [AddCommMonoid M] (T : ℕ → M) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), T i = ∑ k ∈ Finset.range K, (T (2 * k) + T (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- The explicit form of the Bernoulli polynomial over `ℂ`:
`Bₙ(w) = ∑_{i=0}^{n} C(n, i) Bᵢ w^{n-i}`. -/
private lemma eval_map_bernoulli_eq_sum (n : ℕ) (w : ℂ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval w =
      ∑ i ∈ Finset.range (n + 1), (bernoulli i : ℂ) * (n.choose i : ℂ) * w ^ (n - i) := by
  rw [Polynomial.bernoulli, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.eval_monomial]

/-- The Euler–Maclaurin correction terms at `s = -n` sum to `-B_{n+1}(w)/(n+1)`. -/
private lemma eulerMaclaurinCorrection_neg_natCast (n : ℕ) (w : ℂ) {M : ℕ} (hM : n ≤ 2 * M) :
    w ^ (1 - -(n : ℂ)) / (-(n : ℂ) - 1) + w ^ (-(-(n : ℂ))) / 2 +
      ∑ k ∈ Finset.range M, (bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ) *
        pochhammer (-(n : ℂ)) (2 * k + 1) * w ^ (-(-(n : ℂ)) - (2 * k + 1)) =
      -((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval w / (n + 1) := by
  set T : ℕ → ℂ := fun i => (bernoulli i : ℂ) * ((n + 1).choose i : ℂ) * w ^ (n + 1 - i) with hT
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hsum : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval w =
      T 0 + T 1 + ∑ k ∈ Finset.range M, T (2 * k + 2) := by
    rw [eval_map_bernoulli_eq_sum]
    have h1 : ∑ i ∈ Finset.range (n + 1 + 1), T i = ∑ i ∈ Finset.range (2 * (M + 1)), T i := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_
      simp only [Finset.mem_range, not_lt] at hi
      simp [T, Nat.choose_eq_zero_of_lt (by omega : n + 1 < i)]
    rw [h1, sum_range_two_mul_eq_sum_pairs, Finset.sum_range_succ']
    have hodd : ∀ k : ℕ, T (2 * (k + 1) + 1) = 0 := fun k => by
      simp only [T]
      rw [bernoulli_eq_zero_of_odd ⟨k + 1, by ring⟩ (by omega)]
      simp
    simp only [hodd, add_zero, mul_zero, zero_add]
    rw [add_comm]
    congr 1
  rw [hsum]
  have hT0 : T 0 = w ^ (n + 1) := by simp [T]
  have hT1 : T 1 = -(1 / 2) * ((n : ℂ) + 1) * w ^ n := by
    simp [T, bernoulli_one]
    ring
  have hterm : ∀ k : ℕ, (bernoulli (2 * k + 2) : ℂ) / ((2 * k + 2).factorial : ℂ) *
      pochhammer (-(n : ℂ)) (2 * k + 1) * w ^ (-(-(n : ℂ)) - (2 * k + 1)) =
          -T (2 * k + 2) / (n + 1) := by
    intro k
    rw [pochhammer_neg_natCast]
    simp only [T]
    rcases le_or_gt (2 * k + 1) n with hk | hk
    · rw [show -(-(n : ℂ)) - (2 * k + 1) = ((n - (2 * k + 1) : ℕ) : ℂ) by
        push_cast [Nat.cast_sub hk]; ring, cpow_natCast,
        show n + 1 - (2 * k + 2) = n - (2 * k + 1) by omega]
      have hc : ((n.descFactorial (2 * k + 1) : ℕ) : ℂ) * ((n : ℂ) + 1) =
          ((n + 1).choose (2 * k + 2) : ℂ) * ((2 * k + 2).factorial : ℂ) := by
        have h1 := Nat.succ_descFactorial_succ n (2 * k + 1)
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 1) (2 * k + 2)
        have : n.descFactorial (2 * k + 1) * (n + 1) = (n + 1).choose (2 * k + 2) *
            (2 * k + 2).factorial := by
          rw [mul_comm, ← h1, h2, mul_comm]
        exact_mod_cast this
      have hf : ((2 * k + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [pow_succ, show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; simp]
      field_simp
      linear_combination (-(bernoulli (2 * k + 2) : ℂ) * w ^ (n - (2 * k + 1))) * hc
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  simp_rw [hterm]
  rw [← Finset.sum_div, hT0, hT1, show (1 : ℂ) - -(n : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    show -(-(n : ℂ)) = ((n : ℕ) : ℂ) by ring, cpow_natCast, cpow_natCast,
    show -(n : ℂ) - 1 = -((n : ℂ) + 1) by ring, Finset.sum_neg_distrib]
  field_simp
  ring

/-- At `s = -n` the Euler–Maclaurin sequence is constant, equal to `-B_{n+1}(a)/(n+1)`
(Faulhaber), for every complex `a`. -/
private lemma hurwitzEMSeq_neg_natCast (n : ℕ) (a : ℂ) (N : ℕ) :
    hurwitzEMSeq (-(n : ℂ)) a N = -((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval a /
      (n + 1) := by
  have hM : n ≤ 2 * (⌈(1 - (-(n : ℂ)).re) / 2⌉₊ + 1) := by
    have := Nat.le_ceil ((1 - (-(n : ℂ)).re) / 2)
    simp only [neg_re, natCast_re, sub_neg_eq_add] at this ⊢
    have h2 : ((n : ℝ) + 1) / 2 ≤ ⌈(1 + (n : ℝ)) / 2⌉₊ := by rw [add_comm]; exact this
    have : (n : ℝ) ≤ 2 * ((⌈(1 + (n : ℝ)) / 2⌉₊ : ℕ) + 1 : ℝ) := by linarith
    exact_mod_cast this
  unfold hurwitzEMSeq
  rw [add_assoc, add_assoc, ← add_assoc ((a + N) ^ (1 - -(n : ℂ)) / (-(n : ℂ) - 1)),
    eulerMaclaurinCorrection_neg_natCast n (a + N) hM]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [neg_neg, cpow_natCast]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc,
      eval_add_one_map_bernoulli (n + 1) (a + N)]
    field_simp at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    push_cast at ih ⊢
    linear_combination ih

/-- **`ζ(0, a) = 1/2 - a`** (DLMF 25.11.13), `Re a > 0`. This is stronger than DLMF, which assumes
`ℜ a > 0`. -/
@[dlmf 25.11.E13]
theorem hurwitzZetaComplex_zero' {a : ℂ} :
    hurwitzZetaComplex 0 a = 1 / 2 - a := by
  have h : hurwitzZetaComplex 0 a =
      -((Polynomial.bernoulli (0 + 1)).map (algebraMap ℚ ℂ)).eval a / ((0 : ℕ) + 1) := by
    rw [hurwitzZetaComplex_eq_limUnder_hurwitzEMSeq]
    have : hurwitzEMSeq 0 a = fun _ =>
        -((Polynomial.bernoulli (0 + 1)).map (algebraMap ℚ ℂ)).eval a / ((0 : ℕ) + 1) := by
      funext N; have := hurwitzEMSeq_neg_natCast 0 a N; simpa using this
    rw [this]
    exact tendsto_const_nhds.limUnder_eq
  rw [h, eval_map_bernoulli_eq_sum]
  simp [Finset.sum_range_succ, bernoulli_one]
  ring

/-- **`ζ(0, a) = 1/2 - a`** (DLMF 25.11.13), `Re a > 0`. -/
@[dlmf 25.11.E13]
theorem hurwitzZetaComplex_zero {a : ℂ} (_ha : 0 < a.re) :
    hurwitzZetaComplex 0 a = 1 / 2 - a :=
  hurwitzZetaComplex_zero'

/-- `ζ(0, x) = 1/2 - x` for Mathlib's Hurwitz zeta function, `0 < x ≤ 1` (DLMF 25.11.13). -/
@[dlmf 25.11.E13]
theorem hurwitzZeta_zero_eq_one_half_sub {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    hurwitzZeta (x : UnitAddCircle) 0 = 1 / 2 - x := by
  rw [← hurwitzZetaComplex_eq_hurwitzZeta hx hx1 zero_ne_one, hurwitzZetaComplex_zero (by simpa)]

/-- **`hasSum_hurwitzZetaComplex_taylor` is false at `s = 0`** (and, similarly, at every
`s = 0, -1, -2, …`): the terms with `n + s = 1` involve the pole of `ζ`, where DLMF's product
`(s)_n ζ(n+s)` is a limit but Lean's `pochhammer 0 n · ζ(1)` is `0`. At `s = 0`, `a = 1/2` the
series sums to `ζ(0) = -1/2`, while `ζ(0, 1/2) = 0`. -/
lemma not_hasSum_hurwitzZetaComplex_taylor_zero :
    ¬ HasSum (fun n : ℕ => pochhammer 0 n / n ! * riemannZeta (n + 0) * (1 - 1 / 2 : ℂ) ^ n)
      (hurwitzZetaComplex 0 (1 / 2)) := by
  intro h
  have h0 : hurwitzZetaComplex 0 (1 / 2) = 0 := by
    rw [hurwitzZetaComplex_zero (by norm_num)]; ring
  have hs : HasSum (fun n : ℕ => pochhammer 0 n / n ! * riemannZeta (n + 0) * (1 - 1 / 2 : ℂ) ^ n)
      (-1 / 2) := by
    convert hasSum_single (f := fun n : ℕ => pochhammer 0 n / n ! * riemannZeta (n + 0) *
      (1 - 1 / 2 : ℂ) ^ n) 0 (fun n hn => by simp [pochhammer, hn]) using 1
    simp [pochhammer, riemannZeta_zero]
  rw [h0] at h
  have := h.unique hs
  norm_num at this

/-- **Values at negative integers** (DLMF 25.11.14): `ζ(-n, a) = -B_{n+1}(a)/(n+1)`,
`n = 0, 1, 2, …`, `Re a > 0`. (Mathlib's `HurwitzZeta.hurwitzZeta_neg_nat` is the case `n ≥ 1`,
real `0 ≤ a ≤ 1`.) This is stronger than DLMF, which assumes `ℜ a > 0`. -/
@[dlmf 25.11.E14]
theorem hurwitzZetaComplex_neg_nat' (n : ℕ) {a : ℂ} :
    hurwitzZetaComplex (-n) a =
      -((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval a / (n + 1) := by
  rw [hurwitzZetaComplex_eq_limUnder_hurwitzEMSeq]
  have : hurwitzEMSeq (-(n : ℂ)) a = fun _ =>
      -((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval a / (n + 1) :=
    funext (hurwitzEMSeq_neg_natCast n a)
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- **Values at negative integers** (DLMF 25.11.14): `ζ(-n, a) = -B_{n+1}(a)/(n+1)`,
`n = 0, 1, 2, …`, `Re a > 0`. (Mathlib's `HurwitzZeta.hurwitzZeta_neg_nat` is the case `n ≥ 1`,
real `0 ≤ a ≤ 1`.) -/
@[dlmf 25.11.E14]
theorem hurwitzZetaComplex_neg_nat (n : ℕ) {a : ℂ} (_ha : 0 < a.re) :
    hurwitzZetaComplex (-n) a =
      -((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval a / (n + 1) :=
  hurwitzZetaComplex_neg_nat' n

/-- `(r w)^t = r^t w^t` for real `r > 0` and `w ≠ 0`. -/
theorem ofReal_mul_cpow_of_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (t : ℂ) :
    ((r : ℂ) * w) ^ t = (r : ℂ) ^ t * w ^ t := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr' hw), cpow_def_of_ne_zero hr', cpow_def_of_ne_zero hw,
    log_ofReal_mul hr hw, ← Complex.exp_add, Complex.ofReal_log hr.le]
  ring_nf

/-- **Multiplication formula** (DLMF 25.11.15): `ζ(s, ka) = k^{-s} ∑_{n=0}^{k-1} ζ(s, a + n/k)`
for `s ≠ 1`, `k = 1, 2, 3, …`, `Re a > 0`. -/
@[dlmf 25.11.E15]
theorem hurwitzZetaComplex_mul {s : ℂ} (hs : s ≠ 1) {k : ℕ} (hk : 1 ≤ k) {a : ℂ}
    (ha : 0 < a.re) :
    hurwitzZetaComplex s (k * a) =
      (k : ℂ) ^ (-s) * ∑ n ∈ Finset.range k, hurwitzZetaComplex s (a + n / k) := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hka : 0 < ((k : ℂ) * a).re := by simp; positivity
  have han : ∀ n : ℕ, 0 < (a + n / k).re := fun n => by
    have : ((n : ℂ) / k).re = n / k := by
      rw [show ((n : ℂ) / k) = ((n / k : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [add_re, this]; positivity
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hf' : DifferentiableOn ℂ (fun t => hurwitzZetaComplex t (k * a)) {1}ᶜ :=
    fun t ht => (differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' ht
      (Complex.add_natCast_ne_zero_of_re_pos hka)).differentiableWithinAt
  have hg' : DifferentiableOn ℂ (fun t => (k : ℂ) ^ (-t) *
      ∑ n ∈ Finset.range k, hurwitzZetaComplex t (a + n / k)) {1}ᶜ := by
    intro t ht
    refine (DifferentiableAt.mul ((differentiableAt_id.neg).const_cpow (Or.inl hkC))
      (DifferentiableAt.fun_sum fun n _ =>
          differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' ht
        (Complex.add_natCast_ne_zero_of_re_pos (han n)))).differentiableWithinAt
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine (hf'.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg'.analyticOnNhd hU) hpc
    h2 ?_ hs
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with t ht
  have hne : ∀ b : ℂ, 0 < b.re → ∀ m : ℕ, b ≠ -m := fun b hb m h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hL := hasSum_hurwitzZetaComplex ht (hne _ hka)
  have hR := fun n : ℕ => hasSum_hurwitzZetaComplex ht (hne _ (han n))
  rw [← hL.tsum_eq, Nat.sumByResidueClasses hL.summable k, sum_zmod_eq_sum_range_natCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← (hR n).tsum_eq, ← tsum_mul_left]
  congr 1; funext j
  have hw : ((j : ℂ) + (a + n / k)) ≠ 0 := by
    have := (Complex.add_natCast_ne_zero_of_re_pos (han n)) j; rwa [add_comm] at this
  have heq : (((((n : ZMod k).val + k * j : ℕ)) : ℂ) + k * a) =
      ((k : ℝ) : ℂ) * ((j : ℂ) + (a + n / k)) := by
    rw [ZMod.val_natCast_of_lt hn]
    push_cast
    field_simp
    ring
  rw [heq, ofReal_mul_cpow_of_pos hk0 hw, cpow_neg]
  push_cast
  field_simp

/-- **Rational parameters** (DLMF 25.11.16): for integers `1 ≤ h ≤ k`,
`ζ(1-s, h/k) = (2Γ(s)/(2πk)^s) ∑_{r=1}^{k} cos(πs/2 - 2πrh/k) ζ(s, r/k)`.
DLMF requires `s ≠ 0, 1`; we also exclude `s = -1, -2, …` (implicit condition: there `Γ(s)` has a
pole and the right side is a limit; with Lean's `Γ(-m) = 0` the literal identity fails). -/
@[dlmf 25.11.E16]
theorem hurwitzZeta_one_sub_rat {s : ℂ} (hs1 : s ≠ 1) (hs : ∀ m : ℕ, s ≠ -m) {h k : ℕ}
    (hh : 1 ≤ h) (hhk : h ≤ k) :
    hurwitzZeta ((h / k : ℝ) : UnitAddCircle) (1 - s) =
      2 * Gamma s / (2 * π * k) ^ s * ∑ r ∈ Finset.Icc 1 k,
        Complex.cos (π * s / 2 - 2 * π * r * h / k) *
          hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- expZeta at a rational point as a combination of Hurwitz zeta functions
  have hE : ∀ (j : ℤ), expZeta (((j : ZMod k)).toAddCircle) s = (k : ℂ) ^ (-s) *
      ∑ r ∈ Finset.range k, cexp (2 * π * I * j * r / k) *
        hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s := by
    intro j
    rw [← ZMod.LFunction_stdAddChar_eq_expZeta _ _ (Or.inr hs1), ZMod.LFunction,
      sum_zmod_eq_sum_range_natCast]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ZMod.toAddCircle_natCast, show ((j : ZMod k) * (r : ZMod k)) = ((j * r : ℤ) : ZMod k) by
      push_cast; ring, ZMod.stdAddChar_coe]
    push_cast; ring_nf
  have ha : ((h / k : ℝ) : UnitAddCircle) = ((h : ℤ) : ZMod k).toAddCircle := by
    rw [Int.cast_natCast, ZMod.toAddCircle_natCast]
  have ha' : -((h / k : ℝ) : UnitAddCircle) = ((-(h : ℤ) : ℤ) : ZMod k).toAddCircle := by
    rw [ha, Int.cast_neg, map_neg]
  rw [hurwitzZeta_one_sub _ hs (Or.inr hs1), ha', ha, hE, hE]
  -- the sum over `0 ≤ r < k` as the sum over `1 ≤ r ≤ k`
  set g : ℕ → ℂ := fun r => (cexp (-π * I * s / 2) * cexp (2 * π * I * (h : ℤ) * r / k) +
      cexp (π * I * s / 2) * cexp (2 * π * I * ((-(h : ℤ) : ℤ) : ℂ) * r / k)) *
    hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s with hg
  have hg0 : g 0 = g k := by
    simp only [hg, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    rw [div_self (by exact_mod_cast hk0 : (k : ℝ) ≠ 0)]
    have h1 : cexp (2 * π * I * (h : ℤ) * k / k) = 1 := by
      rw [mul_div_assoc, div_self hk0, mul_one, show 2 * π * I * ((h : ℤ) : ℂ) =
        (h : ℕ) * (2 * π * I) by push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I]
    have h2 : cexp (2 * π * I * ((-(h : ℤ) : ℤ) : ℂ) * k / k) = 1 := by
      rw [mul_div_assoc, div_self hk0, mul_one, show 2 * π * I * ((-(h : ℤ) : ℤ) : ℂ) =
        -((h : ℕ) * (2 * π * I)) by push_cast; ring, Complex.exp_neg,
        Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    rw [h1, h2, mul_one, mul_one]
    congr 2
    rw [AddCircle.coe_period]
    rfl
  have hsum : ∑ r ∈ Finset.range k, g r = ∑ r ∈ Finset.Icc 1 k, g r := by
    have h1 := Finset.sum_range_succ g k
    have h2 := Finset.sum_range_succ' g k
    have h3 : ∑ r ∈ Finset.Icc 1 k, g r = ∑ r ∈ Finset.range k, g (r + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [h3]; linear_combination h1.symm.trans h2 + hg0
  have hcos : ∀ r : ℕ, g r = 2 * (Complex.cos (π * s / 2 - 2 * π * r * h / k) *
      hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) := by
    intro r
    simp only [hg, Complex.cos, ← Complex.exp_add]
    rw [← mul_assoc, mul_div_cancel₀ _ (two_ne_zero' ℂ), add_comm (cexp _)]
    congr 2
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have key : cexp (-π * I * s / 2) * ((k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
        cexp (2 * π * I * ((h : ℤ) : ℂ) * r / k) * hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) +
      cexp (π * I * s / 2) * ((k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k,
        cexp (2 * π * I * ((-(h : ℤ) : ℤ) : ℂ) * r / k) *
          hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) =
      (k : ℂ) ^ (-s) * ∑ r ∈ Finset.range k, g r := by
    simp only [hg, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hp : (2 * π : ℂ) ^ (-s) * (k : ℂ) ^ (-s) = 1 / (2 * π * k) ^ s := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl,
      ← mul_cpow_ofReal_nonneg (by positivity) (by positivity), cpow_neg, one_div]
  rw [mul_assoc, key, hsum, Finset.sum_congr rfl fun r _ => hcos r, ← Finset.mul_sum]
  linear_combination (Gamma s * 2 * ∑ r ∈ Finset.Icc 1 k,
      Complex.cos (π * s / 2 - 2 * π * r * h / k) *
        hurwitzZeta ((r / k : ℝ) : UnitAddCircle) s) * hp


end DLMF.Zeta

end

end
