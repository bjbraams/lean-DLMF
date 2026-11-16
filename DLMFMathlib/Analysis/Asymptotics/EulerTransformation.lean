/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Field
import DLMFMathlib.Analysis.Asymptotics.ConvergentInversePowerSeries

/-!
# Euler transformation and Aitken acceleration

The composition and finite-difference identities use Mathlib's binomial Pascal recurrence
and Gregory–Newton finite-difference formula. Aitken's error bounds follow from the exact
three-term difference quotient and ordered asymptotic remainders. The convergent Euler
identity uses an absolutely summable double binomial series, grouped by rows and
antidiagonals with Mathlib's summation APIs. The asymptotic translation uses the
convergent identity only for finite coefficient truncations.

The binomial coefficient transformation translates an inverse-power expansion from `z`
to `z - k`. Its exact algebra, its convergent-series interpretation, its preservation of
asymptotic expansions and fixed-index Aitken acceleration are the statements of Olver,
*Asymptotics and Special Functions*, Chapter 14, §§6–7, pp. 537–543.
-/

@[expose] public noncomputable section

open Filter Finset
open scoped Topology Asymptotics

namespace Asymptotics

/-- The Euler transform with parameter `k` of a coefficient sequence `a`, normalized for
inverse powers `a n / z ^ (n + 1)`. Olver, Chapter 14, §6, p. 537. -/
def eulerCoefficientTransform {R : Type*} [CommRing R] (k : R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), (n.choose j : R) * (-k) ^ (n - j) * a j

/-- The defining finite binomial sum for the Euler coefficient transform. -/
theorem eulerCoefficientTransform_def {R : Type*} [CommRing R] (k : R) (a : ℕ → R)
    (n : ℕ) :
    eulerCoefficientTransform k a n =
      ∑ j ∈ range (n + 1), (n.choose j : R) * (-k) ^ (n - j) * a j := rfl

/-- The constant coefficient is preserved. -/
@[simp] theorem eulerCoefficientTransform_zero_index {R : Type*} [CommRing R]
    (k : R) (a : ℕ → R) : eulerCoefficientTransform k a 0 = a 0 := by
  simp [eulerCoefficientTransform]

/-- The Euler coefficient transform is additive in its input sequence. -/
theorem eulerCoefficientTransform_add {R : Type*} [CommRing R] (k : R)
    (a b : ℕ → R) :
    eulerCoefficientTransform k (fun n => a n + b n) =
      fun n => eulerCoefficientTransform k a n + eulerCoefficientTransform k b n := by
  funext n
  simp only [eulerCoefficientTransform, mul_add, sum_add_distrib]

/-- The Euler coefficient transform commutes with scalar multiplication. -/
theorem eulerCoefficientTransform_const_mul {R : Type*} [CommRing R] (k c : R)
    (a : ℕ → R) :
    eulerCoefficientTransform k (fun n => c * a n) =
      fun n => c * eulerCoefficientTransform k a n := by
  funext n
  simp only [eulerCoefficientTransform, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- The Euler coefficient transform satisfies the binomial Pascal recurrence. -/
theorem eulerCoefficientTransform_succ {R : Type*} [CommRing R] (k : R)
    (a : ℕ → R) (n : ℕ) :
    eulerCoefficientTransform k a (n + 1) = -k * eulerCoefficientTransform k a n +
      eulerCoefficientTransform k (fun j => a (j + 1)) n := by
  simp only [eulerCoefficientTransform, mul_assoc]
  -- Mathlib's Pascal recurrence splits the binomial sum into two lower-rank sums.
  rw [Finset.sum_choose_succ_mul (fun i j => (-k) ^ j * a i)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using mem_range.mp hi
  rw [(by omega : n + 1 - i = (n - i) + 1), pow_succ]
  ring

/-- Consecutive Euler transforms add their translation parameters. Olver, Chapter 14,
§6, pp. 537–539. -/
theorem eulerCoefficientTransform_comp {R : Type*} [CommRing R] (k l : R)
    (a : ℕ → R) :
    eulerCoefficientTransform l (eulerCoefficientTransform k a) =
      eulerCoefficientTransform (k + l) a := by
  funext n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [eulerCoefficientTransform_succ]
    have hshift : (fun j => eulerCoefficientTransform k a (j + 1)) =
        fun j => -k * eulerCoefficientTransform k a j +
          eulerCoefficientTransform k (fun i => a (i + 1)) j := by
      funext j
      exact eulerCoefficientTransform_succ k a j
    rw [hshift, eulerCoefficientTransform_add,
      eulerCoefficientTransform_const_mul]
    simp only
    rw [ih, ih, eulerCoefficientTransform_succ]
    ring

/-- A zero translation leaves all coefficients unchanged. -/
@[simp] theorem eulerCoefficientTransform_zero {R : Type*} [CommRing R] (a : ℕ → R) :
    eulerCoefficientTransform 0 a = a := by
  ext n
  rw [eulerCoefficientTransform_def, sum_range_succ]
  have hsum : ∑ j ∈ range n, (n.choose j : R) * (-(0 : R)) ^ (n - j) * a j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hnj : n - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hj))
    simp [hnj]
  simp only [neg_zero] at hsum
  simp [hsum]

/-- Changing the sign of the translation inverts the Euler transform. -/
theorem eulerCoefficientTransform_neg {R : Type*} [CommRing R] (k : R) (a : ℕ → R) :
    eulerCoefficientTransform (-k) (eulerCoefficientTransform k a) = a := by
  rw [eulerCoefficientTransform_comp, add_neg_cancel, eulerCoefficientTransform_zero]

/-- Forward differences give the same binomial transform after geometric rescaling.
Olver, Chapter 14, §6, p. 538. -/
theorem eulerCoefficientTransform_eq_fwdDiff {K : Type*} [Field K] (k : K)
    (hk : k ≠ 0) (a : ℕ → K) (n : ℕ) :
    eulerCoefficientTransform k a n =
      k ^ n * ((fwdDiff (1 : ℕ))^[n] (fun j => a j / k ^ j)) 0 := by
  -- Mathlib's Gregory–Newton formula expresses the iterated difference as a finite sum.
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using mem_range.mp hj
  simp only [nsmul_eq_mul, zero_add, mul_one, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  simp only [Nat.cast_id]
  rw [neg_pow, pow_sub₀ k hk hj']
  ring

/-- A geometric coefficient bound passes to the Euler coefficient transform. -/
theorem norm_eulerCoefficientTransform_le {K : Type*}
    [NormedCommRing K] [NormOneClass K] [NormMulClass K]
    {a : ℕ → K} {M R : ℝ} (ha : ∀ n, ‖a n‖ ≤ M * R ^ n) (k : K) (n : ℕ) :
    ‖eulerCoefficientTransform k a n‖ ≤ M * (R + ‖k‖) ^ n := by
  rw [eulerCoefficientTransform]
  calc
    ‖∑ j ∈ range (n + 1), (n.choose j : K) * (-k) ^ (n - j) * a j‖ ≤
        ∑ j ∈ range (n + 1), ‖(n.choose j : K) * (-k) ^ (n - j) * a j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ‖k‖ ^ (n - j) * (M * R ^ j) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, norm_pow, norm_neg]
      have hj : 0 ≤ M * R ^ j := (norm_nonneg _).trans (ha j)
      gcongr
      · simpa only [nsmul_one, norm_one, mul_one] using
          (norm_nsmul_le (n := n.choose j) (a := (1 : K)))
      · exact ha j
    _ = M * (R + ‖k‖) ^ n := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro j _
      ring

/-- A geometric coefficient bound justifies both convergent inverse-power series and
Euler's translated representation in a common exterior region. Olver, Chapter 14,
Theorem 6.1, pp. 537–539. The common sum supplies the initial germ for analytic
continuation by the holomorphic identity theorem. -/
theorem exists_hasSum_eulerCoefficientTransform {a : ℕ → ℂ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (ha : ∀ n, ‖a n‖ ≤ M * R ^ n) (k : ℂ)
    {z : ℂ} (hz : R + 2 * ‖k‖ < ‖z‖) :
    ∃ s : ℂ, HasSum (fun n => a n / z ^ (n + 1)) s ∧
      HasSum (fun n => eulerCoefficientTransform k a n / (z - k) ^ (n + 1)) s := by
  let w := z - k
  let r := ‖w‖
  have hr : R + ‖k‖ < r := by
    have hn := norm_sub_norm_le z k
    dsimp only [r, w]
    linarith
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hw : w ≠ 0 := norm_pos_iff.mp hr0
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz)
  let q := (R + ‖k‖) / r
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr0).mpr hr
  let F (p : ℕ × ℕ) : ℂ :=
    ((p.1 + p.2).choose p.1 : ℂ) * (-k) ^ p.2 * a p.1 / w ^ (p.1 + p.2 + 1)
  have hrows (n : ℕ) : ∑ p ∈ antidiagonal n, ‖F p‖ ≤ M / r * q ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ‖F (i, j)‖) n]
    calc
      ∑ j ∈ range (n + 1), ‖F (j, n - j)‖ ≤
          ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ‖k‖ ^ (n - j) *
            (M * R ^ j) / r ^ (n + 1) := by
        apply sum_le_sum
        intro j hj
        have hjn : j ≤ n := by simpa using mem_range.mp hj
        simp only [F, Nat.add_sub_of_le hjn, norm_div, norm_mul, norm_pow,
          norm_neg, Complex.norm_natCast]
        dsimp only [r]
        gcongr
        exact ha j
      _ = M / r ^ (n + 1) * (R + ‖k‖) ^ n := by
        rw [add_pow, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = M / r * q ^ n := by
        dsimp only [q]
        rw [div_pow, pow_succ]
        field_simp
  have hgeomNorm : Summable (fun n : ℕ => ‖M / r * q ^ n‖) := by
    simpa only [norm_mul] using
      ((summable_norm_geometric_of_norm_lt_one (r := q)
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)).mul_left ‖M / r‖)
  have hrowSum : Summable (fun n => ∑ p ∈ antidiagonal n, ‖F p‖) :=
    Summable.of_nonneg_of_le (fun n => sum_nonneg (fun _ _ => norm_nonneg _))
      (fun n => by
        simpa only [Real.norm_of_nonneg (mul_nonneg (div_nonneg hM hr0.le)
          (pow_nonneg hq0 n))] using hrows n) hgeomNorm
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsigma : Summable (fun p : Σ n : ℕ, antidiagonal n => ‖F p.2‖) := by
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    have hsub (n : ℕ) : (∑' p : antidiagonal n, ‖F p‖) =
        ∑ p ∈ antidiagonal n, ‖F p‖ := by
      rw [tsum_fintype]
      exact Finset.sum_finset_coe (fun p => ‖F p‖) (antidiagonal n)
    simpa only [hsub] using hrowSum
  have hF : Summable F := Summable.of_norm (e.summable_iff.mp hsigma)
  have hk : ‖-k / w‖ < 1 := by
    rw [norm_div, norm_neg]
    exact (div_lt_one hr0).mpr (lt_trans (by linarith) hr)
  have hrow (j : ℕ) : HasSum (fun n => F (j, n)) (a j / z ^ (j + 1)) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hk).mul_left
      (a j / w ^ (j + 1))
    convert h using 1
    · funext n
      dsimp only [F]
      rw [Nat.add_comm n j, pow_add, div_pow]
      field_simp
      ring
    · have hbase : w * (1 - -k / w) = z := by
        calc
          w * (1 - -k / w) = w + k := by field_simp [hw]; ring
          _ = z := sub_add_cancel z k
      rw [← hbase]
      simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
  have hdiag (n : ℕ) : ∑ p ∈ antidiagonal n, F p =
      eulerCoefficientTransform k a n / w ^ (n + 1) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F (i, j)) n,
      eulerCoefficientTransform, sum_div]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by simpa using mem_range.mp hj
    simp only [F, Nat.add_sub_of_le hjn]
  refine ⟨∑' p, F p, hF.hasSum.prod_fiberwise hrow, ?_⟩
  have hSigma := e.hasSum_iff.mpr hF.hasSum
  have hSigma' : HasSum (fun p : Σ n : ℕ, antidiagonal n => F p.2) (∑' p, F p) :=
    hSigma.congr_fun (fun _ => rfl)
  apply hSigma'.sigma
  intro n
  have h := hasSum_fintype (fun p : antidiagonal n => F p)
  convert h using 1
  exact ((Finset.sum_finset_coe F (antidiagonal n)).trans (hdiag n)).symm

/-- Translating the asymptotic inverse-power scale transforms its coefficients by the
Euler binomial formula, without any convergence assumption on the formal series.
Olver, Chapter 14, Theorem 7.1, p. 540. -/
theorem HasAsymptoticExpansion.eulerCoefficientTransform {α : Type*} {l : Filter α}
    {z f : α → ℂ} {a : ℕ → ℂ}
    (hf : HasAsymptoticExpansion l (fun n x => (z x ^ (n + 1))⁻¹) a f)
    (hz : Tendsto (fun x => ‖z x‖) l atTop) (k : ℂ) :
    HasAsymptoticExpansion l (fun n x => ((z x - k) ^ (n + 1))⁻¹)
      (eulerCoefficientTransform k a) f := by
  have hw : Tendsto (fun x => ‖z x - k‖) l atTop := by
    have hsub : Tendsto (fun x => ‖z x‖ - ‖k‖) l atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right l (-‖k‖) hz
    exact tendsto_atTop_mono (fun x => norm_sub_norm_le (z x) k) hsub
  have hequiv : (fun x => z x - k) ~[l] z := by
    simpa only [sub_eq_add_neg] using
      (IsEquivalent.refl (u := z)).add_const_of_norm_tendsto_atTop (c := -k) hz
  intro N
  let b (j : ℕ) := if j < N then a j else 0
  let M := ∑ j ∈ range N, ‖a j‖
  let S (x : α) := ∑ j ∈ range N, a j / z x ^ (j + 1)
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (j : ℕ) : ‖b j‖ ≤ M * (1 : ℝ) ^ j := by
    simp only [one_pow, mul_one]
    dsimp only [b]
    split_ifs with hj
    · exact single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr hj)
    · simpa only [norm_zero] using hM
  have hsum : ∀ᶠ x in l, HasSum
      (fun j => _root_.Asymptotics.eulerCoefficientTransform k b j /
        (z x - k) ^ (j + 1)) (S x) := by
    filter_upwards [hz.eventually (eventually_gt_atTop (1 + 2 * ‖k‖))] with x hx
    obtain ⟨s, hfirst, hsecond⟩ := exists_hasSum_eulerCoefficientTransform hM (by norm_num) hb k hx
    have hfinite : HasSum (fun j => b j / z x ^ (j + 1))
        (∑ j ∈ range N, b j / z x ^ (j + 1)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by
        simp only [mem_range, not_lt] at hj
        simp only [b, ite_eq_right (not_lt.mpr hj), zero_div])
    have hvalue : (∑ j ∈ range N, b j / z x ^ (j + 1)) = S x := by
      apply sum_congr rfl
      intro j hj
      simp only [b, ite_eq_left (mem_range.mp hj)]
    rw [hvalue] at hfinite
    exact (hfirst.unique hfinite) ▸ hsecond
  have hcoeff (j : ℕ) (hj : j < N) :
      _root_.Asymptotics.eulerCoefficientTransform k b j =
        _root_.Asymptotics.eulerCoefficientTransform k a j := by
    simp only [_root_.Asymptotics.eulerCoefficientTransform]
    apply sum_congr rfl
    intro i hi
    have hiN : i < N := by have := mem_range.mp hi; omega
    simp only [b, ite_eq_left hiN]
  have hscale : (fun x => (z x ^ (N + 1))⁻¹) =O[l]
      fun x => ((z x - k) ^ (N + 1))⁻¹ := by
    refine ((hequiv.pow (N + 1)).inv.symm.isBigO).congr' ?_ ?_
    · exact Eventually.of_forall fun x => by simp only [Pi.inv_apply, Pi.pow_apply]
    · exact Eventually.of_forall fun x => by simp only [Pi.inv_apply, Pi.pow_apply]
  have hOrig : (fun x => f x - S x) =O[l] fun x => ((z x - k) ^ (N + 1))⁻¹ := by
    simpa only [S, smul_eq_mul, div_eq_mul_inv, mul_comm] using (hf N).trans hscale
  have hbound (j : ℕ) : ‖_root_.Asymptotics.eulerCoefficientTransform k b j‖ ≤ M * (1 + ‖k‖) ^ j :=
    norm_eulerCoefficientTransform_le hb k j
  have hExp := HasAsymptoticExpansion.of_hasSum_of_norm_le_geometric (by positivity : 0 ≤ 1 + ‖k‖)
    hbound hw hsum
  have hTrans : (fun x => S x -
      ∑ j ∈ range N, ((z x - k) ^ (j + 1))⁻¹ •
        _root_.Asymptotics.eulerCoefficientTransform k a j) =O[l]
        fun x => ((z x - k) ^ (N + 1))⁻¹ := by
    refine (hExp N).congr_left fun x => ?_
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hcoeff j (mem_range.mp hj)]
  exact (hOrig.add hTrans).congr_left (fun x => by dsimp only; abel)

/-- Aitken's delta-squared transform of three successive partial sums, totalized when
its denominator vanishes. The acceleration theorems assert eventual nonvanishing.
Olver, Chapter 14, Exercise 7.3, p. 543. -/
def aitkenTransform {K : Type*} [Field K] (s : ℕ → K) (n : ℕ) : K :=
  (s (n + 2) * s n - s (n + 1) ^ 2) / (s (n + 2) - 2 * s (n + 1) + s n)

/-- The defining quotient of the Aitken transform. -/
theorem aitkenTransform_def {K : Type*} [Field K] (s : ℕ → K) (n : ℕ) :
    aitkenTransform s n =
      (s (n + 2) * s n - s (n + 1) ^ 2) / (s (n + 2) - 2 * s (n + 1) + s n) := rfl

/-- The Aitken error relative to the next partial sum is an exact difference quotient. -/
theorem aitkenTransform_sub_next {K : Type*} [Field K] (s : ℕ → K) (n : ℕ)
    (h : s (n + 2) - 2 * s (n + 1) + s n ≠ 0) :
    aitkenTransform s n - s (n + 2) =
      -(s (n + 2) - s (n + 1)) ^ 2 / (s (n + 2) - 2 * s (n + 1) + s n) := by
  dsimp only [aitkenTransform]
  apply (eq_div_iff h).2
  rw [sub_mul, div_mul_cancel₀ _ h]
  ring

/-- Fixed-index Aitken acceleration gains two inverse powers when the first omitted
coefficient is nonzero. Olver, Chapter 14, Exercise 7.3, p. 543. -/
theorem HasAsymptoticExpansion.aitkenTransform {α : Type*} {l : Filter α}
    {z f : α → ℂ} {a : ℕ → ℂ} {n : ℕ}
    (hf : HasAsymptoticExpansion l (fun j x => (z x ^ (j + 1))⁻¹) a f)
    (hz : Tendsto (fun x => ‖z x‖) l atTop) (ha : a n ≠ 0) :
    (∀ᶠ x in l,
      (∑ j ∈ range (n + 2), a j / z x ^ (j + 1)) -
        2 * (∑ j ∈ range (n + 1), a j / z x ^ (j + 1)) +
        (∑ j ∈ range n, a j / z x ^ (j + 1)) ≠ 0) ∧
    (fun x => _root_.Asymptotics.aitkenTransform
      (fun m => ∑ j ∈ range m, a j / z x ^ (j + 1)) n - f x)
      =O[l] (fun x => (z x ^ (n + 3))⁻¹) := by
  let s (x : α) (m : ℕ) := ∑ j ∈ range m, a j / z x ^ (j + 1)
  let d (x : α) := a n - a (n + 1) / z x
  have hz0 : ∀ᶠ x in l, z x ≠ 0 :=
    (hz.eventually (eventually_gt_atTop 0)).mono (fun x hx => norm_pos_iff.mp hx)
  have hzinv : Tendsto (fun x => (z x)⁻¹) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hz)
  have hd : Tendsto d l (𝓝 (a n)) := by
    simpa only [d, div_eq_mul_inv, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hzinv.const_mul (a (n + 1)))
  have hdn : ∀ᶠ x in l, d x ≠ 0 := hd.eventually_ne ha
  have hden (x : α) (hx : z x ≠ 0) :
      s x (n + 2) - 2 * s x (n + 1) + s x n = -d x / z x ^ (n + 1) := by
    have hs1 : s x (n + 1) = s x n + a n / z x ^ (n + 1) := sum_range_succ _ n
    have hs2 : s x (n + 2) = s x (n + 1) + a (n + 1) / z x ^ (n + 2) :=
      sum_range_succ _ (n + 1)
    rw [hs2, hs1]
    dsimp only [d]
    simp only [pow_succ]
    field_simp [hx]
    ring
  have hdenn : ∀ᶠ x in l, s x (n + 2) - 2 * s x (n + 1) + s x n ≠ 0 := by
    filter_upwards [hz0, hdn] with x hx hdx
    rw [hden x hx]
    exact div_ne_zero (neg_ne_zero.mpr hdx) (pow_ne_zero _ hx)
  refine ⟨hdenn, ?_⟩
  have hexact : ∀ᶠ x in l, _root_.Asymptotics.aitkenTransform (s x) n - s x (n + 2) =
      (a (n + 1) ^ 2 / d x) * (z x ^ (n + 3))⁻¹ := by
    filter_upwards [hz0, hdn, hdenn] with x hx hdx hdx'
    rw [aitkenTransform_sub_next _ _ hdx', hden x hx]
    have hdiff : s x (n + 2) - s x (n + 1) = a (n + 1) / z x ^ (n + 2) := by
      dsimp only [s]
      rw [sum_range_succ]
      ring
    rw [hdiff]
    simp only [pow_succ]
    field_simp [hx, hdx]
  have hcoeff : (fun x => a (n + 1) ^ 2 / d x) =O[l] fun _ => (1 : ℂ) :=
    ((hd.inv₀ ha).const_mul _).isBigO_one ℂ
  have he := hcoeff.mul (isBigO_refl (fun x => (z x ^ (n + 3))⁻¹) l)
  simp only [one_mul] at he
  have herr : (fun x => _root_.Asymptotics.aitkenTransform (s x) n - s x (n + 2)) =O[l]
      fun x => (z x ^ (n + 3))⁻¹ := by
    refine he.congr' ?_ EventuallyEq.rfl
    filter_upwards [hexact] with x hx
    exact hx.symm
  have hrem : (fun x => f x - s x (n + 2)) =O[l]
      fun x => (z x ^ (n + 3))⁻¹ := by
    simpa only [s, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf (n + 2)
  exact (herr.sub hrem).congr_left (fun x => by dsimp only [s]; ring)

/-- If the first omitted coefficient vanishes and the next does not, Aitken's
transform retains the intermediate order bound. Olver, Chapter 14, Exercise 7.3,
p. 543. -/
theorem HasAsymptoticExpansion.aitkenTransform_of_eq_zero {α : Type*} {l : Filter α}
    {z f : α → ℂ} {a : ℕ → ℂ} {n : ℕ}
    (hf : HasAsymptoticExpansion l (fun j x => (z x ^ (j + 1))⁻¹) a f)
    (hz : Tendsto (fun x => ‖z x‖) l atTop) (ha : a n = 0) (ha' : a (n + 1) ≠ 0) :
    (∀ᶠ x in l,
      (∑ j ∈ range (n + 2), a j / z x ^ (j + 1)) -
        2 * (∑ j ∈ range (n + 1), a j / z x ^ (j + 1)) +
        (∑ j ∈ range n, a j / z x ^ (j + 1)) ≠ 0) ∧
    (fun x => _root_.Asymptotics.aitkenTransform
      (fun m => ∑ j ∈ range m, a j / z x ^ (j + 1)) n - f x)
      =O[l] (fun x => (z x ^ (n + 2))⁻¹) := by
  let s (x : α) (m : ℕ) := ∑ j ∈ range m, a j / z x ^ (j + 1)
  have hz0 : ∀ᶠ x in l, z x ≠ 0 :=
    (hz.eventually (eventually_gt_atTop 0)).mono (fun x hx => norm_pos_iff.mp hx)
  have hs1 (x : α) : s x (n + 1) = s x n := by
    dsimp only [s]
    rw [sum_range_succ, ha, zero_div, add_zero]
  have hs2 (x : α) : s x (n + 2) = s x (n + 1) + a (n + 1) / z x ^ (n + 2) :=
    sum_range_succ _ (n + 1)
  have hden : ∀ᶠ x in l, s x (n + 2) - 2 * s x (n + 1) + s x n ≠ 0 := by
    filter_upwards [hz0] with x hx
    rw [hs2, hs1]
    have heq (S u : ℂ) : (S + u) - 2 * S + S = u := by ring
    rw [heq]
    exact div_ne_zero ha' (pow_ne_zero _ hx)
  refine ⟨hden, ?_⟩
  have heq : ∀ᶠ x in l, _root_.Asymptotics.aitkenTransform (s x) n = s x (n + 1) := by
    filter_upwards [hz0] with x hx
    dsimp only [_root_.Asymptotics.aitkenTransform]
    rw [hs2, hs1]
    have hid (S u : ℂ) (hu : u ≠ 0) :
        ((S + u) * S - S ^ 2) / ((S + u) - 2 * S + S) = S := by
      rw [(by ring : (S + u) - 2 * S + S = u)]
      apply (div_eq_iff hu).2
      ring
    exact hid _ _ (div_ne_zero ha' (pow_ne_zero _ hx))
  have hrem : (fun x => f x - s x (n + 1)) =O[l]
      fun x => (z x ^ (n + 2))⁻¹ := by
    simpa only [s, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf (n + 1)
  refine hrem.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with x hx
  rw [hx]
  ring

end Asymptotics
