/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.HalfLineConvolution
import DLMF.AsymptoticApproximations.Distributional.StieltjesTail
import DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fractional remainder transfer

The remainder in DLMF 2.6.47 is a finite sum of fractional integrals of weighted
repeated tails. The Euler derivative of a half-line convolution with the power
kernel transfers to the integrand with a shift by the fractional order. Iterating
this identity yields the coefficients of the remainder.
-/

public noncomputable section

open MeasureTheory Set Real Filter Complex Finset
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- The action of the transpose of `x D_x - k` on compact tests. -/
private def eulerDerivativeTest (k : ℕ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  -((t : ℂ) * deriv φ t + ((k : ℂ) + 1) * φ t)

/-- The shifted Euler operator preserves compact test functions. -/
private theorem isCompactTest_eulerDerivativeTest {φ : ℝ → ℂ} (hφ : IsCompactTest φ) (k : ℕ) :
    IsCompactTest (eulerDerivativeTest k φ) := by
  have hD : IsCompactTest (deriv φ) := by
    simpa only [iteratedDeriv_one] using (hφ.iteratedDeriv 1).1
  refine ⟨?_, ?_⟩
  · unfold eulerDerivativeTest
    exact ((Complex.ofRealCLM.contDiff.mul hD.1).add (contDiff_const.mul hφ.1)).neg
  · unfold eulerDerivativeTest
    exact (hD.2.mul_left.add hφ.2.mul_left).neg

/-- The product rule on the test function represents `x^{k+1} D^{k+1}` by
one Euler derivative minus `k` applied to `x^k D^k`. -/
private theorem kPlusPairing_pow_succ_test {f φ : ℝ → ℂ} (hφ : IsCompactTest φ) (k : ℕ) :
    kPlusPairing (k + 1) f (fun t => (t : ℂ) ^ (k + 1) * φ t) =
      kPlusPairing k f (fun t => (t : ℂ) ^ k * eulerDerivativeTest k φ t) := by
  have he : deriv (fun t : ℝ => (t : ℂ) ^ (k + 1) * φ t) =
      - fun t : ℝ => (t : ℂ) ^ k * eulerDerivativeTest k φ t := by
    funext t
    have hD := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow (k + 1)).mul
      ((hφ.1.differentiable (by simp) t).hasDerivAt)
    have hh := hD.deriv
    change deriv (fun s : ℝ => (s : ℂ) ^ (k + 1) * φ s) t = _ at hh
    rw [hh]
    simp only [eulerDerivativeTest, Pi.neg_apply, Pi.pow_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one, pow_succ]
    ring
  simp only [kPlusPairing, iteratedDeriv_succ']
  rw [he]
  simp only [iteratedDeriv_neg, mul_neg, integral_neg, pow_succ]
  ring

/-- For a locally integrable kernel the order-zero pairing is additive in compact tests. -/
private theorem kPlusPairing_zero_add_test {f φ ψ : ℝ → ℂ}
    (hf : ∀ R, 0 < R → IntegrableOn f (Ioc 0 R))
    (hφ : IsCompactTest φ) (hψ : IsCompactTest ψ) :
    kPlusPairing 0 f (fun t => φ t + ψ t) = kPlusPairing 0 f φ + kPlusPairing 0 f ψ := by
  have hφ' := integrableOn_mul_of_continuous_hasCompactSupport hf hφ.1.continuous hφ.2
  have hψ' := integrableOn_mul_of_continuous_hasCompactSupport hf hψ.1.continuous hψ.2
  simp only [kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul, mul_add, integral_add hφ' hψ']

/-- Complex scalar multiplication of the test factors out of the order-zero pairing. -/
private theorem kPlusPairing_zero_const_mul_test (f φ : ℝ → ℂ) (c : ℂ) :
    kPlusPairing 0 f (fun t => c * φ t) = c * kPlusPairing 0 f φ := by
  simp only [kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul, mul_left_comm (f _),
    integral_const_mul]

/-- The shifted Euler action on a fractional integral splits into a multiple of the original
pairing and a pairing with the differentiated data. -/
private theorem kPlusPairing_riemannLiouvilleIntegral_shifted_euler {μ : ℝ} (hμ : 0 < μ)
    {h d φ : ℝ → ℂ} (hhc : ContinuousOn h (Ioi 0)) (hdc : ContinuousOn d (Ioi 0))
    (hh : ∀ R, 0 < R → IntegrableOn h (Ioc 0 R))
    (hd : ∀ R, 0 < R → IntegrableOn d (Ioc 0 R))
    (hderiv : ∀ t > 0, HasDerivAt (fun s : ℝ => (s : ℂ) * h s) (h t + d t) t)
    (hzero : Tendsto (fun t : ℝ => (t : ℂ) * h t) (𝓝[>] 0) (𝓝 0))
    (hφ : IsCompactTest φ) (k : ℕ) :
    kPlusPairing 0 (riemannLiouvilleIntegral μ h) (eulerDerivativeTest k φ) =
      ((μ : ℂ) - k) * kPlusPairing 0 (riemannLiouvilleIntegral μ h) φ +
        kPlusPairing 0 (riemannLiouvilleIntegral μ d) φ := by
  have hI (R : ℝ) (hR : 0 < R) : IntegrableOn (riemannLiouvilleIntegral μ h) (Ioc 0 R) := by
    conv in riemannLiouvilleIntegral μ h =>
      rw [funext (riemannLiouvilleIntegral_eq_convolution μ h)]
    exact (integrableOn_halfLineConvolution (fun _ => integrableOn_rpowKernel hμ) hh hR).const_mul _
  have he : eulerDerivativeTest k φ = fun t => eulerDerivativeTest 0 φ t + (-(k : ℂ)) * φ t := by
    funext t
    simp only [eulerDerivativeTest, Nat.cast_zero, zero_add]
    ring
  have hconst : IsCompactTest (fun t => (-(k : ℂ)) * φ t) :=
    ⟨contDiff_const.mul hφ.1, hφ.2.mul_left⟩
  rw [he, kPlusPairing_zero_add_test hI (isCompactTest_eulerDerivativeTest hφ 0) hconst,
    kPlusPairing_zero_const_mul_test]
  have hz : eulerDerivativeTest 0 φ = fun t : ℝ => -((t : ℂ) * deriv φ t + φ t) := by
    funext t; simp [eulerDerivativeTest]
  rw [hz, kPlusPairing_riemannLiouvilleIntegral_euler hμ hhc hdc hh hd hderiv hzero hφ]
  ring

/-- A weighted remainder has every lower polynomial moment on a ray away from zero. -/
private theorem integrableOn_pow_sub_mul_of_weighted {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {n j : ℕ} (hj : j < n)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0))
    (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ => (((τ - c) ^ j : ℝ) : ℂ) * f τ) (Ioi a) := by
  let T := max a (max 1 |c|)
  have haT : a ≤ T := le_max_left _ _
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hcT : |c| ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hcont : ContinuousOn (fun τ : ℝ => (((τ - c) ^ j : ℝ) : ℂ) * f τ) (Ioi 0) :=
    (by fun_prop : Continuous (fun τ : ℝ => (((τ - c) ^ j : ℝ) : ℂ))).continuousOn.mul hf
  rw [← Ioc_union_Ioi_eq_Ioi haT]
  refine IntegrableOn.union ?_ ?_
  · have hs : Set.Icc a T ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
    exact (hcont.mono hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hT₀ := ha.trans_le haT
    refine ((hP.mono_set (Ioi_subset_Ioi hT₀.le)).const_mul (2 ^ (j + 1))).mono'
      ((hcont.mono (Ioi_subset_Ioi hT₀.le)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : T < τ) => ?_))
    have hτ₀ := hT₀.trans hτ
    have hτ₁ := hT₁.trans hτ.le
    have habs : |τ - c| ≤ 2 * τ := by
      have h := abs_sub_le τ 0 c
      simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hτ₀] at h
      linarith [hcT.trans hτ.le]
    have hp : τ ^ n = τ ^ (n - 1) * τ := by
      nth_rw 1 [← Nat.sub_add_cancel (Nat.one_le_of_lt hj)]
      exact pow_succ _ _
    have hmajor : τ ^ (n - 1) ≤ 2 * τ ^ n / (1 + τ) := by
      rw [hp, le_div_iff₀ (by positivity)]
      calc
        _ ≤ τ ^ (n - 1) * (2 * τ) := by gcongr; linarith
        _ = _ := by ring
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_pow]
    calc
      _ ≤ (2 * τ) ^ j * ‖f τ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs _) (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ j * (τ ^ (n - 1) * ‖f τ‖) := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hτ₁ (by omega : j ≤ n - 1))
            (norm_nonneg _)) (by positivity)
      _ ≤ _ := by
        calc _ ≤ (2 : ℝ) ^ j * ((2 * τ ^ n / (1 + τ)) * ‖f τ‖) := by gcongr
        _ = _ := by rw [pow_succ]; ring

/-- Differentiate the polynomial tail integral, lowering its degree by one. -/
private theorem hasDerivAt_tail_pow_succ {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {n j : ℕ} (hj : j + 1 < n)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => ∫ τ in Ioi y, (((τ - y) ^ (j + 1) : ℝ) : ℂ) * f τ)
      (-((j : ℂ) + 1) * ∫ τ in Ioi t, (((τ - t) ^ j : ℝ) : ℂ) * f τ) t := by
  let A (i : ℕ) (y : ℝ) := ∫ τ in Ioi y, (((τ - t) ^ (j + 1 - i) : ℝ) : ℂ) * f τ
  let c (i : ℕ) : ℂ := ((j + 1).choose i : ℕ)
  let B (i : ℕ) (y : ℝ) := ((t : ℂ) - y) ^ i * A i y * c i
  have hA (i : ℕ) : HasDerivAt (A i) (-(((t - t) ^ (j + 1 - i) : ℝ) : ℂ) * f t) t := by
    have hcut (a : ℝ) (ha : 0 < a) :
        IntegrableOn (fun τ => (((τ - t) ^ (j + 1 - i) : ℝ) : ℂ) * f τ) (Ioi a) :=
      integrableOn_pow_sub_mul_of_weighted hf (by omega) hP t ha
    have hc : ContinuousAt (fun r : ℝ => f r) t :=
      (hf t ht).continuousAt (Ioi_mem_nhds ht)
    have hp : Continuous (fun r : ℝ => (((r - t) ^ (j + 1 - i) : ℝ) : ℂ)) := by fun_prop
    simpa only [A, neg_mul] using
      LiouvilleGreen.hasDerivAt_integral_Ioi hcut ht (hp.continuousAt.mul hc)
  let d (i : ℕ) : ℂ :=
    ((i : ℂ) * ((t : ℂ) - t) ^ (i - 1) * (-1) * A i t +
      ((t : ℂ) - t) ^ i * (-(((t - t) ^ (j + 1 - i) : ℝ) : ℂ) * f t)) * c i
  have hB (i : ℕ) : HasDerivAt (B i) (d i) t := by
    have hc : HasDerivAt (fun y : ℝ => (t : ℂ) - y) (-1) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub (t : ℂ)
    simpa only [B, d, Pi.pow_apply, Pi.mul_apply] using (((hc.pow i).mul (hA i)).mul_const (c i))
  have h₀ : d 0 = 0 := by
    simp [d, c, zero_pow (Nat.succ_ne_zero j)]
  have h₁ : d 1 = -((j : ℂ) + 1) * A 1 t := by simp [d, c, Nat.choose_one_right]; ring
  have hrest (i : ℕ) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) : d i = 0 := by
    have hi : i - 1 ≠ 0 := by omega
    simp [d, zero_pow hi, zero_pow hi₀]
  have hsum : ∑ i ∈ range (j + 1 + 1), d i = -((j : ℂ) + 1) * A 1 t := by
    rw [sum_eq_single 1, h₁]
    · intro i _ hi
      by_cases hi₀ : i = 0
      · rwa [hi₀]
      · exact hrest i hi₀ hi
    · simp [Finset.mem_range]
  have hD := HasDerivAt.fun_sum (u := range (j + 1 + 1)) (fun i _ => hB i)
  rw [hsum] at hD
  have heq : (fun y => ∑ i ∈ range (j + 1 + 1), B i y) =ᶠ[𝓝 t]
      (fun y : ℝ => ∫ τ in Ioi y, (((τ - y) ^ (j + 1) : ℝ) : ℂ) * f τ) := by
    filter_upwards [Ioi_mem_nhds ht] with y (hy : 0 < y)
    simp only [B, A, ← integral_const_mul, ← integral_mul_const]
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      push_cast
      rw [show (τ : ℂ) - y = ((t : ℂ) - y) + ((τ : ℂ) - t) by ring, add_pow, sum_mul]
      apply sum_congr rfl
      intro i _
      dsimp [c]
      ring
    · intro i _
      exact ((integrableOn_pow_sub_mul_of_weighted hf (by omega) hP t hy).const_mul _).mul_const _
  simpa only [A, Nat.add_sub_cancel] using hD.congr_of_eventuallyEq heq.symm

/-- The order-zero remainder is the input function. -/
private theorem repeatedRemainder_zero (f : ℝ → ℂ) : repeatedRemainder 0 f = f := by
  funext t
  simp [repeatedRemainder_def]

/-- The remainder of order `j+1` is the signed tail integral with weight `(τ-t)^j/j!`. -/
private theorem repeatedRemainder_succ (j : ℕ) (f : ℝ → ℂ) : repeatedRemainder (j + 1) f =
    fun t => (-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ) *
      ∫ τ in Ioi t, (((τ - t) ^ j : ℝ) : ℂ) * f τ := by
  funext t
  simp only [repeatedRemainder_def, repeatedTailIntegral_def, Nat.add_one_ne_zero,
    ite_false, Nat.add_sub_cancel]

/-- The derivative of a signed repeated tail integral lowers its order. -/
private theorem hasDerivAt_repeatedRemainder_succ {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {n j : ℕ} (hj : j < n)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (repeatedRemainder (j + 1) f) (repeatedRemainder j f t) t := by
  cases j with
  | zero =>
    have hcut (a : ℝ) (ha : 0 < a) : IntegrableOn f (Ioi a) := by
      simpa using integrableOn_pow_sub_mul_of_weighted hf hj hP 0 ha
    have hc : ContinuousAt f t := (hf t ht).continuousAt (Ioi_mem_nhds ht)
    have h := (LiouvilleGreen.hasDerivAt_integral_Ioi hcut ht hc).neg
    rw [repeatedRemainder_succ, repeatedRemainder_zero]
    have he : (-fun y : ℝ => ∫ t in Ioi y, f t) = fun y : ℝ => -∫ t in Ioi y, f t := rfl
    rw [he] at h
    simpa using h
  | succ j =>
    have h := (hasDerivAt_tail_pow_succ hf hj hP ht).const_mul
      ((-1 : ℂ) ^ (j + 2) / ((j + 1).factorial : ℂ))
    have he : (-1 : ℂ) ^ (j + 2) / ((j + 1).factorial : ℂ) * (-((j : ℂ) + 1)) =
        (-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ (-1 : ℂ) (j + 1), Nat.factorial_succ]
      push_cast
      have hj' : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
      field_simp
    rw [← mul_assoc, he] at h
    change HasDerivAt (repeatedRemainder ((j + 1) + 1) f) (repeatedRemainder (j + 1) f t) t
    rw [repeatedRemainder_succ (j + 1) f, repeatedRemainder_succ j f]
    exact h

/-- If `f` is continuous on the positive half-line and `tⁿ ‖f(t)‖ / (1 + t)` is integrable there,
each repeated remainder of order at most `n` is continuous there. -/
theorem continuousOn_repeatedRemainder {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    {n j : ℕ} (hj : j ≤ n) (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0)) :
    ContinuousOn (repeatedRemainder j f) (Ioi 0) := by
  cases j with
  | zero => simpa [repeatedRemainder_zero] using hf
  | succ j =>
    intro t ht
    have hd := hasDerivAt_repeatedRemainder_succ hf (Nat.lt_of_succ_le hj) hP ht
    exact hd.continuousAt.continuousWithinAt

/-- The reciprocal Gamma recurrence, including the zero of `1/Γ` at `0`. -/
private theorem inv_Gamma_eq_mul_inv_Gamma_add_one (r : ℝ) :
    (Real.Gamma r)⁻¹ = r * (Real.Gamma (r + 1))⁻¹ := by
  by_cases hr : r = 0
  · simp [hr, Real.Gamma_zero]
  · rw [Real.Gamma_add_one hr, mul_inv_rev, ← mul_assoc, mul_comm r,
      mul_assoc, mul_inv_cancel₀ hr, mul_one]

/-- The descending product represents the Gamma quotient whenever the starting Gamma value
is nonzero, including when a factor in the product vanishes. -/
theorem Gamma_div_Gamma_sub_natCast {μ : ℝ} (hμ : Real.Gamma (μ + 1) ≠ 0) (n : ℕ) :
    Real.Gamma (μ + 1) / Real.Gamma (μ + 1 - n) = ∏ j ∈ Finset.range n, (μ - j) := by
  induction n with
  | zero => simp [hμ]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_succ, div_eq_mul_inv,
      inv_Gamma_eq_mul_inv_Gamma_add_one (μ + 1 - ((n : ℝ) + 1)),
      show μ + 1 - ((n : ℝ) + 1) = μ - n by ring,
      show μ - (n : ℝ) + 1 = μ + 1 - n by ring]
    ring

/-- The weighted repeated remainder `t^k f_{n,n-k}` is integrable on finite positive intervals. -/
theorem integrableOn_pow_mul_repeatedRemainder {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {n k : ℕ} (hk : k ≤ n)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0))
    {R : ℝ} (_hR : 0 < R) :
    IntegrableOn (fun t : ℝ => ((t ^ k : ℝ) : ℂ) * repeatedRemainder (n - k) f t) (Ioc 0 R) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [Nat.sub_self, repeatedRemainder_zero]
    have hmajor := (hP.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0)).const_mul (1 + R)
    refine hmajor.mono' ?_ ?_
    · exact ((by fun_prop : Continuous (fun t : ℝ => ((t ^ k : ℝ) : ℂ))).continuousOn.mul
        (hf.mono Ioc_subset_Ioi_self) |>.aestronglyMeasurable measurableSet_Ioc)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.1.le _),
        ← mul_div_assoc, le_div_iff₀ (by linarith [ht.1] : 0 < 1 + t)]
      calc
        _ ≤ t ^ k * ‖f t‖ * (1 + R) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by have := ht.1; positivity)
        _ = _ := by ring
  · classical
    let j := n - k - 1
    let F := (Ioi (0 : ℝ)).indicator f
    let g (t : ℝ) : ℂ := ((t ^ k : ℝ) : ℂ) * F t
    let H (p : ℝ × ℝ) : ℂ := if p.1 < p.2 then
      ((p.1 ^ k / (1 + p.1) ^ 2 : ℝ) : ℂ) * (((p.2 - p.1) ^ j : ℝ) : ℂ) * F p.2 else 0
    have hF : Measurable F := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hg : StronglyMeasurable g :=
      (by dsimp only [g]; fun_prop : Measurable g).stronglyMeasurable
    have hp : IntegrableOn (fun τ : ℝ => τ ^ (j + 1) * ‖g τ‖ / (1 + τ)) (Ioi 0) := by
      refine hP.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have hj : j + 1 + k = n := by dsimp [j]; omega
      simp only [g, F, indicator_of_mem ht, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg ht.le _), ← mul_assoc, ← pow_add, hj]
    have hHm : StronglyMeasurable H := by
      refine Measurable.stronglyMeasurable (Measurable.ite
        (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const)
      fun_prop
    have hH : Integrable H ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine (integrable_tailKernel hg hp).mono' hHm.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2
        (Eventually.of_forall fun p hp => ?_)
      simp only [H, g]
      split_ifs with h
      · have ht₀ := hp.1
        have hτ₀ := hp.2
        have hpow := pow_le_pow_left₀ ht₀.le h.le k
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (pow_nonneg ht₀.le _) (sq_nonneg _)),
          Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr h.le) _),
          Real.norm_of_nonneg (pow_nonneg hτ₀.le _)]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ ≤ p.2 ^ k * ((1 + p.1) ^ 2)⁻¹ * (p.2 - p.1) ^ j * ‖F p.2‖ := by gcongr
          _ = _ := by ring
      · simp
    have hint : IntegrableOn (fun t => ∫ τ in Ioi (0 : ℝ), H (t, τ)) (Ioi 0) :=
      hH.integral_prod_left
    have he (t : ℝ) (ht : 0 < t) : (∫ τ in Ioi (0 : ℝ), H (t, τ)) =
        ((t ^ k / (1 + t) ^ 2 : ℝ) : ℂ) * ∫ τ in Ioi t, (((τ - t) ^ j : ℝ) : ℂ) * f τ := by
      have hset : Ioi (0 : ℝ) ∩ Ioi t = Ioi t := inter_eq_right.mpr (Ioi_subset_Ioi ht.le)
      let A (τ : ℝ) := ((t ^ k / (1 + t) ^ 2 : ℝ) : ℂ) * (((τ - t) ^ j : ℝ) : ℂ) * F τ
      change (∫ τ in Ioi (0 : ℝ), (Ioi t).indicator A τ) = _
      rw [setIntegral_indicator measurableSet_Ioi, hset, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => ?_)
      dsimp only [A, F]
      rw [indicator_of_mem (show τ ∈ Set.Ioi (0 : ℝ) from ht.trans (mem_Ioi.mp hτ))]
      ring
    have hj : n - k = j + 1 := by dsimp [j]; omega
    let C : ℂ := (-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ)
    have hintR := (hint.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0)).const_mul C
    have hI : IntegrableOn (fun t : ℝ => (((1 + t) ^ 2 : ℝ) : ℂ) *
        (C * ∫ τ in Ioi (0 : ℝ), H (t, τ))) (Ioc 0 R) := by
      apply hintR.bdd_mul (c := (1 + R) ^ 2) (by fun_prop)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) _
    refine hI.congr_fun (fun t ht => ?_) measurableSet_Ioc
    dsimp only
    rw [hj, repeatedRemainder_succ, he t ht.1]
    dsimp [C]
    push_cast
    have ht₀ : (1 + (t : ℂ)) ≠ 0 := by
      exact_mod_cast (show (1 + t) ≠ 0 by linarith [ht.1])
    field_simp [ht₀]

/-- The extra factor of `t` gives zero trace at the lower end for the Euler derivative. -/
private theorem tendsto_pow_mul_repeatedRemainder_zero {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {n k : ℕ} (hk : k < n)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0)) :
    Tendsto (fun t : ℝ => ((t ^ (k + 1) : ℝ) : ℂ) * repeatedRemainder (n - k) f t)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let j := n - k - 1
  let F := (Ioi (0 : ℝ)).indicator f
  let K (t τ : ℝ) : ℂ := if t < τ then (((t ^ (k + 1) * (τ - t) ^ j : ℝ)) : ℂ) * F τ else 0
  let W (τ : ℝ) := τ ^ n * ‖f τ‖ / (1 + τ)
  have hj : k + 1 + j = n := by dsimp [j]; omega
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hK (t : ℝ) : Measurable (K t) := by
    dsimp only [K]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  have hmajor : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ‖K t τ‖ ≤ 2 * W τ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with t (ht : 0 < t) (ht₁ : t < 1)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    have hp : 0 ≤ W τ := by dsimp [W]; positivity
    simp only [K]
    split_ifs with h
    · have hpow : t ^ (k + 1) * τ ^ j * (1 + τ) ≤ 2 * τ ^ n := by
        rcases le_or_gt τ 1 with hτ₁ | hτ₁
        · calc
            _ ≤ τ ^ (k + 1) * τ ^ j * 2 := by gcongr; linarith
            _ = _ := by rw [← pow_add, hj]; ring
        · calc
            _ ≤ τ ^ k * τ ^ j * (2 * τ) := by
              gcongr
              · calc
                  t ^ (k + 1) = t ^ k * t := pow_succ _ _
                  _ ≤ τ ^ k * 1 := by gcongr
                  _ = _ := mul_one _
              · linarith
            _ = 2 * (τ ^ (k + 1) * τ ^ j) := by rw [pow_succ]; ring
            _ = _ := by rw [← pow_add, hj]
      simp only [F, indicator_of_mem (show τ ∈ Set.Ioi (0 : ℝ) from hτ),
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (k + 1) * (τ - t) ^ j)]
      dsimp [W]
      rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1 + τ)]
      have hpoint := pow_le_pow_left₀ (sub_nonneg.mpr h.le) (show τ - t ≤ τ by linarith) j
      calc
        _ = t ^ (k + 1) * (τ - t) ^ j * (1 + τ) * ‖f τ‖ := by ring
        _ ≤ t ^ (k + 1) * τ ^ j * (1 + τ) * ‖f τ‖ := by gcongr
        _ ≤ (2 * τ ^ n) * ‖f τ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = _ := by ring
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp
  have hlim : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (K · τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_)
    have hcont : Continuous (fun t : ℝ => (((t ^ (k + 1) * (τ - t) ^ j : ℝ)) : ℂ) * F τ) := by
      fun_prop
    have hh := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.ofReal_zero] at hh
    apply hh.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)] with t ht
    simp only [K, ite_eq_left (show t < τ from ht)]
  have hd := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun τ => 2 * W τ) (Eventually.of_forall fun t => (hK t).aestronglyMeasurable)
    hmajor (hP.const_mul 2) (f := fun _ => (0 : ℂ)) hlim
  rw [integral_zero] at hd
  let C : ℂ := (-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ)
  have he (t : ℝ) (ht : 0 < t) : (∫ τ in Ioi (0 : ℝ), K t τ) =
      ((t ^ (k + 1) : ℝ) : ℂ) * ∫ τ in Ioi t, (((τ - t) ^ j : ℝ) : ℂ) * f τ := by
    let A (τ : ℝ) := (((t ^ (k + 1) * (τ - t) ^ j : ℝ)) : ℂ) * F τ
    change (∫ τ in Ioi (0 : ℝ), (Ioi t).indicator A τ) = _
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi ht.le), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    dsimp only [A, F]
    rw [indicator_of_mem (show τ ∈ Set.Ioi (0 : ℝ) from ht.trans (mem_Ioi.mp hτ)),
      Complex.ofReal_mul]
    ring
  have hC := hd.const_mul C
  rw [mul_zero] at hC
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [he t ht, show n - k = j + 1 by dsimp [j]; omega, repeatedRemainder_succ]
  dsimp [C]
  ring

/-- The binomial coefficient times the falling factorial of `μ` in the iterated Euler expansion.
-/
private def fractionalEulerWeight (μ : ℝ) (k j : ℕ) : ℂ :=
  ((k.choose j : ℕ) : ℂ) * ∏ i ∈ range (k - j), ((μ : ℂ) - i)

/-- The falling-product version of Pascal's identity for the shifted Euler derivative. -/
private theorem sum_fractionalEulerWeight_succ (μ : ℝ) (k : ℕ) (g : ℕ → ℂ) :
    ∑ j ∈ range (k + 1), fractionalEulerWeight μ k j *
      (((μ : ℂ) + j - k) * g j + g (j + 1)) =
        ∑ j ∈ range (k + 2), fractionalEulerWeight μ (k + 1) j * g j := by
  let c (j : ℕ) := ((k.choose j : ℕ) : ℂ) * ∏ i ∈ range (k + 1 - j), ((μ : ℂ) - i)
  let d (j : ℕ) := if j = 0 then 0 else
    ((k.choose (j - 1) : ℕ) : ℂ) * ∏ i ∈ range (k + 1 - j), ((μ : ℂ) - i)
  have he (j : ℕ) (hj : j ∈ range (k + 1)) :
      fractionalEulerWeight μ k j * ((μ : ℂ) + j - k) = c j := by
    have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    have hidx : k + 1 - j = (k - j) + 1 := by omega
    dsimp [fractionalEulerWeight, c]
    rw [hidx, prod_range_succ, Nat.cast_sub hjk]
    ring
  have h₁ : (∑ j ∈ range (k + 1), fractionalEulerWeight μ k j * (((μ : ℂ) + j - k) * g j)) =
      ∑ j ∈ range (k + 2), c j * g j := by
    conv_rhs => rw [show k + 2 = (k + 1) + 1 by omega, sum_range_succ]
    have hzero : c (k + 1) = 0 := by
      simp [c]
    rw [hzero, zero_mul, add_zero]
    exact sum_congr rfl fun j hj => by rw [← mul_assoc, he j hj]
  have h₂ : (∑ j ∈ range (k + 1), fractionalEulerWeight μ k j * g (j + 1)) =
      ∑ j ∈ range (k + 2), d j * g j := by
    conv_rhs => rw [show k + 2 = (k + 1) + 1 by omega, sum_range_succ']
    have hzero : d 0 = 0 := by simp [d]
    rw [hzero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j _hj
    simp only [d, fractionalEulerWeight, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_add_right, Nat.add_sub_cancel]
  simp only [mul_add, sum_add_distrib]
  rw [h₁, h₂, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  cases j with
  | zero => simp [c, d, fractionalEulerWeight]
  | succ j =>
    simp only [fractionalEulerWeight, c, d, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      Nat.choose_succ_succ', Nat.cast_add]
    ring

/-- Transfer the `n`th weak derivative of the repeated fractional tail to its weighted Leibniz
remainder. This is the test-function form of the remainder transfer in DLMF 2.6.47. -/
theorem kPlusPairing_riemannLiouvilleIntegral_repeatedRemainder {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hP : IntegrableOn (fun τ : ℝ => τ ^ n * ‖f τ‖ / (1 + τ)) (Ioi 0))
    {φ : ℝ → ℂ} (hφ : IsCompactTest φ) :
    kPlusPairing n (riemannLiouvilleIntegral μ (repeatedRemainder n f))
        (fun t => (t : ℂ) ^ n * φ t) =
      kPlusPairing 0 (fun x => fractionalRemainder μ f n x) φ := by
  let r (j : ℕ) (t : ℝ) := ((t ^ j : ℝ) : ℂ) * repeatedRemainder (n - j) f t
  let J (j : ℕ) := riemannLiouvilleIntegral μ (r j)
  have hK (R : ℝ) (hR : 0 < R) : IntegrableOn (rpowKernel μ) (Ioc 0 R) :=
    integrableOn_rpowKernel hμ hR
  have hKc : ContinuousOn (rpowKernel μ) (Ioi 0) := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const (fun _ ht => Or.inl (ne_of_gt ht)))
  have hrc {j : ℕ} (_hj : j ≤ n) : ContinuousOn (r j) (Ioi 0) := by
    exact (by fun_prop : Continuous (fun t : ℝ => ((t ^ j : ℝ) : ℂ))).continuousOn.mul
      (continuousOn_repeatedRemainder hf (Nat.sub_le n j) hP)
  have hrI {j : ℕ} (hj : j ≤ n) (R : ℝ) (hR : 0 < R) : IntegrableOn (r j) (Ioc 0 R) :=
    integrableOn_pow_mul_repeatedRemainder hf hj hP hR
  have hJ {j : ℕ} (hj : j ≤ n) (R : ℝ) (hR : 0 < R) : IntegrableOn (J j) (Ioc 0 R) := by
    have he := funext (riemannLiouvilleIntegral_eq_convolution μ (r j))
    change IntegrableOn (riemannLiouvilleIntegral μ (r j)) (Ioc 0 R)
    rw [he]
    exact (integrableOn_halfLineConvolution hK (hrI hj) hR).const_mul _
  have hzero {j : ℕ} (hj : j < n) : Tendsto (fun t : ℝ => (t : ℂ) * r j t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_pow_mul_repeatedRemainder_zero hf hj hP
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    dsimp only [r]
    push_cast
    ring
  have hrDeriv {j : ℕ} (hj : j < n) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s : ℝ => (s : ℂ) * r j s) (r j t + ((j : ℂ) * r j t + r (j + 1) t)) t := by
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    have hh := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow (j + 1)).mul
      (hasDerivAt_repeatedRemainder_succ hf (by omega : n - (j + 1) < n) hP ht)
    rw [← hsub] at hh
    convert hh using 1
    · funext t
      simp only [r, Pi.mul_apply, Pi.pow_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_pow, pow_succ]
      ring
    · simp only [r, Pi.pow_apply, Complex.ofRealCLM_apply, Complex.ofReal_pow, Nat.add_sub_cancel,
        pow_succ, Nat.cast_add, Nat.cast_one, Complex.ofReal_one, mul_one]
      ring
  have hsplit {j : ℕ} (hj : j < n) (t : ℝ) (ht : 0 < t) :
      riemannLiouvilleIntegral μ (fun s => (j : ℂ) * r j s + r (j + 1) s) t =
        (j : ℂ) * J j t + J (j + 1) t := by
    have hK₁ := integrableOn_halfLineConvolution_integrand hKc (hrc hj.le) hK (hrI hj.le) ht
    have hK₂ := integrableOn_halfLineConvolution_integrand hKc (hrc hj) hK (hrI hj) ht
    simp only [J, riemannLiouvilleIntegral_eq_convolution, halfLineConvolution_def,
      intervalIntegral.integral_of_le ht.le, mul_add, rpowKernel_def]
    have he (a) : (((t - a) ^ (μ - 1) : ℝ) : ℂ) * ((j : ℂ) * r j a) =
        (j : ℂ) * ((((t - a) ^ (μ - 1) : ℝ) : ℂ) * r j a) := by ring
    simp only [he]
    simp only [rpowKernel_def] at hK₁ hK₂
    rw [integral_add (hK₁.const_mul _) hK₂, integral_const_mul]
    ring
  have hEuler {k j : ℕ} (hj : j < n) {ψ : ℝ → ℂ} (hψ : IsCompactTest ψ) :
      kPlusPairing 0 (J j) (eulerDerivativeTest k ψ) =
        ((μ : ℂ) + j - k) * kPlusPairing 0 (J j) ψ + kPlusPairing 0 (J (j + 1)) ψ := by
    have hE := kPlusPairing_riemannLiouvilleIntegral_shifted_euler hμ (hrc hj.le)
      ((continuousOn_const.mul (hrc hj.le)).add (hrc hj)) (hrI hj.le)
      (fun R hR => ((hrI hj.le R hR).const_mul _).add (hrI hj R hR))
      (hrDeriv hj) (hzero hj) hψ k
    change kPlusPairing 0 (J j) _ = ((μ : ℂ) - k) * kPlusPairing 0 (J j) ψ +
      kPlusPairing 0 (riemannLiouvilleIntegral μ (fun s => (j : ℂ) * r j s + r (j + 1) s)) ψ at hE
    rw [kPlusPairing_congr_positive (hsplit hj) 0 ψ,
      kPlusPairing_add (fun R hR => (hJ hj.le R hR).const_mul _) (hJ hj) 0 hψ,
      kPlusPairing_const_mul] at hE
    rw [hE]
    ring
  have htransfer (k : ℕ) (hk : k ≤ n) {ψ : ℝ → ℂ} (hψ : IsCompactTest ψ) :
      kPlusPairing k (J 0) (fun t => (t : ℂ) ^ k * ψ t) =
        ∑ j ∈ range (k + 1), fractionalEulerWeight μ k j * kPlusPairing 0 (J j) ψ := by
    induction k generalizing ψ with
    | zero => simp [fractionalEulerWeight]
    | succ k ih =>
      rw [kPlusPairing_pow_succ_test hψ, ih (by omega) (isCompactTest_eulerDerivativeTest hψ k),
        ← sum_fractionalEulerWeight_succ]
      refine sum_congr rfl fun j hj => ?_
      rw [hEuler (by have := mem_range.mp hj; omega) hψ]
  have hJ₀ : J 0 = riemannLiouvilleIntegral μ (repeatedRemainder n f) := by
    change riemannLiouvilleIntegral μ (r 0) = riemannLiouvilleIntegral μ (repeatedRemainder n f)
    have he : r 0 = repeatedRemainder n f := by funext t; simp [r]
    rw [he]
  rw [← hJ₀, htransfer n le_rfl hφ, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hcoeff (j : ℕ) (hj : j ∈ range (n + 1)) :
      fractionalEulerWeight μ n (n - j) =
        ((n.choose j : ℝ) * (Real.Gamma (μ + 1) / Real.Gamma (μ + 1 - j)) : ℝ) := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [fractionalEulerWeight, Nat.choose_symm hjn, Nat.sub_sub_self hjn,
      Gamma_div_Gamma_sub_natCast (Real.Gamma_pos_of_pos (by linarith)).ne']
    push_cast
    rfl
  have hJreflect (j : ℕ) (hj : j ∈ range (n + 1)) :
      J (n - j) = riemannLiouvilleIntegral μ
        (fun t : ℝ => ((t ^ (n - j) : ℝ) : ℂ) * repeatedRemainder j f t) := by
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [J, r, Nat.sub_sub_self hjn]
  have hrw : (fun x => fractionalRemainder μ f n x) = fun x =>
      ∑ j ∈ range (n + 1), fractionalEulerWeight μ n (n - j) * J (n - j) x := by
    funext x
    rw [fractionalRemainder_def]
    exact sum_congr rfl fun j hj => by rw [hcoeff j hj, hJreflect j hj]
  rw [hrw]
  simp only [kPlusPairing, iteratedDeriv_zero, pow_zero, one_mul, sum_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    simp only [mul_assoc, integral_const_mul]
  · intro j _hj
    simpa only [mul_assoc] using (integrableOn_mul_of_continuous_hasCompactSupport
      (hJ (Nat.sub_le n j)) hφ.1.continuous hφ.2).const_mul (fractionalEulerWeight μ n (n - j))

end DLMF.AsymptoticApproximations
