/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.QFamilies
public import Mathlib.Analysis.Analytic.Basic
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Askey–Wilson spectral equation and Laurent analyticity

The terminating representation of DLMF 18.28.1_5 is an eigenfunction of the second-order
operator in DLMF 18.28.6_1–18.28.6_2. Clearing its Laurent-variable poles gives an identity
at every nonzero argument. The proof uses the triangular action on the paired Newton basis
and a telescoping relation between its scalar coefficients.

The complex-base theorem requires only a nonzero base and nonvanishing finite denominator
factors through the prescribed degree. Its real-base corollary assumes `0<q<1` and the
corresponding parameter factors. Degree zero has no regularity conditions. Laurent inversion
and analyticity away from zero hold for all complex parameters and bases, retaining
zero-denominator totalization of the finite sum.
-/

public noncomputable section
open Complex Finset DLMF.QSeries
namespace DLMF.OrthogonalPolynomials.AskeyWilsonDifference
/-- The paired finite shifted factorial used as the Askey–Wilson Newton basis. -/
private def kernel (a q : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  qPochhammer (a * z) q k * qPochhammer (a / z) q k
/-- The finite paired-product definition of the Newton basis. -/
private theorem kernel_def (a q : ℂ) (k : ℕ) (z : ℂ) : kernel a q k z =
    qPochhammer (a * z) q k * qPochhammer (a / z) q k := by simp only [kernel]
/-- Increasing the basis degree multiplies by the next quadratic Laurent factor. -/
private theorem kernel_succ (a q z : ℂ) (k : ℕ) :
    kernel a q (k + 1) z = kernel a q k z *
      (1 - a * z * q ^ k) * (1 - a / z * q ^ k) := by
  simp only [kernel_def, qPochhammer_succ]
  ring
/-- Clearing the first positive-shift factor gives the shifted Newton basis. -/
private theorem kernel_shift_mul (a q : ℂ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) (hq : q ≠ 0) :
    (1 - a * z) * kernel a q (k + 1) (q * z) =
      kernel a q k z * (1 - a * z * q ^ k) * (1 - a * z * q ^ (k + 1)) *
        (1 - a / (q * z)) := by
  have hStart (c : ℂ) (m : ℕ) :
      (1 - c) * qPochhammer (c * q) q m = qPochhammer c q m * (1 - c * q ^ m) := by
    rw [← qPochhammer_succ, show m + 1 = 1 + m by omega, qPochhammer_add]
    simp only [qPochhammer_one, pow_one]
  have hi : a / (q * z) * q = a / z := by field_simp
  have hPi : qPochhammer (a / (q * z)) q (k + 1) =
      (1 - a / (q * z)) * qPochhammer (a / z) q k := by
    rw [show k + 1 = 1 + k by omega, qPochhammer_add, qPochhammer_one, pow_one, hi]
  rw [kernel_def, hPi]
  have hm : a * (q * z) = (a * z) * q := by ring
  rw [hm]
  calc
    _ = ((1 - a * z) * qPochhammer (a * z * q) q (k + 1)) *
        (1 - a / (q * z)) * qPochhammer (a / z) q k := by ring
    _ = _ := by rw [hStart, qPochhammer_succ, kernel_def]; ring
/-- Inversion preserves the paired Newton basis, including the totalized origin. -/
private theorem kernel_inv (a q z : ℂ) (k : ℕ) : kernel a q k z⁻¹ = kernel a q k z := by
  simp only [kernel_def, div_eq_mul_inv, inv_inv, mul_comm]
/-- Clearing the first negative-shift factor gives the shifted Newton basis. -/
private theorem kernel_inv_shift_mul (a q : ℂ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) (hq : q ≠ 0) :
    (1 - a / z) * kernel a q (k + 1) (z / q) =
      kernel a q k z * (1 - a / z * q ^ k) * (1 - a / z * q ^ (k + 1)) *
        (1 - a * z / q) := by
  have h := kernel_shift_mul a q k (inv_ne_zero hz) hq
  have hi : (q * z⁻¹)⁻¹ = z / q := by field_simp
  rw [← kernel_inv _ _ (q * z⁻¹), hi, kernel_inv] at h
  simpa only [div_inv_eq_mul, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm,
    mul_left_comm, mul_assoc] using h
/-- The cleared Askey–Wilson operator is triangular on its paired Newton basis. -/
private theorem kernel_difference_equation_mul (a b c d q : ℂ) (hq : q ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (k : ℕ) :
    q ^ (k + 1) *
      ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) *
        (kernel a q (k + 1) (q * z) - kernel a q (k + 1) z) -
      (z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) *
        (kernel a q (k + 1) (z / q) - kernel a q (k + 1) z)) =
      (1 - q ^ (k + 1)) * ((1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)) *
        ((1 - a * b * c * d * q ^ k) * kernel a q (k + 1) z -
          (1 - a * b * q ^ k) * (1 - a * c * q ^ k) * (1 - a * d * q ^ k) *
            kernel a q k z) := by
  have hAlg (s U V W X : ℂ)
      (h₁ : (1 - a * z) * U =
        X * (1 - a * z * s) * (1 - a * z * s * q) * (1 - a / (q * z)))
      (h₂ : (1 - a / z) * V =
        X * (1 - a / z * s) * (1 - a / z * s * q) * (1 - a * z / q))
      (h₃ : W = X * (1 - a * z * s) * (1 - a / z * s)) :
      q * s *
        ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) * (U - W) -
        (z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) * (V - W)) =
        (1 - q * s) * ((1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)) *
          ((1 - a * b * c * d * s) * W -
            (1 - a * b * s) * (1 - a * c * s) * (1 - a * d * s) * X) := by
    calc
      _ = q * s *
        ((1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) * ((1 - a * z) * U) -
        z * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) * ((1 - a / z) * V) +
        ((z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) -
          (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q)) * W) := by
        field_simp [hz]
        ring
      _ = _ := by
        rw [h₁, h₂, h₃]
        field_simp [hq, hz]
        ring
  have h₁ := kernel_shift_mul a q k hz hq
  have h₂ := kernel_inv_shift_mul a q k hz hq
  have h := hAlg (q ^ k) _ _ _ _
    (by simpa only [pow_succ, mul_assoc] using h₁)
    (by simpa only [pow_succ, mul_assoc] using h₂) (kernel_succ a q z k)
  simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

/-- The scalar coefficient of a paired Newton basis factor in the terminating series. -/
private def coefficient (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  q ^ k * qPochhammer (q⁻¹ ^ n) q k *
    qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k /
      (qPochhammer (a * b) q k * qPochhammer (a * c) q k *
        qPochhammer (a * d) q k * qPochhammer q q k)
/-- The finite-product quotient defining the scalar coefficient. -/
private theorem coefficient_def (a b c d q : ℂ) (n k : ℕ) : coefficient a b c d q n k =
    q ^ k * qPochhammer (q⁻¹ ^ n) q k *
      qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k /
        (qPochhammer (a * b) q k * qPochhammer (a * c) q k *
          qPochhammer (a * d) q k * qPochhammer q q k) := by simp only [coefficient]
/-- The shifted spectral value for the Askey–Wilson operator. -/
private def spectralValue (T q : ℂ) (n : ℕ) : ℂ :=
  ((1 - q ^ n) / q ^ n) * (1 - T * q ^ ((n : ℤ) - 1))
/-- The defining shifted Askey–Wilson spectral value. -/
private theorem spectralValue_def (T q : ℂ) (n : ℕ) : spectralValue T q n =
    ((1 - q ^ n) / q ^ n) * (1 - T * q ^ ((n : ℤ) - 1)) := by simp only [spectralValue]
/-- The scalar coefficients satisfy the terminating-series first-order ratio relation. -/
private theorem coefficient_succ_eq (a b c d q : ℂ) (n k : ℕ) :
    coefficient a b c d q n (k + 1) = coefficient a b c d q n k * q *
      (1 - q⁻¹ ^ n * q ^ k) * (1 - a * b * c * d * q ^ ((n : ℤ) - 1) * q ^ k) /
        ((1 - a * b * q ^ k) * (1 - a * c * q ^ k) *
          (1 - a * d * q ^ k) * (1 - q ^ (k + 1))) := by
  simp only [coefficient_def, qPochhammer_succ, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring
/-- Consecutive terminating-series coefficients match the triangular operator coefficients. -/
private theorem coefficient_succ_mul {a b c d q : ℂ} (hq0 : q ≠ 0) (n k : ℕ)
    (hregular : (1 - a * b * q ^ k) * (1 - a * c * q ^ k) *
      (1 - a * d * q ^ k) * (1 - q ^ (k + 1)) ≠ 0) :
    coefficient a b c d q n (k + 1) * ((1 - q ^ (k + 1)) / q ^ (k + 1)) *
      (1 - a * b * q ^ k) * (1 - a * c * q ^ k) * (1 - a * d * q ^ k) =
        coefficient a b c d q n k *
          (spectralValue (a * b * c * d) q k - spectralValue (a * b * c * d) q n)  := by
  have hCancel (C x y u v w s Q : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
      (hs : s ≠ 0) (hQ : Q ≠ 0) :
      (C * q * x * y / (u * v * w * s)) * (s / Q) * u * v * w =
        C * (q * x * y / Q) := by field_simp [hu, hv, hw, hs, hQ]
  have hpow (j : ℕ) : q ^ ((j : ℤ) - 1) = q ^ j / q := by
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_one]
  have hFactors := hregular
  simp only [mul_ne_zero_iff] at hFactors
  rcases hFactors with ⟨⟨⟨hU, hV⟩, hW⟩, hS⟩
  rw [coefficient_succ_eq, hCancel _ _ _ _ _ _ _ _ hU hV hW hS
    (pow_ne_zero (k + 1) hq0)]
  congr 1
  simp only [spectralValue_def, hpow, inv_pow, pow_succ]
  field_simp [pow_ne_zero n hq0, pow_ne_zero k hq0, hq0]
  ring
/-- The terminating Askey–Wilson series in the paired Newton basis. -/
private theorem series_eq (a b c d q : ℂ) (n : ℕ) (z : ℂ) :
    askeyWilsonLaurent a b c d q n z =
      ∑ k ∈ range (n + 1), coefficient a b c d q n k * kernel a q k z := by
  unfold askeyWilsonLaurent terminatingBasicHypergeometric
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_cons,
    List.length_nil, mul_one]
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    show (1 + (3 : ℤ) - 4) = 0 by norm_num, zpow_zero, mul_one]
  apply sum_congr rfl
  intro k _
  rw [coefficient_def, kernel_def]
  ring

end DLMF.OrthogonalPolynomials.AskeyWilsonDifference
namespace DLMF.OrthogonalPolynomials
open AskeyWilsonDifference
/-- The Askey–Wilson spectral equation with its apparent Laurent poles cleared.
This is stronger than DLMF 18.28.6_1, which assumes a positive real base: complex bases
are allowed under exact finite-product regularity. The base and Laurent variable are
nonzero; all apparent roots of the cleared denominator are included. -/
@[dlmf 18.28.E6_1
  "stronger than DLMF: complex base with finite regularity; apparent Laurent poles cleared"]
theorem askeyWilsonLaurent_difference_equation_mul' {a b c d q z : ℂ}
    (hq0 : q ≠ 0) (hz : z ≠ 0) (n : ℕ)
    (hregular : ∀ k < n, (1 - a * b * q ^ k) * (1 - a * c * q ^ k) *
      (1 - a * d * q ^ k) * (1 - q ^ (k + 1)) ≠ 0) :
    q ^ n *
      ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) *
        (askeyWilsonLaurent a b c d q n (q * z) - askeyWilsonLaurent a b c d q n z) -
      (z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) *
        (askeyWilsonLaurent a b c d q n (z / q) - askeyWilsonLaurent a b c d q n z)) =
      (1 - q ^ n) * (1 - a * b * c * d * q ^ ((n : ℤ) - 1)) *
        ((1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)) *
          askeyWilsonLaurent a b c d q n z := by
  let T := a * b * c * d
  let C (k : ℕ) := coefficient a b c d q n k
  let Φ (k : ℕ) := kernel a q k
  let F (N : ℕ) (u : ℂ) := ∑ k ∈ range (N + 1), C k * Φ k u
  let D (f : ℂ → ℂ) :=
    (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) *
      (f (q * z) - f z) -
    (z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) * (f (z / q) - f z)
  let B := (1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)
  let L := spectralValue T q
  have hL0 : L 0 = 0 := by simp only [L, spectralValue_def, pow_zero, sub_self, zero_div,
    zero_mul]
  have hΦ0 (u : ℂ) : Φ 0 u = 1 := by simp only [Φ, kernel_def, qPochhammer_zero, mul_one]
  have hΦ (k : ℕ) : D (Φ (k + 1)) = B *
      (L (k + 1) * Φ (k + 1) z - ((1 - q ^ (k + 1)) / q ^ (k + 1)) *
        (1 - a * b * q ^ k) * (1 - a * c * q ^ k) * (1 - a * d * q ^ k) * Φ k z) := by
    apply mul_left_cancel₀ (pow_ne_zero (k + 1) hq0)
    have h := kernel_difference_equation_mul a b c d q hq0 hz k
    dsimp only [D, Φ, B, L, T]
    rw [h, spectralValue_def,
      show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast]
    field_simp [pow_ne_zero (k + 1) hq0]
  have hC (k : ℕ) (hk : k < n) : C (k + 1) * ((1 - q ^ (k + 1)) / q ^ (k + 1)) *
      (1 - a * b * q ^ k) * (1 - a * c * q ^ k) * (1 - a * d * q ^ k) =
        C k * (L k - L n) := coefficient_succ_mul hq0 n k (hregular k hk)
  have hF (N : ℕ) (u : ℂ) : F (N + 1) u = F N u + C (N + 1) * Φ (N + 1) u := by
    simp only [F, sum_range_succ]
  have hD (N : ℕ) : D (F (N + 1)) = D (F N) + C (N + 1) * D (Φ (N + 1)) := by
    dsimp only [D]
    rw [hF N (q * z), hF N z, hF N (z / q)]
    ring
  have hPartial : ∀ N ≤ n, D (F N) =
      B * (L n * F N z + C N * (L N - L n) * Φ N z) := by
    intro N
    induction N with
    | zero =>
      intro _
      simp only [D, F, sum_range_succ, sum_range_zero, zero_add, hΦ0, mul_one, hL0,
        zero_sub]
      ring
    | succ N ih =>
      intro hN
      rw [hD, ih (by omega), hΦ N, hF N z]
      linear_combination -(B * Φ N z) * hC N (by omega)
  have h := hPartial n le_rfl
  simp only [sub_self, mul_zero, zero_mul, add_zero] at h
  have hSeries : askeyWilsonLaurent a b c d q n = F n := funext fun u => series_eq _ _ _ _ _ _ _
  rw [hSeries]
  calc
    _ = q ^ n * (B * (L n * F n z)) := congrArg (fun u : ℂ => q ^ n * u) h
    _ = _ := by
      dsimp only [B, L, T, spectralValue]
      field_simp [pow_ne_zero n hq0]
/-- The Askey–Wilson spectral equation with a positive real base and regular finite products.
The apparent Laurent-variable poles are cleared; this is DLMF 18.28.6_1–18.28.6_2. -/
@[dlmf 18.28.E6_1 "denominator-cleared form: apparent Laurent poles included"]
theorem askeyWilsonLaurent_difference_equation_mul {a b c d z : ℂ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hz : z ≠ 0) (n : ℕ)
    (hregular : ∀ k < n, (1 - a * b * (q : ℂ) ^ k) * (1 - a * c * (q : ℂ) ^ k) *
      (1 - a * d * (q : ℂ) ^ k) ≠ 0) :
    (q : ℂ) ^ n *
      ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) * (z ^ 2 - q) *
        (askeyWilsonLaurent a b c d q n ((q : ℂ) * z) - askeyWilsonLaurent a b c d q n z) -
      (z - a) * (z - b) * (z - c) * (z - d) * (1 - q * z ^ 2) *
        (askeyWilsonLaurent a b c d q n (z / q) - askeyWilsonLaurent a b c d q n z)) =
      (1 - (q : ℂ) ^ n) * (1 - a * b * c * d * (q : ℂ) ^ ((n : ℤ) - 1)) *
        ((1 - z ^ 2) * (1 - q * z ^ 2) * (z ^ 2 - q)) *
          askeyWilsonLaurent a b c d q n z := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  apply askeyWilsonLaurent_difference_equation_mul'
    (ofReal_ne_zero.mpr hq0.ne') hz n
  intro k hk
  exact mul_ne_zero (hregular k hk) (qPochhammerInf_pow_succ_ne_zero hq k)

/-- Inversion preserves the Askey–Wilson Laurent polynomial, including its totalized origin. -/
theorem askeyWilsonLaurent_inv (a b c d q z : ℂ) (n : ℕ) :
    askeyWilsonLaurent a b c d q n z⁻¹ = askeyWilsonLaurent a b c d q n z := by
  rw [series_eq, series_eq]
  apply sum_congr rfl
  intro k _
  rw [kernel_inv]

/-- Every terminating Askey–Wilson Laurent polynomial is analytic away from zero.
All complex parameters and bases are allowed, including zero finite denominators interpreted
by totalized division. -/
theorem analyticAt_askeyWilsonLaurent (a b c d q : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (askeyWilsonLaurent a b c d q n) z := by
  have hKernel (k : ℕ) : AnalyticAt ℂ (kernel a q k) z := by
    unfold kernel
    simp only [qPochhammer_eq_prod]
    fun_prop
  have hFun : askeyWilsonLaurent a b c d q n = fun u : ℂ =>
      ∑ k ∈ range (n + 1), coefficient a b c d q n k * kernel a q k u :=
    funext fun u => series_eq _ _ _ _ _ _ _
  rw [hFun]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.fun_mul (hKernel k)

end DLMF.OrthogonalPolynomials
