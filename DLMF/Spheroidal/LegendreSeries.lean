module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.OrthogonalPolynomials.LegendreAddition
import DLMF.OrthogonalPolynomials.Topics
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Spheroidal.FerrersTools
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Legendre-function series of spheroidal factors (helpers)

A solution of the three-term recurrence with the coefficients 30.3.7 that decays faster than
every geometric sequence is the coefficient sequence of an entire solution of the factor
equation of §30.3(i), expanded in the derivatives `(d/dz)^m P_{m+k}` (DLMF §30.8).
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Spheroidal

open DLMF.OrthogonalPolynomials DLMF.OrthogonalPolynomials.LegendreAddition

/-- Bonnet's recurrence for every derivative order:
`(2n+3) z P_{n+1}^{(k)} = (n+2-k) P_{n+2}^{(k)} + (n+1+k) P_n^{(k)}`. -/
theorem jet_mul_z (n k : ℕ) (z : ℂ) :
    (2 * (n : ℂ) + 3) * z * jet (n + 1) k z =
      ((n : ℂ) + 2 - k) * jet (n + 2) k z + ((n : ℂ) + 1 + k) * jet n k z := by
  rcases k with _ | k
  · have h := legendrePolynomialP_recurrence n z
    simp only [jet_zero, CharP.cast_eq_zero]
    linear_combination -h
  · have h1 := jet_raise (n + 1) k z
    have h2 := jet_lower n k z
    simp only [show n + 1 + 1 = n + 2 from rfl] at h1
    push_cast at h1 h2 ⊢
    linear_combination (-((n : ℂ) + 1 - k)) * h1 - ((n : ℂ) + k + 2) * h2

/-- The bottom case: `(2m+1) z P_m^{(m)} = P_{m+1}^{(m)}`. -/
theorem jet_mul_z_bottom (m : ℕ) (z : ℂ) :
    (2 * (m : ℂ) + 1) * z * jet m m z = jet (m + 1) m z := by
  rcases m with _ | n
  · simp [jet_zero, legendrePolynomialP_one, legendrePolynomialP_zero]
  · have h := jet_mul_z n (n + 1) z
    rw [jet_eq_zero (show n < n + 1 by omega), Pi.zero_apply] at h
    push_cast at h ⊢
    linear_combination h


/-- Bonnet's recurrence at derivative order `m`, in the Legendre index `K` (degree `m + K`). -/
theorem jet_mul_z_index (m K : ℕ) (z : ℂ) :
    (2 * ((m : ℂ) + K) + 3) * z * jet (m + (K + 1)) m z =
      ((K : ℂ) + 2) * jet (m + (K + 2)) m z + (2 * (m : ℂ) + K + 1) * jet (m + K) m z := by
  have h := jet_mul_z (m + K) m z
  rw [show m + K + 1 = m + (K + 1) by ring, show m + K + 2 = m + (K + 2) by ring] at h
  push_cast at h
  linear_combination h

/-- The coefficient of `P_{m+K+2}^{(m)}` in `z² P_{m+K}^{(m)}`. -/
def legAp (m K : ℕ) : ℂ :=
  ((K : ℂ) + 1) * ((K : ℂ) + 2) / ((2 * (K : ℂ) + 2 * m + 1) * (2 * (K : ℂ) + 2 * m + 3))

/-- The coefficient of `P_{m+K}^{(m)}` in `z² P_{m+K}^{(m)}`. -/
def legBp (m K : ℕ) : ℂ :=
  1 - 2 * (((K : ℂ) + m) * ((K : ℂ) + m + 1) - 1 + (m : ℂ) ^ 2) /
    ((2 * (K : ℂ) + 2 * m - 1) * (2 * (K : ℂ) + 2 * m + 3))

/-- The coefficient of `P_{m+K-2}^{(m)}` in `z² P_{m+K}^{(m)}`. -/
def legCp (m K : ℕ) : ℂ :=
  ((K : ℂ) + 2 * m - 1) * ((K : ℂ) + 2 * m) /
    ((2 * (K : ℂ) + 2 * m - 1) * (2 * (K : ℂ) + 2 * m + 1))

/-- A natural number plus a positive real is nonzero in the complex field. -/
private theorem natCast_add_ne_zero (a : ℕ) {c : ℝ} (hc : 0 < c) : ((a : ℂ) + (c : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < (a : ℝ) + c := by positivity
  exact_mod_cast this.ne'

/-- `z² P_{m+K+2}^{(m)} = A P_{m+K+4}^{(m)} + B P_{m+K+2}^{(m)} + C P_{m+K}^{(m)}`. -/
theorem sq_mul_jet (m K : ℕ) (z : ℂ) :
    z ^ 2 * jet (m + (K + 2)) m z = legAp m (K + 2) * jet (m + (K + 4)) m z +
      legBp m (K + 2) * jet (m + (K + 2)) m z + legCp m (K + 2) * jet (m + K) m z := by
  have r1 := jet_mul_z_index m (K + 1) z
  have r2 := jet_mul_z_index m (K + 2) z
  have r0 := jet_mul_z_index m K z
  simp only [show K + 1 + 1 = K + 2 by ring, show K + 1 + 2 = K + 3 by ring,
    show K + 2 + 2 = K + 4 by ring] at r1 r2 r0
  push_cast at r1 r2 r0
  have d1 : 2 * ((m : ℂ) + (K + 1)) + 3 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 5) (by norm_num); push_cast at this
    convert this using 1; ring
  have d2 : 2 * ((m : ℂ) + (K + 2)) + 3 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 7) (by norm_num); push_cast at this
    convert this using 1; ring
  have d0 : 2 * ((m : ℂ) + K) + 3 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 3) (by norm_num); push_cast at this
    convert this using 1; ring
  have a1 : z * jet (m + (K + 2)) m z = (((K : ℂ) + 1 + 2) * jet (m + (K + 3)) m z +
      (2 * (m : ℂ) + (K + 1) + 1) * jet (m + (K + 1)) m z) / (2 * ((m : ℂ) + (K + 1)) + 3) := by
    rw [eq_div_iff d1]; linear_combination r1
  have a2 : z * jet (m + (K + 3)) m z = (((K : ℂ) + 2 + 2) * jet (m + (K + 4)) m z +
      (2 * (m : ℂ) + (K + 2) + 1) * jet (m + (K + 2)) m z) / (2 * ((m : ℂ) + (K + 2)) + 3) := by
    rw [eq_div_iff d2]; linear_combination r2
  have a0 : z * jet (m + (K + 1)) m z = (((K : ℂ) + 2) * jet (m + (K + 2)) m z +
      (2 * (m : ℂ) + K + 1) * jet (m + K) m z) / (2 * ((m : ℂ) + K) + 3) := by
    rw [eq_div_iff d0]; linear_combination r0
  have e : z ^ 2 * jet (m + (K + 2)) m z = (((K : ℂ) + 1 + 2) * (z * jet (m + (K + 3)) m z) +
      (2 * (m : ℂ) + (K + 1) + 1) * (z * jet (m + (K + 1)) m z)) /
        (2 * ((m : ℂ) + (K + 1)) + 3) := by
    rw [pow_two, mul_assoc, a1]; ring
  rw [e, a2, a0]
  have d3 : 2 * ((K : ℂ) + 2 + m) - 1 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 3) (by norm_num); push_cast at this
    convert this using 1; ring
  have d4 : 2 * ((K : ℂ) + 2 + m) + 1 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 5) (by norm_num); push_cast at this
    convert this using 1; ring
  have d5 : 2 * ((K : ℂ) + 2 + m) + 3 ≠ 0 := by
    have := natCast_add_ne_zero (2 * m + 2 * K) (c := 7) (by norm_num); push_cast at this
    convert this using 1; ring
  simp only [legAp, legBp, legCp]
  push_cast
  field_simp
  ring


/-- Twice a natural number plus a positive real is nonzero in the complex field. -/
private theorem two_mul_natCast_add_ne_zero (m : ℕ) {c : ℝ} (hc : 0 < c) :
    2 * (m : ℂ) + (c : ℂ) ≠ 0 := by
  have := natCast_add_ne_zero (2 * m) hc; push_cast at this; exact this

/-- Twice a natural number cannot equal one. -/
private theorem two_mul_natCast_sub_one_ne_zero (m : ℕ) : 2 * (m : ℂ) - 1 ≠ 0 := by
  have h1 : 2 * (m : ℝ) - 1 ≠ 0 := by
    intro h
    have h2 : (2 * m : ℕ) = 1 := by exact_mod_cast (by linarith : 2 * (m : ℝ) = 1)
    omega
  exact_mod_cast h1

/-- `legAp` at `K = 0`. -/
theorem legAp_zero (m : ℕ) : legAp m 0 = 2 / ((2 * (m : ℂ) + 1) * (2 * m + 3)) := by
  simp only [legAp, Nat.cast_zero, mul_zero, zero_add]; ring

/-- `legBp` at `K = 0`. -/
theorem legBp_zero (m : ℕ) : legBp m 0 = 1 / (2 * (m : ℂ) + 3) := by
  have h1 := two_mul_natCast_sub_one_ne_zero m
  have h3 := two_mul_natCast_add_ne_zero m (c := 3) (by norm_num)
  push_cast at h3
  simp only [legBp, Nat.cast_zero, mul_zero, zero_add]
  field_simp
  ring

/-- `legAp` at `K = 1`. -/
theorem legAp_one (m : ℕ) : legAp m 1 = 6 / ((2 * (m : ℂ) + 3) * (2 * m + 5)) := by
  simp only [legAp, Nat.cast_one]; ring_nf

/-- `legBp` at `K = 1`. -/
theorem legBp_one (m : ℕ) : legBp m 1 = 3 / (2 * (m : ℂ) + 5) := by
  have h1 := two_mul_natCast_add_ne_zero m (c := 1) (by norm_num)
  have h5 := two_mul_natCast_add_ne_zero m (c := 5) (by norm_num)
  push_cast at h1 h5
  simp only [legBp, Nat.cast_one]
  rw [show 2 * (1 : ℂ) + 2 * m - 1 = 2 * m + 1 by ring,
    show 2 * (1 : ℂ) + 2 * m + 3 = 2 * m + 5 by ring]
  field_simp
  ring

/-- The bottom cases `K = q < 2` of `sq_mul_jet`, without the term below. -/
theorem sq_mul_jet_bottom (m : ℕ) {q : ℕ} (hq : q < 2) (z : ℂ) :
    z ^ 2 * jet (m + q) m z = legAp m q * jet (m + (q + 2)) m z +
      legBp m q * jet (m + q) m z := by
  have b0 := jet_mul_z_bottom m z
  have r0 := jet_mul_z_index m 0 z
  have r1 := jet_mul_z_index m 1 z
  simp only [add_zero, zero_add, show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl]
    at r0 r1
  push_cast at r0 r1
  have e1 : (2 * (m : ℂ) + 1) ≠ 0 := by
    have := natCast_add_ne_zero (2 * m) (c := 1) (by norm_num); push_cast at this; exact this
  have e3 : (2 * (m : ℂ) + 3) ≠ 0 := by
    have := natCast_add_ne_zero (2 * m) (c := 3) (by norm_num); push_cast at this; exact this
  have e5 : (2 * (m : ℂ) + 5) ≠ 0 := by
    have := natCast_add_ne_zero (2 * m) (c := 5) (by norm_num); push_cast at this; exact this
  have a0 : z * jet m m z = jet (m + 1) m z / (2 * (m : ℂ) + 1) := by
    rw [eq_div_iff e1]; linear_combination b0
  have a1 : z * jet (m + 1) m z = (2 * jet (m + 2) m z + (2 * (m : ℂ) + 1) * jet m m z) /
      (2 * (m : ℂ) + 3) := by
    rw [eq_div_iff e3]; linear_combination r0
  have a2 : z * jet (m + 2) m z = (3 * jet (m + 3) m z + (2 * (m : ℂ) + 2) * jet (m + 1) m z) /
      (2 * (m : ℂ) + 5) := by
    rw [eq_div_iff e5]; linear_combination r1
  interval_cases q
  · simp only [add_zero, zero_add]
    rw [pow_two, mul_assoc, a0, mul_div_assoc', a1, legAp_zero, legBp_zero]
    field_simp
  · simp only [show (1 : ℕ) + 2 = 3 from rfl]
    have e : z ^ 2 * jet (m + 1) m z = (2 * (z * jet (m + 2) m z) +
        (2 * (m : ℂ) + 1) * (z * jet m m z)) / (2 * (m : ℂ) + 3) := by
      rw [pow_two, mul_assoc, a1]; ring
    rw [e, a2, a0, legAp_one, legBp_one]
    field_simp
    ring


/-- `α_K = γ² C_{K+2}` (coefficients 30.3.7). -/
theorem legendreAlpha_eq (m : ℕ) (γ2 : ℝ) (K : ℕ) :
    (spheroidalLegendreAlpha m γ2 K : ℂ) = γ2 * legCp m (K + 2) := by
  simp only [spheroidalLegendreAlpha, legCp]; push_cast; ring

/-- `γ_{K+2} = γ² A_K` (coefficients 30.3.7). -/
theorem legendreGamma_eq (m : ℕ) (γ2 : ℝ) (K : ℕ) :
    (spheroidalLegendreGamma m γ2 (K + 2) : ℂ) = γ2 * legAp m K := by
  simp only [spheroidalLegendreGamma, legAp]; push_cast; ring

/-- `β_K = n(n+1) - γ²(1 - B_K)`, `n = m + K` (coefficients 30.3.7). -/
theorem legendreBeta_eq (m : ℕ) (γ2 : ℝ) (K : ℕ) :
    (spheroidalLegendreBeta m γ2 K : ℂ) =
      ((m + K : ℕ) : ℂ) * ((m + K : ℕ) + 1) - γ2 * (1 - legBp m K) := by
  simp only [spheroidalLegendreBeta, legBp]; push_cast; ring

/-- The partial sums of `∑ₛ Fₛ (λ - n(n+1) + γ²(1-z²)) P_{n}^{(m)}(z)`, `n = m + q + 2s`, telescope
along a solution of the recurrence with the coefficients 30.3.7. -/
theorem sum_legendre_terms (m : ℕ) {q : ℕ} (hq : q < 2) (γ2 lam : ℝ) {F : ℕ → ℂ}
    (hrec : ∀ s, (spheroidalLegendreAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalLegendreBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalLegendreGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0)
    (hbot : (spheroidalLegendreAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalLegendreBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0) (z : ℂ) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), F s * (((lam : ℂ) - ((m + (q + 2 * s) : ℕ) : ℂ) *
      (((m + (q + 2 * s) : ℕ) : ℂ) + 1) + γ2 * (1 - z ^ 2)) * jet (m + (q + 2 * s)) m z) =
      -(γ2 * legAp m (q + 2 * N) * F N * jet (m + (q + 2 * N + 2)) m z) +
        γ2 * legCp m (q + 2 * N + 2) * F (N + 1) * jet (m + (q + 2 * N)) m z := by
  induction N with
  | zero =>
    have hz := sq_mul_jet_bottom m hq z
    push_cast at hbot
    rw [legendreAlpha_eq, legendreBeta_eq] at hbot
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, add_zero]
    push_cast at hbot ⊢
    linear_combination (-jet (m + q) m z) * hbot - ((γ2 : ℂ) * F 0) * hz
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hz := sq_mul_jet m (q + 2 * N) z
    have h := hrec N
    push_cast at h
    rw [legendreAlpha_eq, legendreBeta_eq, legendreGamma_eq,
      show q + 2 * N + 2 + 2 = q + 2 * N + 4 by ring] at h
    rw [show q + 2 * (N + 1) = q + 2 * N + 2 by ring,
      show q + 2 * N + 2 + 2 = q + 2 * N + 4 by ring]
    simp only [show q + 2 * N + 4 = q + 2 * N + 2 + 2 by ring] at hz
    rw [show q + 2 * N + 4 = q + 2 * N + 2 + 2 by ring]
    push_cast at h hz ⊢
    linear_combination (-((γ2 : ℂ) * F (N + 1))) * hz - jet (m + (q + 2 * N + 2)) m z * h


/-- `P_n^{(k)}(0) = 0` when `n + k` is odd. -/
theorem jet_eval_zero_of_odd : ∀ n k : ℕ, (n + k) % 2 = 1 → jet n k 0 = 0
  | 0, k, h => by rw [jet_eq_zero (show 0 < k by omega), Pi.zero_apply]
  | 1, k, h => by
    rcases k with _ | k
    · simp [jet_zero, legendrePolynomialP_one]
    · rw [jet_eq_zero (show 1 < k + 1 by omega), Pi.zero_apply]
  | n + 2, k, h => by
    have ih := jet_eval_zero_of_odd n k (by omega)
    have r := jet_mul_z n k 0
    rw [ih, mul_zero, zero_mul, mul_zero, add_zero] at r
    have hne : (n : ℂ) + 2 - k ≠ 0 := by
      intro h0
      have : ((n + 2 : ℕ) : ℂ) = (k : ℂ) := by push_cast; linear_combination h0
      have := Nat.cast_injective this
      omega
    exact (mul_eq_zero.1 r.symm).resolve_left hne

/-- `|P_n(w)| ≤ (2R+1)^n` for `|w| ≤ R`. -/
theorem norm_legendrePolynomialP_le {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ∀ n : ℕ, ‖legendrePolynomialP n w‖ ≤ (2 * R + 1) ^ n
  | 0 => by simp [legendrePolynomialP_zero]
  | 1 => by simp only [legendrePolynomialP_one, pow_one]; linarith
  | n + 2 => by
    have h0 := norm_legendrePolynomialP_le hR hw n
    have h1 := norm_legendrePolynomialP_le hR hw (n + 1)
    have h := legendrePolynomialP_recurrence n w
    have hn : (0 : ℝ) < n + 2 := by positivity
    have hP : legendrePolynomialP (n + 2) w = ((2 * n + 3) * w * legendrePolynomialP (n + 1) w -
        (n + 1) * legendrePolynomialP n w) / (n + 2) := by
      rw [eq_div_iff (by exact_mod_cast hn.ne')]; linear_combination h
    have e1 : ‖(2 * (n : ℂ) + 3)‖ = 2 * n + 3 := by
      have := Complex.norm_real (2 * (n : ℝ) + 3); push_cast at this
      rw [this, Real.norm_of_nonneg (by positivity)]
    have e2 : ‖((n : ℂ) + 1)‖ = n + 1 := by
      have := Complex.norm_real ((n : ℝ) + 1); push_cast at this
      rw [this, Real.norm_of_nonneg (by positivity)]
    have e3 : ‖((n : ℂ) + 2)‖ = n + 2 := by
      have := Complex.norm_real ((n : ℝ) + 2); push_cast at this
      rw [this, Real.norm_of_nonneg (by positivity)]
    rw [hP, norm_div, e3, div_le_iff₀ hn]
    have hBn : 0 ≤ (2 * R + 1) ^ n := by positivity
    calc ‖(2 * (n : ℂ) + 3) * w * legendrePolynomialP (n + 1) w -
          ((n : ℂ) + 1) * legendrePolynomialP n w‖
        ≤ (2 * n + 3) * R * (2 * R + 1) ^ (n + 1) + (n + 1) * (2 * R + 1) ^ n := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, e1]; gcongr
          · rw [norm_mul, e2]; gcongr
      _ ≤ (2 * R + 1) ^ (n + 2) * (n + 2) := by
          rw [pow_succ, pow_succ, pow_succ]
          have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
          nlinarith [mul_nonneg hBn hR, mul_nonneg (mul_nonneg hBn hR) hR,
            mul_nonneg (mul_nonneg hBn hR) hn0, mul_nonneg (mul_nonneg (mul_nonneg hBn hR) hR) hn0,
            mul_nonneg hBn hn0]

/-- Cauchy's estimate: `|P_n^{(k)}(w)| ≤ k! (2R+3)^n` for `|w| ≤ R`. -/
theorem norm_jet_le {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) (n k : ℕ) :
    ‖jet n k w‖ ≤ k.factorial * (2 * R + 3) ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := legendrePolynomialP n)
    (c := w) (C := (2 * (R + 1) + 1) ^ n) k one_pos (diff_jet n 0).diffContOnCl fun v hv => by
      refine norm_legendrePolynomialP_le (by linarith) ?_ n
      rw [mem_sphere_iff_norm] at hv
      calc ‖v‖ = ‖(v - w) + w‖ := by ring_nf
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
  rw [one_pow, div_one, show 2 * (R + 1) + 1 = 2 * R + 3 by ring] at h
  exact h

/-- `∑ₛ ‖Fₛ‖ Bˢ` converges when `‖Fₛ‖ Rˢ → 0` for every `R > 0`. -/
theorem summable_norm_mul_pow {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) {B : ℝ} (hB : 0 < B) :
    Summable (fun s => ‖F s‖ * B ^ s) := by
  have h := (hF (2 * B) (by positivity)).eventually (ge_mem_nhds one_pos)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_two) ?_
  filter_upwards [h] with s hs
  rw [Real.norm_of_nonneg (by positivity)]
  rw [mul_pow] at hs
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ h2]
  have : ‖F s‖ * B ^ s * 2 ^ s = ‖F s‖ * (2 ^ s * B ^ s) := by ring
  linarith


/-- The series `∑ₛ Fₛ (d/dz)^{m+j} P_{m+q+2s}(z)`. -/
def legSeries (m q j : ℕ) (F : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' s, F s * jet (m + (q + 2 * s)) (m + j) z

/-- The majorant of the terms of `legSeries` on `|z| ≤ R` is summable. -/
theorem summable_legBound {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    Summable (fun s => ‖F s‖ * (k.factorial * (2 * R + 3) ^ (m + (q + 2 * s)))) := by
  have h := (summable_norm_mul_pow hF (B := (2 * R + 3) ^ 2) (by positivity)).mul_left
    (k.factorial * (2 * R + 3) ^ (m + q))
  refine h.congr fun s => ?_
  rw [show m + (q + 2 * s) = (m + q) + 2 * s by ring, pow_add (2 * R + 3) (m + q) (2 * s),
    pow_mul]
  ring

/-- The terms of `legSeries` on `|z| ≤ R` are bounded by the majorant. -/
theorem norm_legTerm_le {F : ℕ → ℂ} (m q k : ℕ) {R : ℝ} (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R)
    (s : ℕ) :
    ‖F s * jet (m + (q + 2 * s)) k w‖ ≤
      ‖F s‖ * (k.factorial * (2 * R + 3) ^ (m + (q + 2 * s))) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_jet_le hR hw _ _) (norm_nonneg _)

/-- The terms of `legSeries` are summable at every point. -/
theorem summable_legTerm {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q k : ℕ) (z : ℂ) :
    Summable (fun s => F s * jet (m + (q + 2 * s)) k z) :=
  Summable.of_norm_bounded (summable_legBound hF m q k (norm_nonneg z))
    (norm_legTerm_le m q k (norm_nonneg z) le_rfl)

/-- Termwise differentiation: `HasSum (Fₛ P^{(m+j+1)}) (deriv (legSeries m q j F) z)`. -/
theorem hasSum_deriv_legSeries {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q j : ℕ) (z : ℂ) :
    HasSum (fun s => F s * jet (m + (q + 2 * s)) (m + j + 1) z)
      (deriv (legSeries m q j F) z) := by
  have hR : 0 ≤ ‖z‖ + 1 := by positivity
  have h := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 (‖z‖ + 1))
    (F := fun s w => F s * jet (m + (q + 2 * s)) (m + j) w)
    (summable_legBound hF m q (m + j) hR)
    (fun s => ((diff_jet _ _).const_mul (F s)).differentiableOn) Metric.isOpen_ball
    (fun s w hw => norm_legTerm_le m q (m + j) hR (by
      rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le) s)
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have e : (fun w => ∑' s, F s * jet (m + (q + 2 * s)) (m + j) w) = legSeries m q j F := rfl
  rw [e] at h
  refine h.congr_fun fun s => ?_
  rw [deriv_const_mul _ ((diff_jet _ _) z), deriv_jet]

/-- `(legSeries m q j F)' = legSeries m q (j + 1) F`. -/
theorem deriv_legSeries {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q j : ℕ) :
    deriv (legSeries m q j F) = legSeries m q (j + 1) F := by
  funext z
  exact (hasSum_deriv_legSeries hF m q j z).unique (summable_legTerm hF m q _ z).hasSum

/-- `legSeries m q j F` is entire. -/
theorem differentiable_legSeries {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q j : ℕ) :
    Differentiable ℂ (legSeries m q j F) := fun z => by
  have hR : 0 ≤ ‖z‖ + 1 := by positivity
  have h := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖z‖ + 1))
    (F := fun s w => F s * jet (m + (q + 2 * s)) (m + j) w)
    (summable_legBound hF m q (m + j) hR)
    (fun s => ((diff_jet _ _).const_mul (F s)).differentiableOn) Metric.isOpen_ball
    (fun s w hw => norm_legTerm_le m q (m + j) hR (by
      rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le) s)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; linarith))


/-- `|A_K| ≤ 1`. -/
theorem norm_legAp_le (m K : ℕ) : ‖legAp m K‖ ≤ 1 := by
  have e : legAp m K = ((((K : ℝ) + 1) * ((K : ℝ) + 2) /
      ((2 * (K : ℝ) + 2 * m + 1) * (2 * (K : ℝ) + 2 * m + 3)) : ℝ) : ℂ) := by
    simp only [legAp]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  have := (Nat.cast_nonneg (α := ℝ) K); have := (Nat.cast_nonneg (α := ℝ) m)
  nlinarith

/-- `|C_{K+2}| ≤ 1`. -/
theorem norm_legCp_le (m K : ℕ) : ‖legCp m (K + 2)‖ ≤ 1 := by
  have e : legCp m (K + 2) = ((((K : ℝ) + 2 * m + 1) * ((K : ℝ) + 2 * m + 2) /
      ((2 * (K : ℝ) + 2 * m + 3) * (2 * (K : ℝ) + 2 * m + 5)) : ℝ) : ℂ) := by
    simp only [legCp]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  have := (Nat.cast_nonneg (α := ℝ) K); have := (Nat.cast_nonneg (α := ℝ) m)
  nlinarith

/-- The boundary terms of `sum_legendre_terms` tend to `0`. -/
theorem tendsto_legBoundary {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q : ℕ) (γ2 : ℝ)
    (z : ℂ) :
    Tendsto (fun N => -(γ2 * legAp m (q + 2 * N) * F N * jet (m + (q + 2 * N + 2)) m z) +
      γ2 * legCp m (q + 2 * N + 2) * F (N + 1) * jet (m + (q + 2 * N)) m z) atTop (𝓝 0) := by
  set B := 2 * ‖z‖ + 3
  have t1 := (hF (B ^ 2) (by positivity)).const_mul
    (|γ2| * (m.factorial * B ^ (m + q + 2)))
  have t2 := ((hF (B ^ 2) (by positivity)).comp (tendsto_add_atTop_nat 1)).const_mul
    (|γ2| * (m.factorial * B ^ (m + q)) / B ^ 2)
  rw [mul_zero] at t1 t2
  refine squeeze_zero_norm (fun N => ?_) (by simpa using t1.add t2)
  have j1 : ‖jet (m + (q + 2 * N + 2)) m z‖ ≤ m.factorial * B ^ (m + (q + 2 * N + 2)) :=
    norm_jet_le (norm_nonneg z) le_rfl _ m
  have j2 : ‖jet (m + (q + 2 * N)) m z‖ ≤ m.factorial * B ^ (m + (q + 2 * N)) :=
    norm_jet_le (norm_nonneg z) le_rfl _ m
  have p1 : B ^ (m + (q + 2 * N + 2)) = B ^ (m + q + 2) * (B ^ 2) ^ N := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have p2 : B ^ (m + (q + 2 * N)) = B ^ (m + q) / B ^ 2 * (B ^ 2) ^ (N + 1) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hA := norm_legAp_le m (q + 2 * N)
  have hC := norm_legCp_le m (q + 2 * N)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ2| * ‖legAp m (q + 2 * N)‖ * ‖F N‖ * ‖jet (m + (q + 2 * N + 2)) m z‖
        ≤ |γ2| * 1 * ‖F N‖ * (m.factorial * B ^ (m + (q + 2 * N + 2))) := by gcongr
      _ = _ := by rw [p1]; ring
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |γ2| * ‖legCp m (q + 2 * N + 2)‖ * ‖F (N + 1)‖ * ‖jet (m + (q + 2 * N)) m z‖
        ≤ |γ2| * 1 * ‖F (N + 1)‖ * (m.factorial * B ^ (m + (q + 2 * N))) := by gcongr
      _ = _ := by rw [p2]; ring

/-- The series `∑ₛ Fₛ P_{m+q+2s}^{(m)}` solves the factor equation of §30.3(i). -/
theorem isSpheroidalFactor_legSeries (m : ℕ) {q : ℕ} (hq : q < 2) {γ2 lam : ℝ} {F : ℕ → ℂ}
    (hrec : ∀ s, (spheroidalLegendreAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalLegendreBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalLegendreGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0)
    (hbot : (spheroidalLegendreAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalLegendreBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0)
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) :
    IsSpheroidalFactor m γ2 lam (legSeries m q 0 F) := by
  refine ⟨differentiable_legSeries hF m q 0, fun z => ?_⟩
  rw [deriv_legSeries hF, deriv_legSeries hF]
  have h0 := (summable_legTerm hF m q (m + 0) z).hasSum
  have h1 := (summable_legTerm hF m q (m + (0 + 1)) z).hasSum
  have h2 := (summable_legTerm hF m q (m + (0 + 1 + 1)) z).hasSum
  have H := ((h2.mul_left (1 - z ^ 2)).sub (h1.mul_left (2 * ((m : ℂ) + 1) * z))).add
    (h0.mul_left ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2)))
  set T : ℕ → ℂ := fun s => F s * (((lam : ℂ) - ((m + (q + 2 * s) : ℕ) : ℂ) *
    (((m + (q + 2 * s) : ℕ) : ℂ) + 1) + γ2 * (1 - z ^ 2)) * jet (m + (q + 2 * s)) m z)
  have HT : HasSum T ((1 - z ^ 2) * legSeries m q (0 + 1 + 1) F z -
      2 * ((m : ℂ) + 1) * z * legSeries m q (0 + 1) F z +
      ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2 * (1 - z ^ 2)) * legSeries m q 0 F z) := by
    refine H.congr_fun fun s => ?_
    have o := jet_ode (m + (q + 2 * s)) m z
    simp only [T, add_zero, show m + (0 + 1 + 1) = m + 2 by ring, show m + (0 + 1) = m + 1 by ring]
    push_cast at o ⊢
    linear_combination (-F s) * o
  have hlim := (HT.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hb : Tendsto (fun N => ∑ s ∈ Finset.range (N + 1), T s) atTop (𝓝 0) := by
    simp only [T, sum_legendre_terms m hq γ2 lam hrec hbot z]
    exact tendsto_legBoundary hF m q γ2 z
  exact tendsto_nhds_unique hlim hb


/-- `g(0) = 0` for the odd series. -/
theorem legSeries_zero_eval_of_odd (m : ℕ) (F : ℕ → ℂ) : legSeries m 1 0 F 0 = 0 := by
  have h : ∀ s, F s * jet (m + (1 + 2 * s)) (m + 0) 0 = 0 := fun s => by
    rw [jet_eval_zero_of_odd _ _ (by omega), mul_zero]
  simp only [legSeries, h, tsum_zero]

/-- `g'(0) = 0` for the even series. -/
theorem legSeries_deriv_zero_of_even {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m : ℕ) :
    deriv (legSeries m 0 0 F) 0 = 0 := by
  rw [deriv_legSeries hF]
  have h : ∀ s, F s * jet (m + (0 + 2 * s)) (m + (0 + 1)) 0 = 0 := fun s => by
    rw [jet_eval_zero_of_odd _ _ (by omega), mul_zero]
  simp only [legSeries, h, tsum_zero]

/-- The bound on `[-1, 1]` of the integrands in the orthogonality argument. -/
theorem norm_legIntegrand_le (c : ℂ) (m n ν : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖c * (((1 - x ^ 2) ^ m * (jet n m x).re * (jet ν m x).re : ℝ) : ℂ)‖ ≤
      ‖c‖ * (m.factorial * (2 * 1 + 3) ^ n) * (m.factorial * (2 * 1 + 3) ^ ν) := by
  have hw : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hx
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : (1 - x ^ 2) ^ m ≤ 1 := pow_le_one₀ h1 (by nlinarith)
  have r1 := (Complex.abs_re_le_norm (jet n m x)).trans (norm_jet_le zero_le_one hw n m)
  have r2 := (Complex.abs_re_le_norm (jet ν m x)).trans (norm_jet_le zero_le_one hw ν m)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_nonneg h1]
  calc ‖c‖ * ((1 - x ^ 2) ^ m * |(jet n m x).re| * |(jet ν m x).re|)
      ≤ ‖c‖ * (1 * (m.factorial * (2 * 1 + 3) ^ n) * (m.factorial * (2 * 1 + 3) ^ ν)) := by
        gcongr
    _ = _ := by ring

/-- The series is not identically zero when `F` is not (orthogonality of the `P_n^{(m)}` with the
weight `(1-x²)^m` on `[-1, 1]`). -/
theorem legSeries_ne_zero {F : ℕ → ℂ}
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (m q : ℕ)
    (hne : F ≠ 0) : legSeries m q 0 F ≠ 0 := by
  intro hg
  obtain ⟨s0, hs0⟩ := Function.ne_iff.1 hne
  set ν0 := m + (q + 2 * s0)
  set re0 : ℝ → ℝ := fun x => (jet ν0 m x).re
  set G : ℕ → ℝ → ℂ := fun s x =>
    F s * (((1 - x ^ 2) ^ m * (jet (m + (q + 2 * s)) m x).re * re0 x : ℝ) : ℂ)
  have hcont : ∀ n, Continuous fun x : ℝ => (jet n m x).re := fun n =>
    Complex.continuous_re.comp ((diff_jet n m).continuous.comp Complex.continuous_ofReal)
  have hlim : ∀ x : ℝ, HasSum (fun s => G s x) 0 := by
    intro x
    have h := ((summable_legTerm hF m q (m + 0) x).hasSum).mul_left
      ((((1 - x ^ 2) ^ m * re0 x : ℝ)) : ℂ)
    have e : legSeries m q 0 F x = 0 := by rw [hg]; rfl
    rw [show (∑' s, F s * jet (m + (q + 2 * s)) (m + 0) x) = legSeries m q 0 F x from rfl, e,
      mul_zero] at h
    refine h.congr_fun fun s => ?_
    have hJ := jet_ofReal_eq_re (m + (q + 2 * s)) m x
    simp only [G, add_zero]
    push_cast
    linear_combination (-((1 - (x : ℂ) ^ 2) ^ m * (re0 x : ℂ) * F s)) * hJ
  set C : ℝ := m.factorial * (2 * 1 + 3) ^ ν0
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := -1) (b := 1) (F := G) (f := fun _ => 0)
    (fun s _ => ‖F s‖ * (m.factorial * (2 * 1 + 3) ^ (m + (q + 2 * s))) * C)
    (fun s => by
      refine Continuous.aestronglyMeasurable ?_
      have h2 := hcont ν0
      simp only [G, re0]
      fun_prop)
    (fun s => Filter.Eventually.of_forall fun x hx => by
      have hx' : x ∈ Icc (-1 : ℝ) 1 := by
        have := Set.uIoc_subset_uIcc hx; rwa [Set.uIcc_of_le (by norm_num)] at this
      exact norm_legIntegrand_le (F s) m _ ν0 hx')
    (Filter.Eventually.of_forall fun _ _ =>
      ((summable_legBound hF m q m zero_le_one).mul_right C))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ => hlim x)
  simp only [intervalIntegral.integral_zero] at hint
  have hval : ∀ s, ∫ x in (-1 : ℝ)..1, G s x =
      if s = s0 then F s0 * ((2 * ((ν0 + m).factorial : ℝ) / ((2 * ν0 + 1) *
        (ν0 - m).factorial) : ℝ) : ℂ) else 0 := by
    intro s
    simp only [G, re0]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_weight_mul_jet_mul_jet (by omega)]
    by_cases h : s = s0
    · subst h; simp [ν0]
    · have : m + (q + 2 * s) ≠ ν0 := by omega
      simp [this, h]
  simp only [hval] at hint
  have := hint.unique (hasSum_ite_eq s0 _)
  have hc : (2 * ((ν0 + m).factorial : ℝ) / ((2 * ν0 + 1) * (ν0 - m).factorial)) ≠ 0 := by
    positivity
  exact mul_ne_zero hs0 (by exact_mod_cast hc) this.symm


/-- **The Legendre-series step** (DLMF §30.8): a solution `F` of the three-term recurrence with
the coefficients 30.3.7 on the parity class `q < 2`, including the bottom equation, decaying
faster than every geometric sequence and not identically zero, gives the nonzero entire factor
`g = ∑ₛ Fₛ (d/dz)^m P_{m+q+2s}` of parity `q`. -/
theorem exists_factor_of_legendre_coeffs (m : ℕ) (γ2 lam : ℝ) {q : ℕ} (hq : q < 2)
    (F : ℕ → ℂ)
    (hrec : ∀ s, (spheroidalLegendreAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalLegendreBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalLegendreGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0)
    (hbot : (spheroidalLegendreAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalLegendreBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0)
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (hne : F ≠ 0) :
    ∃ g : ℂ → ℂ, IsSpheroidalFactor m γ2 lam g ∧ g ≠ 0 ∧ (q = 1 → g 0 = 0) ∧
      (q = 0 → deriv g 0 = 0) :=
  ⟨legSeries m q 0 F, isSpheroidalFactor_legSeries m hq hrec hbot hF,
    legSeries_ne_zero hF m q hne, fun h => by subst h; exact legSeries_zero_eval_of_odd m F,
    fun h => by subst h; exact legSeries_deriv_zero_of_even hF m⟩

end DLMF.Spheroidal
