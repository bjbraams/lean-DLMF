/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.Floquet
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Periodic parts of the second Mathieu solutions

The periodic corrections to `fe` and `ge` satisfy half-period and sign-change identities.
The integral and reflection identities supply the normalization calculations of DLMF §28.5.

## Main results

* `mathieuWI_mathieuA_add_pi`.
* `mathieuWII_mathieuB_add_pi`.
* `mathieuFeF_add_pi`.
* `mathieuGeG_add_pi`.
-/

public noncomputable section

open Complex Set Filter ComplexConjugate
open scoped Topology Real

namespace DLMF.Mathieu

/-- If `w_I(z + π) = ε w_I(z)`, then `u = w_II - μ z w_I` with `μ = w_I(π) w_II(π)/π`
satisfies `u(z + π) = ε u(z)`. -/
private lemma mathieuWII_sub_linear_mul_mathieuWI_add_pi {a q ε : ℂ}
    (hε : ∀ z, mathieuWI a q (z + π) = ε * mathieuWI a q z)
    (z : ℂ) :
    mathieuWII a q (z + π) -
        mathieuWI a q π * mathieuWII a q π / π * (z + π) * mathieuWI a q (z + π) =
      ε * (mathieuWII a q z - mathieuWI a q π * mathieuWII a q π / π * z * mathieuWI a q z) := by
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec a q
  have he : mathieuWI a q π = ε := by simpa [h10] using hε 0
  have hd : deriv (mathieuWI a q) π = 0 := by
    have := congrArg (fun f => deriv f 0) (funext hε)
    rw [deriv_comp_add_const, zero_add, deriv_const_mul _ (h1.differentiable 0), h11,
      mul_zero] at this
    exact this
  have hW := mathieuWI_wronskian a q π
  rw [hd, ← mathieuWI_pi_eq_deriv_mathieuWII_pi, he] at hW
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mathieuWII_add_pi, ← mathieuWI_pi_eq_deriv_mathieuWII_pi, hε, he]
  field_simp
  linear_combination (-(mathieuWII a q π) * mathieuWI a q z * π) * hW

/-- If `w_II(z + π) = ε w_II(z)`, then `u = w_I - μ z w_II` with `μ = w_I'(π) w_II'(π)/π`
satisfies `u(z + π) = ε u(z)`. -/
private lemma mathieuWI_sub_linear_mul_mathieuWII_add_pi {a q ε : ℂ}
    (hε : ∀ z, mathieuWII a q (z + π) = ε * mathieuWII a q z)
    (z : ℂ) :
    mathieuWI a q (z + π) - deriv (mathieuWI a q) π * deriv (mathieuWII a q) π / π * (z + π) *
        mathieuWII a q (z + π) =
      ε * (mathieuWI a q z -
        deriv (mathieuWI a q) π * deriv (mathieuWII a q) π / π * z * mathieuWII a q z) := by
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec a q
  have hd : deriv (mathieuWII a q) π = ε := by
    have := congrArg (fun f => deriv f 0) (funext hε)
    rw [deriv_comp_add_const, zero_add, deriv_const_mul _ (h2.differentiable 0), h21,
      mul_one] at this
    exact this
  have he : mathieuWII a q π = 0 := by simpa [h20] using hε 0
  have hW := mathieuWI_wronskian a q π
  rw [he, mathieuWI_pi_eq_deriv_mathieuWII_pi, hd] at hW
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mathieuWI_add_pi, mathieuWI_pi_eq_deriv_mathieuWII_pi, hε, hd]
  field_simp
  linear_combination (-(deriv (mathieuWI a q) π * mathieuWII a q z * π)) * hW

/-- `w_I(z + π; a_n(q), q) = (-1)ⁿ w_I(z; a_n(q), q)`. -/
theorem mathieuWI_mathieuA_add_pi (n : ℕ) (q : ℝ) (z : ℂ) :
    mathieuWI (mathieuA n q) q (z + π) = (-1) ^ n * mathieuWI (mathieuA n q) q z := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [mathieuWI_add_pi_of_deriv_half_pi_eq_zero
        (deriv_mathieuWI_half_pi_mathieuA_even k q), pow_mul]; simp
  · rw [mathieuWI_add_pi_of_half_pi_eq_zero (mathieuWI_half_pi_mathieuA_odd k q), pow_succ, pow_mul]
    simp

/-- `w_II(z + π; b_n(q), q) = (-1)ⁿ w_II(z; b_n(q), q)`, `n ≥ 1`. -/
theorem mathieuWII_mathieuB_add_pi {n : ℕ} (hn : n ≠ 0) (q : ℝ) (z : ℂ) :
    mathieuWII (mathieuB n q) q (z + π) = (-1) ^ n * mathieuWII (mathieuB n q) q z := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) = 2 * j + 2 by ring,
      mathieuWII_add_pi_of_half_pi_eq_zero (mathieuWII_half_pi_mathieuB_even j q),
          pow_succ, pow_succ,
      pow_mul]
    simp
  · rw [mathieuWII_add_pi_of_deriv_half_pi_eq_zero
        (deriv_mathieuWII_half_pi_mathieuB_odd k q), pow_succ,
      pow_mul]
    simp

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuFeU_add_pi`). -/
lemma SecondSolutionNormalization.mathieuFeU_add_pi (n : ℕ) (q : ℝ) (z : ℂ) :
    mathieuFeU n (z + π) q = (-1) ^ n * mathieuFeU n z q := by
  simp only [mathieuFeU, mathieuFeMu]
  exact mathieuWII_sub_linear_mul_mathieuWI_add_pi (mathieuWI_mathieuA_add_pi n q) z

/-- Helper for §28.5 (`mathieuGeU_add_pi`). -/
private lemma mathieuGeU_add_pi {n : ℕ} (hn : n ≠ 0) (q : ℝ) (z : ℂ) :
    mathieuGeU n (z + π) q = (-1) ^ n * mathieuGeU n z q := by
  simp only [mathieuGeU, mathieuGeMu]
  exact mathieuWI_sub_linear_mul_mathieuWII_add_pi (mathieuWII_mathieuB_add_pi hn q) z

/-- Helper for §28.5 (`mathieuFeU_neg`). -/
private lemma mathieuFeU_neg (n : ℕ) (q : ℝ) (z : ℂ) :
    mathieuFeU n (-z) q = -mathieuFeU n z q := by
  simp only [mathieuFeU, mathieuWI_neg, mathieuWII_neg]; ring

/-- Helper for §28.5 (`mathieuGeU_neg`). -/
private lemma mathieuGeU_neg (n : ℕ) (q : ℝ) (z : ℂ) :
    mathieuGeU n (-z) q = mathieuGeU n z q := by
  simp only [mathieuGeU, mathieuWI_neg, mathieuWII_neg]; ring

/-- For `q ≠ 0` and `C_n(q) ≠ 0`: `f_n = (ce_n(0)/μ) u` and `C_n f_n = fe_n'(0) u`. -/
private lemma mathieuFeF_eq_div_mul_mathieuFeU {n : ℕ} {q : ℝ} (hq : q ≠ 0)
    (hC : mathieuFeC n q ≠ 0) (z : ℂ) :
    mathieuFeF n z q = mathieuCeZero n q / mathieuFeMu n q * mathieuFeU n z q ∧
      mathieuFeC n q * mathieuFeF n z q = mathieuFeDerivZero n q * mathieuFeU n z q := by
  have hnq : ¬ (n = 0 ∧ q = 0) := fun h => hq h.2
  have hC' := hC
  simp only [mathieuFeC, hnq, ↓reduceIte] at hC'
  have hc : (mathieuCeZero n q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos n q).ne'
  have hd : (mathieuFeDerivZero n q : ℂ) ≠ 0 := by
    intro h; apply hC'; rw [h]; ring
  have hμ : mathieuFeMu n q ≠ 0 := by
    intro h; apply hC'; rw [h]; ring
  have e1 : mathieuFeF n z q = mathieuCeZero n q / mathieuFeMu n q * mathieuFeU n z q := by
    simp only [mathieuFeF, mathieuFe, mathieuFeC, hnq, ↓reduceIte, mathieuCe, mathieuFeU]
    field_simp
  refine ⟨e1, ?_⟩
  rw [e1]; simp only [mathieuFeC, hnq, ↓reduceIte]; field_simp

/-- For `S_n(q) ≠ 0`: `g_n = (se_n'(0)/μ) u` and `S_n g_n = ge_n(0) u`. -/
private lemma mathieuGeG_eq_div_mul_mathieuGeU {n : ℕ} {q : ℝ} (hS : mathieuGeS n q ≠ 0) (z : ℂ) :
    mathieuGeG n z q = mathieuSeDerivZero n q / mathieuGeMu n q * mathieuGeU n z q ∧
      mathieuGeS n q * mathieuGeG n z q = mathieuGeZero n q * mathieuGeU n z q := by
  have hs : (mathieuSeDerivZero n q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos n q).ne'
  have hd : (mathieuGeZero n q : ℂ) ≠ 0 := by
    intro h; apply hS; rw [mathieuGeS, h]; ring
  have hμ : mathieuGeMu n q ≠ 0 := by
    intro h; apply hS; rw [mathieuGeS, h]; ring
  have e1 : mathieuGeG n z q = mathieuSeDerivZero n q / mathieuGeMu n q * mathieuGeU n z q := by
    simp only [mathieuGeG, mathieuGe, mathieuGeS, mathieuSe, mathieuGeU]
    field_simp
  refine ⟨e1, ?_⟩
  rw [e1, mathieuGeS]; field_simp

/-- Helper for §28.5 (`mathieuFeF_add_pi`). -/
theorem mathieuFeF_add_pi {n : ℕ} {q : ℝ} (hq : q ≠ 0) (hC : mathieuFeC n q ≠ 0) (z : ℂ) :
    mathieuFeF n (z + π) q = (-1) ^ n * mathieuFeF n z q := by
  rw [(mathieuFeF_eq_div_mul_mathieuFeU hq hC _).1, (mathieuFeF_eq_div_mul_mathieuFeU hq hC _).1,
      SecondSolutionNormalization.mathieuFeU_add_pi]
  ring

/-- Helper for §28.5 (`mathieuFeF_neg`). -/
theorem mathieuFeF_neg {n : ℕ} {q : ℝ} (hq : q ≠ 0) (hC : mathieuFeC n q ≠ 0) (z : ℂ) :
    mathieuFeF n (-z) q = -mathieuFeF n z q := by
  rw [(mathieuFeF_eq_div_mul_mathieuFeU hq hC _).1, (mathieuFeF_eq_div_mul_mathieuFeU hq hC _).1,
      mathieuFeU_neg]
  ring

/-- Helper for §28.5 (`mathieuGeG_add_pi`). -/
theorem mathieuGeG_add_pi {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hS : mathieuGeS n q ≠ 0)
    (z : ℂ) : mathieuGeG n (z + π) q = (-1) ^ n * mathieuGeG n z q := by
  rw [(mathieuGeG_eq_div_mul_mathieuGeU hS _).1, (mathieuGeG_eq_div_mul_mathieuGeU hS _).1,
      mathieuGeU_add_pi hn]
  ring

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuGeG_neg`). -/
lemma SecondSolutionNormalization.mathieuGeG_neg {n : ℕ} {q : ℝ} (hS : mathieuGeS n q ≠ 0) (z : ℂ) :
    mathieuGeG n (-z) q = mathieuGeG n z q := by
  rw [(mathieuGeG_eq_div_mul_mathieuGeU hS _).1, (mathieuGeG_eq_div_mul_mathieuGeU hS _).1,
      mathieuGeU_neg]

/-- The normalizing integral of `u` is positive once `fe_n'(0) ≠ 0`. -/
private lemma integral_norm_sq_pos_of_sqrt_ne_zero {f : ℂ → ℂ}
    (h : Real.sqrt (π / ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2) ≠ 0) :
    0 < ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  exact h (Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hle))

/-- Helper for §28.5 (`conj_mathieuFeU_ofReal`). -/
private lemma conj_mathieuFeU_ofReal (n : ℕ) (q x : ℝ) : conj (mathieuFeU n x q) =
    mathieuFeU n x q := by
  simp only [mathieuFeU, mathieuFeMu, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
  rw [conj_mathieuWI_ofReal _ _ x, conj_mathieuWII_ofReal _ _ x, conj_mathieuWI_ofReal _ _ π,
    conj_mathieuWII_ofReal _ _ π]

/-- Helper for §28.5 (`conj_mathieuGeU_ofReal`). -/
private lemma conj_mathieuGeU_ofReal (n : ℕ) (q x : ℝ) : conj (mathieuGeU n x q) =
    mathieuGeU n x q := by
  simp only [mathieuGeU, mathieuGeMu, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
  rw [conj_mathieuWI_ofReal _ _ x, conj_mathieuWII_ofReal _ _ x, conj_deriv_mathieuWI_ofReal _ _ π,
    conj_deriv_mathieuWII_ofReal _ _ π]

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuFeC_sq_mul_integral_mathieuFeF_sq`). -/
lemma SecondSolutionNormalization.mathieuFeC_sq_mul_integral_mathieuFeF_sq {n : ℕ} {q : ℝ} (hq : q ≠
    0)
    (hC : mathieuFeC n q ≠ 0) :
    mathieuFeC n q ^ 2 * ∫ x in (0 : ℝ)..2 * π, mathieuFeF n x q ^ 2 = π := by
  have key : ∀ x : ℝ, mathieuFeC n q ^ 2 * mathieuFeF n x q ^ 2 =
      ((mathieuFeDerivZero n q : ℂ) * mathieuFeU n x q) ^ 2 := fun x => by
    rw [← mul_pow, (mathieuFeF_eq_div_mul_mathieuFeU hq hC _).2]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [key]
  have hnq : ¬ (n = 0 ∧ q = 0) := fun h => hq h.2
  have hC' := hC
  simp only [mathieuFeC, hnq, ↓reduceIte] at hC'
  have hd : mathieuFeDerivZero n q ≠ 0 := by
    intro h; apply hC'; rw [h]; simp
  have h3 := integral_norm_sq_pos_of_sqrt_ne_zero (f := fun z => mathieuFeU n z q) hd
  exact integral_normalized_sq_eq_pi (f := fun z => mathieuFeU n z q)
    (fun x => conj_mathieuFeU_ofReal n q x) h3

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuGeS_sq_mul_integral_mathieuGeG_sq`). -/
lemma SecondSolutionNormalization.mathieuGeS_sq_mul_integral_mathieuGeG_sq {n : ℕ} {q : ℝ} (hS :
    mathieuGeS n q ≠ 0) :
    mathieuGeS n q ^ 2 * ∫ x in (0 : ℝ)..2 * π, mathieuGeG n x q ^ 2 = π := by
  have key : ∀ x : ℝ, mathieuGeS n q ^ 2 * mathieuGeG n x q ^ 2 =
      ((mathieuGeZero n q : ℂ) * mathieuGeU n x q) ^ 2 := fun x => by
    rw [← mul_pow, (mathieuGeG_eq_div_mul_mathieuGeU hS _).2]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [key]
  have hd : mathieuGeZero n q ≠ 0 := by
    intro h; apply hS; rw [mathieuGeS, h]; simp
  have h3 := integral_norm_sq_pos_of_sqrt_ne_zero (f := fun z => mathieuGeU n z q) hd
  exact integral_normalized_sq_eq_pi (f := fun z => mathieuGeU n z q)
    (fun x => conj_mathieuGeU_ofReal n q x) h3

/-- Shift invariance of `∫₀^{2π}` for a `π`-periodic real function. -/
private lemma integral_comp_add_of_pi_periodic {g : ℝ → ℝ} (hg : ∀ x, g (x + π) = g x) (s : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, g (x + s) = ∫ x in (0 : ℝ)..2 * π, g x := by
  have hp : Function.Periodic g (2 * π) := fun x => by
    rw [show x + 2 * π = x + π + π by ring, hg, hg]
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    show 2 * π + s = s + 2 * π by ring, hp.intervalIntegral_add_eq s 0, zero_add]

/-- `√(π / (k² I)) = √(π / I) / k` for `k > 0`. -/
private lemma sqrt_pi_div_sq_mul {k I : ℝ} (hk : 0 < k) :
    Real.sqrt (π / (k ^ 2 * I)) = Real.sqrt (π / I) / k := by
  rw [mul_comm, ← div_div, Real.sqrt_div' _ (sq_nonneg k), Real.sqrt_sq hk.le]

/-- For real `A`, `B'` with `A B' = 1`: `A ‖B'‖ / ‖A‖ = B'`. -/
lemma SecondSolutionNormalization.mul_norm_div_norm_eq_of_real {A B : ℂ} (hA : conj A = A) (hB :
    conj B = B)
    (h : A * B = 1) :
    A * ‖B‖ / ‖A‖ = B := by
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp hA
  obtain ⟨s, rfl⟩ := Complex.conj_eq_iff_real.mp hB
  have h' : r * s = 1 := by exact_mod_cast h
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hr : r ≠ 0 := left_ne_zero_of_mul_eq_one h'
  have : r * |s| / |r| = s := by
    rcases lt_or_gt_of_ne hr with hr | hr
    · have hs : s < 0 := by nlinarith
      rw [abs_of_neg hr, abs_of_neg hs]; field_simp
    · have hs : 0 < s := by nlinarith
      rw [abs_of_pos hr, abs_of_pos hs]; field_simp
  exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) this

/-- **28.5.6**, even case, the `ce` normalizing factor: `ce_{2m}(0, -q) = ce_{2m}(0, q)/|B'|`
with `B' = w_II'(π/2; a_{2m}(q), q)`. -/
lemma SecondSolutionNormalization.mathieuCeZero_even_neg_q (m : ℕ) (q : ℝ) :
    mathieuCeZero (2 * m) (-q) = mathieuCeZero (2 * m) q /
      ‖deriv (mathieuWII (mathieuA (2 * m) q) q) (π / 2)‖ := by
  set a : ℂ := (mathieuA (2 * m) q : ℂ)
  have hA' := deriv_mathieuWI_half_pi_mathieuA_even m q
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hA', zero_mul, sub_zero] at hW
  have hB : 0 < ‖deriv (mathieuWII a q) (π / 2)‖ :=
    norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hW)
  have e : ∀ x : ℝ, ‖mathieuWI (mathieuA (2 * m) (-q) : ℂ) ((-q : ℝ) : ℂ) x‖ ^ 2 =
      ‖deriv (mathieuWII a q) (π / 2)‖ ^ 2 * ‖mathieuWI a q ((x + π / 2 : ℝ) : ℂ)‖ ^ 2 := by
    intro x
    rw [mathieuA_even_neg, Complex.ofReal_neg, mathieuWI_neg_q, hA', zero_mul, sub_zero,
      norm_mul, mul_pow]
    push_cast; rfl
  rw [mathieuCeZero, mathieuCeZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuWI a q x‖ ^ 2) (fun x => by
      push_cast; rw [mathieuWI_mathieuA_add_pi, norm_mul]; simp; rfl),
    sqrt_pi_div_sq_mul hB]

/-- Helper for §28.5
(`mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWI_half_pi_eq_zero`). -/
private lemma mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWI_half_pi_eq_zero {a q : ℂ}
    (hA' : deriv (mathieuWI a q) (π / 2) = 0) (z : ℂ) :
    mathieuWII a (-q) z - mathieuWI a (-q) π * mathieuWII a (-q) π / π * z * mathieuWI a (-q) z =
      mathieuWI a q (π / 2) * (mathieuWII a q (z + π / 2) -
        mathieuWI a q π * mathieuWII a q π / π * (z + π / 2) * mathieuWI a q (z + π / 2)) := by
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hA', zero_mul, sub_zero] at hW
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mathieuWI_pi_neg_q, mathieuWII_pi a (-q), mathieuWII_half_pi_neg_q,
    deriv_mathieuWII_half_pi_neg_q, mathieuWI_neg_q, mathieuWII_neg_q,
    mathieuWI_pi, mathieuWII_pi, hA']
  have hππ : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  linear_combination mathieuWII a q (π / 2) * mathieuWI a q (z + π / 2) *
    (mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) + 1) * hW +
    mathieuWI a q (π / 2) ^ 2 * mathieuWII a q (π / 2) * mathieuWI a q (z + π / 2) *
      deriv (mathieuWII a q) (π / 2) ^ 2 * hππ

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuFeDerivZero_even_neg_q`). -/
lemma SecondSolutionNormalization.mathieuFeDerivZero_even_neg_q (m : ℕ) (q : ℝ) :
    mathieuFeDerivZero (2 * m) (-q) = mathieuFeDerivZero (2 * m) q /
      ‖mathieuWI (mathieuA (2 * m) q) q (π / 2)‖ := by
  set a : ℂ := (mathieuA (2 * m) q : ℂ)
  have hA' := deriv_mathieuWI_half_pi_mathieuA_even m q
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hA', zero_mul, sub_zero] at hW
  have hA : 0 < ‖mathieuWI a q (π / 2)‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hW)
  have e : ∀ x : ℝ, ‖mathieuFeU (2 * m) x (-q)‖ ^ 2 =
      ‖mathieuWI a q (π / 2)‖ ^ 2 * ‖mathieuFeU (2 * m) ((x + π / 2 : ℝ) : ℂ) q‖ ^ 2 := by
    intro x
    simp only [mathieuFeU, mathieuFeMu]
    rw [mathieuA_even_neg, Complex.ofReal_neg,
        mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWI_half_pi_eq_zero hA',
        norm_mul, mul_pow]
    push_cast; rfl
  rw [mathieuFeDerivZero, mathieuFeDerivZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuFeU (2 * m) x q‖ ^ 2) (fun x => by
      push_cast; rw [SecondSolutionNormalization.mathieuFeU_add_pi, norm_mul]; simp),
    sqrt_pi_div_sq_mul hA]

/-- Helper for §28.5
(`mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWII_half_pi_eq_zero`). -/
private lemma mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWII_half_pi_eq_zero
    {a q : ℂ} (hB' : deriv (mathieuWII a q) (π / 2) = 0) (z : ℂ) :
    mathieuWII a (-q) z - mathieuWI a (-q) π * mathieuWII a (-q) π / π * z * mathieuWI a (-q) z =
      -mathieuWII a q (π / 2) * (mathieuWI a q (z + π / 2) -
        deriv (mathieuWI a q) π * deriv (mathieuWII a q) π / π * (z + π / 2) *
          mathieuWII a q (z + π / 2)) := by
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hB', mul_zero, zero_sub] at hW
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mathieuWI_pi_neg_q, mathieuWII_pi a (-q), mathieuWII_half_pi_neg_q,
    deriv_mathieuWII_half_pi_neg_q, mathieuWI_neg_q, mathieuWII_neg_q,
    mathieuWI_pi, deriv_mathieuWI_pi, deriv_mathieuWII_pi, hB']
  have hππ : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  linear_combination (-(mathieuWI a q (π / 2) * mathieuWII a q (z + π / 2) *
    (1 - deriv (mathieuWI a q) (π / 2) * mathieuWII a q (π / 2)))) * hW -
    (mathieuWI a q (π / 2) * mathieuWII a q (z + π / 2) * mathieuWII a q (π / 2) ^ 2 *
      deriv (mathieuWI a q) (π / 2) ^ 2) * hππ

/-- Helper for §28.5 (`mathieuWI_sub_linear_mul_mathieuWII_neg_q_of_mathieuWII_half_pi_eq_zero`). -/
private lemma mathieuWI_sub_linear_mul_mathieuWII_neg_q_of_mathieuWII_half_pi_eq_zero {a q : ℂ}
    (hB : mathieuWII a q (π / 2) = 0) (z : ℂ) :
    mathieuWI a (-q) z - deriv (mathieuWI a (-q)) π * deriv (mathieuWII a (-q)) π / π * z *
        mathieuWII a (-q) z =
      deriv (mathieuWII a q) (π / 2) * (mathieuWI a q (z + π / 2) -
        deriv (mathieuWI a q) π * deriv (mathieuWII a q) π / π * (z + π / 2) *
          mathieuWII a q (z + π / 2)) := by
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hB, mul_zero, sub_zero] at hW
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mathieuWI_pi_eq_deriv_mathieuWII_pi a (-q), ← mathieuWI_pi_neg_q,
    deriv_mathieuWI_pi a (-q), mathieuWI_half_pi_neg_q, deriv_mathieuWI_half_pi_neg_q,
    mathieuWI_neg_q, mathieuWII_neg_q,
    mathieuWI_pi, deriv_mathieuWI_pi, deriv_mathieuWII_pi, hB]
  have hππ : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  linear_combination (deriv (mathieuWI a q) (π / 2) * mathieuWII a q (z + π / 2) *
    (mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) + 1)) * hW +
    (deriv (mathieuWII a q) (π / 2) ^ 2 * deriv (mathieuWI a q) (π / 2) *
      mathieuWII a q (z + π / 2) * mathieuWI a q (π / 2) ^ 2) * hππ

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuCeZero_odd_neg_q`). -/
lemma SecondSolutionNormalization.mathieuCeZero_odd_neg_q (m : ℕ) (q : ℝ) :
    mathieuCeZero (2 * m + 1) (-q) = mathieuSeDerivZero (2 * m + 1) q /
      ‖deriv (mathieuWI (mathieuB (2 * m + 1) q) q) (π / 2)‖ := by
  set b : ℂ := (mathieuB (2 * m + 1) q : ℂ)
  have hB' := deriv_mathieuWII_half_pi_mathieuB_odd m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB', mul_zero, zero_sub] at hW
  have hA : 0 < ‖deriv (mathieuWI b q) (π / 2)‖ :=
    norm_pos_iff.mpr (fun h => by rw [h] at hW; simp at hW)
  have e : ∀ x : ℝ, ‖mathieuWI (mathieuA (2 * m + 1) (-q) : ℂ) ((-q : ℝ) : ℂ) x‖ ^ 2 =
      ‖deriv (mathieuWI b q) (π / 2)‖ ^ 2 * ‖mathieuWII b q ((x + π / 2 : ℝ) : ℂ)‖ ^ 2 := by
    intro x
    rw [mathieuA_odd_neg, Complex.ofReal_neg, mathieuWI_neg_q, hB', zero_mul, zero_sub,
      norm_neg, norm_mul, mul_pow]
    push_cast; rfl
  rw [mathieuCeZero, mathieuSeDerivZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuWII b q x‖ ^ 2) (fun x => by
      push_cast; rw [mathieuWII_mathieuB_add_pi (by omega), norm_mul]; simp; rfl),
    sqrt_pi_div_sq_mul hA]

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuFeDerivZero_odd_neg_q`). -/
lemma SecondSolutionNormalization.mathieuFeDerivZero_odd_neg_q (m : ℕ) (q : ℝ) :
    mathieuFeDerivZero (2 * m + 1) (-q) = mathieuGeZero (2 * m + 1) q /
      ‖mathieuWII (mathieuB (2 * m + 1) q) q (π / 2)‖ := by
  set b : ℂ := (mathieuB (2 * m + 1) q : ℂ)
  have hB' := deriv_mathieuWII_half_pi_mathieuB_odd m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB', mul_zero, zero_sub] at hW
  have hB : 0 < ‖mathieuWII b q (π / 2)‖ :=
    norm_pos_iff.mpr (fun h => by rw [h] at hW; simp at hW)
  have e : ∀ x : ℝ, ‖mathieuFeU (2 * m + 1) x (-q)‖ ^ 2 =
      ‖mathieuWII b q (π / 2)‖ ^ 2 * ‖mathieuGeU (2 * m + 1) ((x + π / 2 : ℝ) : ℂ) q‖ ^ 2 := by
    intro x
    simp only [mathieuFeU, mathieuFeMu, mathieuGeU, mathieuGeMu]
    rw [mathieuA_odd_neg, Complex.ofReal_neg,
        mathieuWII_sub_linear_mul_mathieuWI_neg_q_of_deriv_mathieuWII_half_pi_eq_zero hB',
        norm_mul, norm_neg,
      mul_pow]
    push_cast; rfl
  rw [mathieuFeDerivZero, mathieuGeZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuGeU (2 * m + 1) x q‖ ^ 2)
      (fun x => by push_cast; rw [mathieuGeU_add_pi (by omega), norm_mul]; simp),
    sqrt_pi_div_sq_mul hB]

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuSeDerivZero_even_neg_q`). -/
lemma SecondSolutionNormalization.mathieuSeDerivZero_even_neg_q (m : ℕ) (q : ℝ) :
    mathieuSeDerivZero (2 * m + 2) (-q) = mathieuSeDerivZero (2 * m + 2) q /
      ‖mathieuWI (mathieuB (2 * m + 2) q) q (π / 2)‖ := by
  set b : ℂ := (mathieuB (2 * m + 2) q : ℂ)
  have hB := mathieuWII_half_pi_mathieuB_even m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB, mul_zero, sub_zero] at hW
  have hA : 0 < ‖mathieuWI b q (π / 2)‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hW)
  have e : ∀ x : ℝ, ‖mathieuWII (mathieuB (2 * m + 2) (-q) : ℂ) ((-q : ℝ) : ℂ) x‖ ^ 2 =
      ‖mathieuWI b q (π / 2)‖ ^ 2 * ‖mathieuWII b q ((x + π / 2 : ℝ) : ℂ)‖ ^ 2 := by
    intro x
    rw [mathieuB_even_neg, Complex.ofReal_neg, mathieuWII_neg_q, hB, zero_mul, sub_zero,
      norm_mul, mul_pow]
    push_cast; rfl
  rw [mathieuSeDerivZero, mathieuSeDerivZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuWII b q x‖ ^ 2) (fun x => by
      push_cast; rw [mathieuWII_mathieuB_add_pi (by omega), norm_mul]; simp; rfl),
    sqrt_pi_div_sq_mul hA]

/-- Helper for §28.5 (`SecondSolutionNormalization.mathieuGeZero_even_neg_q`). -/
lemma SecondSolutionNormalization.mathieuGeZero_even_neg_q (m : ℕ) (q : ℝ) :
    mathieuGeZero (2 * m + 2) (-q) = mathieuGeZero (2 * m + 2) q /
      ‖deriv (mathieuWII (mathieuB (2 * m + 2) q) q) (π / 2)‖ := by
  set b : ℂ := (mathieuB (2 * m + 2) q : ℂ)
  have hB := mathieuWII_half_pi_mathieuB_even m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB, mul_zero, sub_zero] at hW
  have hBp : 0 < ‖deriv (mathieuWII b q) (π / 2)‖ :=
    norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hW)
  have e : ∀ x : ℝ, ‖mathieuGeU (2 * m + 2) x (-q)‖ ^ 2 =
      ‖deriv (mathieuWII b q) (π / 2)‖ ^ 2 *
        ‖mathieuGeU (2 * m + 2) ((x + π / 2 : ℝ) : ℂ) q‖ ^ 2 := by
    intro x
    simp only [mathieuGeU, mathieuGeMu]
    rw [mathieuB_even_neg, Complex.ofReal_neg,
        mathieuWI_sub_linear_mul_mathieuWII_neg_q_of_mathieuWII_half_pi_eq_zero hB,
        norm_mul, mul_pow]
    push_cast; rfl
  rw [mathieuGeZero, mathieuGeZero]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_add_of_pi_periodic (g := fun x => ‖mathieuGeU (2 * m + 2) x q‖ ^ 2)
      (fun x => by push_cast; rw [mathieuGeU_add_pi (by omega), norm_mul]; simp),
    sqrt_pi_div_sq_mul hBp]

end DLMF.Mathieu
