/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vietoris positivity and Szegő zero intervals

Andrews, Askey and Roy, *Special Functions*, §7.3. Ordered partial sums express the
conditionally convergent infinite Vietoris series. The sine polynomial in Szegő's theorem
includes its leading frequency, correcting the printed lower index. Turán's theorem (§7.5,
Theorem 7.5.1) is `Real.tsum_sin_div_pos_of_tsum_half_shift_sin_nonneg` in
`DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Turan`.

## Main results

* `Real.vietorisCoefficient`: the paired coefficients `(1/2)_⌊n/2⌋ / ⌊n/2⌋!`.
* `Real.tendsto_sum_vietoris`: the values of the infinite Vietoris sine and cosine series.
* `Real.vietoris_sums_pos`, `Real.trig_sums_pos_of_vietoris_coefficients`: Vietoris's
  inequality and its generalized monotone-coefficient criterion.
* `Real.exists_trig_zeros_of_antitone_coefficients`,
  `Real.exists_trig_zeros_of_convex_coefficients`: Szegő's zero intervals.
-/

public section

open Finset Filter Set
open scoped Topology Real

noncomputable section

namespace Real

/-- Vietoris's paired coefficients `(1/2)_⌊n/2⌋ / ⌊n/2⌋!`.
Andrews–Askey–Roy, *Special Functions*, §7.3. -/
@[expose] def vietorisCoefficient (n : ℕ) : ℝ :=
  (ascPochhammer ℝ (n / 2)).eval (1 / 2) / (n / 2).factorial

/-- The finite rising-factorial formula for the paired coefficients. -/
theorem vietorisCoefficient_def (n : ℕ) :
    vietorisCoefficient n =
      (ascPochhammer ℝ (n / 2)).eval (1 / 2) / (n / 2).factorial := rfl


/-- The central-binomial strict Wallis bound used in Vietoris's proof.
Andrews–Askey–Roy, *Special Functions*, Proposition 7.3.2, p. 373.
-/
theorem centralBinom_lt_four_pow_div_sqrt_pi_mul {m : ℕ} (hm : 0 < m) :
    (Nat.choose (2 * m) m : ℝ) < 4 ^ m / sqrt (Real.pi * m) := by
  have hW := Real.Wallis.le_W m
  rw [Real.Wallis.W_eq_factorial_ratio] at hW
  have hfact : ((2 * m).factorial : ℝ) = (Nat.choose (2 * m) m : ℝ) * (m.factorial : ℝ) ^ 2 := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at this
    rw [← this]; push_cast; ring
  rw [hfact] at hW
  set C : ℝ := (Nat.choose (2 * m) m : ℝ)
  set F : ℝ := (m.factorial : ℝ)
  have hC : 0 < C := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hF : 0 < F := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hsq : 0 < sqrt (π * m) := Real.sqrt_pos.2 (by positivity)
  rw [lt_div_iff₀ hsq]
  have key : C ^ 2 * (π * m) < (4 : ℝ) ^ m * 4 ^ m := by
    have e : (2 : ℝ) ^ (4 * m) * F ^ 4 / ((C * F ^ 2) ^ 2 * (2 * m + 1)) =
        (4 : ℝ) ^ m * 4 ^ m / (C ^ 2 * (2 * m + 1)) := by
      rw [show (2 : ℝ) ^ (4 * m) = 4 ^ m * 4 ^ m by
        rw [← mul_pow, show (4 : ℝ) * 4 = 2 ^ 4 by norm_num, ← pow_mul]]
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at hW
    have hdiff : (2 * m + 1) / (2 * m + 2) * (π / 2) * (C ^ 2 * (2 * m + 1)) - C ^ 2 * (π * m) =
        C ^ 2 * π / (4 * (m + 1)) := by
      field_simp
      ring
    have hpos : 0 < C ^ 2 * π / (4 * (m + 1)) := by positivity
    linarith
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hlt : (C * sqrt (π * m)) ^ 2 < (4 ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 h4.le hlt

/-- The Vietoris coefficients are positive. -/
theorem vietorisCoefficient_pos (n : ℕ) : 0 < vietorisCoefficient n :=
  div_pos (ascPochhammer_pos _ _ (by norm_num)) (by positivity)

/-- Consecutive Vietoris coefficients `c_{2i+1} = c_{2i}`. -/
theorem vietorisCoefficient_two_mul_add_one (i : ℕ) :
    vietorisCoefficient (2 * i + 1) = vietorisCoefficient (2 * i) := by
  simp only [vietorisCoefficient_def, show (2 * i + 1) / 2 = i by omega,
    show 2 * i / 2 = i by omega]

/-- Consecutive Vietoris coefficients `c_{2i+2} = c_{2i+1} (2i+1)/(2i+2)`. -/
theorem vietorisCoefficient_two_mul_add_two (i : ℕ) :
    vietorisCoefficient (2 * i + 2) =
      vietorisCoefficient (2 * i + 1) * ((2 * i + 1) / (2 * i + 2)) := by
  simp only [vietorisCoefficient_def, show (2 * i + 2) / 2 = i + 1 by omega,
    show (2 * i + 1) / 2 = i by omega, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Vietoris coefficients are nonincreasing. -/
theorem vietorisCoefficient_succ_le (m : ℕ) :
    vietorisCoefficient (m + 1) ≤ vietorisCoefficient m := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · simp only [vietorisCoefficient_def, show (2 * i + 1) / 2 = i by omega,
      show 2 * i / 2 = i by omega, le_refl]
  · simp only [vietorisCoefficient_def, show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, ascPochhammer_succ_eval, Nat.factorial_succ]
    have hp : 0 < (ascPochhammer ℝ i).eval (1 / 2 : ℝ) := ascPochhammer_pos _ _ (by norm_num)
    have hf : (0 : ℝ) < i.factorial := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) hf]
    have : (1 / 2 + (i : ℝ)) ≤ (i + 1) := by linarith
    calc (ascPochhammer ℝ i).eval (1 / 2 : ℝ) * (1 / 2 + i) * i.factorial
        ≤ (ascPochhammer ℝ i).eval (1 / 2 : ℝ) * (i + 1) * i.factorial := by gcongr
      _ = _ := by ring

/-- The paired Vietoris coefficients satisfy `c_{2m}^2 (2m+1) ≤ 1`. -/
theorem vietorisCoefficient_two_mul_sq_mul_le (m : ℕ) :
    vietorisCoefficient (2 * m) ^ 2 * (2 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp [vietorisCoefficient_def]
  | succ m ih =>
    have h2 : vietorisCoefficient (2 * (m + 1)) =
        vietorisCoefficient (2 * m) * ((2 * m + 1) / (2 * m + 2)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, vietorisCoefficient_two_mul_add_two,
        vietorisCoefficient_two_mul_add_one]
    rw [h2]
    push_cast
    rw [mul_pow, div_pow, mul_assoc]
    calc vietorisCoefficient (2 * m) ^ 2 * ((2 * m + 1) ^ 2 / (2 * m + 2) ^ 2 * (2 * (m + 1) + 1))
        = vietorisCoefficient (2 * m) ^ 2 * (2 * m + 1) *
          ((2 * m + 1) * (2 * m + 3) / (2 * m + 2) ^ 2) := by
          field_simp
          ring
      _ ≤ 1 * 1 := by
          refine mul_le_mul ih ?_ (by positivity) zero_le_one
          rw [div_le_one (by positivity)]
          nlinarith
      _ = 1 := one_mul 1

/-- The Vietoris coefficients tend to zero. -/
theorem tendsto_vietorisCoefficient_zero :
    Tendsto vietorisCoefficient atTop (𝓝 0) := by
  have hsq : Tendsto (fun k => vietorisCoefficient k ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => sq_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h := vietorisCoefficient_two_mul_sq_mul_le i
      have hi : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      push_cast
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (vietorisCoefficient (2 * i))]
    · have h := vietorisCoefficient_two_mul_sq_mul_le i
      rw [vietorisCoefficient_two_mul_add_one]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      linarith
  have := hsq.sqrt
  simp only [Real.sqrt_zero] at this
  exact this.congr fun k => Real.sqrt_sq (vietorisCoefficient_pos k).le

/-- The complex Vietoris series at a point of the unit circle other than `1` converges. -/
theorem exists_tendsto_sum_vietoris_exp {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ l : ℂ, Tendsto (fun n => ∑ k ∈ range n, (vietorisCoefficient k : ℂ) *
      Complex.exp (θ * Complex.I) ^ k) atTop (𝓝 l) := by
  set ζ := Complex.exp (θ * Complex.I)
  have hζ1 : ζ ≠ 1 := by
    intro h
    have := Complex.exp_eq_one_iff.1 h
    obtain ⟨n, hn⟩ := this
    have h2 : (θ : ℂ) = n * (2 * Real.pi) := by
      have := congrArg (· / Complex.I) hn
      simpa [Complex.I_ne_zero, mul_comm, mul_assoc, mul_left_comm] using this
    have h3 : θ = n * (2 * Real.pi) := by exact_mod_cast h2
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
      nlinarith [Real.pi_pos]
    · rw [hn0] at h3; simp at h3; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [Real.pi_pos]
  have hb : ∀ n, ‖∑ k ∈ range n, ζ ^ k‖ ≤ 2 / ‖ζ - 1‖ := by
    intro n
    rw [geom_sum_eq hζ1, norm_div]
    gcongr
    calc ‖ζ ^ n - 1‖ ≤ ‖ζ ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
        norm_num
  have hcs := Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    (antitone_nat_of_succ_le vietorisCoefficient_succ_le) tendsto_vietorisCoefficient_zero hb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨l, hl.congr fun n => Finset.sum_congr rfl fun k _ => by
    rw [Complex.real_smul]⟩

/-- The binomial coefficients of `(1-w)^{-1/2}` are the paired Vietoris coefficients. -/
private theorem choose_half_eq_vietorisCoefficient (n : ℕ) :
    Ring.choose ((1 / 2 : ℂ) + n - 1) n = (vietorisCoefficient (2 * n) : ℂ) := by
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℂ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [vietorisCoefficient_def, show 2 * n / 2 = n by omega, Complex.ofReal_div,
    Complex.ofReal_natCast, eq_div_iff hf, mul_comm, h, ← ascPochhammer_map Complex.ofRealHom,
    Polynomial.eval_map, show (1 / 2 : ℂ) = Complex.ofRealHom (1 / 2) by simp,
    Polynomial.eval₂_at_apply]
  rfl

/-- Inside the unit disc, the Vietoris series sums to `(1 + z) (1 - z^2)^{-1/2}`. -/
private theorem hasSum_vietoris_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => (vietorisCoefficient k : ℂ) * z ^ k)
      ((1 + z) * (1 / (1 - z ^ 2) ^ (1 / 2 : ℂ))) := by
  have hz2 : z ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_pow]
    nlinarith [norm_nonneg z]
  have he := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℂ)).hasSum hz2
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul,
    choose_half_eq_vietorisCoefficient] at he
  have he' : HasSum (fun j => (vietorisCoefficient (2 * j) : ℂ) * z ^ (2 * j))
      (1 / (1 - z ^ 2) ^ (1 / 2 : ℂ)) := by
    simpa only [← pow_mul] using he
  have ho : HasSum (fun j => (vietorisCoefficient (2 * j + 1) : ℂ) * z ^ (2 * j + 1))
      (z * (1 / (1 - z ^ 2) ^ (1 / 2 : ℂ))) := by
    refine (he'.mul_left z).congr_fun fun j => ?_
    rw [vietorisCoefficient_two_mul_add_one, pow_succ]
    ring
  have := HasSum.even_add_odd (f := fun k => (vietorisCoefficient k : ℂ) * z ^ k) he' ho
  convert this using 1
  ring

/-- Abel summation bound for the tail of the cosine Vietoris sum after multiplication by
`2 sin(θ/2)`. -/
theorem two_sin_mul_sum_Ico_cos_le (N d : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * ∑ k ∈ Finset.Ico (N + 1) (N + d + 2), vietorisCoefficient k * cos (k * θ) ≤
      vietorisCoefficient (N + 1) * (1 - sin ((N + 1 / 2) * θ)) -
        vietorisCoefficient (N + d + 1) * (1 - sin ((N + d + 1 + 1 / 2) * θ)) := by
  have htrig : ∀ m : ℝ, 2 * sin (θ / 2) * cos (m * θ) =
      sin ((m + 1 / 2) * θ) - sin ((m - 1 / 2) * θ) := fun m => by
    rw [show (m + 1 / 2) * θ = m * θ + θ / 2 by ring, show (m - 1 / 2) * θ = m * θ - θ / 2 by ring,
      sin_add, sin_sub]
    ring
  induction d with
  | zero =>
    rw [show N + 0 + 2 = N + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega), Finset.Ico_self,
      Finset.sum_empty, zero_add, mul_left_comm, htrig]
    push_cast
    ring_nf
    linarith
  | succ d ih =>
    rw [show N + (d + 1) + 2 = N + d + 2 + 1 by ring, Finset.sum_Ico_succ_top (by omega), mul_add,
      mul_left_comm, htrig]
    have hmono := vietorisCoefficient_succ_le (N + d + 1)
    have hs := sin_le_one ((N + d + 1 + 1 / 2) * θ)
    push_cast at ih ⊢
    rw [show ((N : ℝ) + d + 2 + 1 / 2) = N + (d + 1) + 1 + 1 / 2 by ring,
      show ((N : ℝ) + d + 2 - 1 / 2) = N + d + 1 + 1 / 2 by ring,
      show N + (d + 1) + 1 = N + d + 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right hmono (sub_nonneg.2 hs)]

/-- Abel summation bound for the tail of the sine Vietoris sum after multiplication by
`2 sin(θ/2)`. -/
theorem two_sin_mul_sum_Ico_sin_le (N d : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * ∑ k ∈ Finset.Ico (N + 1) (N + d + 2), vietorisCoefficient k * sin (k * θ) ≤
      vietorisCoefficient (N + 1) * (1 + cos ((N + 1 / 2) * θ)) -
        vietorisCoefficient (N + d + 1) * (1 + cos ((N + d + 1 + 1 / 2) * θ)) := by
  have htrig : ∀ m : ℝ, 2 * sin (θ / 2) * sin (m * θ) =
      cos ((m - 1 / 2) * θ) - cos ((m + 1 / 2) * θ) := fun m => by
    rw [show (m + 1 / 2) * θ = m * θ + θ / 2 by ring, show (m - 1 / 2) * θ = m * θ - θ / 2 by ring,
      cos_add, cos_sub]
    ring
  induction d with
  | zero =>
    rw [show N + 0 + 2 = N + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega), Finset.Ico_self,
      Finset.sum_empty, zero_add, mul_left_comm, htrig]
    push_cast
    ring_nf
    linarith
  | succ d ih =>
    rw [show N + (d + 1) + 2 = N + d + 2 + 1 by ring, Finset.sum_Ico_succ_top (by omega), mul_add,
      mul_left_comm, htrig]
    have hmono := vietorisCoefficient_succ_le (N + d + 1)
    have hs := neg_one_le_cos ((N + d + 1 + 1 / 2) * θ)
    push_cast at ih ⊢
    rw [show ((N : ℝ) + d + 2 + 1 / 2) = N + (d + 1) + 1 + 1 / 2 by ring,
      show ((N : ℝ) + d + 2 - 1 / 2) = N + d + 1 + 1 / 2 by ring,
      show N + (d + 1) + 1 = N + d + 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right hmono
      (show 0 ≤ 1 + cos ((N + d + 1 + 1 / 2) * θ) by linarith)]

/-- A complex number with positive real part has a principal square root with positive real
part. -/
private theorem re_cpow_half_pos {x : ℂ} (hx : 0 < x.re) : 0 < (x ^ (1 / 2 : ℂ)).re := by
  have hxne : x ≠ 0 := fun h => by rw [h] at hx; simp at hx
  rw [Complex.cpow_def_of_ne_zero hxne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := Complex.neg_pi_lt_arg x
    simp [Complex.log_im]
    linarith
  · have : x.arg < π := by
      refine lt_of_le_of_ne (Complex.arg_le_pi x) fun he => ?_
      rw [Complex.arg_eq_pi_iff] at he
      linarith [he.1]
    simp [Complex.log_im]
    linarith

/-- A square root with positive real part of a number with positive real part is the principal
one. -/
private theorem eq_cpow_half {x u : ℂ} (hx : 0 < x.re) (hu : u ^ 2 = x) (hure : 0 < u.re) :
    u = x ^ (1 / 2 : ℂ) := by
  have hw2 : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    have := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
    simp only [one_div]
    exact_mod_cast this
  have hwre := re_cpow_half_pos hx
  have h : (u - x ^ (1 / 2 : ℂ)) * (u + x ^ (1 / 2 : ℂ)) = 0 := by
    ring_nf; rw [hu, hw2]; ring
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith

/-- On the open upper unit semicircle, `1 - ζ^2` has positive real part. -/
private theorem re_one_sub_exp_sq_pos {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    0 < (1 - Complex.exp (θ * Complex.I) ^ 2).re := by
  have : (Complex.exp (θ * Complex.I) ^ 2).re = cos θ ^ 2 - sin θ ^ 2 := by
    rw [pow_two, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [Complex.sub_re, Complex.one_re, this]
  nlinarith [sin_sq_add_cos_sq θ, sin_pos_of_pos_of_lt_pi hθ hθπ]

/-- The boundary value of `(1 + z) (1 - z^2)^{-1/2}` at `z = e^{iθ}`, `0 < θ < π`, is
`√(cot(θ/2)/2) (1 + i)`. -/
private theorem vietoris_boundary_value {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    (1 + Complex.exp (θ * Complex.I)) *
        (1 / (1 - Complex.exp (θ * Complex.I) ^ 2) ^ (1 / 2 : ℂ)) =
      (sqrt (cot (θ / 2) / 2) : ℂ) * (1 + Complex.I) := by
  set ζ := Complex.exp (θ * Complex.I) with hζ
  set B := sqrt (cot (θ / 2) / 2)
  have hs2 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hB : 0 < B := Real.sqrt_pos.2 (by rw [cot_eq_cos_div_sin]; positivity)
  have hB2 : B ^ 2 = cos (θ / 2) / (2 * sin (θ / 2)) := by
    rw [Real.sq_sqrt (by rw [cot_eq_cos_div_sin]; positivity), cot_eq_cos_div_sin]
    ring
  have hζre : ζ.re = cos θ := by rw [hζ, Complex.exp_ofReal_mul_I_re]
  have hζim : ζ.im = sin θ := by rw [hζ, Complex.exp_ofReal_mul_I_im]
  have hcosθ : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [show θ = 2 * (θ / 2) by ring, cos_two_mul]; ring_nf
  have hsinθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [show θ = 2 * (θ / 2) by ring, sin_two_mul]; ring_nf
  have hBI : (B : ℂ) * (1 + Complex.I) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hB.ne') fun h => ?_
    have := congrArg Complex.re h
    simp at this
  have hkey : (1 + ζ) = 2 * Complex.I * (B : ℂ) ^ 2 * (1 - ζ) := by
    have hζ' : ζ = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hζre, hζim, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    obtain ⟨b2, hb2⟩ : ∃ b2 : ℝ, b2 = B ^ 2 := ⟨_, rfl⟩
    rw [hζ', show (B : ℂ) ^ 2 = (b2 : ℂ) by rw [hb2]; push_cast; ring]
    rw [hB2] at hb2
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      rw [hcosθ, hsinθ, hb2] <;> field_simp
    · ring
    · linear_combination 2 * sin_sq_add_cos_sq (θ / 2)
  set u : ℂ := (1 + ζ) / (B * (1 + Complex.I))
  have hu2 : u ^ 2 = 1 - ζ ^ 2 := by
    simp only [u, div_pow]
    rw [div_eq_iff (pow_ne_zero 2 hBI), mul_pow,
      show (1 + Complex.I) ^ 2 = 2 * Complex.I by rw [add_sq, Complex.I_sq]; ring]
    calc (1 + ζ) ^ 2 = (1 + ζ) * (2 * Complex.I * (B : ℂ) ^ 2 * (1 - ζ)) := by
          rw [sq]; exact congrArg _ hkey
      _ = _ := by ring
  have hure : 0 < u.re := by
    have hu' : u = (1 + ζ) * (1 - Complex.I) / ((2 * B : ℝ) : ℂ) := by
      have h2B : ((2 * B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) * B ≠ 0)
      simp only [u]
      rw [div_eq_div_iff hBI h2B]
      push_cast
      linear_combination (1 + ζ) * (B : ℂ) * Complex.I_sq
    rw [hu', Complex.div_ofReal_re]
    refine div_pos ?_ (by positivity)
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, hζre, Complex.sub_re,
      Complex.I_re, Complex.add_im, Complex.one_im, hζim, Complex.sub_im, Complex.I_im]
    linarith [sin_pos_of_pos_of_lt_pi hθ hθπ, neg_one_le_cos θ]
  rw [← eq_cpow_half (re_one_sub_exp_sq_pos hθ hθπ) hu2 hure]
  have h1ζ : (1 + ζ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, hζre, Complex.zero_re] at this
    rw [hcosθ] at this
    nlinarith
  simp only [u]
  field_simp

/-- The infinite Vietoris sine and cosine series have the same explicit value.
Andrews–Askey–Roy, *Special Functions*, Proposition 7.3.1, p. 372.
-/
theorem tendsto_sum_vietoris {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * sin (k * θ))
      atTop (𝓝 (sqrt (cot (θ / 2) / 2))) ∧
    Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * cos (k * θ))
      atTop (𝓝 (sqrt (cot (θ / 2) / 2))) := by
  set ζ := Complex.exp (θ * Complex.I) with hζ
  obtain ⟨l, hl⟩ := exists_tendsto_sum_vietoris_exp hθ hθπ
  set B := sqrt (cot (θ / 2) / 2)
  have hx := re_one_sub_exp_sq_pos hθ hθπ
  have hwre := re_cpow_half_pos hx
  set V : ℂ := (1 + ζ) * (1 / (1 - ζ ^ 2) ^ (1 / 2 : ℂ))
  have hV : V = B * (1 + Complex.I) := vietoris_boundary_value hθ hθπ
  -- Abel's theorem identifies the limit
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
    (f := fun k => (vietorisCoefficient k : ℂ) * ζ ^ k) hl
  have hcont : Tendsto (fun z : ℂ => (1 + z * ζ) * (1 / (1 - (z * ζ) ^ 2) ^ (1 / 2 : ℂ)))
      ((𝓝[<] (1 : ℝ)).map Complex.ofReal) (𝓝 V) := by
    have hca : ContinuousAt
        (fun z : ℂ => (1 + z * ζ) * (1 / (1 - (z * ζ) ^ 2) ^ (1 / 2 : ℂ))) 1 := by
      have hslit : 1 - (1 * ζ) ^ 2 ∈ Complex.slitPlane := by
        rw [one_mul]; exact Or.inl hx
      have hw0 : (1 - (1 * ζ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
        rw [one_mul]
        exact fun h => by rw [h] at hwre; simp at hwre
      refine ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).mul
        (continuousAt_const.div ?_ hw0)
      exact (continuousAt_const.sub ((continuous_id.mul continuous_const).pow 2).continuousAt).cpow
        continuousAt_const hslit
    have := hca.tendsto
    simp only [one_mul] at this
    refine this.mono_left ?_
    exact (Complex.continuous_ofReal.tendsto 1).mono_left (map_mono nhdsWithin_le_nhds) |>.trans
      (by simp)
  have heq : (fun z : ℂ => ∑' n, (vietorisCoefficient n : ℂ) * ζ ^ n * z ^ n) =ᶠ[
      (𝓝[<] (1 : ℝ)).map Complex.ofReal]
      fun z : ℂ => (1 + z * ζ) * (1 / (1 - (z * ζ) ^ 2) ^ (1 / 2 : ℂ)) := by
    rw [Filter.EventuallyEq, Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hnorm : ‖(r : ℂ) * ζ‖ < 1 := by
      rw [norm_mul, hζ, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    rw [← (hasSum_vietoris_mul_pow hnorm).tsum_eq, mul_comm (r : ℂ) ζ]
    exact tsum_congr fun n => by ring
  have hlV : l = V := tendsto_nhds_unique habel (hcont.congr' heq.symm)
  have hpart : Tendsto (fun N => ∑ k ∈ range (N + 1), (vietorisCoefficient k : ℂ) * ζ ^ k)
      atTop (𝓝 (B * (1 + Complex.I))) := by
    rw [← hV, ← hlV]
    exact hl.comp (tendsto_add_atTop_nat 1)
  have hpow : ∀ k : ℕ, ζ ^ k = Complex.exp ((k * θ : ℝ) * Complex.I) := fun k => by
    rw [hζ, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  constructor
  · have := (Complex.continuous_im.tendsto _).comp hpart
    simp only [Function.comp_def, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hpow, Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  · have := (Complex.continuous_re.tendsto _).comp hpart
    simp only [Function.comp_def, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hpow, Complex.exp_ofReal_mul_I_re] at this
    simpa using this

/-- Both finite Vietoris sums have the explicit common lower bound after multiplication
by `2 sin(θ/2)`. Andrews–Askey–Roy, *Special Functions*, Proposition 7.3.3, p. 373.
-/
theorem sqrt_sin_sub_le_vietoris_sums (N : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    sqrt (sin θ) - 2 * vietorisCoefficient (N + 1) ≤
        2 * sin (θ / 2) * ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * sin (k * θ) ∧
    sqrt (sin θ) - 2 * vietorisCoefficient (N + 1) ≤
        2 * sin (θ / 2) * ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * cos (k * θ) := by
  have hc := vietorisCoefficient_pos
  have hs2 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hL : 2 * sin (θ / 2) * sqrt (cot (θ / 2) / 2) = sqrt (sin θ) := by
    rw [show 2 * sin (θ / 2) = sqrt ((2 * sin (θ / 2)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity), cot_eq_cos_div_sin,
      show θ = 2 * (θ / 2) by ring, sin_two_mul, show 2 * (θ / 2) / 2 = θ / 2 by ring]
    congr 1
    field_simp
  have hsplit : ∀ (s : ℕ → ℝ) (d : ℕ), ∑ k ∈ range (N + d + 1), vietorisCoefficient k * s k =
      ∑ k ∈ range (N + 1), vietorisCoefficient k * s k +
        ∑ k ∈ Finset.Ico (N + 1) (N + d + 1), vietorisCoefficient k * s k := fun s d =>
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hlim : ∀ (s : ℕ → ℝ),
      Tendsto (fun M => ∑ k ∈ range (M + 1), vietorisCoefficient k * s k) atTop
        (𝓝 (sqrt (cot (θ / 2) / 2))) →
      (∀ d, 2 * sin (θ / 2) * ∑ k ∈ Finset.Ico (N + 1) (N + d + 1), vietorisCoefficient k * s k ≤
        2 * vietorisCoefficient (N + 1)) →
      sqrt (sin θ) - 2 * vietorisCoefficient (N + 1) ≤
        2 * sin (θ / 2) * ∑ k ∈ range (N + 1), vietorisCoefficient k * s k := by
    intro s hs hb
    rw [← hL, sub_le_iff_le_add]
    have ht := (hs.comp (tendsto_add_atTop_nat N)).const_mul (2 * sin (θ / 2))
    refine le_of_tendsto' ht fun d => ?_
    simp only [Function.comp_apply]
    rw [show d + N + 1 = N + d + 1 by ring, hsplit, mul_add]
    linarith [hb d]
  have hc1 := (hc (N + 1)).le
  refine ⟨hlim _ (tendsto_sum_vietoris hθ hθπ).1 fun d => ?_,
    hlim _ (tendsto_sum_vietoris hθ hθπ).2 fun d => ?_⟩
  · rcases d with _ | d
    · simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero]
      linarith
    have h := two_sin_mul_sum_Ico_sin_le N d θ
    rw [show N + (d + 1) + 1 = N + d + 2 by ring]
    have h1 := (hc (N + d + 1)).le
    have h2 := neg_one_le_cos ((N + d + 1 + 1 / 2) * θ)
    have h3 := cos_le_one ((N + 1 / 2) * θ)
    nlinarith [mul_nonneg h1 (show 0 ≤ 1 + cos ((N + d + 1 + 1 / 2) * θ) by linarith),
      mul_nonneg hc1 (show 0 ≤ 1 - cos ((N + 1 / 2) * θ) by linarith)]
  · rcases d with _ | d
    · simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero]
      linarith
    have h := two_sin_mul_sum_Ico_cos_le N d θ
    rw [show N + (d + 1) + 1 = N + d + 2 by ring]
    have h1 := (hc (N + d + 1)).le
    have h2 := sin_le_one ((N + d + 1 + 1 / 2) * θ)
    have h3 := neg_one_le_sin ((N + 1 / 2) * θ)
    nlinarith [mul_nonneg h1 (show 0 ≤ 1 - sin ((N + d + 1 + 1 / 2) * θ) by linarith),
      mul_nonneg hc1 (show 0 ≤ 1 + sin ((N + 1 / 2) * θ) by linarith)]

/-- Strict Vietoris positivity in the open half-period.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.3.4, p. 374.
-/
theorem vietoris_sums_pos {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    0 < ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * sin (k * θ) ∧
    0 < ∑ k ∈ Finset.range (N + 1), vietorisCoefficient k * cos (k * θ) := by
  sorry

/-- Abel summation by parts on an initial segment, against the partial sums of `x`. -/
theorem sum_range_mul_eq_sum_sub_mul_partialSum (d x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), d k * x k =
      ∑ k ∈ range n, (d k - d (k + 1)) * ∑ i ∈ range (k + 1), x i +
        d n * ∑ i ∈ range (n + 1), x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun k => d k * x k) (n + 1), ih,
      sum_range_succ (fun k => (d k - d (k + 1)) * ∑ i ∈ range (k + 1), x i) n,
      sum_range_succ x (n + 1)]
    ring

/-- A sum with nonincreasing positive weights is positive when every partial sum of the
unweighted terms is nonnegative and the last one is positive. -/
theorem sum_range_mul_pos_of_antitone (d x : ℕ → ℝ) (N : ℕ)
    (hd : ∀ k < N, d (k + 1) ≤ d k) (hdN : 0 < d N)
    (hS : ∀ k < N, 0 ≤ ∑ i ∈ range (k + 1), x i) (hSN : 0 < ∑ i ∈ range (N + 1), x i) :
    0 < ∑ k ∈ range (N + 1), d k * x k := by
  rw [sum_range_mul_eq_sum_sub_mul_partialSum]
  have h1 : 0 ≤ ∑ k ∈ range N, (d k - d (k + 1)) * ∑ i ∈ range (k + 1), x i :=
    sum_nonneg fun k hk => mul_nonneg (sub_nonneg.2 (hd k (mem_range.1 hk)))
      (hS k (mem_range.1 hk))
  have h2 := mul_pos hdN hSN
  linarith


/-- The generalized monotone-coefficient Vietoris criterion.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.3.5, p. 376.
-/
theorem trig_sums_pos_of_vietoris_coefficients {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ)
    (ha : ∀ k ≤ N, 0 < a k) (hmono : AntitoneOn a (Set.Icc 0 N))
    (hpairs : ∀ k : ℕ, 0 < k → 2 * k ≤ N →
      (2 * k : ℝ) * a (2 * k) ≤ (2 * k - 1 : ℝ) * a (2 * k - 1))
    {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    0 < ∑ k ∈ Finset.range (N + 1), a k * sin (k * θ) ∧
    0 < ∑ k ∈ Finset.range (N + 1), a k * cos (k * θ) := by
  have hc := vietorisCoefficient_pos
  set d : ℕ → ℝ := fun k => a k / vietorisCoefficient k with hd_def
  have hd : ∀ k < N, d (k + 1) ≤ d k := by
    intro k hk
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [hd_def]
      dsimp only
      rw [vietorisCoefficient_two_mul_add_one]
      exact div_le_div_of_nonneg_right
        (hmono ⟨Nat.zero_le _, hk.le⟩ ⟨Nat.zero_le _, hk⟩ (Nat.le_succ _)) (hc _).le
    · have hp := hpairs (i + 1) (Nat.succ_pos _) (by omega)
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
        at hp
      push_cast at hp
      rw [hd_def]
      dsimp only
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring, vietorisCoefficient_two_mul_add_two]
      have hc1 := hc (2 * i + 1)
      have h2 : (0 : ℝ) < 2 * i + 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) hc1]
      rw [show vietorisCoefficient (2 * i + 1) * ((2 * i + 1) / (2 * i + 2)) =
        vietorisCoefficient (2 * i + 1) * (2 * i + 1) / (2 * i + 2) by ring,
        mul_div_assoc', le_div_iff₀ h2]
      nlinarith
  have hdN : 0 < d N := div_pos (ha N le_rfl) (hc N)
  have hsum (s : ℕ → ℝ) : ∑ k ∈ range (N + 1), a k * s k =
      ∑ k ∈ range (N + 1), d k * (vietorisCoefficient k * s k) :=
    sum_congr rfl fun k _ => by rw [hd_def]; field_simp [(hc k).ne']
  have hV (k : ℕ) (hk : k < N) :
      0 ≤ ∑ i ∈ range (k + 1), vietorisCoefficient i * sin (i * θ) ∧
        0 ≤ ∑ i ∈ range (k + 1), vietorisCoefficient i * cos (i * θ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [vietorisCoefficient_def]
    · exact ⟨(vietoris_sums_pos hk0 hθ hθπ).1.le, (vietoris_sums_pos hk0 hθ hθπ).2.le⟩
  constructor
  · rw [hsum]
    exact sum_range_mul_pos_of_antitone d _ N hd hdN (fun k hk => (hV k hk).1)
      (vietoris_sums_pos hN hθ hθπ).1
  · rw [hsum]
    exact sum_range_mul_pos_of_antitone d _ N hd hdN (fun k hk => (hV k hk).2)
      (vietoris_sums_pos hN hθ hθπ).2

/-- Szegő's simple-zero intervals for monotone positive cosine and sine coefficients.
Andrews–Askey–Roy, *Special Functions*, Theorem 7.3.6, pp. 378–380.
The sine sum starts at index zero, as its leading frequency and the number of zeros
require; this differs from the printed lower index. -/
theorem exists_trig_zeros_of_antitone_coefficients {N : ℕ} (hN : 0 < N)
    (a : ℕ → ℝ) (ha : ∀ k ≤ N, 0 < a k) (hmono : AntitoneOn a (Set.Icc 0 N))
    (hfirst : a 1 < a 0) :
    ∃ s : Fin N → ℝ, ∃ t : Fin (N - 1) → ℝ,
      StrictMono s ∧ StrictMono t ∧
      (∀ i, (s i ∈ Ioo 0 Real.pi) ∧
        (∑ j ∈ Finset.range (N + 1), a j * cos (((N - j : ℕ) : ℝ) * s i)) = 0 ∧
        deriv (fun θ => ∑ j ∈ Finset.range (N + 1),
          a j * cos (((N - j : ℕ) : ℝ) * θ)) (s i) ≠ 0 ∧
        ((i.val : ℝ) + 1 / 2) * Real.pi / (N + 1 / 2 : ℝ) < s i ∧
        s i < ((i.val : ℝ) + 3 / 2) * Real.pi / (N + 1 / 2 : ℝ)) ∧
      (∀ i, (t i ∈ Ioo 0 Real.pi) ∧
        (∑ j ∈ Finset.range N, a j * sin (((N - j : ℕ) : ℝ) * t i)) = 0 ∧
        deriv (fun θ => ∑ j ∈ Finset.range N,
          a j * sin (((N - j : ℕ) : ℝ) * θ)) (t i) ≠ 0 ∧
        ((i.val : ℝ) + 1) * Real.pi / (N + 1 / 2 : ℝ) < t i ∧
        t i < ((i.val : ℝ) + 2) * Real.pi / (N + 1 / 2 : ℝ)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (∑ j ∈ Finset.range (N + 1), a j * cos (((N - j : ℕ) : ℝ) * θ)) = 0 ↔
          ∃ i, θ = s i) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (∑ j ∈ Finset.range N, a j * sin (((N - j : ℕ) : ℝ) * θ)) = 0 ↔
          ∃ i, θ = t i) := by
  sorry

/-- Szegő’s improved upper bounds under discrete convexity. Andrews–Askey–Roy,
*Special Functions*, Theorem 7.3.6. -/
theorem exists_trig_zeros_of_convex_coefficients {N : ℕ} (hN : 2 ≤ N)
    (a : ℕ → ℝ) (ha : ∀ k ≤ N, 0 ≤ a k) (hmono : AntitoneOn a (Set.Icc 0 N))
    (hfirst : a 1 < a 0)
    (hstart : a 1 - a 2 < 2 * a 0 - a 1)
    (hconv : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ N →
      a (k + 1) - a (k + 2) ≤ a k - a (k + 1))
    (hend : a N ≤ a (N - 1) - a N) :
    ∃ s : Fin N → ℝ, ∃ t : Fin (N - 1) → ℝ,
      StrictMono s ∧ StrictMono t ∧
      (∀ i, (s i ∈ Ioo 0 Real.pi) ∧
        (∑ j ∈ Finset.range (N + 1), a j * cos (((N - j : ℕ) : ℝ) * s i)) = 0 ∧
        deriv (fun θ => ∑ j ∈ Finset.range (N + 1),
          a j * cos (((N - j : ℕ) : ℝ) * θ)) (s i) ≠ 0 ∧
        ((i.val : ℝ) + 1 / 2) * Real.pi / (N + 1 / 2 : ℝ) < s i ∧
        s i < ((i.val : ℝ) + 1) * Real.pi / N) ∧
      (∀ i, (t i ∈ Ioo 0 Real.pi) ∧
        (∑ j ∈ Finset.range N, a j * sin (((N - j : ℕ) : ℝ) * t i)) = 0 ∧
        deriv (fun θ => ∑ j ∈ Finset.range N,
          a j * sin (((N - j : ℕ) : ℝ) * θ)) (t i) ≠ 0 ∧
        ((i.val : ℝ) + 1) * Real.pi / (N + 1 / 2 : ℝ) < t i ∧
        t i < ((i.val : ℝ) + 3 / 2) * Real.pi / N) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (∑ j ∈ Finset.range (N + 1), a j * cos (((N - j : ℕ) : ℝ) * θ)) = 0 ↔
          ∃ i, θ = s i) ∧
      (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (∑ j ∈ Finset.range N, a j * sin (((N - j : ℕ) : ℝ) * θ)) = 0 ↔
          ∃ i, θ = t i) := by
  sorry

end Real
