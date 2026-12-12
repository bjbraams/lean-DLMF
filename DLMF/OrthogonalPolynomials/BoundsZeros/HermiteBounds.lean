/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import Mathlib.Analysis.Calculus.Darboux

/-!
# Bounds for Hermite polynomials

Turán's inequality and the Cramér bound for real Hermite polynomials (DLMF 18.14.9 and 18.14.13).
The Cramér bound follows by comparing consecutive normalized Hermite functions using the
first-order ladder relations and Turán's inequality.

## Main results

* `hermitePolynomialH_turan`: Turán's inequality for the physicists' Hermite polynomials.
* `hermitePolynomialH_bound`: the uniform bound for the Gaussian-weighted Hermite polynomials.
-/

public noncomputable section

open Set Filter Polynomial
open scoped Real Topology

namespace DLMF.OrthogonalPolynomials

/-- Turán's inequality for Hermite polynomials on `ℝ` (DLMF 18.14.13): `(aeval x (hermitePolynomialH
(n + 1)) : ℝ) ^ 2 ≥ aeval x (hermitePolynomialH n) * aeval x (hermitePolynomialH (n + 2))`. -/
@[dlmf 18.14.E13]
theorem hermitePolynomialH_turan (n : ℕ) (x : ℝ) :
    (aeval x (hermitePolynomialH (n + 1)) : ℝ) ^ 2 ≥ aeval x (hermitePolynomialH n)
        * aeval x (hermitePolynomialH (n + 2)) := by
  set H : ℕ → ℝ := fun k => (aeval x (hermitePolynomialH k) : ℝ) with hH
  have hrec : ∀ k : ℕ, H (k + 2) = 2 * x * H (k + 1) - 2 * (k + 1) * H k := by
    intro k
    simp only [hH]
    rw [hermitePolynomialH_recurrence k]
    simp only [map_sub, map_mul, map_add, aeval_X, map_ofNat, map_natCast, map_one]
  have hD : ∀ n : ℕ, H (n + 1 + 1) ^ 2 - H (n + 1) * H (n + 1 + 2) =
      2 * (n + 1) * (H (n + 1) ^ 2 - H n * H (n + 2)) + 2 * H (n + 1) ^ 2 := by
    intro n
    have h1 := hrec n
    have h2 := hrec (n + 1)
    push_cast at h2
    rw [show n + 1 + 2 = n + 1 + 1 + 1 by ring] at h2 ⊢
    rw [show n + 2 = n + 1 + 1 by ring] at h1 ⊢
    linear_combination (H (n + 1 + 1)) * h1 - H (n + 1) * h2
  have key : ∀ n : ℕ, 0 ≤ H (n + 1) ^ 2 - H n * H (n + 2) := by
    intro n
    induction n with
    | zero =>
      simp only [hH, Nat.zero_add, hermitePolynomialH_one, hermitePolynomialH_two,
          hermitePolynomialH_zero, map_sub,
        map_mul, map_pow, aeval_X, map_ofNat, map_one]
      nlinarith
    | succ n ih =>
      rw [hD n]
      have h1 : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
      have h2 : (0 : ℝ) ≤ 2 * H (n + 1) ^ 2 := by positivity
      exact add_nonneg (mul_nonneg h1 ih) h2
  have := key n
  change 0 ≤ H (n + 1) ^ 2 - H n * H (n + 2) at this
  show H (n + 1) ^ 2 ≥ H n * H (n + 2)
  linarith

namespace HermiteExtrema

open TauCeti (hermiteFunction)

/-- Ladder coefficient coupling consecutive Hermite functions. -/
private def ladderCoefficient (n : ℕ) : ℝ := Real.sqrt (2 * ((n : ℝ) + 1))

/-- The Hermite ladder coefficient is positive. -/
private theorem ladderCoefficient_pos (n : ℕ) : 0 < ladderCoefficient n := by
  unfold ladderCoefficient
  positivity

/-- The Hermite ladder coefficients increase with the index. -/
private theorem ladderCoefficient_mono : Monotone ladderCoefficient := by
  intro m n hmn
  apply Real.sqrt_le_sqrt
  have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
  linarith

/-- Hermite function multiplied by a real scalar. -/
private def signedFunction (n : ℕ) (s x : ℝ) : ℝ := s * hermiteFunction n x

/-- A scaled Hermite function is continuous. -/
private theorem continuous_signedFunction (n : ℕ) (s : ℝ) :
    Continuous (signedFunction n s) :=
  (TauCeti.continuous_hermiteFunction n).const_mul s

/-- Derivative in terms of the next scaled Hermite function. -/
private theorem hasDerivAt_signedFunction (n : ℕ) (s x : ℝ) :
    HasDerivAt (signedFunction n s)
      (x * signedFunction n s x - ladderCoefficient n * signedFunction (n + 1) s x) x := by
  have hd := TauCeti.hasDerivAt_hermiteFunction n x
  have he := TauCeti.mul_sub_deriv_hermiteFunction n x
  rw [hd.deriv] at he
  refine (hd.const_mul s).congr_deriv ?_
  unfold ladderCoefficient signedFunction
  linear_combination -s * he

/-- Derivative of the next scaled Hermite function in terms of its predecessor. -/
private theorem hasDerivAt_signedFunction_succ (n : ℕ) (s x : ℝ) :
    HasDerivAt (signedFunction (n + 1) s)
      (ladderCoefficient n * signedFunction n s x - x * signedFunction (n + 1) s x) x := by
  have hd := TauCeti.hasDerivAt_hermiteFunction (n + 1) x
  have he := TauCeti.mul_add_deriv_hermiteFunction (n + 1) x
  rw [hd.deriv] at he
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at he
  refine (hd.const_mul s).congr_deriv ?_
  simp only [ladderCoefficient, signedFunction, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  linear_combination s * he

/-- Three-term recurrence for scaled Hermite functions. -/
private theorem signedFunction_recurrence (n : ℕ) (s x : ℝ) :
    ladderCoefficient (n + 1) * signedFunction (n + 2) s x +
      ladderCoefficient n * signedFunction n s x = 2 * x * signedFunction (n + 1) s x := by
  have h₁ := (hasDerivAt_signedFunction (n + 1) s x).deriv
  have h₂ := (hasDerivAt_signedFunction_succ n s x).deriv
  linear_combination h₁ - h₂

/-- Three-term recurrence for the normalized Hermite functions. -/
private theorem hermiteFunction_recurrence (n : ℕ) (x : ℝ) :
    ladderCoefficient (n + 1) * hermiteFunction (n + 2) x +
      ladderCoefficient n * hermiteFunction n x = 2 * x * hermiteFunction (n + 1) x := by
  simpa only [signedFunction, one_mul] using signedFunction_recurrence n 1 x

/-- Value of the ground state at zero, equal to π raised to the power −1/4. -/
private def originValue : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹

/-- The ground state is positive at zero. -/
private theorem originValue_pos : 0 < originValue :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))

/-- The ground state bounds every Hermite function in absolute value at zero. -/
private theorem abs_hermiteFunction_origin_le (n : ℕ) :
    |hermiteFunction n 0| ≤ originValue := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [TauCeti.hermiteFunction_zero]
    simp [originValue, abs_of_nonneg (Real.sqrt_nonneg (Real.sqrt Real.pi))]
  | one =>
    rw [TauCeti.hermiteFunction_one, mul_zero, zero_mul, abs_zero]
    exact originValue_pos.le
  | more n hn _ =>
    have h := hermiteFunction_recurrence n 0
    simp only [mul_zero, zero_mul] at h
    have he : ladderCoefficient (n + 1) * hermiteFunction (n + 2) 0 =
        -(ladderCoefficient n * hermiteFunction n 0) := by linarith
    have ha := congrArg abs he
    simp only [abs_mul, abs_neg, abs_of_pos (ladderCoefficient_pos _)] at ha
    have hbound : ladderCoefficient (n + 1) * |hermiteFunction (n + 2) 0| ≤
        ladderCoefficient (n + 1) * originValue := by
      rw [ha]
      exact (mul_le_mul_of_nonneg_left hn (ladderCoefficient_pos n).le).trans
        (mul_le_mul_of_nonneg_right (ladderCoefficient_mono (Nat.le_succ n)) originValue_pos.le)
    exact le_of_mul_le_mul_left hbound (ladderCoefficient_pos (n + 1))

/-- One of two adjacent Hermite functions vanishes at zero. -/
private theorem adjacent_signedFunction_origin (n : ℕ) (s : ℝ) :
    signedFunction n s 0 = 0 ∨ signedFunction (n + 1) s 0 = 0 := by
  induction n with
  | zero =>
    right
    simp [signedFunction, TauCeti.hermiteFunction_one]
  | succ n ih =>
    rcases ih with h | h
    · right
      have he := signedFunction_recurrence n s 0
      simp only [h, mul_zero, add_zero, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (ladderCoefficient_pos _).ne'
    · exact Or.inl h

/-- Adjacent Hermite functions with nonzero scaling have no common zero. -/
private theorem adjacent_signedFunction_not_both_zero (n : ℕ) (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ¬ (signedFunction n s x = 0 ∧ signedFunction (n + 1) s x = 0) := by
  induction n with
  | zero =>
    intro h
    exact (mul_ne_zero hs (div_ne_zero (Real.exp_pos _).ne'
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'))
      (by simpa only [signedFunction, TauCeti.hermiteFunction_zero] using h.1)
  | succ n ih =>
    intro ⟨h₁, h₂⟩
    have h := signedFunction_recurrence n s x
    simp only [h₁, h₂, mul_zero, zero_add] at h
    exact ih ⟨(mul_eq_zero.mp h).resolve_left (ladderCoefficient_pos _).ne', h₁⟩

/-- Normalization factor converting Hermite polynomials to Hermite functions. -/
private def normalization (n : ℕ) : ℝ := Real.sqrt (2 ^ n * (n.factorial : ℝ))

/-- The polynomial normalization factor is positive. -/
private theorem normalization_pos (n : ℕ) : 0 < normalization n := by
  unfold normalization
  positivity

/-- Successive normalization factors differ by a ladder coefficient. -/
private theorem normalization_succ (n : ℕ) :
    normalization (n + 1) = ladderCoefficient n * normalization n := by
  unfold normalization ladderCoefficient
  rw [← Real.sqrt_mul (by positivity), pow_succ, Nat.factorial_succ]
  push_cast
  congr 1
  ring

/-- Gaussian-weighted polynomial evaluation in terms of a Hermite function. -/
private theorem weighted_aeval_eq (n : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) * (aeval x (hermitePolynomialH n) : ℝ) =
      (Real.sqrt (Real.sqrt Real.pi) * normalization n) * hermiteFunction n x := by
  have hs : (2 : ℝ) ^ (n / 2 : ℝ) = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [aeval_hermitePolynomialH_eq_hermite, hs, mul_comm (Real.sqrt 2) x,
    TauCeti.hermiteFunction_def, normalization, Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)^n),
    ← mul_div_assoc, neg_div]
  refine (eq_div_iff (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n)).mpr ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n.factorial : ℝ))]
  ring

/-- Turán inequality for the scaled Hermite functions. -/
private theorem signed_turan (n : ℕ) (s x : ℝ) :
    0 ≤ ladderCoefficient n * signedFunction (n + 1) s x ^ 2 -
      ladderCoefficient (n + 1) * signedFunction n s x * signedFunction (n + 2) s x := by
  let G := Real.exp (-(x ^ 2) / 2)
  let H : ℕ → ℝ := fun k => aeval x (hermitePolynomialH k)
  have h := mul_nonneg (sq_nonneg G) (sub_nonneg.mpr (hermitePolynomialH_turan n x))
  have hG : 0 ≤ (G * H (n + 1)) ^ 2 - (G * H n) * (G * H (n + 2)) := by
    change 0 ≤ G ^ 2 * (H (n + 1) ^ 2 - H n * H (n + 2)) at h
    convert h using 1
    ring
  change 0 ≤ (_ * (aeval x (hermitePolynomialH (n+1)) : ℝ)) ^ 2 -
    (_ * (aeval x (hermitePolynomialH n) : ℝ)) *
      (_ * (aeval x (hermitePolynomialH (n + 2)) : ℝ)) at hG
  dsimp only [G] at hG
  simp only [weighted_aeval_eq, normalization_succ (n + 1), normalization_succ n] at hG
  let k := Real.sqrt (Real.sqrt Real.pi) * normalization n
  let c := ladderCoefficient n
  let d := ladderCoefficient (n + 1)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    (normalization_pos n)
  have hbase : 0 ≤ k ^ 2 * c * (c * hermiteFunction (n + 1) x ^ 2 -
      d * hermiteFunction n x * hermiteFunction (n + 2) x) := by
    convert hG using 1
    unfold k c d
    ring
  have hbase' := nonneg_of_mul_nonneg_right hbase (mul_pos (sq_pos_of_pos hk)
    (ladderCoefficient_pos n))
  convert mul_nonneg (sq_nonneg s) hbase' using 1
  unfold c d signedFunction
  ring

/-- At a left endpoint zero with both stated nonnegativity conditions the next mode vanishes. -/
private theorem signedFunction_succ_eq_zero_of_left_min (n : ℕ) {s a b : ℝ}
    (hab : a < b) (hua : signedFunction n s a = 0)
    (hu : ∀ t ∈ Ioc a b, 0 ≤ signedFunction n s t)
    (hva : 0 ≤ signedFunction (n + 1) s a) : signedFunction (n + 1) s a = 0 := by
  let u := signedFunction n s
  let v := signedFunction (n + 1) s
  have hua' : u a = 0 := hua
  have hmin : IsMinOn u (Icc a b) a := by
    intro t ht
    change u a ≤ u t
    rcases ht.1.eq_or_lt with rfl | hat
    · exact le_rfl
    · rw [hua']
      exact hu t ⟨hat, ht.2⟩
  have hcone : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hab.le ▸ Subset.rfl)
  have hd := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    (hasDerivAt_signedFunction n s a).hasDerivWithinAt.hasFDerivWithinAt hcone
  have hsign : 0 ≤ (a * u a - ladderCoefficient n * v a) * (b - a) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hd
  have hnonneg := nonneg_of_mul_nonneg_left hsign (sub_pos.mpr hab)
  rw [hua', mul_zero, zero_sub, neg_nonneg] at hnonneg
  exact le_antisymm (nonpos_of_mul_nonpos_right hnonneg (ladderCoefficient_pos n)) hva

/-- Existence of a positivity interval for the next mode starting at a zero. -/
private theorem signedFunction_succ_pos_interval (n : ℕ) {s b : ℝ} (hs : s ≠ 0) (hb : 0 < b)
    (hu : 0 < signedFunction n s b) (hv : 0 < signedFunction (n + 1) s b) :
    ∃ a : ℝ, a < b ∧ signedFunction (n + 1) s a = 0 ∧ 0 < signedFunction n s a ∧
      ∀ t ∈ Ioc a b, 0 < signedFunction n s t ∧ 0 < signedFunction (n + 1) s t := by
  let u := signedFunction n s
  let v := signedFunction (n + 1) s
  have huc := continuous_signedFunction n s
  have hvc := continuous_signedFunction (n + 1) s
  let roots := Icc 0 b ∩ ({t | u t = 0} ∪ {t | v t = 0})
  have hcomp : IsCompact roots := isCompact_Icc.inter_right
    ((isClosed_eq huc continuous_const).union (isClosed_eq hvc continuous_const))
  have hne : roots.Nonempty :=
    ⟨0, ⟨le_rfl, hb.le⟩, adjacent_signedFunction_origin n s⟩
  obtain ⟨a, ha, ham⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
  have haz : u a = 0 ∨ v a = 0 := ha.2
  have hab : a < b := lt_of_le_of_ne ha.1.2 fun he => by
    rcases haz with h | h
    · exact hu.ne' (he ▸ h)
    · exact hv.ne' (he ▸ h)
  have hpos (f : ℝ → ℝ) (hf : Continuous f) (hfb : 0 < f b)
      (hfroot : ∀ t ∈ Icc 0 b, f t = 0 → t ∈ roots) (t : ℝ) (ht : t ∈ Ioc a b) :
      0 < f t := by
    by_contra ht0
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht.2 hf.continuousOn
      (show 0 ∈ Icc (f t) (f b) from ⟨le_of_not_gt ht0, hfb.le⟩)
    have hza : z ≤ a := ham (hfroot z ⟨ha.1.1.trans (ht.1.le.trans hz.1), hz.2⟩ he)
    exact (ht.1.trans_le hz.1).not_ge hza
  have hup := hpos u huc hu (fun t ht hz => ⟨ht, Or.inl hz⟩)
  have hvp := hpos v hvc hv (fun t ht hz => ⟨ht, Or.inr hz⟩)
  have hac : a ∈ closure (Ioc a b) := by
    rw [closure_Ioc hab.ne]
    exact left_mem_Icc.mpr hab.le
  have hge (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ t ∈ Ioc a b, 0 < f t) : 0 ≤ f a :=
    closure_minimal (fun t ht => (hp t ht).le) (isClosed_le continuous_const hf) hac
  have hva : v a = 0 := by
    rcases haz with hua | hva
    · exact signedFunction_succ_eq_zero_of_left_min n hab hua
        (fun t ht => (hup t ht).le) (hge v hvc hvp)
    · exact hva
  have hua : 0 < u a := lt_of_le_of_ne (hge u huc hup) fun he =>
    adjacent_signedFunction_not_both_zero n a hs ⟨he.symm, hva⟩
  exact ⟨a, hab, hva, hua, fun t ht => ⟨hup t ht, hvp t ht⟩⟩

/-! On an interval of positivity for a pair of adjacent modes, freeze the coefficient at the
point where the modes agree. The resulting energy decreases across the interval. -/

/-- Quadratic form on adjacent modes with the cross coefficient frozen at m. -/
private def frozenEnergy (n : ℕ) (s m t : ℝ) : ℝ :=
  signedFunction n s t ^ 2 + signedFunction (n + 1) s t ^ 2 -
    (2 * m / ladderCoefficient n) * (signedFunction n s t * signedFunction (n + 1) s t)

/-- Derivative of the quadratic form for fixed m. -/
private theorem hasDerivAt_frozenEnergy (n : ℕ) (s m t : ℝ) :
    HasDerivAt (frozenEnergy n s m)
      (2 * (t - m) * (signedFunction n s t ^ 2 - signedFunction (n + 1) s t ^ 2)) t := by
  have hu := hasDerivAt_signedFunction n s t
  have hv := hasDerivAt_signedFunction_succ n s t
  have h := ((hu.pow 2).add (hv.pow 2)).sub
    ((hu.mul hv).const_mul (2 * m / ladderCoefficient n))
  refine h.congr_deriv ?_
  field_simp [(ladderCoefficient_pos n).ne']
  ring

/-- The frozen quadratic form decreases under the interval comparison hypotheses. -/
private theorem frozenEnergy_nonincreasing (n : ℕ) (s : ℝ) {a b m : ℝ}
    (hm : m ∈ Icc a b) (hbc : b < ladderCoefficient n)
    (hpos : ∀ t ∈ Icc a b, 0 < signedFunction n s t ∧ 0 < signedFunction (n + 1) s t)
    (heq : signedFunction (n + 1) s m = signedFunction n s m) :
    AntitoneOn (frozenEnergy n s m) (Icc a b) := by
  let u := signedFunction n s
  let v := signedFunction (n + 1) s
  have hw (t : ℝ) : HasDerivAt (fun t => v t - u t)
      ((ladderCoefficient n - t) * (u t + v t)) t := by
    refine ((hasDerivAt_signedFunction_succ n s t).sub
      (hasDerivAt_signedFunction n s t)).congr_deriv ?_
    unfold u v
    ring
  have hmono : MonotoneOn (fun t => v t - u t) (Icc a b) := by
    refine (strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t _ => (hw t).continuousAt.continuousWithinAt) fun t ht => ?_).monotoneOn
    rw [(hw t).deriv]
    have ht' : t ∈ Icc a b := interior_subset ht
    exact mul_pos (sub_pos.mpr (ht'.2.trans_lt hbc)) (add_pos (hpos t ht').1 (hpos t ht').2)
  have hdiff : Differentiable ℝ (frozenEnergy n s m) :=
    fun t => (hasDerivAt_frozenEnergy n s m t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    hdiff.continuous.continuousOn hdiff.differentiableOn fun t ht => ?_
  rw [(hasDerivAt_frozenEnergy n s m t).deriv]
  have ht' := interior_subset ht
  change 2 * (t - m) * (u t ^ 2 - v t ^ 2) ≤ 0
  rcases le_or_gt t m with h | h
  · have h' : v t ≤ u t := by
      have := hmono ht' hm h
      change v t - u t ≤ v m - u m at this
      linarith only [this, heq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_nonneg.mpr (pow_le_pow_left₀ (hpos t ht').2.le h' 2))
  · have h' : u t ≤ v t := by
      have := hmono hm ht' h.le
      change v m - u m ≤ v t - u t at this
      linarith only [this, heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr (pow_le_pow_left₀ (hpos t ht').1.le h' 2))

/-- Before a positive critical point the two modes attain the reciprocal ratio. -/
private theorem exists_reflected_ratio (n : ℕ) {s b : ℝ} (hs : s ≠ 0) (hb : 0 < b)
    (hb' : b < ladderCoefficient n) (hv : 0 < signedFunction (n + 1) s b)
    (hcrit : ladderCoefficient n * signedFunction n s b = b * signedFunction (n + 1) s b) :
    ∃ a : ℝ, a < b ∧ signedFunction (n + 1) s a = b / ladderCoefficient n * signedFunction n s a ∧
      ∀ t ∈ Icc a b, 0 < signedFunction n s t ∧ 0 < signedFunction (n + 1) s t := by
  let u := signedFunction n s
  let v := signedFunction (n + 1) s
  let c := ladderCoefficient n
  have hc : 0 < c := ladderCoefficient_pos n
  have hu : 0 < u b := by
    apply pos_of_mul_pos_right ?_ hc.le
    rw [hcrit]
    positivity
  have huv : u b < v b := by
    apply lt_of_mul_lt_mul_left ?_ hc.le
    rw [hcrit]
    exact mul_lt_mul_of_pos_right hb' hv
  obtain ⟨a, hab, hva, hua, hp⟩ := signedFunction_succ_pos_interval n hs hb hu hv
  let F (t : ℝ) := c * v t - b * u t
  have hF : Continuous F :=
    ((continuous_signedFunction (n + 1) s).const_mul c).sub
      ((continuous_signedFunction n s).const_mul b)
  have hFa : F a < 0 := by
    unfold F v u
    rw [hva, mul_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hb hua)
  have hFb : 0 < F b := by
    apply sub_pos.mpr
    exact (mul_lt_mul_of_pos_left huv hb).trans (mul_lt_mul_of_pos_right hb' hv)
  obtain ⟨l, hl, hFl⟩ := intermediate_value_Icc hab.le hF.continuousOn ⟨hFa.le, hFb.le⟩
  have hal : a < l := lt_of_le_of_ne hl.1 (fun e => hFa.ne (e ▸ hFl))
  have hlb : l < b := lt_of_le_of_ne hl.2 (fun e => hFb.ne' (e ▸ hFl))
  refine ⟨l, hlb, ?_, fun t ht => hp t ⟨hal.trans_le ht.1, ht.2⟩⟩
  have he : c * v l = b * u l := sub_eq_zero.mp hFl
  change v l = b / c * u l
  rw [div_mul_eq_mul_div, eq_div_iff hc.ne', mul_comm (v l) c, he]

-- At reciprocal ratios the frozen energy has the same factor relative to the larger mode.
/-- A critical value of the next mode is bounded by a value of its predecessor. -/
private theorem exists_le_signedFunction_of_critical (n : ℕ) {s b : ℝ} (hs : s ≠ 0)
    (hb : 0 < b) (hv : 0 < signedFunction (n + 1) s b)
    (hcrit : ladderCoefficient n * signedFunction n s b = b * signedFunction (n + 1) s b) :
    ∃ a : ℝ, signedFunction (n + 1) s b ≤ signedFunction n s a := by
  let u := signedFunction n s
  let v := signedFunction (n + 1) s
  let c := ladderCoefficient n
  have hc : 0 < c := ladderCoefficient_pos n
  have hrec := signedFunction_recurrence n s b
  have hW : c * (v b ^ 2 - u b ^ 2) =
      c * v b ^ 2 - ladderCoefficient (n + 1) * u b * signedFunction (n + 2) s b := by
    unfold u v c
    linear_combination signedFunction n s b * hrec - 2 * signedFunction n s b * hcrit
  have hsq := sub_nonneg.mp (nonneg_of_mul_nonneg_right (hW ▸ signed_turan n s b) hc)
  have huv : u b ≤ v b := le_of_sq_le_sq hsq hv.le
  rcases huv.eq_or_lt with he | huv'
  · exact ⟨b, he.ge⟩
  have hbc : b < c := by
    have := mul_lt_mul_of_pos_left huv' hc
    rw [hcrit] at this
    exact lt_of_mul_lt_mul_right this hv.le
  obtain ⟨a, hab, ha, hp⟩ := exists_reflected_ratio n hs hb hbc hv hcrit
  have ha' : v a < u a := by
    change v a = b / c * u a at ha
    rw [ha]
    exact mul_lt_of_lt_one_left (hp a (left_mem_Icc.mpr hab.le)).1 ((div_lt_one hc).mpr hbc)
  have hcont : Continuous (fun t => v t - u t) :=
    (continuous_signedFunction (n + 1) s).sub (continuous_signedFunction n s)
  obtain ⟨m, hm, hmeq⟩ := intermediate_value_Icc hab.le hcont.continuousOn
    (show 0 ∈ Icc (v a - u a) (v b - u b) from ⟨sub_nonpos.mpr ha'.le, sub_nonneg.mpr huv⟩)
  have hE := frozenEnergy_nonincreasing n s hm hbc hp (sub_eq_zero.mp hmeq)
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  let q := b / c
  have hb' : u b = q * v b := by
    unfold q
    rw [div_mul_eq_mul_div, eq_div_iff hc.ne', mul_comm (u b) c, hcrit]
  have hEa : frozenEnergy n s m a = (1 + q ^ 2 - 2 * m / c * q) * u a ^ 2 := by
    change u a ^ 2 + v a ^ 2 - _ * (u a * v a) = _
    rw [show v a = q * u a from ha]
    ring
  have hEb : frozenEnergy n s m b = (1 + q ^ 2 - 2 * m / c * q) * v b ^ 2 := by
    change u b ^ 2 + v b ^ 2 - _ * (u b * v b) = _
    rw [hb']
    ring
  rw [hEa, hEb] at hE
  have hcoef : 0 < 1 + q ^ 2 - 2 * m / c * q := by
    have hm' : 0 < 1 - m / c := sub_pos.mpr ((div_lt_one hc).mpr (hm.2.trans_lt hbc))
    have hq : 0 < q := div_pos hb hc
    rw [show 1 + q ^ 2 - 2 * m / c * q = (1 - q) ^ 2 + 2 * q * (1 - m / c) by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos two_pos hq) hm')
  exact ⟨a, le_of_sq_le_sq (le_of_mul_le_mul_left hE hcoef)
    (hp a (left_mem_Icc.mpr hab.le)).1.le⟩

/-- The absolute value of a Hermite function is even. -/
private theorem abs_hermiteFunction_neg (n : ℕ) (x : ℝ) :
    |hermiteFunction n (-x)| = |hermiteFunction n x| := by
  rw [TauCeti.hermiteFunction_neg, abs_mul, abs_pow]
  simp

/-- The absolute value of a Hermite function attains its maximum. -/
private theorem exists_abs_hermiteFunction_max {n : ℕ} {x : ℝ} (hx : 0 < |hermiteFunction n x|) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, |hermiteFunction n t| ≤ |hermiteFunction n b| := by
  let F (t : ℝ) := |hermiteFunction n t|
  have h : Tendsto (hermiteFunction n) (cocompact ℝ) (𝓝 0) := by
    rw [← funext (TauCeti.hermiteSchwartzMap_apply n)]
    exact (TauCeti.hermiteSchwartzMap n).tendsto_cocompact
  have hF : Tendsto F (cocompact ℝ) (𝓝 0) := by
    simpa only [abs_zero] using h.abs
  have hK := hF.isCompact_insert_range_of_cocompact (TauCeti.continuous_hermiteFunction n).abs
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have hyv : 0 < y := hx.trans_le (hmax (mem_insert_of_mem _ (mem_range_self x)))
  rcases mem_insert_iff.mp hy with rfl | ⟨b, rfl⟩
  · exact (lt_irrefl _ hyv).elim
  have he : F |b| = F b := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_neg hb]
      exact abs_hermiteFunction_neg n b
  refine ⟨|b|, abs_nonneg _, fun t => ?_⟩
  change F t ≤ F |b|
  rw [he]
  exact hmax (mem_insert_of_mem _ (mem_range_self t))

/-- The ground state at zero bounds all normalized Hermite functions. -/
private theorem abs_hermiteFunction_le_originValue (n : ℕ) (x : ℝ) :
    |hermiteFunction n x| ≤ originValue := by
  induction n generalizing x with
  | zero =>
    rw [TauCeti.hermiteFunction_zero, abs_of_pos
      (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))), originValue]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x]))
      (Real.sqrt_nonneg _)
  | succ n ih =>
    by_contra! h
    obtain ⟨b, hb, hbmax⟩ := exists_abs_hermiteFunction_max (originValue_pos.trans h)
    have hlarge := h.trans_le (hbmax x)
    rcases hb.eq_or_lt with rfl | hb
    · exact hlarge.not_ge (abs_hermiteFunction_origin_le _)
    obtain ⟨s, hs, hsEq⟩ : ∃ s : ℝ, |s| = 1 ∧ s * hermiteFunction (n + 1) b =
        |hermiteFunction (n + 1) b| := by
      rcases le_or_gt 0 (hermiteFunction (n + 1) b) with hpos | hneg
      · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg hpos]⟩
      · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_neg hneg]⟩
    let u := signedFunction n s
    let v := signedFunction (n + 1) s
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hsign (t : ℝ) : |s * t| = |t| := by rw [abs_mul, hs, one_mul]
    have hvmax : IsMaxOn v univ b := by
      intro t _
      change v t ≤ v b
      calc
        v t ≤ |v t| := le_abs_self _
        _ = |hermiteFunction (n + 1) t| := hsign _
        _ ≤ |hermiteFunction (n + 1) b| := hbmax t
        _ = v b := hsEq.symm
    have hderiv := (hvmax.isLocalMax univ_mem).deriv_eq_zero
    rw [(hasDerivAt_signedFunction_succ n s b).deriv] at hderiv
    have hv : 0 < signedFunction (n + 1) s b := by
      unfold signedFunction
      rw [hsEq]
      exact originValue_pos.trans hlarge
    obtain ⟨a, ha⟩ := exists_le_signedFunction_of_critical n hs0 hb hv (sub_eq_zero.mp hderiv)
    apply hlarge.not_ge
    calc
      |hermiteFunction (n + 1) b| = v b := hsEq.symm
      _ ≤ u a := ha
      _ ≤ |u a| := le_abs_self _
      _ = |hermiteFunction n a| := hsign _
      _ ≤ originValue := ih a

/-- Uniform Gaussian-weighted bound for Hermite polynomials. -/
private theorem bound (n : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) * |aeval x (hermitePolynomialH n)| ≤
        Real.sqrt (2 ^ n * n.factorial) := by
  have he := congrArg abs (weighted_aeval_eq n x)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (normalization_pos n)] at he
  rw [he]
  have hn := mul_nonneg (Real.sqrt_nonneg (Real.sqrt Real.pi)) (normalization_pos n).le
  calc
    _ ≤ (Real.sqrt (Real.sqrt Real.pi) * normalization n) * originValue :=
      mul_le_mul_of_nonneg_left (abs_hermiteFunction_le_originValue n x) hn
    _ = _ := by
      rw [originValue, mul_comm (Real.sqrt (Real.sqrt Real.pi)) (normalization n), mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne', mul_one]
      rfl

end HermiteExtrema

/-- Cramér-type bound for Hermite functions on `ℝ` (DLMF 18.14.9): `Real.exp (-(x ^ 2) / 2) * |aeval
x (hermitePolynomialH n)| ≤ Real.sqrt (2 ^ n * n.factorial)`. -/
@[dlmf 18.14.E9]
theorem hermitePolynomialH_bound (n : ℕ) (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) * |aeval x (hermitePolynomialH n)| ≤
        Real.sqrt (2 ^ n * n.factorial) := by
  exact HermiteExtrema.bound n x

end DLMF.OrthogonalPolynomials
