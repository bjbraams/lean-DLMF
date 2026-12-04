/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Algebra.Polynomial.DerivativeResolvent
public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMFMathlib.Analysis.Complex.PowerTaylorBounds
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Growing-index converging factors for Tricomi U

Olver, *Asymptotics and Special Functions*, Chapter 14, §5,
pp. 531–536. The exact remainder quotient, beta-Taylor
integral, differential equation, polynomial coefficient algorithm and actual uniform
expansion are separate statements. Nonnegative integral b has an exact finite sum
and is excluded from a quotient whose omitted term vanishes.
-/

public noncomputable section
open Complex Polynomial MeasureTheory Set Filter DLMF.Hypergeometric
open scoped Topology
namespace DLMF.Confluent.TricomiConvergingFactor

/-- The omitted term in U(a,a+b+1,z). Olver, Chapter 14, §5. -/
@[expose]
def omittedTerm (a b z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * pochhammer a n * pochhammer (-b) n / (n.factorial * z ^ (a + n))

/-- The exact remainder divided by its first omitted term. Olver §5.
Application theorems impose a>0 and exclude nonnegative integral b. -/
@[expose]
def value (a b : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (kummerU a (a + b + 1) z - ∑ s ∈ Finset.range n, omittedTerm a b z s) /
    omittedTerm a b z n

/-- The coefficient of n^(-1) in the shifted differential equation.
Olver, Chapter 14, §5, pp. 531–536. -/
@[expose]
def firstPerturbation (a b q : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C 2 * X * p.derivative.derivative +
    (C (b - a + 1) - C (2 + 2 * q) * X) * p.derivative + (C (a - b) + C q * X) * p

/-- The coefficient of n^(-2) in the shifted differential equation. Olver §5. -/
@[expose]
def secondPerturbation (a b q : ℂ) (p : ℂ[X]) : ℂ[X] :=
  X ^ 2 * p.derivative.derivative +
    (C (b - a + 1) * X - C q * X ^ 2) * p.derivative - C (a * b) * p

/-- The effective polynomial coefficient algorithm obtained from the exact ODE.
Olver, Chapter 14, §5. Its leading operator is (1-D)(1+q-D). -/
@[expose]
def coefficient (a b q : ℂ) (n : ℕ) : ℂ[X] :=
  if n = 0 then C (q / (1 + q)) else
    derivativeResolvent 1 (derivativeResolvent (1 + q)
      ((if n = 1 then C q * X else -secondPerturbation a b q (coefficient a b q (n - 2))) -
        firstPerturbation a b q (coefficient a b q (n - 1))))
termination_by n

/-- The defining omitted term. -/
theorem omittedTerm_def (a b z : ℂ) (n : ℕ) : omittedTerm a b z n =
    (-1 : ℂ) ^ n * pochhammer a n * pochhammer (-b) n / (n.factorial * z ^ (a + n)) := rfl

/-- The defining exact remainder quotient. -/
theorem value_def (a b : ℂ) (n : ℕ) (z : ℂ) : value a b n z =
    (kummerU a (a + b + 1) z - ∑ s ∈ Finset.range n, omittedTerm a b z s) /
      omittedTerm a b z n := rfl

/-- The first perturbing polynomial operator. -/
theorem firstPerturbation_def (a b q : ℂ) (p : ℂ[X]) : firstPerturbation a b q p =
    C 2 * X * p.derivative.derivative +
      (C (b - a + 1) - C (2 + 2 * q) * X) * p.derivative +
        (C (a - b) + C q * X) * p := rfl

/-- The second perturbing polynomial operator. -/
theorem secondPerturbation_def (a b q : ℂ) (p : ℂ[X]) : secondPerturbation a b q p =
    X ^ 2 * p.derivative.derivative +
      (C (b - a + 1) * X - C q * X ^ 2) * p.derivative - C (a * b) * p := rfl

/-- The zero-th coefficient is the constant q/(1+q). -/
theorem coefficient_zero (a b q : ℂ) : coefficient a b q 0 = C (q / (1 + q)) := by
  rw [coefficient, ite_eq_left rfl]

/-- Every later polynomial is computed by finite differential resolvents. -/
theorem coefficient_succ (a b q : ℂ) (n : ℕ) : coefficient a b q (n + 1) =
    derivativeResolvent 1 (derivativeResolvent (1 + q)
      ((if n + 1 = 1 then C q * X else
        -secondPerturbation a b q (coefficient a b q (n + 1 - 2))) -
          firstPerturbation a b q (coefficient a b q n))) := by
  rw [coefficient, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]

/-- Taylor's formula on the unit interval for the binomial in the Laplace kernel. -/
private theorem binomial_eq_taylor_integral (b : ℂ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (1 + (t : ℂ)) ^ b -
        (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * pochhammer (-b) k /
          k.factorial * (t : ℂ) ^ k) =
      ((-1 : ℂ) ^ (m + 1) * pochhammer (-b) (m + 1) / m.factorial) * (t : ℂ) ^ (m + 1) *
        ∫ v in (0 : ℝ)..1, (1 - (v : ℂ)) ^ m * (1 + (t : ℂ) * v) ^ (b - (m + 1 : ℕ)) := by
  let F : ℝ → ℂ := fun v => (1 - (-(t : ℂ)) * (v : ℂ)) ^ (-(-b))
  have hcut : ∀ v ∈ Icc (0 : ℝ) 1, 1 - (-(t : ℂ)) * (v : ℂ) ∈ slitPlane := by
    intro v hv
    apply Or.inl
    have hv0 : 0 ≤ v := hv.1
    change 0 < (1 - (-(t : ℂ)) * (v : ℂ)).re
    rw [← ofReal_neg, ← ofReal_mul, ← ofReal_one, ← ofReal_sub, ofReal_re]
    linarith [mul_nonneg ht.le hv0]
  have hF (v) (hv : v ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (m + 1 : ℕ) F v := by
    have hc : AnalyticAt ℂ (fun u : ℂ => (1 - (-(t : ℂ)) * u) ^ (-(-b))) (v : ℂ) :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
        (hcut v hv)
    exact ((hc.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt v)).contDiffAt
  have hTaylor := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := m) (f := F)
    (by rw [uIcc_of_le zero_le_one]; exact fun v hv => (hF v hv).contDiffWithinAt)
  rw [uIcc_of_le zero_le_one] at hTaylor
  have hpoly : taylorWithinEval F m (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * pochhammer (-b) k /
        k.factorial * (t : ℂ) ^ k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.iteratedDerivWithin_one_sub_mul_cpow (-b) (-(t : ℂ)) k
      (uniqueDiffOn_Icc zero_lt_one) hcut (by simp)]
    simp only [ofReal_zero, mul_zero, sub_zero, one_cpow, mul_one, one_pow, Complex.real_smul,
      ofReal_inv, ofReal_natCast, neg_pow (t : ℂ) k]
    ring
  have hFone : F 1 = (1 + (t : ℂ)) ^ b := by simp [F]
  rw [hFone, hpoly] at hTaylor
  rw [← intervalIntegral.integral_const_mul]
  refine hTaylor.trans (intervalIntegral.integral_congr fun v hv => ?_)
  rw [uIcc_of_le zero_le_one] at hv
  rw [Complex.iteratedDerivWithin_one_sub_mul_cpow (-b) (-(t : ℂ)) (m + 1)
    (uniqueDiffOn_Icc zero_lt_one) hcut hv]
  simp only [Complex.real_smul, ofReal_div, ofReal_pow, ofReal_sub, ofReal_one,
    ofReal_natCast, neg_pow (t : ℂ) (m + 1), neg_neg, neg_mul, sub_neg_eq_add]
  ring

/-- The exact beta-Taylor remainder integral, initially in the right half-plane.
Olver, Chapter 14, §5, pp. 531–536. -/
theorem value_eq_beta_remainder_integral {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ (k : ℂ)) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.re) :
    value a b n z = (n : ℂ) * z ^ ((a : ℂ) + n) / Gamma ((a : ℂ) + n) *
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (t : ℂ) ^ ((a : ℂ) + n - 1) *
        ∫ v in (0 : ℝ)..1,
          (1 - (v : ℂ)) ^ (n - 1) * (1 + (t : ℂ) * v) ^ (b - n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one]
  let K (k : ℕ) (t : ℝ) := exp (-z * t) * (t : ℂ) ^ ((a : ℂ) + k - 1)
  let c (k : ℕ) := (-1 : ℂ) ^ k * pochhammer (-b) k / k.factorial
  let C := (-1 : ℂ) ^ (m + 1) * pochhammer (-b) (m + 1) / m.factorial
  let R (t : ℝ) := ∫ v in (0 : ℝ)..1,
    (1 - (v : ℂ)) ^ m * (1 + (t : ℂ) * v) ^ (b - (m + 1 : ℕ))
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have haz (k : ℕ) : 0 < ((a : ℂ) + k).re := by
    simp only [add_re, ofReal_re, natCast_re]
    positivity
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have hK (k : ℕ) : IntegrableOn (K k) (Ioi (0 : ℝ)) := by
    simpa only [K, neg_mul, mul_comm (exp _)] using
      Complex.integrableOn_cpow_mul_exp_neg_mul (haz k) hz
  have hterm (k : ℕ) : (1 / Gamma (a : ℂ)) * (∫ t in Ioi (0 : ℝ), c k * K k t) =
      omittedTerm a b z k := by
    have hmoment : (∫ t in Ioi (0 : ℝ), K k t) = Gamma ((a : ℂ) + k) * z ^ (-((a : ℂ) + k)) := by
      simpa only [K, neg_mul, mul_comm (exp _)] using integral_cpow_mul_cexp_neg_mul_Ioi (haz k) hz
    rw [integral_const_mul, hmoment, Gamma_add_nat_eq_pochhammer_mul_Gamma ha' k,
      cpow_neg, omittedTerm_def]
    have hG := Complex.Gamma_ne_zero_of_re_pos ha'
    simp only [c, div_eq_mul_inv, mul_inv]
    calc
      _ = ((Gamma (a : ℂ))⁻¹ * Gamma (a : ℂ)) *
          ((-1 : ℂ) ^ k * pochhammer (a : ℂ) k * pochhammer (-b) k *
            (k.factorial : ℂ)⁻¹ * (z ^ ((a : ℂ) + k))⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hG, one_mul]; ring
  have hsum : (1 / Gamma (a : ℂ)) *
      (∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (m + 1), c k * K k t) =
        ∑ k ∈ Finset.range (m + 1), omittedTerm a b z k := by
    rw [integral_finsetSum _ (fun k _ => (hK k).const_mul (c k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have hpower (k : ℕ) {t : ℝ} (ht : 0 < t) : K 0 t * (t : ℂ) ^ k = K k t := by
    dsimp only [K]
    rw [mul_assoc, ← Complex.cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
    congr 2
    push_cast
    ring
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      K 0 t * (1 + (t : ℂ)) ^ b - (∑ k ∈ Finset.range (m + 1), c k * K k t) =
        C * (K (m + 1) t * R t) := by
    have h := binomial_eq_taylor_integral b ht m
    change (1 + (t : ℂ)) ^ b - (∑ k ∈ Finset.range (m + 1), c k * (t : ℂ) ^ k) =
      C * (t : ℂ) ^ (m + 1) * R t at h
    have hsumt : (∑ k ∈ Finset.range (m + 1), c k * K k t) =
        K 0 t * (∑ k ∈ Finset.range (m + 1), c k * (t : ℂ) ^ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← hpower k ht]; ring
    rw [hsumt, ← mul_sub, h, ← hpower (m + 1) ht]
    ring
  have hfull : IntegrableOn (fun t => K 0 t * (1 + (t : ℂ)) ^ b) (Ioi (0 : ℝ)) := by
    simpa only [K, Nat.cast_zero, add_zero, show (a : ℂ) + b + 1 - a - 1 = b by ring] using
      kummerU_laplace_integrable (b := (a : ℂ) + b + 1) ha' hz
  have hpoly : IntegrableOn (fun t => ∑ k ∈ Finset.range (m + 1), c k * K k t)
      (Ioi (0 : ℝ)) := integrable_finsetSum _ fun k _ => (hK k).const_mul (c k)
  have hrem : kummerU a ((a : ℂ) + b + 1) z -
      (∑ k ∈ Finset.range (m + 1), omittedTerm a b z k) =
        (1 / Gamma (a : ℂ) * C) * (∫ t in Ioi (0 : ℝ), K (m + 1) t * R t) := by
    rw [kummerU_laplace ha' hz, ← hsum,
      show (a : ℂ) + b + 1 - a - 1 = b by ring]
    have hK0 (t : ℝ) : K 0 t = exp (-z * t) * (t : ℂ) ^ ((a : ℂ) - 1) := by simp [K]
    simp only [← mul_sub, ← hK0]
    rw [← integral_sub hfull hpoly, setIntegral_congr_fun measurableSet_Ioi hpoint,
      integral_const_mul, mul_assoc]
  have hcoef : (1 / Gamma (a : ℂ) * C) / omittedTerm a b z (m + 1) =
      (m.succ : ℂ) * z ^ ((a : ℂ) + m.succ) / Gamma ((a : ℂ) + m.succ) := by
    have hA := pochhammer_ne_zero_of_re_pos ha' (m + 1)
    have hB := pochhammer_ne_zero_of_not_neg_nat (a := -b)
      (fun k h => hb k (neg_injective h)) (m + 1)
    have hZ : z ^ ((a : ℂ) + m.succ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hM : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hS : (m.succ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.succ.factorial_ne_zero
    have hG := Complex.Gamma_ne_zero_of_re_pos ha'
    rw [omittedTerm_def, Gamma_add_nat_eq_pochhammer_mul_Gamma ha' m.succ]
    dsimp only [C]
    field_simp [hA, hB, hZ, hM, hS, hG]
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring
  change value a b (m + 1) z = (m.succ : ℂ) * z ^ ((a : ℂ) + m.succ) /
    Gamma ((a : ℂ) + m.succ) * (∫ t in Ioi (0 : ℝ), K (m + 1) t * R t)
  rw [value_def, hrem, mul_div_right_comm, hcoef]

/-- Logarithmic derivative of the omitted monomial. -/
private theorem hasDerivAt_omittedTerm (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (omittedTerm a b · n) (-(a + n) * omittedTerm a b z n / z) z := by
  let c : ℂ := (-1 : ℂ) ^ n * pochhammer a n * pochhammer (-b) n / n.factorial
  have he : (omittedTerm a b · n) = fun w => c * w ^ (-(a + n)) := by
    funext w
    simp only [omittedTerm_def, c, cpow_neg, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [he]
  have hd : HasDerivAt (fun w => c * w ^ (-(a + n)))
      (c * (-(a + n) * z ^ (-(a + n) - 1))) z := by
    simpa only [id, mul_one] using
      (((hasDerivAt_id z).cpow_const (c := -(a + n)) hz).const_mul c)
  rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one] at hd
  rw [congrFun he z]
  convert hd using 1
  ring

/-- Omitted terms are holomorphic off the cut. -/
private theorem analyticAt_omittedTerm (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (omittedTerm a b · n) z :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitPlane).2
    (fun _ hw => (hasDerivAt_omittedTerm a b n hw).differentiableAt.differentiableWithinAt) z hz

/-- Second derivative of the omitted monomial. -/
private theorem iteratedDeriv_two_omittedTerm (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv 2 (omittedTerm a b · n) z =
      (a + n) * (a + n + 1) * omittedTerm a b z n / z ^ 2 := by
  have heq : deriv (omittedTerm a b · n) =ᶠ[𝓝 z]
      fun w => -(a + n) * omittedTerm a b w n / w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_omittedTerm a b n hw).deriv
  have hd := ((hasDerivAt_omittedTerm a b n hz).const_mul (-(a + n))).div
    (hasDerivAt_id z) (slitPlane_ne_zero hz)
  have hd' : HasDerivAt (fun w => -(a + n) * omittedTerm a b w n / w)
      ((-(a + n) * (-(a + n) * omittedTerm a b z n / z) * z -
        -(a + n) * omittedTerm a b z n) / z ^ 2) z := by
    convert hd using 1 <;> first | rfl | simp only [id, mul_one]
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hd'.deriv]
  field_simp [slitPlane_ne_zero hz]
  ring

/-- The factor between consecutive omitted terms, written without dividing by the terms. -/
private theorem mul_omittedTerm_succ (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1 : ℂ) * omittedTerm a b z (n + 1) =
      (a + n) * (b - n) * omittedTerm a b z n / z := by
  simp only [omittedTerm_def, pow_succ (-1 : ℂ), pochhammer_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← add_assoc,
    cpow_add _ 1 hz, cpow_one]
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hz, hn, hf, cpow_ne_zero_iff.mpr (Or.inl hz)]
  ring

/-- Kummer's differential operator maps consecutive terms to a telescoping difference. -/
private theorem omittedTerm_kummer_operator (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * iteratedDeriv 2 (omittedTerm a b · n) z +
        (a + b + 1 - z) * deriv (omittedTerm a b · n) z - a * omittedTerm a b z n =
      n * omittedTerm a b z n - (n + 1 : ℂ) * omittedTerm a b z (n + 1) := by
  rw [iteratedDeriv_two_omittedTerm a b n hz, (hasDerivAt_omittedTerm a b n hz).deriv,
    mul_omittedTerm_succ a b n (slitPlane_ne_zero hz)]
  field_simp [slitPlane_ne_zero hz]
  ring

/-- The partial sum leaves just the first omitted term under Kummer's operator. -/
private theorem partial_sum_kummer_operator (a b : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * iteratedDeriv 2 (fun w => ∑ s ∈ Finset.range n, omittedTerm a b w s) z +
        (a + b + 1 - z) * deriv (fun w => ∑ s ∈ Finset.range n, omittedTerm a b w s) z -
        a * (∑ s ∈ Finset.range n, omittedTerm a b z s) =
      -(n : ℂ) * omittedTerm a b z n := by
  rw [iteratedDeriv_fun_sum (fun s _ => (analyticAt_omittedTerm a b s hz).contDiffAt),
    ← iteratedDeriv_one,
    iteratedDeriv_fun_sum (fun s _ => (analyticAt_omittedTerm a b s hz).contDiffAt)]
  simp only [iteratedDeriv_one, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    omittedTerm_kummer_operator a b _ hz]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

/-- The omitted term is nonzero for positive first parameter and nonterminating series. -/
private theorem omittedTerm_ne_zero {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ (k : ℂ)) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    omittedTerm (a : ℂ) b z n ≠ 0 := by
  have hab : ∀ k : ℕ, (a : ℂ) ≠ -(k : ℂ) := by
    intro k he
    have := congrArg Complex.re he
    simp only [ofReal_re, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnb : ∀ k : ℕ, -b ≠ -(k : ℂ) := fun k h => hb k (neg_injective h)
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pochhammer_ne_zero_of_not_neg_nat hab n)) (pochhammer_ne_zero_of_not_neg_nat hnb n))
    (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (cpow_ne_zero_iff.mpr (Or.inl hz)))

/-- The exact converging-factor second-order equation. Olver, Chapter 14, §5. -/
theorem value_differential_equation {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ (k : ℂ)) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * iteratedDeriv 2 (value a b n) z +
      z * (b - a - 2 * n + 1 - z) * deriv (value a b n) z +
        (((n : ℂ) + a) * (n - b) + n * z) * value a b n z = n * z := by
  let U := kummerU (a : ℂ) ((a : ℂ) + b + 1)
  let P := fun w : ℂ => ∑ s ∈ Finset.range n, omittedTerm a b w s
  let T := fun w : ℂ => omittedTerm a b w n
  let V := value (a : ℂ) b n
  have hz0 := slitPlane_ne_zero hz
  have hU : AnalyticAt ℂ U z :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_slitPlane).2
      (fun _ hw => (hasDerivAt_kummerU _ _ hw).differentiableAt.differentiableWithinAt) z hz
  have hP : AnalyticAt ℂ P z := by
    convert Finset.analyticAt_sum (Finset.range n)
      (fun s _ => analyticAt_omittedTerm a b s hz) using 1
    funext w
    exact (Finset.sum_apply w (Finset.range n) (fun s : ℕ => fun x : ℂ => omittedTerm a b x s)).symm
  have hT : AnalyticAt ℂ T z := analyticAt_omittedTerm a b n hz
  have hT0 : T z ≠ 0 := omittedTerm_ne_zero ha hb n hz0
  have hV : AnalyticAt ℂ V z := (hU.sub hP).div hT hT0
  have heq : (fun w => T w * V w) =ᶠ[𝓝 z] fun w => U w - P w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact mul_div_cancel₀ _ (omittedTerm_ne_zero ha hb n (slitPlane_ne_zero hw))
  have hode : z * iteratedDeriv 2 U z + ((a : ℂ) + b + 1 - z) * deriv U z - a * U z = 0 := by
    dsimp only [U]
    have hpoch : pochhammer (a : ℂ) 2 = a * ((a : ℂ) + 1) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, pochhammer_succ, pochhammer_one, Nat.cast_one]
    rw [iteratedDeriv_kummerU _ _ _ hz, deriv_kummerU _ _ hz, hpoch]
    norm_num
    linear_combination (a : ℂ) * kummerU_ode_contiguous a ((a : ℂ) + b + 1) z hz0
  have hbase := partial_sum_kummer_operator a b n hz
  have hn : z * (iteratedDeriv 2 (fun w => T w * V w) z) +
      ((a : ℂ) + b + 1 - z) * deriv (fun w => T w * V w) z - a * (T z * V z) = n * T z := by
    rw [heq.iteratedDeriv_eq 2, heq.deriv_eq, heq.eq_of_nhds]
    simp only [iteratedDeriv_fun_sub hU.contDiffAt hP.contDiffAt,
      deriv_fun_sub hU.differentiableAt hP.differentiableAt]
    exact sub_eq_iff_eq_add'.mpr (by linear_combination hode - hbase)
  have hders : deriv T z = -((a : ℂ) + n) * T z / z :=
    (hasDerivAt_omittedTerm a b n hz).deriv
  have hder₂ : iteratedDeriv 2 T z = ((a : ℂ) + n) * ((a : ℂ) + n + 1) * T z / z ^ 2 :=
    iteratedDeriv_two_omittedTerm a b n hz
  rw [iteratedDeriv_fun_mul hT.contDiffAt hV.contDiffAt, deriv_fun_mul hT.differentiableAt
    hV.differentiableAt] at hn
  norm_num [Finset.sum_range_succ, iteratedDeriv_one] at hn
  rw [hders, hder₂] at hn
  field_simp [hz0] at hn
  -- Use the normalized unknown in the conjugated equation.
  change z ^ 2 * iteratedDeriv 2 V z + z * (b - a - 2 * n + 1 - z) * deriv V z +
    (((n : ℂ) + a) * (n - b) + n * z) * V z = n * z
  linear_combination hn

/-- The first two source polynomials, valid for arbitrary a,b and q≠-1.
Olver, Chapter 14, §5, pp. 531–536. -/
theorem first_coefficients (a b : ℂ) {q : ℂ} (hq : 1 + q ≠ 0) :
    coefficient a b q 0 = C (1 - (1 + q)⁻¹) ∧
      coefficient a b q 1 = C ((1 + q)⁻¹ * (1 - (1 + q)⁻¹)) *
        (X + C (b - a + 1 + (1 + q)⁻¹)) := by
  let v : ℂ := (1 + q)⁻¹
  let u : ℂ := 1 - v
  have hqv : q * v = u := by dsimp [u, v]; field_simp; ring
  have hzero : coefficient a b q 0 = C u := by
    rw [coefficient_zero, div_eq_mul_inv, hqv]
  refine ⟨hzero, ?_⟩
  rw [show (1 : ℕ) = 0 + 1 by rfl, coefficient_succ, ite_eq_left rfl, hzero]
  let R : ℂ[X] := C (v * u) * (X + C (b - a + 1 + v))
  change _ = R
  have h1 : (1 + q) * (v * u) = u := by
    rw [← mul_assoc, show (1 + q) * v = 1 from mul_inv_cancel₀ hq, one_mul]
  have h2 : q - q * u = u := by dsimp [u] at hqv ⊢; linear_combination hqv
  have h3 : u * (b - a + v) - v * u = (b - a) * u := by ring
  have hR : derivative R = C (v * u) := by simp [R, derivative_mul]
  have hOuter : C 1 * R - derivative R = C (v * u) * (X + C (b - a + v)) := by
    rw [hR, C_1, one_mul]
    dsimp [R]
    rw [show C (v * u) * (X + C (b - a + 1 + v)) - C (v * u) =
      C (v * u) * (X + (C (b - a + 1 + v) - 1)) by ring, ← C_1, ← C_sub]
    congr 3
    ring
  have hSource : C q * X - firstPerturbation a b q (C u) =
      C u * X + C ((b - a) * u) := by
    calc
      _ = C (q - q * u) * X + C ((b - a) * u) := by
        simp only [firstPerturbation, derivative_C, derivative_zero, mul_zero, zero_add,
          C_sub, C_mul]
        ring
      _ = _ := by rw [h2]
  have hInner : C (1 + q) * (C (v * u) * (X + C (b - a + v))) -
      derivative (C (v * u) * (X + C (b - a + v))) =
        C q * X - firstPerturbation a b q (C u) := by
    rw [hSource]
    simp only [derivative_mul, derivative_X, derivative_add, derivative_C, add_zero, zero_mul,
      zero_add, mul_one]
    rw [← mul_assoc, ← C_mul, h1, mul_add, ← C_mul, add_sub_assoc, ← C_sub, h3]
  rw [← (mul_sub_derivative_eq_iff hq _ _).mp hInner]
  exact ((mul_sub_derivative_eq_iff one_ne_zero _ _).mp hOuter).symm

/-- The full uniform growing-index expansion. Olver, Chapter 14, §5,
pp. 531–536. Complex b is allowed away from termination. -/
theorem exists_uniform_growing_index_remainder_le {a : ℝ} (ha : 0 < a) {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ (k : ℂ)) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ ζ : ℂ, ‖ζ‖ ≤ A → ∀ θ ∈ Icc (-Real.pi + δ) (Real.pi - δ),
        ‖value a b n (((n : ℂ) + ζ) * exp (I * θ)) -
          ∑ s ∈ Finset.range N, (coefficient a b (exp (I * θ)) s).eval ζ / (n : ℂ) ^ s‖ ≤
            M / (n : ℝ) ^ N := by
  sorry

end DLMF.Confluent.TricomiConvergingFactor
