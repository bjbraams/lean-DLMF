/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Polynomials.Basic
import DLMF.Lame.Polynomials.DifferentialEquation.PolynomialOperator
import DLMF.JacobiElliptic.QuarterPeriodShifts
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.SpecialValues.SpecialDerivatives
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.PeriodsPolesZeros
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMFMathlib.Analysis.Complex.StarPrimitive
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lamé functions: second solutions (DLMF §29.17(i))

If Lamé's equation 29.2.1 has a Lamé polynomial solution `E` (eigenvalue
`h = ½(H_m + ν(ν+1)k²)`, 29.15.7 and analogues), a second solution is
`F(z) = E(z) ∫_{iK'}^z du/E(u)²` (29.17.1).

## Main results

* `lamePolynomialE_second_solution`: DLMF 29.17.1, with Wronskian `E F' - E' F = 1`, so that `F` is
  independent of `E`.

## Implementation notes

The base point `iK'` is a pole of `sn`, hence of `E` (of order `ν`), where `1/E²` has a zero;
the integral is taken along the segment from `iK'` to `z`, parametrized as
`∫₀¹ (z - iK')/E(iK' + s(z - iK'))² ds` (the integrand at `s = 0`, a single point, does not
affect the integral). The statement is local: on an open set `U` such that the segments from
`iK'` to points of `U` meet no zero of `E` and no pole of `sn` other than their initial point.
§29.17(ii) (algebraic Lamé functions) and §29.17(iii) (Lamé–Wangerin functions) are
descriptive, with references only, and are not stated.
-/

public section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Set Filter Polynomial MeasureTheory
open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)
open scoped Real Topology Interval

noncomputable section

namespace DLMF.Lame

variable {k : ℝ}

/-- The regular set of the Jacobi functions is open. -/
private theorem isOpen_jacobiRegular {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    IsOpen {z | IsJacobiRegular .n z k} :=
  isOpen_compl_singleton.preimage
    (differentiable_jacobiLetterTheta_comp_jacobiThetaArgument hk .n).continuous

/-- Avoiding the Jacobi poles implies regularity. -/
private theorem isJacobiRegular_of_avoids_poles {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    {z : ℂ} (hz : ∀ p q : ℤ,
      z ≠ 2 * p * Real.completeEllipticKOfParameter (k ^ 2) + (2 * q + 1) * I *
        Real.completeEllipticKOfParameter (1 - k ^ 2)) : IsJacobiRegular .n z k := by
  have hk := ofReal_mem_jacobiModulusDomain hk₀ hk₁
  have hK := completeEllipticK_ofReal (k := k) (by nlinarith)
  have hK' := completeEllipticKPrime_ofReal (k := k) (by positivity)
  intro h
  rw [jacobiLetterTheta_eq_amplitude_mul, mul_eq_zero] at h
  have hzero := h.resolve_left
    (jacobiLetterThetaAmplitude_ne_zero (jacobiTau_im_pos hk) .n _)
  obtain ⟨p, q, heq⟩ := (mem_jacobiCongruentk_iff_jacobiThetaOneTau_eq_zero hk .n z).mpr hzero
  apply hz p q
  rw [heq, jacobiLetterPointk, hK, hK']
  ring

/-- A Lamé polynomial is its type prefactor times a polynomial in the Jacobi variable. -/
private theorem exists_polynomial_lamePolynomialE_basis (t : LamePolynomialType) (n m : ℕ)
    (k : ℝ) : ∃ P : ℂ[X], ∀ z, lamePolynomialE t n m z k =
      t.prefactor z k * P.eval (jacobiSn z k) := by
  classical
  have hb (p : ℕ) : ∃ c : ℂ[X], ∀ z, c.eval z = t.basis p z := by
    cases t with
    | uE | dE =>
      exact ⟨C (if p = 0 then 1 / 2 else 1) * Chebyshev.T ℂ (2 * p : ℕ),
        fun z => by simp [LamePolynomialType.basis]⟩
    | sE | sdE => exact ⟨Chebyshev.T ℂ (2 * p + 1 : ℕ), fun _ => rfl⟩
    | cE | cdE => exact ⟨Chebyshev.U ℂ (2 * p : ℕ), fun _ => rfl⟩
    | scE | scdE => exact ⟨Chebyshev.U ℂ (2 * p + 1 : ℕ), fun _ => rfl⟩
  choose Cb hCb using hb
  refine ⟨∑ p ∈ Finset.range (n + 1), C (lamePolynomialCoeff t n m k p : ℂ) * Cb p, ?_⟩
  intro z
  simp only [lamePolynomialE_def, eval_finsetSum, eval_mul, eval_C, hCb]

/-- The reciprocal Lamé polynomial has an analytic representative near a pole. -/
private theorem exists_analytic_reciprocal_lamePolynomialE_near_pole {k : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (t : LamePolynomialType) {n m : ℕ}
    (hE : ∃ z, lamePolynomialE t n m z k ≠ 0) :
    let ζ := I * Real.completeEllipticKOfParameter (1 - k ^ 2)
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧
      (fun w : ℂ => 1 / lamePolynomialE t n m (ζ + w) k ^ 2) =ᶠ[𝓝[≠] (0 : ℂ)] φ := by
  intro ζ
  have hk := ofReal_mem_jacobiModulusDomain hk₀ hk₁
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk₀.ne'
  have hζ : ζ = I * completeEllipticKPrime (k : ℂ) := by
    rw [completeEllipticKPrime_ofReal (by positivity : 0 < k ^ 2)]
  let S := fun w : ℂ => jacobiSn w k
  let Cn := fun w : ℂ => jacobiCn w k
  let Dn := fun w : ℂ => jacobiDn w k
  let ρ := fun w : ℂ => (k : ℂ) * S w
  let V := {z | IsJacobiRegular .n z (k : ℂ)}
  have hV : IsOpen V := isOpen_jacobiRegular hk
  have hV₀ : (0 : ℂ) ∈ V :=
    jacobiLetterTheta_jacobiThetaArgument_zero_ne_zero hk (by decide)
  have hSa : AnalyticAt ℂ S 0 := by
    have hd : DifferentiableOn ℂ S V := fun w hw =>
      (hasDerivAt_jacobiSn hk hw).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd hV 0 hV₀
  have hCa : AnalyticAt ℂ Cn 0 := by
    have hd : DifferentiableOn ℂ Cn V := fun w hw =>
      (hasDerivAt_jacobiCn hk hw).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd hV 0 hV₀
  have hDa : AnalyticAt ℂ Dn 0 := by
    have hd : DifferentiableOn ℂ Dn V := fun w hw =>
      (hasDerivAt_jacobiDn hk hw).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd hV 0 hV₀
  have hSn : ∀ᶠ w in 𝓝[≠] (0 : ℂ), S w ≠ 0 := by
    rcases hSa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · have h' : deriv S 0 = 0 := by
        simpa only [deriv_const] using (show S =ᶠ[𝓝 0] (fun _ => 0) from h).deriv_eq
      have hd := (hasDerivAt_jacobiSn hk hV₀).deriv
      change deriv S 0 = _ at hd
      rw [jacobiCn_zero hk, jacobiDn_zero hk, one_mul, h'] at hd
      exact (zero_ne_one hd).elim
    · exact h
  have hρa : AnalyticAt ℂ ρ 0 := analyticAt_const.mul hSa
  have hρ₀ : ρ 0 = 0 := by simp [ρ, S, jacobiSn_zero hk]
  let Qc := fun w : ℂ => -I * Dn w
  let Qd := fun w : ℂ => -I * k * Cn w
  have hQc : AnalyticAt ℂ Qc 0 := analyticAt_const.mul hDa
  have hQd : AnalyticAt ℂ Qd 0 := analyticAt_const.mul hCa
  have hQc₀ : Qc 0 ≠ 0 := by simp [Qc, Dn, jacobiDn_zero hk]
  have hQd₀ : Qd 0 ≠ 0 := by simp [Qd, Cn, jacobiCn_zero hk, hk']
  have hS (w : ℂ) (hw : w ∈ V) : jacobiSn (ζ + w) k = (ρ w)⁻¹ := by
    rw [hζ, add_comm, (jacobiSn_shift hk w).2.2.1, (jacobiPQ_eq_div_of_regular_n hw).2.2.1]
    simp only [ρ, S, mul_inv, one_div]
  have hC (w : ℂ) (hw : w ∈ V) (hs : S w ≠ 0) : jacobiCn (ζ + w) k = Qc w / ρ w := by
    rw [hζ, add_comm, (jacobiCn_shift hk w).2.2.1, (jacobiPQ_eq_div_of_regular_n hw).2.1]
    dsimp only [Qc, Dn, ρ, S] at hs ⊢
    field_simp [hk', hs]
  have hD (w : ℂ) (hw : w ∈ V) (hs : S w ≠ 0) : jacobiDn (ζ + w) k = Qd w / ρ w := by
    rw [hζ, add_comm, (jacobiDn_shift hk w).2.2.1, (jacobiPQ_eq_div_of_regular_n hw).1]
    dsimp only [Qd, Cn, ρ, S] at hs ⊢
    field_simp [hk', hs]
  have hpre : ∃ (Q : ℂ → ℂ) (d : ℕ), AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ w ∈ V, S w ≠ 0 → t.prefactor (ζ + w) k = Q w / ρ w ^ d := by
    cases t with
    | uE | sE =>
      exact ⟨fun _ => 1, 0, analyticAt_const, one_ne_zero, fun w _ _ => by
        simp [LamePolynomialType.prefactor]⟩
    | cE | scE =>
      exact ⟨Qc, 1, hQc, hQc₀, fun w hw hs => by
        simpa [LamePolynomialType.prefactor] using hC w hw hs⟩
    | dE | sdE =>
      exact ⟨Qd, 1, hQd, hQd₀, fun w hw hs => by
        simpa [LamePolynomialType.prefactor] using hD w hw hs⟩
    | cdE | scdE =>
      refine ⟨fun w => Qc w * Qd w, 2, hQc.mul hQd, mul_ne_zero hQc₀ hQd₀, ?_⟩
      intro w hw hs
      simp only [LamePolynomialType.prefactor, hC w hw hs, hD w hw hs, div_mul_div_comm, pow_two]
  obtain ⟨Q, d, hQa, hQ₀, hpref⟩ := hpre
  obtain ⟨P, hP⟩ := exists_polynomial_lamePolynomialE_basis t n m k
  have hP₀ : P ≠ 0 := by
    obtain ⟨z, hz⟩ := hE
    intro h
    exact hz (by rw [hP, h, eval_zero, mul_zero])
  let N := Q * fun w => P.reverse.eval (ρ w)
  have hNa : AnalyticAt ℂ N 0 := hQa.mul
    ((AnalyticOnNhd.eval_polynomial P.reverse (ρ 0) (mem_univ _)).comp hρa)
  have hN₀ : N 0 ≠ 0 := by
    change Q 0 * P.reverse.eval (ρ 0) ≠ 0
    rw [hρ₀, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact mul_ne_zero hQ₀ (leadingCoeff_ne_zero.mpr hP₀)
  let φ := fun w : ℂ => (ρ w ^ (d + P.natDegree)) ^ 2 / (N w) ^ 2
  refine ⟨φ, (hρa.pow _ |>.pow _).div (hNa.pow _) (pow_ne_zero _ hN₀), ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hV₀), hSn,
    nhdsWithin_le_nhds (hNa.continuousAt.eventually_ne hN₀)] with w hw hs hn
  have hρw : ρ w ≠ 0 := mul_ne_zero hk' hs
  have hrev : P.reverse.eval (ρ w) * (ρ w)⁻¹ ^ P.natDegree = P.eval (ρ w)⁻¹ := by
    let : Invertible (ρ w)⁻¹ := invertibleOfNonzero (inv_ne_zero hρw)
    simpa only [invOf_eq_inv, inv_inv, eval₂_id] using
      eval₂_reverse_mul_pow (RingHom.id ℂ) (ρ w)⁻¹ P
  rw [hP, hS w hw, hpref w hw hs, ← hrev]
  dsimp only [φ, N, Pi.mul_apply]
  rw [pow_add, inv_pow]
  have hn' : Q w * P.reverse.eval (ρ w) ≠ 0 := hn
  field_simp [hρw, hn']

/-- The endpoints whose segments from zero stay in an open set form an open set. -/
private theorem isOpen_segment_reaches {V : Set ℂ} (hV : IsOpen V) :
    IsOpen {w : ℂ | ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ V} := by
  rw [Metric.isOpen_iff]
  intro w hw
  let K := (fun t : ℝ => (t : ℂ) * w) '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKV : K ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hw t ht
  obtain ⟨ε, hε, hV'⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨ε, hε, ?_⟩
  intro z hz t ht
  apply hV'
  rw [Metric.mem_thickening_iff]
  refine ⟨(t : ℂ) * w, ⟨t, ht, rfl⟩, ?_⟩
  have hz' : dist z w < ε := Metric.mem_ball.mp hz
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by rwa [dist_eq_norm] at hz')

/-- The endpoints reachable by segments from zero form a star-convex set. -/
private theorem starConvex_segment_reaches (V : Set ℂ) :
    StarConvex ℝ 0 {w : ℂ | ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ V} := by
  intro w hw a b ha hb hab t ht
  have hc : b ≤ 1 := by linarith
  have htb : t * b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hb, (mul_le_of_le_one_left hb ht.2).trans hc⟩
  simpa only [smul_zero, zero_add, Complex.real_smul, ofReal_mul, mul_assoc] using hw (t * b) htb

/-- 29.17.1: `F(z) = E(z) ∫_{iK'}^z du/E(u)²` is a second solution of Lamé's equation with
`E F' - E' F = 1`, `E = lamePolynomialE t n m · k`, `ν = t.order n`, `h = ½(H_m + ν(ν+1)k²)`. -/
@[dlmf 29.17.E1]
theorem lamePolynomialE_second_solution (hk0 : 0 < k) (hk1 : k < 1) (t : LamePolynomialType)
    {n m : ℕ} (hm : m ≤ n) {U : Set ℂ} (hU : IsOpen U)
    (hseg : ∀ z ∈ U, ∀ s ∈ Ioc (0 : ℝ) 1,
      let u := I * Real.completeEllipticKOfParameter (1 - k ^ 2) + s *
          (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2))
      lamePolynomialE t n m u k ≠ 0 ∧ ∀ p q : ℤ,
        u ≠ 2 * p * Real.completeEllipticKOfParameter (k ^ 2) + (2 * q + 1) * I *
            Real.completeEllipticKOfParameter (1 - k ^ 2)) :
    IsLameSolutionOn ((lamePolynomialH t n m k + t.order n * (t.order n + 1) * k ^ 2) / 2)
        (t.order n) k
        (fun z => lamePolynomialE t n m z k * ∫ s in (0 : ℝ)..1,
          (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2)) /
            lamePolynomialE t n m (I * Real.completeEllipticKOfParameter (1 - k ^ 2) +
              s * (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2))) k ^ 2) U ∧
      ∀ z ∈ U, lamePolynomialE t n m z k *
          deriv (fun z => lamePolynomialE t n m z k * ∫ s in (0 : ℝ)..1,
          (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2)) /
            lamePolynomialE t n m (I * Real.completeEllipticKOfParameter (1 - k ^ 2) +
              s * (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2))) k ^ 2) z -
        deriv (fun z => lamePolynomialE t n m z k) z *
            (lamePolynomialE t n m z k * ∫ s in (0 : ℝ)..1,
          (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2)) /
            lamePolynomialE t n m (I * Real.completeEllipticKOfParameter (1 - k ^ 2) +
              s * (z - I * Real.completeEllipticKOfParameter (1 - k ^ 2))) k ^ 2) = 1 := by
  classical
  by_cases hU₀ : U.Nonempty
  swap
  · have hFalse {z : ℂ} (hz : z ∈ U) : False := hU₀ ⟨z, hz⟩
    exact ⟨⟨fun _ hz => (hFalse hz).elim, fun _ hz => (hFalse hz).elim⟩,
      fun _ hz => (hFalse hz).elim⟩
  let ζ := I * Real.completeEllipticKOfParameter (1 - k ^ 2)
  let E := fun z : ℂ => lamePolynomialE t n m z k
  let A := fun z : ℂ => ∫ s in (0 : ℝ)..1, (z - ζ) / E (ζ + s * (z - ζ)) ^ 2
  let F := fun z : ℂ => E z * A z
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  let S := {z | IsJacobiRegular .n z (k : ℂ)}
  have hS : IsOpen S := isOpen_jacobiRegular hk
  have hEode := lamePolynomialE_isLameSolutionOn hk0 hk1 t hm
  have hEan : AnalyticOnNhd ℂ E S := by
    apply DifferentiableOn.analyticOnNhd _ hS
    intro z hz
    exact (hEode.differentiableAt z hz).differentiableWithinAt
  have hsreg {z : ℂ} (hz : z ∈ U) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      E (ζ + (s : ℂ) * (z - ζ)) ≠ 0 ∧ ζ + (s : ℂ) * (z - ζ) ∈ S := by
    have h := hseg z hz s hs
    exact ⟨h.1, isJacobiRegular_of_avoids_poles hk0 hk1 h.2⟩
  have hzData {z : ℂ} (hz : z ∈ U) : E z ≠ 0 ∧ z ∈ S := by
    have h := hsreg hz (s := 1) (by norm_num)
    simpa only [ofReal_one, one_mul, show ζ + (z - ζ) = z by ring] using h
  have hzNe {z : ℂ} (hz : z ∈ U) : z ≠ ζ := by
    intro h
    apply (hseg z hz 1 (by norm_num)).2 0 0
    simp [ζ, h]
  obtain ⟨φ, hφ, hφE⟩ := exists_analytic_reciprocal_lamePolynomialE_near_pole hk0 hk1 t
    (n := n) (m := m) (by obtain ⟨z, hz⟩ := hU₀; exact ⟨z, (hzData hz).1⟩)
  let G := fun w : ℂ => if w = 0 then φ 0 else 1 / E (ζ + w) ^ 2
  have hG₀ : AnalyticAt ℂ G 0 := by
    have h' : ∀ᶠ w : ℂ in 𝓝 0, w ∈ ({0}ᶜ : Set ℂ) → 1 / E (ζ + w) ^ 2 = φ w :=
      eventually_nhdsWithin_iff.mp hφE
    apply hφ.congr
    filter_upwards [h'] with w hw
    by_cases hw₀ : w = 0
    · simp [G, hw₀]
    · have he : G w = 1 / E (ζ + w) ^ 2 := by simp [G, hw₀]
      exact (hw hw₀).symm.trans he.symm
  have hG {w : ℂ} (hw : w ≠ 0) (hreg : ζ + w ∈ S) (hne : E (ζ + w) ≠ 0) :
      AnalyticAt ℂ G w := by
    have hE' : AnalyticAt ℂ (fun u : ℂ => E (ζ + u)) w := (hEan _ hreg).comp
      (analyticAt_const.add analyticAt_id)
    have h : AnalyticAt ℂ (fun u : ℂ => 1 / E (ζ + u) ^ 2) w :=
      analyticAt_const.div (hE'.pow 2) (pow_ne_zero 2 hne)
    refine h.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show w ∈ ({0}ᶜ : Set ℂ) from hw)]
      with u hu
    have hu₀ : u ≠ 0 := hu
    simp only [G, ite_eq_right hu₀]
  let V := {w : ℂ | AnalyticAt ℂ G w}
  let W := {w : ℂ | ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * w ∈ V}
  have hW : IsOpen W := isOpen_segment_reaches (isOpen_analyticAt ℂ G)
  have hstar : StarConvex ℝ 0 W := starConvex_segment_reaches V
  have hGw : DifferentiableOn ℂ G W := by
    intro w hw
    have hw' : w ∈ V := by simpa only [ofReal_one, one_mul] using hw 1 (by norm_num)
    exact (show AnalyticAt ℂ G w from hw').differentiableAt.differentiableWithinAt
  have hzW {z : ℂ} (hz : z ∈ U) : z - ζ ∈ W := by
    intro s hs
    by_cases hs₀ : s = 0
    · simpa only [V, hs₀, ofReal_zero, zero_mul, mem_ofPred_eq] using hG₀
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
      have h := hsreg hz (s := s) ⟨hp, hs.2⟩
      exact hG (mul_ne_zero (ofReal_ne_zero.mpr hs₀) (sub_ne_zero.mpr (hzNe hz))) h.2 h.1
  have hAeq {z : ℂ} (h : z ≠ ζ) : A z = (z - ζ) * ∫ s in (0 : ℝ)..1, G (s * (z - ζ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      have hmul : (s : ℂ) * (z - ζ) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') (sub_ne_zero.mpr h)
      simp only [G, ite_eq_right hmul, div_eq_mul_inv, one_mul]
  have hA {z : ℂ} (hz : z ∈ U) : HasDerivAt A (1 / E z ^ 2) z := by
    have h := (Complex.starPrim_hasDerivAt hW hstar hGw (hzW hz)).comp z
      ((hasDerivAt_id z).sub_const ζ)
    have hg : G (z - ζ) = 1 / E z ^ 2 := by
      simp only [G, ite_eq_right (sub_ne_zero.mpr (hzNe hz)), show ζ + (z - ζ) = z by ring]
    simp only [hg, id_eq, mul_one] at h
    exact h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hAeq (hzNe hw))
  have hF {z : ℂ} (hz : z ∈ U) :
      HasDerivAt F (deriv E z * A z + (E z)⁻¹) z := by
    have h := ((hEode.differentiableAt z (hzData hz).2).hasDerivAt).mul (hA hz)
    apply h.congr_deriv
    change deriv E z * A z + E z * (1 / E z ^ 2) = _
    field_simp [(hzData hz).1]
  change IsLameSolutionOn _ _ _ F U ∧ ∀ z ∈ U, E z * deriv F z - deriv E z * F z = 1
  refine ⟨⟨fun z hz => (hF hz).differentiableAt, ?_⟩, ?_⟩
  · intro z hz
    have hE' := hEode.hasDerivAt_deriv z (hzData hz).2
    have hEinv := (hEode.differentiableAt z (hzData hz).2).hasDerivAt.inv (hzData hz).1
    have h := (hE'.mul (hA hz)).add hEinv
    have heq : deriv F =ᶠ[𝓝 z] (fun w => deriv E w * A w + (E w)⁻¹) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (hF hw).deriv
    apply (h.congr_of_eventuallyEq heq).congr_deriv
    dsimp only [F]
    ring
  · intro z hz
    rw [(hF hz).deriv]
    dsimp only [F]
    field_simp [(hzData hz).1]
    ring

end DLMF.Lame
