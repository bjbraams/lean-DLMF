/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Noninteger.Basic
import all DLMF.Mathieu.SpectralContinuity
import DLMF.Mathieu.Noninteger.CoefficientPaths
import all DLMF.Mathieu.Noninteger.EigenfunctionData
import all DLMF.Mathieu.Noninteger.Properties
import DLMF.Mathieu.Noninteger.RealContinuation
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Properties.FloquetExponents

/-!
# Simplicity at band edges and the Mathieu labelling

The two half-period factors of the discriminant cannot vanish together for nonzero `q`,
by Ince's uniqueness theorem. The separated Green identity gives simple roots of each factor,
and hence local injectivity of the real discriminant at a band edge. If the order labelling
were continuous at a nonzero integer, the two distinct continued values for reflected nearby
orders would approach the same band edge and have equal discriminants there.

`mathieuLambda_re_mem_Ioo` locates the continued noninteger eigenvalue strictly between
`a_m(q)` and `b_{m+1}(q)` for real `q` and `m < ν < m + 1`.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ComplexConjugate

namespace DLMF.Mathieu

open SpectralContinuity

/-- Real fundamental solution value at π defining the Mathieu trace. -/
private def mathieuRealTrace (a q : ℝ) : ℝ := realFundamentalSolution false a q π

/-- Complexification of the real Mathieu trace. -/
private theorem ofReal_mathieuRealTrace (a q : ℝ) :
    (mathieuRealTrace a q : ℂ) = mathieuWI a q π := by
  simpa only [mathieuRealTrace, fundamentalSolution, Bool.false_eq_true, ite_false]
    using (fundamentalSolution_eq_ofReal false a q π).symm

/-- Continuous dependence of the real Mathieu trace. -/
private theorem continuous_mathieuRealTrace (q : ℝ) : Continuous fun a => mathieuRealTrace a q :=
  (continuous_realFundamentalSolution false).comp (by fun_prop :
    Continuous (fun a : ℝ => (a, q, π)))

/-- Complexification of a real Mathieu characteristic value. -/
private theorem ofReal_characteristicValue (e b : Bool) (a q : ℝ) :
    (characteristicValue e b a q : ℂ) =
      if e then deriv (fundamentalSolution b a q) (π / 2)
      else fundamentalSolution b a q (π / 2) := by
  cases e
  · have h := (fundamentalSolution_eq_ofReal b a q (π / 2)).symm
    push_cast at h
    simpa only [characteristicValue, Bool.false_eq_true, ite_false] using h
  · have h := (deriv_fundamentalSolution_eq_ofReal b a q (π / 2)).symm
    push_cast at h
    simpa only [characteristicValue, ite_true] using h

/-- Floquet sign for periodic or antiperiodic boundary conditions. -/
private def mathieuEdgeSign (antiperiodic : Bool) : ℝ := if antiperiodic then -1 else 1

/-- Factor the trace difference at a spectral edge. -/
private theorem mathieuRealTrace_sub_edge (b : Bool) (a q : ℝ) :
    mathieuRealTrace a q - mathieuEdgeSign b =
      2 * characteristicValue (!b) false a q * characteristicValue b true a q := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_mathieuRealTrace, ofReal_characteristicValue, ofReal_characteristicValue]
  cases b
  · simpa only [mathieuEdgeSign, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      ofReal_one, fundamentalSolution] using mathieuWI_pi_sub_one a q
  · simpa only [mathieuEdgeSign, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      ofReal_neg, ofReal_one, fundamentalSolution, sub_neg_eq_add] using mathieuWI_pi_add_one a q

/-- Exclude a shared Floquet multiplier for distinct Mathieu branches. -/
private theorem false_of_shared_mathieu_multiplier {a q ν : ℂ} (hq : q ≠ 0)
    (hI : ∀ z, mathieuWI a q (z + π) = exp (π * I * ν) * mathieuWI a q z)
    (hII : ∀ z, mathieuWII a q (z + π) = exp (π * I * ν) * mathieuWII a q z) : False := by
  obtain ⟨hw, hw0, _⟩ := mathieuWI_spec a q
  obtain ⟨hv, hv0, hv1⟩ := mathieuWII_spec a q
  have hwne : mathieuWI a q ≠ 0 := by
    intro h
    rw [h] at hw0
    exact zero_ne_one hw0
  have hvne : mathieuWII a q ≠ 0 := by
    intro h
    rw [h, show deriv (0 : ℂ → ℂ) 0 = 0 by simp] at hv1
    exact zero_ne_one hv1
  obtain ⟨c, hc⟩ := IsFloquetSolution.unique hq (⟨hw, hwne, hI⟩ : IsFloquetSolution a q ν _)
    (⟨hv, hvne, hII⟩ : IsFloquetSolution a q ν _)
  have he := congrFun hc 0
  change mathieuWII a q 0 = c * mathieuWI a q 0 at he
  rw [hw0, hv0, mul_one] at he
  have hz : mathieuWII a q = 0 := by simpa only [← he, zero_mul, Pi.zero_def] using hc
  exact hvne hz

/-- The two spectral edge factors cannot vanish simultaneously. -/
private theorem mathieuEdgeFactors_not_both_zero {a q : ℝ} (hq : q ≠ 0) (b : Bool)
    (hI : characteristicValue (!b) false a q = 0)
    (hII : characteristicValue b true a q = 0) : False := by
  have hI' := (ofReal_characteristicValue (!b) false a q).symm.trans
    (congrArg Complex.ofReal hI)
  have hII' := (ofReal_characteristicValue b true a q).symm.trans
    (congrArg Complex.ofReal hII)
  have hqc := ofReal_ne_zero.mpr hq
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, fundamentalSolution,
      ofReal_zero] at hI' hII'
    apply false_of_shared_mathieu_multiplier (ν := 0) hqc
    · simpa only [mul_zero, exp_zero, one_mul] using
        mathieuWI_add_pi_of_deriv_half_pi_eq_zero hI'
    · simpa only [mul_zero, exp_zero, one_mul] using
        mathieuWII_add_pi_of_half_pi_eq_zero hII'
  · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, fundamentalSolution,
      ofReal_zero] at hI' hII'
    apply false_of_shared_mathieu_multiplier (ν := 1) hqc
    · simpa only [mul_one, exp_pi_mul_I, neg_one_mul] using
        mathieuWI_add_pi_of_half_pi_eq_zero hI'
    · simpa only [mul_one, exp_pi_mul_I, neg_one_mul] using
        mathieuWII_add_pi_of_deriv_half_pi_eq_zero hII'

/-- Divided difference of the product of the two band-edge factors. -/
private def mathieuEdgeProductSlope (b : Bool) (x y q : ℝ) : ℝ :=
  differenceSlope (!b) false x y q * characteristicValue b true y q +
    characteristicValue (!b) false x q * differenceSlope b true x y q

/-- Express a difference of Mathieu traces through the edge factors. -/
private theorem mathieuRealTrace_sub (b : Bool) (x y q : ℝ) :
    mathieuRealTrace y q - mathieuRealTrace x q =
      2 * ((y - x) * mathieuEdgeProductSlope b x y q) := by
  let A (x : ℝ) := characteristicValue (!b) false x q
  let B (x : ℝ) := characteristicValue b true x q
  have hΔ : mathieuRealTrace y q - mathieuRealTrace x q = 2 * (A y * B y - A x * B x) := by
    linear_combination mathieuRealTrace_sub_edge b y q - mathieuRealTrace_sub_edge b x q
  have he : A y * B y - A x * B x = (A y - A x) * B y + A x * (B y - B x) := by ring
  rw [hΔ, he]
  change 2 * ((characteristicValue (!b) false y q - characteristicValue (!b) false x q) * B y +
    A x * (characteristicValue b true y q - characteristicValue b true x q)) = _
  rw [characteristicValue_sub (!b) false x y q, characteristicValue_sub b true x y q]
  dsimp only [A, B, mathieuEdgeProductSlope]
  ring

/-- Continuity of the slope of the edge product. -/
private theorem continuous_mathieuEdgeProductSlope (b : Bool) (q : ℝ) :
    Continuous (fun p : ℝ × ℝ => mathieuEdgeProductSlope b p.1 p.2 q) := by
  have hxy : Continuous (fun p : ℝ × ℝ => (p.1, p.2, q)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact (((continuous_differenceSlope (!b) false).comp hxy).mul
    ((continuous_characteristicValue b true).comp (continuous_snd.prodMk continuous_const))).add
    (((continuous_characteristicValue (!b) false).comp (continuous_fst.prodMk continuous_const)).mul
      ((continuous_differenceSlope b true).comp hxy))

/-- Nonvanishing of the edge product slope. -/
private theorem mathieuEdgeProductSlope_ne_zero {a q : ℝ} (hq : q ≠ 0) (b : Bool)
    (ha : mathieuRealTrace a q = mathieuEdgeSign b) : mathieuEdgeProductSlope b a a q ≠ 0 := by
  have he := mathieuRealTrace_sub_edge b a q
  rw [ha, sub_self, mul_assoc] at he
  have hAB := (mul_eq_zero.mp he.symm).resolve_left two_ne_zero
  rcases mul_eq_zero.mp hAB with hA | hB
  · have hB : characteristicValue b true a q ≠ 0 := mathieuEdgeFactors_not_both_zero hq b hA
    simpa only [mathieuEdgeProductSlope, hA, zero_mul, add_zero] using
      mul_ne_zero (differenceSlope_ne_zero (!b) false hA) hB
  · have hA : characteristicValue (!b) false a q ≠ 0 := fun h =>
      mathieuEdgeFactors_not_both_zero hq b h hB
    simpa only [mathieuEdgeProductSlope, hB, mul_zero, zero_add] using
      mul_ne_zero hA (differenceSlope_ne_zero b true hB)

/-- At a band edge the real discriminant is injective on some neighborhood. -/
private theorem mathieuRealTrace_injOn_nhds {a q : ℝ} (hq : q ≠ 0) (b : Bool)
    (ha : mathieuRealTrace a q = mathieuEdgeSign b) :
    ∃ U ∈ 𝓝 a, Set.InjOn (fun x => mathieuRealTrace x q) U := by
  let T : Set (ℝ × ℝ) := {p | mathieuEdgeProductSlope b p.1 p.2 q ≠ 0}
  have hOpen : IsOpen T :=
    isOpen_ne_fun (continuous_mathieuEdgeProductSlope b q) (continuous_const (y := (0 : ℝ)))
  have hmem : (a, a) ∈ T := mathieuEdgeProductSlope_ne_zero hq b ha
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hOpen.mem_nhds hmem)
  refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
  intro x hx y hy he
  have hxy : (x, y) ∈ T := hUV (show (x, y) ∈ U ×ˢ V from ⟨hx.1, hy.2⟩)
  have hn : mathieuEdgeProductSlope b x y q ≠ 0 := hxy
  have hΔ : mathieuRealTrace y q - mathieuRealTrace x q = 0 := sub_eq_zero.mpr he.symm
  have hz : (2 : ℝ) * ((y - x) * mathieuEdgeProductSlope b x y q) = 0 :=
    (mathieuRealTrace_sub b x y q).symm.trans hΔ
  have hp := (mul_eq_zero.mp hz).resolve_left two_ne_zero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)).symm

/-- Recover a real Mathieu eigenvalue from its real part. -/
private theorem ofReal_re_mathieuLambda_real (ν q : ℝ) (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) :
    ((mathieuLambda ν q).re : ℂ) = mathieuLambda ν q := by
  have h := congrArg Prod.fst (mathieuLambdaData_conj (ν : ℂ) (q : ℂ))
  simp only [conj_ofReal] at h
  rw [mathieuLambda_of_not_int hν]
  exact Complex.conj_eq_iff_re.mp h.symm

/-- Evaluate the real trace at a Mathieu eigenvalue. -/
private theorem mathieuRealTrace_mathieuLambda (ν q : ℝ) (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) :
    mathieuRealTrace (mathieuLambda ν q).re q = Real.cos (π * ν) := by
  have h := isMathieuCharExp_mathieuLambda hν (mathieuNormalSegment_real (q := q) hν).1
  apply Complex.ofReal_injective
  rw [ofReal_mathieuRealTrace, ofReal_re_mathieuLambda_real ν q hν, ofReal_cos, ofReal_mul]
  exact h.symm

/-- Exclude equality with a shifted real eigenvalue. -/
private theorem mathieuLambda_real_ne_shift (ν q : ℝ) (hν : ∀ k : ℤ, (k : ℂ) ≠ ν)
    {m : ℤ} (hm : m ≠ 0) : mathieuLambda ν q ≠ mathieuLambda ((ν : ℂ) + 2 * m) q := by
  let μ : ℝ := ν + 2 * (m : ℝ)
  have he : (μ : ℂ) = (ν : ℂ) + 2 * m := by dsimp only [μ]; push_cast; rfl
  have hμ : ∀ k : ℤ, (k : ℂ) ≠ (ν : ℂ) + 2 * m := by
    intro k hk
    apply hν (k - 2 * m)
    push_cast
    linear_combination hk
  obtain ⟨Λ₁, c₁, hp₁, h₁, _⟩ :=
    exists_isMathieuLambdaPath_mathieuLambdaData (mathieuNormalSegment_real (q := q) hν).1
  obtain ⟨Λ₂, c₂, hp₂, h₂, _⟩ :=
    exists_isMathieuLambdaPath_mathieuLambdaData (mathieuNormalSegment_real (q := q)
      (ν := μ) fun k => he.symm ▸ hμ k).1
  have hp₁' : IsMathieuLambdaPath ((ν : ℂ) + 2 * (0 : ℤ)) q Λ₁ c₁ := by simpa using hp₁
  rw [he] at hp₂ h₂
  have hx := hp₁'.lambda_ne hν (Ne.symm hm) hp₂ (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [mathieuLambda_of_not_int hν, mathieuLambda_of_not_int hμ, ← h₁, ← h₂]
  exact hx

/-- Distinct eigenvalues at orders reflected about an integer. -/
private theorem mathieuLambda_ne_integer_reflection (q : ℝ) {n : ℤ} (hn : n ≠ 0) {s : ℝ}
    (hp : ∀ k : ℤ, (k : ℂ) ≠ ((n : ℝ) + s : ℝ))
    (hm : ∀ k : ℤ, (k : ℂ) ≠ ((n : ℝ) - s : ℝ)) :
    mathieuLambda ((n : ℝ) + s : ℝ) q ≠ mathieuLambda ((n : ℝ) - s : ℝ) q := by
  have h := mathieuLambda_real_ne_shift ((n : ℝ) + s) q hp (m := -n) (neg_ne_zero.mpr hn)
  have he : (↑((n : ℝ) + s) : ℂ) + 2 * ((-n : ℤ) : ℂ) = -(↑((n : ℝ) - s) : ℂ) := by
    push_cast
    ring
  rwa [he, (mathieuLambda_neg_q_and_neg_nu hm (q : ℂ)).2] at h

/-- Small nonzero perturbations of an integer are nonintegral. -/
private theorem noninteger_near_int (n : ℤ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∀ k : ℤ, (k : ℂ) ≠ ((n : ℝ) + s : ℝ)) ∧ (∀ k : ℤ, (k : ℂ) ≠ ((n : ℝ) - s : ℝ)) := by
  constructor <;> intro k hk
  · have he : (k : ℝ) = n + s := ofReal_injective (by simpa only [ofReal_intCast] using hk)
    have h₀ : n < k := by exact_mod_cast (show (n : ℝ) < k by linarith [hs.1])
    have h₁ : k < n + 1 := by exact_mod_cast (show (k : ℝ) < n + 1 by linarith [hs.2])
    omega
  · have he : (k : ℝ) = n - s := ofReal_injective (by simpa only [ofReal_intCast] using hk)
    have h₀ : n - 1 < k := by exact_mod_cast (show (n : ℝ) - 1 < k by linarith [hs.2])
    have h₁ : k < n := by exact_mod_cast (show (k : ℝ) < n by linarith [hs.1])
    omega

/-- Cosine symmetry about integer multiples of π. -/
private theorem cos_int_add_eq_cos_int_sub (n : ℤ) (s : ℝ) :
    Real.cos (π * ((n : ℝ) + s)) = Real.cos (π * ((n : ℝ) - s)) := by
  have hs : Real.sin (π * (n : ℝ)) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi n
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub, hs, zero_mul, sub_zero, add_zero]

/-- Cosine at an integral multiple of π gives the edge sign. -/
private theorem cos_int_eq_mathieuEdgeSign (n : ℤ) :
    ∃ b, Real.cos (π * (n : ℝ)) = mathieuEdgeSign b := by
  have h : |Real.cos (π * (n : ℝ))| = 1 := by rw [mul_comm]; exact Real.abs_cos_int_mul_pi n
  by_cases hn : 0 ≤ Real.cos (π * (n : ℝ))
  · refine ⟨false, ?_⟩
    rw [abs_of_nonneg hn] at h
    exact h
  · refine ⟨true, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hn)] at h
    simp only [mathieuEdgeSign, ite_true]
    linarith

/-- Discontinuity of the Mathieu eigenvalue at integral order. -/
private theorem mathieuLambda_discontinuous_integer {q : ℝ} (hq : q ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ¬ ContinuousAt (fun ν : ℝ => mathieuLambda ν q) n := by
  intro hc
  let N := (n : ℝ)
  let A (x : ℝ) := (mathieuLambda x q).re
  let L := 𝓝[>] (0 : ℝ)
  have hA : ContinuousAt A N := Complex.continuous_re.continuousAt.comp hc
  have hp : Tendsto (fun s : ℝ => N + s) L (𝓝 N) := by
    have h : Continuous (fun s : ℝ => N + s) := continuous_const.add continuous_id
    simpa only [add_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun s : ℝ => N - s) L (𝓝 N) := by
    have h : Continuous (fun s : ℝ => N - s) := continuous_const.sub continuous_id
    simpa only [sub_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hAp := hA.tendsto.comp hp
  have hAm := hA.tendsto.comp hm
  have hnear : ∀ᶠ s in L, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hCp : (fun s => mathieuRealTrace (A (N + s)) q) =ᶠ[L]
      (fun s => Real.cos (π * (N + s))) :=
    hnear.mono fun s hs => mathieuRealTrace_mathieuLambda (N + s) q (noninteger_near_int n hs).1
  have hDc := (continuous_mathieuRealTrace q).tendsto (A N)
  have hC : Continuous fun x : ℝ => Real.cos (π * x) := Real.continuous_cos.comp
    (continuous_const.mul continuous_id)
  have hlevel : mathieuRealTrace (A N) q = Real.cos (π * N) :=
    tendsto_nhds_unique (hDc.comp hAp) (((hC.tendsto N).comp hp).congr' hCp.symm)
  obtain ⟨b, hb⟩ := cos_int_eq_mathieuEdgeSign n
  obtain ⟨U, hU, hUinj⟩ := mathieuRealTrace_injOn_nhds hq b (hlevel.trans hb)
  have hfalse : ∀ᶠ _s in L, False := by
    filter_upwards [hnear, hAp.eventually_mem hU, hAm.eventually_mem hU] with s hs hup hum
    obtain ⟨hνp, hνm⟩ := noninteger_near_int n hs
    have hp := mathieuRealTrace_mathieuLambda (N + s) q hνp
    have hm := mathieuRealTrace_mathieuLambda (N - s) q hνm
    have he := hUinj hup hum (hp.trans ((cos_int_add_eq_cos_int_sub n s).trans hm.symm))
    have he' : mathieuLambda (N + s : ℝ) q = mathieuLambda (N - s : ℝ) q :=
      (ofReal_re_mathieuLambda_real _ q hνp).symm.trans
        ((congrArg Complex.ofReal he).trans (ofReal_re_mathieuLambda_real _ q hνm))
    exact mathieuLambda_ne_integer_reflection q hn hνp hνm he'
  exact hfalse.exists.choose_spec

/-- Integer-order cosine characteristic values lie at an edge of the real Floquet band. -/
private theorem abs_mathieuRealTrace_mathieuA (m : ℕ) (q : ℝ) :
    |mathieuRealTrace (mathieuA m q) q| = 1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h := mathieuWI_pi_sub_one (mathieuA (2 * k) q) q
    rw [deriv_mathieuWI_half_pi_mathieuA_even, mul_zero, zero_mul] at h
    have e : mathieuRealTrace (mathieuA (2 * k) q) q = 1 := by
      exact_mod_cast (ofReal_mathieuRealTrace _ _).trans (sub_eq_zero.mp h)
    simp [e]
  · have h := mathieuWI_pi_add_one (mathieuA (2 * k + 1) q) q
    rw [mathieuWI_half_pi_mathieuA_odd, mul_zero, zero_mul] at h
    have e : mathieuRealTrace (mathieuA (2 * k + 1) q) q = -1 := by
      exact_mod_cast (ofReal_mathieuRealTrace _ _).trans (eq_neg_of_add_eq_zero_left h)
    simp [e]

/-- Integer-order sine characteristic values lie at an edge of the real Floquet band. -/
private theorem abs_mathieuRealTrace_mathieuB_succ (m : ℕ) (q : ℝ) :
    |mathieuRealTrace (mathieuB (m + 1) q) q| = 1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h := mathieuWI_pi_add_one (mathieuB (2 * k + 1) q) q
    rw [deriv_mathieuWII_half_pi_mathieuB_odd, mul_zero] at h
    have e : mathieuRealTrace (mathieuB (2 * k + 1) q) q = -1 := by
      exact_mod_cast (ofReal_mathieuRealTrace _ _).trans (eq_neg_of_add_eq_zero_left h)
    simp [e]
  · have h := mathieuWI_pi_sub_one (mathieuB (2 * k + 2) q) q
    rw [mathieuWII_half_pi_mathieuB_even, mul_zero] at h
    have e : mathieuRealTrace (mathieuB (2 * k + 2) q) q = 1 := by
      exact_mod_cast (ofReal_mathieuRealTrace _ _).trans (sub_eq_zero.mp h)
    simp [e, Nat.add_assoc]

/-- The Floquet trace along a real continuation path is the cosine of its exponent. -/
private theorem mathieuRealTrace_lambdaPath {ν q : ℝ} {Λ : ℝ → ℂ} {c : ℝ → ℤ → ℂ}
    (hp : IsMathieuLambdaPath ν q Λ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mathieuRealTrace (Λ t).re (t * q) = Real.cos (π * ν) := by
  have hseq : IsMeCoeffSeq ν ((t * q : ℝ) : ℂ) (Λ t) (c t) := by
    simpa only [Complex.ofReal_mul] using hp.isMeCoeffSeq t ht
  have hreal : Λ t = ((Λ t).re : ℂ) :=
    Complex.ext (by simp) (by simp [im_eq_zero_of_isMeCoeffSeq hseq])
  have hchar := (exists_isFloquetSolution_iff_charExp _ _ _).mp
    ⟨_, isFloquetSolution_tsum_of_isMeCoeffSeq hseq⟩
  apply Complex.ofReal_injective
  rw [ofReal_mathieuRealTrace, ← hreal, ← hchar, Complex.ofReal_cos, Complex.ofReal_mul]

/-- For real `ν` between `m` and `m+1`, the continued eigenvalue lies strictly between
`a_m(q)` and `b_{m+1}(q)` for every real `q`. Along the real continuation path it has Floquet
trace `cos(πν)` in `(-1, 1)`, so it cannot cross an integer-order band edge. -/
public theorem mathieuLambda_re_mem_Ioo {m : ℕ} {ν : ℝ} (hν : (m : ℝ) < ν ∧ ν < m + 1)
    (q : ℝ) : (mathieuLambda ν q).re ∈ Ioo (mathieuA m q) (mathieuB (m + 1) q) := by
  have hn : ∀ k : ℤ, (k : ℂ) ≠ ν := by
    intro k hk
    have hk' : (k : ℝ) = ν := by exact_mod_cast hk
    have h₁ : (m : ℤ) < k := by exact_mod_cast (hk' ▸ hν.1)
    have h₂ : k < (m : ℤ) + 1 := by exact_mod_cast (hk' ▸ hν.2)
    omega
  obtain ⟨Λ, c, hp, hend, _⟩ :=
    exists_isMathieuLambdaPath_mathieuLambdaData (mathieuNormalSegment_real (q := q) hn).1
  have hContinuous : ContinuousOn (fun t => (Λ t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hp.continuousOn_lambda
  have hTrace t (ht : t ∈ Icc (0 : ℝ) 1) : |mathieuRealTrace (Λ t).re (t * q)| < 1 := by
    rw [mathieuRealTrace_lambdaPath hp ht]
    exact abs_cos_pi_mul_lt_one hn
  have hΛzero : (Λ 0).re = ν ^ 2 := by
    rw [hp.lambda_zero, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hΛone : (Λ 1).re = (mathieuLambda ν q).re := by
    rw [hend, mathieuLambda_of_not_int hn]
  have ha0 : mathieuA m (0 * q) < (Λ 0).re := by
    rw [zero_mul, mathieuA_zero, hΛzero]
    exact pow_lt_pow_left₀ hν.1 (Nat.cast_nonneg _) (by norm_num)
  have hb0 : (Λ 0).re < mathieuB (m + 1) (0 * q) := by
    rw [zero_mul, mathieuB_zero (Nat.succ_ne_zero m), hΛzero, Nat.cast_succ]
    exact pow_lt_pow_left₀ hν.2 ((Nat.cast_nonneg m).trans hν.1.le) (by norm_num)
  refine ⟨?_, ?_⟩
  · by_contra! hA
    have hAc := (continuous_mathieuA m).comp (continuous_id.mul_const q)
    have h₀ : 0 ≤ (Λ 0).re - mathieuA m (0 * q) := sub_nonneg.mpr ha0.le
    have h₁ : (Λ 1).re - mathieuA m (1 * q) ≤ 0 := by simpa [hΛone, one_mul] using hA
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      (hContinuous.sub hAc.continuousOn) (show (0 : ℝ) ∈ Icc _ _ from ⟨h₁, h₀⟩)
    simp only [Pi.sub_apply, Function.comp_apply, id_eq] at he
    have h := hTrace t ht
    rw [sub_eq_zero.mp he, abs_mathieuRealTrace_mathieuA] at h
    exact (lt_irrefl _ h)
  · by_contra! hB
    have hBc := (continuous_mathieuB (m + 1)).comp (continuous_id.mul_const q)
    have h₀ : 0 ≤ mathieuB (m + 1) (0 * q) - (Λ 0).re := sub_nonneg.mpr hb0.le
    have h₁ : mathieuB (m + 1) (1 * q) - (Λ 1).re ≤ 0 := by simpa [hΛone, one_mul] using hB
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      (hBc.continuousOn.sub hContinuous) (show (0 : ℝ) ∈ Icc _ _ from ⟨h₁, h₀⟩)
    simp only [Pi.sub_apply, Function.comp_apply, id_eq] at he
    have h := hTrace t ht
    rw [← sub_eq_zero.mp he, abs_mathieuRealTrace_mathieuB_succ] at h
    exact (lt_irrefl _ h)

end DLMF.Mathieu
