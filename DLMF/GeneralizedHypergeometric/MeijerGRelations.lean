/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import DLMF.GeneralizedHypergeometric.AskeyGasper
public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.MeijerGDuplication
public import DLMF.GeneralizedHypergeometric.MeijerGEquation
public import DLMF.GeneralizedHypergeometric.MeijerGFrames
public import DLMF.GeneralizedHypergeometric.MeijerGHypergeometric
public import DLMF.GeneralizedHypergeometric.MeijerGResidues
public import DLMF.GeneralizedHypergeometric.MeijerGTerminating
public import Mathlib.Algebra.Polynomial.Derivative
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGContourTransforms
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Meijer G expansions, identities and differential equations (DLMF §§16.17–16.25)

## Main definitions

* `meijerResidueCoeff`, `meijerResidueExpansionLog`: the residue expansion of DLMF 16.17.2–16.17.3.
* `MeijerLogEquation`, `meijerFundamentalTerm`: the Meijer differential equation and its
  G-solutions, DLMF 16.21.1–16.21.2.
* `askeyGasperPolynomial`: the polynomial of the Askey–Gasper inequality.

## Main results

* `meijerG_regularized_residue_expansion`, `meijerG_ordinary_residue_expansion`,
  `meijerG_coalescing_residue_limit`, `meijerG_residue_continuation`: the residue expansion,
  DLMF 16.17.2.
* `generalizedHypergeometric_meijerG`, `generalizedHypergeometric_meijerG_dual`,
  `generalizedHypergeometric_meijerG_terminating_limit`, `generalizedBarnes_meijerG`: `ₚF_q` as a
  Meijer G function, DLMF 16.18.1.
* `meijerG_inversion`, `meijerG_parameter_shift`, `meijerG_cancel_parameter`,
  `meijerG_duplication`, `meijerG_log_derivative`, `meijerG_beta_convolution`:
  DLMF 16.19.1–16.19.6.
* `meijerG_log_ode`, `meijerG_equation_order`, `meijerG_singularities`: the differential
  equation, DLMF §16.21.
* `meijerG_fundamental_frame`, `meijerG_resonant_fundamental_limits`: fundamental systems,
  DLMF 16.21.2.
* `askeyGasperPolynomial_pos`: the Askey–Gasper inequality, DLMF 16.23.1.
* `intermediate_solution_instability`: the instability of intermediate solutions (DLMF §16.25).

## Implementation notes

All G-function equalities retain convergence predicates and logarithmic arguments. The residue
formula is regularized before Gamma factors are cancelled; lower denominator poles and repeated
bottom poles are treated by regularized expansions and combined parameter limits. The ordinary
hypergeometric identity excludes terminating upper poles only in its direct Gamma quotient form,
with the terminating limits stated separately. Barnes values of divergent series use the
convergence predicate from `DLMF.GeneralizedHypergeometric.Basic`. The differential equation
retains the integer parity exponent. Fundamental G-solutions require nonresonance; a normalized
parameter-limit statement supplies resonant frames.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Polynomial
open scoped Real Topology Nat
namespace DLMF.Hypergeometric

/-- Residue expansion of the Meijer G function, DLMF 16.17.2: for valid parameters whose bottom
poles
`b₁, …, b_m` are simple, regular lower parameters of the residue series and `w` in the residue
region, `G(e^w)` is the sum over `k < m` of the residue coefficients times
`pF_{q-1}(…; ±e^w)`, the sign being `(-1)^(p-m-n)`. -/
@[dlmf 16.17.E2]
theorem meijerG_ordinary_residue_expansion {P : MeijerGParameters} (hP : P.Valid)
    (hs : P.SimpleBottom)
    (hreg : ∀ k<P.m,LowerParametersRegular (meijerResidueLower P k))
    {w : ℂ} (hw : MeijerResidueRegion P w) :
    meijerGLog P w=∑ k∈Finset.range P.m,meijerResidueCoeff P k w*
      generalizedHypergeometric (meijerResidueUpper P k) (meijerResidueLower P k)
          (meijerParity P*Complex.exp w) := by
  rw [meijerG_regularized_residue_expansion hP hs hw, meijerResidueExpansionLog]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have htake : k < (P.b.take P.m).length := by
    rw [List.length_take, min_eq_left (show P.m ≤ P.b.length from hP.1)]
    exact hk'
  have hb : P.b.eraseIdx k = (P.b.take P.m).eraseIdx k ++ P.b.drop P.m := by
    nth_rewrite 1 [← List.take_append_drop P.m P.b]
    exact List.eraseIdx_append_of_lt_length htake _
  have hreg' : gammaProduct (meijerResidueLower P k) ≠ 0 := gammaProduct_ne_zero (hreg k hk')
  simp only [meijerResidueLower, gammaProduct, hb, List.map_append, Multiset.map_coe,
    Multiset.prod_coe, List.map_map, List.prod_append, Function.comp_def] at hreg'
  have hr := (mul_ne_zero_iff.mp hreg').2
  simp only [generalizedHypergeometric, meijerResidueLower, meijerResidueCoeff,
    meijerResidueRegularCoeff, gammaProduct, hb, List.map_append, Multiset.map_coe,
    Multiset.prod_coe, List.map_map, List.prod_append, Function.comp_def]
  have heq : (List.map (fun b => (Gamma (1 + P.b[k]! - b))⁻¹) (P.b.drop P.m)).prod =
      (List.map (fun b => Gamma (1 + P.b[k]! - b)) (P.b.drop P.m)).prod⁻¹ := by
    rw [List.prod_inv, List.map_map]
    rfl
  rw [heq]
  field_simp [hr]

/-- Matching branches of the residue identity continue beyond the hypergeometric series disk. -/
@[dlmf 16.17.E2]
theorem meijerG_residue_continuation {P : MeijerGParameters} (hP : P.Valid) (hs : P.SimpleBottom)
    {F G : ℝ→ℂ→ℂ} {γ : ℝ→ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : MeijerResidueRegion P (γ 0))
    (hF : TauCeti.IsAnalyticContinuationAlong F γ (Icc 0 1))
    (hG : TauCeti.IsAnalyticContinuationAlong G γ (Icc 0 1))
    (hF0 : F 0=ᶠ[𝓝 (γ 0)] meijerGLog P)
    (hG0 : G 0=ᶠ[𝓝 (γ 0)] meijerResidueExpansionLog P) :
    F 1=ᶠ[𝓝 (γ 1)] G 1 := by
  have hContinuation := { hF with continuousOn := hγ }
  apply hContinuation.eventuallyEq hG (convex_Icc 0 1).isPreconnected (a := 0) (by simp) (by simp)
  have hnear : ∀ᶠ w in 𝓝 (γ 0), MeijerResidueRegion P w := by
    rcases h0 with hpq | ⟨hpq, hp, hw⟩
    · exact Filter.Eventually.of_forall fun _ => Or.inl hpq
    · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt continuous_re continuous_const
      have hnear' : ∀ᶠ w in 𝓝 (γ 0), w.re < 0 := hopen.mem_nhds hw
      exact hnear'.mono fun _ h => Or.inr ⟨hpq, hp, h⟩
  have heq : meijerGLog P =ᶠ[𝓝 (γ 0)] meijerResidueExpansionLog P :=
    hnear.mono fun _ hw => meijerG_regularized_residue_expansion hP hs hw
  exact hF0.trans (heq.trans hG0.symm)

/-- An added upper numerator Gamma factor and matching lower denominator factor. -/
@[expose]
def MeijerGParameters.cancelExtension (P : MeijerGParameters) (a : ℂ) : MeijerGParameters :=
  ⟨a::P.a,P.b++[a],P.m,P.n+1⟩

/-- The upper first-parameter lowering in the derivative identity. -/
@[expose]
def MeijerGParameters.lowerFirst (P : MeijerGParameters) : MeijerGParameters :=
  {P with a:=P.a.modify 0 (·-1)}

/-- The beta-convolution parameter extension. -/
@[expose]
def MeijerGParameters.betaExtension (P : MeijerGParameters) (a b : ℂ) : MeijerGParameters :=
  ⟨a::P.a,P.b++[b],P.m,P.n+1⟩

/-- The Meijer kernel for pFq is exactly its separately convergent Barnes kernel. -/
@[dlmf 16.18.E1]
theorem meijer_hypergeometric_kernel (A B : List ℂ) (w s : ℂ) :
    meijerGKernelLog (meijerHypergeomData A B) w s=
      barnesKernelLog (A:Multiset ℂ) (B:Multiset ℂ) w s := by
  simp [meijerGKernelLog,meijerHypergeomData,barnesKernelLog,gammaProduct,shiftParameters,
    List.map_map, ←List.map_take, ←List.map_drop, List.prod_inv, Function.comp_def, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm]

/-- Divergent-series regimes use actual Barnes convergence, never the totalized native sum. -/
@[dlmf 16.18.E1]
theorem generalizedBarnes_meijerG (A B : List ℂ) (hA : LowerParametersRegular (A:Multiset ℂ))
    (hB : LowerParametersRegular (B:Multiset ℂ)) {w v : ℂ} {L : MeijerGContour}
    (hL : L.Admissible (meijerHypergeomData A B))
    (hw : MeijerGContourRegion (meijerHypergeomData A B) L.kind w)
    (hBarnes : HasBarnesValueLog (A:Multiset ℂ) (B:Multiset ℂ) L.path w v) :
    v=gammaProduct (B:Multiset ℂ)/gammaProduct (A:Multiset ℂ)*meijerGLog
        (meijerHypergeomData A B) w := by
  let P := meijerHypergeomData A B
  set K : ℝ → ℂ := fun t => deriv L.path t * meijerGKernelLog P w (L.path t)
  have hK : Integrable K := integrable_meijerG_contour hL hw
  have hv : MeijerGHasValueLog P w ((2 * π * I)⁻¹ * ∫ t : ℝ, K t) := ⟨L, hL, hw, hK, rfl⟩
  have hBarnes' := hBarnes
  unfold HasBarnesValueLog at hBarnes'
  simp_rw [← meijer_hypergeometric_kernel] at hBarnes'
  obtain ⟨u, r, hu, hr, hur⟩ := hBarnes'
  obtain ⟨u', r', hu', hr', hur'⟩ := DLMF.Core.hasIntegralWholeLine_of_integrable hK
  have heq : ∫ t : ℝ, K t =
      2 * π * I * gammaProduct (A:Multiset ℂ) / gammaProduct (B:Multiset ℂ) * v := by
    rw [← hur', ← tendsto_nhds_unique hu.tendsto hu'.tendsto,
      ← tendsto_nhds_unique hr.tendsto hr'.tendsto, hur]
  rw [meijerGLog_eq_of_value hv, heq]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, I_ne_zero, gammaProduct_ne_zero hA, gammaProduct_ne_zero hB]

/-- Inversion of the argument, DLMF 16.19.1: `G(1/z; a; b) = G(z; 1 - b; 1 - a)` with `m` and `n`
exchanged, in the logarithmic variable (`z = e^w`), wherever both integrals converge. -/
@[dlmf 16.19.E1]
theorem meijerG_inversion {P : MeijerGParameters} {w : ℂ} (h : MeijerGConvergesLog P (-w))
    (hdual : MeijerGConvergesLog P.dual w) : meijerGLog P (-w)=meijerGLog P.dual w := by
  exact meijerG_contour_independent (meijerGHasValueLog_dual (meijerGLog_has_value h))
    (meijerGLog_has_value hdual)

/-- Parameter shift, DLMF 16.19.2: `z^μ G(z; a; b) = G(z; a + μ; b + μ)` at `z = e^w`, wherever both
integrals converge. -/
@[dlmf 16.19.E2]
theorem meijerG_parameter_shift {P : MeijerGParameters} (μ : ℂ) {w : ℂ}
    (h : MeijerGConvergesLog P w) (hshift : MeijerGConvergesLog (P.shift μ) w) :
    Complex.exp (μ*w)*meijerGLog P w=meijerGLog (P.shift μ) w := by
  exact meijerG_contour_independent (meijerGHasValueLog_shift μ (meijerGLog_has_value h))
    (meijerGLog_has_value hshift)

/-- Cancellation of a parameter pair, DLMF 16.19.3: adding the same parameter `a` to the upper and
lower lists (as `cancelExtension a`) does not change `G(e^w)`, wherever both integrals converge. -/
@[dlmf 16.19.E3]
theorem meijerG_cancel_parameter {P : MeijerGParameters} (a : ℂ) {w : ℂ}
    (h : MeijerGConvergesLog P w) (hext : MeijerGConvergesLog (P.cancelExtension a) w) :
    meijerGLog (P.cancelExtension a) w=meijerGLog P w := by
  have hp : (P.cancelExtension a).p = P.p + 1 := by
    simp [MeijerGParameters.cancelExtension, MeijerGParameters.p]
  have hq : (P.cancelExtension a).q = P.q + 1 := by
    simp [MeijerGParameters.cancelExtension, MeijerGParameters.q]
  have hn : (P.cancelExtension a).n = P.n + 1 := rfl
  have hm : (P.cancelExtension a).m = P.m := rfl
  obtain ⟨v, L, hadm, hreg, hint, hv⟩ := hext
  obtain ⟨_, L', hadm', hreg', _, _⟩ := h
  have hP := hadm'.1
  have hmp : P.m ≤ P.b.length := hP.1
  have htake : (P.cancelExtension a).b.take P.m = P.b.take P.m := by
    simp [MeijerGParameters.cancelExtension, List.take_append_of_le_length hmp]
  have hdrop : (P.cancelExtension a).b.drop P.m = P.b.drop P.m ++ [a] := by
    simp [MeijerGParameters.cancelExtension, List.drop_append_of_le_length hmp]
  have hup {b : ℂ} (hb : b ∈ P.a.take P.n) :
      b ∈ (P.cancelExtension a).a.take (P.cancelExtension a).n := by
    simpa [MeijerGParameters.cancelExtension] using List.mem_cons_of_mem a hb
  have hva : L.Admissible P := by
    refine ⟨hP, hadm.2.1, ⟨?_, fun b hb => hadm.2.2.1.2 b (hup hb)⟩,
      ⟨?_, fun b hb => hadm.2.2.2.2 b (hup hb)⟩⟩
    · rw [← htake]
      exact hadm.2.2.1.1
    · rw [← htake]
      exact hadm.2.2.2.1
  have hpq : 0 < P.p + P.q := by
    have hm' : P.m ≤ P.q := hP.1
    have hn' : P.n ≤ P.p := hP.2.1
    cases hk : L'.kind <;> simp only [MeijerGContourRegion, hk] at hreg' <;> omega
  have hvr : MeijerGContourRegion P L.kind w := by
    cases hk : L.kind <;> simp only [MeijerGContourRegion, hk, hp, hq, hn, hm] at hreg ⊢
    · push_cast at hreg
      refine ⟨by omega, lt_of_lt_of_eq hreg.2 ?_⟩
      ring
    · rcases hreg with hlt | ⟨heq, -, hwre⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega, hwre⟩
    · rcases hreg with hlt | ⟨heq, -, hwre⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega, hwre⟩
  have hK (t : ℝ) : meijerGKernelLog (P.cancelExtension a) w (L.path t) =
      meijerGKernelLog P w (L.path t) := by
    have hne : Gamma (1 - a + L.path t) ≠ 0 := by
      intro hzero
      obtain ⟨k, hk⟩ := (Gamma_eq_zero_iff _).mp hzero
      apply hadm.2.2.1.2 a (by simp [MeijerGParameters.cancelExtension]) k t
      linear_combination hk
    simp only [meijerGKernelLog, hn, hm, htake, hdrop]
    simp only [MeijerGParameters.cancelExtension, List.take_succ_cons, List.drop_succ_cons,
      List.map_cons, List.map_append, List.prod_append, List.prod_cons, List.map_nil,
      List.prod_nil, mul_one]
    let extra := Gamma (1 - a + L.path t)
    let bottomNumerator := ((P.b.take P.m).map fun b => Gamma (b - L.path t)).prod
    let topNumerator := ((P.a.take P.n).map fun b => Gamma (1 - b + L.path t)).prod
    let bottomDenominator := ((P.b.drop P.m).map fun b => (Gamma (1 - b + L.path t))⁻¹).prod
    let topDenominator := ((P.a.drop P.n).map fun b => (Gamma (b - L.path t))⁻¹).prod
    let exponential := Complex.exp (L.path t * w)
    change bottomNumerator * (extra * topNumerator) * (bottomDenominator * extra⁻¹) *
      topDenominator * exponential =
        bottomNumerator * topNumerator * bottomDenominator * topDenominator * exponential
    calc
      _ = (extra * extra⁻¹) *
          (bottomNumerator * topNumerator * bottomDenominator * topDenominator * exponential) :=
        by ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]
  have hv' : MeijerGHasValueLog P w v := by
    refine ⟨L, hva, hvr, ?_, ?_⟩
    · simpa only [hK] using hint
    · simpa only [hK] using hv
  exact (meijerGLog_eq_of_value ⟨L, hadm, hreg, hint, hv⟩).trans
    (meijerGLog_eq_of_value hv').symm

/-- Lowering the first parameter changes the associated upper pole family. -/
private theorem meijer_lowerFirst_topPole {P : MeijerGParameters} (hP : P.Valid)
    (hn : 0 < P.n) {a : ℂ} (ha : a ∈ P.lowerFirst.a.take P.n) (k : ℕ) :
    ∃ b ∈ P.a.take P.n, ∃ j : ℕ, a - 1 - (k : ℂ) = b - 1 - (j : ℂ) := by
  obtain ⟨A, B, m, n⟩ := P
  cases n with
  | zero => simp at hn
  | succ n =>
    cases A with
    | nil => simp [MeijerGParameters.Valid, MeijerGParameters.p] at hP
    | cons h A =>
      simp only [MeijerGParameters.lowerFirst, List.modify_zero_cons, List.take_succ_cons,
        List.mem_cons] at ha
      rcases ha with rfl | ha
      · refine ⟨h, by simp, k + 1, ?_⟩
        push_cast
        ring
      · exact ⟨a, by simpa only [List.take_succ_cons] using List.mem_cons_of_mem h ha, k, rfl⟩

/-- The prescribed contour remains admissible for the lowered parameter. -/
private theorem meijer_lowerFirst_admissible {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hP : P.lowerFirst.Valid) (hn : 0 < P.n) :
    L.Admissible P.lowerFirst := by
  refine ⟨hP, hL.2.1, ⟨hL.2.2.1.1, ?_⟩, ⟨hL.2.2.2.1, ?_⟩⟩
  · intro a ha k t
    obtain ⟨b, hb, j, he⟩ := meijer_lowerFirst_topPole hL.1 hn ha k
    exact he ▸ hL.2.2.1.2 b hb j t
  · intro a ha k
    obtain ⟨b, hb, j, he⟩ := meijer_lowerFirst_topPole hL.1 hn ha k
    exact he ▸ hL.2.2.2.2 b hb j

/-- Lowering the first parameter preserves the stated contour region. -/
private theorem meijer_lowerFirst_region {P : MeijerGParameters} {kind : MeijerContourKind}
    {w : ℂ} (h : MeijerGContourRegion P kind w) :
    MeijerGContourRegion P.lowerFirst kind w := by
  have hp : P.lowerFirst.p = P.p := by
    simp [MeijerGParameters.p, MeijerGParameters.lowerFirst]
  cases kind <;> simpa only [MeijerGContourRegion, hp, show P.lowerFirst.q = P.q from rfl,
    show P.lowerFirst.m = P.m from rfl, show P.lowerFirst.n = P.n from rfl] using h

/-- The lowered parameter kernel is related by Gamma recurrence. -/
private theorem meijer_lowerFirst_kernel {P : MeijerGParameters} {L : MeijerGContour}
    (hL : L.Admissible P) (hn : 0 < P.n) (w : ℂ) (t : ℝ) :
    meijerGKernelLog P.lowerFirst w (L.path t) =
      (1 - P.a[0]! + L.path t) * meijerGKernelLog P w (L.path t) := by
  obtain ⟨A, B, m, n⟩ := P
  cases n with
  | zero => simp at hn
  | succ n =>
    cases A with
    | nil =>
      have h := hL.1.2.1
      simp [MeijerGParameters.p] at h
    | cons a A =>
      let s := L.path t
      have ha : a ∈ (a :: A).take (n + 1) := by simp
      have hne : 1 - a + s ≠ 0 := by
        intro he
        apply hL.2.2.1.2 a ha 0 t
        push_cast
        dsimp only [s] at he
        linear_combination he
      have hGamma : Gamma (1 - (a - 1) + s) = (1 - a + s) * Gamma (1 - a + s) := by
        rw [show 1 - (a - 1) + s = (1 - a + s) + 1 by ring]
        exact Gamma_add_one _ hne
      simp only [MeijerGParameters.lowerFirst, meijerGKernelLog, List.modify_zero_cons,
        List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.prod_cons,
        List.getElem!_cons_zero, ← show s = L.path t from rfl, hGamma]
      ring

/-- The displayed plus-sign recurrence requires the first upper parameter in the numerator block. -/
@[dlmf 16.19.E5]
theorem meijerG_log_derivative {P : MeijerGParameters} (hn : 0<P.n) {w : ℂ}
    (h : MeijerGConvergesLog P w) (hl : MeijerGConvergesLog P.lowerFirst w) :
    deriv (meijerGLog P) w=meijerGLog P.lowerFirst w+(P.a[0]!-1)*meijerGLog P w := by
  obtain ⟨_, L, hL, hr, hI, -⟩ := h
  obtain ⟨_, _, hL', _, _, _⟩ := hl
  have hLa := meijer_lowerFirst_admissible hL hL'.1 hn
  have hra := meijer_lowerFirst_region hr
  have hIa := integrable_meijerG_contour hLa hra
  have hd := (hasDerivAt_meijerGLog_of_contour hL hr).deriv
  have hK (t : ℝ) : L.path t * (deriv L.path t * meijerGKernelLog P w (L.path t)) =
      deriv L.path t * meijerGKernelLog P.lowerFirst w (L.path t) +
        (P.a[0]! - 1) * (deriv L.path t * meijerGKernelLog P w (L.path t)) := by
    rw [meijer_lowerFirst_kernel hL hn w t]
    ring
  rw [hd, show (fun t => L.path t * (deriv L.path t * meijerGKernelLog P w (L.path t))) =
    (fun t => deriv L.path t * meijerGKernelLog P.lowerFirst w (L.path t) +
      (P.a[0]! - 1) * (deriv L.path t * meijerGKernelLog P w (L.path t))) from funext hK,
    integral_add hIa (hI.const_mul _), integral_const_mul,
    meijerGLog_eq_of_value ⟨L, hLa, hra, hIa, rfl⟩,
    meijerGLog_eq_of_value ⟨L, hL, hr, hI, rfl⟩]
  ring

/-- Exact Fubini certificate for beta convolution. It states the actual joint integrability,
contour separation, and inner beta conditions omitted from the short DLMF formula. -/
@[expose]
def MeijerGBetaCertificate (P : MeijerGParameters) (w a b : ℂ) (L : MeijerGContour) : Prop :=
  L.Admissible P ∧ L.Admissible (P.betaExtension a b) ∧
  MeijerGContourRegion P L.kind w ∧ MeijerGContourRegion (P.betaExtension a b) L.kind w ∧
  0<(a-b).re ∧ (∀ u : ℝ,a.re-1<(L.path u).re) ∧
  (∀ t∈Ioo (0:ℝ) 1,MeijerGContourRegion P L.kind (w+Real.log t)) ∧
  IntegrableOn (fun p : ℝ×ℝ => (p.1:ℂ)^(-a)*((1-p.1:ℝ):ℂ)^(a-b-1)*
    deriv L.path p.2*meijerGKernelLog P (w+Real.log p.1) (L.path p.2)) (Ioo (0:ℝ) 1×ˢuniv)

/-- The beta extension introduces a Gamma ratio in the kernel. -/
private theorem meijerG_betaExtension_kernel (P : MeijerGParameters)
    (hm : P.m ≤ P.b.length) (a b w s : ℂ) :
    meijerGKernelLog (P.betaExtension a b) w s =
      (Gamma (1 - a + s) / Gamma (1 - b + s)) * meijerGKernelLog P w s := by
  have ht : (P.b ++ [b]).take P.m = P.b.take P.m := List.take_append_of_le_length hm
  have hd : (P.b ++ [b]).drop P.m = P.b.drop P.m ++ [b] :=
    List.drop_append_of_le_length hm
  simp only [meijerGKernelLog, MeijerGParameters.betaExtension, ht, hd, List.take_succ_cons,
    List.drop_succ_cons, List.map_cons, List.map_append, List.prod_append, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one, div_eq_mul_inv]
  ring

/-- Adding logarithmic arguments separates an exponential factor. -/
private theorem meijerGKernelLog_add_argument (P : MeijerGParameters) (w v s : ℂ) :
    meijerGKernelLog P (w + v) s = meijerGKernelLog P w s * Complex.exp (s * v) := by
  simp only [meijerGKernelLog, mul_add, Complex.exp_add, mul_assoc]

/-- Beta convolution, DLMF 16.19.6: under the integrability certificate `MeijerGBetaCertificate`,
`t ↦ t^(-a) (1 - t)^(a-b-1) G(t e^w)` is integrable on `(0, 1)` and its integral is `Γ(a - b)`
times the Meijer G function with the parameter extension `betaExtension a b`. -/
@[dlmf 16.19.E6]
theorem meijerG_beta_convolution {P : MeijerGParameters} {w a b : ℂ} {L : MeijerGContour}
    (h : MeijerGBetaCertificate P w a b L) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(-a)*((1-t:ℝ):ℂ)^(a-b-1)*
      meijerGLog P (w+Real.log t)) (Ioo (0:ℝ) 1) ∧
    (∫ t in (0:ℝ)..1,(t:ℂ)^(-a)*((1-t:ℝ):ℂ)^(a-b-1)*meijerGLog P (w+Real.log t))=
      Gamma (a-b)*meijerGLog (P.betaExtension a b) w := by
  obtain ⟨hL, hE, hR, hRE, hpos, hline, hreg, hI⟩ := h
  let S := Ioo (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict S
  let N := (2 * (π : ℂ) * I)⁻¹
  let B (t : ℝ) := (t : ℂ) ^ (-a) * ((1 - t : ℝ) : ℂ) ^ (a - b - 1)
  let J (p : ℝ × ℝ) := B p.1 * deriv L.path p.2 *
    meijerGKernelLog P (w + Real.log p.1) (L.path p.2)
  let K (p : ℝ × ℝ) := N * J p
  let F (t : ℝ) := B t * meijerGLog P (w + Real.log t)
  have hJ : Integrable J (μ.prod volume) := by
    change Integrable J (((volume : Measure ℝ).restrict S).prod volume)
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
      Measure.restrict_univ]
    exact hI
  have hK : Integrable K (μ.prod volume) := hJ.const_mul N
  have hKF : (fun t : ℝ => ∫ u : ℝ, K (t, u)) =ᵐ[μ] F := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Ioo)] with t ht
    have hr := hreg t ht
    have hG := meijerGLog_eq_of_value
      ⟨L, hL, hr, integrable_meijerG_contour hL hr, rfl⟩
    change (∫ u : ℝ, K (t, u)) = B t * meijerGLog P (w + Real.log t)
    rw [hG]
    change (∫ u : ℝ, K (t, u)) = B t * (N * ∫ u : ℝ,
      deriv L.path u * meijerGKernelLog P (w + Real.log t) (L.path u))
    rw [← mul_assoc, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by dsimp only [K, J]; ring
  refine ⟨hK.integral_prod_left.congr hKF, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  change (∫ t : ℝ, F t ∂μ) = Gamma (a - b) * meijerGLog (P.betaExtension a b) w
  rw [← integral_congr_ae hKF,
    integral_integral_swap (f := fun t u => K (t, u)) hK]
  have hku (u : ℝ) :
      (∫ t : ℝ, K (t, u) ∂μ) = Gamma (a - b) *
        (N * (deriv L.path u * meijerGKernelLog (P.betaExtension a b) w (L.path u))) := by
    let s := L.path u
    let X := 1 - a + s
    let Y := a - b
    let A := N * deriv L.path u * meijerGKernelLog P w s
    let f (t : ℝ) := (t : ℂ) ^ (X - 1) * (1 - (t : ℂ)) ^ (Y - 1)
    have hX : 0 < X.re := by
      have hh := hline u
      simp only [X, s, add_re, sub_re, one_re] at hh ⊢
      linarith
    have hY : 0 < Y.re := hpos
    have he (t : ℝ) (ht : t ∈ S) : K (t, u) = A * f t := by
      have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have hpow : (t : ℂ) ^ (-a) * Complex.exp (s * (Real.log t : ℂ)) = (t : ℂ) ^ (X - 1) := by
        rw [ofReal_log ht.1.le, mul_comm s, ← cpow_def_of_ne_zero ht₀ s,
          ← cpow_add _ _ ht₀]
        congr 1
        dsimp only [X]
        ring
      calc
        _ = A * (((t : ℂ) ^ (-a) * Complex.exp (s * (Real.log t : ℂ))) *
            (1 - (t : ℂ)) ^ (Y - 1)) := by
          simp only [K, J, B, A, s, Y, meijerGKernelLog_add_argument, ofReal_sub, ofReal_one]
          ring
        _ = _ := by rw [hpow]
    have ht : (∫ t : ℝ, K (t, u) ∂μ) = A * betaIntegral X Y := by
      change (∫ t in S, K (t, u)) = A * betaIntegral X Y
      rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo he
    rw [ht, betaIntegral_eq_Gamma_mul_div _ _ hX hY,
      meijerG_betaExtension_kernel P hL.1.1]
    simp only [X, Y, A, s, div_eq_mul_inv]
    rw [show 1 - a + L.path u + (a - b) = 1 - b + L.path u by ring]
    ring
  have he : (fun u : ℝ => ∫ t : ℝ, K (t, u) ∂μ) =
      fun u => Gamma (a - b) * (N *
        (deriv L.path u * meijerGKernelLog (P.betaExtension a b) w (L.path u))) := funext hku
  rw [he, integral_const_mul, integral_const_mul,
    meijerGLog_eq_of_value ⟨L, hE, hRE, integrable_meijerG_contour hE hRE, rfl⟩]

/-- Coefficients of a product of Euler operators, as ordinary-derivative polynomials. -/
@[expose]
def meijerThetaCoeff : List ℂ→ℕ→ℂ[X]
  | [],k => if k=0 then 1 else 0
  | a::A,k => X*(meijerThetaCoeff A k).derivative-C a*meijerThetaCoeff A k+
      if k=0 then 0 else X*meijerThetaCoeff A (k-1)

/-- Ordinary-derivative coefficients of the displayed Meijer equation. -/
@[expose]
def meijerODECoeff (P : MeijerGParameters) (k : ℕ) : ℂ[X] :=
  C (meijerParity P)*X*meijerThetaCoeff (P.a.map (·-1)) k-meijerThetaCoeff P.b k

/-- Fuchs's finite-point criterion, stated through actual analytic removable extensions. -/
@[expose]
def MeijerRegularSingularAt (P : MeijerGParameters) (z : ℂ) : Prop :=
  let N := max P.p P.q
  0<N ∧ (meijerODECoeff P N).eval z=0 ∧ ∀ k<N,∃ f : ℂ→ℂ,AnalyticAt ℂ f z ∧
    f=ᶠ[𝓝[≠] z] (fun u => (u-z)^(N-k)*(meijerODECoeff P k).eval u/(meijerODECoeff P N).eval u)

/-- Irregular means singular and not Fuchs regular for this ordinary differential equation. -/
@[expose]
def MeijerIrregularSingularAt (P : MeijerGParameters) (z : ℂ) : Prop :=
  (meijerODECoeff P (max P.p P.q)).eval z=0 ∧ ¬MeijerRegularSingularAt P z

/-- Euler-operator product coefficients vanish above the number of factors. -/
private lemma meijerThetaCoeff_eq_zero_of_length_lt (A : List ℂ) :
    ∀ k, A.length < k → meijerThetaCoeff A k = 0 := by
  induction A with
  | nil => intro k hk; simp [meijerThetaCoeff]; omega
  | cons a A ih =>
    intro k hk
    simp only [List.length_cons] at hk
    have h1 := ih k (by omega)
    have h2 := ih (k-1) (by omega)
    simp [meijerThetaCoeff, h1, h2]

/-- The top Euler-operator product coefficient is the monomial `X^length`. -/
private lemma meijerThetaCoeff_length (A : List ℂ) :
    meijerThetaCoeff A A.length = X ^ A.length := by
  induction A with
  | nil => simp [meijerThetaCoeff]
  | cons a A ih =>
    have h1 := meijerThetaCoeff_eq_zero_of_length_lt A (A.length + 1) (by omega)
    simp [meijerThetaCoeff, h1, ih, pow_succ, mul_comm]

/-- The order of the Meijer G equation, DLMF §16.21: its coefficient polynomials vanish beyond
order `max(p, q)`, and the leading one is `-X^q` for `p < q`, `±X^(p+1)` for `p > q` and
`(±X - 1) X^p` for `p = q`, the sign being `(-1)^(p-m-n)`. -/
@[dlmf 16.21]
theorem meijerG_equation_order (P : MeijerGParameters) :
    (∀ k : ℕ,max P.p P.q<k→meijerODECoeff P k=0) ∧
    meijerODECoeff P (max P.p P.q)=
      if P.p<P.q then -(X:ℂ[X])^P.q else if P.q<P.p then
        C (meijerParity P)*X^(P.p+1) else (C (meijerParity P)*X-1)*X^P.p := by
  have hA : ∀ k, P.p < k → meijerThetaCoeff (P.a.map (·-1)) k = 0 := fun k hk =>
    meijerThetaCoeff_eq_zero_of_length_lt _ k (by simpa [MeijerGParameters.p] using hk)
  have hB : ∀ k, P.q < k → meijerThetaCoeff P.b k = 0 := fun k hk =>
    meijerThetaCoeff_eq_zero_of_length_lt _ k (by simpa [MeijerGParameters.q] using hk)
  have hA' : meijerThetaCoeff (P.a.map (·-1)) P.p = X ^ P.p := by
    simpa [MeijerGParameters.p] using meijerThetaCoeff_length (P.a.map (·-1))
  have hB' : meijerThetaCoeff P.b P.q = X ^ P.q := meijerThetaCoeff_length P.b
  refine ⟨fun k hk => ?_, ?_⟩
  · simp [meijerODECoeff, hA k (by omega), hB k (by omega)]
  · split_ifs with h1 h2
    · rw [max_eq_right h1.le]; simp [meijerODECoeff, hA _ h1, hB']
    · rw [max_eq_left h2.le]; simp [meijerODECoeff, hB _ h2, hA', pow_succ]; ring
    · have : P.p = P.q := by omega
      rw [this, max_self]; rw [← this]
      simp [meijerODECoeff, hA', this ▸ hB']; ring

/-- Each Euler-operator product coefficient is a constant multiple of `X^k`. -/
private lemma exists_meijerThetaCoeff_eq_C_mul_X_pow (A : List ℂ) :
    ∀ k, ∃ c : ℂ, meijerThetaCoeff A k = C c * X ^ k := by
  induction A with
  | nil => intro k; refine ⟨if k = 0 then 1 else 0, ?_⟩; by_cases hk : k = 0 <;>
           simp [meijerThetaCoeff, hk]
  | cons a A ih =>
    intro k
    obtain ⟨c, hc⟩ := ih k
    rcases k with _ | k
    · refine ⟨-a * c, ?_⟩
      simp [meijerThetaCoeff, hc]
    · obtain ⟨c', hc'⟩ := ih k
      refine ⟨c * (k + 1) - a * c + c', ?_⟩
      simp only [meijerThetaCoeff, hc, hc', Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
      simp only [map_add, map_sub, map_mul, pow_succ]
      push_cast
      simp only [map_add, map_one, map_natCast]
      ring

/-- The integer parity sign squares to one. -/
private lemma meijerParity_sq (P : MeijerGParameters) : meijerParity P ^ 2 = 1 := by
  unfold meijerParity
  rw [← zpow_natCast, ← zpow_mul]
  rw [mul_comm, zpow_mul]; norm_num

/-- Each Meijer ODE coefficient has the form `ε u c₁ u^k - c₂ u^k`. -/
private lemma exists_eval_meijerODECoeff_eq (P : MeijerGParameters) (k : ℕ) :
    ∃ c₁ c₂ : ℂ, ∀ u : ℂ, (meijerODECoeff P k).eval u =
      meijerParity P * u * c₁ * u ^ k - c₂ * u ^ k := by
  obtain ⟨c₁, h₁⟩ := exists_meijerThetaCoeff_eq_C_mul_X_pow (P.a.map (·-1)) k
  obtain ⟨c₂, h₂⟩ := exists_meijerThetaCoeff_eq_C_mul_X_pow P.b k
  refine ⟨c₁, c₂, fun u => ?_⟩
  simp [meijerODECoeff, h₁, h₂]; ring

/-- The integer parity sign is nonzero. -/
private lemma meijerParity_ne_zero (P : MeijerGParameters) : meijerParity P ≠ 0 := by
  intro h; have := meijerParity_sq P; rw [h] at this; norm_num at this

/-- For `p ≤ q` and `q > 0`, zero is a regular singular point of the Meijer equation. -/
private lemma meijerRegularSingularAt_zero (P : MeijerGParameters) (hpq : P.p ≤ P.q)
    (hq : 0 < P.q) :
    MeijerRegularSingularAt P 0 := by
  have hN : max P.p P.q = P.q := max_eq_right hpq
  obtain ⟨-, hord⟩ := meijerG_equation_order P
  have hpar := meijerParity_ne_zero P
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨c₁, c₂, h⟩ := exists_eval_meijerODECoeff_eq P (max P.p P.q)
    rw [h]; rw [hN]; simp [zero_pow hq.ne']
  · intro k hk
    rw [hN] at hk ⊢
    obtain ⟨c₁, c₂, h⟩ := exists_eval_meijerODECoeff_eq P k
    rw [← hN, hord, hN]
    rcases lt_or_eq_of_le hpq with hlt | heq
    · refine ⟨fun u => -(meijerParity P * u * c₁ - c₂), by fun_prop, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu : u ≠ 0 := hu
      simp only [hlt, ite_true, h, sub_zero, eval_neg, eval_pow, eval_X]
      have : u ^ (P.q - k) * u ^ k = u ^ P.q := by rw [← pow_add]; congr 1; omega
      field_simp
      linear_combination (meijerParity P * u * c₁ - c₂) * this
    · have h1 : ¬ P.p < P.q := by omega
      have h2 : ¬ P.q < P.p := by omega
      refine ⟨fun u => (meijerParity P * u * c₁ - c₂) / (meijerParity P * u - 1),
        AnalyticAt.div (by fun_prop) (by fun_prop) (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu : u ≠ 0 := hu
      simp only [h1, h2, ite_false, h, sub_zero, eval_mul, eval_sub, eval_C, eval_X, eval_one,
        eval_pow]
      rw [heq]
      have : u ^ (P.q - k) * u ^ k = u ^ P.q := by rw [← pow_add]; congr 1; omega
      by_cases hd : meijerParity P * u - 1 = 0
      · simp [hd]
      · field_simp
        linear_combination (-(meijerParity P * u * c₁ - c₂)) * this

/-- For `p < q`, the dual Meijer G equation (the inversion `z ↦ 1/z`) has an irregular
singularity at zero, i.e. the original equation is irregular at infinity. -/
private lemma meijerIrregularSingularAt_dual_zero {P : MeijerGParameters} (hpq : P.p ≤ P.q)
    (hq : 0 < P.q) (hlt : P.p < P.q) : MeijerIrregularSingularAt P.dual 0 := by
  have hdp : P.dual.p = P.q := by
    simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]
  have hdq : P.dual.q = P.p := by
    simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]
  have hN : max P.dual.p P.dual.q = P.q := by rw [hdp, hdq]; exact max_eq_left hpq
  obtain ⟨-, hordd⟩ := meijerG_equation_order P.dual
  have hpard := meijerParity_ne_zero P.dual
  refine ⟨?_, ?_⟩
  · obtain ⟨c₁, c₂, h⟩ := exists_eval_meijerODECoeff_eq P.dual (max P.dual.p P.dual.q)
    rw [h, hN]; simp [zero_pow hq.ne']
  · rintro ⟨-, -, hk⟩
    obtain ⟨f, hf, hfeq⟩ := hk P.p (by rw [hN]; exact hlt)
    obtain ⟨c, hc⟩ := exists_meijerThetaCoeff_eq_C_mul_X_pow (P.dual.a.map (·-1)) P.p
    have hb : meijerThetaCoeff P.dual.b P.p = X ^ P.p := by
      have := meijerThetaCoeff_length P.dual.b
      simpa [MeijerGParameters.dual, MeijerGParameters.p] using this
    have hcN : meijerODECoeff P.dual (max P.dual.p P.dual.q) =
        C (meijerParity P.dual) * X ^ (P.q + 1) := by
      rw [hordd]
      split_ifs <;> first | omega | rw [hdp]
    rw [hcN] at hfeq
    have hev : ∀ᶠ u in 𝓝[≠] (0:ℂ), u⁻¹ = meijerParity P.dual * (c - f u) := by
      filter_upwards [hfeq, self_mem_nhdsWithin] with u hu hu0
      have hu0 : u ≠ 0 := hu0
      rw [hu]
      simp only [meijerODECoeff, hc, hb, sub_zero, eval_mul, eval_sub, eval_C, eval_X,
        eval_pow, hN]
      have hpow : u ^ (P.q - P.p) * u ^ P.p = u ^ P.q := by
        rw [← pow_add]; congr 1; omega
      have hd2 : meijerParity P.dual ^ 2 = 1 := meijerParity_sq P.dual
      field_simp
      linear_combination (u * c * meijerParity P.dual - 1) * u * hpow
    have ht : Tendsto (fun u : ℂ => ‖meijerParity P.dual * (c - f u)‖) (𝓝[≠] 0)
        (𝓝 ‖meijerParity P.dual * (c - f 0)‖) :=
      ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_sub c
        |>.const_mul _).norm
    have hinf := tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)
    have := hinf.congr' (hev.mono fun u hu => by rw [hu])
    exact not_tendsto_atTop_of_tendsto_nhds ht this

/-- For `p = q`, the Meijer G equation has a regular singularity at the parity point
`(-1)^{p-m-n}`. -/
private lemma meijerRegularSingularAt_parity {P : MeijerGParameters} (hpq : P.p ≤ P.q)
    (hq : 0 < P.q) (heq : P.p = P.q) : MeijerRegularSingularAt P (meijerParity P) := by
  have hpar := meijerParity_ne_zero P
  have hsq := meijerParity_sq P
  obtain ⟨-, hord⟩ := meijerG_equation_order P
  have hN : max P.p P.q = P.q := max_eq_right hpq
  have hcN : ∀ u, (meijerODECoeff P (max P.p P.q)).eval u =
      meijerParity P * (u - meijerParity P) * u ^ P.q := by
    intro u
    rw [hord]
    split_ifs <;> try omega
    rw [heq]
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_pow]
    linear_combination u ^ P.q * hsq
  refine ⟨by omega, by rw [hcN]; ring, ?_⟩
  intro k hk
  rw [hN] at hk
  refine ⟨fun u => (u - meijerParity P) ^ (P.q - k - 1) * (meijerODECoeff P k).eval u /
    (meijerParity P * u ^ P.q), AnalyticAt.div ((by fun_prop : AnalyticAt ℂ
      (fun u : ℂ => (u - meijerParity P) ^ (P.q - k - 1)) _).mul
        ((meijerODECoeff P k).differentiable.analyticAt _)) (by fun_prop)
      (mul_ne_zero hpar (pow_ne_zero _ hpar)), ?_⟩
  have hne : ∀ᶠ u in 𝓝[≠] (meijerParity P), u ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hpar)
  filter_upwards [hne, self_mem_nhdsWithin] with u hu0 hu1
  have hu1 : u - meijerParity P ≠ 0 := sub_ne_zero.mpr hu1
  rw [hcN, hN]
  have hpow : (u - meijerParity P) ^ (P.q - k) =
      (u - meijerParity P) ^ (P.q - k - 1) * (u - meijerParity P) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp

/-- Inversion represents infinity; the two source singularity regimes are retained. -/
@[dlmf 16.21]
theorem meijerG_singularities {P : MeijerGParameters} (hpq : P.p≤P.q) (hq : 0<P.q) :
    MeijerRegularSingularAt P 0 ∧
    (P.p<P.q→MeijerIrregularSingularAt P.dual 0) ∧
    (P.p=P.q→MeijerRegularSingularAt P (meijerParity P) ∧ MeijerRegularSingularAt P.dual 0) ∧
    (∀ z : ℂ,z≠0→(P.p=P.q→z≠meijerParity P)→
      (meijerODECoeff P (max P.p P.q)).eval z≠0) := by
  have hdp : P.dual.p = P.q := by
    simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]
  have hdq : P.dual.q = P.p := by
    simp [MeijerGParameters.dual, MeijerGParameters.p, MeijerGParameters.q]
  have hsq := meijerParity_sq P
  obtain ⟨-, hord⟩ := meijerG_equation_order P
  refine ⟨meijerRegularSingularAt_zero P hpq hq, fun hlt => ?_, fun heq => ⟨?_, ?_⟩, ?_⟩
  · exact meijerIrregularSingularAt_dual_zero hpq hq hlt
  · exact meijerRegularSingularAt_parity hpq hq heq
  · exact meijerRegularSingularAt_zero P.dual (by omega) (by omega)
  · intro z hz hzp
    rcases lt_or_eq_of_le hpq with hlt | heq
    · rw [hord]; simp [hlt, hz]
    · rw [hord]
      split_ifs <;> try omega
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_pow]
      refine mul_ne_zero ?_ (pow_ne_zero _ hz)
      intro h0
      apply hzp heq
      linear_combination meijerParity P * h0 - z * hsq

/-- The normalized G expression has the prescribed removable hypergeometric origin. -/
@[dlmf 16.18.E1]
theorem meijer_hypergeometric_origin (A B : List ℂ) : meijerHypergeomBranch A B 0=1 := by
  simp [meijerHypergeomBranch]

/-- Degree zero of the acquired Askey-Gasper polynomial, including alpha=-1. -/
@[dlmf 16.23.E1]
theorem askey_gasper_degree_zero (α x : ℝ) : askeyGasperPolynomial 0 α x=1 := by
  simp [askeyGasperPolynomial]

/-- Inversion of the ordered parameter blocks is an involution. -/
theorem meijer_parameter_dual_involutive (P : MeijerGParameters) : P.dual.dual=P := by
  cases P
  simp [MeijerGParameters.dual,List.map_map]

/-- Relative contamination by a dominating mode diverges in either integration direction.
This is the analytical instability behind the intermediate-solution warning in DLMF16.25. -/
@[dlmf 16.25]
theorem intermediate_solution_instability {ι : Type*} {L R : Filter ι} {u v w : ι→ℂ}
    (hfast : Tendsto (fun i => ‖w i/v i‖) L atTop)
    (hslow : Tendsto (fun i => ‖u i/v i‖) R atTop)
    {ε η : ℂ} (hε : ε≠0) (hη : η≠0) :
    Tendsto (fun i => ‖(v i+ε*w i-v i)/v i‖) L atTop ∧
    Tendsto (fun i => ‖(v i+η*u i-v i)/v i‖) R atTop := by
  constructor
  · simpa only [add_sub_cancel_left,mul_div_assoc,norm_mul] using
      hfast.const_mul_atTop (norm_pos_iff.mpr hε)
  · simpa only [add_sub_cancel_left,mul_div_assoc,norm_mul] using
      hslow.const_mul_atTop (norm_pos_iff.mpr hη)

end DLMF.Hypergeometric
