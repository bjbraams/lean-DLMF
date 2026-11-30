/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.Basic
import DLMFMathlib.Analysis.Distribution.Barrelled
import DLMFMathlib.Analysis.LocallyConvex.CompactConvergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import DLMFMathlib.Analysis.Distribution.IteratedLineDeriv
import DLMFMathlib.Analysis.Distribution.Stieltjes
import DLMFMathlib.Analysis.Distribution.JumpDerivatives
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import DLMFMathlib.Analysis.Fourier.Sign
import DLMFMathlib.Analysis.Integral.HilbertRegularization

/-!
# Derivatives, jumps and the distributions `x₊^α` (DLMF §1.16(i)–(iv))

Distributional derivatives, the Heaviside and sign functions, products, Stieltjes measures and
`x₊^α`. Sequential distribution convergence uses TauCeti's Fréchet fixed-support spaces and
Mathlib's native test-function topology, Banach–Steinhaus theorem and Ascoli theorem, through
the generic support modules. Test-function derivatives use TauCeti's
`TestFunction.lineDerivOp_one_apply_eq_deriv` and `coe_iterate_lineDerivOp_one`.

## Main results

* `distribIterDeriv_apply` (1.16.9) and `distribIterDeriv_delta_apply` (1.16.12).
* `smoothMul_apply` (1.16.6), `distrib_tendsto_iff` (1.16.7).
* `deriv_heaviside` (1.16.15), `deriv_heaviside_shift` (1.16.16), `stieltjes_eq_deriv`
  (1.16.9_5), `delta_not_regular` (§1.16(iii)).
* `iterDeriv_piecewise`: the jump formula (1.16.17–1.16.18).
* `deriv_xPlusRpow` (1.16.20) and its iterate `distribIterDeriv_xPlusRpow`,
  `xPlusDistrib_eq_iterDeriv` (1.16.21),
  `factorial_smul_xPlusDistrib` (1.16.23).
* `sign_eq_two_mul_heaviside_sub_one` (1.16.44), `deriv_sign` (1.16.45).

## Implementation notes

Distributions on the line are Mathlib's `𝓓'(Ω, ℝ)` (real test functions); `lineDistrib f`
is the regular distribution of `f`.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions SchwartzMap FourierTransform LineDeriv

namespace DLMF.AlgebraicAnalytic

/-! ## §1.16(ii): derivatives of distributions -/

section Deriv

variable {Ω : TopologicalSpace.Opens ℝ} {F : Type*} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- DLMF 1.16.9: `⟨Λ^{(k)}, φ⟩ = (-1)^k ⟨Λ, φ^{(k)}⟩`, with `φ^{(k)}` the `k`-fold
derivative of the test function (as an element of `𝓓(Ω, ℝ)`; its values are
`iteratedDeriv k φ`, `TestFunction.coe_iterate_lineDerivOp_one`). The case `k = 1` is 1.16.8,
Mathlib's `Distribution.lineDerivOp_apply_apply`. -/
@[dlmf 1.16.E9]
theorem distribIterDeriv_apply (k : ℕ) (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    distribIterDeriv k T φ =
      ((-1 : ℝ) ^ k) • T ((fun ψ : 𝓓(Ω, ℝ) => ∂_{(1 : ℝ)} ψ)^[k] φ) := by
  induction k generalizing T with
  | zero => simp [distribIterDeriv]
  | succ k ih =>
    have h : distribIterDeriv (k + 1) T = distribIterDeriv k (∂_{(1 : ℝ)} T) := by
      simp only [distribIterDeriv, Function.iterate_succ_apply]
    rw [h, ih, Distribution.lineDerivOp_apply_apply, map_neg, smul_neg,
      Function.iterate_succ_apply' (fun ψ : 𝓓(Ω, ℝ) => ∂_{(1 : ℝ)} ψ) k φ, pow_succ,
      mul_neg_one, neg_smul]

/-- DLMF 1.16.12: `⟨δ_{x₀}^{(n)}, φ⟩ = (-1)^n φ^{(n)}(x₀)` (Mathlib's real `Distribution.delta`
on an open set `Ω` of the line, 1.16.11). -/
@[dlmf 1.16.E12]
theorem distribIterDeriv_delta_apply (n : ℕ) (x₀ : ℝ) (φ : 𝓓(Ω, ℝ)) :
    distribIterDeriv n (Distribution.delta x₀ : 𝓓'(Ω, ℝ)) φ =
      (-1 : ℝ) ^ n * iteratedDeriv n ⇑φ x₀ := by
  rw [distribIterDeriv_apply, Distribution.delta_apply,
    TestFunction.coe_iterate_lineDerivOp_one, ← iteratedDeriv_eq_iterate,
    smul_eq_mul]

end Deriv

/-! ## §1.16(iv): the Heaviside function -/

/-- The shifted Heaviside function `H(x - x₀)` is the indicator function of `(x₀, ∞)`. -/
private lemma heaviside_sub_eq_indicator (x₀ : ℝ) :
    (fun x => heaviside (x - x₀)) = (Ioi x₀).indicator (fun _ => (1 : ℝ)) := by
  ext x
  simp [heaviside, Set.indicator, sub_pos]

/-- The shifted Heaviside function `H(x - x₀)` is locally integrable. -/
private lemma locallyIntegrable_heaviside_sub (x₀ : ℝ) :
    LocallyIntegrable (fun x => heaviside (x - x₀)) volume := by
  rw [heaviside_sub_eq_indicator]
  exact (locallyIntegrable_const 1).indicator measurableSet_Ioi

/-- `∫ φ'(x) H(x - x₀) dx = -φ(x₀)` for a test function `φ` on the line. -/
private lemma integral_deriv_mul_heaviside_sub (x₀ : ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    ∫ x, deriv ⇑φ x * heaviside (x - x₀) = -φ x₀ := by
  have hd : ContDiff ℝ 1 ⇑φ := φ.contDiff.of_le (by simp)
  have hφ' : Continuous (deriv ⇑φ) := hd.continuous_deriv le_rfl
  have hcs : HasCompactSupport (deriv ⇑φ) := φ.hasCompactSupport.deriv
  have h1 : (fun x => deriv ⇑φ x * heaviside (x - x₀)) =
      (Ioi x₀).indicator (deriv ⇑φ) := by
    ext x; simp [heaviside, Set.indicator, sub_pos]
  rw [h1, integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto (f := ⇑φ) (m := 0)
      φ.continuous.continuousWithinAt
      (fun x _ => (hd.differentiable (by norm_num) x).hasDerivAt)
      (hφ'.integrable_of_hasCompactSupport hcs).integrableOn
      ((φ.hasCompactSupport.is_zero_at_infty).mono_left atTop_le_cocompact)]
  ring

/-- DLMF 1.16.16: `D H(x - x₀) = δ_{x₀}` as distributions on the line. -/
@[dlmf 1.16.E16]
theorem deriv_heaviside_shift (x₀ : ℝ) :
    ∂_{(1 : ℝ)} (lineDistrib fun x => heaviside (x - x₀)) = Distribution.delta x₀ := by
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, lineDistrib,
    Distribution.ofFun_apply ((locallyIntegrable_heaviside_sub x₀).locallyIntegrableOn _),
    Distribution.delta_apply]
  simp only [FunLike.coe_neg, Pi.neg_apply, funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ),
    smul_eq_mul, neg_mul,
    integral_neg, integral_deriv_mul_heaviside_sub, neg_neg]

/-- DLMF 1.16.15: `D H = δ` as distributions on the line. -/
@[dlmf 1.16.E15]
theorem deriv_heaviside :
    ∂_{(1 : ℝ)} (lineDistrib heaviside) = Distribution.delta 0 := by
  simpa using deriv_heaviside_shift 0

/-! ## §1.16(viii): the sign function -/

/-- DLMF 1.16.44: `sign x = 2H(x) - 1` for `x ≠ 0` (`Real.sign`). -/
@[dlmf 1.16.E44]
theorem sign_eq_two_mul_heaviside_sub_one {x : ℝ} (hx : x ≠ 0) :
    Real.sign x = 2 * heaviside x - 1 := by
  rcases hx.lt_or_gt with h | h
  · simp [Real.sign_of_neg h, heaviside, not_lt.mpr h.le]
  · simp [Real.sign_of_pos h, heaviside, h]; norm_num

/-- The distributional derivative of a constant vanishes. -/
private lemma lineDerivOp_lineDistrib_const (c : ℝ) : ∂_{(1 : ℝ)} (lineDistrib fun _ => c) = 0 := by
  ext φ
  have hd : ContDiff ℝ 1 ⇑φ := φ.contDiff.of_le (by simp)
  rw [Distribution.lineDerivOp_apply_apply, lineDistrib,
    Distribution.ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
  simp only [FunLike.coe_neg, Pi.neg_apply, funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ),
    smul_eq_mul, neg_mul,
    integral_neg, integral_mul_const, zero_apply, neg_eq_zero,
    mul_eq_zero]
  left
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (hd.differentiable (by norm_num) x).hasDerivAt)
    ((hd.continuous_deriv le_rfl).integrable_of_hasCompactSupport φ.hasCompactSupport.deriv)
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)

/-- DLMF 1.16.45: `sign' = 2H' = 2δ` in the sense of distributions on the line. -/
@[dlmf 1.16.E45]
theorem deriv_sign : ∂_{(1 : ℝ)} (lineDistrib Real.sign) = (2 : ℝ) • Distribution.delta 0 := by
  have hae : Real.sign =ᵐ[volume] fun x => (2 : ℝ) * heaviside (x - 0) - 1 := by
    filter_upwards [(compl_mem_ae_iff.mpr (measure_singleton 0) : ({0}ᶜ : Set ℝ) ∈ ae volume)]
      with x hx
    simpa using sign_eq_two_mul_heaviside_sub_one (x := x) hx
  have h2 : lineDistrib Real.sign =
      (2 : ℝ) • lineDistrib (fun x => heaviside (x - 0)) - lineDistrib (fun _ => (1 : ℝ)) := by
    have e : (fun x => (2 : ℝ) * heaviside (x - 0) - 1) =
        (2 : ℝ) • (fun x => heaviside (x - 0)) + -(fun _ => (1 : ℝ)) := by
      ext; simp [sub_eq_add_neg]
    rw [lineDistrib, Distribution.ofFun_congr_ae (ae_restrict_of_ae hae), e,
      Distribution.ofFun_add
        (((locallyIntegrable_heaviside_sub 0).smul (2 : ℝ)).locallyIntegrableOn _)
        ((locallyIntegrable_const (1 : ℝ)).neg.locallyIntegrableOn _),
      Distribution.ofFun_smul, Distribution.ofFun_neg, sub_eq_add_neg]
    rfl
  rw [h2, sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg,
    LineDeriv.lineDerivOp_smul, deriv_heaviside_shift, lineDerivOp_lineDistrib_const,
        neg_zero, add_zero]

/-! ## §1.16(i): products, convergence, Stieltjes measures -/

/-- DLMF 1.16.6: `⟨αΛ, φ⟩ = ⟨Λ, αφ⟩` for a smooth `α`. -/
@[dlmf 1.16.E6]
theorem smoothMul_apply {Ω : TopologicalSpace.Opens ℝ} {α : ℝ → ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (T : 𝓓'(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) :
    smoothMul hα T φ =
      T (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hα φ) := rfl

/-- DLMF 1.16.7: a sequence of distributions converges in `𝓓'` (Mathlib's topology of
compact convergence on `𝓓(Ω, ℝ)`) if and only if `⟨Λₙ, φ⟩ → ⟨Λ, φ⟩` for every test
function (L. Schwartz, *Théorie des distributions*, Ch. III, Thm. XIII; the direction `→` is
continuity of evaluation, the converse uses the Banach–Steinhaus theorem on the barrelled
space `𝓓(Ω)`). -/
@[dlmf 1.16.E7]
theorem distrib_tendsto_iff {Ω : TopologicalSpace.Opens ℝ} (T : ℕ → 𝓓'(Ω, ℝ))
    (T₀ : 𝓓'(Ω, ℝ)) :
    Tendsto T atTop (𝓝 T₀) ↔ ∀ φ : 𝓓(Ω, ℝ), Tendsto (fun n => T n φ) atTop (𝓝 (T₀ φ)) := by
  exact CompactConvergenceCLM.tendsto_atTop_iff_forall_apply T T₀

/-- DLMF 1.16.9_5: `μ_α = Dα`: the distributional derivative of a Stieltjes function `α`
(nondecreasing, right continuous, hence locally integrable) is its Lebesgue–Stieltjes
measure (1.16.3_5). With `α = H(· - x₀)` this is 1.16.16 (`deriv_heaviside_shift`). -/
@[dlmf 1.16.E9_5]
theorem stieltjes_eq_deriv (α : StieltjesFunction ℝ) :
    stieltjesDistribution ⊤ α = ∂_{(1 : ℝ)} (lineDistrib ⇑α) := by
  ext φ
  rw [stieltjesDistribution, Distribution.ofFun_apply
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _),
    Distribution.lineDerivOp_apply_apply, lineDistrib,
    Distribution.ofFun_apply (α.mono.locallyIntegrable.locallyIntegrableOn _)]
  simp only [FunLike.coe_neg, Pi.neg_apply, funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ),
    smul_eq_mul, neg_mul,
    integral_neg, mul_one]
  simpa only [mul_comm, neg_neg] using
    (congrArg Neg.neg (α.integral_mul_deriv_eq_neg
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport)).symm

/-- §1.16(ii): if the Lebesgue–Stieltjes measure of `α` is absolutely continuous with density
`w` (`dα = w dx`), then `Dα = Λ_w`. -/
@[dlmf 1.16.ii]
theorem deriv_stieltjes_of_density (α : StieltjesFunction ℝ) {w : ℝ → ℝ}
    (hw : α.measure = volume.withDensity fun x => ENNReal.ofReal (w x))
    (hw0 : ∀ x, 0 ≤ w x) (hwi : LocallyIntegrable w volume) :
    ∂_{(1 : ℝ)} (lineDistrib ⇑α) = lineDistrib w := by
  rw [← stieltjes_eq_deriv]
  ext φ
  rw [stieltjesDistribution, Distribution.ofFun_apply
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _), lineDistrib,
    Distribution.ofFun_apply (hwi.locallyIntegrableOn _)]
  simp only [smul_eq_mul, mul_one]
  rw [hw, integral_withDensity_eq_integral_toReal_smul₀
    hwi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, mul_comm]

/-- §1.16(iii): the Dirac delta distribution is singular: it is not `Λ_f` for any locally
integrable `f`. -/
@[dlmf 1.16.iii]
theorem delta_not_regular :
    ¬ ∃ f : ℝ → ℝ, LocallyIntegrable f volume ∧ lineDistrib f = Distribution.delta 0 := by
  rintro ⟨f, hf, he⟩
  have hz : ∀ᵐ x : ℝ, x ∈ ({0}ᶜ : Set ℝ) → f x = 0 := by
    refine isClosed_singleton.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn _) ?_
    intro g hgd hgc hgs
    let φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
      ⟨g, hgd, hgc, subset_univ _⟩
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hgs h (mem_singleton 0))
    have hh := congrArg (fun T : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) => T φ) he
    rw [lineDistrib, Distribution.ofFun_apply (hf.locallyIntegrableOn _),
      Distribution.delta_apply] at hh
    simpa [φ, hg0] using hh
  have hfae : f =ᵐ[volume] 0 := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hz, hne] with x hx hx0
    exact hx hx0
  have hzdis : lineDistrib f = 0 := by
    rw [lineDistrib, Distribution.ofFun_congr_ae (by simpa using hfae), Distribution.ofFun_zero]
  obtain ⟨g, hgs, hgc, hgd, -, hg0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (s := (univ : Set ℝ)) (x := 0) (Filter.univ_mem)
  let φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := ⟨g, hgd, hgc, hgs⟩
  have hh := congrArg (fun T : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) => T φ)
    (he.symm.trans hzdis)
  simp [Distribution.delta_apply, φ, hg0] at hh

/-! ## §1.16(iv): jumps and the distributions `x₊^α` -/

/-- DLMF 1.16.17–1.16.18 (jump formula): let `f` agree with the smooth function `g` on
`(x₀, ∞)` and with the smooth function `h` on `(-∞, x₀)` (so that `f` is smooth except at
`x₀` with one-sided derivatives of all orders, `f^{(n)}(x₀±)` being `g^{(n)}(x₀)` and
`h^{(n)}(x₀)`), and let `σₙ = f^{(n)}(x₀+) - f^{(n)}(x₀-)` (1.16.17). Then
`D^m f = f^{(m)} + σ₀ δ_{x₀}^{(m-1)} + ⋯ + σ_{m-1} δ_{x₀}` (1.16.18), where `f^{(m)}` is the
classical derivative off `x₀`. -/
@[dlmf 1.16.E17, dlmf 1.16.E18]
theorem iterDeriv_piecewise {f g h : ℝ → ℝ} {x₀ : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hfg : ∀ x, x₀ < x → f x = g x)
    (hfh : ∀ x, x < x₀ → f x = h x) (m : ℕ) (hm : 1 ≤ m) :
    distribIterDeriv m (lineDistrib f) =
      lineDistrib (fun x => if x₀ < x then iteratedDeriv m g x else iteratedDeriv m h x) +
      ∑ k ∈ Finset.range m, (iteratedDeriv k g x₀ - iteratedDeriv k h x₀) •
        distribIterDeriv (m - 1 - k) (Distribution.delta x₀) := by
  let p (n : ℕ) : ℝ → ℝ :=
    fun x => if x₀ < x then iteratedDeriv n g x else iteratedDeriv n h x
  have he : lineDistrib f = lineDistrib (p 0) := by
    apply Distribution.ofFun_congr_ae
    -- Identify the top open set with the whole line before removing the singleton.
    change f =ᵐ[volume.restrict Set.univ] p 0
    rw [Measure.restrict_univ]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ x₀ := by simp [ae_iff]
    filter_upwards [hne] with x hx
    dsimp [p]
    split_ifs with hlt
    · exact hfg x hlt
    · exact hfh x (lt_of_le_of_ne (le_of_not_gt hlt) hx)
  have hd (n : ℕ) : ∂_{(1 : ℝ)} (lineDistrib (p n)) =
      lineDistrib (p (n + 1)) + (iteratedDeriv n g x₀ - iteratedDeriv n h x₀) •
        Distribution.delta x₀ := by
    have hg' : ContDiff ℝ 1 (iteratedDeriv n g) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hg.of_le (by simp))).2
    have hh' : ContDiff ℝ 1 (iteratedDeriv n h) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp (hh.of_le (by simp))).2
    simpa only [p, lineDistrib, iteratedDeriv_succ] using
      Distribution.lineDerivOp_ofFun_piecewise hg' hh' x₀
  have hall (n : ℕ) :
      distribIterDeriv n (lineDistrib (p 0)) = lineDistrib (p n) +
        ∑ k ∈ Finset.range n, (iteratedDeriv k g x₀ - iteratedDeriv k h x₀) •
          distribIterDeriv (n - 1 - k) (Distribution.delta x₀) := by
    induction n with
    | zero => simp [distribIterDeriv]
    | succ n ih =>
      rw [show distribIterDeriv (n + 1) (lineDistrib (p 0)) =
        ∂_{(1 : ℝ)} (distribIterDeriv n (lineDistrib (p 0))) by
          simp only [distribIterDeriv, Function.iterate_succ_apply']]
      rw [ih, LineDeriv.lineDerivOp_add, hd]
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, distribIterDeriv,
        Function.iterate_zero, id_eq]
      have hs : ∂_{(1 : ℝ)}
          (∑ k ∈ Finset.range n, (iteratedDeriv k g x₀ - iteratedDeriv k h x₀) •
            (fun S : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) => ∂_{(1 : ℝ)} S)^[n - 1 - k]
              (Distribution.delta x₀)) =
          ∑ k ∈ Finset.range n, (iteratedDeriv k g x₀ - iteratedDeriv k h x₀) •
            (fun S : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) => ∂_{(1 : ℝ)} S)^[n - k]
              (Distribution.delta x₀) := by
        rw [LineDeriv.lineDerivOp_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [LineDeriv.lineDerivOp_smul]
        congr 1
        rw [← Function.iterate_succ_apply'
          (fun S : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ) => ∂_{(1 : ℝ)} S)]
        congr 2
        have hk' := Finset.mem_range.mp hk
        omega
      rw [hs]
      abel
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [he]
  exact hall (n + 1)

/-- `x₊^β` is locally integrable for `β > -1`. -/
private lemma locallyIntegrable_xPlusRpow {β : ℝ} (hβ : -1 < β) :
    LocallyIntegrable (xPlusRpow β) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hsub : K ⊆ Iic 0 ∪ Ioc 0 (max b 0) := by
    intro x hx
    rcases le_or_gt x 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (hb hx).trans (le_max_left _ _)⟩
  refine IntegrableOn.mono_set (integrableOn_union.mpr ⟨?_, ?_⟩) hsub
  · refine (integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp [xPlusRpow, not_lt.mpr (show x ≤ 0 from hx)]
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max b 0) hβ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)] at h
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp [xPlusRpow, hx.1]

/-- DLMF 1.16.20: `D x₊^α = α x₊^{α-1}` for `α > 0`, as distributions on the line. -/
@[dlmf 1.16.E20]
theorem deriv_xPlusRpow {α : ℝ} (hα : 0 < α) :
    ∂_{(1 : ℝ)} (lineDistrib (xPlusRpow α)) = α • lineDistrib (xPlusRpow (α - 1)) := by
  ext φ
  have hli := locallyIntegrable_xPlusRpow (show -1 < α by linarith)
  have hli' := locallyIntegrable_xPlusRpow (show -1 < α - 1 by linarith)
  have hd : ContDiff ℝ 1 ⇑φ := φ.contDiff.of_le (by simp)
  rw [Distribution.lineDerivOp_apply_apply, lineDistrib,
    Distribution.ofFun_apply (hli.locallyIntegrableOn _)]
  rw [_root_.smul_apply, lineDistrib,
    Distribution.ofFun_apply (hli'.locallyIntegrableOn _)]
  simp only [FunLike.coe_neg, Pi.neg_apply, funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ),
    smul_eq_mul, neg_mul,
    integral_neg]
  have h1 : (fun x => deriv ⇑φ x * xPlusRpow α x) =
      (Ioi 0).indicator (fun x => x ^ α * deriv ⇑φ x) := by
    ext x; by_cases hx : 0 < x <;> simp [xPlusRpow, Set.indicator, hx, mul_comm]
  have h2 : (fun x => φ x * xPlusRpow (α - 1) x) =
      (Ioi 0).indicator (fun x => x ^ (α - 1) * φ x) := by
    ext x; by_cases hx : 0 < x <;> simp [xPlusRpow, Set.indicator, hx, mul_comm]
  rw [h1, h2, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  have hcs : HasCompactSupport (fun x => x ^ α * φ x) := φ.hasCompactSupport.mul_left
  have hcont : Continuous (fun x => x ^ α * φ x) :=
    (Real.continuous_rpow_const hα.le).mul φ.continuous
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun x => x ^ α) (u' := fun x => α * x ^ (α - 1)) (v := ⇑φ) (v' := deriv ⇑φ)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx)))
    (fun x _ => (hd.differentiable (by norm_num) x).hasDerivAt)
    (((Real.continuous_rpow_const hα.le).mul
      (hd.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        φ.hasCompactSupport.deriv.mul_left).integrableOn
    (by
      have hI := hli'.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
      refine ((hI.const_mul α).integrableOn).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp [xPlusRpow, show (0 : ℝ) < x from hx]; ring)
    (by
      have := hcont.tendsto 0
      simp only [Real.zero_rpow hα.ne', zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds)
    ((hcs.is_zero_at_infty).mono_left atTop_le_cocompact)
  simp only [sub_zero, zero_sub] at hibp
  rw [hibp, neg_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  ring

/-- `D^k` commutes with scalar multiplication. -/
private lemma distribIterDeriv_smul (k : ℕ) (c : ℝ)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    distribIterDeriv k (c • T) = c • distribIterDeriv k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    simp only [distribIterDeriv, Function.iterate_succ_apply] at ih ⊢
    rw [LineDeriv.lineDerivOp_smul, ih]

/-- Iterated form of DLMF 1.16.20: `D^k x₊^{γ+k} = (γ+1)_k x₊^γ` for `γ > -1`. -/
theorem distribIterDeriv_xPlusRpow {γ : ℝ} (hγ : -1 < γ) (k : ℕ) :
    distribIterDeriv k (lineDistrib (xPlusRpow (γ + k))) =
      (ascPochhammer ℝ k).eval (γ + 1) • lineDistrib (xPlusRpow γ) := by
  induction k with
  | zero => simp [distribIterDeriv]
  | succ k ih =>
    have h : distribIterDeriv (k + 1) (lineDistrib (xPlusRpow (γ + ↑(k + 1)))) =
        distribIterDeriv k (∂_{(1 : ℝ)} (lineDistrib (xPlusRpow (γ + ↑(k + 1))))) := by
      simp only [distribIterDeriv, Function.iterate_succ_apply]
    rw [h, deriv_xPlusRpow (by push_cast; linarith), distribIterDeriv_smul,
      show γ + ↑(k + 1) - 1 = γ + k by push_cast; ring, ih, smul_smul, ascPochhammer_succ_eval]
    congr 1
    push_cast
    ring

/-- DLMF 1.16.21: for `α < -1` not an integer, `x₊^α = D^n x₊^{α+n} / (α+1)_n` for every
integer `n` with `α + n > -1` (the definition `xPlusDistrib` uses the least such `n`). -/
@[dlmf 1.16.E21]
theorem xPlusDistrib_eq_iterDeriv {α : ℝ} (hα : α < -1) (hαZ : ∀ m : ℤ, α ≠ m) (n : ℕ)
    (hn : -1 < α + n) :
    xPlusDistrib α = ((ascPochhammer ℝ n).eval (α + 1))⁻¹ •
      distribIterDeriv n (lineDistrib (xPlusRpow (α + n))) := by
  set n₀ := ⌊-α⌋₊ with hn₀
  have hfl : (n₀ : ℝ) ≤ -α := Nat.floor_le (by linarith)
  have hfl' : -α < n₀ + 1 := Nat.lt_floor_add_one _
  have hne : (n₀ : ℝ) ≠ -α := by
    intro h
    exact hαZ (-(n₀ : ℤ)) (by push_cast; linarith)
  have hγ : -1 < α + n₀ := by linarith
  have hnn : n₀ ≤ n := by
    have : (n₀ : ℝ) < n + 1 := by linarith [lt_of_le_of_ne hfl hne]
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnn
  have hnotint : ¬ ∃ m : ℕ, α = -1 - m := by
    rintro ⟨m, hm⟩
    exact hαZ (-1 - m) (by rw [hm]; push_cast; ring)
  rw [xPlusDistrib, ite_eq_right (by linarith), ite_eq_right hnotint, ← hn₀]
  have hsplit : distribIterDeriv (n₀ + k) (lineDistrib (xPlusRpow (α + ↑(n₀ + k)))) =
      distribIterDeriv n₀ (distribIterDeriv k (lineDistrib (xPlusRpow (α + n₀ + k)))) := by
    simp only [distribIterDeriv, Function.iterate_add_apply]
    push_cast
    rw [add_assoc]
  rw [hsplit, distribIterDeriv_xPlusRpow hγ k, distribIterDeriv_smul, smul_smul]
  congr 1
  have hmul := congrArg (Polynomial.eval (α + 1)) (ascPochhammer_mul (S := ℝ) n₀ k)
  rw [Polynomial.eval_mul, Polynomial.eval_comp] at hmul
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast] at hmul
  rw [← hmul, show α + n₀ + 1 = α + 1 + n₀ by ring]
  have h0 : (ascPochhammer ℝ k).eval (α + 1 + n₀) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, -, hj⟩
    exact hαZ (-1 - n₀ - j) (by push_cast; linarith)
  field_simp

/-- DLMF 1.16.23: `(-1)^n n! x₊^{-1-n} = D^{n+1} ln₊ x`, `n = 0, 1, 2, …`. -/
@[dlmf 1.16.E23]
theorem factorial_smul_xPlusDistrib (n : ℕ) :
    ((-1 : ℝ) ^ n * n.factorial) • xPlusDistrib (-1 - n) =
      distribIterDeriv (n + 1) (lineDistrib logPlus) := by
  have h1 : ¬ (-1 : ℝ) < -1 - n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h2 : ⌊(-1 : ℝ) - (-1 - n)⌋₊ = n := by simp
  have h3 : ∃ m : ℕ, (-1 - n : ℝ) = -1 - m := ⟨n, rfl⟩
  rw [xPlusDistrib, ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_left_of_eq_true _ _ (eq_true h3), h2, smul_smul]
  have h4 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h5 : ((-1 : ℝ) ^ n * n.factorial) * ((-1) ^ n / n.factorial) = 1 := by
    field_simp
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [h5, one_smul]

end DLMF.AlgebraicAnalytic
