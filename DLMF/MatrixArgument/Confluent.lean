/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.MatrixArgument.Basic
public import Mathlib.Analysis.Matrix.Order
import DLMF.MatrixArgument.Generalized
import DLMF.MatrixArgument.GeneralizedConfluence
import DLMF.MatrixArgument.MatrixIntegrals
import DLMF.MatrixArgument.GammaBeta.BetaIntegrals
import DLMF.MatrixArgument.GammaBeta.GammaIntegrals
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral
import DLMF.Gamma.Asymptotics.Stirling

/-!
# Confluent hypergeometric functions of matrix argument (DLMF §35.6)

Properties of the confluent hypergeometric functions `₁F₁(a; b; T)` and `Ψ(a; b; T)` of a real
symmetric matrix argument. The functions `matrixHypergeometric1F1 a b T` (DLMF 35.6.1),
`matrixKummerPsi a b T` (DLMF 35.6.2) and the Laguerre form `matrixLaguerreL γ ν T` (DLMF 35.6.3)
are defined in `DLMF.MatrixArgument.Basic`.

## Main results

* `matrixHypergeometric1F1_eq_tsum`: the zonal polynomial series for `₁F₁` (DLMF 35.6.1).
* `integrableOn_matrixKummerPsi`: absolute convergence of the integral defining `Ψ` (DLMF 35.6.2).
* `hasIntegralOn_matrixHypergeometric1F1`: the beta integral representation of `₁F₁` (DLMF 35.6.4).
* `hasIntegralOn_matrixHypergeometric1F1_laplace`,
  `hasIntegralOn_matrixHypergeometric1F1_convolution`: the Laplace transform and convolution
  formulas DLMF 35.6.5 and 35.6.6.
* `matrixHypergeometric1F1_kummer`: Kummer's transformation
  `₁F₁(a; b; T) = expTrace(T) ₁F₁(b - a; b; -T)` (DLMF 35.6.7).
* `hasIntegralOn_matrixKummerPsi_mellin`: the Mellin transform of `Ψ` (DLMF 35.6.8), by Fubini from
  DLMF 35.3.8.
* `tendsto_matrixHypergeometric1F1_matrixBesselA`, `tendsto_matrixKummerPsi_matrixBesselB`: the
  confluence limits to the Bessel functions `A_ν` and `B_ν` (DLMF 35.6.9 and 35.6.10).

## Implementation notes

Where DLMF evaluates `₁F₁` at a product `SX` with `X ∈ Ω`, the statements use
`X^{1/2} S X^{1/2}`, which has the same eigenvalues. DLMF §35.6(iv) cites references only.
-/

public noncomputable section

open MeasureTheory Matrix Finset Filter
open scoped Nat MatrixOrder Topology

namespace DLMF.MatrixArgument

/-- DLMF 35.6.1: `₁F₁(a; b; T) = ∑_{k=0}^∞ (1/k!) ∑_{|κ|=k} [a]_κ / [b]_κ Z_κ(T)`. -/
@[dlmf 35.6.E1]
theorem matrixHypergeometric1F1_eq_tsum {m : ℕ} (a b : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) :
    matrixHypergeometric1F1 a b T = ∑' k : ℕ, (1 / (k ! : ℂ)) * ∑ κ ∈ partitions m k,
      partitionalShiftedFactorial a κ / partitionalShiftedFactorial b κ *
        (zonalPolynomial κ T : ℂ) := by
  simp [matrixHypergeometric1F1, matrixHypergeometricPFQ]

/-- For `m = 1`, `₁F₁(a; b; t) = ∑_k (a)_k / (b)_k t^k / k!`, Kummer's series (DLMF 13.2.2). -/
private lemma matrixHypergeometric1F1_fin_one (a b : ℂ) (T : Matrix (Fin 1) (Fin 1) ℝ) :
    matrixHypergeometric1F1 a b T = ∑' k : ℕ, (1 / (k ! : ℂ)) *
      ((ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval b * ((T 0 0 : ℂ) ^ k)) := by
  rw [matrixHypergeometric1F1, matrixHypergeometricPFQ_fin_one]
  simp

/-- DLMF 35.6.2: the integral defining `Ψ(a; b; T)` converges absolutely for `ℜa > (m-1)/2`
and `T ∈ Ω`. -/
@[dlmf 35.6.E2]
theorem integrableOn_matrixKummerPsi {m : ℕ} {a : ℂ} (b : ℂ) (ha : ((m : ℝ) - 1) / 2 < a.re)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef) :
    IntegrableOn (fun X : SymMatrix m =>
        (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
          (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2)))
      (posDefCone m) (TauCeti.symmetricLebesgue m) := by
  have hmeas : Measurable (fun X : SymMatrix m =>
        (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
          (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2))) := by
    unfold expTrace
    refine ((Complex.measurable_ofReal.comp ?_).mul
      ((Complex.measurable_ofReal.comp continuous_subtype_val.matrix_det.measurable).pow_const
        _)).mul ((Complex.measurable_ofReal.comp
          (continuous_const.add continuous_subtype_val).matrix_det.measurable).pow_const _)
    exact Real.measurable_exp.comp
      (continuous_const.matrix_mul continuous_subtype_val).neg.matrix_trace.measurable
  obtain ⟨ε, hε, hTε⟩ := exists_posDef_sub_smul_one hT
  set c : ℝ := (b - a - ((m : ℂ) + 1) / 2).re with hc
  have hre : (a - ((m : ℂ) + 1) / 2).re = a.re - ((m : ℝ) + 1) / 2 := by simp
  -- pointwise facts on the cone
  have hfacts : ∀ X : SymMatrix m, (X : Matrix (Fin m) (Fin m) ℝ).PosDef →
      ‖(expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
          (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2))‖ =
        (X : Matrix (Fin m) (Fin m) ℝ).det ^ (a.re - ((m : ℝ) + 1) / 2) *
          Real.exp (-(T * (X : Matrix (Fin m) (Fin m) ℝ)).trace) *
          (1 + (X : Matrix (Fin m) (Fin m) ℝ)).det ^ c := by
    intro X hX
    have hX1 : (1 + (X : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.add hX
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hX.det_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hX1.det_pos, hre, ← hc]
    unfold expTrace
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Matrix.trace_neg]
    ring
  have hone : ∀ X : SymMatrix m, (X : Matrix (Fin m) (Fin m) ℝ).PosDef →
      1 ≤ (1 + (X : Matrix (Fin m) (Fin m) ℝ)).det := by
    intro X hX
    rw [det_one_add_eq_prod_eigenvalues hX.isHermitian]
    exact Finset.one_le_prod₀ fun i _ => by
      have := (hX.eigenvalues_pos i).le; linarith
  by_cases hc0 : c ≤ 0
  · have hint := Matrix.PosDef.integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul hT ha
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (TauCeti.measurableSet_posDefMatrix m)] with X hX
    have hX : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
    rw [hfacts X hX]
    have h1 : (1 + (X : Matrix (Fin m) (Fin m) ℝ)).det ^ c ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hone X hX) hc0
    calc _ ≤ (X : Matrix (Fin m) (Fin m) ℝ).det ^ (a.re - ((m : ℝ) + 1) / 2) *
          Real.exp (-(T * (X : Matrix (Fin m) (Fin m) ℝ)).trace) * 1 :=
          mul_le_mul_of_nonneg_left h1
            (mul_nonneg (Real.rpow_nonneg hX.det_pos.le _) (Real.exp_pos _).le)
      _ = _ := mul_one _
  · push Not at hc0
    set δ : ℝ := min 1 (ε / c) with hδ
    have hδpos : 0 < δ := lt_min one_pos (div_pos hε hc0)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hcδ : c * δ ≤ ε := by
      have := min_le_right 1 (ε / c)
      rw [← hδ] at this
      calc c * δ ≤ c * (ε / c) := mul_le_mul_of_nonneg_left this hc0.le
        _ = ε := by field_simp
    have hint := Matrix.PosDef.integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul hTε ha
    refine (hint.const_mul (δ ^ (-((m : ℝ) * c)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (TauCeti.measurableSet_posDefMatrix m)] with X hX
    have hX : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
    rw [hfacts X hX]
    set A : Matrix (Fin m) (Fin m) ℝ := (X : Matrix (Fin m) (Fin m) ℝ)
    have htrX : 0 ≤ A.trace := by
      rw [hX.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ => by simpa using (hX.eigenvalues_pos i).le
    have hdet1 : (1 + A).det ≤ (δ⁻¹) ^ m * Real.exp (δ * A.trace) := by
      rw [det_one_add_eq_prod_eigenvalues hX.isHermitian, hX.isHermitian.trace_eq_sum_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id, Finset.mul_sum, Real.exp_sum]
      have hc' : (δ⁻¹) ^ m = ∏ _i : Fin m, δ⁻¹ := by simp
      rw [hc', ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => by have := (hX.eigenvalues_pos i).le; linarith)
        fun i _ => ?_
      have h1 := Real.add_one_le_exp (δ * hX.isHermitian.eigenvalues i)
      rw [le_inv_mul_iff₀ hδpos]
      nlinarith [h1, (hX.eigenvalues_pos i).le]
    have hpow : (1 + A).det ^ c ≤ δ ^ (-((m : ℝ) * c)) * Real.exp (ε * A.trace) := by
      calc (1 + A).det ^ c ≤ ((δ⁻¹) ^ m * Real.exp (δ * A.trace)) ^ c :=
            Real.rpow_le_rpow (by linarith [hone X hX]) hdet1 hc0.le
        _ = δ ^ (-((m : ℝ) * c)) * Real.exp (c * δ * A.trace) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
              inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
              hδpos.le, Real.rpow_neg hδpos.le]
            ring_nf
        _ ≤ _ := by
            gcongr
    have htr : -((T - ε • (1 : Matrix (Fin m) (Fin m) ℝ)) * A).trace =
        -(T * A).trace + ε * A.trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul]
      ring
    rw [htr, Real.exp_add]
    calc A.det ^ (a.re - ((m : ℝ) + 1) / 2) * Real.exp (-(T * A).trace) * (1 + A).det ^ c
        ≤ A.det ^ (a.re - ((m : ℝ) + 1) / 2) * Real.exp (-(T * A).trace) *
            (δ ^ (-((m : ℝ) * c)) * Real.exp (ε * A.trace)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_nonneg hX.det_pos.le _) (Real.exp_pos _).le)
      _ = _ := by ring

/-- DLMF 35.6.4: for `ℜa, ℜ(b - a) > (m-1)/2` and `T ∈ 𝓢`,
`₁F₁(a; b; T) = B_m(a, b - a)⁻¹ ∫_{0<X<I} expTrace(TX) |X|^{a-(m+1)/2} |I - X|^{b-a-(m+1)/2} dX`,
stated as: the integral converges and equals `B_m(a, b - a) ₁F₁(a; b; T)`. -/
@[dlmf 35.6.E4]
theorem hasIntegralOn_matrixHypergeometric1F1 {m : ℕ} {a b : ℂ} (ha : ((m : ℝ) - 1) / 2 < a.re)
    (hba : ((m : ℝ) - 1) / 2 < (b - a).re) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) :
    HasIntegralOn (m := m) (matrixInterval 0 1)
      (fun X => (expTrace (T * X) : ℂ) * ((X.det : ℂ) ^ (a - ((m : ℂ) + 1) / 2)) *
        (((1 - X).det : ℂ) ^ (b - a - ((m : ℂ) + 1) / 2)))
      (multivariateBeta m a (b - a) * matrixHypergeometric1F1 a b T) := by
  sorry

/-- DLMF 35.6.5: for `T > S`, `ℜb > (m-1)/2`,
`∫_Ω expTrace(-TX) |X|^{b-(m+1)/2} ₁F₁(a; b; SX) dX = Γ_m(b) |I - ST⁻¹|^{-a} |T|^{-b}`.
`S ∈ 𝓢` and `T ∈ Ω` (needed for `|T|^{-b}`) are made explicit. -/
@[dlmf 35.6.E5]
theorem hasIntegralOn_matrixHypergeometric1F1_laplace {m : ℕ} (a : ℂ) {b : ℂ}
    (hb : ((m : ℝ) - 1) / 2 < b.re)
    {S T : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsHermitian) (hT : T.PosDef) (hTS : (T - S).PosDef) :
    HasIntegralOn (posDefCone m)
      (fun X => (expTrace (-(T * X)) : ℂ) * ((X.det : ℂ) ^ (b - ((m : ℂ) + 1) / 2)) *
        matrixHypergeometric1F1 a b (CFC.sqrt X * S * CFC.sqrt X))
      (multivariateGamma m b * ((1 - S * T⁻¹).det : ℂ) ^ (-a) * (T.det : ℂ) ^ (-b)) := by
  sorry

/-- The Laplace transform of `₁F₁` (DLMF 35.6.5) for positive definite `T` and `T - S`,
with `ℜb > (m-1)/2`. This is stronger than DLMF, which assumes symmetry of `S`
explicitly. It follows here by subtracting the two positive definite matrices. -/
@[dlmf 35.6.E5 "stronger than DLMF: symmetry of S follows from the positivity hypotheses"]
theorem hasIntegralOn_matrixHypergeometric1F1_laplace' {m : ℕ} (a : ℂ) {b : ℂ}
    (hb : ((m : ℝ) - 1) / 2 < b.re)
    {S T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef) (hTS : (T - S).PosDef) :
    HasIntegralOn (posDefCone m)
      (fun X => (expTrace (-(T * X)) : ℂ) * ((X.det : ℂ) ^ (b - ((m : ℂ) + 1) / 2)) *
        matrixHypergeometric1F1 a b (CFC.sqrt X * S * CFC.sqrt X))
      (multivariateGamma m b * ((1 - S * T⁻¹).det : ℂ) ^ (-a) * (T.det : ℂ) ^ (-b)) := by
  have hS : S.IsHermitian := by
    simpa only [sub_sub_cancel] using hT.isHermitian.sub hTS.isHermitian
  exact hasIntegralOn_matrixHypergeometric1F1_laplace a hb hS hT hTS

/-- DLMF 35.6.6: for `ℜb₁, ℜb₂ > (m-1)/2` and `T ∈ Ω`,
`B_m(b₁, b₂) |T|^{b₁+b₂-(m+1)/2} ₁F₁(a₁ + a₂; b₁ + b₂; T) = ∫_{0<X<T} |X|^{b₁-(m+1)/2}
  ₁F₁(a₁; b₁; X) |T - X|^{b₂-(m+1)/2} ₁F₁(a₂; b₂; T - X) dX`. -/
@[dlmf 35.6.E6]
theorem hasIntegralOn_matrixHypergeometric1F1_convolution {m : ℕ} (a₁ a₂ : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ((m : ℝ) - 1) / 2 < b₁.re) (hb₂ : ((m : ℝ) - 1) / 2 < b₂.re)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.PosDef) :
    HasIntegralOn (matrixInterval 0 T)
      (fun X => ((X.det : ℂ) ^ (b₁ - ((m : ℂ) + 1) / 2)) * matrixHypergeometric1F1 a₁ b₁ X *
        (((T - X).det : ℂ) ^ (b₂ - ((m : ℂ) + 1) / 2)) * matrixHypergeometric1F1 a₂ b₂ (T - X))
      (multivariateBeta m b₁ b₂ * (T.det : ℂ) ^ (b₁ + b₂ - ((m : ℂ) + 1) / 2) *
        matrixHypergeometric1F1 (a₁ + a₂) (b₁ + b₂) T) := by
  sorry

/-- DLMF 35.6.7 (Kummer transformation): `₁F₁(a; b; T) = expTrace(T) ₁F₁(b - a; b; -T)` for
`T ∈ 𝓢`, when `Γ_m(b) ≠ 0`. -/
@[dlmf 35.6.E7]
theorem matrixHypergeometric1F1_kummer {m : ℕ} (a : ℂ) {b : ℂ} (hb : multivariateGamma m b ≠ 0)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) :
    matrixHypergeometric1F1 a b T = (expTrace T : ℂ) * matrixHypergeometric1F1 (b - a) b (-T) := by
  sorry

/-- For `x > 0`, the modulus of `x^q` is `x^{ℜq}`, as a complex number. -/
private lemma ofReal_norm_cpow_eq_cpow_re {x : ℝ} (hx : 0 < x) (q : ℂ) :
    (((‖(x : ℂ) ^ q‖ : ℝ)) : ℂ) = (x : ℂ) ^ ((q.re : ℝ) : ℂ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_cpow hx.le]

/-- DLMF 35.6.8: for `ℜa > ℜc + (m-1)/2 > m-1` and `ℜ(c - b) > -1`,
`∫_Ω |T|^{c-(m+1)/2} Ψ(a; b; T) dT
  = Γ_m(c) Γ_m(a - c) Γ_m(c - b + (m+1)/2) / (Γ_m(a) Γ_m(a - b + (m+1)/2))`. -/
@[dlmf 35.6.E8]
theorem hasIntegralOn_matrixKummerPsi_mellin {m : ℕ} {a b c : ℂ}
    (hac : c.re + ((m : ℝ) - 1) / 2 < a.re) (hc : (m : ℝ) - 1 < c.re + ((m : ℝ) - 1) / 2)
    (hcb : -1 < (c - b).re) :
    HasIntegralOn (posDefCone m)
      (fun T => ((T.det : ℂ) ^ (c - ((m : ℂ) + 1) / 2)) * matrixKummerPsi a b T)
      (multivariateGamma m c * multivariateGamma m (a - c) *
          multivariateGamma m (c - b + ((m : ℂ) + 1) / 2) /
        (multivariateGamma m a * multivariateGamma m (a - b + ((m : ℂ) + 1) / 2))) := by
  set ν := (TauCeti.symmetricLebesgue m).restrict (posDefCone m)
  have hmc : MeasurableSet (posDefCone m) := TauCeti.measurableSet_posDefMatrix m
  set p : ℂ := ((m : ℂ) + 1) / 2
  set α := a - c
  set β := c - b + p
  have hc' : ((m : ℝ) - 1) / 2 < c.re := by linarith
  have hα : ((m : ℝ) - 1) / 2 < α.re := by simp only [α, Complex.sub_re]; linarith
  have hpre : p.re = ((m : ℝ) + 1) / 2 := by simp [p]
  have hβ : ((m : ℝ) - 1) / 2 < β.re := by
    simp only [β, Complex.add_re, hpre]; linarith
  have hαβ : α + β = a - b + p := by simp only [α, β]; ring
  -- the double integrand, `X` first
  set w : SymMatrix m → ℂ := fun X => (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (a - p)) *
    (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (b - a - p)) with hw
  set f : SymMatrix m → SymMatrix m → ℂ := fun X T => w X *
    ((expTrace (-((X : Matrix (Fin m) (Fin m) ℝ) * (T : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
      (((T : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (c - p))) with hfdef
  have hfm : Measurable (Function.uncurry f) := by
    have hwm : Measurable w :=
      (measurable_det_cpow _).mul ((Complex.measurable_ofReal.comp
        (continuous_const.add continuous_subtype_val).matrix_det.measurable).pow_const _)
    have hXT : Measurable fun q : SymMatrix m × SymMatrix m =>
        (expTrace (-((q.1 : Matrix (Fin m) (Fin m) ℝ) *
            (q.2 : Matrix (Fin m) (Fin m) ℝ))) : ℂ) := by
      unfold expTrace
      exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        ((continuous_subtype_val.comp continuous_fst).matrix_mul
          (continuous_subtype_val.comp continuous_snd)).neg.matrix_trace.measurable)
    exact (hwm.comp measurable_fst).mul (hXT.mul ((measurable_det_cpow _).comp measurable_snd))
  have hinT : ∀ X ∈ posDefCone m, HasIntegralOn (posDefCone m)
      (fun T => (expTrace (-((X : Matrix (Fin m) (Fin m) ℝ) * T)) : ℂ) * ((T.det : ℂ) ^ (c - p)))
      (multivariateGamma m c * ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (-c)) :=
    fun X hX => hasIntegralOn_laplace_det_cpow hX hc'
  set c' : ℂ := (c.re : ℂ)
  have hc'' : ((m : ℝ) - 1) / 2 < c'.re := by simpa [c'] using hc'
  have hnormT : ∀ X T : SymMatrix m, T ∈ posDefCone m →
      ((‖f X T‖ : ℝ) : ℂ) = ((‖w X‖ : ℝ) : ℂ) *
        ((expTrace (-((X : Matrix (Fin m) (Fin m) ℝ) * (T : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
          (((T : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (c' - p))) := by
    intro X T hT
    have hT : (T : Matrix (Fin m) (Fin m) ℝ).PosDef := hT
    have hre : c' - p = (((c - p).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c', p]
    rw [hre]
    simp only [hfdef, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le, expTrace, Complex.ofReal_mul]
    rw [ofReal_norm_cpow_eq_cpow_re hT.det_pos]
  have hnormInt : ∀ X, X ∈ posDefCone m → ∫ T, ‖f X T‖ ∂ν =
      (((‖w X‖ : ℝ) : ℂ) *
        (multivariateGamma m c' * ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (-c'))).re := by
    intro X hX
    have h := (hasIntegralOn_posDefCone_const_mul (hasIntegralOn_laplace_det_cpow hX hc'')
      ((‖w X‖ : ℝ) : ℂ)).2
    rw [← setIntegral_congr_fun hmc (fun T hT => hnormT X T hT),
      integral_complex_ofReal] at h
    rw [← h, Complex.ofReal_re]
  set α' : ℂ := (α.re : ℂ)
  set β' : ℂ := (β.re : ℂ)
  have hα' : ((m : ℝ) - 1) / 2 < α'.re := by simpa [α'] using hα
  have hβ' : ((m : ℝ) - 1) / 2 < β'.re := by simpa [β'] using hβ
  have hfi : Integrable (Function.uncurry f) (ν.prod ν) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hmc] with X hX
      refine (((hinT X hX).1).const_mul (w X)).congr ?_
      exact Filter.Eventually.of_forall fun T => rfl
    · simp only [Function.uncurry_apply_pair]
      have hB := ((multivariateBeta_eq_integral_posDefCone hα' hβ').1.const_mul
        (multivariateGamma m c')).re
      refine hB.congr ?_
      filter_upwards [ae_restrict_mem hmc] with X hX
      rw [hnormInt X hX]
      have hX' : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
      have hd := hX'.det_pos
      have he := (Matrix.PosDef.one.add hX').det_pos
      have hne : ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hd.ne'
      change Complex.re _ = Complex.re _
      congr 1
      have hwn : ((‖w X‖ : ℝ) : ℂ) =
          ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ ((((a - p).re : ℝ)) : ℂ) *
          ((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ ((((b - a - p).re : ℝ)) : ℂ) := by
        simp only [hw, norm_mul, Complex.ofReal_mul]
        rw [ofReal_norm_cpow_eq_cpow_re hd, ofReal_norm_cpow_eq_cpow_re he]
      rw [hwn]
      have k1 : ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ ((((a - p).re : ℝ)) : ℂ) *
          ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (-c') =
          ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (α' - ((m : ℂ) + 1) / 2) := by
        rw [← Complex.cpow_add _ _ hne]
        congr 1
        apply Complex.ext
        · simp [α', α, c', p]; ring
        · simp [α', α, c', p]
      have k2 : (((b - a - p).re : ℝ) : ℂ) = -(α' + β') := by
        apply Complex.ext
        · simp [α', β', α, β, p]; ring
        · simp [α', β', α, β, p]
      rw [k2, ← k1]
      ring
  -- the `T`-integrals and the `X`-integrand
  have hinX : ∀ T : SymMatrix m, ((((T : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (c - p)) *
      matrixKummerPsi a b (T : Matrix (Fin m) (Fin m) ℝ)) =
      (multivariateGamma m a)⁻¹ * ∫ X, f X T ∂ν := by
    intro T
    unfold matrixKummerPsi
    rw [← integral_const_mul, ← integral_const_mul, one_div, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [hfdef, hw, expTrace]
    rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
    ring
  refine ⟨?_, ?_⟩
  · have := (hfi.integral_prod_right).const_mul (multivariateGamma m a)⁻¹
    refine Integrable.congr this (Filter.Eventually.of_forall fun T => ?_)
    exact (hinX T).symm
  · rw [show (∫ T in posDefCone m, (((T : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (c - p)) *
        matrixKummerPsi a b (T : Matrix (Fin m) (Fin m) ℝ) ∂TauCeti.symmetricLebesgue m) =
        ∫ T, (multivariateGamma m a)⁻¹ * ∫ X, f X T ∂ν ∂ν from
          integral_congr_ae (Filter.Eventually.of_forall hinX)]
    rw [integral_const_mul, (integral_integral_swap hfi).symm]
    have h2 : ∫ X, ∫ T, f X T ∂ν ∂ν = ∫ X, multivariateGamma m c *
        ((((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (α - ((m : ℂ) + 1) / 2)) *
          (((1 + (X : Matrix (Fin m) (Fin m) ℝ)).det : ℂ) ^ (-(α + β)))) ∂ν := by
      refine setIntegral_congr_fun hmc fun X hX => ?_
      have hX' : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
      have hne : ((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hX'.det_pos.ne'
      simp only [hfdef]
      rw [integral_const_mul, (hinT X hX).2, hw]
      simp only
      have e1 : a - p + -c = α - ((m : ℂ) + 1) / 2 := by simp only [α, p]; ring
      have e2 : b - a - p = -(α + β) := by simp only [α, β]; ring
      rw [e2, ← e1, Complex.cpow_add _ _ hne]
      ring
    rw [h2, integral_const_mul, (multivariateBeta_eq_integral_posDefCone hα hβ).2]
    unfold multivariateBeta
    rw [hαβ]
    simp only [α, β]
    ring

-- stronger than DLMF: `T` need not be symmetric.
/-- DLMF 35.6.9: `lim_{a→∞} ₁F₁(a; ν + (m+1)/2; -a⁻¹T) = A_ν(T) / A_ν(0)` (real `a → +∞`),
for real `T` and `Γ_m(ν + (m+1)/2) ≠ 0`. Stronger than DLMF, which assumes `T ∈ 𝓢`. -/
@[dlmf 35.6.E9]
theorem tendsto_matrixHypergeometric1F1_matrixBesselA' {m : ℕ} {ν : ℂ}
    (hν : multivariateGamma m (ν + ((m : ℂ) + 1) / 2) ≠ 0)
    {T : Matrix (Fin m) (Fin m) ℝ} :
    Tendsto (fun a : ℝ => matrixHypergeometric1F1 a (ν + ((m : ℂ) + 1) / 2) (-(a⁻¹ • T))) atTop
      (𝓝 (matrixBesselA ν T / matrixBesselA ν (0 : Matrix (Fin m) (Fin m) ℝ))) := by
  have h := tendsto_matrixHypergeometricPFQ_snoc' (![] : Fin 0 → ℂ) ![ν + ((m : ℂ) + 1) / 2]
    (fun j => by fin_cases j; exact hν) (Nat.zero_le 1) (-T)
  have hlim : matrixBesselA ν T / matrixBesselA ν (0 : Matrix (Fin m) (Fin m) ℝ) =
      matrixHypergeometricPFQ ![] ![ν + ((m : ℂ) + 1) / 2] (-T) := by
    rw [matrixBesselA_eq_matrixHypergeometric0F1, matrixBesselA_eq_matrixHypergeometric0F1,
      neg_zero, matrixHypergeometric0F1, matrixHypergeometric0F1, matrixHypergeometricPFQ_zero,
      mul_one, mul_div_assoc, mul_div_cancel₀ _ (one_div_ne_zero hν)]
  rw [hlim]
  refine h.congr fun γ => ?_
  rw [matrixHypergeometric1F1, smul_neg]
  congr 1
  funext i
  fin_cases i
  rfl

/-- DLMF 35.6.9: `lim_{a→∞} ₁F₁(a; ν + (m+1)/2; -a⁻¹T) = A_ν(T) / A_ν(0)` (real `a → +∞`),
for `T ∈ 𝓢` and `Γ_m(ν + (m+1)/2) ≠ 0`. -/
@[dlmf 35.6.E9]
theorem tendsto_matrixHypergeometric1F1_matrixBesselA {m : ℕ} {ν : ℂ}
    (hν : multivariateGamma m (ν + ((m : ℂ) + 1) / 2) ≠ 0)
    {T : Matrix (Fin m) (Fin m) ℝ} (_hT : T.IsHermitian) :
    Tendsto (fun a : ℝ => matrixHypergeometric1F1 a (ν + ((m : ℂ) + 1) / 2) (-(a⁻¹ • T))) atTop
      (𝓝 (matrixBesselA ν T / matrixBesselA ν (0 : Matrix (Fin m) (Fin m) ℝ))) :=
  tendsto_matrixHypergeometric1F1_matrixBesselA' hν

/-! ## 35.6.10: the confluence limit of `Ψ` -/

namespace KummerPsiLimit

/-- `(1 + λ/n)^n ≤ (1 + λ/a)^a` for `λ ≥ 0` and `1 ≤ n ≤ a`. -/
theorem one_add_div_rpow_le {l a n : ℝ} (hl : 0 ≤ l) (hn : 1 ≤ n) (hna : n ≤ a) :
    (1 + l / n) ^ n ≤ (1 + l / a) ^ a := by
  have ha : 0 < a := by linarith
  have hn0 : 0 < n := by linarith
  have hb := one_add_mul_self_le_rpow_one_add (s := l / a) (by
    have : 0 ≤ l / a := div_nonneg hl ha.le
    linarith) (p := a / n) (by rw [le_div_iff₀ hn0]; linarith)
  have he : a / n * (l / a) = l / n := by field_simp
  rw [he] at hb
  calc (1 + l / n) ^ n ≤ ((1 + l / a) ^ (a / n)) ^ n :=
        Real.rpow_le_rpow (by positivity) hb hn0.le
    _ = _ := by
        rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hn0.ne']

/-- `|I + cX| = ∏ (1 + c λ_i)` for real symmetric `X` and real `c`. -/
theorem det_one_add_smul_eq_prod_eigenvalues {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (c : ℝ) :
    (1 + c • X).det = ∏ i, (1 + c * hX.eigenvalues i) := by
  set U := hX.eigenvectorUnitary
  have h := hX.spectral_theorem
  have h1 : 1 + c • X = (U : Matrix (Fin m) (Fin m) ℝ) *
      diagonal (fun i => 1 + c * hX.eigenvalues i) * star (U : Matrix (Fin m) (Fin m) ℝ) := by
    conv_lhs => rw [h]
    rw [Unitary.conjStarAlgAut_apply]
    have hu : (U : Matrix (Fin m) (Fin m) ℝ) * star (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    have hd : diagonal (fun i => 1 + c * hX.eigenvalues i) =
        1 + c • diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.star_mul_self_of_mem U.2, det_one, one_mul]

/-- For `Y > 0` and `a > 0`, `|I + a⁻¹Y⁻¹|^{-a} = (∏ (1 + λ_i/a)^a)⁻¹`, `λ_i` the eigenvalues of
`Y⁻¹`. -/
theorem det_rpow_neg_eq {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) {a : ℝ}
    (ha : 0 < a) :
    (1 + a⁻¹ • Y⁻¹).det ^ (-a) =
      (∏ i, (1 + hY.inv.isHermitian.eigenvalues i / a) ^ a)⁻¹ := by
  have hl := hY.inv.eigenvalues_pos
  rw [det_one_add_smul_eq_prod_eigenvalues hY.inv.isHermitian, Real.rpow_neg
    (Finset.prod_nonneg fun i _ => by have := hl i; positivity), ← Real.finsetProd_rpow _ _
    (fun i _ => by have := hl i; positivity)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [inv_mul_eq_div]

/-- `|I + a⁻¹Y⁻¹|^{-a} → expTrace(-Y⁻¹)` as `a → ∞`, for `Y > 0`. -/
theorem tendsto_det_rpow_neg {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) :
    Tendsto (fun a : ℝ => (1 + a⁻¹ • Y⁻¹).det ^ (-a)) atTop
      (𝓝 (Real.exp (-(Y⁻¹).trace))) := by
  have h := (tendsto_finsetProd (Finset.univ : Finset (Fin m)) fun i _ =>
    Real.tendsto_one_add_div_rpow_exp (hY.inv.isHermitian.eigenvalues i)).inv₀
    (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.exp_pos _).ne')
  have he : (∏ i, Real.exp (hY.inv.isHermitian.eigenvalues i))⁻¹ = Real.exp (-(Y⁻¹).trace) := by
    rw [← Real.exp_sum, ← Real.exp_neg, hY.inv.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (det_rpow_neg_eq hY ha).symm

/-- For `1 ≤ n ≤ a`, `|I + a⁻¹Y⁻¹|^{-a} ≤ n^{mn} |Y|^n` for `Y > 0`. -/
theorem det_rpow_neg_le {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) {n : ℕ}
    (hn : 1 ≤ n) {a : ℝ} (hna : (n : ℝ) ≤ a) :
    (1 + a⁻¹ • Y⁻¹).det ^ (-a) ≤ (n : ℝ) ^ (m * n) * Y.det ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by linarith
  have hl := hY.inv.eigenvalues_pos
  set l := hY.inv.isHermitian.eigenvalues
  rw [det_rpow_neg_eq hY ha]
  have hlow : ∏ i, (l i / n) ^ (n : ℝ) ≤ ∏ i, (1 + l i / a) ^ a :=
    Finset.prod_le_prod₀ (fun i _ => by have := hl i; positivity) fun i _ => by
      have := hl i
      calc (l i / n) ^ (n : ℝ) ≤ (1 + l i / n) ^ (n : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ _ := one_add_div_rpow_le (hl i).le hn1 hna
  have hpos : 0 < ∏ i, (l i / n) ^ (n : ℝ) :=
    Finset.prod_pos fun i _ => by have := hl i; positivity
  have hdet : ∏ i, l i = Y.det⁻¹ := by
    have := hY.inv.isHermitian.det_eq_prod_eigenvalues
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at this
    simpa [l] using this.symm
  have heq : (∏ i, (l i / n) ^ (n : ℝ))⁻¹ = (n : ℝ) ^ (m * n) * Y.det ^ n := by
    simp only [Real.rpow_natCast, div_pow, Finset.prod_div_distrib, Finset.prod_pow, hdet,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
    rw [inv_div, div_eq_mul_inv, inv_inv, mul_comm m n]
  rw [← heq]
  exact inv_anti₀ hpos hlow

/-- For `x > 0`, `x^s = exp(s log x)` as complex numbers. -/
theorem ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp ((Real.log x : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

/-- The substitution `X = aA` in the integrand of `Γ_m(a + ν)Ψ(a + ν; ν + (m+1)/2; a⁻¹T)`:
it becomes `a^{m(ν-(m+1)/2)} expTrace(-TA) |A|^{ν-(m+1)/2} |I + a⁻¹A⁻¹|^{-a}`. -/
theorem integrand_smul {m : ℕ} (ν : ℂ) (T : Matrix (Fin m) (Fin m) ℝ) {a : ℝ} (ha : 0 < a)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (expTrace (-((a⁻¹ • T) * (a • A))) : ℂ) *
        (((a • A).det : ℂ) ^ ((a : ℂ) + ν - ((m : ℂ) + 1) / 2)) *
        (((1 + a • A).det : ℂ) ^ (ν + ((m : ℂ) + 1) / 2 - ((a : ℂ) + ν) - ((m : ℂ) + 1) / 2)) =
      Complex.exp (m * (ν - ((m : ℂ) + 1) / 2) * Real.log a) *
        ((expTrace (-(T * A)) : ℂ) * ((A.det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)) *
          (((1 + a⁻¹ • A⁻¹).det ^ (-a) : ℝ) : ℂ)) := by
  have hdA := hA.det_pos
  have hD : 0 < (1 + a⁻¹ • A⁻¹).det := by
    rw [det_one_add_smul_eq_prod_eigenvalues hA.inv.isHermitian]
    exact Finset.prod_pos fun i _ => by have := hA.inv.eigenvalues_pos i; positivity
  have hT : (a⁻¹ • T) * (a • A) = T * A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have h1 : (a • A).det = a ^ m * A.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have h2 : (1 + a • A).det = a ^ m * A.det * (1 + a⁻¹ • A⁻¹).det := by
    have : 1 + a • A = (a • A) * (1 + a⁻¹ • A⁻¹) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ ha.ne', one_smul, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
        add_comm]
    rw [this, det_mul, h1]
  rw [hT, h1, h2, ofReal_cpow_eq_exp (by positivity), ofReal_cpow_eq_exp (by positivity),
    ofReal_cpow_eq_exp hdA, Real.rpow_def_of_pos hD, Real.log_mul (by positivity) hD.ne',
    Real.log_mul (by positivity) hdA.ne', Real.log_pow]
  push_cast
  rw [mul_comm (Complex.exp _), mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `Γ_m(a) a^{mν} / Γ_m(a + ν) → 1` as the real variable `a → ∞` (DLMF 5.11.12 factorwise). -/
theorem tendsto_multivariateGamma_ratio (m : ℕ) (ν : ℂ) :
    Tendsto (fun a : ℝ => multivariateGamma m a * Complex.exp (m * ν * Real.log a) /
      multivariateGamma m ((a : ℂ) + ν)) atTop (𝓝 1) := by
  have hj : ∀ j : Fin m, Tendsto (fun a : ℝ => Complex.Gamma (a - (j : ℂ) / 2) /
      Complex.Gamma ((a : ℂ) + ν - (j : ℂ) / 2) * (a : ℂ) ^ ν) atTop (𝓝 1) := by
    intro j
    refine (DLMF.Gamma.Gamma_ratio_power (a := -(j : ℂ) / 2) (b := ν - (j : ℂ) / 2)).congr' ?_
    refine Eventually.of_forall fun a => ?_
    simp only
    rw [show -(j : ℂ) / 2 - (ν - (j : ℂ) / 2) = -ν by ring, Complex.cpow_neg, div_inv_eq_mul,
      show (a : ℂ) + -(j : ℂ) / 2 = a - j / 2 by ring,
      show (a : ℂ) + (ν - (j : ℂ) / 2) = a + ν - j / 2 by ring]
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin m)) fun j _ => hj j
  simp only [Finset.prod_const_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha0
  have hπ : (Real.pi : ℂ) ^ (((m : ℂ) * ((m : ℂ) - 1)) / 4) ≠ 0 := by
    rw [ofReal_cpow_eq_exp Real.pi_pos]; exact Complex.exp_ne_zero _
  have hexp : Complex.exp (m * ν * Real.log a) = ∏ _j : Fin m, (a : ℂ) ^ ν := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ofReal_cpow_eq_exp ha0,
      ← Complex.exp_nat_mul]
    ring_nf
  unfold multivariateGamma
  rw [hexp, mul_assoc, mul_div_mul_left _ _ hπ, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  ring

/-- Scaling `X = aA` (`a > 0`) for `HasIntegralOn` over `Ω`, with Jacobian `a^{m(m+1)/2}`. -/
theorem hasIntegralOn_posDefCone_of_smul {m : ℕ} {a : ℝ} (ha : 0 < a)
    {F : Matrix (Fin m) (Fin m) ℝ → ℂ} (hF : Measurable fun X : SymMatrix m => F X) {I : ℂ}
    (h : HasIntegralOn (posDefCone m) (fun A => F (a • A)) I) :
    HasIntegralOn (posDefCone m) F (((Real.sqrt a ^ m) ^ (m + 1) : ℝ) * I) := by
  have hdet : (Real.sqrt a • (1 : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]; positivity
  set C := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hC : (C : Matrix (Fin m) (Fin m) ℝ) = Real.sqrt a • (1 : Matrix (Fin m) (Fin m) ℝ) := rfl
  have h' := hasIntegralOn_posDefCone_of_congruence C hF (I := I) (by
    refine hasIntegralOn_posDefCone_congr h fun X _ => ?_
    congr 1
    rw [hC, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt ha.le])
  rwa [hC, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    abs_of_pos (by positivity)] at h'

/-- `a^{m(m+1)/2} a^{m(ν-(m+1)/2)} = a^{mν}` for `a > 0`. -/
theorem sqrt_pow_mul_exp {m : ℕ} (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    (((Real.sqrt a ^ m) ^ (m + 1) : ℝ) : ℂ) *
        Complex.exp (m * (ν - ((m : ℂ) + 1) / 2) * Real.log a) =
      Complex.exp (m * ν * Real.log a) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    ← Real.rpow_mul ha.le, Real.rpow_def_of_pos ha, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `|I + a⁻¹Y⁻¹| > 0` for `Y > 0`, `a > 0`. -/
theorem det_one_add_smul_inv_pos {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) {a : ℝ}
    (ha : 0 < a) : 0 < (1 + a⁻¹ • Y⁻¹).det := by
  rw [det_one_add_smul_eq_prod_eigenvalues hY.inv.isHermitian]
  exact Finset.prod_pos fun i _ => by have := hY.inv.eigenvalues_pos i; positivity

end KummerPsiLimit

/-- DLMF 35.6.10: `lim_{a→∞} Γ_m(a) Ψ(a + ν; ν + (m+1)/2; a⁻¹T) = B_ν(T)` (real `a → +∞`),
for `T ∈ Ω`. -/
@[dlmf 35.6.E10]
theorem tendsto_matrixKummerPsi_matrixBesselB {m : ℕ} (ν : ℂ) {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.PosDef) :
    Tendsto (fun a : ℝ => multivariateGamma m a *
        matrixKummerPsi (a + ν) (ν + ((m : ℂ) + 1) / 2) (a⁻¹ • T)) atTop
            (𝓝 (matrixBesselB ν T)) := by
  have hmc : MeasurableSet (posDefCone m) := TauCeti.measurableSet_posDefMatrix m
  obtain ⟨n, hn1, hnν⟩ : ∃ n : ℕ, 1 ≤ n ∧ ((m : ℝ) - 1) / 2 < ν.re + n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (((m : ℝ) - 1) / 2 - ν.re)
    exact ⟨n + 1, by omega, by push_cast; linarith⟩
  set μ := (TauCeti.symmetricLebesgue m).restrict (posDefCone m)
  set h : ℝ → Matrix (Fin m) (Fin m) ℝ → ℂ := fun a A => (expTrace (-(T * A)) : ℂ) *
    ((A.det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)) * (((1 + a⁻¹ • A⁻¹).det ^ (-a) : ℝ) : ℂ) with hh
  have hL := hasIntegralOn_laplace_det_cpow hT (a := ((ν.re + n : ℝ) : ℂ)) (by simpa using hnν)
  set bound : SymMatrix m → ℝ := fun X => (n : ℝ) ^ (m * n) *
    ‖(expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
      (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (((ν.re + n : ℝ) : ℂ) - ((m : ℂ) + 1) / 2))‖
  have hbi : Integrable bound μ := hL.1.norm.const_mul _
  have hle : ∀ a : ℝ, (n : ℝ) ≤ a → ∀ X ∈ posDefCone m, ‖h a X‖ ≤ bound X := by
    intro a ha X hX
    have hX' : (X : Matrix (Fin m) (Fin m) ℝ).PosDef := hX
    have hd := hX'.det_pos
    have ha0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hn1) ha
    have hρ := KummerPsiLimit.det_rpow_neg_le hX' hn1 ha
    have hρ0 := Real.rpow_nonneg (KummerPsiLimit.det_one_add_smul_inv_pos hX' ha0).le (-a)
    simp only [hh, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs, expTrace,
      abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos hd, abs_of_nonneg hρ0]
    have hre : (((ν.re + n : ℝ) : ℂ) - ((m : ℂ) + 1) / 2).re =
        (ν - ((m : ℂ) + 1) / 2).re + n := by
      simp only [Complex.sub_re, Complex.ofReal_re]; ring
    rw [hre, Real.rpow_add hd, Real.rpow_natCast]
    calc _ ≤ Real.exp (-(T * (X : Matrix (Fin m) (Fin m) ℝ))).trace *
          (X : Matrix (Fin m) (Fin m) ℝ).det ^ (ν - ((m : ℂ) + 1) / 2).re *
            ((n : ℝ) ^ (m * n) * (X : Matrix (Fin m) (Fin m) ℝ).det ^ n) := by gcongr
      _ = _ := by ring
  have hmeas : ∀ a : ℝ, AEStronglyMeasurable (fun X : SymMatrix m => h a X) μ := fun a => by
    refine (Measurable.mul (Measurable.mul ?_ (measurable_det_cpow _)) ?_).aestronglyMeasurable
    · exact Complex.measurable_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.matrix_mul continuous_subtype_val).neg.matrix_trace)).measurable
    · have hD : Measurable fun X : SymMatrix m =>
          (1 + a⁻¹ • (X : Matrix (Fin m) (Fin m) ℝ)⁻¹).det :=
        have hI : Measurable fun X : SymMatrix m => a⁻¹ • (X : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
          (measurable_symMatrix_inv m).const_smul a⁻¹
        (Continuous.matrix_det (continuous_id (X := Matrix (Fin m) (Fin m) ℝ))).measurable.comp
          ((continuous_const.add continuous_id).measurable.comp hI)
      exact Complex.measurable_ofReal.comp (hD.pow_const (-a))
  have hlim : ∀ X ∈ posDefCone m, Tendsto (fun a => h a X) atTop
      (𝓝 ((expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ) + (X : Matrix (Fin m) (Fin m) ℝ)⁻¹)) :
        ℂ) * (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)))) := by
    intro X hX
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp
      (KummerPsiLimit.tendsto_det_rpow_neg
        (show (X : Matrix (Fin m) (Fin m) ℝ).PosDef from hX))).const_mul
      ((expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
        (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)))
    have h2 : (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ) +
        (X : Matrix (Fin m) (Fin m) ℝ)⁻¹)) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)) =
        (expTrace (-(T * (X : Matrix (Fin m) (Fin m) ℝ))) : ℂ) *
          (((X : Matrix (Fin m) (Fin m) ℝ).det : ℂ) ^ (ν - ((m : ℂ) + 1) / 2)) *
          (Real.exp (-((X : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) : ℂ) := by
      simp only [expTrace, neg_add, Matrix.trace_add, Matrix.trace_neg, Real.exp_add]
      push_cast
      ring
    rw [h2]
    exact h1
  have hDCT : Tendsto (fun a : ℝ => ∫ X in posDefCone m, h a X ∂TauCeti.symmetricLebesgue m)
      atTop (𝓝 (matrixBesselB ν T)) := by
    unfold matrixBesselB
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hmeas) ?_ hbi ?_
    · filter_upwards [eventually_ge_atTop (n : ℝ)] with a ha
      filter_upwards [ae_restrict_mem hmc] with X hX
      exact hle a ha X hX
    · filter_upwards [ae_restrict_mem hmc] with X hX
      exact hlim X hX
  have heq : ∀ᶠ a : ℝ in atTop, (multivariateGamma m a * Complex.exp (m * ν * Real.log a) /
      multivariateGamma m ((a : ℂ) + ν)) *
        ∫ X in posDefCone m, h a X ∂TauCeti.symmetricLebesgue m =
      multivariateGamma m a * matrixKummerPsi (a + ν) (ν + ((m : ℂ) + 1) / 2) (a⁻¹ • T) := by
    filter_upwards [eventually_ge_atTop (n : ℝ), eventually_gt_atTop (|ν.re| + m)]
      with a ha ha'
    have ha0 : 0 < a := by linarith [abs_nonneg ν.re, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hΓ : multivariateGamma m ((a : ℂ) + ν) ≠ 0 := multivariateGamma_ne_zero_of_re_gt (by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith [neg_abs_le ν.re])
    have hint : HasIntegralOn (posDefCone m) (h a)
        (∫ X in posDefCone m, h a X ∂TauCeti.symmetricLebesgue m) :=
      ⟨Integrable.mono' hbi (hmeas a) (by
        filter_upwards [ae_restrict_mem hmc] with X hX
        exact hle a ha X hX), rfl⟩
    have hc := hasIntegralOn_posDefCone_const_mul hint
      (Complex.exp (m * (ν - ((m : ℂ) + 1) / 2) * Real.log a))
    set F : Matrix (Fin m) (Fin m) ℝ → ℂ := fun X => (expTrace (-((a⁻¹ • T) * X)) : ℂ) *
      ((X.det : ℂ) ^ ((a : ℂ) + ν - ((m : ℂ) + 1) / 2)) *
      (((1 + X).det : ℂ) ^ (ν + ((m : ℂ) + 1) / 2 - ((a : ℂ) + ν) - ((m : ℂ) + 1) / 2))
    have hFm : Measurable fun X : SymMatrix m => F X := by
      refine Measurable.mul (Measurable.mul ?_ (measurable_det_cpow _)) ?_
      · exact Complex.measurable_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.matrix_mul continuous_subtype_val).neg.matrix_trace)).measurable
      · exact (Complex.measurable_ofReal.comp
          (continuous_const.add continuous_subtype_val).matrix_det.measurable).pow_const _
    have hF := KummerPsiLimit.hasIntegralOn_posDefCone_of_smul (F := F) ha0 hFm
      (hasIntegralOn_posDefCone_congr hc fun X hX =>
        (KummerPsiLimit.integrand_smul ν T ha0 hX).symm)
    unfold matrixKummerPsi
    rw [hF.2, ← mul_assoc (((Real.sqrt a ^ m) ^ (m + 1) : ℝ) : ℂ),
      KummerPsiLimit.sqrt_pow_mul_exp ν ha0]
    field_simp
  have hR := KummerPsiLimit.tendsto_multivariateGamma_ratio m ν
  have := hR.mul hDCT
  rw [one_mul] at this
  exact this.congr' heq

end DLMF.MatrixArgument
