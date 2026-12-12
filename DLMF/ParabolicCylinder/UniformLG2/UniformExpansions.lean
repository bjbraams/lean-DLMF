/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG2.PositiveParameterEstimates
import DLMF.ParabolicCylinder.UniformLG2.ExpansionAlgebra
import DLMF.ParabolicCylinder.UniformLG2.PositiveAmplitudes

/-!
# Uniform expansions of `U(a,z)` and `U'(a,z)` for negative parameter

This file proves the uniform large-parameter expansions of `U(a,z)` and `U'(a,z)` for negative
parameter (DLMF §12.10), with the error terms and the normalizer condition explicit. The
positive-parameter expansions live in `DLMF.ParabolicCylinder.UniformLG2.PositiveAmplitudes`.

## Main definitions

* `CylinderUniformExpansion.negDerivCoeff`: Olver's derivative coefficient
  `B_s = A_s - AA'A_{s-1} - A²A_{s-1}'`, `t > 1`.

## Main results

* `CylinderUniformExpansion.neg_core`: the recessive Liouville–Green core for negative parameter.
* `parabolicCylinder_negative_parameter_uniform_U_UDeriv`: DLMF 12.10.3 and 12.10.4 with one
  normalizer
  satisfying DLMF 12.10.14.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

open Polynomial

/-! ### Negative parameter: the expansions of `U` and `U'` (DLMF 12.10(ii)) -/

/-- **Recessive Liouville–Green core for negative parameter**: `CylinderUniformExpansion.core`
applied on `(1+δ/2, ∞)` to `A = (t²-1)^{-1/4}`, `ξ` of DLMF 12.10.7 and Olver's coefficients `A_s`,
giving for `μ ≥ μ₀` and `t ≥ 1+δ` the representations of `U(-½μ², μt√2)` and of its `t`-derivative.
-/
lemma CylinderUniformExpansion.neg_core {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) : ∃ C μ₀ : ℝ,
    0 ≤ C ∧ 1 ≤ μ₀ ∧
    ∀ μ, μ₀ ≤ μ →
    |CylinderUniformExpansion.truncSeries (fun s _ => CylinderLiouvilleGreen.limitCoeff s) N (μ^2) 0
        - 1| ≤ 1/2 ∧ ∀ t : ℝ, 1 + δ ≤ t →
      |CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff N (μ^2) t - 1| ≤
          1/2 ∧ ∃ e e' : ℝ,
      |e| ≤ C / (μ^2)^N ∧ |CylinderLiouvilleGreen.amplitude t ^ 2 * e'| ≤ 2 * C / (μ^2)^(N-1) ∧
      parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) = parabolicCylinderH μ /
        (CylinderUniformExpansion.truncSeries (fun s _ => CylinderLiouvilleGreen.limitCoeff s)
            N (μ^2) 0 : ℂ) *
        ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) *
            (CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff N (μ^2) t
                + e) : ℝ) : ℂ) ∧
      (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2) =
        parabolicCylinderH μ / (CylinderUniformExpansion.truncSeries
            (fun s _ => CylinderLiouvilleGreen.limitCoeff s) N (μ^2) 0 : ℂ) *
        ((Real.exp (-(μ^2 * parabolicCylinderXi t)) *
            ((CylinderLiouvilleGreen.amplitudeDeriv t - μ^2 *
            (CylinderLiouvilleGreen.amplitude t)⁻¹) *
          (CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff N (μ^2) t + e) +
          CylinderLiouvilleGreen.amplitude t *
              (CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv N (μ^2) t +
              e')) : ℝ) : ℂ) := by
  set c : ℝ := 1 + δ/2 with hcdef
  have hc : 1 < c := by linarith
  choose KA hKA0 hKA using fun s => CylinderLiouvilleGreen.bound_coeff s hc
  set KS := ∑ s ∈ Finset.range N, KA s
  have hKS : 0 ≤ KS := Finset.sum_nonneg fun s _ => hKA0 s
  obtain ⟨I, hI0, hI⟩ := CylinderLiouvilleGreen.tail_coeffDeriv N hc
  obtain ⟨V0, hV00, hV⟩ := CylinderLiouvilleGreen.tail_V hc
  set C := I * Real.exp (V0/2) with hCdef
  have hC0 : 0 ≤ C := by positivity
  set μ₀ := max 1 (2*(KS+C)+1)
  have hμ₀ : 1 ≤ μ₀ := le_max_left _ _
  have hμ₀C : 2*((∑ s ∈ Finset.range N, KA s) + C) ≤ μ₀^2 := by
    have := le_max_right 1 (2*(KS+C)+1); nlinarith
  refine ⟨C, μ₀, hC0, hμ₀, fun μ hμ => ?_⟩
  have hcore := CylinderUniformExpansion.core (b := c) (A := CylinderLiouvilleGreen.amplitude)
      (A1 := CylinderLiouvilleGreen.amplitudeDeriv)
    (A2 := CylinderLiouvilleGreen.amplitudeDeriv2) (ξ := parabolicCylinderXi)
        (fun t ht => CylinderLiouvilleGreen.amplitude_pos (hc.trans ht))
    (fun t ht => CylinderLiouvilleGreen.hasDerivAt_amplitude (hc.trans ht))
        (fun t ht => CylinderLiouvilleGreen.hasDerivAt_amplitudeDeriv (hc.trans ht))
    (CylinderLiouvilleGreen.continuousOn_amplitudeDeriv2.mono fun t ht => hc.trans ht)
    (fun t ht => by rw [CylinderLiouvilleGreen.amplitude_sq_recip (hc.trans ht)];
                    exact CylinderLiouvilleGreen.hasDerivAt_xi (hc.trans ht))
    (fun c' hc' => CylinderLiouvilleGreen.integrableOn_V (hc.trans hc'))
    (fun t ht => hV t ht.le)
    CylinderLiouvilleGreen.tendsto_amplitude hN (a := CylinderLiouvilleGreen.coeff)
        (ad := CylinderLiouvilleGreen.coeffDeriv) (ad2 := CylinderLiouvilleGreen.coeffDeriv2)
    (l := CylinderLiouvilleGreen.limitCoeff)
    (fun s _ t ht => CylinderLiouvilleGreen.hasDerivAt_coeff s (hc.trans ht))
    (fun s _ t ht => CylinderLiouvilleGreen.hasDerivAt_coeffDeriv s (hc.trans ht))
    (fun s _ => (CylinderLiouvilleGreen.continuousOn_coeffDeriv2 s).mono fun t ht => hc.trans ht)
    CylinderLiouvilleGreen.coeff_zero_eq_one
    (fun t _ => by simp [CylinderLiouvilleGreen.coeffDeriv, parabolicCylinderOlverPair])
    (fun s _ t ht => CylinderLiouvilleGreen.recursion s (hc.trans ht))
    (fun c' hc' => CylinderLiouvilleGreen.integrableOn_coeffDeriv N (hc.trans hc'))
    (fun t ht => by
      have h1 := hI t ht.le
      have h2 : t ^ (-2:ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      nlinarith)
    (K := KA)
    (fun s _ t ht => hKA s t ht.le)
    (fun s _ => CylinderLiouvilleGreen.tendsto_coeff s)
    (U := fun μ t => parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2))
    (U' := fun μ t => (μ:ℂ) * Real.sqrt 2 * parabolicCylinderUDeriv (-μ^2/2) (μ*t*Real.sqrt 2))
    (H := fun μ : ℝ => parabolicCylinderH μ) (fun μ t _ => CylinderLiouvilleGreen.hasDerivAt_U μ t)
    (fun μ t ht => (CylinderLiouvilleGreen.hasDerivAt_U' μ t).congr_deriv (by
      rw [CylinderLiouvilleGreen.amplitude_pow_four_recip (hc.trans ht)]))
    (fun μ hμ => CylinderLiouvilleGreen.tendsto_U_div (by linarith)) le_rfl hμ₀ hμ₀C
  obtain ⟨hL, ε, ε', hε⟩ := hcore μ hμ
  refine ⟨hL, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hε t (by linarith)
  refine ⟨?_, ε t, ε' t, h1, h2, h3, h4⟩
  have hu1 : 1 ≤ μ^2 := by nlinarith
  have hser := CylinderUniformExpansion.abs_sum_sub_one_le hN
      (f := fun s => CylinderLiouvilleGreen.coeff s t)
    (CylinderLiouvilleGreen.coeff_zero_eq_one t) (fun s _ => hKA s t (by linarith)) hu1
  refine hser.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : μ₀^2 ≤ μ^2 := by nlinarith
  nlinarith

/-- `A A' = -(t/2)(t²-1)^{-3/2}` for `t > 1`. -/
lemma CylinderUniformExpansion.neg_amplitude_mul_amplitudeDeriv {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t = -(t/2) *
        (t^2-1) ^ (-(3/2):ℝ) := by
  have hy : 0 < t^2-1 := by nlinarith
  unfold CylinderLiouvilleGreen.amplitude CylinderLiouvilleGreen.amplitudeDeriv
  rw [show (t^2-1) ^ (-1/4:ℝ) * (-(t/2) * (t^2-1) ^ (-5/4:ℝ)) =
    -(t/2) * ((t^2-1) ^ (-1/4:ℝ) * (t^2-1) ^ (-5/4:ℝ)) by ring,
    CylinderLiouvilleGreen.rpow_mul hy (c := -(3/2)) (by norm_num)]

/-- `A² = (t²-1)^{-1/2}` for `t > 1`. -/
lemma CylinderUniformExpansion.neg_amplitude_sq {t : ℝ} (ht : 1 < t) :
    CylinderLiouvilleGreen.amplitude t ^ 2 = (t^2-1) ^ (-(1/2):ℝ) := by
  have hy : 0 < t^2-1 := by nlinarith
  rw [CylinderLiouvilleGreen.amplitude, ← Real.rpow_natCast ((t^2-1) ^ (-1/4:ℝ)),
      ← Real.rpow_mul hy.le]; norm_num

/-- Olver's derivative coefficient `B_s = A_s - AA'A_{s-1} - A²A_{s-1}'` for `t > 1`. -/
@[expose]
noncomputable def CylinderUniformExpansion.negDerivCoeff (s : ℕ) (t : ℝ) : ℝ :=
  if s = 0 then 1 else CylinderLiouvilleGreen.coeff s t - CylinderLiouvilleGreen.amplitude t *
      CylinderLiouvilleGreen.amplitudeDeriv t * CylinderLiouvilleGreen.coeff (s-1) t -
    CylinderLiouvilleGreen.amplitude t ^ 2 * CylinderLiouvilleGreen.coeffDeriv (s-1) t

/-- `B_s(t) = v_s(t)/(t²-1)^{3s/2}` (DLMF 12.10.8) is the real coefficient
`CylinderUniformExpansion.negDerivCoeff`. -/
lemma CylinderUniformExpansion.neg_olverB_eq (s : ℕ) {t : ℝ} (ht : 1 < t) :
    parabolicCylinderOlverB s t = (CylinderUniformExpansion.negDerivCoeff s t : ℂ) := by
  have hy : 0 < t^2-1 := by nlinarith
  rcases s with _ | m
  · simp [parabolicCylinderOlverB, CylinderUniformExpansion.negDerivCoeff, parabolicCylinderOlverV]
  · have hV : parabolicCylinderOlverV (m+1) = parabolicCylinderOlverU (m+1) + C
      (1/2:ℝ)*X*parabolicCylinderOlverU m - (parabolicCylinderOlverPair m).2 := by
      simp [parabolicCylinderOlverV]
    have e4 : ((t:ℂ)^2-1)^(3*((m+1:ℕ):ℂ)/2) = (((t^2-1) ^ (3*((m+1:ℕ):ℝ)/2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
    have hB : CylinderUniformExpansion.negDerivCoeff (m+1) t =
        ((parabolicCylinderOlverU (m+1)).eval t + t/2 * (parabolicCylinderOlverU m).eval t -
        (parabolicCylinderOlverPair m).2.eval t) * ((t^2-1) ^ (3*((m+1:ℕ):ℝ)/2))⁻¹ := by
      simp only [CylinderUniformExpansion.negDerivCoeff, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]
      rw [CylinderUniformExpansion.neg_amplitude_mul_amplitudeDeriv ht,
          CylinderUniformExpansion.neg_amplitude_sq ht, CylinderLiouvilleGreen.coeff,
          CylinderLiouvilleGreen.coeff, CylinderLiouvilleGreen.coeffDeriv,
        ← Real.rpow_neg hy.le]
      have a1 : (t^2-1) ^ (-(3/2):ℝ) * (t^2-1) ^ (-(3*(m:ℝ)/2)) =
          (t^2-1) ^ (-(3*((m+1:ℕ):ℝ)/2)) := CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
      have a2 : (t^2-1) ^ (-(1/2):ℝ) * (t^2-1) ^ (-((3*(m:ℝ)+2)/2)) =
          (t^2-1) ^ (-(3*((m+1:ℕ):ℝ)/2)) := CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
      have a0 : (t^2-1) ^ (-(3*((m+1:ℕ):ℝ)/2)) = (t^2-1) ^ (-(3*((m+1:ℕ):ℝ)/2)) := rfl
      push_cast at a1 a2 ⊢
      linear_combination ((t/2) * (parabolicCylinderOlverU m).eval t) * a1 +
        (-(parabolicCylinderOlverPair m).2.eval t) * a2
    rw [parabolicCylinderOlverB, hV, e4, hB]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
    push_cast
    rw [div_eq_mul_inv]; ring

/-- `T_{N+1}(B) = T_{N+1}(A) - AA'u^{-1}T_N(A) - A²u^{-1}T_N(A')`. -/
lemma CylinderUniformExpansion.neg_truncSeries_B (M : ℕ) (u t : ℝ) (hu : u ≠ 0) :
    CylinderUniformExpansion.truncSeries CylinderUniformExpansion.negDerivCoeff (M+1) u t =
        CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff (M+1) u t -
      CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t / u *
          CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M u t -
      CylinderLiouvilleGreen.amplitude t ^ 2 / u *
          CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M u t := by
  induction M with
  | zero =>
    simp [CylinderUniformExpansion.truncSeries, CylinderUniformExpansion.negDerivCoeff,
        CylinderLiouvilleGreen.coeff_zero_eq_one]
  | succ M ih =>
    simp only [CylinderUniformExpansion.truncSeries] at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M+1), Finset.sum_range_succ _ M,
      Finset.sum_range_succ _ M]
    simp only [CylinderUniformExpansion.negDerivCoeff, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
    field_simp
    ring

/-- Uniform bounds on `[c, ∞)`, `c > 1`, for `|AA'|`, `A²` and `|A_s'|`. -/
lemma CylinderUniformExpansion.neg_bounds {c : ℝ} (hc : 1 < c) : ∃ Q1 Q2 : ℝ, 0 ≤ Q1 ∧ 0 ≤
    Q2 ∧ ∀ t, c ≤ t →
    |CylinderLiouvilleGreen.amplitude t * CylinderLiouvilleGreen.amplitudeDeriv t| ≤ Q1 ∧
        CylinderLiouvilleGreen.amplitude t ^ 2 ≤ Q2 := by
  obtain ⟨K1, hK1, h1⟩ :=
      CylinderLiouvilleGreen.poly_rpow_bound (C (1/2:ℝ) * X) (d := 1) (by compute_degree)
    (e := 3/2) (by norm_num) hc
  obtain ⟨K2, hK2, h2⟩ :=
      CylinderLiouvilleGreen.poly_rpow_bound (1 : Polynomial ℝ) (d := 0) (by simp)
    (e := 1/2) (by norm_num) hc
  refine ⟨K1, K2, hK1, hK2, fun t ht => ⟨?_, ?_⟩⟩
  · have ht1 : 1 < t := lt_of_lt_of_le hc ht
    have := h1 t ht
    have hp : t ^ ((1:ℕ) - 2*(3/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    rw [CylinderUniformExpansion.neg_amplitude_mul_amplitudeDeriv ht1]
    simp only [eval_mul, eval_C, eval_X] at this
    rw [show -(t/2) * (t^2-1) ^ (-(3/2):ℝ) = -(1/2 * t * (t^2-1) ^ (-(3/2):ℝ)) by ring, abs_neg]
    nlinarith
  · have ht1 : 1 < t := lt_of_lt_of_le hc ht
    have := h2 t ht
    have hp : t ^ ((0:ℕ) - 2*(1/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    rw [CylinderUniformExpansion.neg_amplitude_sq ht1]
    simp only [eval_one, one_mul] at this
    have := le_abs_self ((t^2-1) ^ (-(1/2):ℝ))
    nlinarith

/-- `A_s'` is bounded on `[c, ∞)`, `c > 1`. -/
lemma CylinderUniformExpansion.neg_bound_coeffDeriv (s : ℕ) {c : ℝ} (hc : 1 < c) : ∃ K, 0 ≤
    K ∧ ∀ t, c ≤ t →
    |CylinderLiouvilleGreen.coeffDeriv s t| ≤ K := by
  rcases s with _ | m
  · exact ⟨0, le_rfl, fun t _ =>
      by simp [CylinderLiouvilleGreen.coeffDeriv, parabolicCylinderOlverPair]⟩
  · obtain ⟨K, hK, hb⟩ := CylinderLiouvilleGreen.poly_rpow_bound (parabolicCylinderOlverPair
      (m+1)).2 (d := 3*m+2)
      (CylinderLiouvilleGreen.natDegree_olverPair_snd m) (e := (3*((m+1:ℕ):ℝ)+2)/2)
          (by positivity) hc
    refine ⟨K, hK, fun t ht => ?_⟩
    have := hb t ht
    have hp : t ^ (((3*m+2:ℕ):ℝ) - 2*((3*((m+1:ℕ):ℝ)+2)/2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by push_cast; linarith)
    have h0 : 0 ≤ t ^ (((3*m+2:ℕ):ℝ) - 2*((3*((m+1:ℕ):ℝ)+2)/2)) :=
      Real.rpow_nonneg (by linarith) _
    unfold CylinderLiouvilleGreen.coeffDeriv
    calc _ ≤ K * t ^ (((3*m+2:ℕ):ℝ) - 2*((3*((m+1:ℕ):ℝ)+2)/2)) := by simpa using this
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one K

/-- The complex denominator `G (t²-1)^{1/4} e^{-μ²ξ}` in real form, `t > 1`. -/
lemma CylinderUniformExpansion.neg_denominator'_eq (μ : ℝ) {t : ℝ} (ht : 1 < t) (G : ℂ) :
    G * ((t:ℂ)^2-1)^(1/4:ℂ) * cexp (-(μ:ℂ)^2 * (parabolicCylinderXi t : ℂ)) =
      G * (((CylinderLiouvilleGreen.amplitude t)⁻¹ * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ)
          : ℂ) := by
  have hy : 0 < t^2-1 := by nlinarith
  have e1 : ((t:ℂ)^2-1)^(1/4:ℂ) = (((t^2-1) ^ (1/4:ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  rw [e1, CylinderLiouvilleGreen.amplitude, show (-1/4:ℝ) = -(1/4) by
      norm_num, Real.rpow_neg hy.le, inv_inv]
  push_cast
  ring_nf

/-- The series of `parabolicCylinderOlverB` is the real series of
`CylinderUniformExpansion.negDerivCoeff`,
`t > 1`. -/
lemma CylinderUniformExpansion.neg_sum_olverB_eq (N : ℕ) (μ : ℝ) {t : ℝ} (ht : 1 < t) :
    ∑ s ∈ Finset.range N, parabolicCylinderOlverB s t / (μ:ℂ)^(2*s) =
      (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.negDerivCoeff N
          (μ^2) t : ℂ) := by
  rw [CylinderUniformExpansion.truncSeries]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [CylinderUniformExpansion.neg_olverB_eq s ht, pow_mul]

/-- The `U`-expansion of DLMF 12.10.3 with the normalizer `h(μ)/Φ(μ²)`, `Φ` a Borel sum of
`∑ c_s u^{-s}`. -/
lemma CylinderUniformExpansion.neg_U_expansion {Φ : ℝ → ℝ}
    (hΦ : ∀ N : ℕ, (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N,
        CylinderLiouvilleGreen.limitCoeff s / u^s) =O[atTop]
      (fun u : ℝ => (u^N)⁻¹)) {μ₁ : ℝ} (hΦb : ∀ μ, μ₁ ≤ μ → 1/2 ≤ Φ (μ^2) ∧ Φ (μ^2) ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
        (μ*t*Real.sqrt 2)/((parabolicCylinderH μ / (Φ (μ^2) : ℂ))*exp (-μ^2*parabolicCylinderXi
            t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => parabolicCylinderOlverA s t) (Ici (1+δ)) := by
  -- the expansion of `U`
  refine CylinderUniformExpansion.expansion_of_one_le (fun t => by
    simp [parabolicCylinderOlverA, parabolicCylinderOlverU, parabolicCylinderOlverPair]) fun N hN =>
        ?_
  obtain ⟨C, μ₀, hμ₀, hC, hcore⟩ := CylinderLiouvilleGreen.core hδ hN
  obtain ⟨B, μ₂, hB, hμ₂, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ N
  refine IsBigO.of_bound (4*C + 3*B) (CylinderLiouvilleGreen.eventually_uniform (max μ₀ (max μ₁ μ₂))
    fun μ hμ t ht => ?_)
  have hμ0 : 0 < μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
  have ht1 : 1 < t := by have : 1 + δ ≤ t := ht; linarith
  obtain ⟨hS, hct⟩ := hcore μ ((le_max_left _ _).trans hμ)
  obtain ⟨hX, hser⟩ := hct t ht
  obtain ⟨hΦl, hΦu⟩ := hΦb μ ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
  have hbo := hb μ ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))
  have hh0 : parabolicCylinderH μ ≠ 0 := by
    rw [CylinderLiouvilleGreen.parabolicCylinderH_eq hμ0]
    exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
  have hSpos : 1/2 ≤ CylinderLiouvilleGreen.limitCoeffSum N (μ^2) := by linarith [(abs_le.1 hS).1]
  have hS0 : (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (0:ℝ) < _).ne'
  have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
  have hAe : ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) :
      ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (CylinderLiouvilleGreen.amplitude_pos ht1) (Real.exp_pos _)).ne'
  rw [CylinderLiouvilleGreen.denominator_eq ht1, CylinderLiouvilleGreen.sum_olverA_eq N μ ht1,
      CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
  set X := parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) *
      (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) /
    (parabolicCylinderH μ * ((CylinderLiouvilleGreen.amplitude t *
        Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) : ℂ)) with hXdef
  have hF : parabolicCylinderU (-μ^2/2) (μ*t*Real.sqrt 2) / (parabolicCylinderH μ / (Φ (μ^2) : ℂ) *
      ((CylinderLiouvilleGreen.amplitude t * Real.exp (-(μ^2 * parabolicCylinderXi t)) : ℝ) : ℂ)) -
          (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ) =
      (Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) *
          (X - CylinderLiouvilleGreen.coeffSum N (μ^2) t) +
      (((Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)) /
          CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℝ) : ℂ) *
          (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ) := by
    rw [hXdef]; push_cast; field_simp; ring
  rw [hF]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : (0:ℝ) < CylinderLiouvilleGreen.limitCoeffSum N (μ^2))]
  have hn1 : ‖(Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ)‖ ≤ 4 := by
    rw [show (Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) =
        ((Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : (0:ℝ) < Φ (μ^2)), abs_of_pos (by linarith : (0:ℝ) < _),
      div_le_iff₀ (by linarith)]
    linarith
  have hp : 0 < (μ^2)^N := by positivity
  have h2 : |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
      CylinderLiouvilleGreen.limitCoeffSum N (μ^2) * |CylinderLiouvilleGreen.coeffSum N (μ^2) t| ≤
      3*B / (μ^2)^N := by
    calc |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
           CylinderLiouvilleGreen.limitCoeffSum N (μ^2)
           * |CylinderLiouvilleGreen.coeffSum N (μ^2) t|
        ≤ (B / (μ^2)^N) / (1/2) * (3/2) := by
          gcongr
      _ = 3*B / (μ^2)^N := by ring
  calc ‖(Φ (μ^2) / CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ)‖ * ‖X -
         (CylinderLiouvilleGreen.coeffSum N (μ^2) t : ℂ)‖ +
        |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| /
            CylinderLiouvilleGreen.limitCoeffSum N (μ^2)
            * |CylinderLiouvilleGreen.coeffSum N (μ^2) t|
      ≤ 4 * (C / (μ^2)^N) + 3*B / (μ^2)^N := by
        gcongr
  _ = (4*C + 3*B) * ((μ^2)^N)⁻¹ := by ring

/-- Bound for the remainder `Y - W` of the `U'`-expansion of 12.10.4, from the bounds of the
error terms `e, e'`, of the amplitude factors and of the coefficients of index `M`. -/
private lemma CylinderUniformExpansion.abs_deriv_remainder_le {u a a1 e e' k kd C Q1 Q2 K Kd : ℝ}
    {M : ℕ} (hu1 : 1 ≤ u) (hC : 0 ≤ C) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) (he : |e| ≤ C / u ^ (M+1))
    (he' : |a^2 * e'| ≤ 2 * C / u ^ M) (haa1 : |a*a1| ≤ Q1) (ha2 : a^2 ≤ Q2) (hk : |k| ≤ K)
    (hkd : |kd| ≤ Kd) :
    |e - a*a1*e/u - a^2*e'/u - a*a1*k/u^(M+1) - a^2*kd/u^(M+1)| ≤
      ((3 + Q1)*C + Q1 * K + Q2 * Kd)/u^(M+1) := by
  have hu0 : 0 < u := by linarith
  have hr : 0 < u^(M+1) := by positivity
  have hrr : u^(M+1) = u^M * u := pow_succ _ _
  have ha2' : 0 ≤ a^2 := sq_nonneg a
  have hCu : 0 ≤ C/u^(M+1) := by positivity
  have b2 : |a*a1*e/u| ≤ Q1*C/u^(M+1) := by
    rw [abs_div, abs_mul, abs_of_pos hu0, div_le_iff₀ hu0]
    calc |a*a1| * |e| ≤ Q1 * (C/u^(M+1)) := by gcongr
      _ ≤ Q1*C/u^(M+1) * u := by
        rw [mul_div_assoc]; nlinarith [mul_nonneg hQ1 hCu]
  have b3 : |a^2*e'/u| ≤ 2*C/u^(M+1) := by
    rw [abs_div, abs_of_pos hu0, hrr, div_le_iff₀ hu0]
    calc |a^2*e'| ≤ 2*C/u^M := he'
      _ = 2*C/(u^M * u) * u := by field_simp
  have b4 : |a*a1*k/u^(M+1)| ≤ Q1 * K/u^(M+1) := by
    rw [abs_div, abs_mul, abs_of_pos hr]
    gcongr
  have b5 : |a^2*kd/u^(M+1)| ≤ Q2 * Kd/u^(M+1) := by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg ha2']
    gcongr
  have e1 := abs_le.1 he
  have e2 := abs_le.1 b2
  have e3 := abs_le.1 b3
  have e4 := abs_le.1 b4
  have e5 := abs_le.1 b5
  have : ((3 + Q1)*C + Q1 * K + Q2 * Kd)/u^(M+1) = C/u^(M+1) +
      Q1*C/u^(M+1) + 2*C/u^(M+1) + Q1 * K/u^(M+1) +
      Q2 * Kd/u^(M+1) := by ring
  rw [this]
  refine abs_le.2 ⟨by linarith only [e1.1, e2.2, e3.2, e4.2, e5.2],
    by linarith only [e1.2, e2.1, e3.1, e4.1, e5.1]⟩

/-- Bound `|S - (a a₁/u) S_M - (a²/u) S'_M| ≤ 3/2 + Q₁ ∑_{s<M} K_s + Q₂ ∑_{s<M} K'_s` for the
truncated series of the `U'`-expansion of 12.10.4. -/
private lemma CylinderUniformExpansion.abs_negDeriv_series_le {u c t a a1 Sa Q1 Q2 : ℝ} {M : ℕ}
    {K Kd : ℕ → ℝ} (hu1 : 1 ≤ u) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) (ht : c ≤ t)
    (hK : ∀ s t, c ≤ t → |CylinderLiouvilleGreen.coeff s t| ≤ K s)
    (hKd : ∀ s t, c ≤ t → |CylinderLiouvilleGreen.coeffDeriv s t| ≤ Kd s)
    (hS : |Sa - 1| ≤ 1/2) (haa1 : |a*a1| ≤ Q1) (ha2 : a^2 ≤ Q2) :
    |Sa - a*a1/u * CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M u t -
      a^2/u * CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M u t| ≤
      3/2 + Q1 * (∑ s ∈ Finset.range M, K s) + Q2 * ∑ s ∈ Finset.range M, Kd s := by
  have hu0 : 0 < u := by linarith
  have ha2' : 0 ≤ a^2 := sq_nonneg a
  have hSa3 : |Sa| ≤ 3/2 :=
      abs_le.2 ⟨by linarith [(abs_le.1 hS).1], by linarith [(abs_le.1 hS).2]⟩
  have c1 : |a*a1/u *
      CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M u t| ≤ Q1 * ∑ s ∈
      Finset.range M, K s := by
    rw [abs_mul, abs_div, abs_of_pos hu0]
    have : |CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M u t| ≤ ∑ s ∈
        Finset.range M, K s := by
      unfold CylinderUniformExpansion.truncSeries
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_div, abs_of_pos (pow_pos hu0 s)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ hu1)).trans (hK s t ht)
    have hq : |a*a1|/u ≤ Q1 := by
      rw [div_le_iff₀ hu0]; exact haa1.trans (le_mul_of_one_le_right hQ1 hu1)
    exact mul_le_mul hq this (abs_nonneg _) hQ1
  have c2 : |a^2/u *
      CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M u t| ≤ Q2 *
      ∑ s ∈ Finset.range M, Kd s := by
    rw [abs_mul, abs_div, abs_of_pos hu0, abs_of_nonneg ha2']
    have : |CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M u t| ≤
        ∑ s ∈ Finset.range M, Kd s := by
      unfold CylinderUniformExpansion.truncSeries
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_div, abs_of_pos (pow_pos hu0 s)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ hu1)).trans (hKd s t ht)
    have hq : a^2/u ≤ Q2 := by
      rw [div_le_iff₀ hu0]; exact ha2.trans (le_mul_of_one_le_right hQ2 hu1)
    exact mul_le_mul hq this (abs_nonneg _) hQ2
  have f1 := abs_le.1 hSa3
  have f2 := abs_le.1 c1
  have f3 := abs_le.1 c2
  exact abs_le.2 ⟨by linarith only [f1.1, f2.2, f3.2], by linarith only [f1.2, f2.1, f3.1]⟩

/-- Combination of the remainder bounds in the `U'`-expansion of 12.10.4 with the Borel-sum
normalizer: `|(Φ/L)(Y - W) + ((Φ - L)/L) W| ≤ (4D + 2B K_W)/r`. -/
private lemma CylinderUniformExpansion.abs_normalized_remainder_le {Φ L YW W D B KW r : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hLpos : 1/2 ≤ L) (hΦl : 1/2 ≤ Φ) (hΦu : Φ ≤ 2)
    (hbo : |Φ - L| ≤ B / r) (hDb : |YW| ≤ D / r) (hWb : |W| ≤ KW) :
    |Φ / L * YW + (Φ - L) / L * W| ≤ (4 * D + 2 * B * KW) * r⁻¹ := by
  have hLp : 0 < L := by linarith only [hLpos]
  have hΦp : 0 < Φ := by linarith only [hΦl]
  have hq1 : Φ / L ≤ 4 := by rw [div_le_iff₀ hLp]; linarith only [hLpos, hΦu]
  have hq2 : |Φ - L| / L ≤ 2*B/r := by
    rw [div_le_iff₀ hLp]
    calc |Φ - L| ≤ B/r := hbo
      _ = 2*B/r * (1/2) := by ring
      _ ≤ 2*B/r * L := by gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hLp, abs_of_pos hΦp]
  calc Φ / L * |YW| + |Φ - L| / L * |W|
      ≤ 4 * (D/r) + 2*B/r * KW := by gcongr
    _ = (4*D + 2*B*KW) * r⁻¹ := by ring

/-- The `U'`-expansion of DLMF 12.10.4 with the normalizer `h(μ)/Φ(μ²)`, `Φ` a Borel sum of
`∑ c_s u^{-s}`. -/
lemma CylinderUniformExpansion.neg_UDeriv_expansion {Φ : ℝ → ℝ}
    (hΦ : ∀ N : ℕ, (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N,
        CylinderLiouvilleGreen.limitCoeff s / u^s) =O[atTop]
      (fun u : ℝ => (u^N)⁻¹)) {μ₁ : ℝ} (hΦb : ∀ μ, μ₁ ≤ μ → 1/2 ≤ Φ (μ^2) ∧ Φ (μ^2) ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderUDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(-(μ:ℂ)/Real.sqrt 2*(parabolicCylinderH μ / (Φ (μ^2) :
            ℂ))*(t^2-1:ℂ)^(1/4:ℂ)*exp
        (-μ^2*parabolicCylinderXi t))) (fun s t => parabolicCylinderOlverB s t) (Ici (1+δ)) := by
  -- the expansion of `U'`
  refine CylinderUniformExpansion.expansion_of_one_le (fun t => by
    simp [parabolicCylinderOlverB, parabolicCylinderOlverV]) fun N hN => ?_
  obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
  set c : ℝ := 1 + δ
  have hc : 1 < c := by linarith
  obtain ⟨C, μ₀, hC, hμ₀, hcore⟩ := CylinderUniformExpansion.neg_core hδ hN
  obtain ⟨B, μ₂, hB, hμ₂, hb⟩ :=
      CylinderUniformExpansion.borel_bound CylinderLiouvilleGreen.limitCoeff hΦ (M+1)
  choose Kd hKd0 hKd' using fun s => CylinderUniformExpansion.neg_bound_coeffDeriv s hc
  choose K hK0 hK using fun s => CylinderLiouvilleGreen.bound_coeff s hc
  obtain ⟨Q1, Q2, hQ1, hQ2, hQ⟩ := CylinderUniformExpansion.neg_bounds hc
  set KW := 3/2 + Q1 * (∑ s ∈ Finset.range M, K s) + Q2 * ∑ s ∈ Finset.range M, Kd s
  refine IsBigO.of_bound (4*((3 + Q1)*C + Q1 * K M + Q2 * Kd M) + 2*B*KW)
    (CylinderLiouvilleGreen.eventually_uniform (max μ₀ (max μ₁ μ₂)) fun μ hμ t ht => ?_)
  have ht' : c ≤ t := ht
  have ht1 : 1 < t := by linarith
  have hμ0 : 0 < μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
  have hμ1 : 1 ≤ μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
  have hu1 : 1 ≤ μ^2 := by nlinarith
  have hu0 : 0 < μ^2 := by positivity
  obtain ⟨hL, hct⟩ := hcore μ ((le_max_left _ _).trans hμ)
  obtain ⟨hS, e, e', he, he', -, hU'⟩ := hct t ht'
  obtain ⟨hΦl, hΦu⟩ := hΦb μ ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
  have hbo := hb μ ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))
  rw [Nat.add_sub_cancel] at he'
  set L := CylinderUniformExpansion.truncSeries
      (fun s _ => CylinderLiouvilleGreen.limitCoeff s) (M+1) (μ^2) 0
  set Sa := CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff (M+1) (μ^2) t
  set Sd := CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv (M+1) (μ^2) t
  set a := CylinderLiouvilleGreen.amplitude t with ha
  set a1 := CylinderLiouvilleGreen.amplitudeDeriv t with ha1
  set Ex := Real.exp (-(μ^2 * parabolicCylinderXi t)) with hEx
  set W := CylinderUniformExpansion.truncSeries CylinderUniformExpansion.negDerivCoeff (M+1)
      (μ^2) t with hWdef
  set H : ℝ := CylinderLiouvilleGreen.normalizer μ with hH
  set Y := (Sa + e) - a*a1*(Sa+e)/μ^2 - a^2*(Sd+e')/μ^2 with hY
  have hLpos : 1/2 ≤ L := by linarith [(abs_le.1 hL).1]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < L).ne'
  have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
  have hh := CylinderLiouvilleGreen.normalizer_pos hμ0
  have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
  have ha0 : 0 < a := CylinderLiouvilleGreen.amplitude_pos ht1
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have h4 : (Ex : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [CylinderUniformExpansion.neg_denominator'_eq μ ht1,
    CylinderUniformExpansion.neg_sum_olverB_eq _ μ ht1,
    CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0,
        CylinderLiouvilleGreen.parabolicCylinderH_eq hμ0]
  rw [CylinderLiouvilleGreen.parabolicCylinderH_eq hμ0] at hU'
  have hU'' : parabolicCylinderUDeriv (-(μ:ℂ)^2/2) ((μ:ℂ)*t*Real.sqrt 2) = (H:ℂ)/(L:ℂ) *
      ((Ex * ((a1 - μ^2 * a⁻¹) * (Sa + e) + a * (Sd + e')) : ℝ) : ℂ) / ((μ:ℂ)*Real.sqrt 2) := by
    rw [← hU']; field_simp
  rw [hU'']
  have hF : (H:ℂ)/(L:ℂ) * ((Ex * ((a1 - μ^2 * a⁻¹) * (Sa + e) + a * (Sd + e')) : ℝ) : ℂ) /
      ((μ:ℂ)*Real.sqrt 2) / (-(μ:ℂ)/Real.sqrt 2 * ((H:ℂ) / (Φ (μ^2) : ℂ)) *
        ((a⁻¹ * Ex : ℝ) : ℂ)) - (W:ℂ) =
      ((Φ (μ^2) / L * (Y - W) + (Φ (μ^2) - L) / L * W : ℝ) : ℂ) := by
    simp only [hY]
    push_cast
    field_simp
    ring
  rw [hF, Complex.norm_real, Real.norm_eq_abs]
  -- bounds
  have hrr : (μ^2)^(M+1) = (μ^2)^M * μ^2 := pow_succ _ _
  have hW : W = Sa - a*a1/μ^2 *
      CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M (μ^2) t -
      a^2/μ^2 * CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M (μ^2) t :=
          CylinderUniformExpansion.neg_truncSeries_B M (μ^2) t hu0.ne'
  have hSa : Sa = CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeff M (μ^2) t +
      CylinderLiouvilleGreen.coeff M t / (μ^2)^M := by
    simp only [Sa, CylinderUniformExpansion.truncSeries, Finset.sum_range_succ]
  have hSd : Sd = CylinderUniformExpansion.truncSeries CylinderLiouvilleGreen.coeffDeriv M (μ^2) t +
      CylinderLiouvilleGreen.coeffDeriv M t / (μ^2)^M := by
    simp only [Sd, CylinderUniformExpansion.truncSeries, Finset.sum_range_succ]
  have hD : Y - W = e - a*a1*e/μ^2 - a^2*e'/μ^2 -
      a*a1*CylinderLiouvilleGreen.coeff M t/(μ^2)^(M+1) -
      a^2*CylinderLiouvilleGreen.coeffDeriv M t/(μ^2)^(M+1) := by
    rw [hW, hY, hSa, hSd, hrr]; field_simp; ring
  obtain ⟨haa1, ha2⟩ := hQ t ht'
  have hDb : |Y - W| ≤ ((3 + Q1)*C + Q1 * K M + Q2 * Kd M)/(μ^2)^(M+1) := by
    rw [hD]
    exact CylinderUniformExpansion.abs_deriv_remainder_le hu1 hC hQ1 hQ2 he he' haa1 ha2
      (hK M t ht') (hKd' M t ht')
  have hWb : |W| ≤ KW := by
    rw [hW]
    exact CylinderUniformExpansion.abs_negDeriv_series_le hu1 hQ1 hQ2 ht' hK hKd' hS haa1 ha2
  exact CylinderUniformExpansion.abs_normalized_remainder_le (by positivity) hB hLpos hΦl hΦu
    hbo hDb hWb

/-- **DLMF 12.10.3 and 12.10.4 with the normalizer of DLMF 12.10.14**: Olver's uniform
expansions of `U(-½μ², μt√2)` and of its derivative for `t ≥ 1+δ`, with one normalizer `g`
satisfying `IsCylinderGNormalizer`. These are the `U`- and `U'`-parts of
`parabolicCylinder_negative_parameter_uniform`. The `U'`-expansion follows from the recessive
Liouville–Green core `CylinderUniformExpansion.core` (via `CylinderUniformExpansion.neg_core`), with
`B_s = A_s - AA'A_{s-1} - A²A_{s-1}'` (DLMF 12.10.13). -/
@[dlmf 12.10.E3, dlmf 12.10.E4, dlmf 12.10.E14]
theorem parabolicCylinder_negative_parameter_uniform_U_UDeriv :
    ∃ g : ℝ → ℂ, IsCylinderGNormalizer g ∧ ∀ δ : ℝ, 0 < δ →
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
            (μ*t*Real.sqrt 2)/(g μ*exp (-μ^2*parabolicCylinderXi t)/(t^2-1:ℂ)^(1/4:ℂ)))
        (fun s t => parabolicCylinderOlverA s t) (Ici (1+δ)) ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderUDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(-(μ:ℂ)/Real.sqrt 2*g μ*(t^2-1:ℂ)^(1/4:ℂ)*exp (-μ^2*parabolicCylinderXi
            t)))
        (fun s t => parabolicCylinderOlverB s t) (Ici (1+δ)) := by
  obtain ⟨Φ, hΦ⟩ := CylinderLiouvilleGreen.exists_asymptotic CylinderLiouvilleGreen.limitCoeff
  have hΦ' : ∀ N : ℕ, (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N,
      CylinderLiouvilleGreen.limitCoeff s / u^s) =O[atTop]
      (fun u : ℝ => (u^N)⁻¹) := hΦ
  -- `Φ(μ²)` stays near `1`
  have hΦ1 : ∃ μ₁ : ℝ, 1 ≤ μ₁ ∧ ∀ μ, μ₁ ≤ μ → 1/2 ≤ Φ (μ^2) ∧ Φ (μ^2) ≤ 2 := by
    obtain ⟨B, μ₁, hB, hμ₁, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ 1
    refine ⟨max μ₁ (2*B+1), le_trans hμ₁ (le_max_left _ _), fun μ hμ => ?_⟩
    have hμ1 : μ₁ ≤ μ := (le_max_left _ _).trans hμ
    have h := hb μ hμ1
    have hS : CylinderLiouvilleGreen.limitCoeffSum 1 (μ^2) = 1 := by
        simp [CylinderLiouvilleGreen.limitCoeffSum, CylinderLiouvilleGreen.limitCoeff_zero]
    rw [hS, pow_one] at h
    have hμB : 2*B+1 ≤ μ := (le_max_right _ _).trans hμ
    have hμ2 : 2*B ≤ μ^2 := by nlinarith
    have : B / μ^2 ≤ 1/2 := by rw [div_le_iff₀ (by nlinarith)]; linarith
    have := abs_le.1 (h.trans this)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨μ₁, hμ₁, hΦb⟩ := hΦ1
  set g : ℝ → ℂ := fun μ => parabolicCylinderH μ / (Φ (μ^2) : ℂ) with hg
  -- `g/h · ∑ c_s μ^{-2s} ∼ 1`
  have hgN : ∀ N : ℕ, (fun μ : ℝ => g μ / parabolicCylinderH μ *
      (∑ s ∈ Finset.range N, (CylinderLiouvilleGreen.limitCoeff s : ℂ) / (μ:ℂ)^(2*s)) - 1) =O[atTop]
      (fun μ : ℝ => (μ:ℂ)^(-(2*N:ℤ))) := by
    intro N
    obtain ⟨B, μ₂, hB, hμ₂, hb⟩ := CylinderLiouvilleGreen.borel_bound hΦ N
    refine IsBigO.of_bound (2*B) ?_
    filter_upwards [eventually_ge_atTop (max μ₁ μ₂)] with μ hμ
    have hμ0 : 0 < μ := by linarith [le_max_left μ₁ μ₂]
    obtain ⟨hΦl, -⟩ := hΦb μ ((le_max_left _ _).trans hμ)
    have hh0 : parabolicCylinderH μ ≠ 0 := by
      rw [CylinderLiouvilleGreen.parabolicCylinderH_eq hμ0]
      exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
    have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
    rw [CylinderLiouvilleGreen.sum_limitCoeff_eq,
        CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
    have heq : parabolicCylinderH μ / (Φ (μ^2) : ℂ) / parabolicCylinderH μ *
        (CylinderLiouvilleGreen.limitCoeffSum N (μ^2) : ℂ) - 1 =
        (((CylinderLiouvilleGreen.limitCoeffSum N (μ^2) - Φ (μ^2)) / Φ (μ^2) : ℝ) : ℂ) := by
      push_cast; field_simp
    simp only [g]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0:ℝ) < Φ (μ^2) by linarith), abs_sub_comm]
    have := hb μ ((le_max_right _ _).trans hμ)
    rw [div_le_iff₀ (by linarith)]
    calc |Φ (μ^2) - CylinderLiouvilleGreen.limitCoeffSum N (μ^2)| ≤ B / (μ^2)^N := this
      _ = 2*B * ((μ^2)^N)⁻¹ * (1/2) := by ring
      _ ≤ 2*B * ((μ^2)^N)⁻¹ * Φ (μ^2) := by gcongr
  refine ⟨g, fun N => ?_, fun δ hδ => ⟨CylinderUniformExpansion.neg_U_expansion hΦ hΦb hδ,
    CylinderUniformExpansion.neg_UDeriv_expansion hΦ hΦb hδ⟩⟩
  · -- the normalizer
    have h := CylinderUniformExpansion.recip_sq (G := fun μ => g μ / parabolicCylinderH μ)
        (a := fun s => (CylinderLiouvilleGreen.limitCoeff s : ℂ))
      CylinderUniformExpansion.limitCoeff_mul_halfGammaSum (fun M => hgN M) (N+1)
    have hγ0 : parabolicCylinderGammaCoeff 0 = 1 := parabolicCylinderGammaCoeff_initial.1
    refine h.congr' ?_ (Eventually.of_forall fun μ => by push_cast; ring_nf)
    filter_upwards [eventually_ne_atTop 0] with μ hμ
    have hμ' : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ
    rw [Finset.sum_range_succ']
    simp only [CylinderUniformExpansion.unitSeq, hγ0, ite_true, Nat.succ_ne_zero, ite_false,
        pow_zero, mul_zero,
      zero_add, div_one, Finset.mul_sum]
    have : ∀ j : ℕ, 1/2 * (parabolicCylinderGammaCoeff (j+1) * 2^(j+1)) / (μ:ℂ)^(2*(j+1)) =
        1/2 * (parabolicCylinderGammaCoeff (j+1) / ((μ:ℂ)^2/2)^(j+1)) := fun j => by
      rw [div_pow, pow_mul]; field_simp
    simp only [this]
    ring

end DLMF.Confluent

end
