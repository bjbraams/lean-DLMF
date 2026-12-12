/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.UniformLG2.PositiveParameterEstimates
import DLMF.ParabolicCylinder.UniformLG2.ExpansionAlgebra

/-!
# Uniform expansions of `U(a,z)` and `U'(a,z)` for positive parameter

The amplitudes and barred coefficients of the positive-parameter uniform expansions, and the
uniform large-parameter expansions of `U(a,z)` and `U'(a,z)` for positive parameter
(DLMF §12.10) with the error terms and the normalizer condition explicit.

## Main definitions

* `CylinderUniformExpansion.posDerivCoeff`: the barred derivative coefficient
  `B̄_s = Ā_s - AA'Ā_{s-1} - A²Ā_{s-1}'`.

## Main results

* `parabolicCylinder_positive_parameter_uniform`: DLMF 12.10.25 and 12.10.29 with a normalizer
  satisfying
  DLMF 12.10.28.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

open Polynomial

/-! ### Positive parameter: the uniform expansions (DLMF 12.10(v)) -/

/-- `A² = (t²+1)^{-1/2}`. -/
lemma CylinderUniformExpansion.posAmplitude_sq (t : ℝ) : CylinderUniformExpansion.posAmplitude t ^ 2
    = (t^2+1) ^ (-(1/2):ℝ) := by
  have hy : 0 < t^2+1 := by positivity
  rw [CylinderUniformExpansion.posAmplitude, ← Real.rpow_natCast ((t^2+1) ^ (-1/4:ℝ)),
      ← Real.rpow_mul hy.le]; norm_num

/-- `A A' = -(t/2)(t²+1)^{-3/2}`. -/
lemma CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv t =
    -(t/2) * (t^2+1) ^ (-(3/2):ℝ) := by
  have hy : 0 < t^2+1 := by positivity
  unfold CylinderUniformExpansion.posAmplitude CylinderUniformExpansion.posAmplitudeDeriv
  rw [mul_left_comm, CylinderLiouvilleGreen.rpow_mul hy (c := -(3/2)) (by norm_num)]

/-- `|A A'| ≤ 1/2`. -/
lemma CylinderUniformExpansion.abs_posAmplitude_mul_posAmplitudeDeriv
    (t : ℝ) : |CylinderUniformExpansion.posAmplitude t *
    CylinderUniformExpansion.posAmplitudeDeriv t| ≤ 1/2 := by
  have hy : 0 < t^2+1 := by positivity
  rw [CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy _), abs_neg, abs_div,
    abs_two]
  have h1 : |t| ≤ (t^2+1) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : (t^2+1) ^ (1/2:ℝ) * (t^2+1) ^ (-(3/2):ℝ) ≤ 1 := by
    rw [CylinderLiouvilleGreen.rpow_mul hy (c := -1) (by norm_num), Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have h3 := Real.rpow_pos_of_pos hy (-(3/2):ℝ)
  calc |t| / 2 * (t^2+1) ^ (-(3/2):ℝ) ≤ (t^2+1) ^ (1/2:ℝ) / 2 * (t^2+1) ^ (-(3/2):ℝ) := by
        gcongr
    _ ≤ 1/2 := by nlinarith

/-- `0 < A² ≤ 1`. -/
lemma CylinderUniformExpansion.posAmplitude_sq_le_one (t : ℝ) :
    CylinderUniformExpansion.posAmplitude t ^ 2 ≤ 1 := by
  have h := CylinderUniformExpansion.posAmplitude_sq_recip t
  have hp : 0 < CylinderUniformExpansion.posAmplitude t ^ 2 := by
      have := CylinderUniformExpansion.posAmplitude_pos t; positivity
  have h1 : 1 ≤ Real.sqrt (t^2+1) := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (t^2+1) := Real.sqrt_le_sqrt (by nlinarith)
  rw [← h] at h1
  exact (one_le_inv₀ hp).1 h1

/-- The barred Olver coefficient is real: `Ū_s(t)/(t²+1)^{3s/2} = Ā_s(t)`. -/
lemma CylinderUniformExpansion.olverUBar_eq (s : ℕ) (t : ℝ) :
    parabolicCylinderOlverUBar s t / ((t:ℂ)^2+1)^(3*(s:ℂ)/2) = (CylinderUniformExpansion.posCoeff s
        t : ℂ) := by
  have hy : 0 < t^2+1 := by positivity
  have e1 : ((t:ℂ)^2+1)^(3*(s:ℂ)/2) = (((t^2+1) ^ (3*(s:ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  have e0 : I^s * aeval (-I * t) (parabolicCylinderOlverU s) =
      (((CylinderUniformExpansion.qPolynomial s).eval t : ℝ) : ℂ) :=
    CylinderUniformExpansion.barPoly_real (CylinderLiouvilleGreen.olverPair_inv s).1 t
  rw [parabolicCylinderOlverUBar, e0, e1, CylinderUniformExpansion.posCoeff,
    Real.rpow_neg hy.le]
  push_cast
  rw [div_eq_mul_inv]

/-- The barred derivative coefficient `B̄_s = Ā_s - AA'Ā_{s-1} - A²Ā_{s-1}'`. -/
@[expose]
noncomputable def CylinderUniformExpansion.posDerivCoeff (s : ℕ) (t : ℝ) : ℝ :=
  if s = 0 then 1 else CylinderUniformExpansion.posCoeff s t -
      CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv t *
      CylinderUniformExpansion.posCoeff (s-1) t -
    CylinderUniformExpansion.posAmplitude t ^ 2 * CylinderUniformExpansion.posCoeffDeriv (s-1) t

/-- The barred Olver coefficient `V̄_s(t)/(t²+1)^{3s/2}` (DLMF 12.10.30) is `B̄_s(t)`. -/
lemma CylinderUniformExpansion.olverVBar_eq (s : ℕ) (t : ℝ) :
    parabolicCylinderOlverVBar s t / ((t:ℂ)^2+1)^(3*(s:ℂ)/2) =
        (CylinderUniformExpansion.posDerivCoeff s t : ℂ) := by
  have hy : 0 < t^2+1 := by positivity
  rcases s with _ | m
  · simp [parabolicCylinderOlverVBar, CylinderUniformExpansion.posDerivCoeff,
      parabolicCylinderOlverV]
  · have hV : parabolicCylinderOlverV (m+1) = parabolicCylinderOlverU (m+1) + C
      (1/2:ℝ)*X*parabolicCylinderOlverU m - (parabolicCylinderOlverPair m).2 := by
      simp [parabolicCylinderOlverV]
    have e1 : I^(m+1) * aeval (-I * t) (parabolicCylinderOlverU (m+1)) =
        (((CylinderUniformExpansion.qPolynomial (m+1)).eval t : ℝ) : ℂ) :=
      CylinderUniformExpansion.barPoly_real (CylinderLiouvilleGreen.olverPair_inv (m+1)).1 t
    have e2 : I^m * aeval (-I * t) (parabolicCylinderOlverU m) =
        (((CylinderUniformExpansion.qPolynomial m).eval t : ℝ) : ℂ) :=
      CylinderUniformExpansion.barPoly_real (CylinderLiouvilleGreen.olverPair_inv m).1 t
    have e3 : I^(m+1) * aeval (-I * t) (parabolicCylinderOlverPair m).2 =
        (((CylinderUniformExpansion.rPolynomial m).eval t : ℝ) : ℂ) :=
      CylinderUniformExpansion.barPoly_real (CylinderLiouvilleGreen.olverPair_inv m).2 t
    have hnum : parabolicCylinderOlverVBar (m+1) t =
        (((CylinderUniformExpansion.qPolynomial (m+1)).eval t + t/2 *
          (CylinderUniformExpansion.qPolynomial m).eval t -
        (CylinderUniformExpansion.rPolynomial m).eval t : ℝ) : ℂ) := by
      rw [parabolicCylinderOlverVBar, hV]
      simp only [map_add, map_sub, map_mul, aeval_C, aeval_X]
      push_cast
      linear_combination e1 + ((t:ℂ)/2) * e2 - e3 +
        (-(t:ℂ)/2 * I^m * aeval (-I * (t:ℂ)) (parabolicCylinderOlverU m)) * Complex.I_sq
    have e4 : ((t:ℂ)^2+1)^(3*((m+1:ℕ):ℂ)/2) = (((t^2+1) ^ (3*((m+1:ℕ):ℝ)/2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
    rw [hnum, e4]
    have hPb : CylinderUniformExpansion.posDerivCoeff (m+1) t =
        ((CylinderUniformExpansion.qPolynomial (m+1)).eval t + t/2 *
          (CylinderUniformExpansion.qPolynomial m).eval t -
        (CylinderUniformExpansion.rPolynomial m).eval t) * ((t^2+1) ^ (3*((m+1:ℕ):ℝ)/2))⁻¹ := by
      simp only [CylinderUniformExpansion.posDerivCoeff, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]
      rw [CylinderUniformExpansion.posAmplitude_mul_posAmplitudeDeriv,
          CylinderUniformExpansion.posAmplitude_sq, CylinderUniformExpansion.posCoeff,
          CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.posCoeffDeriv,
          ← Real.rpow_neg hy.le]
      have a1 : (t^2+1) ^ (-(3/2):ℝ) * (t^2+1) ^ (-(3*(m:ℝ)/2)) = (t^2+1) ^ (-(3*((m+1:ℕ):ℝ)/2)) :=
        CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
      have a2 : (t^2+1) ^ (-(1/2):ℝ) * (t^2+1) ^ (-((3*(m:ℝ)+2)/2)) =
          (t^2+1) ^ (-(3*((m+1:ℕ):ℝ)/2)) := CylinderLiouvilleGreen.rpow_mul hy (by push_cast; ring)
      have a3 : (3*((m+1:ℕ):ℝ)/2) = 3*((m+1 : ℕ) : ℝ)/2 := rfl
      push_cast at a1 a2 ⊢
      linear_combination ((t/2) * (CylinderUniformExpansion.qPolynomial m).eval t) * a1 +
          (-(CylinderUniformExpansion.rPolynomial m).eval t) * a2
    rw [hPb]
    push_cast
    rw [div_eq_mul_inv]

/-- `T_{N+1}(B̄) = T_{N+1}(Ā) - AA'u^{-1}T_N(Ā) - A²u^{-1}T_N(Ā')`. -/
lemma CylinderUniformExpansion.truncSeries_posDerivCoeff (M : ℕ) (u t : ℝ) (hu : u ≠ 0) :
    CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posDerivCoeff (M+1) u t =
        CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff (M+1) u t -
      CylinderUniformExpansion.posAmplitude t * CylinderUniformExpansion.posAmplitudeDeriv t / u *
          CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff M u t -
      CylinderUniformExpansion.posAmplitude t ^ 2 / u *
          CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv M u t := by
  induction M with
  | zero =>
    simp [CylinderUniformExpansion.truncSeries, CylinderUniformExpansion.posDerivCoeff,
        CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.qPolynomial,
        CylinderUniformExpansion.barPoly, parabolicCylinderOlverU, parabolicCylinderOlverPair]
  | succ M ih =>
    simp only [CylinderUniformExpansion.truncSeries] at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M+1), Finset.sum_range_succ _ M,
      Finset.sum_range_succ _ M]
    simp only [CylinderUniformExpansion.posDerivCoeff, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
    field_simp
    ring

/-- A bound for the truncated series. -/
lemma CylinderUniformExpansion.abs_truncSeries_le {a : ℕ → ℝ → ℝ} {K : ℕ → ℝ}
    (ha : ∀ s t, |a s t| ≤ K s) (M : ℕ)
    {u : ℝ} (hu : 1 ≤ u) (t : ℝ) : |CylinderUniformExpansion.truncSeries a M u t| ≤ ∑ s ∈
        Finset.range M, K s := by
  unfold CylinderUniformExpansion.truncSeries
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_div, abs_of_pos (pow_pos (by linarith : (0:ℝ) < u) s)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hu)).trans (ha s t)

/-- Borel bound for the Borel sum of real coefficients, composed with `u = μ²`. -/
lemma CylinderUniformExpansion.borel_bound (c : ℕ → ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ N : ℕ,
    (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N, c s / u^s) =O[atTop] (fun u : ℝ => (u^N)⁻¹))
    (N : ℕ) : ∃ B μ₁ : ℝ, 0 ≤ B ∧ 1 ≤ μ₁ ∧ ∀ μ, μ₁ ≤ μ →
      |Φ (μ^2) - CylinderUniformExpansion.truncSeries (fun s _ => c s) N (μ^2) 0| ≤
          B / (μ^2)^N := by
  obtain ⟨B, hB⟩ := (hΦ N).bound
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (hB.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨max B 0, max 1 u₁, le_max_right _ _, le_max_left _ _, fun μ hμ => ?_⟩
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμu : u₁ ≤ μ^2 := by nlinarith [le_max_right 1 u₁]
  obtain ⟨h1, h2⟩ := hu₁ (μ^2) hμu
  have hpos : 0 < (μ^2)^N := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hpos] at h1
  rw [CylinderUniformExpansion.truncSeries]
  calc _ ≤ B * ((μ^2)^N)⁻¹ := h1
    _ ≤ max B 0 * ((μ^2)^N)⁻¹ := by gcongr; exact le_max_left _ _
    _ = max B 0 / (μ^2)^N := by rw [div_eq_mul_inv]

/-- The denominator `G e^{-μ²ξ̄}(t²+1)^{-1/4}` in real form. -/
lemma CylinderUniformExpansion.denominator_eq (μ t : ℝ) (G : ℂ) :
    G * cexp (-(μ:ℂ)^2 * (parabolicCylinderXiBar t : ℂ)) / ((t:ℂ)^2+1)^(1/4:ℂ) =
      G * ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) :
          ℝ) : ℂ) := by
  have hy : 0 < t^2+1 := by positivity
  have e1 : ((t:ℂ)^2+1)^(1/4:ℂ) = (((t^2+1) ^ (1/4:ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  have hp : 0 < (t^2+1) ^ (1/4:ℝ) := Real.rpow_pos_of_pos hy _
  rw [e1, CylinderUniformExpansion.posAmplitude, show (-1/4:ℝ) = -(1/4) by norm_num,
                                                                             Real.rpow_neg hy.le]
  have hp' : (((t^2+1) ^ (1/4:ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- The denominator `G (t²+1)^{1/4} e^{-μ²ξ̄}` in real form. -/
lemma CylinderUniformExpansion.denominator'_eq (μ t : ℝ) (G : ℂ) :
    G * ((t:ℂ)^2+1)^(1/4:ℂ) * cexp (-(μ:ℂ)^2 * (parabolicCylinderXiBar t : ℂ)) =
      G * (((CylinderUniformExpansion.posAmplitude t)⁻¹ *
          Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) := by
  have hy : 0 < t^2+1 := by positivity
  have e1 : ((t:ℂ)^2+1)^(1/4:ℂ) = (((t^2+1) ^ (1/4:ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy.le]; push_cast; rfl
  rw [e1, CylinderUniformExpansion.posAmplitude, show (-1/4:ℝ) = -(1/4) by
      norm_num, Real.rpow_neg hy.le, inv_inv]
  push_cast
  ring_nf

/-- The series of `Ū_s/(t²+1)^{3s/2}` is the real series of `Ā_s`. -/
lemma CylinderUniformExpansion.sum_UBar_eq (N : ℕ) (μ t : ℝ) :
    ∑ s ∈ Finset.range N, parabolicCylinderOlverUBar s t / ((t:ℂ)^2+1)^(3*(s:ℂ)/2) / (μ:ℂ)^(2*s) =
      (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff N (μ^2) t : ℂ) := by
  rw [CylinderUniformExpansion.truncSeries]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [CylinderUniformExpansion.olverUBar_eq, pow_mul]

/-- The series of `V̄_s/(t²+1)^{3s/2}` is the real series of `B̄_s`. -/
lemma CylinderUniformExpansion.sum_VBar_eq (N : ℕ) (μ t : ℝ) :
    ∑ s ∈ Finset.range N, parabolicCylinderOlverVBar s t / ((t:ℂ)^2+1)^(3*(s:ℂ)/2) / (μ:ℂ)^(2*s) =
      (CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posDerivCoeff N
          (μ^2) t : ℂ) := by
  rw [CylinderUniformExpansion.truncSeries]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [CylinderUniformExpansion.olverVBar_eq, pow_mul]

/-- The series `∑ c̄_s μ^{-2s}` is real. -/
lemma CylinderUniformExpansion.sum_barLimitCoeff_eq (N : ℕ) (μ : ℝ) :
    ∑ s ∈ Finset.range N, (CylinderUniformExpansion.barLimitCoeff s : ℂ) / (μ:ℂ)^(2*s) =
      (CylinderUniformExpansion.truncSeries (fun s _ => CylinderUniformExpansion.barLimitCoeff s) N
          (μ^2) 0 : ℂ) := by
  rw [CylinderUniformExpansion.truncSeries]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pow_mul]

/-- A uniform expansion holds for all `N` once it holds for `N ≥ 1` and the leading
coefficient is `1`. -/
lemma CylinderUniformExpansion.expansion_of_one_le {F : ℝ → ℝ → ℂ} {Cf : ℕ → ℝ → ℂ} {S : Set ℝ}
    (h0 : ∀ t, Cf 0 t = 1)
    (h : ∀ N : ℕ, 1 ≤ N → (fun p : ℝ × ℝ => F p.1 p.2 -
      ∑ s ∈ Finset.range N, Cf s p.2/(p.1:ℂ)^(2*s)) =O[parabolicCylinderUniformFilter S]
      (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*N:ℤ)))) :
    HasCylinderUniformExpansion F Cf S := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 := h 1 le_rfl
    have hb : (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(1:ℕ):ℤ))) =O[parabolicCylinderUniformFilter S]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) := by
      refine IsBigO.of_bound 1 (CylinderLiouvilleGreen.eventually_uniform 1 fun μ hμ t _ => ?_)
      rw [CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith),
          CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul (by linarith)]
      simp only [pow_zero, inv_one, one_mul, pow_one]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hc : (fun _ : ℝ × ℝ => (1:ℂ)) =O[parabolicCylinderUniformFilter S]
        (fun p : ℝ × ℝ => (p.1:ℂ)^(-(2*(0:ℕ):ℤ))) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun p => by simp)
    refine ((h1.trans hb).add hc).congr_left fun p => ?_
    simp [h0]
  · exact h N hN

/-- A Borel sum with leading coefficient one stays between one half and two along `μ²`.
These bounds justify dividing by the normalizing function in the uniform cylinder expansions. -/
private lemma borel_sum_bounds_near_one {c : ℕ → ℝ} {Φ : ℝ → ℝ} (hc0 : c 0 = 1)
    (hΦ : ∀ N : ℕ, (fun u : ℝ => Φ u - ∑ s ∈ Finset.range N, c s / u ^ s)
      =O[atTop] (fun u : ℝ => (u ^ N)⁻¹)) :
    ∃ μ₁ : ℝ, 1 ≤ μ₁ ∧ ∀ μ, μ₁ ≤ μ → 1 / 2 ≤ Φ (μ ^ 2) ∧ Φ (μ ^ 2) ≤ 2 := by
  obtain ⟨B, μ₁, hB, hμ₁, hb⟩ := CylinderUniformExpansion.borel_bound c hΦ 1
  refine ⟨max μ₁ (2*B+1), le_trans hμ₁ (le_max_left _ _), fun μ hμ => ?_⟩
  have hμ1 : μ₁ ≤ μ := (le_max_left _ _).trans hμ
  have h := hb μ hμ1
  have hS : CylinderUniformExpansion.truncSeries (fun s _ => c s) 1 (μ^2) 0 = 1 := by
      simp [CylinderUniformExpansion.truncSeries, hc0]
  rw [hS, pow_one] at h
  have hμB : 2*B+1 ≤ μ := (le_max_right _ _).trans hμ
  have hμ2 : 2*B ≤ μ^2 := by nlinarith
  have : B / μ^2 ≤ 1/2 := by rw [div_le_iff₀ (by nlinarith)]; linarith
  have := abs_le.1 (h.trans this)
  constructor <;> linarith [this.1, this.2]

/-- **DLMF 12.10.25 and 12.10.29 with the normalizer of DLMF 12.10.28** (Olver's uniform
expansions of `U(½μ², μt√2)` and its derivative, uniformly for all real `t`). The normalizer is
`g(μ) = 1/(μ√2 h(μ) Φ(μ²))`, where `Φ` is a Borel sum of `∑ c̄_s u^{-s}`; the whole-line
Liouville–Green expansion (`CylinderUniformExpansion.pos_core`) gives both expansions, and the
formal identity `(∑ (-1)^s c_s u^{-s}) · ½(1 + ∑ (-1)^s γ_s (u/2)^{-s}) = 1`
(`CylinderUniformExpansion.signTwistLimitCoeff_mul_halfGammaSum`) gives
`IsCylinderGBarNormalizer g`. -/
@[dlmf 12.10.E25, dlmf 12.10.E29]
theorem parabolicCylinder_positive_parameter_uniform :
    ∃ g : ℝ → ℂ, IsCylinderGBarNormalizer g ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderU (μ^2/2)
            (μ*t*Real.sqrt 2)/(g μ*exp (-μ^2*parabolicCylinderXiBar t)/(t^2+1:ℂ)^(1/4:ℂ)))
        (fun s t => parabolicCylinderOlverUBar s t/(t^2+1:ℂ)^(3*(s:ℂ)/2)) univ ∧
        HasCylinderUniformExpansion
        (fun μ t => parabolicCylinderUDeriv (μ^2/2)
        (μ*t*Real.sqrt 2)/(-(μ:ℂ)/Real.sqrt 2*g μ*(t^2+1:ℂ)^(1/4:ℂ)*exp (-μ^2*parabolicCylinderXiBar
            t)))
        (fun s t => parabolicCylinderOlverVBar s t/(t^2+1:ℂ)^(3*(s:ℂ)/2)) univ := by
  obtain ⟨Φ, hΦ⟩ := CylinderLiouvilleGreen.exists_asymptotic CylinderUniformExpansion.barLimitCoeff
  have hc0 : CylinderUniformExpansion.barLimitCoeff 0 = 1 := by
      rw [CylinderUniformExpansion.barLimitCoeff, CylinderUniformExpansion.qPolynomial_coeff];
      simp [CylinderLiouvilleGreen.limitCoeff_zero]
  obtain ⟨μ₁, hμ₁, hΦb⟩ := borel_sum_bounds_near_one hc0 hΦ

  set g : ℝ → ℂ := fun μ => (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) /
      (Φ (μ^2) : ℂ) with hg
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  have hgH : ∀ μ, 0 < μ → (Φ (μ^2) : ℂ) ≠ 0 →
      g μ * μ * Real.sqrt 2 * parabolicCylinderH μ = 1 / (Φ (μ^2) : ℂ) := by
    intro μ hμ hΦ0
    have hh : (CylinderLiouvilleGreen.normalizer μ : ℂ) ≠ 0 := by
        exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ).ne'
    have hμ' : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    rw [CylinderLiouvilleGreen.parabolicCylinderH_eq hμ]; simp only [g]; push_cast; field_simp
  refine ⟨g, fun N => ?_, ?_, ?_⟩
  · -- the normalizer
    have had : CylinderUniformExpansion.cauchyProduct
        (fun s => (CylinderUniformExpansion.barLimitCoeff s : ℂ))
        (fun n => 1/2 * (CylinderUniformExpansion.unitSeq n + (-1)^n * (parabolicCylinderGammaCoeff
            n * 2^n))) =
            CylinderUniformExpansion.unitSeq := by
      have e : (fun s => (CylinderUniformExpansion.barLimitCoeff s : ℂ)) =
          CylinderUniformExpansion.signTwist
          (fun s => (CylinderLiouvilleGreen.limitCoeff s : ℂ)) := by
        funext s; simp [CylinderUniformExpansion.signTwist, CylinderUniformExpansion.barLimitCoeff,
            CylinderUniformExpansion.qPolynomial_coeff]
      rw [e]; exact CylinderUniformExpansion.signTwistLimitCoeff_mul_halfGammaSum
    have hG : ∀ M : ℕ, (fun μ : ℝ => (g μ * μ * Real.sqrt 2 * parabolicCylinderH μ) *
        (∑ s ∈ Finset.range M, (CylinderUniformExpansion.barLimitCoeff s : ℂ) /
            (μ:ℂ)^(2*s)) - 1) =O[atTop]
        (fun μ : ℝ => (μ:ℂ)^(-(2*M:ℤ))) := by
      intro M
      obtain ⟨B, μ₂, hB, hμ₂, hb⟩ :=
          CylinderUniformExpansion.borel_bound CylinderUniformExpansion.barLimitCoeff hΦ M
      refine IsBigO.of_bound (2*B) ?_
      filter_upwards [eventually_ge_atTop (max μ₁ μ₂)] with μ hμ
      have hμ0 : 0 < μ := by linarith [le_max_left μ₁ μ₂]
      obtain ⟨hΦl, -⟩ := hΦb μ ((le_max_left _ _).trans hμ)
      have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
      rw [hgH μ hμ0 hΦ0, CylinderUniformExpansion.sum_barLimitCoeff_eq,
          CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
      set L := CylinderUniformExpansion.truncSeries
          (fun s _ => CylinderUniformExpansion.barLimitCoeff s) M (μ^2) 0
      have heq : 1 / (Φ (μ^2) : ℂ) * (L : ℂ) - 1 = (((L - Φ (μ^2)) / Φ (μ^2) : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (show (0:ℝ) < Φ (μ^2) by linarith), abs_sub_comm]
      have := hb μ ((le_max_right _ _).trans hμ)
      rw [div_le_iff₀ (by linarith)]
      calc |Φ (μ^2) - L| ≤ B / (μ^2)^M := this
        _ = 2*B * ((μ^2)^M)⁻¹ * (1/2) := by ring
        _ ≤ 2*B * ((μ^2)^M)⁻¹ * Φ (μ^2) := by gcongr
    have h := CylinderUniformExpansion.recip_sq had hG (N+1)
    have hγ0 : parabolicCylinderGammaCoeff 0 = 1 := parabolicCylinderGammaCoeff_initial.1
    refine h.congr' ?_ (Eventually.of_forall fun μ => by push_cast; ring_nf)
    filter_upwards [eventually_ne_atTop 0] with μ hμ
    have hμ' : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ
    rw [Finset.sum_range_succ']
    simp only [CylinderUniformExpansion.unitSeq, hγ0, ite_true, Nat.succ_ne_zero, ite_false,
        pow_zero, mul_zero,
      zero_add, div_one, Finset.mul_sum, mul_one]
    have : ∀ j : ℕ, 1/2 * ((-1)^(j+1) * (parabolicCylinderGammaCoeff (j+1) * 2^(j+1))) /
        (μ:ℂ)^(2*(j+1)) =
        1/2 * ((-1)^(j+1) * parabolicCylinderGammaCoeff (j+1) / ((μ:ℂ)^2/2)^(j+1)) := fun j => by
      rw [div_pow, pow_mul]; field_simp
    simp only [this]
    ring
  · -- the expansion of `U`
    refine CylinderUniformExpansion.expansion_of_one_le (fun t => by
      show parabolicCylinderOlverUBar 0 t / _ = 1
      rw [CylinderUniformExpansion.olverUBar_eq]
      simp [CylinderUniformExpansion.posCoeff, CylinderUniformExpansion.qPolynomial,
          CylinderUniformExpansion.barPoly, parabolicCylinderOlverU, parabolicCylinderOlverPair])
              fun N hN => ?_
    obtain ⟨C, μ₀, hC, hμ₀, hcore⟩ := CylinderUniformExpansion.pos_core hN
    obtain ⟨B, μ₂, hB, hμ₂, hb⟩ :=
        CylinderUniformExpansion.borel_bound CylinderUniformExpansion.barLimitCoeff hΦ N
    refine IsBigO.of_bound (4*C + 3*B)
        (CylinderLiouvilleGreen.eventually_uniform (max μ₀ (max μ₁ μ₂))
      fun μ hμ t _ => ?_)
    have hμ0 : 0 < μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
    obtain ⟨hL, hct⟩ := hcore μ ((le_max_left _ _).trans hμ)
    obtain ⟨hS, e, e', he, -, hU, -⟩ := hct t
    obtain ⟨hΦl, hΦu⟩ := hΦb μ ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
    have hbo := hb μ ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))
    set L := CylinderUniformExpansion.truncSeries
        (fun s _ => CylinderUniformExpansion.barLimitCoeff s) N (μ^2) 0
    set S := CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff N (μ^2) t
    have hLpos : 1/2 ≤ L := by linarith [(abs_le.1 hL).1]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < L).ne'
    have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
    have hH0 : (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have := CylinderLiouvilleGreen.normalizer_pos hμ0
      exact_mod_cast (by positivity : (0:ℝ) <
                           (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹).ne'
    have hAe : ((CylinderUniformExpansion.posAmplitude t *
        Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (CylinderUniformExpansion.posAmplitude_pos t) (Real.exp_pos _)).ne'
    simp only
    rw [CylinderUniformExpansion.denominator_eq, CylinderUniformExpansion.sum_UBar_eq,
        CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0, hU]
    have hF : (((μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ : ℝ) : ℂ) / (L : ℂ) *
        ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar t)) *
            (S + e) : ℝ) : ℂ) /
        (g μ * ((CylinderUniformExpansion.posAmplitude t * Real.exp (-(μ^2 * parabolicCylinderXiBar
            t)) : ℝ) :
            ℂ)) - (S : ℂ) =
        ((Φ (μ^2) / L * e + (Φ (μ^2) - L) / L * S : ℝ) : ℂ) := by
      have h1 : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
      have h2 : (CylinderLiouvilleGreen.normalizer μ : ℂ) ≠ 0 := by
          exact_mod_cast (CylinderLiouvilleGreen.normalizer_pos hμ0).ne'
      have h3 : (CylinderUniformExpansion.posAmplitude t : ℂ) ≠ 0 := by
          exact_mod_cast (CylinderUniformExpansion.posAmplitude_pos t).ne'
      have h4 : ((Real.exp (-(μ^2 * parabolicCylinderXiBar t)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_pos _).ne'
      simp only [g]
      push_cast at h4 ⊢
      field_simp
      ring
    rw [hF, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by linarith : (0:ℝ) < L),
      abs_of_pos (by linarith : (0:ℝ) < Φ (μ^2))]
    have hp : 0 < (μ^2)^N := by positivity
    have h1 : Φ (μ^2) / L ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hS3 : |S| ≤ 3/2 := abs_le.2 ⟨by linarith [(abs_le.1 hS).1], by linarith [(abs_le.1 hS).2]⟩
    calc Φ (μ^2) / L * |e| + |Φ (μ^2) - L| / L * |S|
        ≤ 4 * (C / (μ^2)^N) + (B / (μ^2)^N) / (1/2) * (3/2) := by
          gcongr
      _ = (4*C + 3*B) * ((μ^2)^N)⁻¹ := by ring
  · -- the expansion of `U'`
    refine CylinderUniformExpansion.expansion_of_one_le (fun t => by
      show parabolicCylinderOlverVBar 0 t / _ = 1
      rw [CylinderUniformExpansion.olverVBar_eq];
          simp [CylinderUniformExpansion.posDerivCoeff]) fun N hN => ?_
    obtain ⟨M, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by omega⟩
    obtain ⟨C, μ₀, hC, hμ₀, hcore⟩ := CylinderUniformExpansion.pos_core hN
    obtain ⟨B, μ₂, hB, hμ₂, hb⟩ :=
        CylinderUniformExpansion.borel_bound CylinderUniformExpansion.barLimitCoeff hΦ (M+1)
    choose Kd hKd using CylinderUniformExpansion.abs_posCoeffDeriv_le
    have hKd0 : ∀ s, 0 ≤ Kd s := fun s => by
      have := (abs_nonneg _).trans (hKd s 0); norm_num at this; exact this
    have hKd' : ∀ s t, |CylinderUniformExpansion.posCoeffDeriv s t| ≤ Kd s := fun s t =>
      (hKd s t).trans (mul_le_of_le_one_right (hKd0 s)
        (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])))
    set K : ℕ → ℝ := fun s => ∑ i ∈
        Finset.range (3*s+1), |(CylinderUniformExpansion.qPolynomial s).coeff i| with hKdef
    have hK0 : ∀ s, 0 ≤ K s := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hK : ∀ s t, |CylinderUniformExpansion.posCoeff s t| ≤ K s :=
        CylinderUniformExpansion.abs_posCoeff_le
    set KW := 3/2 + (∑ s ∈ Finset.range M, K s) + ∑ s ∈ Finset.range M, Kd s with hKW
    refine IsBigO.of_bound (4*(4*C + K M + Kd M) + 2*B*KW)
      (CylinderLiouvilleGreen.eventually_uniform (max μ₀ (max μ₁ μ₂)) fun μ hμ t _ => ?_)
    have hμ0 : 0 < μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
    have hμ1 : 1 ≤ μ := by linarith [le_max_left μ₀ (max μ₁ μ₂)]
    have hu1 : 1 ≤ μ^2 := by nlinarith
    have hu0 : 0 < μ^2 := by positivity
    obtain ⟨hL, hct⟩ := hcore μ ((le_max_left _ _).trans hμ)
    obtain ⟨hS, e, e', he, he', -, hU'⟩ := hct t
    obtain ⟨hΦl, hΦu⟩ := hΦb μ ((le_max_left _ _).trans ((le_max_right _ _).trans hμ))
    have hbo := hb μ ((le_max_right _ _).trans ((le_max_right _ _).trans hμ))
    rw [Nat.add_sub_cancel] at he'
    set L := CylinderUniformExpansion.truncSeries
        (fun s _ => CylinderUniformExpansion.barLimitCoeff s) (M+1) (μ^2) 0
    set Sa := CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff (M+1) (μ^2) t
    set Sd := CylinderUniformExpansion.truncSeries
        CylinderUniformExpansion.posCoeffDeriv (M+1) (μ^2) t
    set a := CylinderUniformExpansion.posAmplitude t with ha
    set a1 := CylinderUniformExpansion.posAmplitudeDeriv t with ha1
    set Ex := Real.exp (-(μ^2 * parabolicCylinderXiBar t)) with hEx
    set W := CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posDerivCoeff (M+1)
        (μ^2) t with hWdef
    set H : ℝ := (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹ with hH
    set Y := (Sa + e) - a*a1*(Sa+e)/μ^2 - a^2*(Sd+e')/μ^2 with hY
    have hLpos : 1/2 ≤ L := by linarith [(abs_le.1 hL).1]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < L).ne'
    have hΦ0 : (Φ (μ^2) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < Φ (μ^2)).ne'
    have hh := CylinderLiouvilleGreen.normalizer_pos hμ0
    have hH0 : (H : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0:ℝ) <
                           (μ * Real.sqrt 2 * CylinderLiouvilleGreen.normalizer μ)⁻¹).ne'
    have h1 : (μ:ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    have h2 : (CylinderLiouvilleGreen.normalizer μ : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have ha0 : 0 < a := CylinderUniformExpansion.posAmplitude_pos t
    have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have h4 : (Ex : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    simp only
    rw [CylinderUniformExpansion.denominator'_eq, CylinderUniformExpansion.sum_VBar_eq,
        CylinderLiouvilleGreen.norm_ofReal_zpow_neg_two_mul hμ0]
    have hU'' : parabolicCylinderUDeriv ((μ:ℂ)^2/2) ((μ:ℂ)*t*Real.sqrt 2) = (H:ℂ)/(L:ℂ) *
        ((Ex * ((a1 - μ^2 * a⁻¹) * (Sa + e) + a * (Sd + e')) : ℝ) : ℂ) / ((μ:ℂ)*Real.sqrt 2) := by
      rw [← hU']; field_simp
    rw [hU'']
    have hF : (H:ℂ)/(L:ℂ) * ((Ex * ((a1 - μ^2 * a⁻¹) * (Sa + e) + a * (Sd + e')) : ℝ) : ℂ) /
        ((μ:ℂ)*Real.sqrt 2) / (-(μ:ℂ)/Real.sqrt 2 * g μ * ((a⁻¹ * Ex : ℝ) : ℂ)) - (W:ℂ) =
        ((Φ (μ^2) / L * (Y - W) + (Φ (μ^2) - L) / L * W : ℝ) : ℂ) := by
      simp only [g, hY]
      rw [← hH]
      push_cast
      field_simp
      ring
    rw [hF, Complex.norm_real, Real.norm_eq_abs]
    -- bounds
    have hr : 0 < (μ^2)^(M+1) := by positivity
    have hrM : 0 < (μ^2)^M := by positivity
    have hrr : (μ^2)^(M+1) = (μ^2)^M * μ^2 := pow_succ _ _
    have hW : W = Sa - a*a1/μ^2 *
        CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff M (μ^2) t -
        a^2/μ^2 * CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv M
            (μ^2) t := CylinderUniformExpansion.truncSeries_posDerivCoeff M (μ^2) t hu0.ne'
    have hSa : Sa = CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff M (μ^2) t
        + CylinderUniformExpansion.posCoeff M t / (μ^2)^M := by
      simp only [Sa, CylinderUniformExpansion.truncSeries, Finset.sum_range_succ]
    have hSd : Sd = CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv M
        (μ^2) t + CylinderUniformExpansion.posCoeffDeriv M t / (μ^2)^M := by
      simp only [Sd, CylinderUniformExpansion.truncSeries, Finset.sum_range_succ]
    have hD : Y - W = e - a*a1*e/μ^2 - a^2*e'/μ^2 -
        a*a1*CylinderUniformExpansion.posCoeff M t/(μ^2)^(M+1) -
        a^2*CylinderUniformExpansion.posCoeffDeriv M t/(μ^2)^(M+1) := by
      rw [hW, hY, hSa, hSd, hrr]; field_simp; ring
    have haa1 : |a*a1| ≤ 1/2 := CylinderUniformExpansion.abs_posAmplitude_mul_posAmplitudeDeriv t
    have ha2 : a^2 ≤ 1 := CylinderUniformExpansion.posAmplitude_sq_le_one t
    have ha2' : 0 ≤ a^2 := sq_nonneg a
    have b2 : |a*a1*e/μ^2| ≤ C/(μ^2)^(M+1) := by
      rw [abs_div, abs_mul, abs_of_pos hu0, div_le_iff₀ hu0]
      calc |a*a1| * |e| ≤ 1/2 * (C/(μ^2)^(M+1)) := by gcongr
        _ ≤ C/(μ^2)^(M+1) * μ^2 := by
          have : 0 ≤ C/(μ^2)^(M+1) := by positivity
          nlinarith
    have b3 : |a^2*e'/μ^2| ≤ 2*C/(μ^2)^(M+1) := by
      rw [abs_div, abs_of_pos hu0, hrr, div_le_iff₀ hu0]
      calc |a^2*e'| ≤ 2*C/(μ^2)^M := he'
        _ = 2*C/((μ^2)^M * μ^2) * μ^2 := by field_simp
    have b4 : |a*a1*CylinderUniformExpansion.posCoeff M t/(μ^2)^(M+1)| ≤ K M/(μ^2)^(M+1) := by
      rw [abs_div, abs_mul, abs_of_pos hr]
      gcongr
      calc |a*a1| * |CylinderUniformExpansion.posCoeff M t| ≤ 1/2 * K M := by gcongr; exact hK M t
        _ ≤ K M := by linarith [hK0 M]
    have b5 : |a^2*CylinderUniformExpansion.posCoeffDeriv M t/(μ^2)^(M+1)| ≤ Kd M/(μ^2)^(M+1) := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_nonneg ha2']
      gcongr
      calc a^2 * |CylinderUniformExpansion.posCoeffDeriv M t| ≤ 1 * Kd M := by
             gcongr; exact hKd' M t
        _ = Kd M := one_mul _
    have hDb : |Y - W| ≤ (4*C + K M + Kd M)/(μ^2)^(M+1) := by
      rw [hD]
      have e1 := abs_le.1 he
      have e2 := abs_le.1 b2
      have e3 := abs_le.1 b3
      have e4 := abs_le.1 b4
      have e5 := abs_le.1 b5
      have : (4*C + K M + Kd M)/(μ^2)^(M+1) = C/(μ^2)^(M+1) + C/(μ^2)^(M+1) +
          2*C/(μ^2)^(M+1) + K M/(μ^2)^(M+1) + Kd M/(μ^2)^(M+1) + 0 := by ring
      have hz : 0 ≤ C/(μ^2)^(M+1) := by positivity
      rw [this]
      refine abs_le.2 ⟨by linarith only [e1.1, e2.2, e3.2, e4.2, e5.2],
        by linarith only [e1.2, e2.1, e3.1, e4.1, e5.1]⟩
    have hWb : |W| ≤ KW := by
      rw [hW]
      have hSa3 : |Sa| ≤ 3/2 :=
          abs_le.2 ⟨by linarith [(abs_le.1 hS).1], by linarith [(abs_le.1 hS).2]⟩
      have c1 : |a*a1/μ^2 *
          CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff M (μ^2) t| ≤ ∑ s ∈
          Finset.range M, K s := by
        rw [abs_mul, abs_div, abs_of_pos hu0]
        have := CylinderUniformExpansion.abs_truncSeries_le hK M hu1 t
        have hq : |a*a1|/μ^2 ≤ 1 := by rw [div_le_iff₀ hu0]; linarith
        calc |a*a1|/μ^2 * |CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeff M
               (μ^2) t| ≤ 1 * ∑ s ∈ Finset.range M, K s := by
              gcongr
          _ = _ := one_mul _
      have c2 : |a^2/μ^2 *
          CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv M (μ^2) t| ≤
          ∑ s ∈ Finset.range M, Kd s := by
        rw [abs_mul, abs_div, abs_of_pos hu0, abs_of_nonneg ha2']
        have := CylinderUniformExpansion.abs_truncSeries_le hKd' M hu1 t
        have hq : a^2/μ^2 ≤ 1 := by rw [div_le_iff₀ hu0]; linarith
        calc a^2/μ^2 * |CylinderUniformExpansion.truncSeries CylinderUniformExpansion.posCoeffDeriv
               M (μ^2) t| ≤ 1 * ∑ s ∈ Finset.range M, Kd s := by
              gcongr
          _ = _ := one_mul _
      have f1 := abs_le.1 hSa3
      have f2 := abs_le.1 c1
      have f3 := abs_le.1 c2
      exact abs_le.2 ⟨by linarith only [f1.1, f2.2, f3.2, hKW],
                           by linarith only [f1.2, f2.1, f3.1, hKW]⟩
    have hLp : 0 < L := by linarith only [hLpos]
    have hΦp : 0 < Φ (μ^2) := by linarith only [hΦl]
    have hq1 : Φ (μ^2) / L ≤ 4 := by rw [div_le_iff₀ hLp]; linarith only [hLpos, hΦu]
    have hq2 : |Φ (μ^2) - L| / L ≤ 2*B/(μ^2)^(M+1) := by
      rw [div_le_iff₀ hLp]
      calc |Φ (μ^2) - L| ≤ B/(μ^2)^(M+1) := hbo
        _ = 2*B/(μ^2)^(M+1) * (1/2) := by ring
        _ ≤ 2*B/(μ^2)^(M+1) * L := by gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hLp, abs_of_pos hΦp]
    calc Φ (μ^2) / L * |Y - W| + |Φ (μ^2) - L| / L * |W|
        ≤ 4 * ((4*C + K M + Kd M)/(μ^2)^(M+1)) + 2*B/(μ^2)^(M+1) * KW := by
          gcongr
      _ = (4*(4*C + K M + Kd M) + 2*B*KW) * ((μ^2)^(M+1))⁻¹ := by ring

end DLMF.Confluent

end
